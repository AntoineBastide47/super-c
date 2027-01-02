// Contract proof caching (`prove_cached`), per-module/per-item proof keys, kept-contract
// annotation passes (`skip_kept_contracts`, `note_kept_*`), and proved fact application.
import driver::emit::core as *;
import stdlib;
import std::platform::batch_fs as bfs;
import std::platform::process;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import ir::core as irc;
import ir::pack as irp;
import ir::chash as irch;
import ir::contracts as ir_ct;
import ir::lower as irl;
import prove::prove as prv;
import ir::interp as iri;
import ir::recursion as recur;
import ir::layout as lay;
import lir::lower as lw;
import lir::chash as ch;
import bindgen::bindgen as bg;
import bindgen::ctarget as ct;
import build_system::manifest as bman;
import emit::simd_plan as sp;
import driver::tuc as tuc;
import driver::sched as sch;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import build_system::ext as ext;

pub(module) const PROVE_RECORD: str<'static> = "__sc_prove";
const PROVE_ITEMS_PREFIX: str<'static> = "__sc_prove_items_";

// Parallel worker context computing per-module borrowck-input digests for prover cache keys.
struct ProveBcHashCtx {
    p: *const loader::Package,
    out: *mut u64,
}

fn prove_bc_hash_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveBcHashCtx);
    let p = unsafe &*c.p;
    let m = idx as usize;
    unsafe {
        *(c.out + m) = bc_var_hash(p, m);
    }
}

// Shared worker context for serializing newly proved item summaries and dependency hashes to the prover cache.
struct ProveItemWriteCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    beh: *const Map<u64, u64>,
    def_kept: *const DefKept,
    body_h: *const Vector<u64>,
    shell_h_map: *const Map<u64, u64>,
    mod_clo_body_h: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    mnames: *const Vector<String>,
    mh_id: *const Vector<u64>,
    item_k1: *const Vector<u64>,
    item_k2: *const Vector<u64>,
    skip_body: *const Vector<bool>,
    item_reads: *const Vector<Vector<u64>>,
    body_reads: *const Vector<Vector<u64>>,
    kf_all: *const Vector<u64>,
    by_mod: *mut Vector<usize>,
    mods: *const Vector<usize>,
    memos: *mut Map<u64, u64>,
}

fn prove_item_write_one(c: &ProveItemWriteCtx, m: usize, cfh_memo: &mut Map<u64, u64>, rds_sym: &mut Vector<u64>) {
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let beh = unsafe &*c.beh;
    let def_kept = unsafe &*c.def_kept;
    let body_h = unsafe &*c.body_h;
    let shell_h_map = unsafe &*c.shell_h_map;
    let mod_clo_body_h = unsafe &*c.mod_clo_body_h;
    let sym_map = unsafe &*c.sym_map;
    let mnames = unsafe &*c.mnames;
    let mh_id = unsafe &*c.mh_id;
    let item_k1 = unsafe &*c.item_k1;
    let item_k2 = unsafe &*c.item_k2;
    let skip_body = unsafe &*c.skip_body;
    let item_reads = unsafe &*c.item_reads;
    let body_reads = unsafe &*c.body_reads;
    let kf_all = unsafe &*c.kf_all;
    let ord = unsafe &mut *(c.by_mod + m);
    let ik1_ptr = item_k1.as_ptr();
    ord.sort_by(
        |a: &usize, b: &usize| {
            let ka = unsafe *(ik1_ptr + *a);
            let kb = unsafe *(ik1_ptr + *b);
            return if ka < kb {
                -1
            } else if ka > kb {
                1
            } else {
                0
            };
        },
    );
    let mut iout = String::with_capacity(ord.len() * 80);
    let kfn = kf_all.len();
    for oi in 0..ord.len() {
        let k = (*ord)[oi];
        let k1 = item_k1[k];
        let k2 = item_k2[k];
        iout.push_str("i ");
        push_hex64(&mut iout, k1);
        iout.push_byte(b' ');
        push_hex64(&mut iout, k2);
        iout.push_byte(b'\n');
        let d = keep.kept.at(k).owner;
        let own_dk = d.module as u64 << 32 | d.node as u64;
        let rds = if skip_body[k] {
            item_reads.at(k)
        } else {
            body_reads.at(k)
        };
        if rds.len() != 0 {
            rds_sym.clear_copy();
            for j in 0..rds.len() {
                let r = rds[j];
                if r != own_dk {
                    rds_sym.push(r);
                }
            }
            if skip_body[k] && rds_sym.len() > 1 {
                rds_sym.sort();
                rds_sym.dedup();
            }
            for j in 0..rds_sym.len() {
                let r = (*rds_sym)[j];
                let rh = item_read_hash(p, beh, def_kept, body_h, shell_h_map, mod_clo_body_h, sym_map, cfh_memo, r);
                if rh == 0 {
                    continue;
                }
                let rnode = (r & 0xFFFFFFFF) as NodeId;
                if rnode != NODE_NONE {
                    let dsym = sym_map.get_dk(r);
                    if dsym != 0 {
                        iout.push_str("@id s ");
                        push_hex64(&mut iout, dsym);
                        iout.push_byte(b' ');
                        push_hex64(&mut iout, rh);
                        iout.push_byte(b'\n');
                        continue;
                    }
                }
                iout.push_str("@id n ");
                push_hex64(&mut iout, rnode);
                iout.push_byte(b' ');
                push_hex64(&mut iout, rh);
                iout.push_byte(b' ');
                iout.push_str(mnames.at((r >> 32) as usize).as_str());
                iout.push_byte(b'\n');
            }
        }
        if kfn != 0 {
            let key_lo = k as u64 << 32;
            let mut lo: usize = 0;
            let mut hi: usize = kfn;
            while lo < hi {
                let mid = lo + (hi - lo >> 1);
                if kf_all[mid] < key_lo {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let key_hi = k as u64 + 1 << 32;
            let mut last_pay: u64 = u64::MAX;
            while lo < kfn && kf_all[lo] < key_hi {
                let pay = kf_all[lo] & 0xFFFFFFFFu64;
                if pay != last_pay {
                    last_pay = pay;
                    iout.push_str("ip ");
                    push_hex64(&mut iout, pay);
                    iout.push_byte(b'\n');
                }
                lo += 1;
            }
        }
    }
    seal_record(&mut iout);
    let mpath = prove_items_mod_path(&p.gen_root, mh_id[m]);
    let _ = write_file_atomic(&mpath, &iout);
}

fn prove_item_write_w(arg: *mut void, idx: u32, wid: usize) {
    let c = unsafe &*(arg as *const ProveItemWriteCtx);
    let m = unsafe (*c.mods)[idx as usize];
    let memo = unsafe &mut *(c.memos + wid);
    let mut rds_sym = Vector::<u64>::new();
    prove_item_write_one(c, m, memo, &mut rds_sym);
}

// Parallel worker context computing per-module identity (`own_id`) and non-function item hashes for prover keys.
struct ProveModHashCtx {
    p: *const loader::Package,
    mods: *const Vector<usize>,
    own_id: *mut u64,
    nonfn_h: *mut u64,
}

fn prove_mod_hash_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveModHashCtx);
    let p = unsafe &*c.p;
    let m = unsafe (*c.mods)[idx as usize];
    let nfh = tuc::canon_nonfn_module_hash(p, m as ModuleId);
    unsafe {
        *(c.own_id + m) = nfh;
        *(c.nonfn_h + m) = nfh;
    }
}

fn prove_items_mod_path(gen_root: str, mh: u64) String {
    let mut name = String::with_capacity(34);
    name.push_str(PROVE_ITEMS_PREFIX);
    push_hex64(&mut name, mh);
    return build_out_path(gen_root, &name, "");
}
// Bump when proof-record format or proof-key hashing in `driver::emit` changes (`driver::emit`
// is excluded from `is_prover_module` so unrelated driver edits do not invalidate proof caches).
const PROVE_CACHE_VERSION: u64 = 3;

// Parallel worker context computing per-kept-function canonical body and contract digests for the prover cache.
struct ProveHashCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    mh_id: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    buckets: *const Vector<Vector<usize>>,
    body_h: *mut u64,
    contract_h: *mut u64,
}

// Fast `(module, decl)` to kept-body index table with dense per-module slices (`slots`) and overflow `extra` map.
struct DefKept {
    mod_off: Vector<u32>,
    mod_len: Vector<u32>,
    slots: Vector<u32>,
    extra: Map<u64, u32>,
}

extend DefKept {
    fn from_sym(st: &irch::SymTable) DefKept {
        let mut slots = Vector::<u32>::new();
        let slen = st.sids.len();
        slots.reserve(slen);
        for _i in 0..slen {
            slots.push(u32::MAX);
        }
        return DefKept {
            mod_off: st.mod_off.clone(),
            mod_len: st.mod_len.clone(),
            slots: slots,
            extra: Map::<u64, u32>::new(),
        };
    }

    pub(module) fn set(self: &mut DefKept, dk: u64, k: u32) {
        let m = (dk >> 32) as usize;
        let node = (dk & 0xFFFFFFFF) as u32;
        if m < self.mod_len.len() && node < self.mod_len[m] {
            self.slots.set((self.mod_off[m] + node) as usize, k);
        } else {
            self.extra.insert(dk, k);
        }
    }

    pub(module) fn get(self: &DefKept, dk: u64) u32 {
        let m = (dk >> 32) as usize;
        let node = (dk & 0xFFFFFFFF) as u32;
        if m < self.mod_len.len() && node < self.mod_len[m] {
            return self.slots[(self.mod_off[m] + node) as usize];
        }
        if self.extra.len() != 0 {
            if let Some(k) = self.extra.get(&dk) {
                return *k;
            }
        }
        return u32::MAX;
    }

    fn body_h(self: &DefKept, bh: &Vector<u64>, dk: u64) u64 {
        let k = self.get(dk);
        if k != u32::MAX {
            return bh[k as usize];
        }
        return 0;
    }

    fn contract_h(self: &DefKept, chv: &Vector<u64>, dk: u64) u64 {
        let k = self.get(dk);
        if k != u32::MAX {
            return chv[k as usize];
        }
        return 0;
    }
}

// Parallel worker context assembling per-item two-level prover cache keys (`item_k1`, `item_k2`) and eligibility flags.
struct ProveItemKeyCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    comp: *const Vector<u32>,
    skip: *const Vector<bool>,
    mh_id: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    beh: *const Map<u64, u64>,
    dk_idx: *const DefKept,
    body_h: *const Vector<u64>,
    contract_h: *const Vector<u64>,
    shell_h_map: *const Map<u64, u64>,
    scc_members: *const Map<u32, u64>,
    item_base: *const Vector<u64>,
    buckets: *const Vector<Vector<usize>>,
    item_elig: *mut bool,
    item_k1: *mut u64,
    item_k2: *mut u64,
}

fn prove_item_key_one(
    p: &loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    skip: &Vector<bool>,
    mh_id: &Vector<u64>,
    sym_map: &irch::SymTable,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    contract_h: &Vector<u64>,
    shell_h_map: &Map<u64, u64>,
    scc_members: &Map<u32, u64>,
    item_base: &Vector<u64>,
    spec_memo: &mut Map<u64, u64>,
    refs: &mut Vector<DefId>,
    ref_dks: &mut Vector<u64>,
    raw: &mut Vector<u8>,
    scratch: &mut irc::CoreBody,
    k: usize,
    out_k1: &mut u64,
    out_k2: &mut u64,
) bool {
    let kb = keep.kept.at(k);
    let bm = kb.module as usize;
    if kb.nblocks == 0 || skip[bm] {
        return false;
    }
    let d = kb.owner;
    if (d.node & NODE_BODY) != 0 || d.module as usize != bm {
        return false;
    }
    if !p.modules.at(bm).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let sk = sym_map.get(d.module as usize, d.node);
    if sk == 0 {
        return false;
    }
    let b = keep.body_or_unpack(k, raw, scratch);
    let dk = d.module as u64 << 32 | d.node as u64;
    let be = if beh.len() != 0 {
        beh.get(&dk).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mut dep_h: u64 = 0;
    collect_body_refs(b, refs);
    ref_dks.clear_copy();
    for j in 0..refs.len() {
        let rd = (*refs)[j];
        let rdk = rd.module as u64 << 32 | rd.node as u64;
        if rdk != dk {
            ref_dks.push(rdk);
        }
    }
    if ref_dks.len() > 1 {
        ref_dks.sort();
        ref_dks.dedup();
    }
    for j in 0..ref_dks.len() {
        let rdk = (*ref_dks)[j];
        let rd = DefId { module: (rdk >> 32) as ModuleId, node: (rdk & 0xFFFFFFFF) as NodeId };
        let rsk0 = sym_map.get(rd.module as usize, rd.node);
        let rsk = if rsk0 != 0 {
            rsk0
        } else {
            skey_mix(mh_id[rd.module as usize], rd.node)
        };
        let mut rch = dk_idx.contract_h(contract_h, rdk);
        if rch == 0 && shell_h_map.len() != 0 {
            rch = shell_h_map.get(&rdk).map(|x: &u64| *x).unwrap_or(0);
        }
        dep_h = dep_h.wrapping_add(ch::splitmix(rsk ^ rch ^ 0x43414C4C5F3031u64));
        if is_transparent_spec_def(p, rd) {
            let sth = transparent_spec_trans_hash(
                p,
                keep,
                sym_map,
                mh_id,
                beh,
                dk_idx,
                body_h,
                contract_h,
                shell_h_map,
                spec_memo,
                rdk,
            );
            dep_h = dep_h.wrapping_add(ch::splitmix(rsk ^ sth ^ 0x54535045435F31u64));
        }
    }
    let scc_h = if k < comp.len() && comp[k] != recur::NONE {
        scc_members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mix_own = ch::splitmix(sk ^ body_h[k] ^ be.rotate_left(13) ^ scc_h.rotate_left(29));
    *out_k1 = ch::splitmix(item_base[2 * bm] ^ mix_own ^ dep_h.rotate_left(17)) | 1;
    *out_k2 = ch::splitmix(item_base[2 * bm + 1].wrapping_add(mix_own) ^ dep_h.rotate_left(41) ^ 0xA0761D6478BD642Fu64) | 1;
    return true;
}

fn prove_item_key_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveItemKeyCtx);
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let comp = unsafe &*c.comp;
    let skip = unsafe &*c.skip;
    let mh_id = unsafe &*c.mh_id;
    let sym_map = unsafe &*c.sym_map;
    let beh = unsafe &*c.beh;
    let dk_idx = unsafe &*c.dk_idx;
    let body_h = unsafe &*c.body_h;
    let contract_h = unsafe &*c.contract_h;
    let shell_h_map = unsafe &*c.shell_h_map;
    let scc_members = unsafe &*c.scc_members;
    let item_base = unsafe &*c.item_base;
    let ks = unsafe (*c.buckets).at(idx as usize);
    let mut spec_memo = Map::<u64, u64>::new();
    let mut refs = Vector::<DefId>::new();
    let mut ref_dks = Vector::<u64>::new();
    let mut raw_buf = Vector::<u8>::new();
    let mut scratch_b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for j in 0..ks.len() {
        let k = ks[j];
        let mut k1: u64 = 0;
        let mut k2: u64 = 0;
        if prove_item_key_one(
            p,
            keep,
            comp,
            skip,
            mh_id,
            sym_map,
            beh,
            dk_idx,
            body_h,
            contract_h,
            shell_h_map,
            scc_members,
            item_base,
            &mut spec_memo,
            &mut refs,
            &mut ref_dks,
            &mut raw_buf,
            &mut scratch_b,
            k,
            &mut k1,
            &mut k2,
        ) {
            unsafe {
                *(c.item_elig + k) = true;
                *(c.item_k1 + k) = k1;
                *(c.item_k2 + k) = k2;
            }
        }
    }
}

fn prove_hash_job_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveHashCtx);
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let mh_id = unsafe &*c.mh_id;
    let ks = unsafe (*c.buckets).at(idx as usize);
    let mut tcache = Map::<u32, u64>::new();
    let mut lmap = Map::<u32, u32>::new();
    let mut seen_cl = Set::<u64>::new();
    let mut raw_buf = Vector::<u8>::new();
    let mut scratch_b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for j in 0..ks.len() {
        let k = ks[j];
        let b = keep.body_or_unpack(k, &mut raw_buf, &mut scratch_b);
        let bh = irch::body_hash(p, b, mh_id, c.sym_map, &mut tcache);
        let ch_v = irch::contract_hash_reuse(p, b, bh, mh_id, c.sym_map, &mut tcache, &mut lmap, &mut seen_cl);
        unsafe {
            *(c.body_h + k) = bh;
            *(c.contract_h + k) = ch_v;
        }
    }
}

pub(module) fn prove_mod_name(p: &loader::Package, m: usize, cwd: str, rcwd: str) String {
    let md = p.modules.at(m);
    if md.file.len() == 0 {
        return md.path.clone();
    }
    let mut s = p.assert_file(m);
    let sr = p.std_root.as_str();
    if in_std_tree(p, m) && sr.len() != 0 && s.len() > sr.len() && s.starts_with(sr) {
        let sep = s.byte_at(sr.len());
        if sep == b'/' || sep == b'\\' {
            s = s.slice(sr.len() + 1, s.len());
        }
    }
    while s.starts_with("./") {
        s = s.slice(2, s.len());
    }
    if !p.in_std(m) && !in_std_tree(p, m) {
        if cwd.len() != 0 && s.starts_with(cwd) && s.len() > cwd.len() && (s.byte_at(cwd.len()) == b'/' || s.byte_at(
            cwd.len(),
        ) == b'\\') {
            s = s.slice(cwd.len() + 1, s.len());
        } else if rcwd.len() != 0 && s.starts_with(rcwd) && s.len() > rcwd.len() && (s.byte_at(rcwd.len()) == b'/' || s.byte_at(
            rcwd.len(),
        ) == b'\\') {
            s = s.slice(rcwd.len() + 1, s.len());
        } else {
            let rd = p.root_dir.as_str();
            let mut rcut = rd.len();
            while rcut > 0 && rd.byte_at(rcut - 1) != b'/' && rd.byte_at(rcut - 1) != b'\\' {
                rcut -= 1;
            }
            if rcut > 1 {
                let rpar = rd.slice(0, rcut - 1);
                if s.starts_with(rpar) && s.len() > rpar.len() && (s.byte_at(rpar.len()) == b'/' || s.byte_at(
                    rpar.len(),
                ) == b'\\') {
                    s = s.slice(rpar.len() + 1, s.len());
                }
            }
        }
        while s.starts_with("./") {
            s = s.slice(2, s.len());
        }
    }
    return String::from_str(s);
}

fn bc_var_mask(p: &loader::Package, m: usize) u8 {
    let mut mask: u8 = 0;
    let md = p.modules.at(m);
    if md.has_ast {
        let a = p.module_ast_const(m as ModuleId);
        for k in 0..a.attrs.len() {
            let at = a.attrs.at(k);
            if at.kind == AttrKind::ATTR_WHEN as u8 {
                let tt = at.arg;
                if (tt & 0x55u32) != (tt >> 1 & 0x55u32) {
                    mask |= 2u8;
                }
                if (tt & 0x33u32) != (tt >> 2 & 0x33u32) {
                    mask |= 4u8;
                }
                if (tt & 0x0Fu32) != (tt >> 4 & 0x0Fu32) {
                    mask |= 8u8;
                }
            }
        }
    }
    let src = md.source.as_str();
    let len = src.len();
    let sp = src.ptr();
    let mut i: usize = 0;
    while i < len {
        let c = unsafe *(sp + i);
        if c >= b'a' && c <= b'z' || c == b'_' {
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch >= b'a' && ch <= b'z' || ch >= b'A' && ch <= b'Z' || ch >= b'0' && ch <= b'9' || ch == b'_' {
                    i += 1;
                } else {
                    break;
                }
            }
            continue;
        }
        if c >= b'A' && c <= b'Z' {
            if c == b'M' && i + 2 < len && unsafe *(sp + i + 1) == b'"' && unsafe *(sp + i + 2) == b'(' {
                i += 3;
                while i + 1 < len && !(unsafe *(sp + i) == b')' && unsafe *(sp + i + 1) == b'"') {
                    i += 1;
                }
                i = (i + 2).min(len);
                continue;
            }
            let st = i;
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch >= b'A' && ch <= b'Z' || ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9' || ch == b'_' {
                    i += 1;
                } else {
                    break;
                }
            }
            let n = i - st;
            if n == 4 && c == b'T' && src.slice(st, i) == "TEST" {
                mask |= 2u8;
            } else if n == 7 && (c == b'P' || c == b'L') {
                let w = src.slice(st, i);
                if w == "PROFILE" {
                    mask |= 1u8;
                } else if w == "LOCKDEP" {
                    mask |= 4u8;
                }
            } else if n == 15 && (c == b'O' || c == b'T') {
                let w = src.slice(st, i);
                if w == "OVERFLOW_CHECKS" {
                    mask |= 8u8;
                } else if w == "TARGET_FEATURES" {
                    mask |= 16u8;
                }
            }
            continue;
        }
        if c == b'/' && i + 1 < len {
            let c1 = unsafe *(sp + i + 1);
            if c1 == b'/' {
                i += 2;
                while i < len && unsafe *(sp + i) != b'\n' {
                    i += 1;
                }
                continue;
            }
            if c1 == b'*' {
                i += 2;
                while i + 1 < len && !(unsafe *(sp + i) == b'*' && unsafe *(sp + i + 1) == b'/') {
                    i += 1;
                }
                i = (i + 2).min(len);
                continue;
            }
        }
        if c == b'"' || c == b'\'' {
            let q = c;
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                i += 1;
                if ch == q {
                    break;
                }
            }
            continue;
        }
        i += 1;
    }
    return mask;
}

fn bc_var_hash(p: &loader::Package, m: usize) u64 {
    let mask = bc_var_mask(p, m);
    if mask == 0 {
        return 0;
    }
    let mut h = FNV_BASIS;
    if (mask & 1u8) != 0 {
        h = skey_mix(skey_mix(h, 0x50524F46u64), str_id(p.profile_name()));
    }
    if (mask & 2u8) != 0 {
        h = skey_mix(skey_mix(h, 0x54455354u64), p.test_build as u64);
    }
    if (mask & 4u8) != 0 {
        h = skey_mix(skey_mix(h, 0x4C4F434Bu64), p.bc_value(BC_LOCKDEP) as u64);
    }
    if (mask & 8u8) != 0 {
        h = skey_mix(skey_mix(h, 0x4F56464Cu64), p.bc_value(BC_OVERFLOW_CHECKS) as u64);
    }
    if (mask & 16u8) != 0 {
        h = skey_mix(skey_mix(skey_mix(h, 0x46454154u64), p.features.w[0]), p.features.w[1]);
    }
    return h;
}

pub(module) fn seal_record(out: &mut String) {
    let h = str_id(out.as_str());
    out.push_str("!end ");
    push_hex64(out, h);
    out.push_byte(b'\n');
}

pub(module) fn verify_record<'a>(text: str<'a>) Option<str<'a>> {
    let len = text.len();
    if len < 7 || text.byte_at(len - 1) != b'\n' {
        return None;
    }
    let mut start = len - 1;
    while start > 0 && text.byte_at(start - 1) != b'\n' {
        start -= 1;
    }
    let tail = text.slice(start, len - 1);
    if !tail.starts_with("!end ") {
        return None;
    }
    let want = switch parse_hex64(tail.slice(5, tail.len())) {
        Some(v) => v,
        None => {
            return None;
        },
    };
    let prefix = text.slice(0, start);
    if str_id(prefix) != want {
        return None;
    }
    return Some(prefix);
}

fn type_uses_float(p: &loader::Package, m: ModuleId, ty: TypeId, wflt: loader::LookupHit, depth: u32) bool {
    if ty == TYPE_NONE || !p.modules.at(m as usize).has_ast {
        return false;
    }
    if depth >= 6 {
        return true;
    }
    let a = p.module_ast_const(m);
    let y = a.type_at(ty);
    switch y.kind {
        TypeKind::TYPE_BUILTIN => {
            let bt = y.builtin();
            return bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        },
        TypeKind::TYPE_POINTER | TypeKind::TYPE_REFERENCE | TypeKind::TYPE_SLICE => {
            return type_uses_float(p, m, y.as_data.elem, wflt, depth + 1);
        },
        TypeKind::TYPE_ARRAY | TypeKind::TYPE_SIMD => {
            return type_uses_float(p, m, y.as_data.arr.elem, wflt, depth + 1);
        },
        TypeKind::TYPE_INSTANCE => {
            let inst = a.instance(y.as_data.inst);
            if wflt.node != NODE_NONE && inst.module == wflt.mid && inst.decl == wflt.node {
                return true;
            }
            if inst.module as usize < p.modules.len() && p.modules.at(inst.module as usize).path.as_str().starts_with(
                "std::math",
            ) {
                return true;
            }
            for i in 0..inst.n {
                if type_uses_float(p, m, inst.args[i as usize], wflt, depth + 1) {
                    return true;
                }
            }
            return false;
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM => {
            return y.module as usize < p.modules.len() && p.modules.at(y.module as usize).path.as_str().starts_with(
                "std::math",
            );
        },
        TypeKind::TYPE_FUNCTION => {
            let r = y.rec();
            if r != NO_REC {
                let inst = a.instance(r);
                for i in 0..inst.n {
                    if type_uses_float(p, m, inst.args[i as usize], wflt, depth + 1) {
                        return true;
                    }
                }
            }
            return false;
        },
        _ => {
            return false;
        },
    }
}

fn body_uses_float(p: &loader::Package, b: &irc::CoreBody, wflt: loader::LookupHit) bool {
    for i in 0..b.locals_len() {
        if type_uses_float(p, b.module, b.local(i as irc::LocalId).ty, wflt, 0) {
            return true;
        }
    }
    for i in 0..b.places_len() {
        if type_uses_float(p, b.module, b.place(i as irc::PlaceId).ty, wflt, 0) {
            return true;
        }
    }
    for i in 0..b.consts_len() {
        let c = b.constant(i as irc::ConstId);
        if c.kind == irc::CK_FLOAT || c.kind == irc::CK_FBITS || type_uses_float(p, b.module, c.ty, wflt, 0) {
            return true;
        }
    }
    return false;
}

fn bundled_prove_dir(p: &loader::Package) String {
    let off = stdlib::getenv("SC_NO_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    let ov = stdlib::get_env("SC_STD_PROVE_DIR").unwrap_or(String::new());
    if ov.len() != 0 {
        return ov;
    }
    if p.std_root.len() == 0 {
        return String::new();
    }
    let d = loader::join2(&p.std_root, "prove");
    if is_dir(&d) {
        return d;
    }
    return String::new();
}

fn std_full_keys(p: &loader::Package, target: i32, mh_id: &Vector<u64>, mod_shell_h: &Vector<u64>, bc_h: &Vector<u64>) (
    Vector<u64>,
    Vector<bool>
) {
    let n = p.modules.len();
    let fmath = p.cg & bman::CG_FAST_MATH;
    let mut cfg = prover_id() ^ 0x5354445F46554C4Cu64;
    let parts: [u64; 5] = [PROVE_CACHE_VERSION, p.arch as u64, target as u64, p.bootstrap as u64, fmath];
    for j in 0..5 {
        cfg = (cfg ^ parts[j]).wrapping_mul(0x100000001b3u64);
    }
    let mut s1 = Vector::<u64>::with_capacity(n);
    let mut s2 = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        let md = p.modules.at(m);
        if p.in_std(m) || in_std_tree(p, m) {
            let bch = bc_h[m];
            let sid = pick(md.tok_id != 0, md.tok_id, md.src_id);
            let f_std = mh_id[m] ^ bch.rotate_left(13) ^ mod_shell_h[m].rotate_left(31);
            s1.push(ch::splitmix(f_std ^ sid ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_std.wrapping_add(sid).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else {
            s1.push(0);
            s2.push(0);
        }
    }
    let bmod = p.build_module;
    let mut pre1 = cfg;
    let mut pre2 = ch::splitmix(cfg);
    for m in 0..n {
        if p.modules.at(m).prelude && m as i32 != bmod {
            pre1 = pre1.wrapping_add(s1[m]);
            pre2 = pre2.wrapping_add(s2[m]);
        }
    }
    let mut fkeys = Vector::<u64>::with_capacity(2 * n);
    let mut fok = Vector::<bool>::with_capacity(n);
    let mut clo = Vector::<Vector<ModuleId>>::with_capacity(n);
    for m in 0..n {
        if p.in_std(m) || in_std_tree(p, m) {
            clo.push(p.import_closure(m as ModuleId));
        } else {
            clo.push(Vector::<ModuleId>::new());
        }
    }
    let mut seen = Vector::<u32>::with_capacity(n);
    seen.resize_default(n);
    let mut work = Vector::<u32>::with_capacity(n);
    for m in 0..n {
        if !p.in_std(m) && !in_std_tree(p, m) || !p.modules.at(m).has_ast || m as i32 == bmod {
            fkeys.push(0);
            fkeys.push(0);
            fok.push(false);
            continue;
        }
        let tag = m as u32 + 1;
        work.clear();
        seen.set(m, tag);
        work.push(m as u32);
        let mut all_std = true;
        for _s in 0..n {
            if work.len() == 0 {
                break;
            }
            let x = work.pop().unwrap() as usize;
            for j in 0..clo[x].len() {
                let y = clo[x][j] as usize;
                if y < n && seen[y] != tag {
                    if !p.in_std(y) && !in_std_tree(p, y) {
                        all_std = false;
                        break;
                    }
                    seen.set(y, tag);
                    work.push(y as u32);
                }
            }
            if !all_std {
                break;
            }
        }
        if !all_std {
            fkeys.push(0);
            fkeys.push(0);
            fok.push(false);
            continue;
        }
        let mut k1 = pre1 ^ ch::splitmix(s1[m]);
        let mut k2 = pre2 ^ ch::splitmix(s2[m] ^ 1);
        for y in 0..n {
            if seen[y] == tag && y != m && y as i32 != bmod && !p.modules.at(y).prelude {
                k1 = k1.wrapping_add(s1[y]);
                k2 = k2.wrapping_add(s2[y]);
            }
        }
        fkeys.push(k1);
        fkeys.push(k2);
        fok.push(true);
    }
    return (fkeys, fok);
}

// Compute per-module and per-item (`item_base`) prover cache keys incorporating target ABI, fast-math
// flags, module shape digests, contract/shell hashes, and transitive import closure digests.
fn prove_keys(
    p: &loader::Package,
    keep: &irl::Keep,
    target: i32,
    sh: &tuc::Shapes,
    mh_id: &Vector<u64>,
    sym_map: &irch::SymTable,
    omi: &Map<u64, bool>,
    mod_contract_h: &Vector<u64>,
    mod_shell_h: &Vector<u64>,
    bc_h: &Vector<u64>,
    pre_n: usize,
    item_base: &mut Vector<u64>,
) Vector<u64> {
    let n = p.modules.len();
    let fmath = p.cg & bman::CG_FAST_MATH;
    let mut cfg = prover_id() ^ 0x9E3779B97F4A7C15u64;
    let parts: [u64; 4] = [PROVE_CACHE_VERSION, p.arch as u64, target as u64, p.bootstrap as u64];
    for j in 0..4 {
        cfg = (cfg ^ parts[j]).wrapping_mul(0x100000001b3u64);
    }
    let mut mod_fmath = Vector::<bool>::new();
    if fmath != 0 {
        mod_fmath.reserve(n);
        let wflt = p.prelude_lookup("Float", true);
        for m in 0..n {
            let mp = p.modules.at(m).path.as_str();
            let fm = !p.in_std(m) || wflt.node != NODE_NONE && m == wflt.mid as usize || mp.starts_with("std::math");
            mod_fmath.push(fm);
        }
        let mut f_raw = Vector::<u8>::new();
        let mut f_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for k in 0..keep.kept.len() {
            let bm = keep.kept.at(k).module as usize;
            if bm < n && !mod_fmath[bm] {
                let b = keep.body_or_unpack(k, &mut f_raw, &mut f_body);
                if body_uses_float(p, b, wflt) {
                    mod_fmath.set(bm, true);
                }
            }
        }
    }
    let ceh = tuc::ce_sites(p);
    let cmv = tuc::ce_mod_vals(p);
    cfg = ch::splitmix(cfg ^ ceh[n]);
    let mut omi_mod = Vector::<u64>::with_capacity(n);
    omi_mod.resize_default(n);
    if omi.len() != 0 {
        for k in 0..keep.kept.len() {
            let d = keep.kept.at(k).owner;
            let dk = d.module as u64 << 32 | d.node as u64;
            if omi.contains_key(&dk) {
                let ym = d.module as usize;
                let sk0 = sym_map.get(ym, d.node);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[ym], d.node)
                };
                let oh = ch::splitmix(sk ^ 0x4F4D495F53455431u64);
                omi_mod.set(ym, omi_mod[ym].wrapping_add(oh));
            }
        }
    }
    let mut own_ids = Vector::<u64>::with_capacity(n);
    own_ids.resize_default(n);
    let mut nonfn_hs = Vector::<u64>::with_capacity(n);
    nonfn_hs.resize_default(n);
    let mut user_mods = Vector::<usize>::new();
    for m in 0..n {
        let md = p.modules.at(m);
        if md.has_ast && !p.in_std(m) && !in_std_tree(p, m) {
            user_mods.push(m);
        } else {
            own_ids.set(m, pick(md.tok_id != 0, md.tok_id, md.src_id));
            if m < pre_n && m < p.carry.prove_nonfn.len() {
                nonfn_hs.set(m, p.carry.prove_nonfn[m]);
            } else {
                nonfn_hs.set(m, irch::nonfn_mod_hash(p, m));
            }
        }
    }
    if user_mods.len() == 1 || p.jobs <= 1 {
        for j in 0..user_mods.len() {
            let m = user_mods[j];
            let nfh = tuc::canon_nonfn_module_hash(p, m as ModuleId);
            own_ids.set(m, nfh);
            nonfn_hs.set(m, nfh);
        }
    } else if user_mods.len() > 1 {
        let mut mctx = ProveModHashCtx {
            p: p,
            mods: &user_mods,
            own_id: own_ids.index_mut(0),
            nonfn_h: nonfn_hs.index_mut(0),
        };
        let mut mg = sch::Jobs::independent(user_mods.len());
        sch::run_jobs_workers(&mut mg, p.jobs, prove_mod_hash_w, &mut mctx, null);
    }
    let shaped = sh.mh.len() == n;
    let mut h1 = Vector::<u64>::with_capacity(n);
    let mut h2 = Vector::<u64>::with_capacity(n);
    let mut ib1 = Vector::<u64>::with_capacity(n);
    let mut ib2 = Vector::<u64>::with_capacity(n);
    let mut s1 = Vector::<u64>::with_capacity(n);
    let mut s2 = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        let md = p.modules.at(m);
        let bch = bc_h[m];
        let om = omi_mod[m];
        let shh = mod_shell_h[m];
        let mch = mod_contract_h[m];
        let f_own = mh_id[m] ^ ceh[m].rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ shh.rotate_left(31);
        let own_id = own_ids[m];
        h1.push(ch::splitmix(f_own ^ own_id));
        h2.push(ch::splitmix(f_own.wrapping_add(own_id).rotate_left(29) ^ 0xD6E8FEB86659FD93u64));
        let nfh = nonfn_hs[m];
        let f_ib = mh_id[m] ^ (ceh[n + 1 + m] ^ cmv[m]).rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ shh.rotate_left(
            31,
        );
        ib1.push(ch::splitmix(f_ib ^ nfh ^ 0x4954454D5F3031u64));
        ib2.push(ch::splitmix(f_ib.wrapping_add(nfh).rotate_left(29) ^ 0x4954454D5F3032u64));
        if p.in_std(m) || in_std_tree(p, m) {
            let sid = pick(md.tok_id != 0, md.tok_id, md.src_id);
            let f_std = mh_id[m] ^ bch.rotate_left(13) ^ shh.rotate_left(31);
            s1.push(ch::splitmix(f_std ^ sid ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_std.wrapping_add(sid).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else if shaped && md.has_ast {
            let f_imp = mh_id[m] ^ (ceh[n + 1 + m] ^ cmv[m]).rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ (mch ^ shh).rotate_left(
                31,
            );
            s1.push(ch::splitmix(f_imp ^ sh.mh[m] ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_imp.wrapping_add(sh.mh[m]).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else {
            s1.push(h1[m]);
            s2.push(h2[m]);
        }
    }
    let bmod = p.build_module;
    let mut pre1 = cfg;
    let mut pre2 = ch::splitmix(cfg);
    for m in 0..n {
        if p.modules.at(m).prelude && m as i32 != bmod {
            pre1 = pre1.wrapping_add(s1[m]);
            pre2 = pre2.wrapping_add(s2[m]);
        }
    }
    let mut clo = Vector::<Vector<ModuleId>>::with_capacity(n);
    for m in 0..n {
        clo.push(p.import_closure(m as ModuleId));
    }
    let ps = pick(p.prove_steps == prv::DEFAULT_STEP_BUDGET, 0u32, p.prove_steps);
    let cc_on = (p.cg & bman::CG_CONTRACT_CHECKS) != 0;
    let mut keys = Vector::<u64>::with_capacity(2 * n);
    item_base.clear();
    item_base.reserve(2 * n);
    let mut seen = Vector::<u32>::new();
    for _m in 0..n {
        seen.push(0);
    }
    let mut work = Vector::<u32>::with_capacity(n);
    for m in 0..n {
        let tag = m as u32 + 1;
        let mut k1 = pre1 ^ ch::splitmix(h1[m]);
        let mut k2 = pre2 ^ ch::splitmix(h2[m] ^ 1);
        let mut bk1 = pre1 ^ ch::splitmix(ib1[m]);
        let mut bk2 = pre2 ^ ch::splitmix(ib2[m] ^ 1);
        if fmath != 0 && mod_fmath[m] {
            k1 = ch::splitmix(k1 ^ fmath ^ 0x464D4154485F3031u64);
            k2 = ch::splitmix(k2.wrapping_add(fmath ^ 0x464D4154485F3032u64));
            bk1 = ch::splitmix(bk1 ^ fmath ^ 0x464D4154485F3031u64);
            bk2 = ch::splitmix(bk2.wrapping_add(fmath ^ 0x464D4154485F3032u64));
        }
        if !p.in_std(m) {
            if ps != 0 {
                k1 = ch::splitmix(k1 ^ ps as u64);
                k2 = ch::splitmix(k2.wrapping_add(ps));
                bk1 = ch::splitmix(bk1 ^ ps as u64);
                bk2 = ch::splitmix(bk2.wrapping_add(ps));
            }
            if cc_on {
                k1 = ch::splitmix(k1 ^ 0x43435F4F4E5F3031u64);
                k2 = ch::splitmix(k2.wrapping_add(0x43435F4F4E5F3032u64));
                bk1 = ch::splitmix(bk1 ^ 0x43435F4F4E5F3031u64);
                bk2 = ch::splitmix(bk2.wrapping_add(0x43435F4F4E5F3032u64));
            }
        }
        work.clear();
        seen.set(m, tag);
        work.push(m as u32);
        for _s in 0..n {
            if work.len() == 0 {
                break;
            }
            let x = work.pop().unwrap() as usize;
            for j in 0..clo[x].len() {
                let y = clo[x][j] as usize;
                if y < n && seen[y] != tag {
                    seen.set(y, tag);
                    work.push(y as u32);
                }
            }
            if p.mod_refs_ready {
                for y in 0..n {
                    let w = p.mod_refs[x * p.mod_refs_w + y / 64];
                    if (w >> (y % 64) as u64 & 1) != 0 && seen[y] != tag {
                        seen.set(y, tag);
                        work.push(y as u32);
                    }
                }
            }
        }
        for y in 0..n {
            if seen[y] == tag && y != m && y as i32 != bmod && !p.modules.at(y).prelude {
                k1 = k1.wrapping_add(s1[y]);
                k2 = k2.wrapping_add(s2[y]);
                bk1 = bk1.wrapping_add(s1[y]);
                bk2 = bk2.wrapping_add(s2[y]);
            }
        }
        keys.push(k1);
        keys.push(k2);
        item_base.push(bk1);
        item_base.push(bk2);
    }
    return keys;
}

fn read_hash(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    key: u64,
) u64 {
    let bh = tuc::body_hash(p, key);
    if bh == 0 {
        return 0;
    }
    let be = if beh.len() != 0 {
        beh.get(&key).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mut h = if be == 0 {
        bh
    } else {
        skey_mix(bh, be) | 1
    };
    let node = (key & 0xFFFFFFFF) as NodeId;
    if node == NODE_NONE {
        let dm = (key >> 32) as usize;
        if dm < cloh.len() && cloh[dm] != 0 {
            h = skey_mix(h, cloh[dm]) | 1;
        }
    } else {
        let ih = dk_idx.body_h(body_h, key);
        if ih != 0 {
            h = skey_mix(h, ih) | 1;
        } else if let Some(sh) = shh.get(&key) {
            h = skey_mix(h, *sh) | 1;
        }
    }
    return h;
}

fn read_holds(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    key: u64,
    h: u64,
) bool {
    return h != 0 && read_hash(p, beh, dk_idx, body_h, shh, cloh, key) == h;
}

pub(module) fn push_hex64(out: &mut String, mut v: u64) {
    if v == 0 {
        out.push_byte(b'0');
        return;
    }
    let mut buf: [u8; 16] = [0; 16];
    let mut len: usize = 0;
    while v != 0 {
        let d = (v & 15) as u8;
        buf[len] = if d < 10 {
            b'0' + d
        } else {
            b'a' + (d - 10)
        };
        len += 1;
        v >>= 4;
    }
    while len > 0 {
        len -= 1;
        out.push_byte(buf[len]);
    }
}

fn item_read_hash(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    sym_map: &irch::SymTable,
    cfh_memo: &mut Map<u64, u64>,
    key: u64,
) u64 {
    let node = (key & 0xFFFFFFFF) as NodeId;
    if node == NODE_NONE {
        return read_hash(p, beh, dk_idx, body_h, shh, cloh, key);
    }
    let sid = sym_map.get_dk(key);
    if sid == 0 {
        return read_hash(p, beh, dk_idx, body_h, shh, cloh, key);
    }
    let be = if beh.len() != 0 {
        beh.get(&key).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let ih = dk_idx.body_h(body_h, key);
    if ih != 0 {
        let mut h = skey_mix(sid, ih) | 1;
        if be != 0 {
            h = skey_mix(h, be) | 1;
        }
        return h;
    }
    if let Some(sh) = shh.get(&key) {
        let mut h = skey_mix(sid, *sh) | 1;
        if be != 0 {
            h = skey_mix(h, be) | 1;
        }
        return h;
    }
    let dm = (key >> 32) as usize;
    if dm >= p.modules.len() || !p.modules.at(dm).has_ast {
        return 0;
    }
    let a = p.module_ast_const(dm as ModuleId);
    if Ast::in_body(node) || !a.valid(node) || a.at_const(node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let cfh = if let Some(cached) = cfh_memo.get(&key) {
        *cached
    } else {
        let v = tuc::canon_fn_hash(p, dm as ModuleId, node, true);
        cfh_memo.insert(key, v);
        v
    };
    let mut h = skey_mix(sid, cfh) | 1;
    if be != 0 {
        h = skey_mix(h, be) | 1;
    }
    return h;
}

fn is_transparent_spec_def(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() {
        return false;
    }
    if !p.modules.at(d.module as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    return a.ext(d.node).function.is_spec() && a.attr_of(d.node, AttrKind::ATTR_OPAQUE) == null;
}

fn collect_body_refs(b: &irc::CoreBody, out: &mut Vector<DefId>) {
    out.clear_copy();
    for bi in 0..b.blocks_len() {
        let t = b.block_ref(bi as u32).term;
        if (t.kind == irc::TM_CALL || t.kind == irc::TM_ASSERT) && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
            out.push(t.callee);
        }
    }
    for ci in 0..b.consts_len() {
        let c = b.constant(ci as u32);
        if c.kind == irc::CK_ITEM && c.item.node != NODE_NONE && (c.item.node & NODE_BODY) == 0 {
            out.push(c.item);
        }
    }
    for li in 0..b.locals_len() {
        let l = b.local(li as u32);
        if l.item.node != NODE_NONE && (l.item.node & NODE_BODY) == 0 {
            out.push(l.item);
        }
    }
}

fn transparent_spec_trans_hash(
    p: &loader::Package,
    keep: &irl::Keep,
    sym_map: &irch::SymTable,
    mh_id: &Vector<u64>,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    contract_h: &Vector<u64>,
    shell_h_map: &Map<u64, u64>,
    memo: &mut Map<u64, u64>,
    root_dk: u64,
) u64 {
    if let Some(v) = memo.get(&root_dk) {
        return *v;
    }
    let mut vis = Set::<u64>::new();
    let mut q = Vector::<u64>::new();
    let mut refs = Vector::<DefId>::new();
    let mut t_raw = Vector::<u8>::new();
    let mut t_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    vis.insert(root_dk);
    q.push(root_dk);
    let mut acc: u64 = 0;
    let mut qi: usize = 0;
    while qi < q.len() {
        let cur = q[qi];
        qi += 1;
        let cm = (cur >> 32) as usize;
        let cn = (cur & 0xFFFFFFFF) as NodeId;
        let sk0 = sym_map.get(cm, cn);
        let sk = if sk0 != 0 {
            sk0
        } else {
            skey_mix(mh_id[cm], cn)
        };
        let ki = dk_idx.get(cur);
        let bh = if ki != u32::MAX {
            body_h[ki as usize]
        } else {
            0
        };
        let ch_v = if ki != u32::MAX {
            contract_h[ki as usize]
        } else {
            0
        };
        let be = if beh.len() != 0 {
            beh.get(&cur).map(|x: &u64| *x).unwrap_or(0)
        } else {
            0
        };
        acc = acc.wrapping_add(ch::splitmix(sk ^ bh ^ ch_v.rotate_left(17) ^ be.rotate_left(31) ^ 0x535045435F3031u64));
        if ki != u32::MAX {
            collect_body_refs(keep.body_or_unpack(ki as usize, &mut t_raw, &mut t_body), &mut refs);
            for j in 0..refs.len() {
                let d = refs[j];
                let dk = d.module as u64 << 32 | d.node as u64;
                let dsk0 = sym_map.get(d.module as usize, d.node);
                let dsk = if dsk0 != 0 {
                    dsk0
                } else {
                    skey_mix(mh_id[d.module as usize], d.node)
                };
                let mut dch = dk_idx.contract_h(contract_h, dk);
                if dch == 0 && shell_h_map.len() != 0 {
                    dch = shell_h_map.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                }
                acc = acc.wrapping_add(ch::splitmix(dsk ^ dch ^ 0x535045435F4354u64));
                if is_transparent_spec_def(p, d) && !vis.contains(&dk) {
                    vis.insert(dk);
                    q.push(dk);
                }
            }
        }
    }
    let out = acc | 1;
    memo.insert(root_dk, out);
    return out;
}

pub(module) fn lookup_mod_file(by_file: &Map<u64, usize>, mnames: &Vector<String>, file: str) usize {
    if let Some(m) = by_file.get(&fnv_cont(FNV_BASIS, file)) {
        if mnames.at(*m).as_str() == file {
            return *m;
        }
    }
    return usize::MAX;
}

// Run contract verification with two-level disk caching (module-level and per-item SCC caches):
// check bundled/user cache hits, invoke `prv::prove_package` only on cache-miss items, collect
// proved optimization `facts`, and persist fresh cache entries. Returns true when all obligations pass.
pub(module) fn prove_cached(
    p: &mut loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    target: i32,
    tstat: bool,
    facts: &mut Vector<u64>,
    sh: &tuc::Shapes,
    ws_cfg: *mut WsSaveCfg,
) bool {
    if !prv::any_contracts(p) {
        return true;
    }
    let n = p.modules.len();
    let mut skip = Vector::<bool>::with_capacity(n);
    skip.resize_default(n);
    let no_cache_env = stdlib::getenv("SC_NO_CACHE");
    let no_cache = no_cache_env != null && unsafe *no_cache_env != 0 as char;
    let pid = if no_cache {
        0u64
    } else {
        prover_id()
    };
    let bundled = if no_cache {
        String::new()
    } else {
        bundled_prove_dir(p)
    };
    let tree_cache = p.gen_root.len() != 0 && pid != 0;
    let shared_wr = p.prove_dir.len() != 0 && pid != 0;
    let cache = tree_cache || shared_wr || bundled.len() != 0 && pid != 0;
    let full_std_only = loader::full_std_active();
    let mut omi = Map::<u64, bool>::new();
    let omi_opt = if cache {
        omi = prv::omi_set_of(p, keep);
        Some(&omi)
    } else {
        Option::<&Map<u64, bool>>::None
    };
    let mut mnames = Vector::<String>::with_capacity(n);
    let mut mh_id = Vector::<u64>::with_capacity(n);
    let mut by_file = Map::<u64, usize>::new();
    let beh = if cache {
        tuc::body_evals(p)
    } else {
        Map::<u64, u64>::new()
    };
    if cache {
        let cwd = process::current_dir().unwrap_or(String::new());
        let rcwd = if cwd.len() != 0 {
            loader::real_path_of(&cwd)
        } else {
            String::new()
        };
        for m in 0..n {
            let nm = prove_mod_name(p, m, &cwd, &rcwd);
            let h = fnv_cont(FNV_BASIS, &nm);
            by_file.insert(h, m);
            mh_id.push(h);
            mnames.push(nm);
        }
    }
    let mut body_h = Vector::<u64>::new();
    let mut contract_h = Vector::<u64>::new();
    let mut mod_contract_h = Vector::<u64>::new();
    let mut mod_shell_h = Vector::<u64>::new();
    let mut mod_clo_body_h = Vector::<u64>::new();
    let mut shell_h_map = Map::<u64, u64>::new();
    let mut std_contract_h = Map::<u64, u64>::new();
    let mut pre_n: usize = 0;
    if cache && p.carry.prove_mh.len() > 0 && p.carry.prove_mh.len() <= n {
        let cand = p.carry.prove_mh.len();
        let mut ok_pre = true;
        for m in 0..cand {
            if mh_id[m] != p.carry.prove_mh[m] {
                ok_pre = false;
                break;
            }
        }
        if ok_pre {
            pre_n = cand;
        }
    }
    let sym_map = if cache {
        irch::build_sym_table(p, &mh_id, pre_n)
    } else {
        irch::SymTable::new()
    };
    let mut def_kept = if cache {
        DefKept::from_sym(&sym_map)
    } else {
        DefKept {
            mod_off: Vector::<u32>::new(),
            mod_len: Vector::<u32>::new(),
            slots: Vector::<u32>::new(),
            extra: Map::<u64, u32>::new(),
        }
    };
    if cache {
        let nk = keep.kept.len();
        body_h.resize_default(nk);
        contract_h.resize_default(nk);
        if nk != 0 {
            let mut mod_ix = Vector::<usize>::with_capacity(n);
            for _m in 0..n {
                mod_ix.push(usize::MAX);
            }
            let mut buckets = Vector::<Vector<usize>>::new();
            for k in 0..nk {
                let bm = keep.kept.at(k).module as usize;
                let mut bi = mod_ix[bm];
                if bi == usize::MAX || buckets.at(bi).len() >= 64 {
                    bi = buckets.len();
                    mod_ix.set(bm, bi);
                    buckets.push(Vector::<usize>::new());
                }
                buckets.index_mut(bi).push(k);
            }
            let mut hctx = ProveHashCtx {
                p: p,
                keep: keep,
                mh_id: &mh_id,
                sym_map: &sym_map,
                buckets: &buckets,
                body_h: body_h.index_mut(0),
                contract_h: contract_h.index_mut(0),
            };
            let mut hg = sch::Jobs::independent(buckets.len());
            for j in 0..buckets.len() {
                hg.cost.set(j, buckets.at(j).len() as u64);
            }
            hg.sort_cost = true;
            sch::run_jobs_workers(&mut hg, p.jobs, prove_hash_job_w, &mut hctx, null);
        }
        mod_contract_h.resize_default(n);
        mod_shell_h.resize_default(n);
        mod_clo_body_h.resize_default(n);
        for k in 0..nk {
            let owner = keep.kept.at(k).owner;
            let om = owner.module as usize;
            let bh = body_h[k];
            let ch_v = contract_h[k];
            let dk = owner.module as u64 << 32 | owner.node as u64;
            if (owner.node & NODE_BODY) == 0 {
                def_kept.set(dk, k as u32);
                if om < n && p.modules.at(om).has_ast {
                    let a = p.module_ast_const(owner.module);
                    if a.past_decls(owner.node) && a.valid(owner.node) && a.at_const(owner.node).kind != NodeKind::NODE_FUNCTION {
                        mod_clo_body_h.set(om, mod_clo_body_h[om].wrapping_add(ch::splitmix(bh ^ 0x434C4F5F3031u64)));
                    }
                }
            } else if om < n {
                mod_clo_body_h.set(om, mod_clo_body_h[om].wrapping_add(ch::splitmix(bh ^ 0x434C4F5F3031u64)));
            }
            if ch_v != 0 && om < n {
                if p.in_std(om) || in_std_tree(p, om) {
                    std_contract_h.insert(dk, ch_v);
                } else {
                    let sk0 = sym_map.get(om, owner.node);
                    let sk = if sk0 != 0 {
                        sk0
                    } else {
                        skey_mix(mh_id[om], owner.node)
                    };
                    let mh = ch::splitmix(sk ^ ch_v ^ 0x434F4E545F3031u64);
                    mod_contract_h.set(om, mod_contract_h[om].wrapping_add(mh));
                }
            }
        }
        let mut shell_start: usize = 0;
        if pre_n > 0 && p.carry.prove_shell_h.len() == pre_n {
            for m in 0..pre_n {
                mod_shell_h.set(m, p.carry.prove_shell_h[m]);
            }
            let mut si: usize = 0;
            while si + 1 < p.carry.prove_shells.len() {
                shell_h_map.insert(p.carry.prove_shells[si], p.carry.prove_shells[si + 1]);
                si += 2;
            }
            shell_start = pre_n;
        }
        let mut seen_sh = Set::<NodeId>::new();
        for m in shell_start..n {
            if !p.modules.at(m).has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            if a.contracts.len() == 0 {
                continue;
            }
            seen_sh.clear();
            let mut tcache = Map::<u32, u64>::new();
            for j in 0..a.contracts.len() {
                let o = a.contracts.at(j).owner;
                if (o & NODE_BODY) != 0 || a.at_const(o).kind != NodeKind::NODE_FUNCTION || a.ext(o).function.body != NODE_NONE {
                    continue;
                }
                if seen_sh.contains(&o) {
                    continue;
                }
                seen_sh.insert(o);
                let mut lw = irl::Lowerer::new(p, m as ModuleId, o);
                if !lw.lower_fn(o) {
                    continue;
                }
                let sh_h = irch::body_hash(p, &lw.body, &mh_id, &sym_map, &mut tcache);
                let sk_dk = m as u64 << 32 | o as u64;
                shell_h_map.insert(sk_dk, sh_h);
                let sk0 = sym_map.get(m, o);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[m], o)
                };
                let mh = ch::splitmix(sk ^ sh_h ^ 0x5348454C4C5F3031u64);
                mod_shell_h.set(m, mod_shell_h[m].wrapping_add(mh));
            }
        }
    }
    let mut bc_h = Vector::<u64>::new();
    if cache && n != 0 {
        bc_h.resize_default(n);
        if p.jobs > 1 && n > 1 {
            let mut bctx = ProveBcHashCtx { p: p, out: bc_h.index_mut(0) };
            let mut bg = sch::Jobs::independent(n);
            sch::run_jobs_workers(&mut bg, p.jobs, prove_bc_hash_w, &mut bctx, null);
        } else {
            for m in 0..n {
                bc_h.set(m, bc_var_hash(p, m));
            }
        }
    }
    let mut item_base = Vector::<u64>::new();
    let mut keys = if cache {
        prove_keys(
            p,
            keep,
            target,
            sh,
            &mh_id,
            &sym_map,
            &omi,
            &mod_contract_h,
            &mod_shell_h,
            &bc_h,
            pre_n,
            &mut item_base,
        )
    } else {
        Vector::<u64>::new()
    };
    let (fkeys, fok) = if cache {
        std_full_keys(p, target, &mh_id, &mod_shell_h, &bc_h)
    } else {
        (Vector::<u64>::new(), Vector::<bool>::new())
    };
    if cache {
        if ws_cfg != null && (p.cg & bman::CG_FAST_MATH) == 0 {
            unsafe {
                (*ws_cfg).prove_base_k = keys.clone();
                (*ws_cfg).prove_std_ch = std_contract_h.clone();
            }
        }
        let mut members = Map::<u32, u64>::new();
        for k in 0..keep.kept.len() {
            if k < comp.len() && comp[k] != recur::NONE {
                let o = keep.kept.at(k).owner;
                let h = ch::splitmix(skey_mix(mh_id[o.module as usize], o.node) ^ body_h[k] ^ 0x632BE59BD9B4E019u64);
                let c = members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                members.insert(comp[k], c.wrapping_add(h));
            }
        }
        let mut seen_sc = Set::<u64>::new();
        let mut sc_raw = Vector::<u8>::new();
        let mut sc_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for k in 0..keep.kept.len() {
            let kb = keep.kept.at(k);
            let m = kb.module as usize;
            let mut h = ch::splitmix(skey_mix(mh_id[kb.owner.module as usize], kb.owner.node) ^ body_h[k]);
            if k < comp.len() && comp[k] != recur::NONE {
                h = h ^ ch::splitmix(members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0));
            }
            if std_contract_h.len() != 0 && kb.nblocks != 0 {
                let b = keep.body_or_unpack(k, &mut sc_raw, &mut sc_body);
                let mut sc: u64 = 0;
                for bi in 0..b.blocks_len() {
                    let t = b.block_ref(bi as u32).term;
                    if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
                        let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
                        if !seen_sc.contains(&ck) {
                            if let Some(sv) = std_contract_h.get(&ck) {
                                seen_sc.insert(ck);
                                sc = sc.wrapping_add(
                                    ch::splitmix(skey_mix(mh_id[t.callee.module as usize], t.callee.node) ^ *sv),
                                );
                            }
                        }
                    }
                }
                if sc != 0 {
                    seen_sc.clear();
                    h = h ^ ch::splitmix(sc ^ 0x5354445F43543031u64);
                }
            }
            keys.set(2 * m, keys[2 * m].wrapping_add(h));
            keys.set(2 * m + 1, keys[2 * m + 1].wrapping_add(ch::splitmix(h ^ 0xC2B2AE3D27D4EB4Fu64)));
        }
    }
    let mut reads = Vector::<Vector<u64>>::with_capacity(n);
    for _m in 0..n {
        reads.push(Vector::<u64>::new());
    }
    let path = if tree_cache {
        build_out_path(&p.gen_root, PROVE_RECORD, "")
    } else {
        String::new()
    };
    if tree_cache {
        let old_raw = loader::read_file(&path).unwrap_or(String::new());
        if let Some(old) = verify_record(&old_raw) {
            let mut have = Map::<u64, u64>::new();
            let mut bad = Set::<u64>::new();
            let mut kreads = Map::<u64, Vector<u64>>::new();
            for line in old.split("\n") {
                if line.len() == 0 || line.starts_with("p ") {
                    continue;
                }
                if line.starts_with("@d ") {
                    let r0 = line.slice(3, line.len());
                    let s0 = r0.find(" ");
                    if s0 < 0 {
                        continue;
                    }
                    let r1 = r0.slice(s0 as usize + 1, r0.len());
                    let s1 = r1.find(" ");
                    if s1 < 0 {
                        continue;
                    }
                    let r2 = r1.slice(s1 as usize + 1, r1.len());
                    let s2 = r2.find(" ");
                    if s2 < 0 {
                        continue;
                    }
                    let file = r2.slice(s2 as usize + 1, r2.len());
                    switch (
                        parse_hex64(r0.slice(0, s0 as usize)),
                        parse_hex64(r1.slice(0, s1 as usize)),
                        parse_hex64(r2.slice(0, s2 as usize))
                    ) {
                        (Some(k1), Some(node), Some(h)) => {
                            let dm = lookup_mod_file(&by_file, &mnames, file);
                            if dm == usize::MAX {
                                bad.insert(k1);
                                continue;
                            }
                            let key = dm as u64 << 32 | node;
                            if !read_holds(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, key, h) {
                                bad.insert(k1);
                            }
                            if let Some(v) = kreads.get_mut(&k1) {
                                v.push(key);
                            } else {
                                let mut v = Vector::<u64>::new();
                                v.push(key);
                                kreads.insert(k1, v);
                            }
                        },
                        _ => {},
                    }
                    continue;
                }
                let f = line.find(" ");
                if f < 0 {
                    continue;
                }
                let at = f as usize;
                switch (parse_hex64(line.slice(0, at)), parse_hex64(line.slice(at + 1, line.len()))) {
                    (Some(a), Some(b)) => {
                        have.insert(a, b);
                    },
                    _ => {},
                }
            }
            for m in 0..n {
                switch have.get(&keys[2 * m]) {
                    Some(b) => skip.set(m, *b == keys[2 * m + 1] && !bad.contains(&keys[2 * m])),
                    None => {},
                }
                if skip[m] {
                    if let Some(v) = kreads.get(&keys[2 * m]) {
                        reads.set(m, v.clone());
                    }
                }
            }
            let mut key_mod = Map::<u64, usize>::new();
            for m in 0..n {
                if skip[m] {
                    key_mod.insert(keys[2 * m], m);
                }
            }
            let mut p_raw = Vector::<u8>::new();
            let mut p_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
            for line in old.split("\n") {
                if !line.starts_with("p ") {
                    continue;
                }
                let r0 = line.slice(2, line.len());
                let s0 = r0.find(" ");
                if s0 < 0 {
                    continue;
                }
                let r1 = r0.slice(s0 as usize + 1, r0.len());
                let s1 = r1.find(" ");
                if s1 < 0 {
                    continue;
                }
                let r2 = r1.slice(s1 as usize + 1, r1.len());
                let s2 = r2.find(" ");
                if s2 < 0 {
                    continue;
                }
                let file = r2.slice(s2 as usize + 1, r2.len());
                switch (
                    parse_hex64(r0.slice(0, s0 as usize)),
                    parse_hex64(r1.slice(0, s1 as usize)),
                    parse_hex64(r2.slice(0, s2 as usize))
                ) {
                    (Some(k1), Some(node), Some(pay)) => {
                        if !key_mod.contains_key(&k1) {
                            continue;
                        }
                        let om = lookup_mod_file(&by_file, &mnames, file);
                        if om == usize::MAX {
                            continue;
                        }
                        if let Some(k) = keep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                            if (*k) as usize < keep.kept.len() && fact_valid(
                                keep.body_or_unpack((*k) as usize, &mut p_raw, &mut p_body),
                                pay,
                            ) {
                                facts.push(*k << 32 | pay);
                            }
                        }
                    },
                    _ => {},
                }
            }
        }
    }
    let shared = shared_wr;
    if shared {
        let mut rec_ms = Vector::<usize>::new();
        let mut rec_paths = Vector::<String>::new();
        for m in 0..n {
            if !skip[m] {
                rec_ms.push(m);
                rec_paths.push(shared_record(p, keys[2 * m], keys[2 * m + 1]));
            }
        }
        let mut r_ok = Vector::<bool>::new();
        let mut r_data = Vector::<Vector<u8>>::new();
        if rec_paths.len() >= 32 && bfs::read_files(&rec_paths, &mut r_ok, &mut r_data) {
            for q in 0..rec_ms.len() {
                if !r_ok[q] {
                    continue;
                }
                let m = rec_ms[q];
                let d = r_data.at(q);
                let raw_s = unsafe str::from_raw(d.as_ptr(), d.len());
                if let Some(text) = verify_record(raw_s) {
                    let mut rs = Vector::<u64>::new();
                    if shared_reads(
                        p,
                        &beh,
                        &def_kept,
                        &body_h,
                        &shell_h_map,
                        &mod_clo_body_h,
                        &by_file,
                        &mnames,
                        text,
                        &mut rs,
                    ) {
                        skip.set(m, true);
                        reads.set(m, rs);
                        shared_facts(keep, &by_file, &mnames, text, facts);
                    }
                }
            }
        } else {
            for q in 0..rec_ms.len() {
                let m = rec_ms[q];
                if let Some(raw_text) = loader::read_file(rec_paths.at(q).as_str()) {
                    if let Some(text) = verify_record(&raw_text) {
                        let mut rs = Vector::<u64>::new();
                        if shared_reads(
                            p,
                            &beh,
                            &def_kept,
                            &body_h,
                            &shell_h_map,
                            &mod_clo_body_h,
                            &by_file,
                            &mnames,
                            text,
                            &mut rs,
                        ) {
                            skip.set(m, true);
                            reads.set(m, rs);
                            shared_facts(keep, &by_file, &mnames, text, facts);
                        }
                    }
                }
            }
        }
    }
    if cache {
        for pass in 0..2 {
            let dir = if pass == 0 {
                p.prove_dir.as_str()
            } else {
                bundled.as_str()
            };
            if dir.len() == 0 {
                continue;
            }
            let mut f_ms = Vector::<usize>::new();
            let mut f_paths = Vector::<String>::new();
            for m in 0..n {
                if !skip[m] && fok[m] {
                    f_ms.push(m);
                    f_paths.push(record_in_dir(dir, fkeys[2 * m], fkeys[2 * m + 1]));
                }
            }
            if f_ms.len() == 0 {
                continue;
            }
            let mut r_ok = Vector::<bool>::new();
            let mut r_data = Vector::<Vector<u8>>::new();
            if f_paths.len() >= 32 && bfs::read_files(&f_paths, &mut r_ok, &mut r_data) {
                for q in 0..f_ms.len() {
                    if !r_ok[q] {
                        continue;
                    }
                    let m = f_ms[q];
                    let d = r_data.at(q);
                    let raw_s = unsafe str::from_raw(d.as_ptr(), d.len());
                    if let Some(text) = verify_record(raw_s) {
                        skip.set(m, true);
                        shared_facts(keep, &by_file, &mnames, text, facts);
                    }
                }
            } else {
                for q in 0..f_ms.len() {
                    let m = f_ms[q];
                    if let Some(raw_text) = loader::read_file(f_paths.at(q).as_str()) {
                        if let Some(text) = verify_record(&raw_text) {
                            skip.set(m, true);
                            shared_facts(keep, &by_file, &mnames, text, facts);
                        }
                    }
                }
            }
        }
    }
    let nk = keep.kept.len();
    let mut any_unskipped = false;
    for m in 0..n {
        if !skip[m] {
            any_unskipped = true;
            break;
        }
    }
    let use_item_cache = tree_cache && any_unskipped && p.proof_only.len() == 0 && !full_std_only && nk != 0;
    let mut skip_body = Vector::<bool>::new();
    let mut item_elig = Vector::<bool>::new();
    let mut item_k1 = Vector::<u64>::new();
    let mut item_k2 = Vector::<u64>::new();
    let mut item_reads = Vector::<Vector<u64>>::new();
    let mut item_facts = Vector::<u64>::new();
    let mut item_hits: usize = 0;
    let mut item_total: usize = 0;
    if use_item_cache {
        skip_body.resize_default(nk);
        item_elig.resize_default(nk);
        item_k1.resize_default(nk);
        item_k2.resize_default(nk);
        item_reads.reserve(nk);
        for _k in 0..nk {
            item_reads.push(Vector::<u64>::new());
        }
        let mut scc_members = Map::<u32, u64>::new();
        for k in 0..nk {
            if k < comp.len() && comp[k] != recur::NONE {
                let o = keep.kept.at(k).owner;
                let sk0 = sym_map.get(o.module as usize, o.node);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[o.module as usize], o.node)
                };
                let h = ch::splitmix(sk ^ body_h[k] ^ contract_h[k].rotate_left(19) ^ 0x632BE59BD9B4E019u64);
                let c = scc_members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                scc_members.insert(comp[k], c.wrapping_add(h));
            }
        }
        if p.jobs > 1 && nk >= 128 {
            let mut ik_buckets = Vector::<Vector<usize>>::new();
            let mut cur_b = Vector::<usize>::with_capacity(64);
            for k in 0..nk {
                let kb = keep.kept.at(k);
                if kb.nblocks == 0 || skip[kb.module as usize] {
                    continue;
                }
                cur_b.push(k);
                if cur_b.len() >= 64 {
                    ik_buckets.push(replace(&mut cur_b, Vector::<usize>::with_capacity(64)));
                }
            }
            if cur_b.len() != 0 {
                ik_buckets.push(cur_b);
            }
            if ik_buckets.len() != 0 {
                let mut ikctx = ProveItemKeyCtx {
                    p: p,
                    keep: keep,
                    comp: comp,
                    skip: &skip,
                    mh_id: &mh_id,
                    sym_map: &sym_map,
                    beh: &beh,
                    dk_idx: &def_kept,
                    body_h: &body_h,
                    contract_h: &contract_h,
                    shell_h_map: &shell_h_map,
                    scc_members: &scc_members,
                    item_base: &item_base,
                    buckets: &ik_buckets,
                    item_elig: item_elig.index_mut(0),
                    item_k1: item_k1.index_mut(0),
                    item_k2: item_k2.index_mut(0),
                };
                let mut ikg = sch::Jobs::independent(ik_buckets.len());
                sch::run_jobs_workers(&mut ikg, p.jobs, prove_item_key_w, &mut ikctx, null);
            }
            for k in 0..nk {
                if item_elig[k] {
                    item_total += 1;
                }
            }
        } else {
            let mut spec_memo = Map::<u64, u64>::new();
            let mut refs = Vector::<DefId>::new();
            let mut ref_dks = Vector::<u64>::new();
            let mut raw_buf = Vector::<u8>::new();
            let mut scratch_b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
            for k in 0..nk {
                let mut k1: u64 = 0;
                let mut k2: u64 = 0;
                if prove_item_key_one(
                    p,
                    keep,
                    comp,
                    &skip,
                    &mh_id,
                    &sym_map,
                    &beh,
                    &def_kept,
                    &body_h,
                    &contract_h,
                    &shell_h_map,
                    &scc_members,
                    &item_base,
                    &mut spec_memo,
                    &mut refs,
                    &mut ref_dks,
                    &mut raw_buf,
                    &mut scratch_b,
                    k,
                    &mut k1,
                    &mut k2,
                ) {
                    item_total += 1;
                    item_elig.set(k, true);
                    item_k1.set(k, k1);
                    item_k2.set(k, k2);
                }
            }
        }
        let mut k1_to_k = Map::<u64, usize>::new();
        let mut k1_built = false;
        let mut sym_to_def = Map::<u64, u64>::new();
        let mut sym_rev_built = false;
        let mut cfh_memo = Map::<u64, u64>::new();
        let mut i_paths = Vector::<String>::new();
        for m in 0..n {
            if !skip[m] {
                i_paths.push(prove_items_mod_path(&p.gen_root, mh_id[m]));
            }
        }
        let mut i_ok = Vector::<bool>::new();
        let mut i_data = Vector::<Vector<u8>>::new();
        let i_batched = i_paths.len() >= 32 && bfs::read_files(&i_paths, &mut i_ok, &mut i_data);
        let mut i_pos: usize = 0;
        let mut i_raw = Vector::<u8>::new();
        let mut i_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for m in 0..n {
            if skip[m] {
                continue;
            }
            let cur_pos = i_pos;
            i_pos += 1;
            let mut held_raw = String::new();
            let raw_slice = if i_batched {
                if !i_ok[cur_pos] {
                    continue;
                }
                let d = i_data.at(cur_pos);
                unsafe str::from_raw(d.as_ptr(), d.len())
            } else {
                held_raw = loader::read_file(i_paths.at(cur_pos).as_str()).unwrap_or(String::new());
                held_raw.as_str()
            };
            if let Some(old_items) = verify_record(raw_slice) {
                if !k1_built {
                    k1_built = true;
                    for k in 0..nk {
                        if item_elig[k] {
                            k1_to_k.insert(item_k1[k], k);
                        }
                    }
                }
                let mut active = false;
                let mut cur_k: usize = 0;
                let mut cur_bad = false;
                let mut cur_reads = Vector::<u64>::new();
                let mut cur_facts = Vector::<u64>::new();
                for line in old_items.split("\n") {
                    if line.len() == 0 {
                        continue;
                    }
                    if line.starts_with("i ") {
                        if active && !cur_bad {
                            commit_prove_item(
                                keep,
                                cur_k,
                                &mut i_raw,
                                &mut i_body,
                                &mut cur_reads,
                                &cur_facts,
                                &mut skip_body,
                                &mut item_hits,
                                &mut item_reads,
                                facts,
                                &mut item_facts,
                            );
                        }
                        active = false;
                        cur_bad = false;
                        cur_reads.clear_copy();
                        cur_facts.clear_copy();
                        let r0 = line.slice(2, line.len());
                        let s0 = r0.find(" ");
                        if s0 < 0 {
                            continue;
                        }
                        switch (parse_hex64(r0.slice(0, s0 as usize)), parse_hex64(r0.slice(s0 as usize + 1, r0.len()))) {
                            (Some(k1), Some(k2)) => {
                                if let Some(k) = k1_to_k.get(&k1) {
                                    if keep.kept.at(*k).module as usize == m && item_k2[*k] == k2 {
                                        active = true;
                                        cur_k = *k;
                                    }
                                }
                            },
                            _ => {},
                        }
                    } else if active && !cur_bad && line.starts_with("@id ") {
                        let r1 = line.slice(4, line.len());
                        if r1.starts_with("s ") {
                            let t0 = r1.slice(2, r1.len());
                            let sp = t0.find(" ");
                            if sp < 0 {
                                cur_bad = true;
                                continue;
                            }
                            if !sym_rev_built {
                                sym_to_def = sym_map.build_rev();
                                sym_rev_built = true;
                            }
                            switch (
                                parse_hex64(t0.slice(0, sp as usize)),
                                parse_hex64(t0.slice(sp as usize + 1, t0.len()))
                            ) {
                                (Some(dep_sym), Some(h)) => {
                                    if let Some(dk) = sym_to_def.get(&dep_sym) {
                                        let cur_h = item_read_hash(
                                            p,
                                            &beh,
                                            &def_kept,
                                            &body_h,
                                            &shell_h_map,
                                            &mod_clo_body_h,
                                            &sym_map,
                                            &mut cfh_memo,
                                            *dk,
                                        );
                                        if h == 0 || cur_h != h {
                                            cur_bad = true;
                                        } else {
                                            cur_reads.push(*dk);
                                        }
                                    } else {
                                        cur_bad = true;
                                    }
                                },
                                _ => {
                                    cur_bad = true;
                                },
                            }
                        } else if r1.starts_with("n ") {
                            let t0 = r1.slice(2, r1.len());
                            let sp0 = t0.find(" ");
                            if sp0 < 0 {
                                cur_bad = true;
                                continue;
                            }
                            let t1 = t0.slice(sp0 as usize + 1, t0.len());
                            let sp1 = t1.find(" ");
                            if sp1 < 0 {
                                cur_bad = true;
                                continue;
                            }
                            let file = t1.slice(sp1 as usize + 1, t1.len());
                            switch (parse_hex64(t0.slice(0, sp0 as usize)), parse_hex64(t1.slice(0, sp1 as usize))) {
                                (Some(node), Some(h)) => {
                                    let dm = lookup_mod_file(&by_file, &mnames, file);
                                    if dm == usize::MAX {
                                        cur_bad = true;
                                        continue;
                                    }
                                    let dk = dm as u64 << 32 | node;
                                    let cur_h = item_read_hash(
                                        p,
                                        &beh,
                                        &def_kept,
                                        &body_h,
                                        &shell_h_map,
                                        &mod_clo_body_h,
                                        &sym_map,
                                        &mut cfh_memo,
                                        dk,
                                    );
                                    if h == 0 || cur_h != h {
                                        cur_bad = true;
                                    } else {
                                        cur_reads.push(dk);
                                    }
                                },
                                _ => {
                                    cur_bad = true;
                                },
                            }
                        } else {
                            cur_bad = true;
                        }
                    } else if active && !cur_bad && line.starts_with("ip ") {
                        if let Some(pay) = parse_hex64(line.slice(3, line.len())) {
                            cur_facts.push(pay);
                        }
                    }
                }
                if active && !cur_bad {
                    commit_prove_item(
                        keep,
                        cur_k,
                        &mut i_raw,
                        &mut i_body,
                        &mut cur_reads,
                        &cur_facts,
                        &mut skip_body,
                        &mut item_hits,
                        &mut item_reads,
                        facts,
                        &mut item_facts,
                    );
                }
            }
        }
    }
    let mut held = Vector::<bool>::with_capacity(n);
    held.resize_default(n);
    let mut fresh = Vector::<u64>::new();
    let mut walked = Vector::<Vector<u64>>::new();
    let mut body_reads = Vector::<Vector<u64>>::new();
    let mut body_held = Vector::<bool>::new();
    let mut warned: u32 = 0;
    let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
    let sb_slice: []bool = if use_item_cache {
        skip_body.as_slice()
    } else {
        skip_body.as_slice()[0..0]
    };
    let ok = run_prove_kept(
        p,
        keep,
        comp,
        &skip,
        sb_slice,
        omi_opt,
        &mut held,
        &mut fresh,
        &mut walked,
        use_item_cache,
        &mut body_reads,
        &mut body_held,
        &mut warned,
        &mut pl,
    );
    for m in 0..n {
        if !skip[m] && m < walked.len() {
            let mut own = Vector::<u64>::new();
            for j in 0..walked[m].len() {
                let r = walked[m][j];
                if (r >> 32) as usize != m || (r & 0xFFFFFFFF) as NodeId == NODE_NONE {
                    own.push(r);
                }
            }
            if use_item_cache && item_hits != 0 {
                for k in 0..nk {
                    if skip_body[k] && keep.kept.at(k).module as usize == m {
                        let ir = item_reads.at(k);
                        for j in 0..ir.len() {
                            let r = ir[j];
                            if (r >> 32) as usize != m || (r & 0xFFFFFFFF) as NodeId == NODE_NONE {
                                own.push(r);
                            }
                        }
                    }
                }
                if own.len() > 1 {
                    own.sort();
                    own.dedup();
                }
            }
            reads.set(m, own);
        }
    }
    if tstat {
        let mut nh: u32 = 0;
        for m in 0..n {
            nh += skip[m] as u32;
        }
        eprint("prove: {} to prove, {} from the proof record, {} workers\n", n - nh as usize, nh, p.jobs);
        if use_item_cache && item_total != 0 {
            eprint("prove items: {} to prove, {} from the item cache\n", item_total - item_hits, item_hits);
        }
    }
    if use_item_cache {
        let mut kf_all = Vector::<u64>::with_capacity(item_facts.len() + fresh.len());
        for j in 0..item_facts.len() + fresh.len() {
            let f = if j < item_facts.len() {
                item_facts[j]
            } else {
                fresh[j - item_facts.len()]
            };
            let k = (f >> 32) as usize;
            if k < nk && item_elig[k] && (skip_body[k] || k < body_held.len() && body_held[k]) {
                kf_all.push(f);
            }
        }
        if kf_all.len() > 1 {
            kf_all.sort();
        }
        let mut by_mod = Vector::<Vector<usize>>::with_capacity(n);
        for _m in 0..n {
            by_mod.push(Vector::<usize>::new());
        }
        for k in 0..nk {
            if item_elig[k] && (skip_body[k] || k < body_held.len() && body_held[k]) {
                by_mod.index_mut(keep.kept.at(k).module as usize).push(k);
            }
        }
        let mut write_mods = Vector::<usize>::new();
        for m in 0..n {
            if !skip[m] && by_mod.at(m).len() != 0 {
                write_mods.push(m);
            }
        }
        if write_mods.len() != 0 {
            mkdir_p(&p.gen_root);
            let nw = if p.jobs > 1 && write_mods.len() > 1 {
                (p.jobs as usize).min(write_mods.len())
            } else {
                1usize
            };
            let mut memos = Vector::<Map<u64, u64>>::with_capacity(nw);
            for _w in 0..nw {
                memos.push(Map::<u64, u64>::new());
            }
            let mut wctx = ProveItemWriteCtx {
                p: p,
                keep: keep,
                beh: &beh,
                def_kept: &def_kept,
                body_h: &body_h,
                shell_h_map: &shell_h_map,
                mod_clo_body_h: &mod_clo_body_h,
                sym_map: &sym_map,
                mnames: &mnames,
                mh_id: &mh_id,
                item_k1: &item_k1,
                item_k2: &item_k2,
                skip_body: &skip_body,
                item_reads: &item_reads,
                body_reads: &body_reads,
                kf_all: &kf_all,
                by_mod: by_mod.index_mut(0),
                mods: &write_mods,
                memos: memos.index_mut(0),
            };
            if nw > 1 {
                let mut wg = sch::Jobs::independent(write_mods.len());
                sch::run_jobs_workers(&mut wg, nw as u32, prove_item_write_w, &mut wctx, null);
            } else {
                let mut rds_sym = Vector::<u64>::new();
                for wi in 0..write_mods.len() {
                    prove_item_write_one(&wctx, write_mods[wi], memos.index_mut(0), &mut rds_sym);
                }
            }
        }
    }
    let mut rh_memo = Map::<u64, u64>::new();
    if tree_cache {
        let mut est_out: usize = n * 48 + (facts.len() + fresh.len()) * 96;
        for m in 0..n {
            if held[m] {
                est_out += reads[m].len() * 80;
            }
        }
        let mut out = String::with_capacity(est_out);
        let mut mord = Vector::<usize>::with_capacity(n);
        for m in 0..n {
            if held[m] {
                mord.push(m);
            }
        }
        mord.sort_by(
            |a: &usize, b: &usize| {
                let sa = mnames.at(*a).as_str();
                let sb = mnames.at(*b).as_str();
                return if sa < sb {
                    -1
                } else if sa > sb {
                    1
                } else {
                    0
                };
            },
        );
        let mut dlines = Vector::<String>::new();
        for mi in 0..mord.len() {
            let m = mord[mi];
            push_hex64(&mut out, keys[2 * m]);
            out.push_byte(b' ');
            push_hex64(&mut out, keys[2 * m + 1]);
            out.push_byte(b'\n');
            dlines.truncate(0);
            for j in 0..reads[m].len() {
                let r = reads[m][j];
                let rh = if let Some(v) = rh_memo.get(&r) {
                    *v
                } else {
                    let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                    rh_memo.insert(r, v);
                    v
                };
                let mut dl = String::with_capacity(64);
                dl.push_str("@d ");
                push_hex64(&mut dl, keys[2 * m]);
                dl.push_byte(b' ');
                push_hex64(&mut dl, r & 0xFFFFFFFF);
                dl.push_byte(b' ');
                push_hex64(&mut dl, rh);
                dl.push_byte(b' ');
                dl.push_str(mnames.at((r >> 32) as usize).as_str());
                dlines.push(dl);
            }
            dlines.sort();
            for j in 0..dlines.len() {
                out.push_str(dlines.at(j).as_str());
                out.push_byte(b'\n');
            }
        }
        let mut plines = Vector::<String>::with_capacity(facts.len() + fresh.len());
        for j in 0..facts.len() + fresh.len() {
            let f = if j < facts.len() {
                facts[j]
            } else {
                fresh[j - facts.len()]
            };
            let kb = keep.kept.at((f >> 32) as usize);
            if held[kb.module as usize] {
                plines.push(
                    format(
                        "p {:x} {:x} {:x} {}",
                        keys[2 * kb.module as usize],
                        kb.owner.node,
                        f & 0xFFFFFFFFu64,
                        mnames.at(kb.owner.module as usize).as_str(),
                    ),
                );
            }
        }
        plines.sort();
        for q in 0..plines.len() {
            out.push_str(plines.at(q).as_str());
            out.push_byte(b'\n');
        }
        seal_record(&mut out);
        mkdir_p(&p.gen_root);
        let _ = write_file_atomic(&path, &out);
    }
    if shared {
        let mut lines = Vector::<Vector<String>>::with_capacity(n);
        for _m in 0..n {
            lines.push(Vector::<String>::new());
        }
        for j in 0..item_facts.len() + fresh.len() {
            let f = if j < item_facts.len() {
                item_facts[j]
            } else {
                fresh[j - item_facts.len()]
            };
            let kb = keep.kept.at((f >> 32) as usize);
            lines.index_mut(kb.module as usize).push(
                format("{:x} {:x} {}", kb.owner.node, f & 0xFFFFFFFFu64, mnames.at(kb.owner.module as usize).as_str()),
            );
        }
        mkdir_p(&p.prove_dir);
        let mut dlines = Vector::<String>::new();
        let mut n_wr: usize = 0;
        for m in 0..n {
            if held[m] && !skip[m] {
                n_wr += 1;
            }
        }
        let use_bfs = n_wr >= 32 && bfs::active();
        let mut w_tmps = Vector::<String>::new();
        let mut w_dsts = Vector::<String>::new();
        let mut w_bodies = Vector::<String>::new();
        for m in 0..n {
            if held[m] && !skip[m] {
                lines.index_mut(m).sort();
                let write_full = fok[m] && !p.bc_lazy(m);
                if write_full {
                    let mut fbody = String::new();
                    for q in 0..lines[m].len() {
                        fbody.push_str(lines[m].at(q).as_str());
                        fbody.push_byte(b'\n');
                    }
                    seal_record(&mut fbody);
                    let frec = shared_record(p, fkeys[2 * m], fkeys[2 * m + 1]);
                    if use_bfs {
                        w_tmps.push(tmp_of(&frec));
                        w_dsts.push(frec);
                        w_bodies.push(fbody);
                    } else {
                        let _ = write_file_atomic(&frec, &fbody);
                    }
                }
                if full_std_only {
                    continue;
                }
                dlines.truncate(0);
                for j in 0..reads[m].len() {
                    let r = reads[m][j];
                    let rh = if let Some(v) = rh_memo.get(&r) {
                        *v
                    } else {
                        let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                        rh_memo.insert(r, v);
                        v
                    };
                    let mut dl = String::with_capacity(56);
                    dl.push_str("@d ");
                    push_hex64(&mut dl, r & 0xFFFFFFFF);
                    dl.push_byte(b' ');
                    push_hex64(&mut dl, rh);
                    dl.push_byte(b' ');
                    dl.push_str(mnames.at((r >> 32) as usize).as_str());
                    dlines.push(dl);
                }
                dlines.sort();
                let mut body = String::new();
                for j in 0..dlines.len() {
                    body.push_str(dlines.at(j).as_str());
                    body.push_byte(b'\n');
                }
                for q in 0..lines[m].len() {
                    body.push_str(lines[m].at(q).as_str());
                    body.push_byte(b'\n');
                }
                seal_record(&mut body);
                let rec = shared_record(p, keys[2 * m], keys[2 * m + 1]);
                if use_bfs {
                    w_tmps.push(tmp_of(&rec));
                    w_dsts.push(rec);
                    w_bodies.push(body);
                } else {
                    let _ = write_file_atomic(&rec, &body);
                }
            }
        }
        if use_bfs && w_dsts.len() != 0 {
            if w_dsts.len() >= 32 {
                let mut w_ptrs = Vector::<usize>::with_capacity(w_dsts.len());
                let mut w_lens = Vector::<usize>::with_capacity(w_dsts.len());
                for q in 0..w_bodies.len() {
                    w_ptrs.push(w_bodies.at(q).as_str().ptr() as usize);
                    w_lens.push(w_bodies.at(q).len());
                }
                let mut w_ok = Vector::<bool>::new();
                let _ = bfs::write_files_atomic(&w_tmps, &w_dsts, &w_ptrs, &w_lens, &mut w_ok);
            } else {
                for q in 0..w_dsts.len() {
                    let _ = write_file_atomic(w_dsts.at(q).as_str(), w_bodies.at(q).as_str());
                }
            }
        }
    }
    if ok {
        facts.extend_copy(&fresh);
        if ws_cfg != null {
            for m in 0..n {
                for j in 0..reads[m].len() {
                    let r = reads[m][j];
                    if (r >> 32) as usize != m {
                        unsafe (*ws_cfg).prove_xmod.insert(r);
                        if cache {
                            let rh = if let Some(v) = rh_memo.get(&r) {
                                *v
                            } else {
                                let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                                rh_memo.insert(r, v);
                                v
                            };
                            if rh != 0 {
                                unsafe (*ws_cfg).prove_read_h.insert(r, rh);
                            }
                        }
                    }
                }
            }
        }
    } else {
        facts.clear();
    }
    return ok;
}

fn shared_reads(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    by_file: &Map<u64, usize>,
    mnames: &Vector<String>,
    text: str,
    out: &mut Vector<u64>,
) bool {
    for line in text.split("\n") {
        if !line.starts_with("@d ") {
            continue;
        }
        let rest = line.slice(3, line.len());
        let a = rest.find(" ");
        if a < 0 {
            return false;
        }
        let r2 = rest.slice(a as usize + 1, rest.len());
        let b = r2.find(" ");
        if b < 0 {
            return false;
        }
        let file = r2.slice(b as usize + 1, r2.len());
        let m = lookup_mod_file(by_file, mnames, file);
        if m == usize::MAX {
            return false;
        }
        switch (parse_hex64(rest.slice(0, a as usize)), parse_hex64(r2.slice(0, b as usize))) {
            (Some(node), Some(h)) => {
                let key = m as u64 << 32 | node;
                if !read_holds(p, beh, dk_idx, body_h, shh, cloh, key, h) {
                    return false;
                }
                out.push(key);
            },
            _ => {
                return false;
            },
        }
    }
    return true;
}

fn record_in_dir(dir: str, k1: u64, k2: u64) String {
    return loader::join2(dir, format("{:x}-{:x}", k1, k2).as_str());
}

pub(module) fn shared_record(p: &loader::Package, k1: u64, k2: u64) String {
    return record_in_dir(&p.prove_dir, k1, k2);
}

pub(module) const fn fact_valid(b: &irc::CoreBody, v: u64) bool {
    if v > 0xFFFFFFFFu64 {
        return false;
    }
    let p = v as u32;
    if (p & irc::FACT_CALL_BOUNDS) != 0 {
        let bi = (p & irc::FACT_CALL_MASK) as usize;
        return bi < b.blocks_len() && b.block(bi as u32).term.kind == irc::TM_CALL;
    }
    let tag = p & irc::FACT_TAG_MASK;
    if tag == 0 {
        return p as usize < b.rvalues_len();
    }
    let val = p & irc::FACT_VAL_MASK;
    if tag == irc::FACT_SW_DEAD {
        let bi = (val >> 8) as usize;
        let arm = val & 0xFF;
        if bi >= b.blocks_len() {
            return false;
        }
        let tk = b.block(bi as u32).term.kind;
        if arm == irc::FACT_ASSERT_ARM {
            return tk == irc::TM_ASSERT;
        }
        return tk == irc::TM_SWITCH && (arm == irc::FACT_DFLT_ARM || arm < b.block(bi as u32).term.sw_len);
    }
    if tag == irc::FACT_ARITH_NUW || tag == irc::FACT_ARITH_NSW || tag == irc::FACT_DIV_EXACT {
        return val as usize < b.rvalues_len();
    }
    if tag == irc::FACT_BODY_FLAGS {
        return val <= irc::BF_TOTAL as u32;
    }
    if tag == irc::FACT_FLOAT_LOCAL {
        let idx = (val & 0x00FFFFFF) as usize;
        return idx < b.locals_len();
    }
    if tag == irc::FACT_FLOAT_RV {
        let idx = (val & 0x00FFFFFF) as usize;
        return idx < b.rvalues_len();
    }
    return false;
}

pub(module) fn shared_facts(
    keep: &irl::Keep,
    by_file: &Map<u64, usize>,
    mnames: &Vector<String>,
    text: str,
    facts: &mut Vector<u64>,
) {
    let mut s_raw = Vector::<u8>::new();
    let mut s_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for line in text.split("\n") {
        if line.len() == 0 || line.starts_with("@") {
            continue;
        }
        let a = line.find(" ");
        if a < 0 {
            continue;
        }
        let rest = line.slice(a as usize + 1, line.len());
        let b = rest.find(" ");
        if b < 0 {
            continue;
        }
        let file = rest.slice(b as usize + 1, rest.len());
        let om = lookup_mod_file(by_file, mnames, file);
        if om == usize::MAX {
            continue;
        }
        switch (parse_hex64(line.slice(0, a as usize)), parse_hex64(rest.slice(0, b as usize))) {
            (Some(node), Some(pay)) => {
                if let Some(k) = keep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                    if (*k) as usize < keep.kept.len() && fact_valid(
                        keep.body_or_unpack((*k) as usize, &mut s_raw, &mut s_body),
                        pay,
                    ) {
                        facts.push(*k << 32 | pay);
                    }
                }
            },
            _ => {},
        }
    }
}

pub(package) fn skip_kept_contracts(p: &loader::Package, keep: &mut irl::Keep, keep_pats: bool) {
    let ptr32 = lay::target_for(p.arch).ptr == 4;
    let mut inv_cache = Map::<usize, Vector<irc::FieldFact>>::new();
    let mut any_struct_inv = false;
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        for m in 0..p.modules.len() {
            if !p.modules.at(m).has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for j in 0..a.contracts.len() {
                let o = a.contracts.at(j).owner;
                if (o & NODE_BODY) == 0 && a.at_const(o).kind == NodeKind::NODE_STRUCT {
                    any_struct_inv = true;
                    break;
                }
            }
            if any_struct_inv {
                break;
            }
        }
    }
    let mut raw1 = Vector::<u8>::new();
    let mut scratch1 = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    let sp = keep.spill_mut_ptr();
    let sp_c = sp as *const irp::SpillFile;
    for k in 0..keep.kept.len() {
        let kb = keep.kept.at(k);
        let req = req_ast_def(p, kb.owner, kb.module);
        let has_c = kb.has_contracts();
        if !has_c && (req == null || !any_struct_inv) {
            continue;
        }
        let mut dirty = false;
        if has_c {
            let b_mut = keep.kept.index_mut(k).ensure_unpacked(sp_c, &mut raw1);
            if req != null {
                note_kept_owns_disjoint(p, b_mut);
                note_kept_wide_ranges(p, b_mut);
            }
            let keep_checks = p.contract_checks_run(b_mut.module);
            ir_ct::skip_contracts(b_mut, keep_checks, keep_pats, req, ptr32);
            dirty = true;
        }
        if req != null && any_struct_inv {
            if extract_kept_struct_invs(p, keep, k, &mut inv_cache, &mut raw1, &mut scratch1) {
                dirty = true;
            }
        }
        if dirty {
            keep.kept.index_mut(k).repack_or_spill(sp, &mut raw1);
        }
    }
    for k in 0..keep.kept.len() {
        let ow = keep.kept.at(k).owner;
        let km = keep.kept.at(k).module;
        let req = req_ast_def(p, ow, km);
        if req == null {
            continue;
        }
        let oa = p.module_ast_const(ow.module);
        let (cs, ce) = oa.contracts_of(ow.node);
        let mut has_own_req = false;
        for j in cs..ce {
            let ck = oa.contracts.at(j as usize).kind;
            if ck == ast::CT_REQUIRES || ck == ast::CT_ENSURES || ck == ast::CT_PANICS {
                has_own_req = true;
                break;
            }
        }
        if has_own_req {
            continue;
        }
        let rt = refines_target_of(p, ow);
        if rt.node == NODE_NONE {
            continue;
        }
        let tkey = skey_mix(0, rt.module as u64 << 32 | rt.node as u64);
        let tix = switch keep.ix.get(&tkey) {
            Some(v) => (*v) as usize,
            None => keep.kept.len(),
        };
        if tix >= keep.kept.len() || tix == k {
            continue;
        }
        let tb = keep.body_or_unpack(tix, &mut raw1, &mut scratch1);
        let mut er = Vector::<u64>::new();
        er.extend_copy(&tb.entry_ranges);
        let mut el = Vector::<u64>::new();
        el.extend_copy(&tb.entry_rels);
        let mut efr = Vector::<u64>::new();
        efr.extend_copy(&tb.entry_field_ranges);
        let mut efl = Vector::<u64>::new();
        efl.extend_copy(&tb.entry_field_rels);
        let mut ff = Vector::<irc::FieldFact>::new();
        ff.extend_copy(&tb.field_facts);
        let na = tb.noalias_params;
        let tb_args = tb.args;
        if er.len() == 0 && el.len() == 0 && efr.len() == 0 && efl.len() == 0 && ff.len() == 0 && na == 0 {
            continue;
        }
        let kb_cur = keep.body_or_unpack(k, &mut raw1, &mut scratch1);
        if tb_args != kb_cur.args {
            continue;
        }
        let dst = keep.kept.index_mut(k).ensure_unpacked(sp_c, &mut raw1);
        dst.noalias_params |= na;
        for j in 0..er.len() {
            dst.entry_ranges.push(er[j]);
        }
        for j in 0..el.len() {
            dst.entry_rels.push(el[j]);
        }
        for j in 0..efr.len() {
            dst.entry_field_ranges.push(efr[j]);
        }
        for j in 0..efl.len() {
            dst.entry_field_rels.push(efl[j]);
        }
        for j in 0..ff.len() {
            let f = ff[j];
            let mut dup = false;
            for q in 0..dst.field_facts.len() {
                let d = dst.field_facts[q];
                if d.param == f.param && d.kind == f.kind && d.f1 == f.f1 && d.sub1 == f.sub1 && d.f2 == f.f2 && d.sub2 == f.sub2 && d.val == f.val {
                    dup = true;
                    break;
                }
            }
            if !dup {
                dst.field_facts.push(f);
            }
        }
        keep.kept.index_mut(k).repack_or_spill(sp, &mut raw1);
    }
}

const fn peel_owns_param(b: &irc::CoreBody, bi: irc::BlockId, op: irc::OperandId) u32 {
    let mut cur = op;
    let bk = b.block(bi);
    for _ in 0..4 {
        let o = b.operand(cur);
        if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
            return irc::IR_NONE;
        }
        let pl = b.place(o.data);
        if pl.proj_len != 0 {
            return irc::IR_NONE;
        }
        if pl.base >= b.returns && pl.base < b.returns + b.args {
            return pl.base - b.returns;
        }
        let mut next = irc::IR_NONE;
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind != irc::ST_ASSIGN || b.place(st.place).base != pl.base || b.place(st.place).proj_len != 0 {
                continue;
            }
            if next != irc::IR_NONE {
                return irc::IR_NONE;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == irc::RV_USE || rv.kind == irc::RV_CAST {
                next = rv.a;
            } else {
                return irc::IR_NONE;
            }
        }
        if next == irc::IR_NONE {
            return irc::IR_NONE;
        }
        cur = next;
    }
    return irc::IR_NONE;
}

pub(module) fn note_kept_owns_disjoint(p: &loader::Package, b: &mut irc::CoreBody) {
    let mut bits = Vector::<u64>::new();
    let mut owned_mask: u64 = 0;
    let mut count: u32 = 0;
    for i in 0..b.contracts.len() {
        let ck = b.contracts[i].kind;
        if ck != ast::CT_REQUIRES && ck != ast::CT_INVARIANT && ck != ast::CT_ASSERT {
            continue;
        }
        bits.truncate(0);
        bits.resize_default((b.blocks_len() + 63) / 64);
        irc::site_mark(b, b.contracts[i], &mut bits);
        for bi in 0..b.blocks_len() as u32 {
            if !irc::in_blocks(&bits, bi) {
                continue;
            }
            let tm = b.block(bi).term;
            if tm.kind != irc::TM_CALL || tm.callee.node == NODE_NONE || tm.args_len < 1 {
                continue;
            }
            let cm = tm.callee.module as usize;
            if cm >= p.modules.len() || !p.modules.at(cm).has_ast {
                continue;
            }
            let ca = p.module_ast_const(tm.callee.module);
            let nd = ca.at_const(tm.callee.node);
            if nd.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let nm_sp = ca.at_const(ca.ext_name(tm.callee.node)).span;
            let src = p.modules.at(cm).source.as_str();
            if nm_sp.end as usize > src.len() {
                continue;
            }
            let nm = src.slice(nm_sp.start as usize, nm_sp.end as usize);
            if ck == ast::CT_REQUIRES && (nm == "owns" || nm == "owns_array") {
                let a0 = b.oper_arg(tm.args_start as usize);
                let pi = peel_owns_param(b, bi, a0);
                if pi != irc::IR_NONE && pi < 64 && (owned_mask >> pi as u64 & 1) == 0 {
                    owned_mask |= 1u64 << pi as u64;
                    count += 1;
                }
            } else if tm.proved == irc::CP_NONE && tm.args_len == 1 && tm.dests_len == 1 && (nm == "len" || nm == "cap" || nm == "is_empty") {
                let fd = ca.ext(tm.callee.node).function;
                if fd.is_const() && !fd.is_extern() && !fd.is_ghost() {
                    b.set_term_proved(bi, irc::CP_ASSUME);
                }
            }
        }
    }
    if count >= 2 {
        b.noalias_params |= owned_mask;
    }
}

fn wide_type_kind(p: &loader::Package, m: ModuleId, ty: TypeId) (u8, u32) {
    if ty == TYPE_NONE || !p.modules.at(m as usize).has_ast {
        return (0, 0);
    }
    let a = p.module_ast_const(m);
    let mut y = *a.type_at(ty);
    if y.kind == TypeKind::TYPE_REFERENCE {
        if y.as_data.elem == TYPE_NONE {
            return (0, 0);
        }
        y = *a.type_at(y.as_data.elem);
    }
    if y.kind != TypeKind::TYPE_INSTANCE {
        return (0, 0);
    }
    let it = *a.instance(y.as_data.inst);
    if it.n != 1 || it.module as usize >= p.modules.len() {
        return (0, 0);
    }
    let pth = p.modules.at(it.module as usize).path.as_str();
    if pth != "__std::int" && pth != "std::int" || !p.modules.at(it.module as usize).has_ast {
        return (0, 0);
    }
    let mut wbits: u32 = 0;
    let wy = *a.type_at(it.args[0]);
    if wy.kind == TypeKind::TYPE_CONST && wy.as_data.value > 0 && wy.as_data.value <= 1024 {
        wbits = wy.as_data.value as u32;
    }
    let da = p.module_ast_const(it.module);
    let sp = da.at_const(da.ext_name(it.decl)).as_data.name.text;
    let src = p.modules.at(it.module as usize).source.as_str();
    if sp.end as usize > src.len() {
        return (0, 0);
    }
    let nm = src.slice(sp.start as usize, sp.end as usize);
    if nm == "Int" {
        return (1, wbits);
    }
    if nm == "UInt" {
        return (2, wbits);
    }
    return (0, 0);
}

fn wide_const_val(p: &loader::Package, m: ModuleId, a: &Ast, c: &irc::Constant) (bool, u64, bool, u8) {
    let (wk, wbits) = wide_type_kind(p, m, c.ty);
    if wk == 0 {
        return (false, 0, false, 0);
    }
    if c.kind == irc::CK_INT {
        return (true, c.val as u64, wk == 1, wk);
    }
    if c.kind != irc::CK_WIDE || c.val < 0 || c.val as usize >= a.wide_lits.len() || wbits == 0 {
        return (false, 0, false, 0);
    }
    let w = *a.wide_lits.at(c.val as usize);
    let nlimbs = ((wbits + 63) / 64) as usize;
    if nlimbs == 0 || nlimbs > 16 {
        return (false, 0, false, 0);
    }
    let lo = w.limbs[0];
    if wk == 2 {
        for j in 1..nlimbs {
            if w.limbs[j] != 0 {
                return (false, 0, false, 0);
            }
        }
        return (true, lo, false, wk);
    }
    if lo as i64 >= 0 {
        for j in 1..nlimbs {
            if w.limbs[j] != 0 {
                return (false, 0, false, 0);
            }
        }
        return (true, lo, true, wk);
    }
    for j in 1..nlimbs {
        let expect = if j + 1 == nlimbs && wbits % 64 != 0 {
            (1u64 << (wbits % 64) as u64) - 1
        } else {
            ~0u64
        };
        if w.limbs[j] != expect {
            return (false, 0, false, 0);
        }
    }
    return (true, lo, true, wk);
}

fn wide_callee_name(p: &loader::Package, d: DefId) str {
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast {
        return "";
    }
    let pth = p.modules.at(d.module as usize).path.as_str();
    if pth != "__std::int" && pth != "std::int" {
        return "";
    }
    let ca = p.module_ast_const(d.module);
    if ca.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return "";
    }
    let sp = ca.at_const(ca.ext_name(d.node)).span;
    let src = p.modules.at(d.module as usize).source.as_str();
    if sp.end as usize > src.len() {
        return "";
    }
    return src.slice(sp.start as usize, sp.end as usize);
}

const fn site_prim_const(b: &irc::CoreBody, bits: &Vector<u64>, op: irc::OperandId, a: &Ast, depth: u32) (
    bool,
    u64,
    bool
) {
    if depth == 0 || op == irc::IR_NONE {
        return (false, 0, false);
    }
    let o = b.operand(op);
    if o.kind == irc::OP_CONST {
        let c = b.constant(o.data);
        if c.kind != irc::CK_INT {
            return (false, 0, false);
        }
        let mut sg = false;
        if c.ty != TYPE_NONE {
            let cy = *a.type_at(c.ty);
            if cy.kind == TypeKind::TYPE_BUILTIN {
                let bt = unsafe cy.as_data.builtin;
                sg = bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_INT;
            }
        }
        return (true, c.val as u64, sg);
    }
    if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
        return (false, 0, false);
    }
    let pl = b.place(o.data);
    if pl.proj_len != 0 || pl.base < b.returns + b.args {
        return (false, 0, false);
    }
    let mut found = false;
    let mut rvid = irc::IR_NONE;
    for bi in 0..b.blocks_len() as u32 {
        if !irc::in_blocks(bits, bi) {
            continue;
        }
        let bk = b.block(bi);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind == irc::ST_ASSIGN && b.place(st.place).base == pl.base && b.place(st.place).proj_len == 0 {
                if found {
                    return (false, 0, false);
                }
                found = true;
                rvid = st.rvalue;
            }
        }
    }
    if !found {
        return (false, 0, false);
    }
    let rv = b.rvalue(rvid);
    if rv.kind == irc::RV_USE || rv.kind == irc::RV_CAST {
        return site_prim_const(b, bits, rv.a, a, depth - 1);
    }
    if rv.kind == irc::RV_UNARY && rv.c == TokenType::Minus as u8 {
        let (ok, v, sg) = site_prim_const(b, bits, rv.a, a, depth - 1);
        if ok && (!sg && v <= i64::MAX as u64 + 1 || sg && v as i64 > i64::MIN) {
            return (true, 0u64.wrapping_sub(v), true);
        }
    }
    return (false, 0, false);
}

// Extract a call-site constant or bounded local range for wide-integer argument `op` (following up to
// 8 copy/cast steps) to narrow interprocedural parameter bounds. Returns `(kind, val, is_signed, width_kind)`.
fn site_wide_arg(p: &loader::Package, b: &irc::CoreBody, bits: &Vector<u64>, op: irc::OperandId, a: &Ast, for_ret: bool) (
    u8,
    u64,
    bool,
    u8
) {
    if op == irc::IR_NONE {
        return (0, 0, false, 0);
    }
    let mut cur = op;
    let mut loc = irc::IR_NONE;
    for _ in 0..8 {
        let o = b.operand(cur);
        if o.kind == irc::OP_CONST {
            let kc = b.constant(o.data);
            let (ok, cv, csg, cwk) = wide_const_val(p, b.module, a, &kc);
            if ok {
                return (2, cv, csg, cwk);
            }
            return (0, 0, false, 0);
        }
        if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
            return (0, 0, false, 0);
        }
        let pl = b.place(o.data);
        if pl.proj_len != 0 {
            return (0, 0, false, 0);
        }
        loc = pl.base;
        let (wk, _wb) = wide_type_kind(p, b.module, b.local(loc).ty);
        if wk != 0 {
            if !for_ret && loc >= b.returns && loc < b.returns + b.args {
                return (1, loc as u64, false, wk);
            }
            if for_ret && loc == 0 && b.returns == 1 {
                return (1, irc::RET_RANGE_LOCAL as u64, false, wk);
            }
        }
        if loc < b.returns + b.args {
            return (0, 0, false, 0);
        }
        let mut n_def: u32 = 0;
        let mut def_rv = irc::IR_NONE;
        let mut def_call = irc::IR_NONE;
        for bi in 0..b.blocks_len() as u32 {
            if !irc::in_blocks(bits, bi) {
                continue;
            }
            let bk = b.block(bi);
            for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = b.stmt(j);
                if st.kind == irc::ST_ASSIGN && b.place(st.place).base == loc && b.place(st.place).proj_len == 0 {
                    n_def += 1;
                    def_rv = st.rvalue;
                }
            }
            let tm = bk.term;
            if tm.kind == irc::TM_CALL && tm.dests_len == 1 {
                let dp = b.place(b.dest_arg(tm.dests_start as usize));
                if dp.base == loc && dp.proj_len == 0 {
                    n_def += 1;
                    def_call = bi;
                }
            }
        }
        if n_def != 1 {
            return (0, 0, false, 0);
        }
        if def_call != irc::IR_NONE {
            let tm = b.block(def_call).term;
            let nm = wide_callee_name(p, tm.callee);
            if nm == "zero" && tm.args_len == 0 {
                return (2, 0u64, false, wk);
            }
            if nm == "one" && tm.args_len == 0 {
                return (2, 1u64, false, wk);
            }
            if (nm == "from_u64" || nm == "from_i64" || nm == "from") && tm.args_len == 1 {
                let a0 = b.oper_arg(tm.args_start as usize);
                let (ok, cv, csg) = site_prim_const(b, bits, a0, a, 4);
                if ok {
                    if nm == "from_u64" && csg && cv as i64 < 0 {
                        return (0, 0, false, 0);
                    }
                    let sg = if nm == "from_i64" {
                        true
                    } else if nm == "from_u64" {
                        false
                    } else {
                        csg
                    };
                    return (2, cv, sg, wk);
                }
            }
            if nm == "neg" && tm.args_len == 1 && wk == 1 {
                let a0 = b.oper_arg(tm.args_start as usize);
                let (k0, v0, s0, _w0) = site_wide_arg(p, b, bits, a0, a, for_ret);
                if k0 == 2 && (!s0 && v0 <= i64::MAX as u64 + 1 || s0 && v0 as i64 > i64::MIN) {
                    return (2, 0u64.wrapping_sub(v0), true, wk);
                }
            }
            return (0, 0, false, 0);
        }
        let rv = b.rvalue(def_rv);
        if rv.kind == irc::RV_REF {
            let rp = b.place(rv.a);
            if rp.proj_len != 0 {
                return (0, 0, false, 0);
            }
            let (rwk, _rwb) = wide_type_kind(p, b.module, b.local(rp.base).ty);
            if rwk != 0 {
                if !for_ret && rp.base >= b.returns && rp.base < b.returns + b.args {
                    return (1, rp.base as u64, false, rwk);
                }
                if for_ret && rp.base == 0 && b.returns == 1 {
                    return (1, irc::RET_RANGE_LOCAL as u64, false, rwk);
                }
            }
            loc = rp.base;
            let mut n_def2: u32 = 0;
            let mut def_rv2 = irc::IR_NONE;
            let mut def_call2 = irc::IR_NONE;
            for bi in 0..b.blocks_len() as u32 {
                if !irc::in_blocks(bits, bi) {
                    continue;
                }
                let bk = b.block(bi);
                for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                    let st = b.stmt(j);
                    if st.kind == irc::ST_ASSIGN && b.place(st.place).base == loc && b.place(st.place).proj_len == 0 {
                        n_def2 += 1;
                        def_rv2 = st.rvalue;
                    }
                }
                let tm = bk.term;
                if tm.kind == irc::TM_CALL && tm.dests_len == 1 {
                    let dp = b.place(b.dest_arg(tm.dests_start as usize));
                    if dp.base == loc && dp.proj_len == 0 {
                        n_def2 += 1;
                        def_call2 = bi;
                    }
                }
            }
            if n_def2 != 1 {
                return (0, 0, false, 0);
            }
            if def_call2 != irc::IR_NONE {
                let tm = b.block(def_call2).term;
                let nm = wide_callee_name(p, tm.callee);
                if nm == "zero" && tm.args_len == 0 {
                    return (2, 0u64, false, rwk);
                }
                if nm == "one" && tm.args_len == 0 {
                    return (2, 1u64, false, rwk);
                }
                if (nm == "from_u64" || nm == "from_i64" || nm == "from") && tm.args_len == 1 {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let (ok, cv, csg) = site_prim_const(b, bits, a0, a, 4);
                    if ok {
                        if nm == "from_u64" && csg && cv as i64 < 0 {
                            return (0, 0, false, 0);
                        }
                        let sg = if nm == "from_i64" {
                            true
                        } else if nm == "from_u64" {
                            false
                        } else {
                            csg
                        };
                        return (2, cv, sg, rwk);
                    }
                }
                if nm == "neg" && tm.args_len == 1 && rwk == 1 {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let (k0, v0, s0, _w0) = site_wide_arg(p, b, bits, a0, a, for_ret);
                    if k0 == 2 && (!s0 && v0 <= i64::MAX as u64 + 1 || s0 && v0 as i64 > i64::MIN) {
                        return (2, 0u64.wrapping_sub(v0), true, rwk);
                    }
                }
                return (0, 0, false, 0);
            }
            let rv2 = b.rvalue(def_rv2);
            if rv2.kind == irc::RV_CAST && rv2.b == irc::CAST_COERCE_FROM as u32 {
                let (ok, cv, csg) = site_prim_const(b, bits, rv2.a, a, 4);
                if ok {
                    return (2, cv, csg, rwk);
                }
            }
            if rv2.kind == irc::RV_USE {
                cur = rv2.a;
                continue;
            }
            return (0, 0, false, 0);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_COERCE_FROM as u32 {
            let (ok, cv, csg) = site_prim_const(b, bits, rv.a, a, 4);
            if ok {
                return (2, cv, csg, wk);
            }
            return (0, 0, false, 0);
        }
        if rv.kind == irc::RV_USE {
            cur = rv.a;
            continue;
        }
        return (0, 0, false, 0);
    }
    return (0, 0, false, 0);
}

@derive(Copy)
// Aggregated lower/upper integer range bound across all call sites for a single parameter key (`key`).
struct WideBound {
    key: u64,
    sg: bool,
    has_lo: bool,
    has_hi: bool,
    lo: u64,
    hi: u64,
}

fn wide_bound_apply(bounds: &mut Vector<WideBound>, key: u64, sg: bool, op: u8, cv: u64, csg: bool) {
    if !sg {
        if csg && cv as i64 < 0 {
            return;
        }
    } else if !csg && cv > i64::MAX as u64 {
        return;
    }
    let mut idx = bounds.len();
    for q in 0..bounds.len() {
        if bounds[q].key == key && bounds[q].sg == sg {
            idx = q;
            break;
        }
    }
    if idx == bounds.len() {
        bounds.push(WideBound { key: key, sg: sg, has_lo: !sg, has_hi: false, lo: 0, hi: 0 });
    }
    let wb = bounds.index_mut(idx);
    if !sg {
        if op == TokenType::EqualEqual as u8 {
            wb.lo = wb.lo.max(cv);
            wb.hi = if wb.has_hi {
                wb.hi.min(cv)
            } else {
                cv
            };
            wb.has_lo = true;
            wb.has_hi = true;
        } else if op == TokenType::LessThanEqual as u8 {
            wb.hi = if wb.has_hi {
                wb.hi.min(cv)
            } else {
                cv
            };
            wb.has_hi = true;
        } else if op == TokenType::LessThan as u8 && cv > 0 {
            let h = cv - 1;
            wb.hi = if wb.has_hi {
                wb.hi.min(h)
            } else {
                h
            };
            wb.has_hi = true;
        } else if op == TokenType::GreaterThanEqual as u8 {
            wb.lo = wb.lo.max(cv);
            wb.has_lo = true;
        } else if op == TokenType::GreaterThan as u8 && cv < u64::MAX {
            wb.lo = wb.lo.max(cv + 1);
            wb.has_lo = true;
        }
    } else {
        let sc = cv as i64;
        if op == TokenType::EqualEqual as u8 {
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(sc) as u64
            } else {
                sc as u64
            };
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(sc) as u64
            } else {
                sc as u64
            };
            wb.has_lo = true;
            wb.has_hi = true;
        } else if op == TokenType::LessThanEqual as u8 {
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(sc) as u64
            } else {
                sc as u64
            };
            wb.has_hi = true;
        } else if op == TokenType::LessThan as u8 && sc > i64::MIN {
            let h = sc - 1;
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(h) as u64
            } else {
                h as u64
            };
            wb.has_hi = true;
        } else if op == TokenType::GreaterThanEqual as u8 {
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(sc) as u64
            } else {
                sc as u64
            };
            wb.has_lo = true;
        } else if op == TokenType::GreaterThan as u8 && sc < i64::MAX {
            let l = sc + 1;
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(l) as u64
            } else {
                l as u64
            };
            wb.has_lo = true;
        }
    }
}

const fn flip_wide_cmp(op: u8) u8 {
    if op == TokenType::LessThan as u8 {
        return TokenType::GreaterThan as u8;
    }
    if op == TokenType::LessThanEqual as u8 {
        return TokenType::GreaterThanEqual as u8;
    }
    if op == TokenType::GreaterThan as u8 {
        return TokenType::LessThan as u8;
    }
    if op == TokenType::GreaterThanEqual as u8 {
        return TokenType::LessThanEqual as u8;
    }
    return op;
}

// Annotate kept Core IR body `b` with statically known wide-integer parameter/return range facts
// derived from its AST signature and call-site bounds so downstream bounds/overflow checks can fold.
pub(module) fn note_kept_wide_ranges(p: &loader::Package, b: &mut irc::CoreBody) {
    if !p.modules.at(b.module as usize).has_ast {
        return;
    }
    let a = p.module_ast_const(b.module);
    let mut has_wide = false;
    for l in 0..b.returns + b.args {
        let (wk, _wb) = wide_type_kind(p, b.module, b.local(l).ty);
        if wk != 0 {
            has_wide = true;
            break;
        }
    }
    if !has_wide {
        return;
    }
    let mut bits = Vector::<u64>::new();
    let mut bounds = Vector::<WideBound>::new();
    let mut must_blks = Vector::<irc::BlockId>::new();
    let mut must_sw = Vector::<irc::LocalId>::new();
    let mut must_true = Vector::<irc::LocalId>::new();
    for i in 0..b.contracts.len() {
        let ck = b.contracts[i].kind;
        if ck != ast::CT_REQUIRES && !(ck == ast::CT_ENSURES && b.returns == 1) {
            continue;
        }
        let for_ret = ck == ast::CT_ENSURES;
        let s = b.contracts[i];
        let ct = b.block(s.check).term;
        if ct.kind != irc::TM_ASSERT {
            continue;
        }
        let co = b.operand(ct.a);
        if co.kind != irc::OP_COPY && co.kind != irc::OP_MOVE {
            continue;
        }
        let cl = b.place(co.data).base;
        bits.truncate(0);
        bits.resize_default((b.blocks_len() + 63) / 64);
        irc::site_mark(b, s, &mut bits);
        must_blks.truncate(0);
        must_sw.truncate(0);
        must_true.truncate(0);
        let mut cur = s.chain;
        let mut ok_chain = true;
        for _step in 0..64 {
            if !irc::in_blocks(&bits, cur) {
                break;
            }
            must_blks.push(cur);
            if cur == s.check {
                must_sw.push(cl);
                break;
            }
            let tm = b.block(cur).term;
            if tm.kind == irc::TM_GOTO || tm.kind == irc::TM_CALL || tm.kind == irc::TM_DROP {
                must_sw.push(irc::IR_NONE);
                if tm.t0 == cur {
                    break;
                }
                cur = tm.t0;
            } else if tm.kind == irc::TM_SWITCH && tm.sw_len == 1 {
                let so = b.operand(tm.a);
                let sw_ok = (so.kind == irc::OP_COPY || so.kind == irc::OP_MOVE) && b.place(so.data).proj_len == 0;
                let entry = b.switch_pair(tm.sw_start as usize);
                if !sw_ok || (entry >> 32) as u32 != 1 {
                    ok_chain = false;
                    break;
                }
                let sw_loc = b.place(so.data).base;
                let mut fcur = tm.t0;
                let mut fvar = sw_loc;
                let mut false_to_check = false;
                for _fstep in 0..32 {
                    let fbk = b.block(fcur);
                    let mut overwrote = false;
                    for fj in fbk.stmt_start..fbk.stmt_start + fbk.stmt_len {
                        let fst = b.stmt(fj);
                        if fst.kind != irc::ST_ASSIGN {
                            continue;
                        }
                        let dst = b.place(fst.place).base;
                        let frv = b.rvalue(fst.rvalue);
                        if frv.kind == irc::RV_USE {
                            let fo = b.operand(frv.a);
                            if (fo.kind == irc::OP_COPY || fo.kind == irc::OP_MOVE) && b.place(fo.data).proj_len == 0 && b.place(
                                fo.data,
                            ).base == fvar {
                                fvar = dst;
                                continue;
                            }
                        }
                        if dst == fvar {
                            overwrote = true;
                            break;
                        }
                    }
                    if overwrote {
                        break;
                    }
                    if fcur == s.check {
                        false_to_check = fvar == cl;
                        break;
                    }
                    let ftm = fbk.term;
                    if ftm.kind == irc::TM_GOTO || ftm.kind == irc::TM_DROP {
                        fcur = ftm.t0;
                        continue;
                    }
                    if ftm.kind == irc::TM_SWITCH && ftm.sw_len == 1 {
                        let fso = b.operand(ftm.a);
                        let fon_fv = (fso.kind == irc::OP_COPY || fso.kind == irc::OP_MOVE) && b.place(fso.data).proj_len == 0 && b.place(
                            fso.data,
                        ).base == fvar;
                        if fon_fv && (b.switch_pair(ftm.sw_start as usize) >> 32) as u32 == 1 {
                            fcur = ftm.t0;
                            continue;
                        }
                    }
                    break;
                }
                if false_to_check {
                    must_sw.push(sw_loc);
                    cur = entry as u32;
                } else {
                    ok_chain = false;
                    break;
                }
            } else {
                ok_chain = false;
                break;
            }
        }
        if !ok_chain || must_sw.len() != must_blks.len() {
            continue;
        }
        let mut mi_rev = must_blks.len();
        while mi_rev > 0 {
            mi_rev -= 1;
            let bi = must_blks[mi_rev];
            let bk = b.block(bi);
            if must_sw[mi_rev] != irc::IR_NONE {
                must_true.push(must_sw[mi_rev]);
            }
            let tm = bk.term;
            if tm.kind == irc::TM_CALL && tm.args_len == 2 && tm.dests_len == 1 {
                let dp = b.place(b.dest_arg(tm.dests_start as usize));
                let mut is_mt = false;
                if dp.proj_len == 0 {
                    for q in 0..must_true.len() {
                        if must_true[q] == dp.base {
                            is_mt = true;
                            break;
                        }
                    }
                }
                if is_mt && wide_callee_name(p, tm.callee) == "eq" {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let a1 = b.oper_arg((tm.args_start + 1) as usize);
                    let (k0, v0, s0, w0) = site_wide_arg(p, b, &bits, a0, a, for_ret);
                    let (k1, v1, s1, w1) = site_wide_arg(p, b, &bits, a1, a, for_ret);
                    if k0 == 1 && k1 == 2 && w0 != 0 {
                        wide_bound_apply(&mut bounds, v0, w0 == 1, TokenType::EqualEqual as u8, v1, s1);
                    } else if k1 == 1 && k0 == 2 && w1 != 0 {
                        wide_bound_apply(&mut bounds, v1, w1 == 1, TokenType::EqualEqual as u8, v0, s0);
                    }
                }
            }
            let mut j_off = bk.stmt_len;
            while j_off > 0 {
                j_off -= 1;
                let st = b.stmt(bk.stmt_start + j_off);
                if st.kind != irc::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    continue;
                }
                let dst = b.place(st.place).base;
                let mut mt_idx = must_true.len();
                for q in 0..must_true.len() {
                    if must_true[q] == dst {
                        mt_idx = q;
                        break;
                    }
                }
                if mt_idx == must_true.len() {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == irc::RV_USE {
                    let uo = b.operand(rv.a);
                    if (uo.kind == irc::OP_COPY || uo.kind == irc::OP_MOVE) && b.place(uo.data).proj_len == 0 {
                        must_true[mt_idx] = b.place(uo.data).base;
                    } else {
                        must_true[mt_idx] = irc::IR_NONE;
                    }
                    continue;
                }
                must_true[mt_idx] = irc::IR_NONE;
                if rv.kind != irc::RV_BINARY {
                    continue;
                }
                let op = rv.c;
                let is_ord = op == TokenType::LessThan as u8 || op == TokenType::LessThanEqual as u8 || op == TokenType::GreaterThan as u8 || op == TokenType::GreaterThanEqual as u8;
                if !is_ord {
                    continue;
                }
                let (ok0, z0, _zs) = site_prim_const(b, &bits, rv.b, a, 2);
                if !ok0 || z0 != 0 {
                    continue;
                }
                let ro = b.operand(rv.a);
                if ro.kind != irc::OP_COPY && ro.kind != irc::OP_MOVE {
                    continue;
                }
                let rloc = b.place(ro.data).base;
                for mj in 0..mi_rev {
                    let ctm = b.block(must_blks[mj]).term;
                    if ctm.kind == irc::TM_CALL && ctm.args_len == 2 && ctm.dests_len == 1 {
                        let dp = b.place(b.dest_arg(ctm.dests_start as usize));
                        if dp.base == rloc && dp.proj_len == 0 && wide_callee_name(p, ctm.callee) == "cmp" {
                            let a0 = b.oper_arg(ctm.args_start as usize);
                            let a1 = b.oper_arg((ctm.args_start + 1) as usize);
                            let (k0, v0, s0, w0) = site_wide_arg(p, b, &bits, a0, a, for_ret);
                            let (k1, v1, s1, w1) = site_wide_arg(p, b, &bits, a1, a, for_ret);
                            if k0 == 1 && k1 == 2 && w0 != 0 {
                                wide_bound_apply(&mut bounds, v0, w0 == 1, op, v1, s1);
                            } else if k1 == 1 && k0 == 2 && w1 != 0 {
                                wide_bound_apply(&mut bounds, v1, w1 == 1, flip_wide_cmp(op), v0, s0);
                            }
                            break;
                        }
                    }
                }
            }
        }
    }
    for q in 0..bounds.len() {
        let wb = bounds[q];
        if !wb.has_lo || !wb.has_hi {
            continue;
        }
        let ordered = if wb.sg {
            wb.lo as i64 <= wb.hi as i64
        } else {
            wb.lo <= wb.hi
        };
        if !ordered {
            continue;
        }
        let mut merged = false;
        for e in 0..b.entry_ranges.len() / 3 {
            if b.entry_ranges[3 * e] >> 1 == wb.key && (b.entry_ranges[3 * e] & 1) == wb.sg as u64 {
                let (ol, oh) = (b.entry_ranges[3 * e + 1], b.entry_ranges[3 * e + 2]);
                if wb.sg {
                    b.entry_ranges[3 * e + 1] = (ol as i64).max(wb.lo as i64) as u64;
                    b.entry_ranges[3 * e + 2] = (oh as i64).min(wb.hi as i64) as u64;
                } else {
                    b.entry_ranges[3 * e + 1] = ol.max(wb.lo);
                    b.entry_ranges[3 * e + 2] = oh.min(wb.hi);
                }
                merged = true;
                break;
            }
        }
        if !merged {
            b.entry_ranges.push(wb.key << 1 | wb.sg as u64);
            b.entry_ranges.push(wb.lo);
            b.entry_ranges.push(wb.hi);
        }
    }
}

fn extract_kept_struct_invs(
    p: &loader::Package,
    keep: &mut irl::Keep,
    k: usize,
    inv_cache: &mut Map<usize, Vector<irc::FieldFact>>,
    raw1: &mut Vector<u8>,
    scratch1: &mut irc::CoreBody,
) bool {
    let mut pairs = Vector::<u64>::new();
    {
        let b = keep.body_or_unpack(k, raw1, scratch1);
        if !p.modules.at(b.module as usize).has_ast {
            return false;
        }
        let a = p.module_ast_const(b.module);
        for l in b.returns..b.returns + b.args {
            let mut ty = b.local(l).ty;
            if ty == TYPE_NONE {
                continue;
            }
            let mut y = *a.type_at(ty);
            if y.kind == TypeKind::TYPE_REFERENCE {
                ty = y.as_data.elem;
                y = *a.type_at(ty);
            }
            let (dm, dn) = if y.kind == TypeKind::TYPE_STRUCT {
                (y.module, y.as_data.decl)
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a.instance(y.as_data.inst);
                (it.module, it.decl)
            } else {
                continue;
            };
            if dn == NODE_NONE || dm as usize >= p.modules.len() || !p.modules.at(dm as usize).has_ast {
                continue;
            }
            let da = p.module_ast_const(dm);
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
                continue;
            }
            let (cs, ce) = da.contracts_of(dn);
            if cs == ce {
                continue;
            }
            let binder = da.contracts.at(cs as usize).binder;
            if binder == NODE_NONE || dm == b.owner.module && binder == b.owner.node {
                continue;
            }
            if let Some(ik) = keep.ix.get(&skey_mix(0, dm as u64 << 32 | binder as u64)) {
                let iku = (*ik) as usize;
                if iku != k && iku < keep.kept.len() {
                    pairs.push(l as u64 << 32 | iku as u64);
                }
            }
        }
    }
    if pairs.len() == 0 {
        return false;
    }
    let mut modified = false;
    let mut raw2 = Vector::<u8>::new();
    let mut scratch2 = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    let sp_c = keep.spill_ptr();
    for j in 0..pairs.len() {
        let l = (pairs[j] >> 32) as u32;
        let iku = (pairs[j] & 0xFFFFFFFFu64) as usize;
        if inv_cache.get(&iku).is_none() {
            let mut facts = Vector::<irc::FieldFact>::new();
            let ib = keep.body_or_unpack(iku, raw1, scratch1);
            if p.modules.at(ib.module as usize).has_ast {
                let ia = p.module_ast_const(ib.module);
                let mut div_fns = Vector::<(NodeId, u64, u32)>::new();
                for bi in 0..ib.blocks_len() {
                    let tm = ib.block(bi as u32).term;
                    if tm.kind != irc::TM_CALL || tm.args_len != 0 || tm.dests_len != 1 || tm.callee.module != ib.module || tm.callee.node == NODE_NONE {
                        continue;
                    }
                    let mut seen = false;
                    for di in 0..div_fns.len() {
                        if div_fns[di].0 == tm.callee.node {
                            seen = true;
                            break;
                        }
                    }
                    if seen {
                        continue;
                    }
                    if let Some(cik) = keep.ix.get(&skey_mix(0, tm.callee.module as u64 << 32 | tm.callee.node as u64)) {
                        let ciku = (*cik) as usize;
                        if ciku < keep.kept.len() {
                            let cb = keep.body_or_unpack(ciku, &mut raw2, &mut scratch2);
                            let mut stat_consts = Vector::<(u32, u64)>::new();
                            if p.cir != null {
                                for li in 0..cb.locals_len() {
                                    let ld = cb.local(li as u32);
                                    if ld.storage == irc::LS_STATIC_REF && ld.item.node != NODE_NONE && ld.item.module as usize < p.modules.len() && p.modules.at(
                                        ld.item.module as usize,
                                    ).has_ast {
                                        let cn = p.module_ast_const(ld.item.module).at_const(ld.item.node);
                                        if cn.kind == NodeKind::NODE_CONST && !cn.as_const_def().is_static_mut && !cn.as_const_def().is_extern {
                                            let cv = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(
                                                ld.item.module,
                                                ld.item.node,
                                            );
                                            if cv.kind == iri::IV_INT && cv.i > 0 {
                                                stat_consts.push((li as u32, cv.i as u64));
                                            }
                                        }
                                    }
                                }
                            }
                            let (ok, num, gp) = ir_ct::spec_fn_const_div_sizeof(cb, ia, &stat_consts);
                            if ok {
                                let mut egps = [NODE_NONE; 8];
                                let neg = ia.fn_enclosing_generics(tm.callee.node, &mut egps);
                                for gi in 0..neg {
                                    if egps[gi as usize] == gp {
                                        div_fns.push((tm.callee.node, num, gi));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                ir_ct::extract_struct_inv(&mut facts, ib, ia, &div_fns);
            }
            inv_cache.insert(iku, facts);
        }
        if let Some(facts) = inv_cache.get(&iku) {
            if facts.len() != 0 {
                let dst_b = keep.kept.index_mut(k).ensure_unpacked(sp_c, raw1);
                let dst = &mut dst_b.field_facts;
                for fi in 0..facts.len() {
                    if dst.len() >= 16 {
                        break;
                    }
                    let mut f = *facts.at(fi);
                    f.param = l;
                    dst.push(f);
                    modified = true;
                }
            }
        }
    }
    return modified;
}

pub(module) fn req_ast_def(p: &loader::Package, owner: DefId, module: ModuleId) *const Ast {
    if (p.cg & bman::CG_NO_PROVE) != 0 || owner.node == NODE_NONE || (owner.node & NODE_BODY) != 0 || !p.modules.at(
        owner.module as usize,
    ).has_ast {
        return null;
    }
    let oa = p.module_ast_const(owner.module);
    if oa.at_const(owner.node).kind != NodeKind::NODE_FUNCTION || oa.attr_of(owner.node, AttrKind::ATTR_EXPORT) != null || p.is_entry(
        owner.module,
        owner.node,
    ) {
        return null;
    }
    return p.module_ast_const(module);
}

pub(module) fn req_ast(p: &loader::Package, b: &irc::CoreBody) *const Ast {
    return req_ast_def(p, b.owner, b.module);
}

pub(module) fn run_prove_kept(
    p: &mut loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    skip: &Vector<bool>,
    skip_body: []bool,
    omi_in: Option<&Map<u64, bool>>,
    held: &mut Vector<bool>,
    facts: &mut Vector<u64>,
    walked: &mut Vector<Vector<u64>>,
    track_bodies: bool,
    body_reads: &mut Vector<Vector<u64>>,
    body_held: &mut Vector<bool>,
    warned: &mut u32,
    pl: &mut loader::ProofLint,
) bool {
    let n = p.modules.len();
    let locks = p.jobs != 1;
    let mut marks = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        marks.push(p.modules[m].ast.get_ref().used_mark());
    }
    if locks {
        set_stage_locks(p, true);
    }
    let ok = prv::check_kept(
        p,
        keep,
        comp,
        skip,
        skip_body,
        omi_in,
        held,
        facts,
        walked,
        track_bodies,
        body_reads,
        body_held,
        warned,
        pl,
    );
    if locks {
        set_stage_locks(p, false);
    }
    for m in 0..n {
        p.modules[m].ast.get_mut().used_rollback(marks[m]);
    }
    return ok;
}

// Apply prover-verified optimization `facts` (bounds-check elision, overflow-free arithmetic, tautological
// asserts, and unreachable switch arms) onto kept Core IR bodies. Returns `(checks, binops, asserts, switches)`.
pub(module) fn apply_proved_facts(irkeep: &mut irl::Keep, facts: &Vector<u64>) (u32, u32, u32, u32) {
    let (mut n_chk, mut n_bin, mut n_asrt, mut n_sw) = (0u32, 0u32, 0u32, 0u32);
    let mut sw_dead = Map::<u64, Vector<u32>>::new();
    let mut dirty = Vector::<usize>::new();
    let mut raw = Vector::<u8>::new();
    let sp = irkeep.spill_mut_ptr();
    let sp_c = sp as *const irp::SpillFile;
    for j in 0..facts.len() {
        let f = facts[j];
        let ki = (f >> 32) as usize;
        let payload = (f & 0xFFFFFFFFu64) as u32;
        if !irkeep.kept.at(ki).is_unpacked() {
            dirty.push(ki);
        }
        let body = irkeep.kept.index_mut(ki).ensure_unpacked(sp_c, &mut raw);
        if (payload & irc::FACT_CALL_BOUNDS) != 0 {
            let bi = payload & irc::FACT_CALL_MASK;
            let tm = body.block(bi).term;
            if tm.kind == irc::TM_CALL {
                let kind = if (payload & irc::FACT_CALL_NOPANIC) == irc::FACT_CALL_NOPANIC {
                    irc::CP_NO_PANIC
                } else {
                    irc::CP_BOUNDS
                };
                if tm.proved != irc::CP_BOUNDS {
                    body.set_term_proved(bi, kind);
                }
            }
            continue;
        }
        let tag = payload & irc::FACT_TAG_MASK;
        let val = payload & irc::FACT_VAL_MASK;
        if tag == 0 {
            let rv = body.rvalue(payload);
            if rv.kind == irc::RV_INTRINSIC && irc::is_check(rv.c) {
                body.set_rv_check_proved(payload, irc::proven_twin(rv.c), irc::CHECK_PROVER);
                n_chk += 1;
            } else if rv.kind == irc::RV_BINARY {
                body.set_rv_check_proved(payload, rv.c, irc::CHECK_PROVER);
                n_bin += 1;
            } else if rv.kind == irc::RV_SIMD && rv.c == irc::SIMD_GATHER {
                body.set_rv_check_proved(payload, irc::SIMD_GATHER_UNCHECKED, irc::CHECK_PROVER);
                n_chk += 1;
            }
        } else if tag == irc::FACT_SW_DEAD {
            let bi = val >> 8;
            let arm = val & 0xFF;
            if arm == irc::FACT_ASSERT_ARM {
                let tm = body.block(bi).term;
                if tm.kind == irc::TM_ASSERT {
                    body.set_term_proved(bi, irc::CP_ASSUME);
                    n_asrt += 1;
                }
            } else {
                let skey = ki as u64 << 32 | bi as u64;
                if let Some(v) = sw_dead.get_mut(&skey) {
                    v.push(arm);
                } else {
                    let mut v = Vector::<u32>::new();
                    v.push(arm);
                    sw_dead.insert(skey, v);
                }
            }
        } else if tag == irc::FACT_ARITH_NUW {
            body.set_rv_pflag(val, irc::RVF_NUW);
        } else if tag == irc::FACT_ARITH_NSW {
            body.set_rv_pflag(val, irc::RVF_NSW);
        } else if tag == irc::FACT_DIV_EXACT {
            body.set_rv_pflag(val, irc::RVF_EXACT);
        } else if tag == irc::FACT_BODY_FLAGS {
            body.body_flags |= val as u8;
        } else if tag == irc::FACT_FLOAT_LOCAL {
            let ff = val >> 24 & 0xF;
            let loc = val & 0x00FFFFFF;
            if loc == 0 && body.returns == 1 {
                if (ff & irc::FF_NONNAN) != 0 {
                    body.ret_flags |= irc::CRET_F_NONNAN;
                }
                if (ff & irc::FF_FINITE) != 0 {
                    body.ret_flags |= irc::CRET_F_FINITE;
                }
                if (ff & irc::FF_NONNEG) != 0 {
                    body.ret_flags |= irc::CRET_F_NONNEG;
                }
                if (ff & irc::FF_NONEG0) != 0 {
                    body.ret_flags |= irc::CRET_F_NONEG0;
                }
            } else {
                let mut found = false;
                for q in 0..body.float_params.len() {
                    if (body.float_params[q] & 0x00FFFFFF) == loc {
                        body.float_params[q] |= ff << 24;
                        found = true;
                        break;
                    }
                }
                if !found {
                    body.float_params.push(ff << 24 | loc);
                }
            }
        } else if tag == irc::FACT_FLOAT_RV {
            let ff = val >> 24 & 0xF;
            let rid = (val & 0x00FFFFFF) as usize;
            let mut pf: u8 = 0;
            if (ff & irc::FF_NONNAN) != 0 {
                pf |= irc::RVF_F_NONNAN;
            }
            if (ff & irc::FF_FINITE) != 0 {
                pf |= irc::RVF_F_FINITE;
            }
            if (ff & irc::FF_NONNEG) != 0 {
                pf |= irc::RVF_F_NONNEG;
            }
            if (ff & irc::FF_NONEG0) != 0 {
                pf |= irc::RVF_F_NONEG0;
            }
            body.set_rv_pflag(rid as u32, pf);
        }
    }
    let mut sw_keys = Vector::<u64>::with_capacity(sw_dead.len());
    for (k, _v) in sw_dead.iter() {
        sw_keys.push(*k);
    }
    sw_keys.sort();
    for q in 0..sw_keys.len() {
        let skey = sw_keys[q];
        let ki = (skey >> 32) as usize;
        let bi = (skey & 0xFFFFFFFFu64) as usize;
        let arms = sw_dead.get(&skey).unwrap();
        if !irkeep.kept.at(ki).is_unpacked() {
            dirty.push(ki);
        }
        let body = irkeep.kept.index_mut(ki).ensure_unpacked(sp_c, &mut raw);
        let tm = body.block(bi as u32).term;
        if tm.kind != irc::TM_SWITCH {
            continue;
        }
        let mut dflt_dead = false;
        let mut live_tgt = irc::IR_NONE;
        let mut nlive: u32 = 0;
        for ai in 0..tm.sw_len {
            let mut dead = false;
            for aj in 0..arms.len() {
                if arms[aj] == ai {
                    dead = true;
                    break;
                }
            }
            if !dead {
                nlive += 1;
                live_tgt = (body.switch_pair((tm.sw_start + ai) as usize) & 0xFFFFFFFFu64) as u32;
            }
        }
        for aj in 0..arms.len() {
            if arms[aj] == irc::FACT_DFLT_ARM {
                dflt_dead = true;
                break;
            }
        }
        if !dflt_dead {
            nlive += 1;
            live_tgt = tm.t0;
        }
        if nlive == 1 && live_tgt != irc::IR_NONE {
            let mut nt = irc::term0(irc::TM_GOTO, tm.span);
            nt.t0 = live_tgt;
            body.set_term(bi as u32, nt);
            n_sw += 1;
        } else if nlive > 1 {
            let mut unreach = irc::IR_NONE;
            if dflt_dead || arms.len() != 0 {
                unreach = body.push_empty_block(irc::term0(irc::TM_UNREACHABLE, tm.span));
            }
            if unreach != irc::IR_NONE {
                for aj in 0..arms.len() {
                    let arm = arms[aj];
                    if arm == irc::FACT_DFLT_ARM {
                        let mut bt = body.block(bi as u32).term;
                        bt.t0 = unreach;
                        bt.proved = irc::CP_SW_COVERED;
                        body.set_term(bi as u32, bt);
                        n_sw += 1;
                    } else if arm < tm.sw_len {
                        body.set_switch_target((tm.sw_start + arm) as usize, unreach);
                        n_sw += 1;
                    }
                }
            }
        }
    }
    if dirty.len() > 1 {
        dirty.sort();
        dirty.dedup();
    }
    for j in 0..dirty.len() {
        irkeep.kept.index_mut(dirty[j]).repack_or_spill(sp, &mut raw);
    }
    return (n_chk, n_bin, n_asrt, n_sw);
}

fn commit_prove_item(
    keep: &irl::Keep,
    cur_k: usize,
    raw: &mut Vector<u8>,
    scratch: &mut irc::CoreBody,
    cur_reads: &mut Vector<u64>,
    cur_facts: &Vector<u64>,
    skip_body: &mut Vector<bool>,
    item_hits: &mut usize,
    item_reads: &mut Vector<Vector<u64>>,
    facts: &mut Vector<u64>,
    item_facts: &mut Vector<u64>,
) {
    skip_body.set(cur_k, true);
    *item_hits += 1;
    if cur_reads.len() != 0 {
        item_reads.set(cur_k, replace(cur_reads, Vector::<u64>::new()));
    }
    if cur_facts.len() == 0 {
        return;
    }
    let body = keep.body_or_unpack(cur_k, raw, scratch);
    for fi in 0..cur_facts.len() {
        let pay = cur_facts[fi];
        if fact_valid(body, pay) {
            let f = cur_k as u64 << 32 | pay;
            facts.push(f);
            item_facts.push(f);
        }
    }
}
