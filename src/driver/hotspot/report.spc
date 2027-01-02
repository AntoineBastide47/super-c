// Hotspot profile loading, parallel analysis driver, and report rendering.
import driver::hotspot::core as *;
import driver::hotspot::suggestions as *;
import ast::ast as ast;
import ir::core as ir;
import ir::lower as irl;
import lir::ir as lir_ir;
import emit::mangle as mangle;
import module::loader as loader;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psy;
import utils::errors as diag;

// Parsed basic-block execution-count record for one symbol from an instrumented block-profile file.
struct ProfileEntry {
    name: String,
    counts: Vector<u64>,
}

fn parse_block_profile(text: str) Vector<ProfileEntry> {
    let mut out = Vector::<ProfileEntry>::new();
    let mut name_idx = Map::<String, usize>::new();
    let mut at: usize = 0;
    while at < text.len() {
        let rest = text.slice(at, text.len());
        let nl = rest.find_byte(b'\n');
        let line = if nl < 0 {
            rest
        } else {
            rest.slice(0, nl as usize)
        };
        at += line.len() + 1;
        let trimmed = if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line.slice(0, line.len() - 1)
        } else {
            line
        };
        let tab = trimmed.find_byte(b'\t');
        if tab <= 0 {
            continue;
        }
        let nm = trimmed.slice(0, tab as usize);
        let f = trimmed.slice(tab as usize + 1, trimmed.len());
        let mut cs = Vector::<u64>::new();
        let mut v: u64 = 0;
        let mut digits = false;
        let mut ok = f.len() != 0;
        for k in 0..f.len() {
            let ch = f.byte_at(k);
            if ch >= b'0' && ch <= b'9' {
                v = v.saturating_mul(10).saturating_add(ch - b'0');
                digits = true;
            } else if ch == b' ' && digits {
                cs.push(v);
                v = 0;
                digits = false;
            } else {
                ok = false;
            }
        }
        if !ok || !digits {
            continue;
        }
        cs.push(v);
        let key = String::from_str(nm);
        switch name_idx.get(&key) {
            Some(idx) => {
                let pe = out.index_mut(*idx);
                if pe.counts.len() == cs.len() {
                    for k in 0..cs.len() {
                        pe.counts.set(k, pe.counts[k].saturating_add(cs[k]));
                    }
                } else {
                    let mut tot: u64 = 0;
                    for k in 0..cs.len() {
                        tot = tot.saturating_add(cs[k]);
                    }
                    if pe.counts.len() != 0 {
                        pe.counts.set(0, pe.counts[0].saturating_add(tot));
                    }
                }
            },
            None => {
                let idx = out.len();
                name_idx.insert(key.clone(), idx);
                out.push(ProfileEntry { name: key, counts: cs });
            },
        }
    }
    return out;
}

const fn rd_u16_le(b: str, off: usize) u16 {
    if off + 2 > b.len() {
        return 0;
    }
    return b.byte_at(off) as u16 | b.byte_at(off + 1) as u16 << 8;
}

const fn rd_u32_le(b: str, off: usize) u32 {
    if off + 4 > b.len() {
        return 0;
    }
    return b.byte_at(off) as u32 | b.byte_at(off + 1) as u32 << 8 | b.byte_at(off + 2) as u32 << 16 | b.byte_at(off + 3) as u32 << 24;
}

const fn rd_u64_le(b: str, off: usize) u64 {
    if off + 8 > b.len() {
        return 0;
    }
    let lo = rd_u32_le(b, off) as u64;
    let hi = rd_u32_le(b, off + 4) as u64;
    return lo | hi << 32;
}

const fn rd_cstr_at(b: str, off: usize, limit: usize) str {
    let end_lim = if limit > b.len() {
        b.len()
    } else {
        limit
    };
    if off >= end_lim {
        return "";
    }
    let mut i = off;
    while i < end_lim && b.byte_at(i) != 0 {
        i += 1;
    }
    return b.slice(off, i);
}

const fn parse_hex_u64(s: str) u64 {
    let mut start: usize = 0;
    if s.len() >= 2 && s.byte_at(0) == b'0' && (s.byte_at(1) == b'x' || s.byte_at(1) == b'X') {
        start = 2;
    }
    let mut v: u64 = 0;
    for i in start..s.len() {
        let c = s.byte_at(i);
        let d: u64 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if c >= b'a' && c <= b'f' {
            c - b'a' + 10
        } else if c >= b'A' && c <= b'F' {
            c - b'A' + 10
        } else {
            break;
        };
        v = v << 4 | d;
    }
    return v;
}

fn format_hex_u64(mut v: u64) String {
    if v == 0 {
        return String::from_str("0");
    }
    let digits = "0123456789abcdef";
    let mut buf: [u8; 16] = [0; 16];
    let mut n: usize = 0;
    while v != 0 && n < 16 {
        buf[n] = digits.byte_at((v & 15) as usize);
        v = v >> 4;
        n += 1;
    }
    let mut out = String::with_capacity(n);
    while n > 0 {
        n -= 1;
        out.push_byte(buf[n]);
    }
    return out;
}

fn sym_order_less(addrs: &Vector<u64>, names: &Vector<String>, a: usize, b: usize) bool {
    let aa = addrs[a];
    let ba = addrs[b];
    if aa != ba {
        return aa < ba;
    }
    let an = names.at(a).as_str();
    let bn = names.at(b).as_str();
    if an.len() != bn.len() {
        return an.len() > bn.len();
    }
    return an.cmp(&bn) < 0;
}

fn heapsort_sym_indices(order: &mut Vector<usize>, addrs: &Vector<u64>, names: &Vector<String>) {
    let n = order.len();
    if n <= 1 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        let mut root = start;
        loop {
            let left = root * 2 + 1;
            if left >= n {
                break;
            }
            let mut big = left;
            let right = left + 1;
            if right < n && sym_order_less(addrs, names, order[big], order[right]) {
                big = right;
            }
            if sym_order_less(addrs, names, order[root], order[big]) {
                let tmp = order[root];
                order.set(root, order[big]);
                order.set(big, tmp);
                root = big;
            } else {
                break;
            }
        }
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        let tmp = order[0];
        order.set(0, order[end]);
        order.set(end, tmp);
        let mut root: usize = 0;
        loop {
            let left = root * 2 + 1;
            if left >= end {
                break;
            }
            let mut big = left;
            let right = left + 1;
            if right < end && sym_order_less(addrs, names, order[big], order[right]) {
                big = right;
            }
            if sym_order_less(addrs, names, order[root], order[big]) {
                let t2 = order[root];
                order.set(root, order[big]);
                order.set(big, t2);
                root = big;
            } else {
                break;
            }
        }
    }
}

/// Load defined executable-section symbols from an unstripped Mach-O 64, ELF 64, or PE/COFF binary.
pub(package) fn load_binary_symbols(bin_path: str) BinSymTable {
    if bin_path.len() == 0 {
        return BinSymTable::empty();
    }
    let data = switch loader::read_file(bin_path) {
        Some(d) => d,
        None => {
            return BinSymTable::empty();
        },
    };
    let b = data.as_str();
    if b.len() < 64 {
        return BinSymTable::empty();
    }
    let mut addrs = Vector::<u64>::new();
    let mut names = Vector::<String>::new();

    let magic = rd_u32_le(b, 0);
    if magic == 0xfeedfacfu32 {
        let ncmds = rd_u32_le(b, 16) as usize;
        let mut off: usize = 32;
        let mut symoff: usize = 0;
        let mut nsyms: usize = 0;
        let mut stroff: usize = 0;
        let mut strsize: usize = 0;
        let mut text_sect = Vector::<bool>::new();
        text_sect.push(false);
        for _ci in 0..ncmds {
            if off + 8 > b.len() {
                break;
            }
            let cmd = rd_u32_le(b, off);
            let cmdsize = rd_u32_le(b, off + 4) as usize;
            if cmdsize < 8 || off + cmdsize > b.len() {
                break;
            }
            if cmd == 0x19 && cmdsize >= 72 {
                let segname = rd_cstr_at(b, off + 8, off + 24);
                let is_text = segname == "__TEXT";
                let nsects = rd_u32_le(b, off + 64) as usize;
                for _si in 0..nsects {
                    text_sect.push(is_text);
                }
            } else if cmd == 0x02 && cmdsize >= 24 {
                symoff = rd_u32_le(b, off + 8) as usize;
                nsyms = rd_u32_le(b, off + 12) as usize;
                stroff = rd_u32_le(b, off + 16) as usize;
                strsize = rd_u32_le(b, off + 20) as usize;
            }
            off += cmdsize;
        }
        if symoff != 0 && nsyms != 0 && stroff != 0 && stroff + strsize <= b.len() {
            let str_end = stroff + strsize;
            for i in 0..nsyms {
                let eo = symoff + i * 16;
                if eo + 16 > b.len() {
                    break;
                }
                let n_strx = rd_u32_le(b, eo) as usize;
                let n_type = b.byte_at(eo + 4);
                let n_sect = b.byte_at(eo + 5) as usize;
                let n_val = rd_u64_le(b, eo + 8);
                if (n_type & 0xE0) != 0 || (n_type & 0x0E) != 0x0E || n_sect == 0 || n_val == 0 {
                    continue;
                }
                if n_sect >= text_sect.len() || !text_sect[n_sect] {
                    continue;
                }
                let raw = rd_cstr_at(b, stroff + n_strx, str_end);
                if raw.len() == 0 || raw == "__mh_execute_header" || raw == "_mh_execute_header" {
                    continue;
                }
                let clean = if raw.byte_at(0) == b'_' && raw.len() > 1 {
                    raw.slice(1, raw.len())
                } else {
                    raw
                };
                addrs.push(n_val);
                names.push(String::from_str(clean));
            }
        }
    } else if b.byte_at(0) == 0x7f && b.byte_at(1) == b'E' && b.byte_at(2) == b'L' && b.byte_at(3) == b'F' && b.byte_at(
        4,
    ) == 2 {
        let shoff = rd_u64_le(b, 40) as usize;
        let shent = rd_u16_le(b, 58) as usize;
        let shnum = rd_u16_le(b, 60) as usize;
        if shoff != 0 && shent >= 64 && shnum != 0 && shoff + shent * shnum <= b.len() {
            let mut exec_sect = Vector::<bool>::with_capacity(shnum);
            let mut sym_sh: usize = 0;
            for si in 0..shnum {
                let h = shoff + si * shent;
                let sh_type = rd_u32_le(b, h + 4);
                let sh_flags = rd_u64_le(b, h + 8);
                exec_sect.push((sh_flags & 4) != 0);
                if sh_type == 2 {
                    sym_sh = h;
                }
            }
            if sym_sh != 0 {
                let so = rd_u64_le(b, sym_sh + 24) as usize;
                let ssz = rd_u64_le(b, sym_sh + 32) as usize;
                let str_idx = rd_u32_le(b, sym_sh + 40) as usize;
                if str_idx < shnum && so + ssz <= b.len() {
                    let str_h = shoff + str_idx * shent;
                    let stro = rd_u64_le(b, str_h + 24) as usize;
                    let strsz = rd_u64_le(b, str_h + 32) as usize;
                    let str_end = if stro + strsz <= b.len() {
                        stro + strsz
                    } else {
                        b.len()
                    };
                    let nsyms = ssz / 24;
                    for i in 0..nsyms {
                        let eo = so + i * 24;
                        let st_name = rd_u32_le(b, eo) as usize;
                        let st_info = b.byte_at(eo + 4);
                        let st_shndx = rd_u16_le(b, eo + 6) as usize;
                        let st_val = rd_u64_le(b, eo + 8);
                        let st_type = st_info & 0x0f;
                        if st_shndx == 0 || st_shndx >= exec_sect.len() || !exec_sect[st_shndx] || st_val == 0 {
                            continue;
                        }
                        if st_type != 2 && st_type != 0 {
                            continue;
                        }
                        let nm = rd_cstr_at(b, stro + st_name, str_end);
                        if nm.len() == 0 {
                            continue;
                        }
                        addrs.push(st_val);
                        names.push(String::from_str(nm));
                    }
                }
            }
        }
    } else if b.byte_at(0) == b'M' && b.byte_at(1) == b'Z' {
        let pe = rd_u32_le(b, 0x3c) as usize;
        if pe + 24 <= b.len() && b.byte_at(pe) == b'P' && b.byte_at(pe + 1) == b'E' && b.byte_at(pe + 2) == 0 && b.byte_at(
            pe + 3,
        ) == 0 {
            let nsec = rd_u16_le(b, pe + 6) as usize;
            let sym_off = rd_u32_le(b, pe + 12) as usize;
            let nsyms = rd_u32_le(b, pe + 16) as usize;
            let opt_sz = rd_u16_le(b, pe + 20) as usize;
            let opt_off = pe + 24;
            let sec_off = opt_off + opt_sz;
            if sym_off != 0 && nsyms != 0 && sec_off + nsec * 40 <= b.len() {
                let mut sec_rva = Vector::<u64>::with_capacity(nsec + 1);
                let mut sec_exec = Vector::<bool>::with_capacity(nsec + 1);
                sec_rva.push(0);
                sec_exec.push(false);
                for si in 0..nsec {
                    let sh = sec_off + si * 40;
                    sec_rva.push(rd_u32_le(b, sh + 12));
                    let ch = rd_u32_le(b, sh + 36);
                    sec_exec.push((ch & 0x20000000u32) != 0);
                }
                let str_off = sym_off + nsyms * 18;
                let mut i: usize = 0;
                while i < nsyms {
                    let eo = sym_off + i * 18;
                    if eo + 18 > b.len() {
                        break;
                    }
                    let val = rd_u32_le(b, eo + 8) as u64;
                    let sec_num = rd_u16_le(b, eo + 12) as i16;
                    let sclass = b.byte_at(eo + 16);
                    let aux = b.byte_at(eo + 17) as usize;
                    if (sclass == 2 || sclass == 3) && sec_num > 0 && sec_num as usize < sec_exec.len() && sec_exec[sec_num as usize] {
                        let z = rd_u32_le(b, eo);
                        let nm = if z == 0 {
                            let so = rd_u32_le(b, eo + 4) as usize;
                            rd_cstr_at(b, str_off + so, b.len())
                        } else {
                            rd_cstr_at(b, eo, eo + 8)
                        };
                        if nm.len() != 0 && nm.byte_at(0) != b'.' {
                            addrs.push(sec_rva[sec_num as usize] + val);
                            names.push(String::from_str(nm));
                        }
                    }
                    i += 1 + aux;
                }
            }
        }
    }

    let n = addrs.len();
    if n == 0 {
        return BinSymTable::empty();
    }
    let mut order = Vector::<usize>::with_capacity(n);
    for i in 0..n {
        order.push(i);
    }
    heapsort_sym_indices(&mut order, &addrs, &names);
    let mut syms = Vector::<BinSym>::with_capacity(n);
    for i in 0..n {
        let idx = order[i];
        let a = addrs[idx];
        if syms.len() != 0 && syms.at(syms.len() - 1).addr == a {
            continue;
        }
        syms.push(BinSym { addr: a, name: names.at(idx).clone() });
    }
    return BinSymTable { syms: syms };
}

fn strip_first_mod_prefix(s: str) str {
    let cut = s.find("__");
    if cut > 0 && cut as usize + 2 < s.len() {
        return s.slice(cut as usize + 2, s.len());
    }
    return s;
}

fn resolve_fn_index(
    raw_name: str,
    exact_map: &Map<String, usize>,
    bare_map: &Map<String, usize>,
    bare_dup: &Set<String>,
) i64 {
    let pnm0 = if raw_name.len() > 1 && raw_name.byte_at(0) == b'_' && !raw_name.starts_with("__sc_") && !raw_name.starts_with(
        "__std",
    ) {
        raw_name.slice(1, raw_name.len())
    } else {
        raw_name
    };
    let dot = pnm0.find(".");
    let pnm = if dot > 0 {
        pnm0.slice(0, dot as usize)
    } else {
        pnm0
    };
    let key = String::from_str(pnm);
    switch exact_map.get(&key) {
        Some(idx) => {
            return (*idx) as i64;
        },
        None => {},
    }
    if pnm == "main" || pnm == "__sc_user_main" || pnm == "__sc_main" {
        let mk = String::from_str("main");
        switch exact_map.get(&mk) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {},
        }
    }
    let stripped = strip_first_mod_prefix(pnm);
    if stripped.len() != pnm.len() {
        let sk = String::from_str(stripped);
        switch exact_map.get(&sk) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {
                if !bare_dup.contains(&sk) {
                    switch bare_map.get(&sk) {
                        Some(idx) => {
                            return (*idx) as i64;
                        },
                        None => {},
                    }
                }
            },
        }
    }
    let mut end = pnm.len();
    while end > 2 {
        let mut found_sep: i64 = -1;
        let mut pos = end - 2;
        loop {
            if pnm.byte_at(pos) == b'_' && pnm.byte_at(pos + 1) == b'_' {
                found_sep = pos as i64;
                break;
            }
            if pos == 0 {
                break;
            }
            pos -= 1;
        }
        if found_sep <= 0 {
            break;
        }
        end = found_sep as usize;
        let cand = String::from_str(pnm.slice(0, end));
        switch exact_map.get(&cand) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {},
        }
        let cstrip = strip_first_mod_prefix(&cand);
        if cstrip.len() != cand.len() {
            let ck = String::from_str(cstrip);
            switch exact_map.get(&ck) {
                Some(idx) => {
                    return (*idx) as i64;
                },
                None => {
                    if !bare_dup.contains(&ck) {
                        switch bare_map.get(&ck) {
                            Some(idx) => {
                                return (*idx) as i64;
                            },
                            None => {},
                        }
                    }
                },
            }
        }
    }
    return -1;
}

// Parse stack-sample `profile_text`, slide-adjust PCs against `bin_syms`, attribute self/inclusive
// sample counts to `fns` and `edges`, and collect unmatched external symbols. Returns
// `(sample_hz, total_samples, matched_stacks, total_stacks, ext_samples)`.
fn apply_sample_profile(
    fns: &mut Vector<FnRecord>,
    edges: &mut Vector<CallEdge>,
    profile_text: str,
    bin_syms: &BinSymTable,
) (u64, u64, usize, usize, Vector<ExtSample>) {
    let (exact_map, bare_map, bare_dup) = build_fn_sym_maps(fns);

    let mut hz: u64 = 999;
    let mut slide: u64 = 0;
    let mut total_samples: u64 = 0;
    let mut total_stacks: usize = 0;
    let mut sym_fallback = Map::<u64, (String, u64)>::new();
    let mut pc_fn_cache = Map::<u64, i64>::new();
    let mut pc_off_cache = Map::<u64, u64>::new();
    let mut pc_ext_cache = Map::<u64, String>::new();
    let mut ext_map = Map::<String, usize>::new();
    let mut ext_samples = Vector::<ExtSample>::new();
    let mut hot_pc_counts = Map::<u64, u64>::new();
    let mut edge_map = Map::<u64, usize>::new();
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        let ek = e.caller as u64 << 32 | e.callee as u64;
        if !edge_map.contains_key(&ek) {
            edge_map.insert(ek, ei);
        }
    }

    let mut pos: usize = 0;
    while pos < profile_text.len() {
        let mut nl = pos;
        while nl < profile_text.len() && profile_text.byte_at(nl) != b'\n' {
            nl += 1;
        }
        let mut line = profile_text.slice(pos, nl);
        if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line = line.slice(0, line.len() - 1);
        }
        pos = if nl < profile_text.len() {
            nl + 1
        } else {
            nl
        };
        if line.starts_with("HZ ") {
            hz = line.slice(3, line.len()).parse_u64().unwrap_or(999);
        } else if line.starts_with("SLIDE ") {
            slide = parse_hex_u64(line.slice(6, line.len()));
        } else if line.starts_with("SYM ") {
            let rest = line.slice(4, line.len());
            let sp1 = rest.find(" ");
            if sp1 > 0 {
                let pc = parse_hex_u64(rest.slice(0, sp1 as usize));
                let rest2 = rest.slice(sp1 as usize + 1, rest.len());
                let sp2 = rest2.find(" ");
                if sp2 > 0 {
                    let saddr = parse_hex_u64(rest2.slice(0, sp2 as usize));
                    let nm = rest2.slice(sp2 as usize + 1, rest2.len());
                    if nm.len() != 0 {
                        sym_fallback.insert(pc, (String::from_str(nm), pc.saturating_sub(saddr)));
                    }
                }
            }
        }
    }

    pos = 0;
    let mut stack_fns = Vector::<i64>::new();
    let mut seen_fns = Vector::<usize>::new();
    let mut seen_exts = Vector::<usize>::new();
    while pos < profile_text.len() {
        let mut nl = pos;
        while nl < profile_text.len() && profile_text.byte_at(nl) != b'\n' {
            nl += 1;
        }
        let mut line = profile_text.slice(pos, nl);
        if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line = line.slice(0, line.len() - 1);
        }
        pos = if nl < profile_text.len() {
            nl + 1
        } else {
            nl
        };
        if !line.starts_with("STACK ") {
            continue;
        }
        let rest = line.slice(6, line.len());
        let sp = rest.find(" ");
        if sp <= 0 {
            continue;
        }
        let cnt = rest.slice(0, sp as usize).parse_u64().unwrap_or(0);
        if cnt == 0 {
            continue;
        }
        total_samples = total_samples.saturating_add(cnt);
        total_stacks += 1;

        stack_fns.clear();
        seen_fns.clear();
        seen_exts.clear();
        let mut lp = sp as usize + 1;
        let mut depth: usize = 0;
        while lp < rest.len() {
            while lp < rest.len() && rest.byte_at(lp) == b' ' {
                lp += 1;
            }
            if lp >= rest.len() {
                break;
            }
            let st = lp;
            while lp < rest.len() && rest.byte_at(lp) != b' ' {
                lp += 1;
            }
            let pc = parse_hex_u64(rest.slice(st, lp));
            let mut fi: i64 = -1;
            let mut off: u64 = 0;
            let mut ext_nm = String::new();
            switch pc_fn_cache.get(&pc) {
                Some(cached) => {
                    fi = *cached;
                    if fi >= 0 {
                        off = *pc_off_cache.get(&pc).unwrap_or(&0u64);
                    } else {
                        switch pc_ext_cache.get(&pc) {
                            Some(en) => {
                                ext_nm = en.clone();
                            },
                            None => {},
                        }
                    }
                },
                None => {
                    let vm_pc = pc.wrapping_sub(slide);
                    let mut sym_name = String::new();
                    switch bin_syms.resolve(vm_pc) {
                        Some((nm, o)) => {
                            sym_name = String::from_str(nm);
                            off = o;
                        },
                        None => {
                            switch sym_fallback.get(&pc) {
                                Some((nm, o)) => {
                                    sym_name = nm.clone();
                                    off = *o;
                                },
                                None => {},
                            }
                        },
                    }
                    if sym_name.len() != 0 {
                        fi = resolve_fn_index(&sym_name, &exact_map, &bare_map, &bare_dup);
                        if fi < 0 {
                            ext_nm = sym_name;
                            pc_ext_cache.insert(pc, ext_nm.clone());
                        } else {
                            pc_off_cache.insert(pc, off);
                        }
                    }
                    pc_fn_cache.insert(pc, fi);
                },
            }
            stack_fns.push(fi);
            if fi >= 0 {
                let ufi = fi as usize;
                let f = fns.index_mut(ufi);
                f.rt_matched = true;
                if depth == 0 {
                    f.rt_self_ops = f.rt_self_ops.saturating_add(cnt);
                    f.rt_blocks = f.rt_blocks.saturating_add(cnt);
                    let pk = ufi as u64 << 32 | off & 0xffffffffu64;
                    let ncnt = hot_pc_counts.get(&pk).unwrap_or(&0u64).saturating_add(cnt);
                    hot_pc_counts.insert(pk, ncnt);
                    if ncnt > f.rt_hottest_execs {
                        f.rt_hottest_execs = ncnt;
                        f.rt_hot_pc_off = off;
                    }
                }
                let mut dup = false;
                for si in 0..seen_fns.len() {
                    if seen_fns[si] == ufi {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    seen_fns.push(ufi);
                    f.rt_incl_ops = f.rt_incl_ops.saturating_add(cnt);
                    f.rt_calls = f.rt_calls.saturating_add(cnt);
                }
            } else if ext_nm.len() != 0 {
                let eidx = switch ext_map.get(&ext_nm) {
                    Some(ix) => *ix,
                    None => {
                        let ix = ext_samples.len();
                        ext_map.insert(ext_nm.clone(), ix);
                        ext_samples.push(ExtSample { name: ext_nm, self_samples: 0, incl_samples: 0 });
                        ix
                    },
                };
                if depth == 0 {
                    ext_samples.index_mut(eidx).self_samples = ext_samples.at(eidx).self_samples.saturating_add(cnt);
                }
                let mut edup = false;
                for si in 0..seen_exts.len() {
                    if seen_exts[si] == eidx {
                        edup = true;
                        break;
                    }
                }
                if !edup {
                    seen_exts.push(eidx);
                    ext_samples.index_mut(eidx).incl_samples = ext_samples.at(eidx).incl_samples.saturating_add(cnt);
                }
            }
            depth += 1;
        }

        if stack_fns.len() >= 2 {
            for k in 0..stack_fns.len() - 1 {
                let callee = stack_fns[k];
                let caller = stack_fns[k + 1];
                if caller >= 0 && callee >= 0 && caller != callee {
                    let ek = caller as u64 << 32 | callee as u64;
                    switch edge_map.get(&ek) {
                        Some(ei) => {
                            edges.index_mut(*ei).runtime_calls = edges.at(*ei).runtime_calls.saturating_add(cnt);
                        },
                        None => {},
                    }
                }
            }
        }
    }

    for i in 1..ext_samples.len() {
        let mut j = i;
        while j > 0 && ext_samples.at(j).self_samples > ext_samples.at(j - 1).self_samples {
            let tmp = ExtSample {
                name: ext_samples.at(j).name.clone(),
                self_samples: ext_samples.at(j).self_samples,
                incl_samples: ext_samples.at(j).incl_samples,
            };
            *ext_samples.index_mut(j) = ExtSample {
                name: ext_samples.at(j - 1).name.clone(),
                self_samples: ext_samples.at(j - 1).self_samples,
                incl_samples: ext_samples.at(j - 1).incl_samples,
            };
            *ext_samples.index_mut(j - 1) = tmp;
            j -= 1;
        }
    }

    let mut matched_fns: usize = 0;
    for fi in 0..fns.len() {
        if fns.at(fi).rt_matched {
            matched_fns += 1;
        }
    }
    return (hz, total_samples, matched_fns, total_stacks, ext_samples);
}

fn build_fn_sym_maps(fns: &Vector<FnRecord>) (Map<String, usize>, Map<String, usize>, Set<String>) {
    let mut exact_map = Map::<String, usize>::new();
    let mut bare_map = Map::<String, usize>::new();
    let mut bare_dup = Set::<String>::new();
    for i in 0..fns.len() {
        let f = fns.at(i);
        if f.symbol.len() != 0 {
            exact_map.insert(f.symbol.clone(), i);
        }
        if f.bare_symbol.len() != 0 {
            if bare_map.contains_key(&f.bare_symbol) {
                bare_dup.insert(f.bare_symbol.clone());
            } else {
                bare_map.insert(f.bare_symbol.clone(), i);
            }
        }
    }
    return (exact_map, bare_map, bare_dup);
}

const fn idom_dominates(idom: &Vector<u32>, undef: u32, hdr: u32, node: u32) bool {
    let mut cur = node;
    let mut guard: u32 = 0;
    while cur != hdr && cur != 0 && cur != undef && guard < 128 {
        cur = idom[cur as usize];
        guard += 1;
    }
    return cur == hdr;
}

// Attribute basic-block execution counts from `prof_entries` onto `fns` and `edges`, propagating
// inclusive runtime ops bottom-up across the SCC condensation DAG. Returns `(total_ops, total_blocks, matched)`.
fn apply_runtime_profile(
    fns: &mut Vector<FnRecord>,
    edges: &mut Vector<CallEdge>,
    sccs: &Vector<Vector<usize>>,
    comp: &Vector<u32>,
    prof_entries: &Vector<ProfileEntry>,
) (u64, u64, usize) {
    let (exact_map, bare_map, bare_dup) = build_fn_sym_maps(fns);

    let mut matched_entries: usize = 0;
    for pi in 0..prof_entries.len() {
        let pe = prof_entries.at(pi);
        let target = resolve_fn_index(&pe.name, &exact_map, &bare_map, &bare_dup);
        if target < 0 {
            continue;
        }
        matched_entries += 1;
        let fi = target as usize;
        let f = fns.index_mut(fi);
        f.rt_matched = true;
        if pe.counts.len() != 0 {
            f.rt_calls = f.rt_calls.saturating_add(pe.counts[0]);
        }
        let mut bsum: u64 = 0;
        for b in 0..pe.counts.len() {
            bsum = bsum.saturating_add(pe.counts[b]);
        }
        f.rt_blocks = f.rt_blocks.saturating_add(bsum);

        if pe.counts.len() == f.nb && f.nb != 0 {
            if f.rt_block_counts.len() == 0 {
                f.rt_block_counts = pe.counts.clone();
                f.rt_exact_blocks = true;
            } else if f.rt_block_counts.len() == f.nb {
                for b in 0..f.nb {
                    f.rt_block_counts.set(b, f.rt_block_counts[b].saturating_add(pe.counts[b]));
                }
            }
        } else {
            let mut avg_ops: u64 = 1;
            if f.nb != 0 {
                let mut sum_o: u64 = 0;
                for b in 0..f.nb {
                    sum_o += f.blk_ops[b];
                }
                avg_ops = sum_o / f.nb as u64;
                if avg_ops == 0 {
                    avg_ops = 1;
                }
            }
            f.rt_self_ops = f.rt_self_ops.saturating_add(bsum.saturating_mul(avg_ops));
            let mut mx: u64 = 0;
            for b in 0..pe.counts.len() {
                if pe.counts[b] > mx {
                    mx = pe.counts[b];
                }
            }
            let denom = if pe.counts.len() != 0 && pe.counts[0] > 0 {
                pe.counts[0]
            } else {
                1u64
            };
            let est_trips = mx / denom;
            if est_trips > f.rt_obs_max_trips {
                f.rt_obs_max_trips = est_trips;
            }
            if mx > f.rt_hottest_execs {
                f.rt_hottest_execs = mx;
                f.rt_hottest_line = f.line;
            }
        }
    }

    let mut total_ops: u64 = 0;
    let mut total_blocks: u64 = 0;
    for fi in 0..fns.len() {
        let f = fns.index_mut(fi);
        if f.rt_exact_blocks && f.rt_block_counts.len() == f.nb {
            let mut ops_sum: u64 = 0;
            let mut hot_score: u64 = 0;
            let mut hot_line = f.line;
            let mut hot_execs: u64 = 0;
            for b in 0..f.nb {
                let c = f.rt_block_counts[b];
                if c == 0 {
                    continue;
                }
                let bo = c.saturating_mul(f.blk_ops[b]);
                ops_sum = ops_sum.saturating_add(bo);
                if bo > hot_score {
                    hot_score = bo;
                    hot_line = f.blk_line[b];
                    hot_execs = c;
                }
            }
            f.rt_self_ops = f.rt_self_ops.saturating_add(ops_sum);
            if hot_execs > f.rt_hottest_execs {
                f.rt_hottest_execs = hot_execs;
                f.rt_hottest_line = hot_line;
            }
            for li in 0..f.loop_headers.len() {
                let h = f.loop_headers[li] as usize;
                let mem = f.loop_members.at(li);
                let h_cnt = f.rt_block_counts[h];
                if h_cnt == 0 {
                    continue;
                }
                let mut pre_entries: u64 = 0;
                for pe in f.preds_off[h]..f.preds_off[h + 1] {
                    let pr = f.preds[pe as usize] as usize;
                    if !mem[pr] {
                        pre_entries = pre_entries.saturating_add(f.rt_block_counts[pr]);
                    }
                }
                if pre_entries == 0 {
                    pre_entries = if f.rt_block_counts[0] > 0 {
                        f.rt_block_counts[0]
                    } else {
                        1u64
                    };
                }
                let avg_trips = h_cnt / pre_entries;
                if avg_trips > f.rt_obs_max_trips {
                    f.rt_obs_max_trips = avg_trips;
                }
            }
        }
        total_ops = total_ops.saturating_add(f.rt_self_ops);
        total_blocks = total_blocks.saturating_add(f.rt_blocks);
    }

    for ei in 0..edges.len() {
        let caller = edges.at(ei).caller;
        let callee = edges.at(ei).callee;
        let blk = edges.at(ei).block as usize;
        let cf = fns.at(caller);
        let rc = if cf.rt_exact_blocks && blk < cf.rt_block_counts.len() {
            cf.rt_block_counts[blk]
        } else if cf.rt_matched && fns.at(callee).rt_calls > 0 {
            let cc = fns.at(callee).rt_calls;
            if cf.rt_blocks < cc {
                cf.rt_blocks
            } else {
                cc
            }
        } else {
            0u64
        };
        edges.index_mut(ei).runtime_calls = rc;
    }

    let mut in_calls_total = Vector::<u64>::new();
    in_calls_total.resize_default(fns.len());
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        if comp[e.caller] != comp[e.callee] {
            in_calls_total.set(e.callee, in_calls_total[e.callee].saturating_add(e.runtime_calls));
        }
    }

    for si in 0..sccs.len() {
        let grp = sccs.at(si);
        let mut scc_self: u64 = 0;
        let mut scc_child: u64 = 0;
        for gi in 0..grp.len() {
            let u = grp[gi];
            scc_self = scc_self.saturating_add(fns.at(u).rt_self_ops);
            let mut u_share: u64 = 0;
            let n_oe = fns.at(u).out_edges.len();
            for j in 0..n_oe {
                let e = edges.at(fns.at(u).out_edges[j]);
                if comp[e.callee] == comp[u] {
                    continue;
                }
                let child_incl = fns.at(e.callee).rt_incl_ops;
                if child_incl == 0 || e.runtime_calls == 0 {
                    continue;
                }
                let denom = in_calls_total[e.callee];
                let share = if denom == 0 {
                    child_incl
                } else {
                    if child_incl > 1000000000000 {
                        (child_incl / denom).saturating_mul(e.runtime_calls)
                    } else {
                        child_incl.saturating_mul(e.runtime_calls) / denom
                    }
                };
                u_share = u_share.saturating_add(share);
            }
            if grp.len() == 1 {
                let cur = fns.at(u).rt_incl_ops.saturating_add(u_share);
                fns.index_mut(u).rt_incl_ops = if cur > total_ops {
                    total_ops
                } else {
                    cur
                };
            } else {
                scc_child = scc_child.saturating_add(u_share);
            }
        }
        if grp.len() == 1 {
            let u = grp[0];
            let cur = fns.at(u).rt_incl_ops.saturating_add(fns.at(u).rt_self_ops);
            fns.index_mut(u).rt_incl_ops = if cur > total_ops {
                total_ops
            } else {
                cur
            };
        } else {
            let scc_tot = scc_self.saturating_add(scc_child);
            let capped = if scc_tot > total_ops {
                total_ops
            } else {
                scc_tot
            };
            for gi in 0..grp.len() {
                fns.index_mut(grp[gi]).rt_incl_ops = capped;
            }
        }
    }

    return (total_ops, total_blocks, matched_entries);
}

// Work-stealing context for precomputing per-module newline offset tables in parallel.
struct ModLinesCtx {
    p: *const loader::Package,
    out: *mut Vector<u32>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn mod_lines_worker(ctx: *const ModLinesCtx) {
    loop {
        let m = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if m >= unsafe (*ctx).n {
            return;
        }
        let p = unsafe &*(*ctx).p;
        unsafe *((*ctx).out + m) = diag::line_starts_of(&p.modules.at(m).source);
    }
}

// Work-stealing context for parallel intraprocedural `analyze_body` runs over kept Core IR functions.
struct BodyParCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    mod_lines: *const Vector<Vector<u32>>,
    bas: *mut Option<BodyAnalysis>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn analyze_body_kept(
    p: &loader::Package,
    keep: &irl::Keep,
    mod_lines: &Vector<Vector<u32>>,
    ki: usize,
    raw: &mut Vector<u8>,
    scratch: &mut ir::CoreBody,
) Option<BodyAnalysis> {
    let nmods = p.modules.len();
    let kb = keep.kept.at(ki);
    if kb.nblocks == 0 || kb.owner.node == ast::NODE_NONE || kb.owner.module as usize >= nmods {
        return None;
    }
    let b = keep.body_or_unpack(ki, raw, scratch);
    let m = b.owner.module;
    let node = b.owner.node;
    let md = p.modules.at(m as usize);
    if !md.has_ast {
        return None;
    }
    let a = p.module_ast_const(m);
    if node as usize >= a.nodes.len() {
        return None;
    }
    let sp = a.at_const(node).span;
    let line = span_line(mod_lines.at(m as usize), md.source.len(), sp);
    let (_, pkg_kind) = pkg_info(p, md.pkg);
    let is_fixed_int = pkg_kind == PKG_STD && is_fixed_width_int_file(&md.file);
    return Some(analyze_body(b, &md.source, mod_lines.at(m as usize), line, is_fixed_int));
}

fn body_par_worker(ctx: *const BodyParCtx) {
    let p = unsafe &*(*ctx).p;
    let keep = unsafe &*(*ctx).keep;
    let mod_lines = unsafe &*(*ctx).mod_lines;
    let mut raw = Vector::<u8>::new();
    let mut scratch = ir::CoreBody::new(ast::DefId { module: 0, node: ast::NODE_NONE }, 0);
    loop {
        let ki = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if ki >= unsafe (*ctx).n {
            return;
        }
        unsafe *((*ctx).bas + ki) = analyze_body_kept(p, keep, mod_lines, ki, &mut raw, &mut scratch);
    }
}

fn finish_kept_record(
    p: &loader::Package,
    keep: &irl::Keep,
    mod_lines: &Vector<Vector<u32>>,
    iface_methods: &Set<u64>,
    mg: &mut mangle::Mangler,
    ki: usize,
    ba: BodyAnalysis,
    fns: &mut Vector<FnRecord>,
    def_to_fn: &mut Map<u64, usize>,
    analyses: &mut Vector<BodyAnalysis>,
) {
    let kb = keep.kept.at(ki);
    let m = kb.owner.module;
    let node = kb.owner.node;
    let md = p.modules.at(m as usize);
    let a = p.module_ast_const(m);
    let sp = a.at_const(node).span;
    let line = span_line(mod_lines.at(m as usize), md.source.len(), sp);
    let (pkg_name, pkg_kind) = pkg_info(p, md.pkg);
    let name = fn_display_name(p, mg, m, node, line);
    let mut sym = String::new();
    let nkind = a.at_const(node).kind;
    let mut is_const_fn = false;
    let dkey = m as u64 << 32 | node as u64;
    let is_iface_default = iface_methods.contains(&dkey);
    if nkind == ast::NodeKind::NODE_FUNCTION {
        let tgt = mg.method_target(m, node);
        let _ = mg.fn_sym(m, node, tgt, &mut sym);
        is_const_fn = a.ext(node).function.is_const();
    }
    let bare = String::from_str(strip_first_mod_prefix(&sym));

    let mut lheaders = Vector::<u32>::with_capacity(ba.loops.len());
    let mut lmembers = Vector::<Vector<bool>>::with_capacity(ba.loops.len());
    for li in 0..ba.loops.len() {
        lheaders.push(ba.loops.at(li).header);
        lmembers.push(ba.loops.at(li).members.clone());
    }
    let fi = fns.len();
    def_to_fn.insert(dkey, fi);
    fns.push(
        FnRecord {
            kept_idx: ki,
            name: name,
            symbol: sym,
            bare_symbol: bare,
            file: md.file.clone(),
            line: line,
            pkg_name: pkg_name,
            pkg_kind: pkg_kind,
            nb: ba.nb,
            max_loop_depth: ba.max_depth,
            recursion: REC_NONE,
            rec_branch_factor: 0,
            rec_has_bitmask: false,
            is_pure: false,
            is_const_fn: is_const_fn,
            is_iface_default: is_iface_default,
            allocs_in_loops: 0,
            indirect_in_loops: 0,
            self_poly: ba.self_poly.clone_poly(),
            incl_poly: ba.self_poly.clone_poly(),
            post_opt_seen: false,
            post_opt_insts: 0,
            post_opt_loop_depth: ba.max_depth,
            blk_ops: ba.blk_ops.clone(),
            blk_line: ba.blk_line.clone(),
            preds_off: ba.preds_off.clone(),
            preds: ba.preds.clone(),
            loop_headers: lheaders,
            loop_members: lmembers,
            rt_matched: false,
            rt_exact_blocks: false,
            rt_calls: 0,
            rt_blocks: 0,
            rt_self_ops: 0,
            rt_incl_ops: 0,
            rt_hottest_line: line,
            rt_hottest_execs: 0,
            rt_hot_pc_off: 0,
            rt_obs_max_trips: 0,
            rt_block_counts: Vector::<u64>::new(),
            out_edges: Vector::<usize>::new(),
            in_edges: Vector::<usize>::new(),
        },
    );
    analyses.push(ba);
}

/// Run Core IR static complexity analysis, interprocedural SCC propagation, optional runtime
/// profile linking (auto-detecting sample vs block-count profiles), and rewrite suggestion generation.
/// Functions are assembled in canonical `(module, node)` order so output is independent of worker count.
pub(package) fn analyze(
    p: &loader::Package,
    keep: &irl::Keep,
    profile_text: str,
    has_runtime: bool,
    include_std: bool,
    bin_syms: &BinSymTable,
) HotspotReport {
    let nmods = p.modules.len();
    let mut mod_lines = Vector::<Vector<u32>>::with_capacity(nmods);
    if p.jobs != 1 && nmods > 1 {
        let mut nw = if p.jobs == 0 {
            1usize
        } else {
            p.jobs as usize
        };
        if nw > nmods {
            nw = nmods;
        }
        if nw > 1 {
            for _ in 0..nmods {
                mod_lines.push(Vector::<u32>::new());
            }
            let ml_ctx = ModLinesCtx { p: p, out: mod_lines.index_mut(0), next: atm::Atomic::<usize>::new(0), n: nmods };
            prt::set_stack_size(8usize << 20);
            prt::set_worker_count(nw);
            let wg = psy::WaitGroup::new();
            let ctx_addr = ((&ml_ctx) as *const ModLinesCtx) as usize;
            for _ in 1..nw {
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    mod_lines_worker(ctx_addr as *const ModLinesCtx);
                    wgc.done();
                };
            }
            mod_lines_worker(&ml_ctx);
            wg.wait_masked();
        } else {
            for m in 0..nmods {
                mod_lines.push(diag::line_starts_of(&p.modules.at(m).source));
            }
        }
    } else {
        for m in 0..nmods {
            mod_lines.push(diag::line_starts_of(&p.modules.at(m).source));
        }
    }

    let mut fns = Vector::<FnRecord>::new();
    let mut def_to_fn = Map::<u64, usize>::new();
    let mut analyses = Vector::<BodyAnalysis>::new();

    let mut iface_methods = Set::<u64>::new();
    for m in 0..nmods {
        let md = p.modules.at(m);
        if !md.has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ast::ModuleId);
        if a.root == ast::NODE_NONE || a.root as usize >= a.nodes.len() {
            continue;
        }
        if a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
            continue;
        }
        let items = a.at_const(a.root).as_data.program.items;
        for ii in 0..items.len {
            let nid = a.list(items)[ii as usize];
            if nid != ast::NODE_NONE && nid as usize < a.nodes.len() && a.at_const(nid).kind == ast::NodeKind::NODE_INTERFACE {
                let mlist = a.ext(nid).interface_def.items;
                for mi in 0..mlist.len {
                    let mid = a.list(mlist)[mi as usize];
                    if mid != ast::NODE_NONE && mid as usize < a.nodes.len() && a.at_const(mid).kind == ast::NodeKind::NODE_FUNCTION {
                        iface_methods.insert(m as u64 << 32 | mid as u64);
                    }
                }
            }
        }
    }

    let nk = keep.kept.len();
    let mut order = Vector::<u128>::with_capacity(nk);
    for ki in 0..nk {
        let o = keep.kept.at(ki).owner;
        order.push((o.module as u64 << 32 | o.node as u64) as u128 << 32 | ki as u64);
    }
    order.sort();
    let par_k = p.jobs != 1 && nk > 1;
    let mut nw_k = if p.jobs == 0 {
        1usize
    } else {
        p.jobs as usize
    };
    if nw_k > nk {
        nw_k = nk;
    }
    let mut mg = mangle::Mangler::new(p);
    if par_k && nw_k > 1 {
        let mut bas = Vector::<Option<BodyAnalysis>>::with_capacity(nk);
        for _ in 0..nk {
            bas.push(None);
        }
        let ctx = BodyParCtx {
            p: p,
            keep: keep,
            mod_lines: &mod_lines,
            bas: bas.index_mut(0),
            next: atm::Atomic::<usize>::new(0),
            n: nk,
        };
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw_k);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const BodyParCtx) as usize;
        for _ in 1..nw_k {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                body_par_worker(ctx_addr as *const BodyParCtx);
                wgc.done();
            };
        }
        body_par_worker(&ctx);
        wg.wait_masked();
        fns.reserve(nk);
        analyses.reserve(nk);
        for oi in 0..nk {
            let ki = (order[oi] & 0xFFFFFFFF) as usize;
            let bo = replace(bas.index_mut(ki), Option::<BodyAnalysis>::None);
            if bo.is_some() {
                finish_kept_record(
                    p,
                    keep,
                    &mod_lines,
                    &iface_methods,
                    &mut mg,
                    ki,
                    bo.unwrap(),
                    &mut fns,
                    &mut def_to_fn,
                    &mut analyses,
                );
            }
        }
    } else {
        let mut h_raw = Vector::<u8>::new();
        let mut h_body = ir::CoreBody::new(ast::DefId { module: 0, node: ast::NODE_NONE }, 0);
        for oi in 0..nk {
            let ki = (order[oi] & 0xFFFFFFFF) as usize;
            let bo = analyze_body_kept(p, keep, &mod_lines, ki, &mut h_raw, &mut h_body);
            if bo.is_some() {
                finish_kept_record(
                    p,
                    keep,
                    &mod_lines,
                    &iface_methods,
                    &mut mg,
                    ki,
                    bo.unwrap(),
                    &mut fns,
                    &mut def_to_fn,
                    &mut analyses,
                );
            }
        }
    }

    let mut edges = Vector::<CallEdge>::new();
    let mut alerts = Vector::<AlertRecord>::new();
    let mut s_raw = Vector::<u8>::new();
    let mut s_body = ir::CoreBody::new(ast::DefId { module: 0, node: ast::NODE_NONE }, 0);
    for fi in 0..fns.len() {
        let ki = fns.at(fi).kept_idx;
        let b = keep.body_or_unpack(ki, &mut s_raw, &mut s_body);
        let ba = analyses.at(fi);
        let m = b.owner.module;
        let md = p.modules.at(m as usize);
        for blk in 0..ba.nb {
            if ba.cold[blk] {
                continue;
            }
            let bk = b.block(blk as u32);
            let t = bk.term;
            if t.kind == ir::TM_CALL {
                let sline = if t.span.end > t.span.start {
                    span_line(mod_lines.at(m as usize), md.source.len(), t.span)
                } else {
                    ba.blk_line[blk]
                };
                if t.callee.node != ast::NODE_NONE {
                    if ba.blk_depth[blk] > 0 {
                        let cname = def_callee_short_name(p, t.callee);
                        if is_alloc_or_grow_name(&cname) {
                            fns.index_mut(fi).allocs_in_loops += 1;
                            if visible_fn(fns.at(fi), include_std) {
                                alerts.push(
                                    AlertRecord {
                                        kind: "alloc-in-loop",
                                        file: fns.at(fi).file.clone(),
                                        line: sline,
                                        detail: format(
                                            "{} calls '{}' inside loop depth {} (mult {})",
                                            fns.at(fi).name.as_str(),
                                            cname.as_str(),
                                            ba.blk_depth[blk],
                                            ba.blk_mult.at(blk).format_full().as_str(),
                                        ),
                                        runtime_calls: 0,
                                        severity_rank: ba.blk_depth[blk] as u64 << 40,
                                    },
                                );
                            }
                        }
                    }
                    let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
                    switch def_to_fn.get(&ckey) {
                        Some(cidx) => {
                            let callee = *cidx;
                            if !fns.at(callee).is_iface_default {
                                let ei = edges.len();
                                edges.push(
                                    CallEdge {
                                        caller: fi,
                                        callee: callee,
                                        block: blk as u32,
                                        line: sline,
                                        loop_depth: ba.blk_depth[blk],
                                        site_mult: ba.blk_mult.at(blk).clone_poly(),
                                        runtime_calls: 0,
                                        is_tail_jump: false,
                                    },
                                );
                                fns.index_mut(fi).out_edges.push(ei);
                                fns.index_mut(callee).in_edges.push(ei);
                            }
                        },
                        None => {},
                    }
                } else if ba.blk_depth[blk] > 0 {
                    fns.index_mut(fi).indirect_in_loops += 1;
                }
            }
        }
        for ti in 0..b.tail_jumps.len() {
            let tblk = b.tail_jumps[ti] as usize;
            if tblk < ba.nb && !ba.cold[tblk] {
                let ei = edges.len();
                edges.push(
                    CallEdge {
                        caller: fi,
                        callee: fi,
                        block: tblk as u32,
                        line: ba.blk_line[tblk],
                        loop_depth: ba.blk_depth[tblk],
                        site_mult: ba.blk_mult.at(tblk).clone_poly(),
                        runtime_calls: 0,
                        is_tail_jump: true,
                    },
                );
                fns.index_mut(fi).out_edges.push(ei);
                fns.index_mut(fi).in_edges.push(ei);
            }
        }
    }

    let (comp, sccs) = compute_sccs(&fns, &edges);

    for si in 0..sccs.len() {
        let grp = sccs.at(si);
        let mut is_rec = grp.len() > 1;
        let mut max_path_rec_sites: u32 = 0;
        let mut any_tail = false;
        let mut any_non_tail = false;
        let mut any_halved = false;
        let mut any_stepped_scalar = false;
        let mut any_const_capped = false;
        let mut any_in_loop = false;
        let mut best_loop_rec: u8 = REC_NONE;
        let mut best_loop_branch: u8 = 0;
        let mut best_loop_bitmask = false;

        for gi in 0..grp.len() {
            let u = grp[gi];
            let kb = keep.body_or_unpack(fns.at(u).kept_idx, &mut s_raw, &mut s_body);
            let ba_u = analyses.at(u);
            let msrc = p.modules.at(kb.owner.module as usize).source.as_str();
            let oe = &fns.at(u).out_edges;
            let mut is_rec_blk = Vector::<bool>::new();
            is_rec_blk.resize_default(ba_u.nb);
            let mut has_u_rec = false;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] == comp[u] {
                    is_rec = true;
                    has_u_rec = true;
                    if e.block as usize < ba_u.nb {
                        is_rec_blk.set(e.block as usize, true);
                    }
                    if e.is_tail_jump {
                        any_tail = true;
                    } else {
                        any_non_tail = true;
                        if call_arg_is_halved(kb, msrc, e.block) {
                            any_halved = true;
                        }
                        let sk = call_arg_stepped_kind(p, kb, msrc, ba_u, e.block);
                        if sk == 2 {
                            any_stepped_scalar = true;
                        } else if sk == 1 {
                            any_const_capped = true;
                        }
                    }
                    if e.loop_depth > 0 {
                        any_in_loop = true;
                        let (rk, rb, bm) = if e.callee == u {
                            classify_rec_in_loop(p, kb, msrc, ba_u, e.block)
                        } else {
                            (REC_TREE, 0u8, false)
                        };
                        if rec_in_loop_rank(rk, rb) > rec_in_loop_rank(best_loop_rec, best_loop_branch) {
                            best_loop_rec = rk;
                            best_loop_branch = rb;
                            best_loop_bitmask = bm;
                        } else if rk == REC_FACTORIAL && bm {
                            best_loop_bitmask = true;
                        }
                    }
                }
            }
            if has_u_rec {
                let u_path_rec = max_acyclic_path_rec_calls(kb, ba_u, &is_rec_blk);
                if u_path_rec > max_path_rec_sites {
                    max_path_rec_sites = u_path_rec;
                }
            }
        }

        let mut scc_base = Poly::zero();
        for gi in 0..grp.len() {
            let u = grp[gi];
            let mut inc = fns.at(u).self_poly.clone_poly();
            let oe = &fns.at(u).out_edges;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] != comp[u] {
                    let child_cost = e.site_mult.mul_interproc(&fns.at(e.callee).incl_poly);
                    inc = inc.add(&child_cost);
                }
            }
            fns.index_mut(u).incl_poly = inc.clone_poly();
            scc_base = scc_base.add(&inc);
        }

        let mut scc_pure = true;
        for gi in 0..grp.len() {
            let u = grp[gi];
            let kb = keep.body_or_unpack(fns.at(u).kept_idx, &mut s_raw, &mut s_body);
            if !body_locally_pure(p, kb, &def_to_fn) {
                scc_pure = false;
                break;
            }
            let oe = &fns.at(u).out_edges;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] != comp[u] && !fns.at(e.callee).is_pure {
                    scc_pure = false;
                    break;
                }
            }
            if !scc_pure {
                break;
            }
        }
        for gi in 0..grp.len() {
            fns.index_mut(grp[gi]).is_pure = scc_pure;
        }

        if is_rec {
            let mut rec_kind = REC_LINEAR;
            let mut branch_b: u8 = 0;
            let mut rec_factor = Poly::var_n();
            let mut div_one_n = false;
            if any_in_loop {
                if best_loop_rec == REC_SUPER_EXP {
                    rec_kind = REC_SUPER_EXP;
                    rec_factor = Poly::n_pow_n();
                    div_one_n = true;
                } else if best_loop_rec == REC_FACTORIAL {
                    rec_kind = REC_FACTORIAL;
                    rec_factor = Poly::fact_n();
                    div_one_n = true;
                } else if best_loop_rec == REC_IN_LOOP_CONST {
                    rec_kind = REC_IN_LOOP_CONST;
                    branch_b = best_loop_branch;
                    rec_factor = Poly::exp_n(branch_b);
                } else if best_loop_rec == REC_BOUNDED {
                    rec_kind = REC_BOUNDED;
                    rec_factor = Poly::constant(8);
                } else {
                    rec_kind = REC_TREE;
                    rec_factor = Poly::var_n();
                    div_one_n = true;
                }
            } else if max_path_rec_sites >= 2 && any_halved {
                rec_kind = REC_DIV_CONQ;
                let dom = scc_base.dominant();
                if dom.deg == 0 && dom.log_deg == 0 {
                    rec_factor = Poly::var_n();
                } else if dom.deg == 1 {
                    rec_factor = Poly::log_n();
                } else {
                    rec_factor = Poly::constant(2);
                }
            } else if max_path_rec_sites >= 2 && any_stepped_scalar {
                rec_kind = REC_BRANCH;
                branch_b = clamp_u8(max_path_rec_sites, 8);
                rec_factor = Poly::exp_n(branch_b);
            } else if any_const_capped && !any_stepped_scalar {
                rec_kind = REC_BOUNDED;
                rec_factor = Poly::constant(8);
            } else if max_path_rec_sites >= 2 {
                rec_kind = REC_TREE;
                rec_factor = Poly::var_n();
            } else if any_halved {
                rec_kind = REC_LOG;
                let dom = scc_base.dominant();
                if dom.deg == 0 {
                    rec_factor = Poly::log_n();
                } else {
                    rec_factor = Poly::constant(2);
                }
            } else if grp.len() > 1 {
                rec_kind = REC_MUTUAL;
                rec_factor = Poly::var_n();
            } else if any_tail && !any_non_tail {
                rec_kind = REC_TAIL;
                rec_factor = Poly::var_n();
            } else {
                rec_kind = REC_LINEAR;
                rec_factor = Poly::var_n();
            }

            let base_adj = if div_one_n {
                poly_div_n(&scc_base)
            } else {
                scc_base.clone_poly()
            };
            let scc_total = base_adj.mul_interproc(&rec_factor);
            for gi in 0..grp.len() {
                let u = grp[gi];
                fns.index_mut(u).recursion = rec_kind;
                fns.index_mut(u).rec_branch_factor = branch_b;
                fns.index_mut(u).rec_has_bitmask = best_loop_bitmask;
                let self_adj = if div_one_n {
                    poly_div_n(&fns.at(u).self_poly)
                } else {
                    fns.at(u).self_poly.clone_poly()
                };
                let new_self = self_adj.mul_interproc(&rec_factor);
                fns.index_mut(u).self_poly = new_self;
                fns.index_mut(u).incl_poly = scc_total.clone_poly();
                let is_hi_rec = rec_kind == REC_BRANCH || rec_kind == REC_IN_LOOP_CONST || rec_kind == REC_FACTORIAL || rec_kind == REC_SUPER_EXP;
                if is_hi_rec && visible_fn(fns.at(u), include_std) {
                    let akind: str<'static> = if rec_kind == REC_SUPER_EXP {
                        "super-exponential-recursion"
                    } else if rec_kind == REC_FACTORIAL {
                        "factorial-recursion"
                    } else {
                        "exponential-recursion"
                    };
                    alerts.push(
                        AlertRecord {
                            kind: akind,
                            file: fns.at(u).file.clone(),
                            line: fns.at(u).line,
                            detail: format(
                                "{} has {} recursion -> {}",
                                fns.at(u).name.as_str(),
                                rec_kind_name(rec_kind),
                                fns.at(u).self_poly.format_big_o().as_str(),
                            ),
                            runtime_calls: 0,
                            severity_rank: fns.at(u).self_poly.asymptotic_rank(),
                        },
                    );
                }
            }
        }
    }

    let mut total_rt_ops: u64 = 0;
    let mut total_rt_blocks: u64 = 0;
    let mut matched_entries: usize = 0;
    let mut total_prof_entries: usize = 0;
    let mut is_sample = false;
    let mut sample_hz: u64 = 0;
    let mut total_samples: u64 = 0;
    let mut ext_samples = Vector::<ExtSample>::new();
    if has_runtime && profile_text.len() != 0 {
        if profile_text.starts_with("SC_SAMPLE_PROFILE ") {
            is_sample = true;
            let (hz, tot, mf, ts, exts) = apply_sample_profile(&mut fns, &mut edges, profile_text, bin_syms);
            sample_hz = hz;
            total_samples = tot;
            total_rt_ops = tot;
            total_rt_blocks = tot;
            matched_entries = mf;
            total_prof_entries = ts;
            ext_samples = exts;
        } else {
            let prof_entries = parse_block_profile(profile_text);
            total_prof_entries = prof_entries.len();
            let (to, tb, me) = apply_runtime_profile(&mut fns, &mut edges, &sccs, &comp, &prof_entries);
            total_rt_ops = to;
            total_rt_blocks = tb;
            matched_entries = me;
        }
    }

    for ei in 0..edges.len() {
        let e = edges.at(ei);
        if e.loop_depth == 0 || e.site_mult.is_const_order() {
            continue;
        }
        let caller = fns.at(e.caller);
        let callee = fns.at(e.callee);
        if !visible_fn(caller, include_std) {
            continue;
        }
        if (!callee.self_poly.is_const_order() || callee.recursion != REC_NONE) && e.caller != e.callee {
            let amp = e.site_mult.mul_interproc(&callee.self_poly);
            alerts.push(
                AlertRecord {
                    kind: "amplified-call",
                    file: caller.file.clone(),
                    line: e.line,
                    detail: format(
                        "{} calls {} ({}) in loop(d={}) -> {}",
                        caller.name.as_str(),
                        callee.name.as_str(),
                        callee.self_poly.format_big_o().as_str(),
                        e.loop_depth,
                        amp.format_big_o().as_str(),
                    ),
                    runtime_calls: e.runtime_calls,
                    severity_rank: amp.asymptotic_rank(),
                },
            );
        }
    }

    let mut ranked = Vector::<usize>::with_capacity(fns.len());
    for i in 0..fns.len() {
        ranked.push(i);
    }
    let use_rt = has_runtime && total_rt_ops > 0 || is_sample && total_samples > 0;
    for i in 1..ranked.len() {
        let key = ranked[i];
        let mut j = i;
        while j > 0 && fn_ranks_before(fns.at(key), fns.at(ranked[j - 1]), use_rt) {
            ranked.set(j, ranked[j - 1]);
            j -= 1;
        }
        ranked.set(j, key);
    }

    let mut suggestions = collect_rewrite_suggestions(
        p,
        keep,
        &fns,
        &ranked,
        &analyses,
        &edges,
        &comp,
        &def_to_fn,
        &mod_lines,
        include_std,
    );
    if is_sample {
        for i in 0..suggestions.len() {
            let sg = suggestions.index_mut(i);
            if sg.runtime_execs == 0 && sg.fn_idx < fns.len() {
                sg.runtime_execs = fns.at(sg.fn_idx).rt_self_ops;
            }
        }
    }

    for i in 1..alerts.len() {
        let mut j = i;
        while j > 0 && alert_ranks_before(alerts.at(j), alerts.at(j - 1), use_rt) {
            alerts.swap(j, j - 1);
            j -= 1;
        }
    }
    let mut dedup_alerts = Vector::<AlertRecord>::with_capacity(alerts.len());
    let mut seen_alerts = Set::<String>::new();
    for i in 0..alerts.len() {
        let al = alerts.at(i);
        let akey = format("{}:{}:{}", al.kind, al.file.as_str(), al.line);
        if !seen_alerts.contains(&akey) {
            seen_alerts.insert(akey);
            dedup_alerts.push(
                AlertRecord {
                    kind: al.kind,
                    file: al.file.clone(),
                    line: al.line,
                    detail: al.detail.clone(),
                    runtime_calls: al.runtime_calls,
                    severity_rank: al.severity_rank,
                },
            );
        }
    }
    alerts = dedup_alerts;

    for i in 1..suggestions.len() {
        let mut j = i;
        while j > 0 && suggestion_ranks_before(suggestions.at(j), suggestions.at(j - 1), use_rt) {
            suggestions.swap(j, j - 1);
            j -= 1;
        }
    }
    let mut dedup_sugs = Vector::<RewriteSuggestion>::with_capacity(suggestions.len());
    let mut seen_sugs = Set::<String>::new();
    for i in 0..suggestions.len() {
        let sg = suggestions.at(i);
        if sg.reduction == "order" && sg.before_big_o == sg.after_big_o {
            continue;
        }
        let skey = format("{}:{}:{}", sg.fn_idx, sg.line, sg.kind);
        if !seen_sugs.contains(&skey) {
            seen_sugs.insert(skey);
            dedup_sugs.push(clone_suggestion(sg));
        }
    }
    suggestions = dedup_sugs;

    return HotspotReport {
        fns: fns,
        edges: edges,
        alerts: alerts,
        suggestions: suggestions,
        ranked: ranked,
        has_runtime: use_rt || is_sample,
        is_sample: is_sample,
        sample_hz: sample_hz,
        total_samples: total_samples,
        ext_samples: ext_samples,
        post_opt: false,
        opt_level: p.opt,
        total_rt_ops: total_rt_ops,
        total_rt_blocks: total_rt_blocks,
        matched_profile_entries: matched_entries,
        total_profile_entries: total_prof_entries,
    };
}

const fn path_tail(p: str) str {
    let mut i = p.len();
    while i > 0 {
        i -= 1;
        let c = p[i];
        if c == b'/' || c == b'\\' {
            return p.slice(i + 1, p.len());
        }
    }
    return p;
}

const fn is_panic_sym_name(s: str) bool {
    return s.contains("panic") || s.contains("bounds_fail") || s.contains("index_fail");
}

// Compute per-block natural loop nesting depths on a post-optimization LIR body `b` via dominator
// back-edge discovery; populates `out_depth` and returns the maximum nesting depth.
fn lir_body_loop_depths(b: &lir_ir::Body, out_depth: &mut Vector<u32>) u32 {
    let nb = b.blocks.len();
    out_depth.truncate(0);
    out_depth.resize_default(nb);
    if nb <= 1 {
        return 0;
    }

    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    let mut succ_e = Vector::<u32>::with_capacity(8);
    let mut total_e: usize = 0;
    for u in 0..nb {
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb {
                pred_cnt.set(v, pred_cnt[v] + 1);
                total_e += 1;
            }
        }
    }
    let mut p_off = Vector::<u32>::with_capacity(nb + 1);
    let mut cur: u32 = 0;
    for u in 0..nb {
        p_off.push(cur);
        cur += pred_cnt[u];
    }
    p_off.push(cur);
    let mut preds = Vector::<u32>::new();
    preds.resize_default(total_e);
    let mut fill = p_off.clone();
    for u in 0..nb {
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb {
                let pos = fill[v] as usize;
                preds.set(pos, u as u32);
                fill.set(v, (pos + 1) as u32);
            }
        }
    }

    let mut reach = Vector::<bool>::new();
    reach.resize_default(nb);
    let mut bfs = Vector::<u32>::with_capacity(nb);
    reach.set(0, true);
    bfs.push(0);
    let mut qi: usize = 0;
    while qi < bfs.len() {
        let u = bfs[qi] as usize;
        qi += 1;
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb && !reach[v] {
                reach.set(v, true);
                bfs.push(v as u32);
            }
        }
    }

    let mut rank = Vector::<u32>::new();
    rank.resize_default(nb);
    for i in 0..bfs.len() {
        rank.set(bfs[i] as usize, i as u32);
    }
    let undef = nb as u32;
    let mut idom = Vector::<u32>::with_capacity(nb);
    for _u in 0..nb {
        idom.push(undef);
    }
    idom.set(0, 0);
    for _iter in 0..64 {
        let mut changed = false;
        for bi in 1..bfs.len() {
            let u = bfs[bi] as usize;
            let ps = p_off[u] as usize;
            let pe = p_off[u + 1] as usize;
            let mut new_idom = undef;
            for pi in ps..pe {
                let pr = preds[pi] as usize;
                if idom[pr] == undef {
                    continue;
                }
                if new_idom == undef {
                    new_idom = pr as u32;
                } else {
                    let mut f1 = pr as u32;
                    let mut f2 = new_idom;
                    let mut guard: u32 = 0;
                    while f1 != f2 && guard < 128 {
                        guard += 1;
                        while rank[f1 as usize] > rank[f2 as usize] && f1 != 0 && guard < 128 {
                            f1 = idom[f1 as usize];
                            guard += 1;
                        }
                        while rank[f2 as usize] > rank[f1 as usize] && f2 != 0 && guard < 128 {
                            f2 = idom[f2 as usize];
                            guard += 1;
                        }
                    }
                    new_idom = if f1 == f2 {
                        f1
                    } else {
                        0
                    };
                }
            }
            if new_idom != undef && new_idom != idom[u] {
                idom.set(u, new_idom);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut hdr_seen = Vector::<bool>::new();
    hdr_seen.resize_default(nb);
    let mut in_lp = Vector::<bool>::new();
    let mut wl = Vector::<u32>::new();
    let mut max_d: u32 = 0;
    for u in 0..nb {
        if !reach[u] {
            continue;
        }
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let h = b.edge_target(succ_e[si]) as usize;
            if h >= nb || !reach[h] {
                continue;
            }
            if !idom_dominates(&idom, undef, h as u32, u as u32) || hdr_seen[h] {
                continue;
            }
            hdr_seen.set(h, true);
            in_lp.truncate(0);
            in_lp.resize_default(nb);
            wl.truncate(0);
            in_lp.set(h, true);
            if !in_lp[u] {
                in_lp.set(u, true);
                wl.push(u as u32);
            }
            let hps = p_off[h] as usize;
            let hpe = p_off[h + 1] as usize;
            for hpi in hps..hpe {
                let hp = preds[hpi] as usize;
                if !reach[hp] || in_lp[hp] {
                    continue;
                }
                if idom_dominates(&idom, undef, h as u32, hp as u32) {
                    in_lp.set(hp, true);
                    wl.push(hp as u32);
                }
            }
            while wl.len() != 0 {
                let cur_n = wl.pop().unwrap() as usize;
                let ps = p_off[cur_n] as usize;
                let pe = p_off[cur_n + 1] as usize;
                for pi in ps..pe {
                    let pr = preds[pi] as usize;
                    if reach[pr] && !in_lp[pr] {
                        in_lp.set(pr, true);
                        wl.push(pr as u32);
                    }
                }
            }
            for bi in 0..nb {
                if in_lp[bi] {
                    let nd = out_depth[bi] + 1;
                    out_depth.set(bi, nd);
                    if nd > max_d && (b.blocks[bi].flags & lir_ir::BLOCK_COLD) == 0 {
                        max_d = nd;
                    }
                }
            }
        }
    }
    return max_d;
}

fn lir_block_is_trap(pkg: &lir_ir::Package, b: &lir_ir::Body, bi: usize) bool {
    if bi >= b.blocks.len() {
        return false;
    }
    let bk = b.blocks[bi];
    if bk.len == 0 {
        return false;
    }
    let last = b.insts[(bk.start + bk.len - 1) as usize];
    if last.op == lir_ir::O_PANIC {
        return true;
    }
    for idx in bk.start as usize..(bk.start + bk.len) as usize {
        let inst = b.insts[idx];
        if inst.op == lir_ir::O_PANIC {
            return true;
        }
        if inst.op == lir_ir::O_CALL && inst.a as usize < b.syms.len() {
            let ps = b.syms[inst.a as usize] as usize;
            if ps < pkg.syms.len() && is_panic_sym_name(pkg.spell(pkg.syms[ps].name)) {
                return true;
            }
        }
    }
    return false;
}

// Work-stealing context for parallel post-optimization LIR scanning over lowered package symbols.
struct PostOptParCtx {
    pkg: *const lir_ir::Package,
    syms: *const usize,
    names: *mut String,
    pfs: *mut Option<PostOptFn>,
    divs: *mut Vector<String>,
    panics: *mut Vector<String>,
    callees: *mut Vector<String>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn summarize_one_lir_fn(
    pkg: &lir_ir::Package,
    s: usize,
    depths: &mut Vector<u32>,
    succ_e: &mut Vector<u32>,
    out_name: &mut String,
    out_pf: &mut Option<PostOptFn>,
    div_sites: &mut Vector<String>,
    panic_sites: &mut Vector<String>,
    callees: &mut Vector<String>,
) {
    let sym = pkg.syms[s];
    let b = pkg.bodies.at(sym.def as usize);
    let max_d = lir_body_loop_depths(b, depths);
    let mut pf = PostOptFn {
        insts: b.insts.len() as u32,
        blocks: b.blocks.len() as u32,
        max_loop_depth: max_d,
        has_div_rem_in_loop: false,
        has_panic_in_loop: false,
        has_indirect_in_loop: false,
        loop_callees: Set::<String>::new(),
        loop_div_lines: Set::<u32>::new(),
        loop_panic_lines: Set::<u32>::new(),
        loop_call_lines: Set::<u32>::new(),
    };

    for bi in 0..b.blocks.len() {
        if (*depths)[bi] == 0 {
            continue;
        }
        let bk = b.blocks[bi];
        if (bk.flags & lir_ir::BLOCK_COLD) != 0 || bk.len == 0 {
            continue;
        }
        for idx in bk.start as usize..(bk.start + bk.len) as usize {
            let inst = b.insts[idx];
            let mut line: u32 = 0;
            let mut file_tail: str = "";
            if idx < b.locs.len() {
                let lid = b.locs[idx] as usize;
                if lid != 0 && lid < b.lines.len() {
                    let loc = b.lines[lid];
                    line = loc.line;
                    if loc.file as usize < pkg.files.len() {
                        file_tail = path_tail(pkg.spell(pkg.files[loc.file as usize]));
                    }
                }
            }
            if inst.op == lir_ir::O_SDIV || inst.op == lir_ir::O_UDIV || inst.op == lir_ir::O_SREM || inst.op == lir_ir::O_UREM {
                pf.has_div_rem_in_loop = true;
                if line != 0 {
                    pf.loop_div_lines.insert(line);
                    if file_tail.len() != 0 {
                        div_sites.push(format("{}:{}", file_tail, line));
                    }
                }
            } else if inst.op == lir_ir::O_PANIC {
                pf.has_panic_in_loop = true;
                if line != 0 {
                    pf.loop_panic_lines.insert(line);
                    if file_tail.len() != 0 {
                        panic_sites.push(format("{}:{}", file_tail, line));
                    }
                }
            } else if inst.op == lir_ir::O_CALL {
                if inst.a as usize < b.syms.len() {
                    let ps = b.syms[inst.a as usize] as usize;
                    if ps < pkg.syms.len() {
                        let cname = pkg.spell(pkg.syms[ps].name);
                        if is_panic_sym_name(cname) {
                            pf.has_panic_in_loop = true;
                            if line != 0 {
                                pf.loop_panic_lines.insert(line);
                                if file_tail.len() != 0 {
                                    panic_sites.push(format("{}:{}", file_tail, line));
                                }
                            }
                        } else {
                            pf.loop_callees.insert(String::from_str(cname));
                            callees.push(String::from_str(cname));
                            if line != 0 {
                                pf.loop_call_lines.insert(line);
                            }
                        }
                    }
                }
            } else if inst.op == lir_ir::O_CALLIND {
                pf.has_indirect_in_loop = true;
            }
        }
        let term_idx = (bk.start + bk.len - 1) as usize;
        let term = b.insts[term_idx];
        if term.op == lir_ir::O_BR || term.op == lir_ir::O_SWITCH {
            b.succ_edges(term, succ_e);
            for si in 0..succ_e.len() {
                let tgt = b.edge_target((*succ_e)[si]) as usize;
                if tgt < b.blocks.len() && lir_block_is_trap(pkg, b, tgt) {
                    pf.has_panic_in_loop = true;
                    let mut pline: u32 = 0;
                    let mut pfile: str = "";
                    if term_idx < b.locs.len() {
                        let lid = b.locs[term_idx] as usize;
                        if lid != 0 && lid < b.lines.len() {
                            let loc = b.lines[lid];
                            pline = loc.line;
                            if loc.file as usize < pkg.files.len() {
                                pfile = path_tail(pkg.spell(pkg.files[loc.file as usize]));
                            }
                        }
                    }
                    if pline != 0 {
                        pf.loop_panic_lines.insert(pline);
                        if pfile.len() != 0 {
                            panic_sites.push(format("{}:{}", pfile, pline));
                        }
                    }
                    break;
                }
            }
        }
    }
    *out_name = String::from_str(pkg.spell(sym.name));
    *out_pf = Some(pf);
}

fn post_opt_worker(ctx: *const PostOptParCtx) {
    let pkg = unsafe &*(*ctx).pkg;
    let mut depths = Vector::<u32>::new();
    let mut succ_e = Vector::<u32>::with_capacity(8);
    loop {
        let k = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= unsafe (*ctx).n {
            return;
        }
        let s = unsafe *((*ctx).syms + k);
        summarize_one_lir_fn(
            pkg,
            s,
            &mut depths,
            &mut succ_e,
            unsafe &mut *((*ctx).names + k),
            unsafe &mut *((*ctx).pfs + k),
            unsafe &mut *((*ctx).divs + k),
            unsafe &mut *((*ctx).panics + k),
            unsafe &mut *((*ctx).callees + k),
        );
    }
}

/// Extract compact post-optimization LIR facts from `pkg` right after `lir::opt` completes.
pub(package) fn summarize_post_opt(pkg: &lir_ir::Package, opt_level: i32, jobs: u32) PostOptSummary {
    let mut sum = PostOptSummary {
        active: true,
        opt_level: opt_level,
        fns: Map::<String, PostOptFn>::new(),
        live_loop_callees: Set::<String>::new(),
        live_loop_div_sites: Set::<String>::new(),
        live_loop_panic_sites: Set::<String>::new(),
    };
    let mut work = Vector::<usize>::new();
    for s in 0..pkg.syms.len() {
        let sym = pkg.syms[s];
        if sym.kind == lir_ir::SK_FUNC && sym.def != lir_ir::NONE && sym.def as usize < pkg.bodies.len() {
            work.push(s);
        }
    }
    let nw_tot = work.len();
    let mut nw = if jobs == 0 {
        1usize
    } else {
        jobs as usize
    };
    if nw > nw_tot {
        nw = nw_tot;
    }
    if jobs != 1 && nw > 1 {
        let mut names = Vector::<String>::with_capacity(nw_tot);
        let mut pfs = Vector::<Option<PostOptFn>>::with_capacity(nw_tot);
        let mut divs = Vector::<Vector<String>>::with_capacity(nw_tot);
        let mut panics = Vector::<Vector<String>>::with_capacity(nw_tot);
        let mut callees = Vector::<Vector<String>>::with_capacity(nw_tot);
        for _ in 0..nw_tot {
            names.push(String::new());
            pfs.push(None);
            divs.push(Vector::<String>::new());
            panics.push(Vector::<String>::new());
            callees.push(Vector::<String>::new());
        }
        let ctx = PostOptParCtx {
            pkg: pkg,
            syms: work.as_ptr(),
            names: names.index_mut(0),
            pfs: pfs.index_mut(0),
            divs: divs.index_mut(0),
            panics: panics.index_mut(0),
            callees: callees.index_mut(0),
            next: atm::Atomic::<usize>::new(0),
            n: nw_tot,
        };
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const PostOptParCtx) as usize;
        for _ in 1..nw {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                post_opt_worker(ctx_addr as *const PostOptParCtx);
                wgc.done();
            };
        }
        post_opt_worker(&ctx);
        wg.wait_masked();
        for k in 0..nw_tot {
            let pfo = replace(pfs.index_mut(k), Option::<PostOptFn>::None);
            if pfo.is_some() {
                while let Some(v) = divs.index_mut(k).pop() {
                    sum.live_loop_div_sites.insert(v);
                }
                while let Some(v) = panics.index_mut(k).pop() {
                    sum.live_loop_panic_sites.insert(v);
                }
                while let Some(v) = callees.index_mut(k).pop() {
                    sum.live_loop_callees.insert(v);
                }
                let sname = replace(names.index_mut(k), String::new());
                sum.fns.insert(sname, pfo.unwrap());
            }
        }
        return sum;
    }
    let mut depths = Vector::<u32>::new();
    let mut succ_e = Vector::<u32>::with_capacity(8);
    let mut div_sites = Vector::<String>::new();
    let mut panic_sites = Vector::<String>::new();
    let mut callees = Vector::<String>::new();
    for k in 0..nw_tot {
        let mut sname = String::new();
        let mut pfo = Option::<PostOptFn>::None;
        div_sites.clear();
        panic_sites.clear();
        callees.clear();
        summarize_one_lir_fn(
            pkg,
            work[k],
            &mut depths,
            &mut succ_e,
            &mut sname,
            &mut pfo,
            &mut div_sites,
            &mut panic_sites,
            &mut callees,
        );
        while let Some(v) = div_sites.pop() {
            sum.live_loop_div_sites.insert(v);
        }
        while let Some(v) = panic_sites.pop() {
            sum.live_loop_panic_sites.insert(v);
        }
        while let Some(v) = callees.pop() {
            sum.live_loop_callees.insert(v);
        }
        if pfo.is_some() {
            sum.fns.insert(sname, pfo.unwrap());
        }
    }
    return sum;
}

/// Filter pre-opt Core IR suggestions against `post` so patterns already eliminated by inlining,
/// LICM, strength reduction, unrolling, or BCE/prover discharge are never reported.
pub(package) fn apply_post_opt(rep: &mut HotspotReport, post: &PostOptSummary) {
    rep.post_opt = post.active;
    rep.opt_level = post.opt_level;
    if !post.active {
        return;
    }

    for fi in 0..rep.fns.len() {
        let sym = rep.fns.at(fi).symbol.clone();
        if let Some(pf) = post.fns.get(&sym) {
            let f = rep.fns.index_mut(fi);
            f.post_opt_seen = true;
            f.post_opt_insts = pf.insts;
            f.post_opt_loop_depth = pf.max_loop_depth;
        }
    }

    let mut kept = Vector::<RewriteSuggestion>::with_capacity(rep.suggestions.len());
    for si in 0..rep.suggestions.len() {
        let sg = rep.suggestions.at(si);
        let f = rep.fns.at(sg.fn_idx);
        let pf_opt = post.fns.get(&f.symbol);
        let ftail = path_tail(&sg.file);
        let site_key = format("{}:{}", ftail, sg.line);
        let mut keep_sg = true;

        if sg.kind == "hoist-invariant-call" {
            if sg.callee_symbol.len() != 0 {
                if let Some(pf) = pf_opt {
                    if !pf.loop_callees.contains(&sg.callee_symbol) {
                        if sg.reduction != "order" || pf.max_loop_depth < 2 {
                            keep_sg = false;
                        }
                    }
                } else {
                    if !post.live_loop_callees.contains(&sg.callee_symbol) {
                        keep_sg = false;
                    }
                }
            }
        } else if sg.kind == "hoist-invariant-expr" {
            if let Some(pf) = pf_opt {
                if !pf.has_div_rem_in_loop {
                    keep_sg = false;
                } else if sg.line != 0 && pf.loop_div_lines.len() != 0 && !pf.loop_div_lines.contains(&sg.line) {
                    keep_sg = false;
                }
            } else {
                if sg.line != 0 && !post.live_loop_div_sites.contains(&site_key) {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "discharge-bounds-check" {
            if let Some(pf) = pf_opt {
                if !pf.has_panic_in_loop {
                    keep_sg = false;
                } else if sg.line != 0 && pf.loop_panic_lines.len() != 0 && !pf.loop_panic_lines.contains(&sg.line) {
                    keep_sg = false;
                }
            } else {
                if sg.line != 0 && !post.live_loop_panic_sites.contains(&site_key) {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "hoist-invariant-loop" || sg.kind == "prefix-sum" || sg.kind == "submask-iteration" || sg.kind == "sos-dp" {
            if let Some(pf) = pf_opt {
                if pf.max_loop_depth < 2 {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "preallocate-loop" || sg.kind == "dedup-map-lookup" || sg.kind == "index-linear-lookup" {
            if let Some(pf) = pf_opt {
                if pf.max_loop_depth == 0 {
                    keep_sg = false;
                }
            }
            if keep_sg && sg.kind == "index-linear-lookup" && sg.callee_symbol.len() != 0 {
                if let Some(cpf) = post.fns.get(&sg.callee_symbol) {
                    if cpf.max_loop_depth == 0 {
                        keep_sg = false;
                    }
                }
            }
        }

        if keep_sg {
            kept.push(clone_suggestion(sg));
        }
    }
    rep.suggestions = kept;
}

fn suggestion_ranks_before(a: &RewriteSuggestion, b: &RewriteSuggestion, use_rt: bool) bool {
    if use_rt {
        let arun = a.runtime_execs > 0;
        let brun = b.runtime_execs > 0;
        if arun != brun {
            return arun;
        }
    }
    let ao = a.reduction == "order";
    let bo = b.reduction == "order";
    if ao != bo {
        return ao;
    }
    if use_rt && a.runtime_execs != b.runtime_execs {
        return a.runtime_execs > b.runtime_execs;
    }
    let ae = a.confidence == "exact";
    let be = b.confidence == "exact";
    if ae != be {
        return ae;
    }
    if a.rank_score != b.rank_score {
        return a.rank_score > b.rank_score;
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    return a.line < b.line;
}

fn fn_ranks_before_by(a: &FnRecord, b: &FnRecord, use_rt: bool, sort_by: u8) bool {
    if sort_by == SORT_CALLS && use_rt {
        if a.rt_calls != b.rt_calls {
            return a.rt_calls > b.rt_calls;
        }
        if a.rt_self_ops != b.rt_self_ops {
            return a.rt_self_ops > b.rt_self_ops;
        }
    } else if sort_by == SORT_INCL {
        if use_rt {
            if a.rt_incl_ops != b.rt_incl_ops {
                return a.rt_incl_ops > b.rt_incl_ops;
            }
            if a.rt_self_ops != b.rt_self_ops {
                return a.rt_self_ops > b.rt_self_ops;
            }
        }
        let ar = a.incl_poly.asymptotic_rank();
        let br = b.incl_poly.asymptotic_rank();
        if ar != br {
            return ar > br;
        }
        let asr = a.self_poly.asymptotic_rank();
        let bsr = b.self_poly.asymptotic_rank();
        if asr != bsr {
            return asr > bsr;
        }
    } else {
        if use_rt {
            if a.rt_self_ops != b.rt_self_ops {
                return a.rt_self_ops > b.rt_self_ops;
            }
            if a.rt_incl_ops != b.rt_incl_ops {
                return a.rt_incl_ops > b.rt_incl_ops;
            }
        }
        let asr = a.self_poly.asymptotic_rank();
        let bsr = b.self_poly.asymptotic_rank();
        if asr != bsr {
            return asr > bsr;
        }
        if a.max_loop_depth != b.max_loop_depth {
            return a.max_loop_depth > b.max_loop_depth;
        }
        let ar = a.incl_poly.asymptotic_rank();
        let br = b.incl_poly.asymptotic_rank();
        if ar != br {
            return ar > br;
        }
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    if a.line != b.line {
        return a.line < b.line;
    }
    let an = a.name.as_str();
    let bn = b.name.as_str();
    return an.cmp(&bn) < 0;
}

fn fn_ranks_before(a: &FnRecord, b: &FnRecord, use_rt: bool) bool {
    return fn_ranks_before_by(a, b, use_rt, SORT_SELF);
}

fn alert_ranks_before(a: &AlertRecord, b: &AlertRecord, use_rt: bool) bool {
    if use_rt && a.runtime_calls != b.runtime_calls {
        return a.runtime_calls > b.runtime_calls;
    }
    if a.severity_rank != b.severity_rank {
        return a.severity_rank > b.severity_rank;
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    return a.line < b.line;
}

fn push_trunc_padded(out: &mut String, s: str, width: usize) {
    if s.len() <= width {
        push_padded_right(out, s, width);
        return;
    }
    if width <= 3 {
        for _i in 0..width {
            out.push_byte(b'.');
        }
        return;
    }
    out.push_str("...");
    out.push_str(s.slice(s.len() - (width - 3), s.len()));
}

fn format_count_compact(n: u64) String {
    if n >= 1000000000 {
        let whole = n / 1000000000;
        let tenth = n % 1000000000 / 100000000;
        return format("{}.{}G", whole, tenth);
    }
    if n >= 1000000 {
        let whole = n / 1000000;
        let tenth = n % 1000000 / 100000;
        return format("{}.{}M", whole, tenth);
    }
    if n >= 10000 {
        let whole = n / 1000;
        let tenth = n % 1000 / 100;
        return format("{}.{}k", whole, tenth);
    }
    return format("{}", n);
}

fn build_flags_str(f: &FnRecord, edges: &Vector<CallEdge>, fns: &Vector<FnRecord>) String {
    let mut s = String::new();
    if f.max_loop_depth > 0 {
        s.format_into("loop(d={})", f.max_loop_depth);
    }
    if f.recursion != REC_NONE {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("rec({})", rec_kind_name(f.recursion));
    }
    if f.allocs_in_loops > 0 {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("alloc({})", f.allocs_in_loops);
    }
    if f.indirect_in_loops > 0 {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("indirect({})", f.indirect_in_loops);
    }
    let mut amplified = false;
    for j in 0..f.out_edges.len() {
        let e = edges.at(f.out_edges[j]);
        if e.loop_depth > 0 && !e.site_mult.is_const_order() && !fns.at(e.callee).self_poly.is_const_order() && e.caller != e.callee {
            amplified = true;
            break;
        }
    }
    if amplified {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.push_str("amplified");
    }
    return s;
}

/// Render `rep` as human-readable text or deterministic JSON according to `opts`.
pub(package) fn render_report(rep: &HotspotReport, opts: &HotspotOpts) String {
    let mut visible = Vector::<usize>::new();
    let mut vis_rt_ops: u64 = 0;
    for i in 0..rep.ranked.len() {
        let fi = rep.ranked[i];
        let f = rep.fns.at(fi);
        if !visible_fn(f, opts.include_std) {
            continue;
        }
        vis_rt_ops = vis_rt_ops.saturating_add(f.rt_self_ops);
        visible.push(fi);
    }
    if opts.sort_by != SORT_SELF {
        for i in 1..visible.len() {
            let key = visible[i];
            let mut j = i;
            while j > 0 && fn_ranks_before_by(
                rep.fns.at(key),
                rep.fns.at(visible[j - 1]),
                rep.has_runtime,
                opts.sort_by,
            ) {
                visible.set(j, visible[j - 1]);
                j -= 1;
            }
            visible.set(j, key);
        }
    }
    let total_visible = visible.len();
    let mut shown = Vector::<usize>::with_capacity(
        if opts.top == 0 || opts.top > total_visible {
            total_visible
        } else {
            opts.top
        },
    );
    for i in 0..total_visible {
        if opts.top == 0 || shown.len() < opts.top {
            shown.push(visible[i]);
        } else {
            break;
        }
    }
    let pct_denom = if rep.is_sample {
        rep.total_samples
    } else if !opts.include_std && vis_rt_ops > 0 {
        vis_rt_ops
    } else {
        rep.total_rt_ops
    };

    let filter_cold = rep.has_runtime && !opts.include_cold && (rep.is_sample && rep.total_samples > 0 || !rep.is_sample && rep.total_rt_ops > 0);
    let mut shown_sugs = Vector::<usize>::with_capacity(rep.suggestions.len());
    for si in 0..rep.suggestions.len() {
        if !filter_cold || rep.suggestions.at(si).runtime_execs > 0 {
            shown_sugs.push(si);
        }
    }
    let hidden_cold = rep.suggestions.len() - shown_sugs.len();

    if opts.json {
        return render_json(rep, &shown, &shown_sugs, hidden_cold, total_visible, vis_rt_ops, pct_denom, opts);
    }

    let mut out = String::new();
    let prof_lbl = if opts.profile_name.len() != 0 {
        opts.profile_name.as_str()
    } else if opts.opt_level > 0 {
        "release"
    } else {
        "debug"
    };
    let opt_stage = if rep.post_opt {
        "post-opt LIR"
    } else {
        "pre-opt"
    };

    if rep.has_runtime && rep.is_sample {
        let smp_s = format_count_compact(rep.total_samples);
        out.format_into(
            "hotspot [{}, -O{}, {}] sample ({} functions, {} user, {} samples @ {} Hz)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            rep.fns.len(),
            total_visible,
            smp_s.as_str(),
            rep.sample_hz,
        );
        if rep.total_samples == 0 {
            out.push_str(
                "note: 0 samples collected (workload finished in < 1ms; pass --block-counts for exact short-run counts)\n",
            );
        }
    } else if rep.has_runtime {
        let ops_s = format_count_compact(vis_rt_ops);
        let blk_s = format_count_compact(rep.total_rt_blocks);
        out.format_into(
            "hotspot [{}, -O{}, {}] {} ({} functions, {} user, {} ops, {} blocks)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            opts.profile_source,
            rep.fns.len(),
            total_visible,
            ops_s.as_str(),
            blk_s.as_str(),
        );
    } else {
        out.format_into(
            "hotspot [{}, -O{}, {}] static ({} functions, {} user)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            rep.fns.len(),
            total_visible,
        );
    }
    if shown.len() == 0 {
        out.push_str("hotspot: no matching functions found (pass --std to include std/ffi)\n");
        return out;
    }

    if !opts.suggest_only {
        let mut fn_w: usize = 20;
        let mut self_w: usize = 6;
        let mut incl_w: usize = 6;
        for idx in 0..shown.len() {
            let f = rep.fns.at(shown[idx]);
            if f.name.len() > fn_w {
                fn_w = f.name.len();
            }
            let sbo = f.self_poly.format_big_o();
            let ibo = f.incl_poly.format_big_o();
            if sbo.len() > self_w {
                self_w = sbo.len();
            }
            if ibo.len() > incl_w {
                incl_w = ibo.len();
            }
        }
        if !opts.verbose && fn_w > 36 {
            fn_w = 36;
        }
        if self_w > 18 {
            self_w = 18;
        }
        if incl_w > 18 {
            incl_w = 18;
        }

        out.push_byte(b'\n');
        let mut hdr = String::new();
        push_padded_left(&mut hdr, "#", 3);
        hdr.push_str("  ");
        if rep.has_runtime {
            push_padded_left(&mut hdr, "Self%", 6);
            hdr.push_str("  ");
            push_padded_left(&mut hdr, "Incl%", 6);
            hdr.push_str("  ");
            if rep.is_sample {
                push_padded_left(&mut hdr, "Samples", 7);
                hdr.push_str("  ");
                push_padded_left(&mut hdr, "Incl#", 6);
            } else {
                push_padded_left(&mut hdr, "Calls", 7);
                hdr.push_str("  ");
                push_padded_left(&mut hdr, "Trips", 6);
            }
            hdr.push_str("  ");
        }
        push_padded_right(&mut hdr, "Self", self_w);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Incl", incl_w);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Function", fn_w);
        hdr.push_str("  Location");
        out.push_string(&hdr);
        out.push_byte(b'\n');

        let mut rule = String::with_capacity(hdr.len() + 12);
        let rlen = if hdr.len() + 12 < 104 {
            hdr.len() + 12
        } else {
            104usize
        };
        for _ri in 0..rlen {
            rule.push_byte(b'-');
        }
        out.push_string(&rule);
        out.push_byte(b'\n');

        for idx in 0..shown.len() {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            let mut row = String::new();
            let rank_s = format("{}", idx + 1);
            push_padded_left(&mut row, &rank_s, 3);
            row.push_str("  ");
            if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                let sp = format("{}%", format_pct_tenths(f.rt_self_ops, pct_denom).as_str());
                let ip = format("{}%", format_pct_tenths(incl_capped, pct_denom).as_str());
                let cs = if rep.is_sample {
                    format_count_compact(f.rt_self_ops)
                } else {
                    format_count_compact(f.rt_calls)
                };
                let ts = if rep.is_sample {
                    format_count_compact(f.rt_incl_ops)
                } else if f.rt_obs_max_trips > 0 {
                    format("~{}", format_count_compact(f.rt_obs_max_trips).as_str())
                } else {
                    String::from_str("-")
                };
                push_padded_left(&mut row, &sp, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &ip, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &cs, 7);
                row.push_str("  ");
                push_padded_left(&mut row, &ts, 6);
                row.push_str("  ");
            }
            let sbo = f.self_poly.format_big_o();
            let ibo = f.incl_poly.format_big_o();
            push_padded_right(&mut row, &sbo, self_w);
            row.push_str("  ");
            push_padded_right(&mut row, &ibo, incl_w);
            row.push_str("  ");
            if opts.verbose {
                push_padded_right(&mut row, &f.name, fn_w);
            } else {
                push_trunc_padded(&mut row, &f.name, fn_w);
            }
            row.push_str("  ");
            row.format_into("{}:{}", f.file.as_str(), f.line);
            let flags = build_flags_str(f, &rep.edges, &rep.fns);
            if flags.len() != 0 {
                row.format_into("  [{}]", flags.as_str());
            }
            out.push_string(&row);
            out.push_byte(b'\n');
        }

        let link_cap = if opts.verbose {
            if shown.len() < 10 {
                shown.len()
            } else {
                10usize
            }
        } else if shown.len() < 5 {
            shown.len()
        } else {
            5usize
        };
        let mut printed_links = false;
        for idx in 0..link_cap {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            let mut hot_callees = Vector::<usize>::new();
            let mut seen_callee = Set::<usize>::new();
            for ci in 0..f.out_edges.len() {
                let ei = f.out_edges[ci];
                let e = rep.edges.at(ei);
                let callee = rep.fns.at(e.callee);
                if !visible_fn(callee, opts.include_std) {
                    continue;
                }
                let interesting = opts.verbose || !callee.self_poly.is_const_order() || callee.recursion != REC_NONE || e.runtime_calls > 0 && rep.has_runtime;
                if !interesting {
                    continue;
                }
                if !opts.verbose && seen_callee.contains(&e.callee) {
                    continue;
                }
                seen_callee.insert(e.callee);
                hot_callees.push(ei);
                if !opts.verbose && hot_callees.len() >= 4 {
                    break;
                }
            }
            let mut hot_callers = Vector::<usize>::new();
            let mut seen_caller = Set::<usize>::new();
            for ci in 0..f.in_edges.len() {
                let ei = f.in_edges[ci];
                let e = rep.edges.at(ei);
                let caller = rep.fns.at(e.caller);
                if !visible_fn(caller, opts.include_std) {
                    continue;
                }
                if !opts.verbose && seen_caller.contains(&e.caller) {
                    continue;
                }
                seen_caller.insert(e.caller);
                hot_callers.push(ei);
                if !opts.verbose && hot_callers.len() >= 3 {
                    break;
                }
            }
            let has_detail = hot_callees.len() != 0 || hot_callers.len() != 0 || rep.has_runtime && f.rt_hottest_execs > 0;
            if !has_detail {
                continue;
            }
            if !printed_links {
                out.push_str("\nHot Call Chains:\n");
                printed_links = true;
            }
            if opts.verbose {
                let sfull = f.self_poly.format_full();
                let ifull = f.incl_poly.format_full();
                if rep.has_runtime {
                    let incl_capped = if f.rt_incl_ops > pct_denom {
                        pct_denom
                    } else {
                        f.rt_incl_ops
                    };
                    out.format_into(
                        "  {}. {} ({}:{})  self={} [{}]  incl={} [{}]  rt: {}% / {}%\n",
                        idx + 1,
                        f.name.as_str(),
                        f.file.as_str(),
                        f.line,
                        f.self_poly.format_big_o().as_str(),
                        sfull.as_str(),
                        f.incl_poly.format_big_o().as_str(),
                        ifull.as_str(),
                        format_pct_tenths(f.rt_self_ops, pct_denom).as_str(),
                        format_pct_tenths(incl_capped, pct_denom).as_str(),
                    );
                } else {
                    out.format_into(
                        "  {}. {} ({}:{})  self={} [{}]  incl={} [{}]\n",
                        idx + 1,
                        f.name.as_str(),
                        f.file.as_str(),
                        f.line,
                        f.self_poly.format_big_o().as_str(),
                        sfull.as_str(),
                        f.incl_poly.format_big_o().as_str(),
                        ifull.as_str(),
                    );
                }
            } else if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                out.format_into(
                    "  {}. {}  {}:{}  self={} ({}%)  incl={} ({}%)\n",
                    idx + 1,
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    format_pct_tenths(f.rt_self_ops, pct_denom).as_str(),
                    f.incl_poly.format_big_o().as_str(),
                    format_pct_tenths(incl_capped, pct_denom).as_str(),
                );
            } else {
                out.format_into(
                    "  {}. {}  {}:{}  self={}  incl={}\n",
                    idx + 1,
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    f.incl_poly.format_big_o().as_str(),
                );
            }
            if rep.has_runtime && f.rt_hottest_execs > 0 {
                let hex = format_count_compact(f.rt_hottest_execs);
                if rep.is_sample {
                    let off_hex = format_hex_u64(f.rt_hot_pc_off);
                    out.format_into("     hot pc @ +0x{} ({} samples)\n", off_hex.as_str(), hex.as_str());
                } else if f.rt_obs_max_trips > 0 {
                    let htr = format_count_compact(f.rt_obs_max_trips);
                    out.format_into(
                        "     hot block @ L{} ({} execs, ~{} trips/loop)\n",
                        f.rt_hottest_line,
                        hex.as_str(),
                        htr.as_str(),
                    );
                } else {
                    out.format_into("     hot block @ L{} ({} execs)\n", f.rt_hottest_line, hex.as_str());
                }
            }
            let edge_unit = if rep.is_sample {
                "samples"
            } else {
                "calls"
            };
            for ci in 0..hot_callers.len() {
                let e = rep.edges.at(hot_callers[ci]);
                let caller = rep.fns.at(e.caller);
                if rep.has_runtime && e.runtime_calls > 0 {
                    let rc = format_count_compact(e.runtime_calls);
                    out.format_into(
                        "     <- {} @ {}:{}  loop(d={}), {} {}\n",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                        rc.as_str(),
                        edge_unit,
                    );
                } else {
                    out.format_into(
                        "     <- {} @ {}:{}  loop(d={})\n",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                    );
                }
            }
            for ci in 0..hot_callees.len() {
                let e = rep.edges.at(hot_callees[ci]);
                let callee = rep.fns.at(e.callee);
                let amp = e.site_mult.mul_interproc(&callee.incl_poly);
                if rep.has_runtime && e.runtime_calls > 0 {
                    let rc = format_count_compact(e.runtime_calls);
                    out.format_into(
                        "     -> {} @ L{}  {} * {} = {}  ({} {})\n",
                        callee.name.as_str(),
                        e.line,
                        e.site_mult.format_big_o().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                        rc.as_str(),
                        edge_unit,
                    );
                } else {
                    out.format_into(
                        "     -> {} @ L{}  {} * {} = {}\n",
                        callee.name.as_str(),
                        e.line,
                        e.site_mult.format_big_o().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                    );
                }
            }
        }

        if rep.is_sample && rep.total_samples > 0 && rep.ext_samples.len() != 0 {
            let mut ext_shown: usize = 0;
            let ext_lim: usize = if opts.verbose {
                12
            } else {
                5
            };
            for ei in 0..rep.ext_samples.len() {
                if ext_shown >= ext_lim {
                    break;
                }
                let ex = rep.ext_samples.at(ei);
                if ex.self_samples == 0 {
                    continue;
                }
                if !opts.verbose && ex.self_samples.saturating_mul(200) < rep.total_samples {
                    break;
                }
                if ext_shown == 0 {
                    out.push_str("\nExternal / Runtime Hotspots:\n");
                }
                let pct = format("{}%", format_pct_tenths(ex.self_samples, rep.total_samples).as_str());
                let sc = format_count_compact(ex.self_samples);
                let ic = format_count_compact(ex.incl_samples);
                let mut erow = String::from_str("  ");
                push_padded_left(&mut erow, &pct, 6);
                erow.format_into("  ({} self, {} incl)  {}\n", sc.as_str(), ic.as_str(), ex.name.as_str());
                out.push_string(&erow);
                ext_shown += 1;
            }
        }

        if rep.alerts.len() != 0 {
            let acap = if opts.verbose {
                if rep.alerts.len() < 25 {
                    rep.alerts.len()
                } else {
                    25usize
                }
            } else if rep.alerts.len() < 8 {
                rep.alerts.len()
            } else {
                8usize
            };
            out.push_byte(b'\n');
            if acap < rep.alerts.len() {
                out.format_into("Alerts (showing {} of {}):\n", acap, rep.alerts.len());
            } else {
                out.format_into("Alerts ({}):\n", rep.alerts.len());
            }
            let alert_unit = if rep.is_sample {
                "samples"
            } else {
                "calls"
            };
            for ai in 0..acap {
                let al = rep.alerts.at(ai);
                if rep.has_runtime && al.runtime_calls > 0 {
                    let rc = format_count_compact(al.runtime_calls);
                    out.format_into(
                        "  [{}] {}:{}  {} ({} {})\n",
                        al.kind,
                        al.file.as_str(),
                        al.line,
                        al.detail.as_str(),
                        rc.as_str(),
                        alert_unit,
                    );
                } else {
                    out.format_into("  [{}] {}:{}  {}\n", al.kind, al.file.as_str(), al.line, al.detail.as_str());
                }
            }
        }
    }

    if shown_sugs.len() != 0 {
        let def_cap = if opts.verbose {
            25usize
        } else {
            10usize
        };
        let scap = if opts.top_explicit {
            if opts.top == 0 || opts.top > shown_sugs.len() {
                shown_sugs.len()
            } else {
                opts.top
            }
        } else if shown_sugs.len() < def_cap {
            shown_sugs.len()
        } else {
            def_cap
        };
        out.push_byte(b'\n');
        if scap < shown_sugs.len() {
            out.format_into("Rewrite Suggestions (showing {} of {}):\n", scap, shown_sugs.len());
        } else {
            out.format_into("Rewrite Suggestions ({}):\n", shown_sugs.len());
        }
        for si in 0..scap {
            out.push_byte(b'\n');
            render_rusty_suggestion(&mut out, rep, rep.suggestions.at(shown_sugs[si]), opts);
        }
        if hidden_cold > 0 {
            out.format_into(
                "\nnote: {} additional rewrite suggestions in unsampled/cold functions (pass --cold to include)\n",
                hidden_cold,
            );
        }
    } else if hidden_cold > 0 {
        out.format_into(
            "\nhotspot: 0 rewrite suggestions in sampled functions ({} in unsampled/cold functions; pass --cold to include)\n",
            hidden_cold,
        );
    } else if opts.suggest_only {
        out.push_str("hotspot: no complexity-lowering rewrites found\n");
    }
    return out;
}

const fn u32_digits(n: u32) usize {
    let mut v = n;
    let mut d: usize = 1;
    while v >= 10 {
        v /= 10;
        d += 1;
    }
    return d;
}

fn push_spaces(out: &mut String, n: usize) {
    for _ in 0..n {
        out.push_byte(b' ');
    }
}

fn push_gutter_num(out: &mut String, n: u32, gw: usize) {
    let d = u32_digits(n);
    if d < gw {
        push_spaces(out, gw - d);
    }
    out.push_u64(n);
}

fn push_caret_indent(out: &mut String, src_line: str, col_0: usize) {
    let lim = if col_0 < src_line.len() {
        col_0
    } else {
        src_line.len()
    };
    for i in 0..lim {
        if src_line.byte_at(i) == b'\t' {
            out.push_byte(b'\t');
        } else {
            out.push_byte(b' ');
        }
    }
    if col_0 > lim {
        push_spaces(out, col_0 - lim);
    }
}

// Render a single `RewriteSuggestion` in compiler-diagnostic style with source gutter, primary/loop
// underlines, complexity delta, and unified diff preview.
fn render_rusty_suggestion(out: &mut String, rep: &HotspotReport, sg: &RewriteSuggestion, opts: &HotspotOpts) {
    let sev = if sg.reduction == "order" {
        "warning"
    } else {
        "help"
    };
    let mut max_ln = sg.line;
    if sg.loop_line > max_ln {
        max_ln = sg.loop_line;
    }
    for di in 0..sg.diff_lines.len() {
        let dl = sg.diff_lines.at(di).as_str();
        let mut p: usize = 0;
        let mut val: u32 = 0;
        while p < dl.len() && dl.byte_at(p) >= b'0' && dl.byte_at(p) <= b'9' {
            val = val.saturating_mul(10).saturating_add(dl.byte_at(p) - b'0');
            p += 1;
        }
        if p > 0 && val > max_ln {
            max_ln = val;
        }
    }
    let gw = if u32_digits(max_ln) < 2 {
        2usize
    } else {
        u32_digits(max_ln)
    };
    let mut pad = String::with_capacity(gw + 1);
    push_spaces(&mut pad, gw);
    let mut gbar = String::with_capacity(gw + 2);
    push_spaces(&mut gbar, gw + 1);

    out.format_into("{}[{}]: {}\n", sev, sg.kind, sg.summary.as_str());
    let col_show = if sg.col != 0 {
        sg.col
    } else {
        1u32
    };
    out.format_into("{}--> {}:{}:{}\n", pad.as_str(), sg.file.as_str(), sg.line, col_show);

    let has_loop_ctx = sg.loop_src_line.len() != 0 && sg.loop_line != 0 && sg.loop_line != sg.line;
    let has_src = sg.src_line.len() != 0;
    if has_loop_ctx || has_src {
        out.format_into("{}|\n", gbar.as_str());
    }

    if has_loop_ctx {
        push_gutter_num(out, sg.loop_line, gw);
        out.push_str(" | ");
        out.push_str(&sg.loop_src_line);
        out.push_byte(b'\n');

        let lstr = sg.loop_src_line.as_str();
        let mut ls: usize = 0;
        while ls < lstr.len() && (lstr.byte_at(ls) == b' ' || lstr.byte_at(ls) == b'\t') {
            ls += 1;
        }
        let mut le = lstr.len();
        while le > ls && (lstr.byte_at(le - 1) == b' ' || lstr.byte_at(le - 1) == b'\t') {
            le -= 1;
        }
        let ulen = if le > ls {
            le - ls
        } else {
            1usize
        };
        out.push_str(&gbar);
        out.push_str("| ");
        push_caret_indent(out, lstr, ls);
        for _ in 0..ulen {
            out.push_byte(b'-');
        }
        if sg.loop_label.len() != 0 {
            out.push_byte(b' ');
            out.push_str(&sg.loop_label);
        }
        out.push_byte(b'\n');
        if has_src && (sg.line > sg.loop_line + 1 || sg.loop_line > sg.line + 1) {
            out.push_str("...\n");
        }
    }

    if has_src {
        push_gutter_num(out, sg.line, gw);
        out.push_str(" | ");
        out.push_str(&sg.src_line);
        out.push_byte(b'\n');

        let col0 = if sg.col > 0 {
            (sg.col - 1) as usize
        } else {
            0usize
        };
        let slen = if sg.span_len > 0 {
            sg.span_len as usize
        } else {
            1usize
        };
        out.push_str(&gbar);
        out.push_str("| ");
        push_caret_indent(out, &sg.src_line, col0);
        for _ in 0..slen {
            out.push_byte(b'^');
        }
        if sg.primary_label.len() != 0 {
            out.push_byte(b' ');
            out.push_str(&sg.primary_label);
        }
        out.push_byte(b'\n');
    }

    if has_loop_ctx || has_src {
        out.format_into("{}|\n", gbar.as_str());
    }

    let f = rep.fns.at(sg.fn_idx);
    let ir_tag = if rep.post_opt {
        "post-opt LIR"
    } else {
        "pre-opt"
    };
    let delta_tag = if sg.reduction == "order" {
        format(", {} -> {}", sg.before_big_o.as_str(), sg.after_big_o.as_str())
    } else {
        format(", {} (lower coeff)", sg.before_big_o.as_str())
    };
    if rep.has_runtime && sg.runtime_execs > 0 {
        let sug_unit = if rep.is_sample {
            "samples"
        } else {
            "execs"
        };
        let rx = format_count_compact(sg.runtime_execs);
        out.format_into(
            "{}= note: in `{}` [{}, {}, {}{}, {} {}]\n",
            gbar.as_str(),
            f.name.as_str(),
            sg.reduction,
            sg.confidence,
            ir_tag,
            delta_tag.as_str(),
            rx.as_str(),
            sug_unit,
        );
    } else {
        out.format_into(
            "{}= note: in `{}` [{}, {}, {}{}]\n",
            gbar.as_str(),
            f.name.as_str(),
            sg.reduction,
            sg.confidence,
            ir_tag,
            delta_tag.as_str(),
        );
    }
    if opts.verbose {
        out.format_into(
            "{}= note: polynomial: {} -> {}\n",
            gbar.as_str(),
            sg.before_full.as_str(),
            sg.after_full.as_str(),
        );
    }
    out.format_into("{}= help: {}\n", gbar.as_str(), sg.rewrite.as_str());

    if sg.diff_lines.len() != 0 {
        out.format_into("{}|\n", gbar.as_str());
        for di in 0..sg.diff_lines.len() {
            let dl = sg.diff_lines.at(di).as_str();
            if dl == "..." {
                out.push_str("...\n");
                continue;
            }
            let mut p: usize = 0;
            let mut ln: u32 = 0;
            while p < dl.len() && dl.byte_at(p) >= b'0' && dl.byte_at(p) <= b'9' {
                ln = ln.saturating_mul(10).saturating_add(dl.byte_at(p) - b'0');
                p += 1;
            }
            if p > 0 && p < dl.len() {
                let op = dl.byte_at(p);
                let body = dl.slice(p + 1, dl.len());
                push_gutter_num(out, ln, gw);
                out.push_byte(b' ');
                out.push_byte(op);
                out.push_byte(b' ');
                out.push_str(body);
                out.push_byte(b'\n');
            }
        }
        out.format_into("{}|\n", gbar.as_str());
    }
}

// Serialize the filtered hotspot report (`shown` functions, `shown_sugs` rewrites, call edges,
// alerts, and external samples) into schema v1 JSON.
fn render_json(
    rep: &HotspotReport,
    shown: &Vector<usize>,
    shown_sugs: &Vector<usize>,
    hidden_cold: usize,
    total_visible: usize,
    vis_rt_ops: u64,
    pct_denom: u64,
    opts: &HotspotOpts,
) String {
    let mut out = String::new();
    out.push_str("{\"schema_version\":1,\"mode\":");
    push_json_escaped(
        &mut out,
        if rep.has_runtime {
            "static+runtime"
        } else {
            "static"
        },
    );
    out.push_str(",\"profile_source\":");
    push_json_escaped(&mut out, opts.profile_source);
    out.push_str(",\"profile_mode\":");
    push_json_escaped(
        &mut out,
        if rep.is_sample {
            "sample"
        } else if rep.has_runtime {
            "block-counts"
        } else {
            "none"
        },
    );
    out.push_str(",\"sample_hz\":");
    out.push_u64(rep.sample_hz);
    out.push_str(",\"total_samples\":");
    out.push_u64(rep.total_samples);
    out.push_str(",\"profile\":");
    push_json_escaped(
        &mut out,
        if opts.profile_name.len() != 0 {
            opts.profile_name.as_str()
        } else if opts.opt_level > 0 {
            "release"
        } else {
            "debug"
        },
    );
    out.push_str(",\"opt_level\":");
    out.format_into("{}", opts.opt_level);
    out.push_str(",\"post_opt\":");
    out.push_str(
        if rep.post_opt {
            "true"
        } else {
            "false"
        },
    );
    out.push_str(",\"include_std\":");
    out.push_str(
        if opts.include_std {
            "true"
        } else {
            "false"
        },
    );
    out.push_str(",\"exit_code\":");
    out.format_into("{}", opts.child_exit_code);
    out.push_str(",\"total_functions\":");
    out.push_u64(rep.fns.len() as u64);
    out.push_str(",\"visible_functions\":");
    out.push_u64(total_visible as u64);
    out.push_str(",\"visible_runtime_ops\":");
    out.push_u64(vis_rt_ops);
    out.push_str(",\"total_runtime_ops\":");
    out.push_u64(rep.total_rt_ops);
    out.push_str(",\"total_runtime_blocks\":");
    out.push_u64(rep.total_rt_blocks);
    out.push_str(",\"matched_profile_entries\":");
    out.push_u64(rep.matched_profile_entries as u64);
    out.push_str(",\"hotspots\":[");
    for idx in 0..shown.len() {
        if idx != 0 {
            out.push_byte(b',');
        }
        let fi = shown[idx];
        let f = rep.fns.at(fi);
        out.push_str("{\"rank\":");
        out.push_u64((idx + 1) as u64);
        out.push_str(",\"name\":");
        push_json_escaped(&mut out, &f.name);
        out.push_str(",\"symbol\":");
        push_json_escaped(&mut out, &f.symbol);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &f.file);
        out.push_str(",\"line\":");
        out.push_u64(f.line);
        out.push_str(",\"package\":");
        push_json_escaped(&mut out, &f.pkg_name);
        out.push_str(",\"self_big_o\":");
        push_json_escaped(&mut out, f.self_poly.format_big_o().as_str());
        out.push_str(",\"self_full\":");
        push_json_escaped(&mut out, f.self_poly.format_full().as_str());
        out.push_str(",\"incl_big_o\":");
        push_json_escaped(&mut out, f.incl_poly.format_big_o().as_str());
        out.push_str(",\"incl_full\":");
        push_json_escaped(&mut out, f.incl_poly.format_full().as_str());
        out.push_str(",\"max_loop_depth\":");
        out.push_u64(f.max_loop_depth);
        out.push_str(",\"post_opt_insts\":");
        out.push_u64(f.post_opt_insts);
        out.push_str(",\"recursion\":");
        push_json_escaped(&mut out, rec_kind_name(f.recursion));
        out.push_str(",\"allocs_in_loops\":");
        out.push_u64(f.allocs_in_loops);
        out.push_str(",\"indirect_in_loops\":");
        out.push_u64(f.indirect_in_loops);
        out.push_str(",\"runtime_calls\":");
        out.push_u64(f.rt_calls);
        out.push_str(",\"runtime_blocks\":");
        out.push_u64(f.rt_blocks);
        out.push_str(",\"runtime_self_ops\":");
        out.push_u64(f.rt_self_ops);
        out.push_str(",\"runtime_incl_ops\":");
        out.push_u64(f.rt_incl_ops);
        out.push_str(",\"runtime_self_pct\":");
        let j_spct = format_pct_tenths(f.rt_self_ops, pct_denom);
        out.push_string(&j_spct);
        out.push_str(",\"runtime_incl_pct\":");
        let j_incl_capped = if f.rt_incl_ops > pct_denom {
            pct_denom
        } else {
            f.rt_incl_ops
        };
        let j_ipct = format_pct_tenths(j_incl_capped, pct_denom);
        out.push_string(&j_ipct);
        out.push_str(",\"hottest_line\":");
        out.push_u64(f.rt_hottest_line);
        out.push_str(",\"hottest_block_execs\":");
        out.push_u64(f.rt_hottest_execs);
        out.push_str(",\"hot_pc_offset\":");
        out.push_u64(f.rt_hot_pc_off);
        out.push_str(",\"observed_max_trips\":");
        out.push_u64(f.rt_obs_max_trips);
        out.push_str(",\"callers\":[");
        let mut first_c = true;
        for ci in 0..f.in_edges.len() {
            let e = rep.edges.at(f.in_edges[ci]);
            let caller = rep.fns.at(e.caller);
            if !visible_fn(caller, opts.include_std) {
                continue;
            }
            if !first_c {
                out.push_byte(b',');
            }
            first_c = false;
            out.push_str("{\"name\":");
            push_json_escaped(&mut out, &caller.name);
            out.push_str(",\"file\":");
            push_json_escaped(&mut out, &caller.file);
            out.push_str(",\"line\":");
            out.push_u64(e.line);
            out.push_str(",\"loop_depth\":");
            out.push_u64(e.loop_depth);
            out.push_str(",\"site_mult\":");
            push_json_escaped(&mut out, e.site_mult.format_full().as_str());
            out.push_str(",\"runtime_calls\":");
            out.push_u64(e.runtime_calls);
            out.push_byte(b'}');
        }
        out.push_str("],\"callees\":[");
        let mut first_o = true;
        for ci in 0..f.out_edges.len() {
            let e = rep.edges.at(f.out_edges[ci]);
            let callee = rep.fns.at(e.callee);
            if !visible_fn(callee, opts.include_std) {
                continue;
            }
            if !first_o {
                out.push_byte(b',');
            }
            first_o = false;
            let amp = e.site_mult.mul_interproc(&callee.incl_poly);
            out.push_str("{\"name\":");
            push_json_escaped(&mut out, &callee.name);
            out.push_str(",\"file\":");
            push_json_escaped(&mut out, &f.file);
            out.push_str(",\"line\":");
            out.push_u64(e.line);
            out.push_str(",\"loop_depth\":");
            out.push_u64(e.loop_depth);
            out.push_str(",\"site_mult\":");
            push_json_escaped(&mut out, e.site_mult.format_full().as_str());
            out.push_str(",\"callee_big_o\":");
            push_json_escaped(&mut out, callee.incl_poly.format_big_o().as_str());
            out.push_str(",\"amplified_big_o\":");
            push_json_escaped(&mut out, amp.format_big_o().as_str());
            out.push_str(",\"runtime_calls\":");
            out.push_u64(e.runtime_calls);
            out.push_byte(b'}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"external_hotspots\":[");
    let ext_json_lim = if rep.ext_samples.len() < 32 {
        rep.ext_samples.len()
    } else {
        32usize
    };
    for ei in 0..ext_json_lim {
        if ei != 0 {
            out.push_byte(b',');
        }
        let ex = rep.ext_samples.at(ei);
        out.push_str("{\"name\":");
        push_json_escaped(&mut out, &ex.name);
        out.push_str(",\"self_samples\":");
        out.push_u64(ex.self_samples);
        out.push_str(",\"incl_samples\":");
        out.push_u64(ex.incl_samples);
        out.push_str(",\"self_pct\":");
        let ep = format_pct_tenths(ex.self_samples, pct_denom);
        out.push_string(&ep);
        out.push_byte(b'}');
    }
    out.push_str("],\"alerts\":[");
    for ai in 0..rep.alerts.len() {
        if ai != 0 {
            out.push_byte(b',');
        }
        let al = rep.alerts.at(ai);
        out.push_str("{\"kind\":");
        push_json_escaped(&mut out, al.kind);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &al.file);
        out.push_str(",\"line\":");
        out.push_u64(al.line);
        out.push_str(",\"detail\":");
        push_json_escaped(&mut out, &al.detail);
        out.push_str(",\"runtime_calls\":");
        out.push_u64(al.runtime_calls);
        out.push_byte(b'}');
    }
    out.push_str("],\"hidden_cold_suggestions\":");
    out.push_u64(hidden_cold as u64);
    out.push_str(",\"suggestions\":[");
    for si in 0..shown_sugs.len() {
        if si != 0 {
            out.push_byte(b',');
        }
        let sg = rep.suggestions.at(shown_sugs[si]);
        out.push_str("{\"kind\":");
        push_json_escaped(&mut out, sg.kind);
        out.push_str(",\"reduction\":");
        push_json_escaped(&mut out, sg.reduction);
        out.push_str(",\"confidence\":");
        push_json_escaped(&mut out, sg.confidence);
        out.push_str(",\"function\":");
        push_json_escaped(&mut out, &rep.fns.at(sg.fn_idx).name);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &sg.file);
        out.push_str(",\"line\":");
        out.push_u64(sg.line);
        out.push_str(",\"col\":");
        out.push_u64(sg.col);
        out.push_str(",\"loop_line\":");
        out.push_u64(sg.loop_line);
        out.push_str(",\"before_big_o\":");
        push_json_escaped(&mut out, &sg.before_big_o);
        out.push_str(",\"after_big_o\":");
        push_json_escaped(&mut out, &sg.after_big_o);
        out.push_str(",\"before_full\":");
        push_json_escaped(&mut out, &sg.before_full);
        out.push_str(",\"after_full\":");
        push_json_escaped(&mut out, &sg.after_full);
        out.push_str(",\"runtime_execs\":");
        out.push_u64(sg.runtime_execs);
        out.push_str(",\"summary\":");
        push_json_escaped(&mut out, &sg.summary);
        out.push_str(",\"rewrite\":");
        push_json_escaped(&mut out, &sg.rewrite);
        out.push_byte(b'}');
    }
    out.push_str("]}\n");
    return out;
}
