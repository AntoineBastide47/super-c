// Package item schedule index, dependency graphs, Tarjan SCC condensation, and edit-stable node keys.
// Lifecycle: `open` builds keys and node-order tables; `build` adds precheck edges and components
// after resolution; `finalize` refines post-typecheck edges and structural signature hashes on demand.
// `visible` enforces a static schedule-order rule so parallel and serial checks observe identical state.

import ast::ast as *;
import module::loader as loader;
import std::parallel::platform as plat;

const NONE: u32 = 0xFFFFFFFF;
const TMEMO: usize = 1024;
const FNV_OFF: u64 = 0xCBF29CE484222325u64;
const FNV_PRIME: u64 = 0x100000001B3u64;

const fn mix(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(FNV_PRIME);
}

// Half-closed post-order AST node interval `[s, e]` owned by schedule item `o`.
struct Range {
    pub(package) s: u32,
    pub(package) e: u32,
    pub(package) o: u32, // package item index
}

/// Sorted source byte-offset span tables for one module's top-level and member items.
/// Used by `owner_at` as fallback when desugared nodes fall outside post-order `Range` intervals.
pub(package) struct Spans {
    pub(package) top_s: Vector<u32>, // top-level declaration start offsets (sorted)
    pub(package) top_e: Vector<u32>,
    pub(package) top_id: Vector<u32>,
    pub(package) mem_s: Vector<u32>, // member declaration start offsets (sorted)
    pub(package) mem_e: Vector<u32>,
    pub(package) mem_id: Vector<u32>,
}

// Single-entry memoization cache for `owner_at` span lookups; `leaf` skips member probes on hits.
struct Cache {
    pub(package) m: u32,
    pub(package) item: u32,
    pub(package) s: u32,
    pub(package) e: u32,
    pub(package) leaf: bool, // true when `item` cannot contain nested member items
}

/// Lazy per-reader dependency bitset over dependency-first SCCs (`visible`).
/// Every marked component at or above `low` already has its transitive dependencies expanded,
/// so bits at or above `low` are final without materializing a dense O(C^2) matrix.
pub(package) struct Reach {
    seen: Vector<u64>,
    touched: Vector<u32>,
    low: usize,
    src: u32,
}

const fn cache_none() Cache {
    return Cache { m: NONE, item: NONE, s: 0, e: 0, leaf: false };
}

const fn sort_spans(s: &mut Vector<u32>, e: &mut Vector<u32>, id: &mut Vector<u32>) {
    let n = s.len();
    let mut sorted = true;
    for i in 1..n {
        if s[i] < s[i - 1] {
            sorted = false;
            break;
        }
    }
    if sorted {
        return;
    }
    // Insertion sort: synthesized items only append a few out-of-order entries at the tail.
    for i in 1..n {
        let ks = s[i];
        let ke = e[i];
        let ki = id[i];
        let mut j = i;
        while j > 0 && s[j - 1] > ks {
            s.set(j, s[j - 1]);
            e.set(j, e[j - 1]);
            id.set(j, id[j - 1]);
            j -= 1;
        }
        s.set(j, ks);
        e.set(j, ke);
        id.set(j, ki);
    }
}

fn spans_of(p: &loader::Package, m: usize) Spans {
    let mut sp = Spans {
        top_s: Vector::<u32>::new(),
        top_e: Vector::<u32>::new(),
        top_id: Vector::<u32>::new(),
        mem_s: Vector::<u32>::new(),
        mem_e: Vector::<u32>::new(),
        mem_id: Vector::<u32>::new(),
    };
    if !p.modules.at(m).has_ast {
        return sp;
    }
    let a = p.modules.at(m).ast.get_ref();
    for i in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
        let it = p.idx().items.at(i);
        if p.is_gen_synth(m as ModuleId, it.node) {
            continue;
        }
        let s = a.at_const(it.node).span;
        if s.start >= s.end {
            continue;
        }
        if it.owner == loader::ITEM_NONE {
            sp.top_s.push(s.start);
            sp.top_e.push(s.end);
            sp.top_id.push(i as u32);
        } else {
            sp.mem_s.push(s.start);
            sp.mem_e.push(s.end);
            sp.mem_id.push(i as u32);
        }
    }
    sort_spans(&mut sp.top_s, &mut sp.top_e, &mut sp.top_id);
    sort_spans(&mut sp.mem_s, &mut sp.mem_e, &mut sp.mem_id);
    return sp;
}

const fn span_find(s: &Vector<u32>, e: &Vector<u32>, off: u32) u32 {
    let mut lo: usize = 0;
    let mut hi: usize = s.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if s[mid] <= off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 || off >= e[lo - 1] {
        return NONE;
    }
    return (lo - 1) as u32;
}

const fn owner_at(p: &loader::Package, sps: &Vector<Spans>, c: &mut Cache, m: u32, off: u32) u32 {
    if c.m == m && c.leaf && off >= c.s && off < c.e {
        return c.item;
    }
    let sp = sps.at(m as usize);
    c.m = m;
    let k = span_find(&sp.mem_s, &sp.mem_e, off);
    if k != NONE {
        c.item = sp.mem_id[k as usize];
        c.s = sp.mem_s[k as usize];
        c.e = sp.mem_e[k as usize];
        c.leaf = true;
        return c.item;
    }
    let t = span_find(&sp.top_s, &sp.top_e, off);
    if t != NONE {
        c.item = sp.top_id[t as usize];
        c.s = sp.top_s[t as usize];
        c.e = sp.top_e[t as usize];
        c.leaf = p.idx().items.at(c.item as usize).kind != loader::ItemKind::IK_EXTEND as u8;
        return c.item;
    }
    c.item = NONE;
    c.leaf = false;
    return NONE;
}

/// Extracts `owner << 32 | target` dependency edges from module `m`'s frozen resolution tables
/// (pure; runs per task on the resolve frontier).
/// Owners come from contiguous post-order node ranges; post-parse desugared nodes past the last
/// range fall back to declaration spans, and references inside an owner's own ranges emit no edge.
pub(package) fn module_edges(p: &loader::Package, m: usize, sps: &Vector<Spans>, out: &mut Vector<u64>, btag: u64) {
    if !p.modules.at(m).has_ast {
        return;
    }
    let a = p.modules.at(m).ast.get_ref();
    let i0 = p.idx().mod_items[m] as usize;
    let i1 = p.idx().mod_items[m + 1] as usize;
    let nl = i1 - i0;
    // Emit member-to-owner containment edges first so member checks depend on their enclosing block.
    for i in i0..i1 {
        let ow = p.idx().items.at(i).owner;
        if ow != loader::ITEM_NONE {
            out.push(i as u64 << 32 | ow as u64);
        }
    }
    // Partition declaration-pool and body-pool post-order node indices into contiguous per-item `Range`s.
    let mut rs = Vector::<Range>::new();
    let mut mstart = Vector::<u32>::new();
    mstart.resize_default(nl);
    let mut mend = Vector::<u32>::new();
    mend.resize_default(nl);
    let mut opened = Vector::<bool>::new();
    opened.resize_default(nl);
    let mut prev: u32 = 0;
    let decl_end = a.decl_end;
    let mut synth_k = i1;
    for k in i0..i1 {
        let it = p.sched.by_node[k];
        let meta = *p.idx().items.at(it as usize);
        if decl_end != 0 && meta.node >= decl_end {
            synth_k = k;
            break;
        }
        if meta.owner != loader::ITEM_NONE && !opened[(meta.owner - i0 as u32) as usize] {
            let he = ext_head(p, meta.owner);
            rs.push(Range { s: prev, e: he, o: meta.owner });
            mstart.set((meta.owner - i0 as u32) as usize, prev);
            mend.set((meta.owner - i0 as u32) as usize, he);
            opened.set((meta.owner - i0 as u32) as usize, true);
            prev = he + 1;
        }
        rs.push(Range { s: prev, e: meta.node, o: it });
        if meta.owner == loader::ITEM_NONE && !opened[(it - i0 as u32) as usize] {
            mstart.set((it - i0 as u32) as usize, prev);
            mend.set((it - i0 as u32) as usize, meta.node);
        }
        prev = meta.node + 1;
    }
    if decl_end != 0 {
        let mut pin_prev = decl_end;
        for k in i0..synth_k {
            let it = p.sched.by_node[k];
            let meta = *p.idx().items.at(it as usize);
            let nd = a.at_const(meta.node);
            let mut pmax: u32 = 0;
            if nd.kind == NodeKind::NODE_FUNCTION {
                pmax = pinned_body(a, meta.node);
            } else if nd.kind == NodeKind::NODE_INTERFACE {
                let ms = a.ext(meta.node).interface_def.items;
                for j in 0..ms.len {
                    pmax = pmax.max(pinned_body(a, a.list(ms)[j as usize]));
                }
            }
            if pmax >= pin_prev {
                rs.push(Range { s: pin_prev, e: pmax, o: it });
                pin_prev = pmax + 1;
            }
        }
        prev = prev.max(pin_prev);
        for k in synth_k..i1 {
            let it = p.sched.by_node[k];
            let meta = *p.idx().items.at(it as usize);
            if meta.owner != loader::ITEM_NONE && !opened[(meta.owner - i0 as u32) as usize] {
                let he = ext_head(p, meta.owner);
                if he >= prev {
                    rs.push(Range { s: prev, e: he, o: meta.owner });
                    mstart.set((meta.owner - i0 as u32) as usize, prev);
                    mend.set((meta.owner - i0 as u32) as usize, he);
                    prev = he + 1;
                }
                opened.set((meta.owner - i0 as u32) as usize, true);
            }
            if meta.node >= prev {
                rs.push(Range { s: prev, e: meta.node, o: it });
                if meta.owner == loader::ITEM_NONE && !opened[(it - i0 as u32) as usize] {
                    mstart.set((it - i0 as u32) as usize, prev);
                    mend.set((it - i0 as u32) as usize, meta.node);
                }
                prev = meta.node + 1;
            }
        }
    }
    let mut bs = Vector::<Range>::new();
    let mut bstart = Vector::<u32>::new();
    bstart.resize_default(nl);
    let mut bend = Vector::<u32>::new();
    bend.resize_default(nl);
    prev = 0;
    for k in i0..i1 {
        let it = p.sched.by_node[k];
        let meta = *p.idx().items.at(it as usize);
        let nd = a.at_const(meta.node);
        if nd.kind == NodeKind::NODE_FUNCTION && Ast::in_body(a.ext(meta.node).function.body) {
            let end = a.ext(meta.node).function.body & NODE_BODY_MASK;
            bs.push(Range { s: prev, e: end, o: it });
            bstart.set((it - i0 as u32) as usize, prev);
            bend.set((it - i0 as u32) as usize, end);
            prev = end + 1;
        }
    }
    let mut imp_hi: u32 = 0;
    let prog = a.at_const(a.root).as_data.program.items;
    for k in 0..prog.len {
        let iid = a.list(prog)[k as usize];
        if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
            break;
        }
        imp_hi = iid;
    }
    // Sweep declaration and body resolution arrays, tagging body-origin edges with `btag` and
    // memoizing target item lookups in a direct-mapped `TMEMO` table.
    let mut oc = cache_none();
    let mut tc = cache_none();
    let mut tk = Vector::<u64>::new();
    tk.resize_default(TMEMO);
    let mut tv = Vector::<u32>::new();
    tv.resize_default(TMEMO);
    for i in 0..TMEMO {
        tk.set(i, 0xFFFFFFFFFFFFFFFFu64);
    }
    let mut last: u64 = 0;
    for pass in 0..2 {
        let body = pass == 1;
        let sv = if body {
            &a.b.resolutions
        } else {
            &a.resolutions
        };
        let nv = if body {
            &a.b.nodes
        } else {
            &a.nodes
        };
        let rng = if body {
            &bs
        } else {
            &rs
        };
        let nr = rng.len();
        let mut r: usize = 0;
        let n = sv.len();
        let nb = sv.base_len();
        let sb = sv.base_slice();
        for x in 0..n {
            let d = if x < nb {
                sb[x]
            } else {
                unsafe *sv.ptr_at(x)
            };
            if d.node == NODE_NONE {
                continue;
            }
            for _ in r..nr {
                if x as u32 > rng.at(r).e {
                    r += 1;
                } else {
                    break;
                }
            }
            let mut owner = NONE;
            if r < nr && x as u32 >= rng.at(r).s {
                owner = rng.at(r).o;
                if !body && r == 0 && x as u32 <= imp_hi {
                    continue;
                }
            } else {
                owner = owner_at(p, sps, &mut oc, m as u32, (unsafe &*nv.ptr_at(x)).span.start);
                if owner == NONE {
                    continue;
                }
            }
            let ol = (owner - i0 as u32) as usize;
            if d.module as usize == m {
                let tn = d.node & NODE_BODY_MASK;
                if Ast::in_body(d.node) {
                    if tn >= bstart[ol] && tn <= bend[ol] {
                        continue;
                    }
                } else if tn >= mstart[ol] && tn <= mend[ol] {
                    continue;
                }
            }
            let dkey = d.module as u64 << 32 | d.node as u64;
            let slot = (dkey.wrapping_mul(0x9E3779B97F4A7C15u64) >> 54) as usize;
            let target = if tk[slot] == dkey {
                tv[slot]
            } else {
                let mut t = p.item_of(d.module, d.node);
                if t == loader::ITEM_NONE {
                    let dm = d.module as usize;
                    t = owner_at(p, sps, &mut tc, d.module, p.modules.at(dm).ast.get_ref().at_const(d.node).span.start);
                }
                tk.set(slot, dkey);
                tv.set(slot, t);
                t
            };
            if target == NONE || target == owner {
                continue;
            }
            let e = owner as u64 << 32 | target as u64 | ast::pick(body, btag, 0u64);
            if e != last {
                out.push(e);
                last = e;
            }
        }
    }
}

fn csr(n: usize, edges: &Vector<u64>, off: &mut Vector<u32>, tgt: &mut Vector<u32>) {
    csr_masked(n, edges, ~0u64, off, tgt);
}

fn csr_masked(n: usize, edges: &Vector<u64>, mask: u64, off: &mut Vector<u32>, tgt: &mut Vector<u32>) {
    off.clear();
    off.resize_default(n + 1);
    for i in 0..edges.len() {
        let a = ((edges[i] & mask) >> 32) as usize;
        off.set(a + 1, off[a + 1] + 1);
    }
    for i in 0..n {
        off.set(i + 1, off[i + 1] + off[i]);
    }
    tgt.clear();
    tgt.resize_default(edges.len());
    let mut fill = Vector::<u32>::new();
    fill.resize_default(n);
    for i in 0..edges.len() {
        let e = edges[i] & mask;
        let a = (e >> 32) as usize;
        tgt.set((off[a] + fill[a]) as usize, (e & 0xFFFFFFFFu64) as u32);
        fill.set(a, fill[a] + 1);
    }
    let mut seen = Vector::<u32>::new();
    seen.resize_default(n.max(tgt_max(tgt) + 1));
    let mut w: usize = 0;
    let mut lo: usize = 0;
    for a in 0..n {
        let hi = off[a + 1] as usize;
        for k in lo..hi {
            let t = tgt[k] as usize;
            if seen[t] != a as u32 + 1 {
                seen.set(t, a as u32 + 1);
                tgt.set(w, t as u32);
                w += 1;
            }
        }
        lo = hi;
        off.set(a + 1, w as u32);
    }
    tgt.truncate(w);
}

const fn tgt_max(tgt: &Vector<u32>) usize {
    let mut m: usize = 0;
    for i in 0..tgt.len() {
        m = m.max(tgt[i] as usize);
    }
    return m;
}

/// Opens the item index (positional `key`, edit-stable `skey`, `by_node`, own ranges, and
/// `body_hi`/`pin_hi`) before `module_edges`, restoring carried incremental state from `p.carry`.
pub(package) fn open(p: &mut loader::Package) {
    p.ensure_index();
    let n = p.idx().items.len();
    let nm = p.modules.len();
    let mut sch = loader::ItemSched {};
    // Compute positional `(module_path, top_idx, mem_idx)` keys for deterministic ordering.
    sch.key.reserve(n);
    for m in 0..nm {
        let mh = fnv(&p.modules.at(m).path);
        let mut top: u64 = 0;
        let mut mem: u64 = 0;
        for i in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            if p.idx().items.at(i).owner == loader::ITEM_NONE {
                top += 1;
                mem = 0;
                sch.key.push(mix(mix(mh, top), 0));
            } else {
                mem += 1;
                sch.key.push(mix(mix(mh, top), mem));
            }
        }
    }
    // Compute edit-stable name-based keys (`skey`), disambiguating duplicate names/extends per module.
    sch.skey.reserve(n);
    let mut seen = Map::<u64, u64>::new();
    let mut keys = Set::<u64>::new();
    for m in 0..nm {
        let mh = fnv(&p.modules.at(m).path);
        let src = p.modules.at(m).source.as_str();
        seen.clear();
        keys.clear();
        for i in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            let it = *p.idx().items.at(i);
            let mut b = mix(
                if it.owner == loader::ITEM_NONE {
                    mh
                } else {
                    sch.skey[it.owner as usize]
                },
                it.kind,
            );
            if it.name != loader::SYM_NONE && (it.start + it.len) as usize <= src.len() {
                b = mix(b, fnv(src.slice(it.start as usize, (it.start + it.len) as usize)));
            } else if it.kind == loader::ItemKind::IK_EXTEND as u8 && p.modules.at(m).has_ast {
                let a = p.modules.at(m).ast.get_ref();
                let ed = a.ext_extend(it.node);
                for tn in [ed.target_type, ed.interface_type] {
                    if tn != NODE_NONE && a.at_const(tn).span.end as usize <= src.len() {
                        b = mix(b, fnv(src.slice(a.at_const(tn).span.start as usize, a.at_const(tn).span.end as usize)));
                    } else {
                        b = mix(b, 0);
                    }
                }
            }
            let k = seen.get(&b).map(|x: &u64| *x).unwrap_or(0);
            seen.insert(b, k + 1);
            let mut key = mix(b, k);
            for _ in 0..64 {
                if !keys.contains(&key) {
                    break;
                }
                key = mix(key, 0x9E3779B97F4A7C15u64);
            }
            assert(!keys.contains(&key), "an item name key is unique in its module");
            keys.insert(key);
            sch.skey.push(key);
        }
    }
    // Sort items within each module by declaration AST `NodeId` and compute per-item body/pin watermarks.
    sch.by_node.reserve(n);
    for m in 0..nm {
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        let base = sch.by_node.len();
        for i in i0..i1 {
            sch.by_node.push(i as u32);
        }
        for i in base + 1..sch.by_node.len() {
            let v = sch.by_node[i];
            let vn = p.idx().items.at(v as usize).node;
            let mut j = i;
            while j > base && p.idx().items.at(sch.by_node[j - 1] as usize).node > vn {
                sch.by_node.set(j, sch.by_node[j - 1]);
                j -= 1;
            }
            sch.by_node.set(j, v);
        }
    }
    sch.by_node_key.reserve(n);
    for k in 0..n {
        let it = sch.by_node[k];
        let nd = p.idx().items.at(it as usize).node;
        sch.by_node_key.push(nd as u64 << 32 | it as u64);
    }
    sch.top_lo.resize_default(n);
    sch.body_hi.resize_default(n);
    sch.pin_hi.resize_default(n);
    sch.pin_n.resize_default(n);
    for m in 0..nm {
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        let mut prev: u32 = 0;
        let mut bmax: u32 = 0;
        let mut pmax: u32 = 0;
        for k in i0..i1 {
            let it = sch.by_node[k] as usize;
            let meta = *p.idx().items.at(it);
            if meta.owner == loader::ITEM_NONE {
                sch.top_lo.set(it, prev);
                for j in it + 1..n {
                    if p.idx().items.at(j).owner != it as u32 {
                        break;
                    }
                    sch.top_lo.set(j, prev);
                }
                prev = meta.node;
            }
            if p.modules.at(m).has_ast {
                let a = p.modules.at(m).ast.get_ref();
                let kind = a.at_const(meta.node).kind;
                if kind == NodeKind::NODE_FUNCTION {
                    let b = a.ext(meta.node).function.body;
                    if Ast::in_body(b) {
                        bmax = bmax.max(b & NODE_BODY_MASK);
                    }
                    pmax = pmax.max(pinned_body(a, meta.node));
                } else if kind == NodeKind::NODE_INTERFACE {
                    let ms = a.ext(meta.node).interface_def.items;
                    for j in 0..ms.len {
                        pmax = pmax.max(pinned_body(a, a.list(ms)[j as usize]));
                    }
                }
            }
            sch.body_hi.set(k, bmax);
            let before = if k > i0 {
                sch.pin_hi[k - 1]
            } else {
                0
            };
            if pmax > before {
                let lo = if before != 0 {
                    before + 1
                } else {
                    p.modules.at(m).ast.get_ref().decl_end
                };
                sch.pin_n.set(it, pmax + 1 - lo);
            }
            sch.pin_hi.set(k, pmax);
        }
    }
    // Initialize item states, restore incremental carry-over metadata, and record builtin names.
    sch.state.resize_default(n);
    sch.ret_attr.resize_default(n);
    for i in 0..n {
        sch.state.set(i, loader::IS_RESOLVED);
        sch.ret_attr.set(i, 2);
    }
    let c = &p.carry;
    for i in 0..c.items as usize {
        sch.state.set(i, c.state[i]);
        sch.ret_attr.set(i, c.ret_attr[i]);
    }
    let mut it = c.dyn_edges.iter();
    loop {
        switch it.next() {
            Some(e) => {
                sch.dyn_edges.get_mut().insert(*e);
            },
            None => {
                break;
            },
        }
    }
    sch.sig_hash.resize_default(n);
    sch.fin_off.resize_default(n + 1);
    builtin_names(p, &mut sch);
    sch.built = true;
    p.sched = sch;
}

/// Builds the precheck CSR graph and Tarjan SCCs from every module's `module_edges`.
/// Adds extend-to-member edges and type-user-to-extend dispatch edges (omitting self-target and
/// prelude-to-non-prelude edges) so callees precede callers under `visible`.
pub(package) fn build(p: &mut loader::Package, edges: &Vector<u64>) {
    let t0 = plat::now_ns();
    let n = p.idx().items.len();
    let mut xe = Vector::<u64>::new();
    let mut self_t = Vector::<u32>::new();
    self_t.resize_default(n);
    for i in 0..n {
        self_t.set(i, loader::ITEM_NONE);
    }
    for i in 0..n {
        let it = *p.idx().items.at(i);
        if it.kind != loader::ItemKind::IK_EXTEND as u8 || !p.modules.at(it.module as usize).has_ast {
            continue;
        }
        let a = p.modules.at(it.module as usize).ast.get_ref();
        let tn = a.ext(it.node).extend_def.target_type;
        if tn == NODE_NONE {
            continue;
        }
        let d = a.resolution_def(tn);
        if d.node == NODE_NONE {
            continue;
        }
        let t = p.item_of(d.module, d.node);
        if t != loader::ITEM_NONE {
            xe.push(t as u64 << 32 | i as u64);
            self_t.set(i, t);
            for j in i + 1..n {
                if p.idx().items.at(j).owner != i as u32 {
                    break;
                }
                self_t.set(j, t);
            }
        }
    }
    let mut xoff = Vector::<u32>::new();
    let mut xtgt = Vector::<u32>::new();
    csr(n, &xe, &mut xoff, &mut xtgt);
    let mut extra: usize = 0;
    for i in 0..edges.len() {
        let e = edges[i];
        let t = (e & 0xFFFFFFFFu64) as usize;
        if self_t[(e >> 32) as usize] != t as u32 {
            extra += (xoff[t + 1] - xoff[t]) as usize;
        }
    }
    let mut all = Vector::<u64>::with_capacity(edges.len() + extra + 2 * n);
    for i in 0..edges.len() {
        let e = edges[i];
        all.push(e);
        let t = (e & 0xFFFFFFFFu64) as usize;
        if self_t[(e >> 32) as usize] == t as u32 {
            continue;
        }
        let pre = p.modules.at(p.idx().items.at((e >> 32) as usize).module as usize).prelude;
        for k in xoff[t] as usize..xoff[t + 1] as usize {
            if !pre || p.modules.at(p.idx().items.at(xtgt[k] as usize).module as usize).prelude {
                all.push(e & 0xFFFFFFFF00000000u64 | xtgt[k] as u64);
            }
        }
    }
    for i in 0..n {
        let ow = p.idx().items.at(i).owner;
        if ow != loader::ITEM_NONE {
            all.push(ow as u64 << 32 | i as u64);
        }
    }
    let mut off = Vector::<u32>::new();
    let mut tgt = Vector::<u32>::new();
    csr(n, &all, &mut off, &mut tgt);
    let mut comp = Vector::<u32>::new();
    let ncomp = condense(n, &off, &tgt, &mut comp) as u32;
    let nc = ncomp as usize;
    let mut ce = Vector::<u64>::new();
    for i in 0..n {
        let a = comp[i];
        for e in off[i] as usize..off[i + 1] as usize {
            let b = comp[tgt[e] as usize];
            if a != b {
                ce.push(a as u64 << 32 | b as u64);
            }
        }
    }
    let mut ci = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        ci.push(comp[i] as u64 << 32 | i as u64);
    }
    csr(nc, &ce, &mut p.sched.cdep_off, &mut p.sched.cdep);
    csr(nc, &ci, &mut p.sched.citem_off, &mut p.sched.citem);
    p.sched.pre_off = off;
    p.sched.pre_edges = tgt;
    p.sched.xoff = xoff;
    p.sched.xtgt = xtgt;
    p.sched.comp = comp;
    p.sched.ncomp = ncomp;
    p.sched.build_ns = plat::now_ns() - t0;
}

// Collects sorted `(name_hash << 32 | extend_item)` entries for non-prelude builtin extends.
// Prelude extends are omitted because prelude items are already visible outside the prelude and
// common names (`fmt`, `eq`, `hash`) would collapse prelude SCCs into one giant component.
fn builtin_names(p: &loader::Package, sch: &mut loader::ItemSched) {
    let n = p.idx().items.len();
    let names = &mut sch.bnames;
    for i in 0..n {
        let it = *p.idx().items.at(i);
        let m = it.module as usize;
        if it.kind != loader::ItemKind::IK_EXTEND as u8 || !p.modules.at(m).has_ast || p.modules.at(m).prelude {
            continue;
        }
        let a = p.modules.at(m).ast.get_ref();
        let src = p.modules.at(m).source.as_str();
        let ed = a.ext_extend(it.node);
        if ed.target_type == NODE_NONE || a.at_const(ed.target_type).kind != NodeKind::NODE_TYPE_PATH {
            continue;
        }
        let tp = a.at_const(ed.target_type).as_data.type_path;
        if tp.parts.len != 1 || bt_of_name(src, a.at_const(a.list(tp.parts)[0]).as_data.name.text) < 0 {
            continue;
        }
        for j in i + 1..n {
            let mj = *p.idx().items.at(j);
            if mj.owner != i as u32 {
                break;
            }
            names.push(
                name_key(&mut sch.bmask, src.slice(mj.start as usize, (mj.start + mj.len) as usize)) << 32 | i as u64,
            );
        }
        if ed.interface_type == NODE_NONE || a.at_const(ed.interface_type).kind != NodeKind::NODE_TYPE_PATH {
            continue;
        }
        let ip = a.at_const(ed.interface_type).as_data.type_path.parts;
        let iname = a.at_const(a.list(ip)[(ip.len - 1) as usize]).as_data.name.text;
        let sym = p.idx().syms.find(src.slice(iname.start as usize, iname.end as usize));
        if sym == loader::SYM_NONE {
            continue;
        }
        for f in 0..n {
            let fi = *p.idx().items.at(f);
            if fi.kind != loader::ItemKind::IK_INTERFACE as u8 || fi.name != sym || !p.modules.at(fi.module as usize).has_ast {
                continue;
            }
            let fa = p.modules.at(fi.module as usize).ast.get_ref();
            let fsrc = p.modules.at(fi.module as usize).source.as_str();
            let its = fa.ext(fi.node).interface_def.items;
            for k in 0..its.len {
                let fnode = fa.at_const(fa.list(its)[k as usize]);
                if fnode.kind == NodeKind::NODE_FUNCTION {
                    let t = fa.at_const(fa.ext_name(fa.list(its)[k as usize])).as_data.name.text;
                    names.push(name_key(&mut sch.bmask, fsrc.slice(t.start as usize, t.end as usize)) << 32 | i as u64);
                }
            }
        }
    }
    names.sort();
}

/// Emits conservative dispatch edges for non-prelude builtin-extend member names (pure; runs on the
/// resolve frontier). Name matching over-approximates dispatch to preserve soundness; `finalize`
/// replaces these with checker-resolved edges.
pub(package) fn builtin_edges(p: &loader::Package, m: usize, sps: &Vector<Spans>, out: &mut Vector<u64>) {
    let names = &p.sched.bnames;
    if names.len() == 0 || !p.modules.at(m).has_ast || p.modules.at(m).prelude {
        return;
    }
    let mut c = cache_none();
    let a = p.modules.at(m).ast.get_ref();
    let src = p.modules.at(m).source.as_str();
    let nm = a.nodes.len();
    let nb = if a.b.released {
        0usize
    } else {
        a.b.nodes.len()
    };
    for x in 0..nm + nb {
        let sv = if x < nm {
            &a.nodes
        } else {
            &a.b.nodes
        };
        let xi = if x < nm {
            x
        } else {
            x - nm
        };
        let nd = if xi < sv.base_len() {
            &sv.base_slice()[xi]
        } else {
            unsafe &*sv.ptr_at(xi)
        };
        if nd.kind != NodeKind::NODE_MEMBER && nd.kind != NodeKind::NODE_TYPE_PATH {
            continue;
        }
        let id = if x < nm {
            x as NodeId
        } else {
            xi as NodeId | NODE_BODY
        };
        let mut name = NODE_NONE;
        if nd.kind == NodeKind::NODE_MEMBER {
            name = nd.as_data.member.member;
        } else if nd.kind == NodeKind::NODE_TYPE_PATH && a.at_const(id).as_data.type_path.parts.len > 1 {
            let parts = a.at_const(id).as_data.type_path.parts;
            name = a.list(parts)[(parts.len - 1) as usize];
        }
        if name == NODE_NONE {
            continue;
        }
        let t = a.at_const(name).as_data.name.text;
        let nt = src.slice(t.start as usize, t.end as usize);
        if nt.len() == 0 || (p.sched.bmask >> mask_bit(nt) & 1) == 0 {
            continue;
        }
        let h = fnv(nt) >> 32;
        let mut k = switch names.binary_search(&(h << 32)) {
            Ok(v) => v,
            Err(v) => v,
        };
        if k >= names.len() || names[k] >> 32 != h {
            continue;
        }
        let mut owner = owner_of(p, m as ModuleId, id);
        if owner == NONE {
            owner = owner_at(p, sps, &mut c, m as u32, nd.span.start);
            if owner == NONE {
                continue;
            }
        }
        while k < names.len() && names[k] >> 32 == h {
            let e = (names[k] & 0xFFFFFFFFu64) as u32;
            if owner != e {
                out.push(owner as u64 << 32 | e as u64);
            }
            k += 1;
        }
    }
}

const fn name_key(mask: &mut u64, s: str) u64 {
    if s.len() != 0 {
        *mask = *mask | 1u64 << mask_bit(s);
    }
    return fnv(s) >> 32;
}

const fn mask_bit(s: str) u64 {
    return s.byte_at(0) as u64 * 7 + s.len() as u64 & 63;
}

/// Reports whether `target`'s checked state is visible to `reader`.
/// Uses a static schedule-graph rule (dependency SCCs, earlier index within the same SCC, prelude
/// before non-prelude) so results are independent of worker scheduling; falls back to readiness state
/// when no component graph was built (LSP).
pub(package) fn visible(p: &loader::Package, reader: loader::ItemId, target: loader::ItemId, r: &mut Reach) bool {
    if target == reader {
        return true;
    }
    let s = &p.sched;
    if s.ncomp == 0 {
        return p.item_state_at(target) >= loader::IS_CHECKED;
    }
    let ct = s.comp[target as usize];
    if ct == s.comp[reader as usize] {
        return target < reader;
    }
    let tm = p.idx().items.at(target as usize).module as usize;
    let rm = p.idx().items.at(reader as usize).module as usize;
    if p.modules.at(tm).prelude && !p.modules.at(rm).prelude {
        return true;
    }
    return r.has(p, ct as usize);
}

pub(package) fn run_slot(p: &loader::Package, m: usize, node: NodeId) usize {
    let a = p.modules.at(m).ast.get_ref();
    let pinned = !Ast::in_body(node);
    let his = if pinned {
        &p.sched.pin_hi
    } else {
        &p.sched.body_hi
    };
    let b = node & NODE_BODY_MASK;
    let mut lo = p.idx().mod_items[m] as usize;
    let end = p.idx().mod_items[m + 1] as usize;
    let mut hi = end;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if his[mid] < b {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    while lo < end {
        let prev = if lo == p.idx().mod_items[m] as usize {
            0
        } else {
            his[lo - 1]
        };
        if pinned && his[lo] > prev {
            break;
        }
        let f = p.idx().items.at(p.sched.by_node[lo] as usize).node;
        if !pinned && a.at_const(f).kind == NodeKind::NODE_FUNCTION && Ast::in_body(a.ext(f).function.body) {
            break;
        }
        lo += 1;
    }
    return lo;
}

fn pinned_body(a: &Ast, f: NodeId) u32 {
    if a.at_const(f).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let b = a.ext(f).function.body;
    return pick(b != NODE_NONE && a.past_decls(b), b, 0);
}

pub(package) fn owner_of(p: &loader::Package, m: ModuleId, node: NodeId) loader::ItemId {
    if !p.sched.built || m as usize + 1 >= p.idx().mod_items.len() {
        return loader::ITEM_NONE;
    }
    let k = owner_slot(p, m as usize, node);
    if k >= p.idx().mod_items[m as usize + 1] as usize {
        return loader::ITEM_NONE;
    }
    let it = p.sched.by_node[k];
    let meta = *p.idx().items.at(it as usize);
    if meta.owner != loader::ITEM_NONE && !Ast::in_body(node) {
        let a = p.modules.at(m as usize).ast.get_ref();
        if !a.past_decls(node) {
            let he = ext_head(p, meta.owner);
            if he != NODE_NONE && node <= he {
                return meta.owner;
            }
        }
    }
    return it;
}

fn owner_slot(p: &loader::Package, m: usize, node: NodeId) usize {
    let a = p.modules.at(m).ast.get_ref();
    if Ast::in_body(node) || a.past_decls(node) {
        return run_slot(p, m, node);
    }
    let mut lo = p.idx().mod_items[m] as usize;
    let mut hi = p.idx().mod_items[m + 1] as usize;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if p.idx().items.at(p.sched.by_node[mid] as usize).node < node {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

const fn node_pos(p: &loader::Package, m: usize, it: loader::ItemId) usize {
    let nd = p.idx().items.at(it as usize).node;
    let mut lo = p.idx().mod_items[m] as usize;
    let mut hi = p.idx().mod_items[m + 1] as usize;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if p.idx().items.at(p.sched.by_node[mid] as usize).node < nd {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

fn range_start(p: &loader::Package, m: usize, k: usize, arena: u32) u32 {
    let first = k == p.idx().mod_items[m] as usize;
    if arena == STABLE_PINNED {
        let before = if first {
            0
        } else {
            p.sched.pin_hi[k - 1]
        };
        if before != 0 {
            return before + 1;
        }
        return p.modules.at(m).ast.get_ref().decl_end;
    }
    if arena == NODE_BODY {
        return if first {
            0
        } else {
            p.sched.body_hi[k - 1] + 1
        };
    }
    if !first {
        return p.idx().items.at(p.sched.by_node[k - 1] as usize).node + 1;
    }
    let a = p.modules.at(m).ast.get_ref();
    let prog = a.at_const(a.root).as_data.program.items;
    let mut lo: u32 = 1;
    for q in 0..prog.len {
        let iid = a.list(prog)[q as usize];
        if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
            break;
        }
        lo = iid + 1;
    }
    return lo;
}

/// Tag bit for a `stable_ref` offset inside a pinned body past `Ast.decl_end` (body arena uses `NODE_BODY`).
pub(package) const STABLE_PINNED: u32 = 0x80000000;

// Tag for a `stable_ref` offset inside an extend's header (`ext_head`), distinct from all arena tags.
const STABLE_HEAD: u32 = NODE_BODY | STABLE_PINNED;

fn ext_head(p: &loader::Package, it: loader::ItemId) NodeId {
    let x = *p.idx().items.at(it as usize);
    if x.kind != loader::ItemKind::IK_EXTEND as u8 {
        return NODE_NONE;
    }
    let a = p.modules.at(x.module as usize).ast.get_ref();
    let ed = a.ext_extend(x.node);
    let mut hi = ed.target_type;
    if ed.interface_type != NODE_NONE {
        hi = hi.max(ed.interface_type);
    }
    for g in 0..ed.generics.len {
        hi = hi.max(a.list(ed.generics)[g as usize]);
    }
    return hi;
}

fn own_start(p: &loader::Package, m: usize, k: usize, arena: u32) u32 {
    let st = range_start(p, m, k, arena);
    if arena != 0 {
        return st;
    }
    let ow = p.idx().items.at(p.sched.by_node[k] as usize).owner;
    if ow == loader::ITEM_NONE {
        return st;
    }
    return st.max(ext_head(p, ow) + 1);
}

const fn ext_first(p: &loader::Package, m: usize, it: loader::ItemId) usize {
    let mut c: usize = 0;
    let me = p.idx().mod_items[m + 1] as usize;
    while it as usize + 1 + c < me && p.idx().items.at(it as usize + 1 + c).owner == it {
        c += 1;
    }
    return node_pos(p, m, it) - c;
}

/// Encodes `(m, node)` as `(owner_item, arena_tagged_offset)` stable across edits elsewhere in `m`.
/// Returns `(ITEM_NONE, 0)` for nodes outside item ranges; extend headers map to the extend with `STABLE_HEAD`.
pub(package) fn stable_ref(p: &loader::Package, m: ModuleId, node: NodeId) (loader::ItemId, u32) {
    if !p.sched.built || m as usize + 1 >= p.idx().mod_items.len() || !p.modules.at(m as usize).has_ast {
        return (loader::ITEM_NONE, 0);
    }
    let k = owner_slot(p, m as usize, node);
    if k >= p.idx().mod_items[m as usize + 1] as usize {
        return (loader::ITEM_NONE, 0);
    }
    let it = p.sched.by_node[k];
    let mut ow = p.idx().items.at(it as usize).owner;
    if ow == loader::ITEM_NONE {
        ow = it;
    }
    let hd = ext_head(p, ow);
    if hd != NODE_NONE && !Ast::in_body(node) && node <= hd {
        let st = range_start(p, m as usize, ext_first(p, m as usize, ow), 0);
        if node < st {
            return (loader::ITEM_NONE, 0);
        }
        return (ow, STABLE_HEAD | node - st);
    }
    let a = p.modules.at(m as usize).ast.get_ref();
    let arena = if Ast::in_body(node) {
        NODE_BODY
    } else if a.past_decls(node) {
        STABLE_PINNED
    } else {
        0
    };
    let st = own_start(p, m as usize, k, arena);
    let b = node & NODE_BODY_MASK;
    if b < st {
        return (loader::ITEM_NONE, 0);
    }
    return (it, arena | b - st);
}

/// Decodes a `(it, off)` pair from `stable_ref` back to a `NodeId`, or `NODE_NONE` if out of range.
pub(package) fn stable_node(p: &loader::Package, it: loader::ItemId, off: u32) NodeId {
    let m = p.idx().items.at(it as usize).module as usize;
    let arena = off & STABLE_HEAD;
    if arena == STABLE_HEAD {
        let n = range_start(p, m, ext_first(p, m, it), 0) + (off & NODE_BODY_MASK);
        let (o, _) = stable_ref(p, m as ModuleId, n);
        return pick(o == it, n, NODE_NONE);
    }
    let k = node_pos(p, m, it);
    if k >= p.idx().mod_items[m + 1] as usize {
        return NODE_NONE;
    }
    let b = own_start(p, m, k, arena) + (off & NODE_BODY_MASK);
    let n = pick(arena == NODE_BODY, b | NODE_BODY, b);
    let (o, _) = stable_ref(p, m as ModuleId, n);
    return pick(o == it, n, NODE_NONE);
}

pub(package) fn stable_name(p: &loader::Package, m: ModuleId, node: NodeId, out: &mut String) bool {
    if !p.sched.built || p.sched.skey.len() != p.idx().items.len() {
        return false;
    }
    let (it, off) = stable_ref(p, m, node);
    if it == loader::ITEM_NONE {
        return false;
    }
    out.push_hex(p.sched.skey[it as usize], false);
    out.push_byte(b'_');
    out.push_hex(off, false);
    return true;
}

pub(package) fn build_serial(p: &mut loader::Package) {
    let t0 = plat::now_ns();
    open(p);
    let t1 = plat::now_ns();
    let sps = spans_all(p);
    let t2 = plat::now_ns();
    let mut edges = replace(&mut p.carry.rs_edges, Vector::<u64>::new());
    for m in p.root_module as usize..p.modules.len() {
        module_edges(p, m, &sps, &mut edges, 0);
        builtin_edges(p, m, &sps, &mut edges);
    }
    let t3 = plat::now_ns();
    build(p, &edges);
    if p.icost_on {
        eprint(
            "item-stats build steps: open {} ms, spans {} ms, scan {} ms ({} raw edges), csr+scc {} ms\n",
            ms(t1 - t0),
            ms(t2 - t1),
            ms(t3 - t2),
            edges.len(),
            ms(plat::now_ns() - t3),
        );
    }
    p.sched.build_ns = plat::now_ns() - t0;
    if p.carry.keep {
        p.carry.rs_edges = edges;
    }
}

pub(package) fn spans_all(p: &loader::Package) Vector<Spans> {
    let mut sps = Vector::<Spans>::new();
    for m in 0..p.modules.len() {
        sps.push(spans_of(p, m));
    }
    return sps;
}

/// Builds final (`fin_*`) and signature-shape (`shp_*`) CSR ranges from post-typecheck edges.
/// Plain extends do not own shape edges to members (callers name them directly); interface conformances do.
pub(package) fn build_final(p: &mut loader::Package, edges: &Vector<u64>) {
    let n = p.idx().items.len();
    let mut shp_n: usize = 0;
    for i in 0..edges.len() {
        if (edges[i] & BODY_EDGE) != 0 {
            continue;
        }
        shp_n += 1;
        let t = (edges[i] & 0xFFFFFFFFu64) as usize;
        if t + 1 < p.sched.xoff.len() {
            shp_n += (p.sched.xoff[t + 1] - p.sched.xoff[t]) as usize;
        }
    }
    let mut shp = Vector::<u64>::with_capacity(shp_n + 2 * n);
    for i in 0..edges.len() {
        if (edges[i] & BODY_EDGE) != 0 {
            continue;
        }
        let e = edges[i];
        shp.push(e);
        let t = (e & 0xFFFFFFFFu64) as usize;
        if t + 1 < p.sched.xoff.len() {
            for k in p.sched.xoff[t] as usize..p.sched.xoff[t + 1] as usize {
                shp.push(e & 0xFFFFFFFF00000000u64 | p.sched.xtgt[k] as u64);
            }
        }
    }
    for i in 0..n {
        let ow = p.idx().items.at(i).owner;
        if ow == loader::ITEM_NONE {
            continue;
        }
        shp.push(i as u64 << 32 | ow as u64);
        let o = *p.idx().items.at(ow as usize);
        let a = p.modules.at(o.module as usize).ast.get_ref();
        if o.kind != loader::ItemKind::IK_EXTEND as u8 || a.ext(o.node).extend_def.interface_type != NODE_NONE {
            shp.push(ow as u64 << 32 | i as u64);
        }
    }
    let mut off = Vector::<u32>::new();
    let mut tgt = Vector::<u32>::new();
    csr_masked(n, edges, ~BODY_EDGE, &mut off, &mut tgt);
    p.sched.fin_off = off;
    p.sched.fin_edges = tgt;
    let mut so = Vector::<u32>::new();
    let mut st = Vector::<u32>::new();
    csr(n, &shp, &mut so, &mut st);
    p.sched.shp_off = so;
    p.sched.shp_edges = st;
    p.sched.final_edges = true;
}

pub(package) fn build_final_fin_only(p: &mut loader::Package, edges: &Vector<u64>) {
    let n = p.idx().items.len();
    let mut off = Vector::<u32>::new();
    off.resize_default(n + 1);
    for i in 0..edges.len() {
        let s = ((edges[i] & ~BODY_EDGE) >> 32) as usize;
        if s < n {
            off.set(s + 1, off[s + 1] + 1);
        }
    }
    for s in 1..n + 1 {
        off.set(s, off[s] + off[s - 1]);
    }
    let mut cur = Vector::<u32>::with_capacity(n);
    for s in 0..n {
        cur.push(off[s]);
    }
    let mut tgt = Vector::<u32>::new();
    tgt.resize_default(off[n] as usize);
    for i in 0..edges.len() {
        let e = edges[i] & ~BODY_EDGE;
        let s = (e >> 32) as usize;
        if s < n {
            let pos = cur[s] as usize;
            cur.set(s, (pos + 1) as u32);
            tgt.set(pos, (e & 0xFFFFFFFFu64) as u32);
        }
    }
    p.sched.fin_off = off;
    p.sched.fin_edges = tgt;
    p.sched.final_edges = true;
}

pub(package) fn refresh_body_hi(p: &mut loader::Package, m: usize) {
    if !p.sched.built || m + 1 >= p.idx().mod_items.len() {
        return;
    }
    let i0 = p.idx().mod_items[m] as usize;
    let i1 = p.idx().mod_items[m + 1] as usize;
    let a = p.modules.at(m).ast.get_ref();
    let mut bmax: u32 = 0;
    for k in i0..i1 {
        let it = p.sched.by_node[k] as usize;
        let meta = *p.idx().items.at(it);
        if p.modules.at(m).has_ast && a.at_const(meta.node).kind == NodeKind::NODE_FUNCTION {
            let b = a.ext(meta.node).function.body;
            if Ast::in_body(b) {
                bmax = bmax.max(b & NODE_BODY_MASK);
            }
        }
        p.sched.body_hi.set(k, bmax);
    }
}

pub(package) const BODY_EDGE: u64 = 1u64 << 63;

/// Refines the schedule index after typecheck with final dependency ranges and structural signature hashes.
/// Sorts `dyn_edges` before merging so CSR row order does not depend on parallel worker timing.
pub(package) fn finalize(p: &mut loader::Package) {
    if !p.sched.built || p.sched.finalized {
        return;
    }
    p.sched.finalized = true;
    let t0 = plat::now_ns();
    let n = p.idx().items.len();
    let sps = spans_all(p);
    let mut edges = Vector::<u64>::new();
    for m in 0..p.modules.len() {
        module_edges(p, m, &sps, &mut edges, 0);
    }
    let mut dynv = Vector::<u64>::with_capacity(p.sched.dyn_edges.get_ref().len());
    for e in p.sched.dyn_edges.get_ref().iter() {
        dynv.push(*e);
    }
    dynv.sort();
    for i in 0..dynv.len() {
        edges.push(dynv[i]);
    }
    build_final(p, &edges);
    p.sched.dyn_edges = UnsafeCell::<Set<u64>>::new(Set::<u64>::new());
    let t1 = plat::now_ns();
    p.ensure_sigs();
    let mut hashes = Vector::<u64>::new();
    hashes.resize_default(n);
    let mut c = cache_none();
    let mut akeys = Vector::<u64>::new();
    let mut am = p.modules.len();
    for i in 0..n {
        let m = p.idx().items.at(i).module as usize;
        if m != am {
            am = m;
            akeys.clear();
            let attrs = &p.modules.at(m).ast.get_ref().attrs;
            for k in 0..attrs.len() {
                akeys.push(attrs.at(k).owner as u64 << 32 | k as u64);
            }
            akeys.sort();
        }
        hashes.set(i, sig_hash(p, &sps, &mut c, i, &akeys));
    }
    p.sched.sig_hash = hashes;
    p.sched.final_ns = t1 - t0;
    p.sched.hash_ns = plat::now_ns() - t1;
}

fn sig_hash(p: &loader::Package, sps: &Vector<Spans>, c: &mut Cache, i: usize, akeys: &Vector<u64>) u64 {
    let it = *p.idx().items.at(i);
    let m = it.module as usize;
    let a = p.modules.at(m).ast.get_ref();
    let mut h = mix(mix(p.sched.key[i], it.kind), it.vis);
    let mut k = switch akeys.binary_search(&(it.node as u64 << 32)) {
        Ok(x) => x,
        Err(x) => x,
    };
    while k < akeys.len() && akeys[k] >> 32 == it.node as u64 {
        let ai = (akeys[k] & 0xFFFFFFFFu64) as u32;
        let at = a.attrs.at(ai as usize);
        let v = if at.expr {
            a.attr_value_of(ai).v
        } else {
            at.arg as u64
        };
        h = mix(mix(h, at.kind), v);
        k += 1;
    }
    for ci in 0..a.custom_attrs.len() {
        let ca = a.custom_attrs.at(ci);
        if ca.owner == it.node {
            h = mix(h, 0x4341545452u64);
            h = node_hash(p, sps, c, m, ca.expr, h, 0);
        }
    }
    if !a.valid(it.node) {
        return h;
    }
    let nd = a.at_const(it.node);
    if nd.kind == NodeKind::NODE_FUNCTION {
        let fd = a.ext(it.node).function;
        h = mix(
            h,
            fd.is_extern() as u64 | fd.is_variadic() as u64 << 1 | fd.is_const() as u64 << 2 | fd.is_unsafe() as u64 << 3,
        );
        h = mix(h, fd.generics.len);
        for g in 0..fd.generics.len {
            h = node_hash(p, sps, c, m, a.list(fd.generics)[g as usize], h, 0);
        }
        for w in 0..fd.where_clause.len {
            h = node_hash(p, sps, c, m, a.list(fd.where_clause)[w as usize], h, 0);
        }
        let sig = p.item_sig(it.module, it.node);
        if sig != null {
            let s = unsafe *sig;
            h = mix(mix(h, s.np), s.nr);
            for k in 0..s.np as u32 + s.nr as u32 {
                h = ty_hash(p, sps, c, it.module, p.sig_type(s.start + k), h, 0);
            }
        }
        if it.owner != loader::ITEM_NONE {
            h = mix(h, p.sched.key[it.owner as usize]);
        }
    } else if nd.kind == NodeKind::NODE_STRUCT || nd.kind == NodeKind::NODE_ENUM {
        let ag = a.ext_agg(it.node);
        h = mix(h, ag.members.len);
        for k in 0..ag.members.len {
            let mem = a.list(ag.members)[k as usize];
            h = ty_hash(p, sps, c, it.module, a.type_of(mem), h, 0);
        }
    } else if nd.kind == NodeKind::NODE_EXTEND {
        let ed = a.ext_extend(it.node);
        h = node_hash(p, sps, c, m, ed.target_type, h, 0);
        h = node_hash(p, sps, c, m, ed.interface_type, h, 0);
    } else if nd.kind == NodeKind::NODE_INTERFACE {
        let idf = a.ext(it.node).interface_def;
        h = mix(h, idf.items.len);
        for k in 0..idf.items.len {
            let mem = a.list(idf.items)[k as usize];
            let mn = a.at_const(mem);
            if mn.kind != NodeKind::NODE_FUNCTION {
                h = ty_hash(p, sps, c, it.module, a.type_of(mem), h, 0);
                continue;
            }
            let fd = a.ext(mem).function;
            for q in 0..fd.params.len {
                h = ty_hash(p, sps, c, it.module, a.type_of(a.list(fd.params)[q as usize]), h, 0);
            }
            for q in 0..fd.returns.len {
                h = ty_hash(p, sps, c, it.module, a.type_of(a.list(fd.returns)[q as usize]), h, 0);
            }
        }
    } else {
        h = ty_hash(p, sps, c, it.module, a.type_of(it.node), h, 0);
    }
    return h;
}

fn node_hash(p: &loader::Package, sps: &Vector<Spans>, c: &mut Cache, m: usize, id: NodeId, mut h: u64, depth: u32) u64 {
    if id == NODE_NONE {
        return mix(h, 0);
    }
    let a = p.modules.at(m).ast.get_ref();
    if !a.valid(id) {
        return h;
    }
    let d = a.resolution_def(id);
    if d.node != NODE_NONE {
        h = mix(h, decl_key(p, sps, c, d.module as usize, d.node));
    }
    return ty_hash(p, sps, c, m as ModuleId, a.type_of(id), h, depth);
}

fn decl_key(p: &loader::Package, sps: &Vector<Spans>, c: &mut Cache, m: usize, node: NodeId) u64 {
    let it = p.item_of(m as ModuleId, node);
    if it != loader::ITEM_NONE {
        return p.sched.key[it as usize];
    }
    if sps.len() == 0 {
        return mix(fnv(&p.modules.at(m).path), node);
    }
    let a = p.modules.at(m).ast.get_ref();
    if !a.valid(node) {
        return 0;
    }
    let s = a.at_const(node).span.start;
    let ow = owner_at(p, sps, c, m as u32, s);
    if ow == NONE {
        return mix(fnv(&p.modules.at(m).path), s);
    }
    return mix(p.sched.key[ow as usize], s - c.s);
}

pub(package) fn type_hash(p: &loader::Package, m: ModuleId, t: TypeId, h: u64) u64 {
    let sps = Vector::<Spans>::new();
    let mut c = cache_none();
    return ty_hash(p, &sps, &mut c, m, t, h, 0);
}

fn ty_hash(p: &loader::Package, sps: &Vector<Spans>, c: &mut Cache, m: ModuleId, t: TypeId, mut h: u64, depth: u32) u64 {
    if t == TYPE_NONE || depth > 32 {
        return mix(h, 0xFF);
    }
    let a = p.module_ast_const(m);
    let ty = *a.type_at(t);
    let k = ty.kind;
    h = mix(mix(h, k as u64), ty.qualifier);
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        return ty_hash(p, sps, c, m, ty.as_data.elem, h, depth + 1);
    }
    if ty.arr_sym() {
        h = ty_hash(p, sps, c, m, ty.as_data.arr.len, h, depth + 1);
        return ty_hash(p, sps, c, m, ty.as_data.arr.elem, h, depth + 1);
    }
    if k == TypeKind::TYPE_ARRAY {
        return ty_hash(p, sps, c, m, ty.as_data.arr.elem, mix(h, ty.as_data.arr.len), depth + 1);
    }
    if ty.fn_sig() {
        let sig = *a.instance(ty.as_data.fnp.sig);
        h = mix(h, sig.module as u64 << 32 | sig.decl as u64);
        if sig.lts != 0 {
            h = mix(h, sig.lts);
        }
        for i in 0..sig.n {
            h = ty_hash(p, sps, c, m, sig.args[i as usize], h, depth + 1);
        }
        return h;
    }
    if k == TypeKind::TYPE_INSTANCE || k == TypeKind::TYPE_DYN || k == TypeKind::TYPE_ASSOC {
        let inst = *a.instance(ty.as_data.inst);
        h = mix(h, decl_key(p, sps, c, inst.module as usize, inst.decl));
        for i in 0..inst.n {
            h = ty_hash(p, sps, c, m, inst.args[i as usize], h, depth + 1);
        }
        return h;
    }
    if k == TypeKind::TYPE_BUILTIN {
        return mix(h, ty.builtin() as u64);
    }
    if k == TypeKind::TYPE_CONST {
        return mix(h, ty.as_data.value as u64);
    }
    if k == TypeKind::TYPE_FIELD_PROJECTION {
        return ty_hash(
            p,
            sps,
            c,
            m,
            ty.as_data.proj.owner,
            mix(h, decl_key(p, sps, c, ty.module as usize, ty.as_data.proj.binder)),
            depth + 1,
        );
    }
    if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM || k == TypeKind::TYPE_OPAQUE || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_CONST_EXPR {
        return mix(h, decl_key(p, sps, c, ty.module as usize, ty.as_data.decl));
    }
    return h;
}

/// Iterative Tarjan SCC condensation over a CSR graph; numbers components dependency-first
/// (every referenced component receives a lower id than its referrers).
pub(package) fn condense(n: usize, off: &Vector<u32>, tgt: &Vector<u32>, comp: &mut Vector<u32>) usize {
    let mut index = Vector::<u32>::new();
    index.resize_default(n);
    let mut low = Vector::<u32>::new();
    low.resize_default(n);
    let mut on = Vector::<bool>::new();
    on.resize_default(n);
    comp.clear();
    comp.resize_default(n);
    let mut stack = Vector::<u32>::new();
    let mut work = Vector::<u32>::new();
    let mut next: u32 = 1;
    let mut ncomp: usize = 0;
    for root in 0..n {
        if index[root] != 0 {
            continue;
        }
        work.push(root as u32);
        work.push(off[root]);
        index.set(root, next);
        low.set(root, next);
        next += 1;
        stack.push(root as u32);
        on.set(root, true);
        for _ in 0..2 * tgt.len() + 2 * n + 2 {
            if work.len() == 0 {
                break;
            }
            let v = work[work.len() - 2] as usize;
            let e = work[work.len() - 1];
            if e < off[v + 1] {
                work.set(work.len() - 1, e + 1);
                let wv = tgt[e as usize] as usize;
                if index[wv] == 0 {
                    index.set(wv, next);
                    low.set(wv, next);
                    next += 1;
                    stack.push(wv as u32);
                    on.set(wv, true);
                    work.push(wv as u32);
                    work.push(off[wv]);
                } else if on[wv] && index[wv] < low[v] {
                    low.set(v, index[wv]);
                }
                continue;
            }
            if low[v] == index[v] {
                for _ in 0..stack.len() {
                    let x = stack[stack.len() - 1] as usize;
                    stack.truncate(stack.len() - 1);
                    on.set(x, false);
                    comp.set(x, ncomp as u32);
                    if x == v {
                        break;
                    }
                }
                ncomp += 1;
            }
            work.truncate(work.len() - 2);
            if work.len() != 0 {
                let u = work[work.len() - 2] as usize;
                if low[v] < low[u] {
                    low.set(u, low[v]);
                }
            }
        }
    }
    return ncomp;
}

pub(package) const fn digest(p: &loader::Package) u64 {
    let s = &p.sched;
    let mut h = FNV_OFF;
    for i in 0..s.key.len() {
        h = mix(mix(mix(mix(h, s.key[i]), s.sig_hash[i]), s.comp[i]), s.state[i]);
    }
    for i in 0..s.pre_edges.len() {
        h = mix(h, s.pre_edges[i]);
    }
    for i in 0..s.fin_edges.len() {
        h = mix(h, s.fin_edges[i]);
    }
    return mix(mix(h, s.pre_edges.len() as u64), s.fin_edges.len() as u64);
}

pub(package) fn mod_cost(p: &mut loader::Package, m: usize, k: usize, ns: u64) {
    let want = 2 * p.modules.len();
    if p.icost_mod.len() < want {
        p.icost_mod.resize_default(want);
    }
    p.icost_mod.set(2 * m + k, p.icost_mod[2 * m + k] + ns);
}

fn makespan(n: usize, p: usize, cost: &Vector<u64>, dep_off: &Vector<u32>, deps: &Vector<u32>, task_ns: u64) u64 {
    let mut w = Width { max: 0, sum: 0, picks: 0 };
    return makespan_w(n, p, cost, dep_off, deps, task_ns, &mut w);
}

/// Ready-queue concurrency width statistics collected during simulated list scheduling (`makespan_w`).
pub(package) struct Width {
    pub(package) max: u64, // peak ready queue size across all scheduling picks
    pub(package) sum: u64, // sum of ready queue sizes across picks for mean parallelism
    pub(package) picks: u64, // number of scheduled jobs sampled
}

fn makespan_w(
    n: usize,
    p: usize,
    cost: &Vector<u64>,
    dep_off: &Vector<u32>,
    deps: &Vector<u32>,
    task_ns: u64,
    wd: &mut Width,
) u64 {
    assert(n < 1usize << 20, "the ready heap packs a job id into 20 bits");
    let mut redges = Vector::<u64>::with_capacity(deps.len());
    let mut pending = Vector::<u32>::with_capacity(n);
    for j in 0..n {
        pending.push(dep_off[j + 1] - dep_off[j]);
        for k in dep_off[j] as usize..dep_off[j + 1] as usize {
            redges.push(deps[k] as u64 << 32 | j as u64);
        }
    }
    let mut rev_off = Vector::<u32>::new();
    let mut rev = Vector::<u32>::new();
    csr(n, &redges, &mut rev_off, &mut rev);
    let mut heap = Vector::<u64>::new();
    for j in 0..n {
        if pending[j] == 0 {
            heap_push(&mut heap, j as u64);
        }
    }
    let mut free = Vector::<u64>::new();
    free.resize_default(p);
    let mut end: u64 = 0;
    for _ in 0..n {
        if heap.len() == 0 {
            break;
        }
        wd.max = wd.max.max(heap.len() as u64);
        wd.sum += heap.len() as u64;
        wd.picks += 1;
        let e = heap_pop(&mut heap);
        let j = (e & 0xFFFFFu64) as usize;
        let ready = e >> 20;
        let mut w: usize = 0;
        for x in 1..p {
            if free[x] < free[w] {
                w = x;
            }
        }
        let f = ready.max(free[w]) + cost[j] + task_ns;
        free.set(w, f);
        end = end.max(f);
        for k in rev_off[j] as usize..rev_off[j + 1] as usize {
            let d = rev[k] as usize;
            pending.set(d, pending[d] - 1);
            if pending[d] == 0 {
                heap_push(&mut heap, f << 20 | d as u64);
            }
        }
    }
    return end;
}

pub(package) fn heap_push(h: &mut Vector<u64>, v: u64) {
    h.push(v);
    let mut i = h.len() - 1;
    while i > 0 && h[(i - 1) / 2] > h[i] {
        let t = h[(i - 1) / 2];
        h.set((i - 1) / 2, h[i]);
        h.set(i, t);
        i = (i - 1) / 2;
    }
}

pub(package) fn heap_pop(h: &mut Vector<u64>) u64 {
    let top = h[0];
    let last = h[h.len() - 1];
    h.truncate(h.len() - 1);
    if h.len() == 0 {
        return top;
    }
    h.set(0, last);
    let mut i: usize = 0;
    for _ in 0..h.len() {
        let l = 2 * i + 1;
        let r = l + 1;
        let mut s = i;
        if l < h.len() && h[l] < h[s] {
            s = l;
        }
        if r < h.len() && h[r] < h[s] {
            s = r;
        }
        if s == i {
            break;
        }
        let t = h[s];
        h.set(s, h[i]);
        h.set(i, t);
        i = s;
    }
    return top;
}

const fn ms(ns: u64) f64 {
    return ns as f64 / 1000000.0;
}

pub(package) fn report(p: &mut loader::Package, task_ns: u64) {
    finalize(p);
    let s = &p.sched;
    let n = p.idx().items.len();
    let nm = p.modules.len();
    let mut icost = Vector::<u64>::new();
    icost.resize_default(n);
    let mut tc_sum: u64 = 0;
    let mut mcost = Vector::<u64>::new();
    mcost.resize_default(nm);
    let mut k: usize = 0;
    while k + 1 < p.icost_tc.len() {
        let key = p.icost_tc[k];
        let ns = p.icost_tc[k + 1];
        k += 2;
        let m = (key >> 32) as usize;
        tc_sum += ns;
        mcost.set(m, mcost[m] + ns);
        let it = p.item_of(m as ModuleId, (key & 0xFFFFFFFFu64) as NodeId);
        if it != loader::ITEM_NONE {
            icost.set(it as usize, icost[it as usize] + ns);
        }
    }
    let nc = s.ncomp as usize;
    let mut ccost = Vector::<u64>::new();
    ccost.resize_default(nc);
    let mut csize = Vector::<u32>::new();
    csize.resize_default(nc);
    for i in 0..n {
        let c = s.comp[i] as usize;
        ccost.set(c, ccost[c] + icost[i]);
        csize.set(c, csize[c] + 1);
    }
    let dep_off = &s.cdep_off;
    let deps = &s.cdep;
    let mut longest = Vector::<u64>::new();
    longest.resize_default(nc);
    let mut crit: u64 = 0;
    let mut biggest: usize = 0;
    for c in 0..nc {
        let mut best: u64 = 0;
        for k2 in dep_off[c] as usize..dep_off[c + 1] as usize {
            best = best.max(longest[deps[k2] as usize]);
        }
        longest.set(c, best + ccost[c]);
        crit = crit.max(longest[c]);
        if csize[c] > csize[biggest] {
            biggest = c;
        }
    }
    let mod_ns = module_schedule_ns(p, &mcost);
    let mut prelude_ns: u64 = 0;
    let mut maxm: usize = 0;
    for m in 0..nm {
        if p.modules.at(m).prelude {
            prelude_ns += mcost[m];
        }
        if mcost[m] > mcost[maxm] {
            maxm = m;
        }
    }
    let mut maxi: usize = 0;
    for i in 0..n {
        if icost[i] > icost[maxi] {
            maxi = i;
        }
    }
    eprint(
        "item-stats graph: {} items, {} precheck edges, {} final edges, {} components (largest {}), built in {} ms, finalized in {} + {} ms, {} KiB, digest {}\n",
        n,
        s.pre_edges.len(),
        s.fin_edges.len(),
        nc,
        csize[biggest],
        ms(s.build_ns),
        ms(s.final_ns),
        ms(s.hash_ns),
        s.retained() / 1024,
        digest(p),
    );
    eprint(
        "item-stats typecheck: serial {} ms, item critical path {} ms, module-level schedule {} ms; prelude group {} ms, largest module {} ms ({}), largest item {} ms ({} node {})\n",
        ms(tc_sum),
        ms(crit),
        ms(mod_ns),
        ms(prelude_ns),
        ms(mcost[maxm]),
        p.modules.at(maxm).path.as_str(),
        ms(icost[maxi]),
        p.modules.at(p.idx().items.at(maxi).module as usize).path.as_str(),
        p.idx().items.at(maxi).node,
    );
    eprint(
        "item-stats typecheck item schedule with {} ns per task ({} ms of task overhead over {} jobs):",
        task_ns,
        ms(task_ns * nc as u64),
        nc,
    );
    let ps: []usize = [1usize, 2, 4, 8, 14];
    for i in 0..ps.len() {
        let mut wd = Width { max: 0, sum: 0, picks: 0 };
        let mk = makespan_w(nc, ps[i], &ccost, dep_off, deps, task_ns, &mut wd);
        eprint(
            " p{}={} ms (ready width max {}, mean {})",
            ps[i],
            ms(mk),
            wd.max,
            wd.sum / if wd.picks == 0 {
                1u64
            } else {
                wd.picks
            },
        );
    }
    eprint("\n");
    frontier_line(p, "resolve (per item)", p.icost_rs.get_ref(), task_ns);
    let mut dn: usize = 0;
    let mut dx: usize = 0;
    let mut k3: usize = 0;
    while k3 + 1 < p.ctfe_edges.get_ref().len() {
        dn += 1;
        if p.ctfe_edges.get_ref()[k3] >> 32 != p.ctfe_edges.get_ref()[k3 + 1] >> 32 {
            dx += 1;
        }
        k3 += 2;
    }
    eprint("item-stats evaluation: {} bodies lowered from syntax during typecheck ({} cross-module)\n", dn, dx);
    frontier_line(p, "lowering (per body)", &p.icost_lw, task_ns);
    frontier_line(p, "borrowck (per body)", &p.icost_bc, task_ns);
    let mut seed = Vector::<u64>::new();
    let mut panics = Vector::<u64>::new();
    for m in 0..nm {
        if 2 * m + 1 < p.icost_mod.len() {
            seed.push(m as u64 << 32);
            seed.push(p.icost_mod[2 * m]);
            panics.push(m as u64 << 32);
            panics.push(p.icost_mod[2 * m + 1]);
        }
    }
    frontier_line(p, "panics (per module only)", &panics, task_ns);
    frontier_line(p, "emission seed (per module only)", &seed, task_ns);
}

fn frontier_line(p: &loader::Package, what: str, rec: &Vector<u64>, task_ns: u64) {
    let nm = p.modules.len();
    let mut per_mod = Vector::<u64>::new();
    per_mod.resize_default(nm);
    let mut units = Vector::<u64>::new();
    let mut sum: u64 = 0;
    let mut maxu: u64 = 0;
    let mut k: usize = 0;
    while k + 1 < rec.len() {
        let m = (rec[k] >> 32) as usize;
        let ns = rec[k + 1];
        k += 2;
        sum += ns;
        per_mod.set(m, per_mod[m] + ns);
        units.push(ns);
        maxu = maxu.max(ns);
    }
    let mut maxm: u64 = 0;
    let mut maxi: usize = 0;
    for m in 0..nm {
        if per_mod[m] > maxm {
            maxm = per_mod[m];
            maxi = m;
        }
    }
    let empty = Vector::<u32>::new();
    let mut off0 = Vector::<u32>::new();
    off0.resize_default(nm + 1);
    sort_longest_first(&mut per_mod);
    let by_mod = makespan(nm, 14, &per_mod, &off0, &empty, task_ns);
    let mut offu = Vector::<u32>::new();
    offu.resize_default(units.len() + 1);
    sort_longest_first(&mut units);
    let by_unit = makespan(units.len(), 14, &units, &offu, &empty, task_ns);
    eprint(
        "item-stats {}: {} units, serial {} ms, largest unit {} ms, largest module {} ms ({}); 14 workers by module {} ms, by unit {} ms\n",
        what,
        units.len(),
        ms(sum),
        ms(maxu),
        ms(maxm),
        p.modules.at(maxi).path.as_str(),
        ms(by_mod),
        ms(by_unit),
    );
}

const fn sort_longest_first(v: &mut Vector<u64>) {
    v.sort();
    v.reverse();
}

pub(package) fn import_levels(p: &loader::Package, lift: bool, lvl: &mut Vector<u32>) {
    let n = p.modules.len();
    let mut nscc: usize = 0;
    for i in 0..n {
        nscc = nscc.max(p.idx().scc_of[i] as usize + 1);
    }
    lvl.clear();
    lvl.resize_default(nscc);
    for _ in 0..nscc + 2 {
        let mut changed = false;
        for i in 0..n {
            let si = p.idx().scc_of[i] as usize;
            for e in p.idx().mod_imports[i] as usize..p.idx().mod_imports[i + 1] as usize {
                let sj = p.idx().scc_of[p.idx().imports[e] as usize] as usize;
                if sj != si && lvl[sj] + 1 > lvl[si] {
                    lvl.set(si, lvl[sj] + 1);
                    changed = true;
                }
            }
        }
        if lift {
            let mut plvl: u32 = 0;
            for i in 0..n {
                if p.modules.at(i).prelude {
                    plvl = plvl.max(lvl[p.idx().scc_of[i] as usize] + 1);
                }
            }
            for i in 0..n {
                let si = p.idx().scc_of[i] as usize;
                if !p.modules.at(i).prelude && lvl[si] < plvl {
                    lvl.set(si, plvl);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn module_schedule_ns(p: &loader::Package, mcost: &Vector<u64>) u64 {
    let n = p.modules.len();
    let mut lvl = Vector::<u32>::new();
    import_levels(p, true, &mut lvl);
    let nscc = lvl.len();
    let mut gcost = Vector::<u64>::new();
    gcost.resize_default(nscc + 1);
    let mut glvl = Vector::<u32>::new();
    glvl.resize_default(nscc + 1);
    for i in 0..n {
        if p.modules.at(i).prelude {
            gcost.set(nscc, gcost[nscc] + mcost[i]);
        } else {
            let si = p.idx().scc_of[i] as usize;
            gcost.set(si, gcost[si] + mcost[i]);
            glvl.set(si, lvl[si]);
        }
    }
    let mut maxlvl: u32 = 0;
    for c in 0..nscc + 1 {
        maxlvl = maxlvl.max(glvl[c]);
    }
    let mut total: u64 = 0;
    for l in 0..maxlvl + 1 {
        let mut worst: u64 = 0;
        for c in 0..nscc + 1 {
            if glvl[c] == l && gcost[c] > worst {
                worst = gcost[c];
            }
        }
        total += worst;
    }
    return total;
}

extend Reach {
    pub(package) const fn new() Reach {
        return Reach { seen: Vector::<u64>::new(), touched: Vector::<u32>::new(), low: 0, src: NONE };
    }

    pub(package) fn of_comp(self: &mut Self, p: &loader::Package, c: u32) {
        if self.src == c {
            return;
        }
        self.reset(p);
        self.mark(c as usize);
        self.low = c as usize + 1;
        self.src = c;
    }

    pub(package) fn of_module(self: &mut Self, p: &loader::Package, m: usize) {
        self.reset(p);
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            let c = p.sched.comp[it] as usize;
            self.mark(c);
            self.low = self.low.max(c + 1);
        }
    }

    pub(package) fn has(self: &mut Self, p: &loader::Package, c: usize) bool {
        if self.low > c + 1 {
            let top = self.low - 1 >> 6;
            let bot = c + 1 >> 6;
            for j in 0..top - bot + 1 {
                let k = top - j;
                let base = k * 64;
                let mut below = if self.low - base < 64 {
                    (1u64 << (self.low - base) as u64) - 1
                } else {
                    ~0u64
                };
                let above = if c >= base {
                    ~((2u64 << (c - base) as u64) - 1)
                } else {
                    ~0u64
                };
                for _ in 0..64 {
                    let bits = self.seen[k] & below & above;
                    if bits == 0 {
                        break;
                    }
                    let x = base + 63 - bits.leading_zeros();
                    let s = &p.sched;
                    for e in s.cdep_off[x] as usize..s.cdep_off[x + 1] as usize {
                        let d = s.cdep[e] as usize;
                        assert(d < x, "a dependency's component precedes its dependent's");
                        self.mark(d);
                    }
                    below = (1u64 << (x - base) as u64) - 1;
                }
            }
            self.low = c + 1;
        }
        return (self.seen[c >> 6] & 1u64 << (c & 63) as u64) != 0;
    }

    fn mark(self: &mut Self, c: usize) {
        let k = c >> 6;
        if self.seen[k] == 0 {
            self.touched.push(k as u32);
        }
        self.seen.set(k, self.seen[k] | 1u64 << (c & 63) as u64);
    }

    fn reset(self: &mut Self, p: &loader::Package) {
        for i in 0..self.touched.len() {
            self.seen.set(self.touched[i] as usize, 0);
        }
        self.touched.clear();
        self.seen.resize_default((p.sched.ncomp as usize + 63) / 64);
        self.low = 0;
        self.src = NONE;
    }
}
