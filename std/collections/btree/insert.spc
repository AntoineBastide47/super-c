// B-tree insertion, node splitting, and root growth implementation.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::collections::btree::model_rebalance as *;
import std::collections::btree::model_split as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

pub(module) fn room_work<K, V, A: Allocator>(w0: Work<K, V>, leaf: *mut Leaf<K, V>, idx: usize, key: K, value: V) Work<
    K,
    V
>
    requires w0.m.model_wf() && w0.m.nodes[0].off == 0 && forall i in 0..w0.m.nodes.len() {
        held_m::<K, V, A>(&w0.m, i)
    }
    requires 0 <= w0.ci && w0.ci < w0.m.nodes.len() && w0.m.nodes[w0.ci].ptr == leaf && w0.m.nodes[w0.ci].h == 0
    requires w0.m.nodes[w0.ci].len < CAPACITY as int && idx as int <= w0.m.nodes[w0.ci].len && raw_len(leaf) as int == w0.m.nodes[w0.ci].len
    requires w0.kv.len() == 1 && w0.kv[0] == (key, value)
    ensures |r| w0.m.ins_rel(&r.m, w0.ci, idx as int, w0.kv[0])
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) }
    ensures |r| gk_ins::<K, V>(r.m.gk, w0.m.gk, w0.m.nodes[w0.ci].off + idx as int, w0.kv[0])
    ensures |r| r.m.nodes[0].off == 0 && r.m.nodes[0].sz == w0.m.nodes[0].sz + 1 && r.m.gk.len() == w0.m.gk.len() + 1
    ensures |r| w0.m.same_shape(&r.m) && w0.m.same_ptrs_hs(&r.m)
    panics if false
{
    ghost let g = w0.ci;
    ghost let m0 = w0.m;
    m0.leaf_facts(g);
    ghost let p = m0.nodes[g].off + idx as int;
    ghost let n = m0.nodes.len();
    ghost let mut m1 = m0;
    ghost m1.nodes = m0.nodes_ins(g, idx as int, w0.kv[0], p, n);
    ghost m1.gk = m0.gk.take(p).push(w0.kv[0]).concat(m0.gk.skip(p));
    let mut w = w0;
    ghost w.m = m1;
    ghost w.ex = g;
    ghost w.exat = idx as int;
    ghost w.ex2 = -1;
    ghost w.exat2 = 0;
    ghost w.slo = 0;
    assert m0.nodes[g].off >= 0 && m0.nodes[g].off + m0.nodes[g].sz <= m0.gk.len() && m0.nodes[g].sz == m0.nodes[g].len by {};
    m0.ins_fold(&m1, g, idx as int, w0.kv[0]);
    m0.ins_unfold(&m1, g, idx as int, w0.kv[0]);
    m0.same_shape_ptrs_pars(&m1);
    m0.same_shape_at(&m1, g);
    m0.ins_get(&m1, g, idx as int, w0.kv[0], g);
    m0.ins_wf(&m1, g, idx as int, w0.kv[0]);
    pend_of::<K, V, A>(&m0, &w.m, g, idx as int, w0.kv[0]);
    m0.ins_others(&w.m, g, idx as int, w0.kv[0]);
    map_work::<K, V, A>(&m0, w, g);
    assert pend_ok::<K, V, A>(&w) by {};
    ins_get::<(K, V)>(m0.nodes[g].keys, idx as int, w0.kv[0]);
    fit_at_leaf::<K, V, A>(w, leaf, idx, key, value);
    work_map::<K, V, A>(&m1);
    gk_ins_intro::<K, V>(m1.gk, m0.gk, p, w0.kv[0]);
    return w;
}

pub(module) fn root_leaf<K, V, A: Allocator>(alloc: &mut A, key: K, value: V) Edge<K, V, A>
    ensures |r| (r.bits & 1) == 1 && r.bits != 1 && nheld::<K, V, A>(node_at::<K, V>(r.bits), 0)
    ensures |r| raw_len(node_at::<K, V>(r.bits)) == 1 && raw_parent(node_at::<K, V>(r.bits)) == null
    ensures |r| raw_pidx(node_at::<K, V>(r.bits)) == 0 && raw_gi(node_at::<K, V>(r.bits)) == 0
    ensures |r| node_kvs::<K, V>(node_at::<K, V>(r.bits)) == Seq::<(K, V)>::empty().push((key, value))
    panics if false
{
    let e = new_leaf::<K, V, A>(alloc);
    let root = edge_node::<K, V>(e.bits);
    ghost unsafe (*root).gi = 0;
    pairs_nil::<K, V>(slot_keys::<K, V>(root).take(0), slot_vals::<K, V>(root).take(0));
    ghost let k0 = node_kvs::<K, V>(root);
    assert k0.len() == 0 by {};
    root.insert_fit::<A>(0, key, value);
    assert node_kvs::<K, V>(root) == Seq::<(K, V)>::empty().push((key, value)) by {
        insert_empty::<(K, V)>(k0, (key, value));
    };
    return e;
}

lemma up_node_w<K, V, A: Allocator>(w: Work<K, V>, q: int)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && 0 < q && q < w.m.nodes.len()
    ensures 0 <= w.m.nodes[q].par && w.m.nodes[q].par < w.m.nodes.len() && w.m.nodes[w.m.nodes[q].par].h == w.m.nodes[q].h + 1
    ensures raw_parent(w.m.nodes[q].ptr) == w.m.nodes[w.m.nodes[q].par].ptr
    ensures raw_gi(w.m.nodes[w.m.nodes[q].par].ptr) == w.m.nodes[q].par && raw_len(w.m.nodes[w.m.nodes[q].par].ptr) as int == w.m.nodes[w.m.nodes[q].par].len
    ensures w.m.nodes[w.m.nodes[q].par].len <= CAPACITY as int && w.m.nodes[w.m.nodes[q].par].h <= w.m.nodes[0].h
    ensures forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
{
    w.m.wf_at(q);
    assert w.m.up_ok(q) by {};
    ghost let p = w.m.nodes[q].par;
    assert held_m::<K, V, A>(&w.m, p) by {};
    assert held_m::<K, V, A>(&w.m, q) by {};
    w.m.wf_at(p);
}

fn full_path_w<K, V, A: Allocator>(w: Work<K, V>, height: usize, leaf: *mut Leaf<K, V>, pa: Path) (
    usize,
    *mut Leaf<K, V>,
    Path
)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && w.m.nodes[0].h == height as int
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == leaf && w.m.nodes[w.ci].h == 0 && w.m.nodes[w.ci].len == CAPACITY as int
    ensures |r| forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    ensures |r| r.2.p.len() == r.0 as int + 1 && r.2.p[0] == w.ci && r.0 <= height
    ensures |r| forall k in 0..r.0 as int + 1 { w.m.path_at(r.2.p, k) }
    ensures |r| 0 <= r.2.p[r.0 as int] && r.2.p[r.0 as int] < w.m.nodes.len()
    ensures |r| r.0 == height ==> r.2.p[r.0 as int] == 0
    ensures |r| r.0 < height ==> 0 <= w.m.nodes[r.2.p[r.0 as int]].par && w.m.nodes[r.2.p[r.0 as int]].par < w.m.nodes.len()
    ensures |r| r.0 < height ==> r.1 == w.m.nodes[w.m.nodes[r.2.p[r.0 as int]].par].ptr && w.m.nodes[w.m.nodes[r.2.p[r.0 as int]].par].len < CAPACITY as int
    ensures |r| r.0 < height ==> w.m.nodes[w.m.nodes[r.2.p[r.0 as int]].par].h == r.0 as int + 1
    panics if false
{
    ghost let g = w.ci;
    assert held_m::<K, V, A>(&w.m, g) by {};
    let mut pt = pa;
    ghost pt.p = Seq::<int>::empty().push(g);
    let mut d: usize = 0;
    let mut n = leaf;
    loop
        invariant pt.p.len() == d as int + 1 && pt.p[d as int] == raw_gi(n) && pt.p[0] == g && d <= height
        invariant 0 <= pt.p[d as int] && pt.p[d as int] < w.m.nodes.len() && n == w.m.nodes[pt.p[d as int]].ptr
        invariant forall k in 0..d as int + 1 { w.m.path_at(pt.p, k) }
        invariant forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
        decreases height as int - d as int
    {
        ghost let q = pt.p[d as int];
        assert w.m.path_at(pt.p, d as int) by {};
        w.m.wf_at(q);
        if d == height {
            top_root::<K, V>(&w.m, q);
            assert pt.p[d as int] == 0 && pt.p.len() == d as int + 1 && pt.p[0] == g by {};
            return (d, null, pt);
        }
        assert q != 0 by {};
        up_node_w::<K, V, A>(w, q);
        let p = n.parent();
        if p.len() < CAPACITY {
            assert pt.p.len() == d as int + 1 && pt.p[0] == g by {};
            assert p == w.m.nodes[w.m.nodes[q].par].ptr && w.m.nodes[w.m.nodes[q].par].len < CAPACITY as int && w.m.nodes[w.m.nodes[q].par].h == d as int + 1 by {};
            return (d, p, pt);
        }
        ghost let pn = w.m.nodes[q].par;
        assert raw_gi(p) == pn && w.m.nodes[pn].len == CAPACITY as int && w.m.nodes[pn].h == d as int + 1 by {};
        w.m.path_ext(pt.p, d as int, pn);
        ghost pt.p = pt.p.push(pn);
        d += 1;
        n = p;
    }
}

spec fn pre_kept<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>) bool {
    return m0.nodes.len() <= m1.nodes.len() && forall x in 1..m0.nodes.len() {
        m1.nodes[x].ptr == m0.nodes[x].ptr && m1.nodes[x].h == m0.nodes[x].h && m1.nodes[x].off == m0.nodes[x].off
    };
}

lemma pre_trans<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires pre_kept::<K, V>(m0, m1) && pre_kept::<K, V>(m1, m2)
    ensures pre_kept::<K, V>(m0, m2)
{}

lemma pre_split<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb)
    ensures pre_kept::<K, V>(m0, m1)
{
    m0.split_unfold(m1, c, s, rp, rb);
    let n = m0.nodes.len();
    let mut x: int = 1;
    while x < n
        invariant 1 <= x && (x <= n || n == 0)
        invariant forall q in 1..x {
            m1.nodes[q].ptr == m0.nodes[q].ptr && m1.nodes[q].h == m0.nodes[q].h && m1.nodes[q].off == m0.nodes[q].off
        }
        decreases n - x
    {
        m0.split_get(m1, c, s, rp, rb, x);
        x += 1;
    }
}

lemma pre_root<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires m0.root_rel(m1, rp, rb)
    ensures pre_kept::<K, V>(m0, m1)
{
    m0.root_unfold(m1, rp, rb);
    let n = m0.nodes.len();
    let mut x: int = 1;
    while x < n
        invariant 1 <= x && x <= n
        invariant forall q in 1..x {
            m1.nodes[q].ptr == m0.nodes[q].ptr && m1.nodes[q].h == m0.nodes[q].h && m1.nodes[q].off == m0.nodes[q].off
        }
        decreases n - x
    {
        m0.root_at_other(m1, rp, rb, x);
        x += 1;
    }
}

pub(module) spec fn kept_ix(c: int, n: int) int {
    return if c == 0 {
        n
    } else {
        c
    };
}

pub(module) spec fn leaf_kept<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int) bool {
    let x = kept_ix(c, m0.nodes.len());
    return 0 <= c && c < m0.nodes.len() && 0 <= x && x < m1.nodes.len() && m1.nodes[x].ptr == m0.nodes[c].ptr && m1.nodes[x].h == m0.nodes[c].h && m1.nodes[x].off == m0.nodes[c].off;
}

lemma leaf_kept_in<K, V>(m0: &Model<(K, V), K, V>, w: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int)
    requires 0 <= g && g < m0.nodes.len()
    requires m0.same_ptrs_hs(w) && w.nodes[g].off == m0.nodes[g].off && pre_kept::<K, V>(w, m1)
    requires g != 0 || w.nodes.len() < m1.nodes.len() && m1.nodes[w.nodes.len()].ptr == w.nodes[0].ptr && m1.nodes[w.nodes.len()].h == w.nodes[0].h && m1.nodes[w.nodes.len()].off == w.nodes[0].off
    ensures leaf_kept::<K, V>(m0, m1, g)
{
    m0.same_ptrs_hs_at(w, g);
}

// Ghost state for in-place split/insertion paths tracking up to two temporarily unlinked nodes
// (`ex`, `ex2`) and the active target node (`ci`) while maintaining `Model` invariants.
pub(module) struct Work<K, V> {
    pub(module) ghost m: Model<(K, V), K, V>,
    pub(module) ghost ex: int,
    pub(module) ghost exat: int,
    pub(module) ghost ex2: int,
    pub(module) ghost exat2: int,
    pub(module) ghost ci: int,
    pub(module) ghost slo: int,
    pub(module) ghost kv: Seq<(K, V)>,
}

pub(module) spec fn mem_ok<K, V, A: Allocator>(w: &Work<K, V>, i: int) bool {
    return mem_held::<K, V, A>(&w.m, i) && (i == w.ex || i == w.ex2 || mem_body::<K, V, A>(&w.m, i));
}

pub(module) spec fn pend_ok<K, V, A: Allocator>(w: &Work<K, V>) bool {
    return (w.ex < 0 || pend_body::<K, V, A>(&w.m, w.ex, w.exat)) && (w.ex2 < 0 || pend_body::<K, V, A>(
        &w.m,
        w.ex2,
        w.exat2,
    ));
}

spec fn up_stale<K, V>(w: &Work<K, V>, i: int) bool {
    return w.ex2 >= 0 && 0 <= i && i < w.m.nodes.len() && i < w.m.nodes.len() && w.m.nodes[i].par == w.ex2 && w.exat2 + 1 <= w.m.nodes[i].pidx;
}

pub(module) spec fn ex_stale<K, V>(w: &Work<K, V>, i: int) bool {
    return w.ex >= 0 && w.ex < w.m.nodes.len() && 0 <= i && i < w.m.nodes.len() && i < w.m.nodes.len() && w.m.nodes[i].par == w.ex && w.exat + 1 <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < w.m.nodes[w.ex].len + 1;
}

pub(module) spec fn kid_at<K, V>(m: &Model<(K, V), K, V>, ci: int, j: int) bool {
    if ci < 0 || ci >= m.nodes.len() || j < 0 || j >= m.nodes[ci].ch.len() || j >= m.nodes[ci].edge.len() {
        return false;
    }
    let x = m.nodes[ci].ch[j];
    return 0 <= x && x < m.nodes.len() && m.nodes[x].ptr == node_at::<K, V>(m.nodes[ci].edge[j]) && m.nodes[x].par == ci && m.nodes[x].pidx == j && m.nodes[x].h == m.nodes[ci].h - 1;
}

pub(module) lemma kid_in<K, V>(m: &Model<(K, V), K, V>, y: int, e: int)
    requires m.model_wf() && 0 <= y && y < m.nodes.len() && m.nodes[y].h > 0 && 0 <= e && e <= m.nodes[y].len
    ensures 0 <= m.nodes[y].ch[e] && m.nodes[y].ch[e] < m.nodes.len()
{
    assert m.model_ok(y) by {};
    m.link_of(y, e);
}

pub(module) lemma kids_range<K, V>(m: &Model<(K, V), K, V>, ci: int, lo: int, hi: int)
    requires m.model_wf() && 0 <= ci && ci < m.nodes.len() && m.nodes[ci].h > 0 && 0 <= lo && lo <= hi && hi <= m.nodes[ci].len + 1
    ensures forall j in lo..hi { kid_at::<K, V>(m, ci, j) }
{
    assert m.model_ok(ci) by {};
    let mut j = lo;
    while j < hi
        invariant lo <= j && j <= hi && forall q in lo..j { kid_at::<K, V>(m, ci, q) }
        decreases hi - j
    {
        m.link_of(ci, j);
        assert kid_at::<K, V>(m, ci, j) by {};
        j += 1;
    }
}

pub(module) lemma kids_one<K, V>(m: &Model<(K, V), K, V>, ci: int)
    requires m.model_wf() && 0 <= ci
    ensures forall i in 0..m.nodes.len() {
        m.nodes[i].par != ci || m.nodes[i].pidx < 0 || m.nodes[i].pidx >= m.nodes[ci].ch.len() || m.nodes[ci].ch[m.nodes[i].pidx] == i
    }
{
    assert forall i in 0..m.nodes.len() { m.up_ok(i) } by {};
    kids_unique::<K, V>(m, ci);
}

pub(module) lemma kid_unique<K, V>(m: &Model<(K, V), K, V>, ci: int, j: int)
    requires kid_at::<K, V>(m, ci, j)
    requires forall i in 0..m.nodes.len() {
        m.nodes[i].par != ci || m.nodes[i].pidx < 0 || m.nodes[i].pidx >= m.nodes[ci].ch.len() || m.nodes[ci].ch[m.nodes[i].pidx] == i
    }
    ensures forall i in 0..m.nodes.len() { m.nodes[i].par != ci || m.nodes[i].pidx != j || i == m.nodes[ci].ch[j] }
{}

pub(module) lemma relink_pre<K, V, A: Allocator>(m: &Model<(K, V), K, V>, child: *mut Leaf<K, V>)
    requires 0 <= raw_gi(child) && raw_gi(child) < m.nodes.len() && child == m.nodes[raw_gi(child)].ptr
    requires mem_held::<K, V, A>(m, raw_gi(child)) && mem_body::<K, V, A>(m, raw_gi(child))
    ensures m.nodes[raw_gi(child)].h >= 0 && nheld::<K, V, A>(child, m.nodes[raw_gi(child)].h)
    ensures raw_len(child) as int == m.nodes[raw_gi(child)].len && m.nodes[raw_gi(child)].len <= CAPACITY as int
    ensures node_kvs::<K, V>(child) == m.nodes[raw_gi(child)].keys
    ensures m.nodes[raw_gi(child)].h == 0 || m.nodes[raw_gi(child)].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(child),
        m.nodes[raw_gi(child)].edge.len(),
    ) == m.nodes[raw_gi(child)].edge
{
    let x = raw_gi(child);
    fits_def::<K, V, A>(
        child,
        m.nodes[x].h,
        m.nodes[x].len,
        m.nodes[x].keys,
        raw_parent(child),
        raw_pidx(child) as int,
        m.nodes[x].edge,
    );
}

pub(module) lemma relink_post<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    child: *mut Leaf<K, V>,
    c: *mut Leaf<K, V>,
    j: usize,
)
    requires 0 <= raw_gi(child) && raw_gi(child) < m.nodes.len() && child == m.nodes[raw_gi(child)].ptr
    requires 0 <= m.nodes[raw_gi(child)].par && m.nodes[raw_gi(child)].par < m.nodes.len()
    requires m.nodes[m.nodes[raw_gi(child)].par].ptr == c && m.nodes[raw_gi(child)].pidx == j as int
    requires raw_parent(child) == c && raw_pidx(child) as usize == j
    requires m.nodes[raw_gi(child)].h >= 0 && nheld::<K, V, A>(child, m.nodes[raw_gi(child)].h)
    requires raw_len(child) as int == m.nodes[raw_gi(child)].len && m.nodes[raw_gi(child)].len <= CAPACITY as int
    requires node_kvs::<K, V>(child) == m.nodes[raw_gi(child)].keys
    requires m.nodes[raw_gi(child)].h == 0 || m.nodes[raw_gi(child)].edge.len() <= CAPACITY as int + 1 && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(child), m.nodes[raw_gi(child)].edge.len()) == m.nodes[raw_gi(child)].edge
    ensures mem_held::<K, V, A>(m, raw_gi(child)) && mem_body::<K, V, A>(m, raw_gi(child)) && mem_link::<K, V>(
        m,
        raw_gi(child),
    )
{
    let x = raw_gi(child);
    fits_def::<K, V, A>(
        child,
        m.nodes[x].h,
        m.nodes[x].len,
        m.nodes[x].keys,
        raw_parent(child),
        raw_pidx(child) as int,
        m.nodes[x].edge,
    );
}

fn adopt_kids<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, lo: usize, hi: usize)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires lo <= hi && hi as int <= w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].len <= CAPACITY as int
    requires w.ex < 0 || w.ex >= w.m.nodes.len() || w.m.nodes[w.ex].h != w.m.nodes[w.ci].h - 1
    requires w.ex2 < 0 || w.ex2 >= w.m.nodes.len() || w.m.nodes[w.ex2].h != w.m.nodes[w.ci].h - 1
    requires w.ci != w.ex && w.ci != w.ex2
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || ex_stale::<K, V>(&w, i) || w.m.nodes[i].par == w.ci && lo as int <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < hi as int
    }
    requires forall j in lo as int..hi as int { kid_at::<K, V>(&w.m, w.ci, j) }
    requires forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].par != w.ci || w.m.nodes[i].pidx < 0 || w.m.nodes[i].pidx >= w.m.nodes[w.ci].ch.len() || w.m.nodes[w.ci].ch[w.m.nodes[i].pidx] == i
    }
    ensures pend_ok::<K, V, A>(&w)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || ex_stale::<K, V>(&w, i)
    }
    panics if false
{
    let mut j = lo;
    while j < hi
        invariant lo <= j && j <= hi
        invariant pend_ok::<K, V, A>(&w)
        invariant forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
        invariant forall i in 0..w.m.nodes.len() {
            mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || ex_stale::<K, V>(&w, i) || w.m.nodes[i].par == w.ci && j as int <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < hi as int
        }
    {
        assert kid_at::<K, V>(&w.m, w.ci, j as int) by {};
        ghost let x = w.m.nodes[w.ci].ch[j as int];

        assert mem_ok::<K, V, A>(&w, w.ci) && mem_held::<K, V, A>(&w.m, w.ci) && mem_body::<K, V, A>(&w.m, w.ci) by {};
        fits_def::<K, V, A>(
            c,
            w.m.nodes[w.ci].h,
            w.m.nodes[w.ci].len,
            w.m.nodes[w.ci].keys,
            raw_parent(c),
            raw_pidx(c) as int,
            w.m.nodes[w.ci].edge,
        );
        bits_at::<K, V>(slot_edges::<K, V>(c), w.m.nodes[w.ci].edge.len());
        let e = unsafe (*(c as *mut Internal<K, V, A>)).edges[j].bits;
        assert e == w.m.nodes[w.ci].edge[j as int] by {};
        let child = edge_node::<K, V>(e);
        assert child == w.m.nodes[x].ptr && mem_held::<K, V, A>(&w.m, x) && x != w.ex && x != w.ex2 by {};
        kid_unique::<K, V>(&w.m, w.ci, j as int);
        assert forall i in 0..w.m.nodes.len() { i == x || w.m.nodes[i].ptr != child } by {};
        assert pend_ok::<K, V, A>(&w) && mem_ok::<K, V, A>(&w, x) && mem_body::<K, V, A>(&w.m, x) by {};
        relink_pre::<K, V, A>(&w.m, child);
        child.set_parent(c, j);
        relink_post::<K, V, A>(&w.m, child, c, j);
        assert mem_ok::<K, V, A>(&w, x) && pend_ok::<K, V, A>(&w) by {};
        j += 1;
    }
}

lemma edges_low<K, V>(o: Seq<Edge<K, V, Global>>, r: Seq<Edge<K, V, Global>>, i: int, l: int, x: Edge<K, V, Global>)
    requires 0 <= i && i <= l && l + 2 <= o.len() && r == moved(o, i + 2, o, i + 1, l - i).update(i + 1, x)
    ensures r.len() == o.len() && forall q in 0..i + 1 { r[q] == o[q] }
{
    moved_below::<Edge<K, V, Global>>(o, moved(o, i + 2, o, i + 1, l - i), i + 1, l + 1);
}

lemma edges_high<K, V>(o: Seq<Edge<K, V, Global>>, r: Seq<Edge<K, V, Global>>, i: int, l: int, x: Edge<K, V, Global>)
    requires 0 <= i && i <= l && l + 2 <= o.len() && r == moved(o, i + 2, o, i + 1, l - i).update(i + 1, x)
    ensures r[i + 1] == x && forall q in i + 2..l + 2 { r[q] == o[q - 1] }
{
    moved_up::<Edge<K, V, Global>>(o, moved(o, i + 2, o, i + 1, l - i), i + 1, l + 1);
}

lemma edges_in<K, V>(
    o: Seq<Edge<K, V, Global>>,
    r: Seq<Edge<K, V, Global>>,
    es: Seq<usize>,
    i: int,
    l: int,
    x: Edge<K, V, Global>,
)
    requires 0 <= i && i <= l && l + 2 <= o.len() && es.len() == l + 2 && x.bits == es[i + 1]
    requires bits_of::<K, V>(o, l + 1) == del::<usize>(es, i + 1)
    requires r == moved(o, i + 2, o, i + 1, l - i).update(i + 1, x)
    ensures r.len() == o.len() && bits_of::<K, V>(r, es.len()) == es
{
    del_at::<usize>(es, i + 1);
    bits_eq_at::<K, V>(o, l + 1, del::<usize>(es, i + 1));
    edges_low::<K, V>(o, r, i, l, x);
    edges_high::<K, V>(o, r, i, l, x);
    del_at::<usize>(es, i + 1);

    assert forall q in 0..i + 1 {
        r[q].bits == o[q].bits && o[q].bits == del::<usize>(es, i + 1)[q] && del::<usize>(es, i + 1)[q] == es[q]
    } by {};

    assert forall q in i + 2..l + 2 {
        r[q].bits == o[q - 1].bits && o[q - 1].bits == del::<usize>(es, i + 1)[q - 1] && del::<usize>(es, i + 1)[q - 1] == es[q]
    } by {};
    bits_ext::<K, V>(r, es.len(), es);
}

spec fn pend_body<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int, at: int) bool {
    if i < 0 || i >= m.nodes.len() {
        return false;
    }
    if at < 0 || at >= m.nodes[i].keys.len() || m.nodes[i].h != 0 && at + 1 >= m.nodes[i].edge.len() {
        return false;
    }
    let n = m.nodes[i].ptr;
    return node_fits::<K, V, A>(
        n,
        m.nodes[i].h,
        m.nodes[i].len - 1,
        del::<(K, V)>(m.nodes[i].keys, at),
        raw_parent(n),
        raw_pidx(n) as int,
        if m.nodes[i].h == 0 {
            m.nodes[i].edge
        } else {
            del::<usize>(m.nodes[i].edge, at + 1)
        },
    );
}

fn fit_node<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    internal: bool,
    at: usize,
    key: K,
    value: V,
    e: Edge<K, V, A>,
    hi: usize,
)
    requires 0 <= w.ci && (!internal || w.slo <= at as int + 1)
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.ex == w.ci && w.ex2 != w.ci
    requires w.m.nodes[w.ci].h == 0 == !internal && w.m.nodes[w.ci].h >= 0
    requires raw_len(c) as usize < CAPACITY && at <= raw_len(c) as usize
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || internal && w.m.nodes[i].par == w.ci && w.slo <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < hi as int
    }
    ensures w.ex2 < 0 || pend_body::<K, V, A>(&w.m, w.ex2, w.exat2)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || internal && w.m.nodes[i].par == w.ci && w.slo <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < hi as int
    }
    ensures node_kvs::<K, V>(c) == old(node_kvs::<K, V>(c)).take(at as int).push((key, value)).concat(
        old(node_kvs::<K, V>(c)).skip(at as int),
    )
    ensures internal ==> slot_edges::<K, V>(c) == moved(
        old(slot_edges::<K, V>(c)),
        at as int + 2,
        old(slot_edges::<K, V>(c)),
        at as int + 1,
        old(raw_len(c)) as int - at as int,
    ).update(at as int + 1, Edge::<K, V, Global> { bits: old(e.bits) })
    ensures raw_len(c) == old(raw_len(c)) + 1
    ensures raw_parent(c) == old(raw_parent(c)) && raw_pidx(c) == old(raw_pidx(c)) && raw_gi(c) == old(raw_gi(c))
    panics if false
{
    assert mem_ok::<K, V, A>(&w, w.ci) && mem_held::<K, V, A>(&w.m, w.ci) by {};
    assert forall i in 0..w.m.nodes.len() { i == w.ci || w.m.nodes[i].ptr != c } by {};
    assert pend_ok::<K, V, A>(&w) by {};
    if internal {
        c.insert_fit_edge::<A>(at, key, value, e);
    } else {
        c.insert_fit::<A>(at, key, value);
    }

    assert mem_held::<K, V, A>(&w.m, w.ci) && mem_link::<K, V>(&w.m, w.ci) == old(mem_link::<K, V>(&w.m, w.ci)) by {};
}

lemma pend_inner<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int, at: int)
    requires 0 <= g && g < m.nodes.len() && pend_body::<K, V, A>(m, g, at)
    requires m.nodes[g].h > 0 && 0 <= at && at < m.nodes[g].len && m.nodes[g].keys.len() == m.nodes[g].len && m.nodes[g].edge.len() == m.nodes[g].len + 1
    ensures raw_len(m.nodes[g].ptr) as int == m.nodes[g].len - 1 && node_kvs::<K, V>(m.nodes[g].ptr) == del::<(K, V)>(
        m.nodes[g].keys,
        at,
    )
    ensures bits_of::<K, V>(slot_edges::<K, V>(m.nodes[g].ptr), m.nodes[g].len) == del::<usize>(m.nodes[g].edge, at + 1)
{
    let n = m.nodes[g].ptr;
    del_at::<usize>(m.nodes[g].edge, at + 1);
    fits_def::<K, V, A>(
        n,
        m.nodes[g].h,
        m.nodes[g].len - 1,
        del::<(K, V)>(m.nodes[g].keys, at),
        raw_parent(n),
        raw_pidx(n) as int,
        del::<usize>(m.nodes[g].edge, at + 1),
    );
}

lemma all_ok<K, V, A: Allocator>(w: Work<K, V>, w2: Work<K, V>, g: int)
    requires w.ex == g && w.ex2 < 0 && mem_body::<K, V, A>(&w.m, g)
    requires w2.m == w.m && w2.ex == -1 && w2.ex2 == -1
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures pend_ok::<K, V, A>(&w2) && forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) }
{
    assert forall i in 0..w.m.nodes.len() {
        mem_ok::<K, V, A>(&w, i) && mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i)
    } by {};
}

lemma all_body<K, V, A: Allocator>(w: Work<K, V>, g: int)
    requires w.ex == g && w.ex2 < 0 && mem_body::<K, V, A>(&w.m, g)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
{}

fn refit_leaf<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, at: usize, key: K, value: V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.m.nodes[w.ci].len <= CAPACITY as int && at as int < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].keys[at as int] == (key, value)
    requires w.ex == w.ci && w.exat == at as int && w.ex2 != w.ci && pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) }
    ensures w.ex2 < 0 || pend_body::<K, V, A>(&w.m, w.ex2, w.exat2)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures mem_body::<K, V, A>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) }
    panics if false
{
    ghost let g = w.ci;
    ghost let ks = w.m.nodes[g].keys;
    ghost let es = w.m.nodes[g].edge;
    assert mem_held::<K, V, A>(&w.m, g) && pend_body::<K, V, A>(&w.m, g, at as int) by {};
    fits_def::<K, V, A>(
        c,
        w.m.nodes[g].h,
        w.m.nodes[g].len - 1,
        del::<(K, V)>(ks, at as int),
        raw_parent(c),
        raw_pidx(c) as int,
        es,
    );
    let n = c.len();
    assert n as int == w.m.nodes[g].len - 1 && node_kvs::<K, V>(c) == del::<(K, V)>(ks, at as int) by {};
    undel_kv::<K, V>(ks, at as int, key, value);
    fit_node::<K, V, A>(w, c, false, at, key, value, Edge::<K, V, A> { bits: 0 }, n + 2);
    assert mem_ok::<K, V, A>(&w, g) && mem_held::<K, V, A>(&w.m, g) by {};
    body_of::<K, V, A>(&w.m, g);
}

fn fit_at_leaf<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, at: usize, key: K, value: V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.m.nodes[w.ci].len <= CAPACITY as int && at as int < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].keys[at as int] == (key, value)
    requires w.ex == w.ci && w.exat == at as int && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) }
    panics if false
{
    refit_leaf::<K, V, A>(w, c, at, key, value);
    all_body::<K, V, A>(w, w.ci);
}

fn refit_inner<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, at: usize, key: K, value: V, e: Edge<K, V, A>) usize
    requires 0 <= w.ci && w.slo <= at as int + 1
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires w.m.nodes[w.ci].len <= CAPACITY as int && at as int < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].keys[at as int] == (key, value)
    requires w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].edge[at as int + 1] == e.bits
    requires w.ex == w.ci && w.exat == at as int && w.ex2 != w.ci && pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || w.m.nodes[i].par == w.ci && w.slo <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < w.m.nodes[w.ci].len + 1
    }
    ensures |r| r as int == w.m.nodes[w.ci].len - 1
    ensures w.ex2 < 0 || pend_body::<K, V, A>(&w.m, w.ex2, w.exat2)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures mem_body::<K, V, A>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || w.m.nodes[i].par == w.ci && w.slo <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < w.m.nodes[w.ci].len + 1
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let ks = w.m.nodes[g].keys;
    ghost let es = w.m.nodes[g].edge;
    assert mem_held::<K, V, A>(&w.m, g) && pend_body::<K, V, A>(&w.m, g, at as int) by {};
    pend_inner::<K, V, A>(&w.m, g, at as int);
    let n = c.len();
    ghost let o = slot_edges::<K, V>(c);
    undel_kv::<K, V>(ks, at as int, key, value);
    fit_node::<K, V, A>(w, c, true, at, key, value, e, n + 2);
    edges_in::<K, V>(o, slot_edges::<K, V>(c), es, at as int, n as int, Edge::<K, V, Global> { bits: e.bits });
    assert mem_ok::<K, V, A>(&w, g) && mem_held::<K, V, A>(&w.m, g) by {};
    body_of::<K, V, A>(&w.m, g);
    return n;
}

fn fit_at_inner<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, at: usize, key: K, value: V, e: Edge<K, V, A>)
    requires 0 <= w.ci && w.slo == at as int + 1
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires w.m.nodes[w.ci].len <= CAPACITY as int && at as int < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].keys[at as int] == (key, value)
    requires w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].edge[at as int + 1] == e.bits
    requires w.ex == w.ci && w.exat == at as int && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) || w.m.nodes[i].par == w.ci && w.slo <= w.m.nodes[i].pidx && w.m.nodes[i].pidx < w.m.nodes[w.ci].len + 1
    }
    requires forall j in at as int + 1..w.m.nodes[w.ci].len + 1 { kid_at::<K, V>(&w.m, w.ci, j) }
    requires forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].par != w.ci || w.m.nodes[i].pidx < 0 || w.m.nodes[i].pidx >= w.m.nodes[w.ci].ch.len() || w.m.nodes[w.ci].ch[w.m.nodes[i].pidx] == i
    }
    ensures forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || up_stale::<K, V>(&w, i) }
    panics if false
{
    ghost let g = w.ci;
    let n = refit_inner::<K, V, A>(w, c, at, key, value, e);
    let mut w2 = w;
    ghost w2.ex = -1;
    all_ok::<K, V, A>(w, w2, g);
    adopt_kids::<K, V, A>(w2, c, at + 1, n + 2);

    assert forall i in 0..w.m.nodes.len() {
        mem_ok::<K, V, A>(&w2, i) && mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i)
    } by {};
}

lemma bodies_kept<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    w2: Work<K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(&w2.m, c, s, rp, rb) && w2.ex2 == m0.nodes[c].par
    requires forall i in 0..m0.nodes.len() { i == c || mem_body::<K, V, A>(m0, i) }
    ensures forall i in 0..m0.nodes.len() { kept_ok::<K, V, A>(&w2, c, i) }
{
    m0.split_lens(&w2.m, c, s, rp, rb);
    let n = m0.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { kept_ok::<K, V, A>(&w2, c, q) }
        decreases n - i
    {
        if i != c && i != m0.nodes[c].par {
            assert mem_body::<K, V, A>(m0, i) by {};
            m0.split_at_other(&w2.m, c, s, rp, rb, i);
            assert mem_body::<K, V, A>(&w2.m, i) by {};
        }
        assert kept_ok::<K, V, A>(&w2, c, i) by {};
        i = i + 1;
    }
}

lemma nodes_kept<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb)
    ensures m1.nodes.len() == m0.nodes.len() + 1 && m1.nodes[m0.nodes.len()].ptr == rp && m1.nodes[m0.nodes.len()].h == m0.nodes[c].h
    ensures forall k in 0..m0.nodes.len() { m1.nodes[k].ptr == m0.nodes[k].ptr && m1.nodes[k].h == m0.nodes[k].h }
{
    m0.split_unfold(m1, c, s, rp, rb);
    m0.split_at_n(m1, c, s, rp, rb);
    let n = m0.nodes.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n && forall q in 0..k {
            m1.nodes[q].ptr == m0.nodes[q].ptr && m1.nodes[q].h == m0.nodes[q].h
        }
        decreases n - k
    {
        m0.split_get(m1, c, s, rp, rb, k);
        k += 1;
    }
}

lemma split_lens_of<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb)
    ensures m1.nodes.len() == m0.nodes.len() + 1
{
    m0.split_unfold(m1, c, s, rp, rb);
}

lemma split_par<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb)
    ensures 0 <= m0.nodes[c].par && m0.nodes[c].par < m0.nodes.len() && m0.nodes[c].par != c && m0.nodes[m0.nodes[c].par].h == m0.nodes[c].h + 1
    ensures 0 <= c && c < m0.nodes.len() && m0.nodes[c].h >= 0
    ensures 0 <= m0.nodes[c].pidx && m0.nodes[c].pidx <= m0.nodes[m0.nodes[c].par].keys.len()
{
    m0.split_unfold(m1, c, s, rp, rb);
    m0.parent_of(c);
    assert m0.over_ok(c) by {};
}

lemma split_left<T>(k: Seq<T>, at: int, mid: int)
    requires 0 <= at && at <= mid && mid + 1 < k.len()
    ensures del::<T>(k, at).take(mid).take(at).push(k[at]).concat(del::<T>(k, at).take(mid).skip(at)) == k.take(mid + 1)
    ensures del::<T>(k, at)[mid] == k[mid + 1] && del::<T>(k, at).skip(mid + 1) == k.skip(mid + 2)
{}

lemma split_right<T>(k: Seq<T>, at: int, mid: int)
    requires 0 <= mid && mid < at && at < k.len()
    ensures del::<T>(k, at).take(mid) == k.take(mid) && del::<T>(k, at)[mid] == k[mid]
    ensures del::<T>(k, at).skip(mid + 1).take(at - mid - 1).push(k[at]).concat(
        del::<T>(k, at).skip(mid + 1).skip(at - mid - 1),
    ) == k.skip(mid + 1)
{}

fn split_node<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, pr: *mut Leaf<K, V>, mid: usize, internal: bool) (
    K,
    V
)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.ex == w.ci && w.ex2 < 0
    requires w.m.nodes[w.ci].h == 0 == !internal && w.m.nodes[w.ci].h >= 0
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires raw_len(c) as usize == CAPACITY && mid < CAPACITY
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || internal && ex_stale::<K, V>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || internal && ex_stale::<K, V>(&w, i) }
    ensures nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && raw_gi(pr) == w.m.nodes.len()
    ensures |r| (r.0, r.1) == old(node_kvs::<K, V>(c))[mid as int]
    ensures node_kvs::<K, V>(c) == old(node_kvs::<K, V>(c)).take(mid as int)
    ensures node_kvs::<K, V>(pr) == old(node_kvs::<K, V>(c)).skip(mid as int + 1)
    ensures raw_len(c) as usize == mid && raw_len(pr) as usize == CAPACITY - mid - 1
    ensures internal ==> slot_edges::<K, V>(c).take(mid as int + 1) == old(slot_edges::<K, V>(c)).take(mid as int + 1)
    ensures internal ==> slot_edges::<K, V>(pr).take(CAPACITY as int - mid as int) == old(slot_edges::<K, V>(c)).subrange(
        mid as int + 1,
        CAPACITY as int + 1,
    )
    ensures raw_parent(c) == old(raw_parent(c)) && raw_pidx(c) == old(raw_pidx(c)) && raw_gi(c) == old(raw_gi(c))
    panics if false
{
    assert mem_held::<K, V, A>(&w.m, w.ci) && forall i in 0..w.m.nodes.len() { i == w.ci || w.m.nodes[i].ptr != c } by {};
    ghost let e0 = slot_edges::<K, V>(c);
    ghost let pe0 = slot_edges::<K, V>(pr);
    kvs_def::<K, V>(c);
    ghost let k0 = node_keys::<K, V>(c);
    ghost let v0 = node_vals::<K, V>(c);
    ghost let kv0 = node_kvs::<K, V>(c);
    let r = c.split::<A>(pr, mid, internal);
    split_kvs::<K, V>(c, pr, k0, v0, kv0, mid as int);
    ghost unsafe (*pr).gi = w.m.nodes.len();
    moved_front::<Edge<K, V, Global>>(pe0, e0, mid as int + 1, CAPACITY as int - mid as int);
    assert !internal || slot_edges::<K, V>(pr) == moved(pe0, 0, e0, mid as int + 1, CAPACITY as int - mid as int) by {};

    assert !internal || slot_edges::<K, V>(pr).take(CAPACITY as int - mid as int) == e0.subrange(
        mid as int + 1,
        CAPACITY as int + 1,
    ) by {};
    return r;
}

lemma split_kvs<K, V>(c: *mut Leaf<K, V>, pr: *mut Leaf<K, V>, k0: Seq<K>, v0: Seq<V>, kv0: Seq<(K, V)>, mid: int)
    requires k0.len() == CAPACITY as int && v0.len() == CAPACITY as int && kv0 == pairs::<K, V>(k0, v0) && 0 <= mid && mid < CAPACITY as int
    requires node_keys::<K, V>(c) == k0.take(mid) && node_vals::<K, V>(c) == v0.take(mid)
    requires node_keys::<K, V>(pr) == k0.skip(mid + 1) && node_vals::<K, V>(pr) == v0.skip(mid + 1)
    ensures node_kvs::<K, V>(c) == kv0.take(mid) && node_kvs::<K, V>(pr) == kv0.skip(mid + 1)
    ensures kv0.len() == CAPACITY as int && kv0[mid] == (k0[mid], v0[mid])
{
    kvs_def::<K, V>(c);
    kvs_def::<K, V>(pr);
    pairs_at::<K, V>(k0, v0);
    pairs_take::<K, V>(k0, v0, mid);
    pairs_skip::<K, V>(k0, v0, mid + 1);
    pairs_parts::<K, V>(k0, v0, mid);
}

lemma link_split_in_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    j: int,
    i: int,
)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h > 0 && 0 <= i && i < m0.nodes.len()
    requires mem_link::<K, V>(m0, i) || m0.nodes[i].par == c && j + 1 <= m0.nodes[i].pidx
    ensures mem_link::<K, V>(m1, i) || m1.nodes[i].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[i].pidx || m1.nodes[i].par == c && j + 1 <= m1.nodes[i].pidx && m1.nodes[i].pidx < m1.nodes[c].len + 1 || m1.nodes[i].par == m0.nodes.len() && 0 <= m1.nodes[i].pidx && m1.nodes[i].pidx < m1.nodes[m0.nodes.len()].len + 1
{
    split_lens_of::<K, V>(m0, m1, c, s, rp, rb);
    split_par::<K, V>(m0, m1, c, s, rp, rb);
    m0.split_mpidx(m1, c, s, rp, rb, i);
    m0.split_at_n(m1, c, s, rp, rb);
    m0.up_from(c, i);
    if m0.nodes[i].par == c {
        m0.over_kid(c, i);
        m0.split_at_c(m1, c, s, rp, rb);
    }
    if m0.nodes[i].par == c && m0.nodes[i].pidx > s {
        assert m1.nodes[i].par == m0.nodes.len() && m1.nodes[i].pidx == m0.nodes[i].pidx - s - 1 by {};
    } else if m0.nodes[i].par == m0.nodes[c].par && m0.nodes[i].pidx > m0.nodes[c].pidx {
        assert m1.nodes[i].par == m0.nodes[c].par && m1.nodes[i].pidx == m0.nodes[i].pidx + 1 by {};
    } else {
        assert m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx by {};
        m0.split_get(m1, c, s, rp, rb, i);
        m0.up_from(c, i);
        if m0.nodes[i].par >= 0 {
            m0.split_get(m1, c, s, rp, rb, m0.nodes[i].par);
        }
    }
}

lemma links_split_in<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    j: int,
)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h > 0
    requires forall i in 0..m0.nodes.len() {
        mem_link::<K, V>(m0, i) || m0.nodes[i].par == c && j + 1 <= m0.nodes[i].pidx
    }
    ensures forall i in 0..m1.nodes.len() {
        mem_link::<K, V>(m1, i) || m1.nodes[i].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[i].pidx || m1.nodes[i].par == c && j + 1 <= m1.nodes[i].pidx && m1.nodes[i].pidx < m1.nodes[c].len + 1 || m1.nodes[i].par == m0.nodes.len() && 0 <= m1.nodes[i].pidx && m1.nodes[i].pidx < m1.nodes[m0.nodes.len()].len + 1
    }
{
    split_lens_of::<K, V>(m0, m1, c, s, rp, rb);
    m0.split_at_n(m1, c, s, rp, rb);
    let n = m0.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i {
            mem_link::<K, V>(m1, q) || m1.nodes[q].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[q].pidx || m1.nodes[q].par == c && j + 1 <= m1.nodes[q].pidx && m1.nodes[q].pidx < m1.nodes[c].len + 1 || m1.nodes[q].par == n && 0 <= m1.nodes[q].pidx && m1.nodes[q].pidx < m1.nodes[n].len + 1
        }
        decreases n - i
    {
        link_split_in_at::<K, V>(m0, m1, c, s, rp, rb, j, i);
        i = i + 1;
    }
}

lemma edges_half<K, V>(old: Seq<Edge<K, V, Global>>, new: Seq<Edge<K, V, Global>>, es: Seq<usize>, a: int, n: int)
    requires 0 <= a && 0 <= n && es.len() <= old.len() && a + n <= es.len() && n <= new.len()
    requires bits_of::<K, V>(old, es.len()) == es && new.take(n) == old.subrange(a, a + n)
    ensures bits_of::<K, V>(new, n) == es.subrange(a, a + n)
{
    bits_eq_at::<K, V>(old, es.len(), es);
    assert forall q in 0..n { new.take(n)[q] == new[q] && old.subrange(a, a + n)[q] == old[a + q] } by {};
    assert forall q in 0..n { new[q] == old[a + q] && es.subrange(a, a + n)[q] == es[a + q] } by {};
    assert forall q in 0..n { new[q].bits == es.subrange(a, a + n)[q] } by {};
    bits_ext::<K, V>(new, n, es.subrange(a, a + n));
}

lemma kids_of<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires 0 <= x && x < m.nodes.len() && m.model_ok(x) && m.nodes[x].h > 0
    ensures m.nodes[x].len <= CAPACITY as int && forall j in 0..m.nodes[x].len + 1 { kid_at::<K, V>(m, x, j) }
{
    assert m.inner_ok(x) by {};
    let l = m.nodes[x].len;
    let mut j: int = 0;
    while j < l + 1
        invariant 0 <= j && j <= l + 1 && forall t in 0..j { kid_at::<K, V>(m, x, t) }
        decreases l + 1 - j
    {
        assert m.child_ok(x, j) by {};
        assert m.child_link(x, j) by {};
        j = j + 1;
    }
}

lemma ups_of<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires m.wf_over(q)
    ensures forall i in 0..m.nodes.len() { m.up_ok(i) }
{
    let n = m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall t in 0..i { m.up_ok(t) }
        decreases n - i
    {
        m.up_from(q, i);
        i = i + 1;
    }
}

lemma kids_bound<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires 0 <= x && x < m.nodes.len() && m.nodes[x].ch.len() == m.nodes[x].len + 1
    requires forall i in 0..m.nodes.len() { m.up_ok(i) }
    ensures forall i in 0..m.nodes.len() {
        m.nodes[i].par != x || 0 <= m.nodes[i].pidx && m.nodes[i].pidx < m.nodes[x].len + 1
    }
{
    let n = m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall t in 0..i {
            m.nodes[t].par != x || 0 <= m.nodes[t].pidx && m.nodes[t].pidx < m.nodes[x].len + 1
        }
        decreases n - i
    {
        assert m.up_ok(i) by {};
        i = i + 1;
    }
}

lemma kids_unique<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires 0 <= x && forall i in 0..m.nodes.len() { m.up_ok(i) }
    ensures forall i in 0..m.nodes.len() {
        m.nodes[i].par != x || m.nodes[i].pidx < 0 || m.nodes[i].pidx >= m.nodes[x].ch.len() || m.nodes[x].ch[m.nodes[i].pidx] == i
    }
{
    let n = m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall t in 0..i {
            m.nodes[t].par != x || m.nodes[t].pidx < 0 || m.nodes[t].pidx >= m.nodes[x].ch.len() || m.nodes[x].ch[m.nodes[t].pidx] == t
        }
        decreases n - i
    {
        assert m.up_ok(i) by {};
        i = i + 1;
    }
}

lemma link_split_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    i: int,
)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h == 0 && 0 <= i && i < m0.nodes.len() && mem_link::<K, V>(
        m0,
        i,
    )
    ensures mem_link::<K, V>(m1, i) || m1.nodes[i].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[i].pidx
{
    m0.split_unfold(m1, c, s, rp, rb);
    m0.no_leaf_kid(c, i);
    m0.split_mpidx(m1, c, s, rp, rb, i);
    if m0.nodes[i].par == m0.nodes[c].par && m0.nodes[i].pidx > m0.nodes[c].pidx {
        assert m1.nodes[i].par == m0.nodes[c].par && m1.nodes[i].pidx == m0.nodes[i].pidx + 1 by {};
    } else {
        assert m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx by {};
        m0.split_get(m1, c, s, rp, rb, i);
        m0.up_from(c, i);
        if m0.nodes[i].par >= 0 {
            m0.split_get(m1, c, s, rp, rb, m0.nodes[i].par);
        }
        assert mem_link::<K, V>(m1, i) by {};
    }
}

lemma links_split<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h == 0
    requires forall i in 0..m0.nodes.len() { mem_link::<K, V>(m0, i) }
    ensures forall i in 0..m1.nodes.len() {
        mem_link::<K, V>(m1, i) || m1.nodes[i].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[i].pidx
    }
{
    m0.split_lens(m1, c, s, rp, rb);
    m0.split_at_n(m1, c, s, rp, rb);
    let n = m0.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i {
            mem_link::<K, V>(m1, q) || m1.nodes[q].par == m0.nodes[c].par && m0.nodes[c].pidx + 1 <= m1.nodes[q].pidx
        }
        decreases n - i
    {
        link_split_at::<K, V>(m0, m1, c, s, rp, rb, i);
        i = i + 1;
    }
}

lemma pend_up<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb) && mem_body::<K, V, A>(m0, m0.nodes[c].par)
    ensures pend_body::<K, V, A>(m1, m0.nodes[c].par, m0.nodes[c].pidx)
{
    m0.split_lens(m1, c, s, rp, rb);
    m0.split_unfold(m1, c, s, rp, rb);
    m0.split_at_p(m1, c, s, rp, rb);
    m0.split_at_c(m1, c, s, rp, rb);
    let q = m0.nodes[c].par;
    let j = m0.nodes[c].pidx;
    del_ins::<(K, V)>(m0.nodes[q].keys, j, m0.nodes[c].keys[s]);
    del_ins::<usize>(m0.nodes[q].edge, j + 1, rb);
    m0.split_get(m1, c, s, rp, rb, q);
    assert m1.nodes[q].ptr == m0.nodes[q].ptr && m1.nodes[q].h > 0 && m1.nodes[q].len - 1 == m0.nodes[q].len by {};
    assert del::<(K, V)>(m1.nodes[q].keys, j) == m0.nodes[q].keys && del::<usize>(m1.nodes[q].edge, j + 1) == m0.nodes[q].edge by {};
}

const fn splitpoint(edge_idx: usize) (usize, bool, usize)
    ensures |r| r.1 && r.0 as int + 1 == split_s(edge_idx as int) && r.2 == edge_idx && edge_idx <= r.0 || !r.1 && r.0 as int == split_s(
        edge_idx as int,
    ) && r.0 < edge_idx && r.2 as int == edge_idx as int - r.0 as int - 1
    ensures |r| r.0 < CAPACITY
    panics if false
{
    if edge_idx < B - 1 {
        return (B - 2, true, edge_idx);
    }
    if edge_idx == B - 1 {
        return (B - 1, true, edge_idx);
    }
    if edge_idx == B {
        return (B - 1, false, 0);
    }
    return (B, false, edge_idx - (B + 1));
}

spec fn split_s(idx: int) int {
    return if idx < B as int - 1 {
        B as int - 1
    } else if idx == B as int - 1 {
        B as int
    } else if idx == B as int {
        B as int - 1
    } else {
        B as int
    };
}

lemma del_take<T>(k: Seq<T>, at: int, t: int)
    requires 0 <= at && at < t && t <= k.len()
    ensures del::<T>(k.take(t), at) == del::<T>(k, at).take(t - 1)
{
    del_at::<T>(k, at);
    del_at::<T>(k.take(t), at);
}

lemma del_skip<T>(k: Seq<T>, u: int, at: int)
    requires 0 <= u && u <= at && at < k.len()
    ensures del::<T>(k.skip(u), at - u) == del::<T>(k, at).skip(u)
{
    del_at::<T>(k, at);
    del_at::<T>(k.skip(u), at - u);
}

lemma pend_leaf<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int, at: int)
    requires 0 <= g && g < m.nodes.len() && pend_body::<K, V, A>(m, g, at)
    requires m.nodes[g].h == 0 && 0 <= at && at < m.nodes[g].len && m.nodes[g].keys.len() == m.nodes[g].len
    ensures raw_len(m.nodes[g].ptr) as int == m.nodes[g].len - 1 && node_kvs::<K, V>(m.nodes[g].ptr) == del::<(K, V)>(
        m.nodes[g].keys,
        at,
    )
{
    let n = m.nodes[g].ptr;
    fits_def::<K, V, A>(
        n,
        0,
        m.nodes[g].len - 1,
        del::<(K, V)>(m.nodes[g].keys, at),
        raw_parent(n),
        raw_pidx(n) as int,
        m.nodes[g].edge,
    );
}

lemma pend_from<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int, at: int)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].h == 0 && 0 <= at && at < m.nodes[g].keys.len()
    requires raw_len(m.nodes[g].ptr) as int == m.nodes[g].len - 1 && m.nodes[g].len - 1 <= CAPACITY as int
    requires node_kvs::<K, V>(m.nodes[g].ptr) == del::<(K, V)>(m.nodes[g].keys, at)
    ensures pend_body::<K, V, A>(m, g, at)
{
    let n = m.nodes[g].ptr;
    fits_def::<K, V, A>(
        n,
        0,
        m.nodes[g].len - 1,
        del::<(K, V)>(m.nodes[g].keys, at),
        raw_parent(n),
        raw_pidx(n) as int,
        m.nodes[g].edge,
    );
}

spec fn kept_ok<K, V, A: Allocator>(w: &Work<K, V>, c: int, i: int) bool {
    return i == c || i == w.ex2 || mem_body::<K, V, A>(&w.m, i);
}

lemma retarget<K, V, A: Allocator>(
    w: Work<K, V>,
    wt: Work<K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    o: int,
)
    requires w.m.split_rel(&wt.m, c, s, rp, rb) && w.ex == c && w.ex2 < 0 && wt.ex2 == w.m.nodes[c].par
    requires o == c || o == w.m.nodes.len()
    requires wt.ex == c + w.m.nodes.len() - o && mem_body::<K, V, A>(&wt.m, o)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires nheld::<K, V, A>(rp, w.m.nodes[c].h) && raw_gi(rp) == w.m.nodes.len()
    requires forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&wt, c, i) }
    ensures forall i in 0..wt.m.nodes.len() { mem_ok::<K, V, A>(&wt, i) }
{
    nodes_kept::<K, V>(&w.m, &wt.m, c, s, rp, rb);
    split_par::<K, V>(&w.m, &wt.m, c, s, rp, rb);
    let n = w.m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&wt, q) }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&w, i) && kept_ok::<K, V, A>(&wt, c, i) by {};
        assert mem_ok::<K, V, A>(&wt, i) by {};
        i = i + 1;
    }
    assert mem_ok::<K, V, A>(&wt, n) by {};
}

fn split_inner_a<K, V, A: Allocator>(
    w: Work<K, V>,
    w2: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    mid: usize,
    left: bool,
    at: usize,
) (K, V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires w.ex == w.ci && 0 <= w.exat && w.exat < w.m.nodes[w.ci].len && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && mid < CAPACITY
    requires w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1
    requires left && mid as int + 1 == split_s(w.exat) && at as int == w.exat && w.exat <= mid as int || !left && mid as int == split_s(
        w.exat,
    ) && mid as int < w.exat && at as int == w.exat - mid as int - 1
    requires raw_len(c) as usize == CAPACITY && node_kvs::<K, V>(c) == del::<(K, V)>(w.m.nodes[w.ci].keys, w.exat)
    requires bits_of::<K, V>(slot_edges::<K, V>(c), CAPACITY as int + 1) == del::<usize>(
        w.m.nodes[w.ci].edge,
        w.exat + 1,
    )
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb)
    requires w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures |r| r == old(node_kvs::<K, V>(c))[mid as int]
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && raw_gi(pr) == w.m.nodes.len()
    ensures forall i in 0..w.m.nodes.len() { i == w.ci || mem_body::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures left ==> pend_body::<K, V, A>(&w2.m, w.ci, w.exat) && mem_body::<K, V, A>(&w2.m, w.m.nodes.len())
    ensures left ==> raw_len(pr) as int == w2.m.nodes[w.m.nodes.len()].len && w2.m.nodes[w.m.nodes.len()].len < CAPACITY as int
    ensures !left ==> mem_body::<K, V, A>(&w2.m, w.ci) && w2.m.nodes[w.ci].len == mid as int && pend_body::<K, V, A>(
        &w2.m,
        w.m.nodes.len(),
        at as int,
    )
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].keys[at as int] == w.m.nodes[w.ci].keys[w.exat]
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].edge[at as int + 1] == w.m.nodes[w.ci].edge[w.exat + 1]
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].len <= CAPACITY as int && at as int < w2.m.nodes[half_of(
        left,
        w.ci,
        w.m.nodes.len(),
    )].len
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].keys.len() == w2.m.nodes[half_of(
        left,
        w.ci,
        w.m.nodes.len(),
    )].len
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].edge.len() == w2.m.nodes[half_of(
        left,
        w.ci,
        w.m.nodes.len(),
    )].len + 1
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].h == w.m.nodes[w.ci].h
    ensures w2.m.nodes[half_of(left, w.ci, w.m.nodes.len())].ptr == if left {
        c
    } else {
        pr
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let olde = slot_edges::<K, V>(c);
    let r = split_node::<K, V, A>(w, c, pr, mid, true);
    assert forall i in 0..w.m.nodes.len() { i == g || mem_body::<K, V, A>(&w.m, i) } by {};
    if left {
        left_c_in::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, w.exat, mid as int, olde);
        left_n_in::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, w.exat, mid as int, olde);
    } else {
        right_c_in::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, w.exat, mid as int, olde);
        right_n_in::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, w.exat, mid as int, at as int, olde);
    }
    return r;
}

lemma split_model_in<K, V, A: Allocator>(w: Work<K, V>, w2: Work<K, V>, pr: *mut Leaf<K, V>, rb: usize)
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].h > 0 && w.ex == w.ci && w.ex2 == -1
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb) && w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx
    requires forall i in 0..w.m.nodes.len() { i == w.ci || mem_body::<K, V, A>(&w.m, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2, w.ci, i) }
    ensures pend_body::<K, V, A>(&w2.m, w2.ex2, w2.exat2)
    ensures forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || w2.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= w2.m.nodes[i].pidx || w2.m.nodes[i].par == w.ci && w.exat + 1 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.ci].len + 1 || w2.m.nodes[i].par == w.m.nodes.len() && 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.m.nodes.len()].len + 1
    }
{
    let g = w.ci;
    let s = split_s(w.exat);

    assert forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || w.m.nodes[i].par == g && w.exat + 1 <= w.m.nodes[i].pidx
    } by {};
    links_split_in::<K, V>(&w.m, &w2.m, g, s, pr, rb, w.exat);
    split_par::<K, V>(&w.m, &w2.m, g, s, pr, rb);
    assert mem_body::<K, V, A>(&w.m, w.m.nodes[g].par) by {};
    pend_up::<K, V, A>(&w.m, &w2.m, g, s, pr, rb);
    bodies_kept::<K, V, A>(&w.m, w2, g, s, pr, rb);
}

fn split_leaf_a<K, V, A: Allocator>(
    w: Work<K, V>,
    w2: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    mid: usize,
) (K, V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.ex == w.ci && 0 <= w.exat && w.exat < w.m.nodes[w.ci].len && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && mid < CAPACITY
    requires raw_len(c) as usize == CAPACITY
    requires nheld::<K, V, A>(pr, 0) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb)
    requires w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) }
    ensures |r| r == old(node_kvs::<K, V>(c))[mid as int]
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures nheld::<K, V, A>(pr, 0) && raw_gi(pr) == w.m.nodes.len()
    ensures forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2, w.ci, i) }
    ensures pend_body::<K, V, A>(&w2.m, w2.ex2, w2.exat2)
    ensures forall i in 0..w2.m.nodes.len() { mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) }
    ensures node_kvs::<K, V>(c) == old(node_kvs::<K, V>(c)).take(mid as int) && raw_len(c) as usize == mid
    ensures node_kvs::<K, V>(pr) == old(node_kvs::<K, V>(c)).skip(mid as int + 1) && raw_len(pr) as usize == CAPACITY - mid - 1
    panics if false
{
    ghost let g = w.ci;
    ghost let s = split_s(w.exat);
    let r = split_node::<K, V, A>(w, c, pr, mid, false);
    links_split::<K, V>(&w.m, &w2.m, g, s, pr, rb);
    split_par::<K, V>(&w.m, &w2.m, g, s, pr, rb);
    assert mem_ok::<K, V, A>(&w, w.m.nodes[g].par) by {};
    pend_up::<K, V, A>(&w.m, &w2.m, g, s, pr, rb);
    assert forall i in 0..w.m.nodes.len() { i == g || mem_body::<K, V, A>(&w.m, i) } by {};
    bodies_kept::<K, V, A>(&w.m, w2, g, s, pr, rb);
    return r;
}

spec fn half_of(left: bool, c: int, n: int) int {
    return if left {
        c
    } else {
        n
    };
}

lemma settle<K, V, A: Allocator>(w2: Work<K, V>, w1: Work<K, V>)
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1 && w2.ex != w2.ex2
    requires forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) } && mem_body::<K, V, A>(&w2.m, w2.ex)
    requires forall i in 0..w2.m.nodes.len() { mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) }
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || w1.m.nodes[i].par == w1.ex && w1.exat + 1 <= w1.m.nodes[i].pidx
    }
{
    let n = w2.m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&w1, q) }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&w2, i) by {};
        assert mem_ok::<K, V, A>(&w1, i) by {};
        i = i + 1;
    }
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall q in 0..j {
            mem_link::<K, V>(&w1.m, q) || w1.m.nodes[q].par == w1.ex && w1.exat + 1 <= w1.m.nodes[q].pidx
        }
        decreases n - j
    {
        assert mem_link::<K, V>(&w2.m, j) || up_stale::<K, V>(&w2, j) by {};
        assert mem_link::<K, V>(&w1.m, j) || w1.m.nodes[j].par == w1.ex && w1.exat + 1 <= w1.m.nodes[j].pidx by {};
        j = j + 1;
    }
}

lemma half_left<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    idx: int,
    mid: int,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h == 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && 0 <= idx && idx <= mid && mid < CAPACITY as int
    requires m.split_rel(m2, g, mid + 1, pr, rb)
    requires node_kvs::<K, V>(c) == del::<(K, V)>(m.nodes[g].keys, idx).take(mid) && raw_len(c) as int == mid
    requires node_kvs::<K, V>(pr) == del::<(K, V)>(m.nodes[g].keys, idx).skip(mid + 1) && raw_len(pr) as int == CAPACITY as int - mid - 1
    ensures mem_body::<K, V, A>(m2, m.nodes.len()) && pend_body::<K, V, A>(m2, g, idx)
    ensures m2.nodes[g].keys[idx] == m.nodes[g].keys[idx] && m2.nodes[g].len <= CAPACITY as int && idx < m2.nodes[g].len && m2.nodes[g].keys.len() == m2.nodes[g].len
    ensures m2.nodes[g].h == 0 && m2.nodes[g].ptr == c
{
    let n = m.nodes.len();
    let ks = m.nodes[g].keys;
    del_at::<(K, V)>(ks, idx);
    split_left::<(K, V)>(ks, idx, mid);
    del_take::<(K, V)>(ks, idx, mid + 1);
    assert ks.take(mid + 1).len() == mid + 1 && ks.take(mid + 1)[idx] == ks[idx] by {};
    split_lens_of::<K, V>(m, m2, g, mid + 1, pr, rb);
    m.split_at_c(m2, g, mid + 1, pr, rb);
    assert m2.nodes[g].keys == ks.take(mid + 1) && m2.nodes[g].len == mid + 1 && m2.nodes[g].h == 0 && m2.nodes[g].ptr == c by {};
    pend_from::<K, V, A>(m2, g, idx);
    m.split_at_n(m2, g, mid + 1, pr, rb);
    assert m2.nodes[n].keys == ks.skip(mid + 2) && m2.nodes[n].len == CAPACITY as int - mid - 1 && m2.nodes[n].h == 0 && m2.nodes[n].ptr == pr by {};
    body_of::<K, V, A>(m2, n);
}

lemma half_right<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    idx: int,
    mid: int,
    at: int,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h == 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && 0 <= mid && mid < idx && idx < m.nodes[g].len
    requires at == idx - mid - 1 && mid < CAPACITY as int
    requires m.split_rel(m2, g, mid, pr, rb)
    requires node_kvs::<K, V>(c) == del::<(K, V)>(m.nodes[g].keys, idx).take(mid) && raw_len(c) as int == mid
    requires node_kvs::<K, V>(pr) == del::<(K, V)>(m.nodes[g].keys, idx).skip(mid + 1) && raw_len(pr) as int == CAPACITY as int - mid - 1
    ensures mem_body::<K, V, A>(m2, g) && pend_body::<K, V, A>(m2, m.nodes.len(), at)
    ensures m2.nodes[m.nodes.len()].keys[at] == m.nodes[g].keys[idx] && m2.nodes[m.nodes.len()].len <= CAPACITY as int && at < m2.nodes[m.nodes.len()].len
    ensures m2.nodes[m.nodes.len()].keys.len() == m2.nodes[m.nodes.len()].len && m2.nodes[m.nodes.len()].h == 0 && m2.nodes[m.nodes.len()].ptr == pr
{
    let n = m.nodes.len();
    let ks = m.nodes[g].keys;
    del_at::<(K, V)>(ks, idx);
    split_right::<(K, V)>(ks, idx, mid);
    del_skip::<(K, V)>(ks, mid + 1, idx);
    assert ks.skip(mid + 1).len() == CAPACITY as int - mid && at < CAPACITY as int - mid && ks.skip(mid + 1)[at] == ks[idx] by {};
    split_lens_of::<K, V>(m, m2, g, mid, pr, rb);
    m.split_at_c(m2, g, mid, pr, rb);
    assert m2.nodes[g].keys == ks.take(mid) && m2.nodes[g].len == mid && m2.nodes[g].h == 0 && m2.nodes[g].ptr == c by {};
    body_of::<K, V, A>(m2, g);
    m.split_at_n(m2, g, mid, pr, rb);
    assert m2.nodes[n].keys == ks.skip(mid + 1) && m2.nodes[n].len == CAPACITY as int - mid && m2.nodes[n].h == 0 && m2.nodes[n].ptr == pr by {};
    pend_from::<K, V, A>(m2, n, at);
}

lemma del_skip_after<T>(k: Seq<T>, a: int, u: int)
    requires 0 <= a && a <= u && u < k.len()
    ensures del::<T>(k, a).skip(u) == k.skip(u + 1)
{
    del_at::<T>(k, a);
}

lemma del_take_before<T>(k: Seq<T>, a: int, t: int)
    requires 0 <= t && t <= a && a < k.len()
    ensures del::<T>(k, a).take(t) == k.take(t)
{
    del_at::<T>(k, a);
}

lemma pend_from_in<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int, at: int)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].h > 0 && 0 <= at && at < m.nodes[g].keys.len()
    requires m.nodes[g].edge.len() == m.nodes[g].len + 1 && m.nodes[g].keys.len() == m.nodes[g].len
    requires raw_len(m.nodes[g].ptr) as int == m.nodes[g].len - 1 && m.nodes[g].len - 1 <= CAPACITY as int
    requires node_kvs::<K, V>(m.nodes[g].ptr) == del::<(K, V)>(m.nodes[g].keys, at)
    requires bits_of::<K, V>(slot_edges::<K, V>(m.nodes[g].ptr), m.nodes[g].len) == del::<usize>(
        m.nodes[g].edge,
        at + 1,
    )
    ensures pend_body::<K, V, A>(m, g, at)
{
    let n = m.nodes[g].ptr;
    del_at::<usize>(m.nodes[g].edge, at + 1);
    fits_def::<K, V, A>(
        n,
        m.nodes[g].h,
        m.nodes[g].len - 1,
        del::<(K, V)>(m.nodes[g].keys, at),
        raw_parent(n),
        raw_pidx(n) as int,
        del::<usize>(m.nodes[g].edge, at + 1),
    );
}

lemma left_c_in<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    j: int,
    mid: int,
    olde: Seq<Edge<K, V, Global>>,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h > 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && m.nodes[g].edge.len() == m.nodes[g].len + 1
    requires 0 <= j && j <= mid && mid < CAPACITY as int && m.split_rel(m2, g, mid + 1, pr, rb)
    requires olde.len() == CAPACITY as int + 1 && bits_of::<K, V>(olde, CAPACITY as int + 1) == del::<usize>(
        m.nodes[g].edge,
        j + 1,
    )
    requires node_kvs::<K, V>(c) == del::<(K, V)>(m.nodes[g].keys, j).take(mid) && raw_len(c) as int == mid
    requires slot_edges::<K, V>(c).len() == CAPACITY as int + 1 && slot_edges::<K, V>(c).take(mid + 1) == olde.take(
        mid + 1,
    )
    ensures pend_body::<K, V, A>(m2, g, j)
    ensures m2.nodes[g].keys[j] == m.nodes[g].keys[j] && m2.nodes[g].edge[j + 1] == m.nodes[g].edge[j + 1]
    ensures m2.nodes[g].len <= CAPACITY as int && j < m2.nodes[g].len && m2.nodes[g].keys.len() == m2.nodes[g].len && m2.nodes[g].edge.len() == m2.nodes[g].len + 1
    ensures m2.nodes[g].h == m.nodes[g].h && m2.nodes[g].ptr == c
{
    let ks = m.nodes[g].keys;
    let es = m.nodes[g].edge;
    del_at::<(K, V)>(ks, j);
    del_at::<usize>(es, j + 1);
    del_take::<(K, V)>(ks, j, mid + 1);
    del_take::<usize>(es, j + 1, mid + 2);
    assert ks.take(mid + 1).len() == mid + 1 && ks.take(mid + 1)[j] == ks[j] && es.take(mid + 2)[j + 1] == es[j + 1] by {};
    assert olde.subrange(0, mid + 1) == olde.take(mid + 1) by {};
    edges_half::<K, V>(olde, slot_edges::<K, V>(c), del::<usize>(es, j + 1), 0, mid + 1);
    assert del::<usize>(es, j + 1).subrange(0, mid + 1) == del::<usize>(es, j + 1).take(mid + 1) by {};
    split_lens_of::<K, V>(m, m2, g, mid + 1, pr, rb);
    m.split_at_c(m2, g, mid + 1, pr, rb);
    assert m2.nodes[g].keys == ks.take(mid + 1) && m2.nodes[g].len == mid + 1 && m2.nodes[g].edge == es.take(mid + 2) && m2.nodes[g].ptr == c by {};
    pend_from_in::<K, V, A>(m2, g, j);
}

lemma left_n_in<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    j: int,
    mid: int,
    olde: Seq<Edge<K, V, Global>>,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h > 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && m.nodes[g].edge.len() == m.nodes[g].len + 1
    requires 0 <= j && j <= mid && mid < CAPACITY as int && m.split_rel(m2, g, mid + 1, pr, rb)
    requires olde.len() == CAPACITY as int + 1 && bits_of::<K, V>(olde, CAPACITY as int + 1) == del::<usize>(
        m.nodes[g].edge,
        j + 1,
    )
    requires node_kvs::<K, V>(pr) == del::<(K, V)>(m.nodes[g].keys, j).skip(mid + 1) && raw_len(pr) as int == CAPACITY as int - mid - 1
    requires slot_edges::<K, V>(pr).len() == CAPACITY as int + 1
    requires slot_edges::<K, V>(pr).take(CAPACITY as int - mid) == olde.subrange(mid + 1, CAPACITY as int + 1)
    ensures mem_body::<K, V, A>(m2, m.nodes.len()) && m2.nodes[m.nodes.len()].len == CAPACITY as int - mid - 1
{
    let n = m.nodes.len();
    let ks = m.nodes[g].keys;
    let es = m.nodes[g].edge;
    del_at::<usize>(es, j + 1);
    split_left::<(K, V)>(ks, j, mid);
    del_skip_after::<usize>(es, j + 1, mid + 1);
    edges_half::<K, V>(olde, slot_edges::<K, V>(pr), del::<usize>(es, j + 1), mid + 1, CAPACITY as int - mid);
    assert del::<usize>(es, j + 1).subrange(mid + 1, CAPACITY as int + 1) == del::<usize>(es, j + 1).skip(mid + 1) by {};
    assert bits_of::<K, V>(slot_edges::<K, V>(pr), CAPACITY as int - mid) == es.skip(mid + 2) && es.skip(mid + 2).len() == CAPACITY as int - mid by {};
    assert node_kvs::<K, V>(pr) == ks.skip(mid + 2) by {};
    split_lens_of::<K, V>(m, m2, g, mid + 1, pr, rb);
    m.split_at_n(m2, g, mid + 1, pr, rb);
    assert m2.nodes[n].keys == ks.skip(mid + 2) && m2.nodes[n].len == CAPACITY as int - mid - 1 by {};
    assert m2.nodes[n].edge == es.skip(mid + 2) && m2.nodes[n].h == m.nodes[g].h && m2.nodes[n].ptr == pr by {};
    body_of::<K, V, A>(m2, n);
}

lemma right_c_in<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    j: int,
    mid: int,
    olde: Seq<Edge<K, V, Global>>,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h > 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && m.nodes[g].edge.len() == m.nodes[g].len + 1
    requires 0 <= mid && mid < j && j < m.nodes[g].len && mid < CAPACITY as int && m.split_rel(m2, g, mid, pr, rb)
    requires olde.len() == CAPACITY as int + 1 && bits_of::<K, V>(olde, CAPACITY as int + 1) == del::<usize>(
        m.nodes[g].edge,
        j + 1,
    )
    requires node_kvs::<K, V>(c) == del::<(K, V)>(m.nodes[g].keys, j).take(mid) && raw_len(c) as int == mid
    requires slot_edges::<K, V>(c).len() == CAPACITY as int + 1 && slot_edges::<K, V>(c).take(mid + 1) == olde.take(
        mid + 1,
    )
    ensures mem_body::<K, V, A>(m2, g) && m2.nodes[g].len == mid
{
    let ks = m.nodes[g].keys;
    let es = m.nodes[g].edge;
    del_at::<usize>(es, j + 1);
    split_right::<(K, V)>(ks, j, mid);
    del_take_before::<usize>(es, j + 1, mid + 1);
    assert olde.subrange(0, mid + 1) == olde.take(mid + 1) by {};
    edges_half::<K, V>(olde, slot_edges::<K, V>(c), del::<usize>(es, j + 1), 0, mid + 1);
    assert del::<usize>(es, j + 1).subrange(0, mid + 1) == del::<usize>(es, j + 1).take(mid + 1) by {};
    assert bits_of::<K, V>(slot_edges::<K, V>(c), mid + 1) == es.take(mid + 1) && es.take(mid + 1).len() == mid + 1 by {};
    assert node_kvs::<K, V>(c) == ks.take(mid) by {};
    split_lens_of::<K, V>(m, m2, g, mid, pr, rb);
    m.split_at_c(m2, g, mid, pr, rb);
    assert m2.nodes[g].keys == ks.take(mid) && m2.nodes[g].len == mid && m2.nodes[g].edge == es.take(mid + 1) && m2.nodes[g].ptr == c && m2.nodes[g].h == m.nodes[g].h by {};
    body_of::<K, V, A>(m2, g);
}

lemma right_n_in<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    j: int,
    mid: int,
    at: int,
    olde: Seq<Edge<K, V, Global>>,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == c && m.nodes[g].h > 0
    requires m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len && m.nodes[g].edge.len() == m.nodes[g].len + 1
    requires 0 <= mid && mid < j && j < m.nodes[g].len && mid < CAPACITY as int && m.split_rel(m2, g, mid, pr, rb)
    requires olde.len() == CAPACITY as int + 1 && bits_of::<K, V>(olde, CAPACITY as int + 1) == del::<usize>(
        m.nodes[g].edge,
        j + 1,
    )
    requires node_kvs::<K, V>(pr) == del::<(K, V)>(m.nodes[g].keys, j).skip(mid + 1) && raw_len(pr) as int == CAPACITY as int - mid - 1
    requires slot_edges::<K, V>(pr).len() == CAPACITY as int + 1
    requires slot_edges::<K, V>(pr).take(CAPACITY as int - mid) == olde.subrange(mid + 1, CAPACITY as int + 1)
    requires at == j - mid - 1
    ensures pend_body::<K, V, A>(m2, m.nodes.len(), at)
    ensures m2.nodes[m.nodes.len()].keys[at] == m.nodes[g].keys[j]
    ensures m2.nodes[m.nodes.len()].edge[at + 1] == m.nodes[g].edge[j + 1]
    ensures m2.nodes[m.nodes.len()].len <= CAPACITY as int && at < m2.nodes[m.nodes.len()].len
    ensures m2.nodes[m.nodes.len()].keys.len() == m2.nodes[m.nodes.len()].len && m2.nodes[m.nodes.len()].edge.len() == m2.nodes[m.nodes.len()].len + 1
    ensures m2.nodes[m.nodes.len()].h == m.nodes[g].h && m2.nodes[m.nodes.len()].ptr == pr
{
    let n = m.nodes.len();
    let ks = m.nodes[g].keys;
    let es = m.nodes[g].edge;
    del_at::<(K, V)>(ks, j);
    del_at::<usize>(es, j + 1);
    del_skip::<(K, V)>(ks, mid + 1, j);
    del_skip::<usize>(es, mid + 1, j + 1);
    skip_at::<(K, V)>(ks, mid + 1, at);
    skip_at::<usize>(es, mid + 1, at + 1);
    edges_half::<K, V>(olde, slot_edges::<K, V>(pr), del::<usize>(es, j + 1), mid + 1, CAPACITY as int - mid);
    assert del::<usize>(es, j + 1).subrange(mid + 1, CAPACITY as int + 1) == del::<usize>(es, j + 1).skip(mid + 1) by {};
    split_lens_of::<K, V>(m, m2, g, mid, pr, rb);
    m.split_at_n(m2, g, mid, pr, rb);
    assert m2.nodes[n].keys == ks.skip(mid + 1) && m2.nodes[n].len == CAPACITY as int - mid by {};
    assert m2.nodes[n].edge == es.skip(mid + 1) && m2.nodes[n].h == m.nodes[g].h && m2.nodes[n].ptr == pr by {};
    idx_eq::<(K, V)>(m2.nodes[n].keys, ks.skip(mid + 1), at, ks[j]);
    idx_eq::<usize>(m2.nodes[n].edge, es.skip(mid + 1), at + 1, es[j + 1]);
    pend_from_in::<K, V, A>(m2, n, at);
}

lemma up_key<K, V>(
    m: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    pr: *mut Leaf<K, V>,
    rb: usize,
    left: bool,
    idx: int,
    mid: int,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].len == CAPACITY as int + 1 && m.nodes[g].keys.len() == m.nodes[g].len
    requires 0 <= idx && idx < m.nodes[g].len && 0 <= mid && mid < CAPACITY as int
    requires left && mid + 1 == split_s(idx) && idx <= mid || !left && mid == split_s(idx) && mid < idx
    requires m.split_rel(m2, g, split_s(idx), pr, rb)
    ensures del::<(K, V)>(m.nodes[g].keys, idx)[mid] == m2.nodes[m.nodes[g].par].keys[m.nodes[g].pidx]
{
    let ks = m.nodes[g].keys;
    if left {
        split_left::<(K, V)>(ks, idx, mid);
    } else {
        split_right::<(K, V)>(ks, idx, mid);
    }
    assert del::<(K, V)>(ks, idx)[mid] == ks[split_s(idx)] by {};
    split_par::<K, V>(m, m2, g, split_s(idx), pr, rb);
    m.split_at_p(m2, g, split_s(idx), pr, rb);
    ins_get::<(K, V)>(m.nodes[m.nodes[g].par].keys, m.nodes[g].pidx, ks[split_s(idx)]);
}

pub(module) lemma ins_get<T>(s: Seq<T>, j: int, x: T)
    requires 0 <= j && j <= s.len()
    ensures s.take(j).push(x).concat(s.skip(j))[j] == x
{}

lemma mem_same<K, V, A: Allocator>(wa: Work<K, V>, wb: Work<K, V>)
    requires wa.m == wb.m && wa.ex == wb.ex && wa.ex2 == wb.ex2
    requires forall i in 0..wa.m.nodes.len() { mem_ok::<K, V, A>(&wa, i) }
    ensures forall i in 0..wb.m.nodes.len() { mem_ok::<K, V, A>(&wb, i) }
{
    let n = wa.m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&wb, q) }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&wa, i) by {};
        assert mem_ok::<K, V, A>(&wb, i) by {};
        i = i + 1;
    }
}

lemma same_work<K, V, A: Allocator>(wa: Work<K, V>, wb: Work<K, V>)
    requires wa.m == wb.m && wa.ex == wb.ex && wa.exat == wb.exat && wa.ex2 == wb.ex2 && wa.exat2 == wb.exat2
    requires pend_ok::<K, V, A>(&wa)
    requires forall i in 0..wa.m.nodes.len() { mem_ok::<K, V, A>(&wa, i) }
    requires forall i in 0..wa.m.nodes.len() {
        mem_link::<K, V>(&wa.m, i) || up_stale::<K, V>(&wa, i) || ex_stale::<K, V>(&wa, i)
    }
    ensures pend_ok::<K, V, A>(&wb)
    ensures forall i in 0..wb.m.nodes.len() { mem_ok::<K, V, A>(&wb, i) }
    ensures forall i in 0..wb.m.nodes.len() {
        mem_link::<K, V>(&wb.m, i) || up_stale::<K, V>(&wb, i) || ex_stale::<K, V>(&wb, i)
    }
{
    let n = wa.m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&wb, q) }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&wa, i) by {};
        assert mem_ok::<K, V, A>(&wb, i) by {};
        i = i + 1;
    }
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall q in 0..j {
            mem_link::<K, V>(&wb.m, q) || up_stale::<K, V>(&wb, q) || ex_stale::<K, V>(&wb, q)
        }
        decreases n - j
    {
        assert mem_link::<K, V>(&wa.m, j) || up_stale::<K, V>(&wa, j) || ex_stale::<K, V>(&wa, j) by {};
        j = j + 1;
    }
}

lemma settle_in<K, V, A: Allocator>(w2: Work<K, V>, w1: Work<K, V>)
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1 && w2.ex != w2.ex2
    requires 0 <= w1.ex && w1.ex < w2.m.nodes.len() && 0 <= w2.ci && w2.ci < w2.m.nodes.len()
    requires forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) } && mem_body::<K, V, A>(&w2.m, w2.ex)
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
    }
    requires forall i in 0..w2.m.nodes.len() {
        w2.m.nodes[i].par != w2.ex2 || 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ex2].len + 1
    }
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i) || w1.m.nodes[i].par == w2.ci && w2.slo <= w1.m.nodes[i].pidx && w1.m.nodes[i].pidx < w1.m.nodes[w2.ci].len + 1
    }
{
    let n = w2.m.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&w1, q) }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&w2, i) by {};
        assert mem_ok::<K, V, A>(&w1, i) by {};
        i = i + 1;
    }
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall q in 0..j {
            mem_link::<K, V>(&w1.m, q) || ex_stale::<K, V>(&w1, q) || w1.m.nodes[q].par == w2.ci && w2.slo <= w1.m.nodes[q].pidx && w1.m.nodes[q].pidx < w1.m.nodes[w2.ci].len + 1
        }
        decreases n - j
    {
        assert mem_link::<K, V>(&w2.m, j) || up_stale::<K, V>(&w2, j) || w2.m.nodes[j].par == w2.ci && w2.slo <= w2.m.nodes[j].pidx && w2.m.nodes[j].pidx < w2.m.nodes[w2.ci].len + 1 by {};
        assert w2.m.nodes[j].par != w2.ex2 || 0 <= w2.m.nodes[j].pidx && w2.m.nodes[j].pidx < w2.m.nodes[w2.ex2].len + 1 by {};
        assert mem_link::<K, V>(&w1.m, j) || ex_stale::<K, V>(&w1, j) || w1.m.nodes[j].par == w2.ci && w2.slo <= w1.m.nodes[j].pidx && w1.m.nodes[j].pidx < w1.m.nodes[w2.ci].len + 1 by {};
        j = j + 1;
    }
}

lemma links_adopt<K, V>(w: Work<K, V>, wb: Work<K, V>)
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.ci < wb.m.nodes.len() && w.m.nodes.len() < wb.m.nodes.len()
    requires wb.ex == w.ci && wb.exat == w.exat && wb.ex2 == w.m.nodes[w.ci].par && wb.exat2 == w.m.nodes[w.ci].pidx && wb.ci == w.m.nodes.len()
    requires 0 <= wb.ex2
    requires forall i in 0..wb.m.nodes.len() {
        mem_link::<K, V>(&wb.m, i) || wb.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= wb.m.nodes[i].pidx || wb.m.nodes[i].par == w.ci && w.exat + 1 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[w.ci].len + 1 || wb.m.nodes[i].par == w.m.nodes.len() && 0 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[w.m.nodes.len()].len + 1
    }
    ensures forall i in 0..wb.m.nodes.len() {
        mem_link::<K, V>(&wb.m, i) || up_stale::<K, V>(&wb, i) || ex_stale::<K, V>(&wb, i) || wb.m.nodes[i].par == wb.ci && 0 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[wb.ci].len + 1
    }
{
    let n = wb.m.nodes.len() as int;
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall i in 0..j {
            mem_link::<K, V>(&wb.m, i) || up_stale::<K, V>(&wb, i) || ex_stale::<K, V>(&wb, i) || wb.m.nodes[i].par == wb.ci && 0 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[wb.ci].len + 1
        }
        decreases n - j
    {
        let i = j;
        assert mem_link::<K, V>(&wb.m, i) || wb.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= wb.m.nodes[i].pidx || wb.m.nodes[i].par == w.ci && w.exat + 1 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[w.ci].len + 1 || wb.m.nodes[i].par == w.m.nodes.len() && 0 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[w.m.nodes.len()].len + 1 by {};
        assert mem_link::<K, V>(&wb.m, i) || up_stale::<K, V>(&wb, i) || ex_stale::<K, V>(&wb, i) || wb.m.nodes[i].par == wb.ci && 0 <= wb.m.nodes[i].pidx && wb.m.nodes[i].pidx < wb.m.nodes[wb.ci].len + 1 by {};
        j = j + 1;
    }
}

lemma new_kids<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int, s: int, rp: *mut Leaf<K, V>, rb: usize)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h > 0
    ensures m1.nodes.len() == m0.nodes.len() + 1 && m1.nodes[m0.nodes.len()].ptr == rp
    ensures m1.nodes[m0.nodes.len()].h == m0.nodes[c].h && m1.nodes[m0.nodes.len()].len <= CAPACITY as int
    ensures m1.nodes[c].h == m0.nodes[c].h && m1.nodes[m0.nodes[c].par].h == m0.nodes[c].h + 1 && 0 <= m0.nodes[c].par && m0.nodes[c].par < m0.nodes.len()
    ensures forall j in 0..m1.nodes[m0.nodes.len()].len + 1 { kid_at::<K, V>(m1, m0.nodes.len(), j) }
    ensures forall i in 0..m1.nodes.len() {
        m1.nodes[i].par != m0.nodes.len() || m1.nodes[i].pidx < 0 || m1.nodes[i].pidx >= m1.nodes[m0.nodes.len()].ch.len() || m1.nodes[m0.nodes.len()].ch[m1.nodes[i].pidx] == i
    }
{
    let n = m0.nodes.len();
    split_lens_of::<K, V>(m0, m1, c, s, rp, rb);
    m0.split_at_n(m1, c, s, rp, rb);
    m0.split_at_c(m1, c, s, rp, rb);
    split_par::<K, V>(m0, m1, c, s, rp, rb);
    m0.split_ok_half_in(m1, c, s, rp, rb, true);
    kids_of::<K, V>(m1, n);
    m0.split_model(m1, c, s, rp, rb);
    ups_of::<K, V>(m1, m0.nodes[c].par);
    kids_unique::<K, V>(m1, n);
}

fn adopt_new_in<K, V, A: Allocator>(w: Work<K, V>, w2: Work<K, V>, pr: *mut Leaf<K, V>, rb: usize)
    requires w.ex == w.ci && w.ex2 < 0 && 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].h > 0
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb) && w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx
    requires w2.ex == w.ci && w2.exat == w.exat && mem_body::<K, V, A>(&w2.m, w.m.nodes.len()) && pend_ok::<K, V, A>(
        &w2,
    )
    requires raw_len(pr) as int == w2.m.nodes[w.m.nodes.len()].len && w2.m.nodes[w.m.nodes.len()].len < CAPACITY as int
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && raw_gi(pr) == w.m.nodes.len()
    requires forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2, w.ci, i) }
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || w2.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= w2.m.nodes[i].pidx || w2.m.nodes[i].par == w.ci && w.exat + 1 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.ci].len + 1 || w2.m.nodes[i].par == w.m.nodes.len() && 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.m.nodes.len()].len + 1
    }
    ensures pend_ok::<K, V, A>(&w2)
    ensures forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) }
    ensures forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || ex_stale::<K, V>(&w2, i)
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let n = w.m.nodes.len();
    ghost let s = split_s(w.exat);
    let mut w2n = w2;
    ghost w2n.ci = n;
    assert forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2n, w.ci, i) } by {};
    retarget::<K, V, A>(w, w2n, g, s, pr, rb, n);
    new_kids::<K, V>(&w.m, &w2n.m, g, s, pr, rb);
    links_adopt::<K, V>(w, w2n);
    let hi = pr.len() + 1;
    adopt_kids::<K, V, A>(w2n, pr, 0, hi);
    same_work::<K, V, A>(w2n, w2);
}

fn fit_in<K, V, A: Allocator>(
    w2: Work<K, V>,
    w1: Work<K, V>,
    t: *mut Leaf<K, V>,
    at: usize,
    lo: usize,
    key: K,
    value: V,
    e: Edge<K, V, A>,
)
    requires 0 <= w2.ci && w2.ci == w2.ex && w2.exat == at as int && w2.slo == lo as int && lo as int <= at as int + 1 && w2.ex2 != w2.ci
    requires w2.ci < w2.m.nodes.len() && w2.m.nodes[w2.ci].ptr == t && w2.m.nodes[w2.ci].h > 0
    requires w2.m.nodes[w2.ci].len <= CAPACITY as int && at as int < w2.m.nodes[w2.ci].len && w2.m.nodes[w2.ci].keys.len() == w2.m.nodes[w2.ci].len
    requires w2.m.nodes[w2.ci].keys[at as int] == (key, value) && w2.m.nodes[w2.ci].edge.len() == w2.m.nodes[w2.ci].len + 1 && w2.m.nodes[w2.ci].edge[at as int + 1] == e.bits
    requires pend_ok::<K, V, A>(&w2) && w1.m.model_ok(w2.ci)
    requires forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) }
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
    }
    requires forall i in 0..w2.m.nodes.len() { w2.m.up_ok(i) } && forall i in 0..w1.m.nodes.len() { w1.m.up_ok(i) }
    requires 0 <= w2.ex2 && w2.ex2 < w2.m.nodes.len() && w2.m.nodes[w2.ex2].ch.len() == w2.m.nodes[w2.ex2].len + 1 && w2.m.nodes[w2.ex2].h == w2.m.nodes[w2.ci].h + 1
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || up_stale::<K, V>(&w1, i) || ex_stale::<K, V>(&w1, i)
    }
    panics if false
{
    let n2 = refit_inner::<K, V, A>(w2, t, at, key, value, e);
    kids_bound::<K, V>(&w2.m, w2.ex2);
    settle_in::<K, V, A>(w2, w1);
    kids_of::<K, V>(&w1.m, w2.ci);
    kids_unique::<K, V>(&w1.m, w2.ci);
    let mut w1c = w1;
    ghost w1c.ci = w2.ci;
    mem_same::<K, V, A>(w1, w1c);
    assert forall j in lo as int..(n2 + 2) as int { kid_at::<K, V>(&w1c.m, w1c.ci, j) } by {};
    adopt_kids::<K, V, A>(w1c, t, lo, n2 + 2);
    same_work::<K, V, A>(w1c, w1);
}

fn fit_half<K, V, A: Allocator>(w2: Work<K, V>, w1: Work<K, V>, t: *mut Leaf<K, V>, at: usize, key: K, value: V)
    requires 0 <= w2.ci && w2.ci == w2.ex && w2.exat == at as int && w2.ex2 != w2.ci
    requires w2.ci < w2.m.nodes.len() && w2.m.nodes[w2.ci].ptr == t && w2.m.nodes[w2.ci].h == 0
    requires w2.m.nodes[w2.ci].len <= CAPACITY as int && at as int < w2.m.nodes[w2.ci].len && w2.m.nodes[w2.ci].keys.len() == w2.m.nodes[w2.ci].len
    requires w2.m.nodes[w2.ci].keys[at as int] == (key, value) && pend_ok::<K, V, A>(&w2)
    requires forall i in 0..w2.m.nodes.len() { mem_ok::<K, V, A>(&w2, i) }
    requires forall i in 0..w2.m.nodes.len() { mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) }
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || w1.m.nodes[i].par == w1.ex && w1.exat + 1 <= w1.m.nodes[i].pidx
    }
    panics if false
{
    refit_leaf::<K, V, A>(w2, t, at, key, value);
    settle::<K, V, A>(w2, w1);
}

fn finish_half<K, V, A: Allocator>(
    w: Work<K, V>,
    w2: Work<K, V>,
    w1: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    left: bool,
    idx: usize,
    mid: usize,
    at: usize,
    key: K,
    value: V,
)
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.ex == w.ci && w.exat == idx as int && w.ex2 < 0
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && idx as int < w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].keys[idx as int] == (key, value)
    requires left && mid as int + 1 == split_s(idx as int) && at == idx && idx <= mid || !left && mid as int == split_s(
        idx as int,
    ) && mid < idx && at as int == idx as int - mid as int - 1
    requires mid < CAPACITY
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb) && w2.ex2 == w.m.nodes[w.ci].par
    requires w2.ex == half_of(left, w.ci, w.m.nodes.len()) && w2.ci == w2.ex && w2.exat == at as int
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && raw_gi(pr) == w.m.nodes.len()
    requires forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2, w.ci, i) }
    requires pend_body::<K, V, A>(&w2.m, w2.ex2, w2.exat2)
    requires forall i in 0..w2.m.nodes.len() { mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) }
    requires node_kvs::<K, V>(c) == del::<(K, V)>(w.m.nodes[w.ci].keys, idx as int).take(mid as int) && raw_len(c) as usize == mid
    requires node_kvs::<K, V>(pr) == del::<(K, V)>(w.m.nodes[w.ci].keys, idx as int).skip(mid as int + 1) && raw_len(pr) as usize == CAPACITY - mid - 1
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || w1.m.nodes[i].par == w1.ex && w1.exat + 1 <= w1.m.nodes[i].pidx
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let n = w.m.nodes.len();
    let t = if left {
        half_left::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, idx as int, mid as int);
        c
    } else {
        half_right::<K, V, A>(&w.m, &w2.m, g, c, pr, rb, idx as int, mid as int, at as int);
        pr
    };
    split_par::<K, V>(&w.m, &w2.m, g, split_s(idx as int), pr, rb);
    retarget::<K, V, A>(w, w2, g, split_s(idx as int), pr, rb, half_of(!left, g, n));
    fit_half::<K, V, A>(w2, w1, t, at, key, value);
}

fn split_at_leaf<K, V, A: Allocator>(
    w: Work<K, V>,
    w1: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    idx: usize,
    key: K,
    value: V,
) (K, V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.ex == w.ci && w.exat == idx as int && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys[idx as int] == (
        key,
        value
    )
    requires idx as int < w.m.nodes[w.ci].len
    requires nheld::<K, V, A>(pr, 0) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires w.m.split_rel(&w1.m, w.ci, split_s(idx as int), pr, rb)
    requires w1.ex == w.m.nodes[w.ci].par && w1.exat == w.m.nodes[w.ci].pidx && w1.ex2 == -1 && w1.ci == w1.ex
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) }
    ensures |r| r == w1.m.nodes[w1.ex].keys[w1.exat]
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || w1.m.nodes[i].par == w1.ex && w1.exat + 1 <= w1.m.nodes[i].pidx
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let n = w.m.nodes.len();
    let (mid, into_left, at) = splitpoint(idx);
    assert pend_body::<K, V, A>(&w.m, g, idx as int) by {};
    pend_leaf::<K, V, A>(&w.m, g, idx as int);
    let mut w2 = w1;
    ghost w2.ex = half_of(into_left, g, n);
    ghost w2.exat = at as int;
    ghost w2.ex2 = w1.ex;
    ghost w2.exat2 = w1.exat;
    ghost w2.ci = w2.ex;
    let r = split_leaf_a::<K, V, A>(w, w2, c, pr, rb, mid);
    up_key::<K, V>(&w.m, &w1.m, g, pr, rb, into_left, idx as int, mid as int);
    finish_half::<K, V, A>(w, w2, w1, c, pr, rb, into_left, idx, mid, at, key, value);
    return r;
}

lemma links_right<K, V>(w: Work<K, V>, w2: Work<K, V>)
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes.len() < w2.m.nodes.len()
    requires w2.ci == w.m.nodes.len() && w2.slo == 0 && w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx && 0 <= w2.ex2
    requires w2.m.nodes[w.ci].len < w.exat + 1
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || w2.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= w2.m.nodes[i].pidx || w2.m.nodes[i].par == w.ci && w.exat + 1 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.ci].len + 1 || w2.m.nodes[i].par == w.m.nodes.len() && 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.m.nodes.len()].len + 1
    }
    ensures forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
    }
{
    let n = w2.m.nodes.len() as int;
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall i in 0..j {
            mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
        }
        decreases n - j
    {
        let i = j;
        assert mem_link::<K, V>(&w2.m, i) || w2.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= w2.m.nodes[i].pidx || w2.m.nodes[i].par == w.ci && w.exat + 1 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.ci].len + 1 || w2.m.nodes[i].par == w.m.nodes.len() && 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.m.nodes.len()].len + 1 by {};
        assert mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1 by {};
        j = j + 1;
    }
}

lemma links_left<K, V>(w2: Work<K, V>)
    requires w2.ci == w2.ex && w2.slo == w2.exat + 1
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || ex_stale::<K, V>(&w2, i)
    }
    ensures forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
    }
{
    let n = w2.m.nodes.len() as int;
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall i in 0..j {
            mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
        }
        decreases n - j
    {
        let i = j;
        assert mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || ex_stale::<K, V>(&w2, i) by {};
        assert mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1 by {};
        j = j + 1;
    }
}

lemma split_facts_in<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb) && m0.nodes[c].h > 0
    ensures m1.model_ok(c) && m1.model_ok(m0.nodes.len()) && forall i in 0..m1.nodes.len() { m1.up_ok(i) }
    ensures 0 <= m0.nodes[c].par && m0.nodes[c].par < m1.nodes.len() && m1.nodes[m0.nodes[c].par].ch.len() == m1.nodes[m0.nodes[c].par].len + 1
    ensures m1.nodes[m0.nodes[c].par].h == m1.nodes[c].h + 1 && m1.nodes[m0.nodes.len()].h == m1.nodes[c].h && m1.nodes.len() == m0.nodes.len() + 1
{
    split_lens_of::<K, V>(m0, m1, c, s, rp, rb);
    split_par::<K, V>(m0, m1, c, s, rp, rb);
    m0.split_at_c(m1, c, s, rp, rb);
    m0.split_at_n(m1, c, s, rp, rb);
    m0.split_ok_half_in(m1, c, s, rp, rb, false);
    m0.split_ok_half_in(m1, c, s, rp, rb, true);
    m0.split_model(m1, c, s, rp, rb);
    ups_of::<K, V>(m1, m0.nodes[c].par);
    assert m1.over_ok(m0.nodes[c].par) by {};
    assert m1.inner_ok(m0.nodes[c].par) by {};
    assert m1.inner_lens(m0.nodes[c].par) by {};
}

fn finish_in<K, V, A: Allocator>(
    w: Work<K, V>,
    w2: Work<K, V>,
    w1: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    at: usize,
    left: bool,
    key: K,
    value: V,
    e: Edge<K, V, A>,
)
    requires w.ex == w.ci && w.ex2 < 0 && 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].h > 0
    requires w.m.split_rel(&w2.m, w.ci, split_s(w.exat), pr, rb) && w2.ex2 == w.m.nodes[w.ci].par && w2.exat2 == w.m.nodes[w.ci].pidx
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && raw_gi(pr) == w.m.nodes.len()
    requires forall i in 0..w.m.nodes.len() { kept_ok::<K, V, A>(&w2, w.ci, i) }
    requires forall i in 0..w2.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || w2.m.nodes[i].par == w.m.nodes[w.ci].par && w.m.nodes[w.ci].pidx + 1 <= w2.m.nodes[i].pidx || w2.m.nodes[i].par == w.ci && w.exat + 1 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.ci].len + 1 || w2.m.nodes[i].par == w.m.nodes.len() && 0 <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w.m.nodes.len()].len + 1
    }
    requires w1.m == w2.m && w1.ex == w2.ex2 && w1.exat == w2.exat2 && w1.ex2 == -1 && w.m.split_rel(
        &w1.m,
        w.ci,
        split_s(w.exat),
        pr,
        rb,
    )
    requires w2.ci == w2.ex && w2.exat == at as int && w2.m.nodes[w2.ci].keys[at as int] == (key, value) && w2.m.nodes[w2.ci].edge[at as int + 1] == e.bits
    requires w2.m.nodes[w2.ci].len <= CAPACITY as int && at as int < w2.m.nodes[w2.ci].len && w2.m.nodes[w2.ci].keys.len() == w2.m.nodes[w2.ci].len
    requires w2.m.nodes[w2.ci].edge.len() == w2.m.nodes[w2.ci].len + 1 && w2.m.nodes[w2.ci].h == w.m.nodes[w.ci].h
    requires pend_ok::<K, V, A>(&w2)
    requires left ==> w2.ex == w.ci && w2.exat == w.exat && w2.slo == at as int + 1 && w2.m.nodes[w2.ci].ptr == c && mem_body::<
        K,
        V,
        A
    >(&w2.m, w.m.nodes.len()) && raw_len(pr) as int == w2.m.nodes[w.m.nodes.len()].len && w2.m.nodes[w.m.nodes.len()].len < CAPACITY as int
    requires !left ==> w2.ex == w.m.nodes.len() && w2.slo == 0 && w2.m.nodes[w2.ci].ptr == pr && mem_body::<K, V, A>(
        &w2.m,
        w.ci,
    ) && w2.m.nodes[w.ci].len < w.exat + 1
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || up_stale::<K, V>(&w1, i) || ex_stale::<K, V>(&w1, i)
    }
    panics if false
{
    if left {
        adopt_new_in::<K, V, A>(w, w2, pr, rb);
        links_left::<K, V>(w2);
        split_facts_in::<K, V>(&w.m, &w2.m, w.ci, split_s(w.exat), pr, rb);
        split_facts_in::<K, V>(&w.m, &w1.m, w.ci, split_s(w.exat), pr, rb);
        fit_in::<K, V, A>(w2, w1, c, at, at + 1, key, value, e);
    } else {
        retarget::<K, V, A>(w, w2, w.ci, split_s(w.exat), pr, rb, w.ci);
        split_facts_in::<K, V>(&w.m, &w2.m, w.ci, split_s(w.exat), pr, rb);
        split_facts_in::<K, V>(&w.m, &w1.m, w.ci, split_s(w.exat), pr, rb);
        links_right::<K, V>(w, w2);
        fit_in::<K, V, A>(w2, w1, pr, at, 0, key, value, e);
    }
}

fn split_at_inner<K, V, A: Allocator>(
    w: Work<K, V>,
    w1: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    rb: usize,
    idx: usize,
    key: K,
    value: V,
    e: Edge<K, V, A>,
) (K, V)
    requires 0 <= w.ci
    requires w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires w.ex == w.ci && w.exat == idx as int && w.ex2 == -1 && pend_ok::<K, V, A>(&w)
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys[idx as int] == (
        key,
        value
    )
    requires w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].edge[idx as int + 1] == e.bits
    requires idx as int < w.m.nodes[w.ci].len
    requires nheld::<K, V, A>(pr, w.m.nodes[w.ci].h) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires w.m.split_rel(&w1.m, w.ci, split_s(idx as int), pr, rb)
    requires w1.ex == w.m.nodes[w.ci].par && w1.exat == w.m.nodes[w.ci].pidx && w1.ex2 == -1 && w1.ci == w1.ex
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures |r| r == w1.m.nodes[w1.ex].keys[w1.exat]
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() {
        mem_link::<K, V>(&w1.m, i) || up_stale::<K, V>(&w1, i) || ex_stale::<K, V>(&w1, i)
    }
    panics if false
{
    ghost let g = w.ci;
    ghost let n = w.m.nodes.len();
    let (mid, into_left, at) = splitpoint(idx);
    assert pend_body::<K, V, A>(&w.m, g, idx as int) by {};
    pend_inner::<K, V, A>(&w.m, g, idx as int);
    let mut w2 = w1;
    ghost w2.ex = half_of(into_left, g, n);
    ghost w2.exat = at as int;
    ghost w2.ex2 = w1.ex;
    ghost w2.exat2 = w1.exat;
    ghost w2.ci = w2.ex;
    ghost w2.slo = if into_left {
        at as int + 1
    } else {
        0
    };
    let r = split_inner_a::<K, V, A>(w, w2, c, pr, rb, mid, into_left, at);
    split_model_in::<K, V, A>(w, w2, pr, rb);
    up_key::<K, V>(&w.m, &w1.m, g, pr, rb, into_left, idx as int, mid as int);
    finish_in::<K, V, A>(w, w2, w1, c, pr, rb, at, into_left, key, value, e);
    return r;
}

lemma pend_of<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, idx: int, key: (K, V))
    requires m0.ins_rel(m1, g, idx, key) && m0.nodes[g].h == 0 && m0.nodes[g].keys.len() == m0.nodes[g].len
    requires 0 <= idx && idx <= m0.nodes[g].len
    requires forall i in 0..m0.nodes.len() { held_m::<K, V, A>(m0, i) }
    ensures forall i in 0..m0.nodes.len() { held_m::<K, V, A>(m0, i) }
    ensures pend_body::<K, V, A>(m1, g, idx)
{
    m0.ins_get(m1, g, idx, key, g);
    assert held_m::<K, V, A>(m0, g) by {};
    let n0 = m0.nodes[g].ptr;
    let ks = m0.nodes[g].keys.take(idx).push(key).concat(m0.nodes[g].keys.skip(idx));
    del_ins::<(K, V)>(m0.nodes[g].keys, idx, key);
    matches_fits::<K, V, A>(
        n0,
        0,
        m0.nodes[g].len,
        m0.nodes[g].keys,
        m0.mparent(m0.nodes[g].par),
        m0.nodes[g].pidx,
        m0.nodes[g].edge,
    );
    assert m1.nodes[g].keys == ks && ks.len() == m0.nodes[g].len + 1 && del::<(K, V)>(ks, idx) == m0.nodes[g].keys by {};

    assert node_fits::<K, V, A>(
        n0,
        0,
        m0.nodes[g].len,
        m0.nodes[g].keys,
        raw_parent(n0),
        raw_pidx(n0) as int,
        m0.nodes[g].edge,
    ) by {};
}

pub(module) lemma held_one<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int)
    requires 0 <= g && g < m0.nodes.len() && m0.same_layout(m1)
    requires forall i in 0..m0.nodes.len() { i == g || m1.nodes[i].keys == m0.nodes[i].keys }
    requires forall i in 0..m0.nodes.len() { i == g || held_m::<K, V, A>(m0, i) }
    requires held_m::<K, V, A>(m1, g)
    ensures forall i in 0..m1.nodes.len() { held_m::<K, V, A>(m1, i) }
{
    m0.same_layout_shape(m1);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { held_m::<K, V, A>(m1, q) }
        decreases n - i
    {
        if i != g {
            m0.same_layout_at(m1, i);
            m0.mparent_same(m1, m0.nodes[i].par);
            assert held_m::<K, V, A>(m0, i) && mem_held::<K, V, A>(m1, i) && held_m::<K, V, A>(m1, i) by {};
        }
        i += 1;
    }
}

lemma map_work<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, w: Work<K, V>, g: int)
    requires forall i in 0..m0.nodes.len() { held_m::<K, V, A>(m0, i) }
    requires m0.same_shape(&w.m)
    requires forall i in 0..m0.nodes.len() { i == g || w.m.nodes[i].len == m0.nodes[i].len }
    requires forall i in 0..m0.nodes.len() { i == g || w.m.nodes[i].keys == m0.nodes[i].keys }
    requires w.ex == g && w.ex2 == -1
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) }
{
    m0.same_shape_ptrs_pars(&w.m);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_ok::<K, V, A>(&w, q) && mem_link::<K, V>(&w.m, q) }
        decreases n - i
    {
        m0.same_shape_at(&w.m, i);
        m0.mparent_same(&w.m, m0.nodes[i].par);
        held_work::<K, V, A>(m0, i);
        assert mem_ok::<K, V, A>(&w, i) && mem_link::<K, V>(&w.m, i) by {};
        i = i + 1;
    }
}

// Ghost root-to-node index path wrapper used by B-tree search and split lemmas.
pub(module) struct Path {
    pub(module) ghost p: Seq<int>,
}

lemma top_root<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires m.model_wf() && 0 <= q && q < m.nodes.len() && m.nodes[q].h == m.nodes[0].h
    ensures q == 0
{
    assert m.model_ok(q) by {};
    assert m.up_ok(q) by {};
    if q != 0 {
        assert m.model_ok(m.nodes[q].par) by {};
    }
}

pub(module) spec fn spare_k<K, V, A: Allocator>(s: Seq<*mut Leaf<K, V>>, j: int) bool {
    return 0 <= j && j < s.len() && (s[j] as usize & 1) == 0 && s[j] != null;
}

pub(module) spec fn spare_h(j: int) int {
    return if j == 0 {
        0
    } else {
        1
    };
}

lemma spare_keep<K, V, A: Allocator>(o: Seq<*mut Leaf<K, V>>, s: Seq<*mut Leaf<K, V>>, n: int)
    requires 0 <= n && n <= o.len() && n <= s.len() && forall j in 0..n { s[j] == o[j] && spare_k::<K, V, A>(o, j) }
    ensures forall j in 0..n { spare_k::<K, V, A>(s, j) }
{
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall q in 0..j { spare_k::<K, V, A>(s, q) }
        decreases n - j
    {
        assert s[j] == o[j] && spare_k::<K, V, A>(o, j) by {};
        assert spare_k::<K, V, A>(s, j) by {};
        j = j + 1;
    }
}

lemma spare_ext<K, V, A: Allocator>(s: Seq<*mut Leaf<K, V>>, n: int)
    requires 0 <= n && forall j in 0..n { spare_k::<K, V, A>(s, j) } && spare_k::<K, V, A>(s, n)
    requires forall a in 0..n { forall b in 0..a { s[b] != s[a] } } && forall b in 0..n { s[b] != s[n] }
    ensures forall j in 0..n + 1 { spare_k::<K, V, A>(s, j) }
    ensures forall a in 0..n + 1 { forall b in 0..a { s[b] != s[a] } }
{}

lemma spare_done<K, V, A: Allocator>(s: Seq<*mut Leaf<K, V>>, m: &Model<(K, V), K, V>, i: int, k: int)
    requires i == k
    requires forall j in 0..i + 1 { forall x in 0..m.nodes.len() { m.nodes[x].ptr != s[j] } }
    requires forall a in 0..i + 1 { forall b in 0..a { s[b] != s[a] } }
    ensures forall j in 0..k + 1 { forall x in 0..m.nodes.len() { m.nodes[x].ptr != s[j] } }
    ensures forall a in 0..k + 1 { forall b in 0..a { s[b] != s[a] } }
{}

lemma apart_ext<K, V>(o: Seq<*mut Leaf<K, V>>, s: Seq<*mut Leaf<K, V>>, m: &Model<(K, V), K, V>, n: int)
    requires 0 <= n && n <= o.len() && n < s.len() && forall j in 0..n { s[j] == o[j] }
    requires forall j in 0..n { forall x in 0..m.nodes.len() { m.nodes[x].ptr != o[j] } } && forall x in 0..m.nodes.len() {
        m.nodes[x].ptr != s[n]
    }
    ensures forall j in 0..n + 1 { forall x in 0..m.nodes.len() { m.nodes[x].ptr != s[j] } }
{
    let mut j: int = 0;
    while j < n
        invariant 0 <= j && j <= n && forall q in 0..j { forall x in 0..m.nodes.len() { m.nodes[x].ptr != s[q] } }
        decreases n - j
    {
        assert s[j] == o[j] && forall x in 0..m.nodes.len() { m.nodes[x].ptr != o[j] } by {};
        j = j + 1;
    }
}

fn spare_in<K, V, A: Allocator>(alloc: &mut A) *mut Leaf<K, V>
    ensures |n| nheld::<K, V, A>(n, 1) && (n as usize & 1) == 0 && n != null
    panics if false
{
    let e = new_internal::<K, V, A>(alloc);
    let n = edge_node::<K, V>(e.bits);
    assert (n as usize & 1) == 0 && n != null by {};
    return n;
}

fn spare_leaf<K, V, A: Allocator>(alloc: &mut A) *mut Leaf<K, V>
    ensures |n| nheld::<K, V, A>(n, 0) && (n as usize & 1) == 0 && n != null
    panics if false
{
    let e = new_leaf::<K, V, A>(alloc);
    let n = edge_node::<K, V>(e.bits);
    assert (e.bits & 1) == 1 && (e.bits - 1 & 1) == 0 && e.bits != 1 by {};
    assert (n as usize & 1) == 0 && n != null by {};
    return n;
}

pub(module) fn root_init<K, V, A: Allocator>(w: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize, pidx: u16)
    requires nheld::<K, V, A>(rp, 1) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != rp }
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures pend_ok::<K, V, A>(&w)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures nheld::<K, V, A>(rp, 1) && raw_gi(rp) == 0 && raw_len(rp) == 0 && raw_parent(rp) == null
    ensures raw_pidx(rp) == pidx && bits_of::<K, V>(slot_edges::<K, V>(rp), 1) == Seq::<usize>::empty().push(rb)
    panics if false
{
    rp.set_parent(null, 0);
    rp.set_pidx(pidx);
    rp.set_len(0);
    put_edge::<K, V, A>(rp, 0, Edge::<K, V, A> { bits: rb });
    ghost unsafe (*rp).gi = 0;
    bits_ext::<K, V>(slot_edges::<K, V>(rp), 1, Seq::<usize>::empty().push(rb));
}

lemma pend_kept<K, V, A: Allocator>(
    m: &Model<(K, V), K, V>,
    g: int,
    at: int,
    r: *mut Leaf<K, V>,
    ks: Seq<(K, V)>,
    es: Seq<usize>,
)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].ptr == r && 0 <= at && at < m.nodes[g].keys.len()
    requires m.nodes[g].h == 0 || at + 1 < m.nodes[g].edge.len()
    requires ks == del::<(K, V)>(m.nodes[g].keys, at) && es == if m.nodes[g].h == 0 {
        m.nodes[g].edge
    } else {
        del::<usize>(m.nodes[g].edge, at + 1)
    }
    requires raw_len(r) as int == m.nodes[g].len - 1 && m.nodes[g].len - 1 <= CAPACITY as int && m.nodes[g].h >= 0
    requires kvs_take::<K, V>(r, m.nodes[g].len - 1) == ks
    requires m.nodes[g].h == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<K, V>(slot_edges::<K, V>(r), es.len()) == es
    ensures pend_body::<K, V, A>(m, g, at)
{
    fits_def::<K, V, A>(r, m.nodes[g].h, m.nodes[g].len - 1, ks, raw_parent(r), raw_pidx(r) as int, es);
}

lemma pend_parts<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int, at: int, r: *mut Leaf<K, V>)
    requires pend_body::<K, V, A>(m, g, at) && m.nodes[g].ptr == r
    ensures 0 <= g && g < m.nodes.len() && 0 <= at && at < m.nodes[g].keys.len()
    ensures m.nodes[g].h == 0 || at + 1 < m.nodes[g].edge.len()
    ensures raw_len(r) as int == m.nodes[g].len - 1 && m.nodes[g].len - 1 <= CAPACITY as int && m.nodes[g].h >= 0
    ensures kvs_take::<K, V>(r, m.nodes[g].len - 1) == del::<(K, V)>(m.nodes[g].keys, at)
    ensures m.nodes[g].h == 0 || del::<usize>(m.nodes[g].edge, at + 1).len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(r),
        del::<usize>(m.nodes[g].edge, at + 1).len(),
    ) == del::<usize>(m.nodes[g].edge, at + 1)
{
    let es = if m.nodes[g].h == 0 {
        m.nodes[g].edge
    } else {
        del::<usize>(m.nodes[g].edge, at + 1)
    };
    fits_def::<K, V, A>(
        r,
        m.nodes[g].h,
        m.nodes[g].len - 1,
        del::<(K, V)>(m.nodes[g].keys, at),
        raw_parent(r),
        raw_pidx(r) as int,
        es,
    );
}

fn root_down<K, V, A: Allocator>(w: Work<K, V>, r: *mut Leaf<K, V>, rp: *mut Leaf<K, V>)
    requires w.m.nodes.len() > 0 && w.m.nodes[0].ptr == r && w.ex == 0 && w.ex2 == -1
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures pend_ok::<K, V, A>(&w)
    ensures forall i in 1..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 1..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures nheld::<K, V, A>(r, w.m.nodes[0].h) && raw_gi(r) == w.m.nodes.len() && raw_parent(r) == rp && raw_pidx(r) == 0
    panics if false
{
    assert mem_held::<K, V, A>(&w.m, 0) by {};
    assert forall i in 1..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) } by {};
    assert forall i in 1..w.m.nodes.len() { w.m.nodes[i].ptr != r } by {};
    assert pend_body::<K, V, A>(&w.m, 0, w.exat) by {};
    pend_parts::<K, V, A>(&w.m, 0, w.exat, r);
    r.set_parent(rp, 0);
    ghost unsafe (*r).gi = w.m.nodes.len();
    ghost let es = if w.m.nodes[0].h == 0 {
        w.m.nodes[0].edge
    } else {
        del::<usize>(w.m.nodes[0].edge, w.exat + 1)
    };
    pend_kept::<K, V, A>(&w.m, 0, w.exat, r, del::<(K, V)>(w.m.nodes[0].keys, w.exat), es);
}

pub(module) lemma up_in<K, V>(m: &Model<(K, V), K, V>, i: int)
    requires m.wf_over(0) && 0 < i && i < m.nodes.len()
    ensures 0 <= m.nodes[i].par && m.nodes[i].par < m.nodes.len() && 0 <= m.nodes[i].pidx
{
    assert m.model_ok(i) by {};
    assert m.up_ok(i) by {};
    m.up_of(i);
}

pub(module) lemma root_node<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
    requires w.m.root_rel(&w1.m, rp, rb) && w.ex == 0 && w.ex2 == -1
    requires w1.ex == w.m.nodes.len() && w1.exat == w.exat && w1.ex2 == -1
    requires 0 < i && i < w.m.nodes.len() && mem_ok::<K, V, A>(&w, i) && (mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(
        &w,
        i,
    ))
    ensures mem_ok::<K, V, A>(&w1, i) && (mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i))
{
    w.m.root_lens(&w1.m, rp, rb);
    w.m.root_at_other(&w1.m, rp, rb, i);
    w.m.root_at_n(&w1.m, rp, rb);
    up_in::<K, V>(&w.m, i);
    let p = w.m.nodes[i].par;
    if p == 0 {
        assert w1.m.nodes[i].par == w.m.nodes.len() by {};
    } else {
        w.m.root_at_other(&w1.m, rp, rb, p);
        assert w1.m.nodes[i].par == p && w1.m.nodes[p].ptr == w.m.nodes[p].ptr by {};
    }
    assert w1.m.mparent(w1.m.nodes[i].par) == w.m.mparent(w.m.nodes[i].par) by {};
    assert mem_held::<K, V, A>(&w1.m, i) by {};
    assert mem_body::<K, V, A>(&w.m, i) by {};
    assert mem_body::<K, V, A>(&w1.m, i) by {};
}

pub(module) lemma root_top<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.root_rel(m1, rp, rb)
    requires nheld::<K, V, A>(rp, 1) && raw_gi(rp) == 0 && raw_len(rp) == 0 && raw_parent(rp) == null
    requires raw_pidx(rp) as int == m0.nodes[0].pidx && bits_of::<K, V>(slot_edges::<K, V>(rp), 1) == Seq::<usize>::empty().push(
        rb,
    )
    ensures mem_held::<K, V, A>(m1, 0) && mem_body::<K, V, A>(m1, 0) && mem_link::<K, V>(m1, 0)
{
    m0.root_lens(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
    assert m0.over_ok(0) by {};
    assert m1.nodes[0].h > 0 by {};
    assert height_bytes::<K, V, A>(m1.nodes[0].h) == height_bytes::<K, V, A>(1) by {};
    pairs_nil::<K, V>(slot_keys::<K, V>(rp).take(0), slot_vals::<K, V>(rp).take(0));
    assert kvs_take::<K, V>(rp, 0) == Seq::<(K, V)>::empty() by {};
    fits_def::<K, V, A>(
        rp,
        m1.nodes[0].h,
        0,
        Seq::<(K, V)>::empty(),
        null,
        m0.nodes[0].pidx,
        Seq::<usize>::empty().push(rb),
    );
    m0.root_unfold(m1, rp, rb);
}

lemma root_old<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rp: *mut Leaf<K, V>,
    rb: usize,
    at: int,
    i: int,
)
    requires m0.root_rel(m1, rp, rb) && pend_body::<K, V, A>(m0, 0, at) && i == m0.nodes.len()
    requires nheld::<K, V, A>(m0.nodes[0].ptr, m0.nodes[0].h) && raw_gi(m0.nodes[0].ptr) == m0.nodes.len()
    requires raw_parent(m0.nodes[0].ptr) == rp && raw_pidx(m0.nodes[0].ptr) == 0
    ensures mem_held::<K, V, A>(m1, i) && mem_link::<K, V>(m1, i) && pend_body::<K, V, A>(m1, i, at)
{
    let n = m0.nodes.len();
    let r = m0.nodes[0].ptr;
    m0.root_lens(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
    assert m0.over_ok(0) by {};
    pend_parts::<K, V, A>(m0, 0, at, r);
    let es = if m0.nodes[0].h == 0 {
        m0.nodes[0].edge
    } else {
        del::<usize>(m0.nodes[0].edge, at + 1)
    };
    pend_kept::<K, V, A>(m1, n, at, r, del::<(K, V)>(m0.nodes[0].keys, at), es);
}

lemma root_work<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires w.m.root_rel(&w1.m, rp, rb) && w.ex == 0 && w.ex2 == -1
    requires w1.ex == w.m.nodes.len() && w1.exat == w.exat && w1.ex2 == -1
    requires pend_ok::<K, V, A>(&w) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != rp }
    requires forall i in 1..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 1..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    requires nheld::<K, V, A>(rp, 1) && raw_gi(rp) == 0 && raw_len(rp) == 0 && raw_parent(rp) == null
    requires raw_pidx(rp) as int == w.m.nodes[0].pidx && bits_of::<K, V>(slot_edges::<K, V>(rp), 1) == Seq::<usize>::empty().push(
        rb,
    )
    requires nheld::<K, V, A>(w.m.nodes[0].ptr, w.m.nodes[0].h) && raw_gi(w.m.nodes[0].ptr) == w.m.nodes.len()
    requires raw_parent(w.m.nodes[0].ptr) == rp && raw_pidx(w.m.nodes[0].ptr) == 0
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() { mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i) }
{
    let n = w.m.nodes.len();
    w.m.root_lens(&w1.m, rp, rb);
    assert pend_body::<K, V, A>(&w.m, 0, w.exat) by {};
    root_mid::<K, V, A>(w, w1, rp, rb);
    assert nheld::<K, V, A>(w.m.nodes[0].ptr, w.m.nodes[0].h) by {};
    assert pend_body::<K, V, A>(&w.m, 0, w.exat) by {};
    root_old_w::<K, V, A>(w, w1, rp, rb, n);
    root_top_w::<K, V, A>(w, w1, rp, rb, 0);
    work_ends::<K, V, A>(w1, n);
    assert pend_ok::<K, V, A>(&w1) by {};
}

lemma root_mid<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires w.m.root_rel(&w1.m, rp, rb) && w.ex == 0 && w.ex2 == -1
    requires w1.ex == w.m.nodes.len() && w1.exat == w.exat && w1.ex2 == -1
    requires forall i in 1..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 1..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures forall q in 1..w.m.nodes.len() {
        mem_ok::<K, V, A>(&w1, q) && (mem_link::<K, V>(&w1.m, q) || ex_stale::<K, V>(&w1, q))
    }
{
    let n = w.m.nodes.len();
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i {
            mem_ok::<K, V, A>(&w1, q) && (mem_link::<K, V>(&w1.m, q) || ex_stale::<K, V>(&w1, q))
        }
        decreases n - i
    {
        assert mem_ok::<K, V, A>(&w, i) && (mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i)) by {};
        root_node::<K, V, A>(w, w1, rp, rb, i);
        i = i + 1;
    }
}

lemma work_ends<K, V, A: Allocator>(w: Work<K, V>, n: int)
    requires 0 < n && w.m.nodes.len() == n + 1
    requires forall q in 1..n { mem_ok::<K, V, A>(&w, q) && (mem_link::<K, V>(&w.m, q) || ex_stale::<K, V>(&w, q)) }
    requires mem_ok::<K, V, A>(&w, 0) && (mem_link::<K, V>(&w.m, 0) || ex_stale::<K, V>(&w, 0))
    requires mem_ok::<K, V, A>(&w, n) && (mem_link::<K, V>(&w.m, n) || ex_stale::<K, V>(&w, n))
    ensures forall q in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, q) }
    ensures forall q in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, q) || ex_stale::<K, V>(&w, q) }
{}

lemma root_top_w<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
    requires w.m.root_rel(&w1.m, rp, rb) && i == 0
    requires nheld::<K, V, A>(rp, 1) && raw_gi(rp) == 0 && raw_len(rp) == 0 && raw_parent(rp) == null
    requires raw_pidx(rp) as int == w.m.nodes[0].pidx && bits_of::<K, V>(slot_edges::<K, V>(rp), 1) == Seq::<usize>::empty().push(
        rb,
    )
    ensures mem_ok::<K, V, A>(&w1, i) && (mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i)) && w1.m.nodes[i].ptr == rp
{
    root_top::<K, V, A>(&w.m, &w1.m, rp, rb);
    w.m.root_split_at_root(&w1.m, rp, rb);
}

lemma root_old_w<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
    requires w.m.root_rel(&w1.m, rp, rb) && pend_body::<K, V, A>(&w.m, 0, w.exat) && i == w.m.nodes.len() && w1.ex == i
    requires nheld::<K, V, A>(w.m.nodes[0].ptr, w.m.nodes[0].h) && raw_gi(w.m.nodes[0].ptr) == w.m.nodes.len()
    requires raw_parent(w.m.nodes[0].ptr) == rp && raw_pidx(w.m.nodes[0].ptr) == 0
    ensures mem_ok::<K, V, A>(&w1, i) && (mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i)) && pend_body::<
        K,
        V,
        A
    >(&w1.m, i, w.exat)
    ensures w1.m.nodes[i].ptr == w.m.nodes[0].ptr
{
    root_old::<K, V, A>(&w.m, &w1.m, rp, rb, w.exat, i);
    w.m.root_at_n(&w1.m, rp, rb);
}

fn grow_root<K, V, A: Allocator>(w: Work<K, V>, r: *mut Leaf<K, V>, rb: usize, rp: *mut Leaf<K, V>) Work<K, V>
    requires w.m.wf_over(0) && w.m.nodes[0].ptr == r && node_at::<K, V>(rb) == r && rb != 0 && (rb & 1) == 1 == (w.m.nodes[0].h == 0)
    requires w.ex == 0 && w.ex2 == -1 && pend_ok::<K, V, A>(&w) && w.m.filled(-1) && w.m.nodes[0].len == CAPACITY as int + 1
    requires nheld::<K, V, A>(rp, 1) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != rp }
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures |r1| w.m.root_rel(&r1.m, rp, rb) && r1.ex == w.m.nodes.len() && r1.exat == w.exat && r1.ex2 == -1
    ensures |r1| r1.ci == w.m.nodes.len() && r1.m.filled(0)
    ensures |r1| pend_ok::<K, V, A>(&r1)
    ensures |r1| forall i in 0..r1.m.nodes.len() { mem_ok::<K, V, A>(&r1, i) }
    ensures |r1| forall i in 0..r1.m.nodes.len() { mem_link::<K, V>(&r1.m, i) || ex_stale::<K, V>(&r1, i) }
    panics if false
{
    ghost let n = w.m.nodes.len();
    assert mem_link::<K, V>(&w.m, 0) || ex_stale::<K, V>(&w, 0) by {};
    assert w.m.over_ok(0) && w.m.up_ok(0) && w.m.nodes[0].par == -1 by {};
    assert mem_link::<K, V>(&w.m, 0) by {};
    let pidx = r.parent_idx() as u16;
    root_init::<K, V, A>(w, rp, rb, pidx);
    root_down::<K, V, A>(w, r, rp);
    ghost let m0 = w.m;
    ghost let mut m1 = w.m;
    ghost m1.nodes = m0.nodes_root(rp, rb);
    m0.root_build(&m1, rp, rb);
    let mut w1 = w;
    ghost w1.m = m1;
    ghost w1.ex = n;
    ghost w1.ex2 = -1;
    ghost w1.ci = n;
    root_work::<K, V, A>(w, w1, rp, rb);
    m0.root_filled(&m1, rp, rb);
    return w1;
}

lemma mk_split<K, V>(w: &Work<K, V>, idx: usize, rp: *mut Leaf<K, V>, rb: usize, w1: &Work<K, V>)
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].len == CAPACITY as int + 1 && 0 < w.ci && w.ci < w.m.nodes.len() && idx <= CAPACITY
    requires node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (w.m.nodes[w.ci].h == 0)
    requires w.m.filled(thin_of::<K, V>(&w.m, w.ci))
    requires w1.m.nodes == w.m.nodes_split(w.ci, split_s(idx as int), rp, rb) && w1.m.gk == w.m.gk
    requires w1.ex == w.m.nodes[w.ci].par && w1.exat == w.m.nodes[w.ci].pidx && w1.ex2 == -1 && w1.ci == w1.ex
    ensures w.m.split_rel(&w1.m, w.ci, split_s(idx as int), rp, rb)
    ensures w1.m.filled(thin_of::<K, V>(&w1.m, w1.ci))
    ensures pre_kept::<K, V>(&w.m, &w1.m)
{
    let c = w.ci;
    let s = split_s(idx as int);
    assert 1 <= s && s <= CAPACITY as int by {};
    let m0 = w.m;
    m0.parent_of(c);
    let q = m0.nodes[c].par;
    let e = m0.nodes[c].pidx;
    assert m0.over_ok(c) && m0.nodes[c].keys.len() == CAPACITY as int + 1 by {};
    assert m0.model_ok(q) && m0.nodes[q].keys.len() == m0.nodes[q].len && 0 <= e && e <= m0.nodes[q].len by {};
    assert m0.inner_lens(q) && m0.nodes[q].edge.len() == m0.nodes[q].len + 1 && m0.nodes[q].ch.len() == m0.nodes[q].len + 1 by {};
    m0.split_build(&w1.m, c, s, rp, rb);
    let z = thin_of::<K, V>(&w.m, w.ci);
    thin_def::<K, V>(&w.m, w.ci);
    assert z == 0 ==> q == 0 by {};
    m0.split_filled(&w1.m, c, s, rp, rb, z);
    w1.m.fill_wide(thin_of::<K, V>(&w1.m, w1.ci));
    w.m.split_unfold(&w1.m, c, s, rp, rb);
    pre_split::<K, V>(&w.m, &w1.m, c, s, rp, rb);
}

lemma kid_bound<K, V>(m: &Model<(K, V), K, V>, p: int, i: int)
    requires m.wf_over(p) && 0 <= i && i < m.nodes.len() && m.nodes[i].par == p
    ensures m.nodes[i].pidx < m.nodes[p].len + 1
{
    assert 0 <= p && p < m.nodes.len() && m.over_ok(p) by {};
    if i == p {
        assert m.up_ok(i) by {};
    } else {
        assert m.model_ok(i) && m.up_ok(i) by {};
        if i == 0 {
            assert false by {};
        }
        m.up_of(i);
        assert m.nodes[p].h > 0 && m.inner_ok(p) && m.inner_lens(p) by {};
    }
}

lemma stale_form<K, V>(w: Work<K, V>)
    requires w.m.wf_over(w.ci) && w.ex == w.ci
    requires forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || w.m.nodes[i].par == w.ex && w.exat + 1 <= w.m.nodes[i].pidx
    }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
{
    let n = w.m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_link::<K, V>(&w.m, q) || ex_stale::<K, V>(&w, q) }
        decreases n - i
    {
        if !mem_link::<K, V>(&w.m, i) {
            assert w.m.nodes[i].par == w.ex && w.exat + 1 <= w.m.nodes[i].pidx by {};
            kid_bound::<K, V>(&w.m, w.ci, i);
            assert ex_stale::<K, V>(&w, i) by {};
        }
        i = i + 1;
    }
}

lemma split_up_facts<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    qx: int,
    ax: int,
)
    requires m0.split_rel(m1, c, s, rp, rb) && qx == m0.nodes[c].par && ax == m0.nodes[c].pidx
    ensures m1.wf_over(qx) && 0 <= qx && qx < m0.nodes.len() && qx < m1.nodes.len()
    ensures m1.nodes[qx].len == m0.nodes[qx].len + 1 && m1.nodes[qx].keys[ax] == m0.nodes[c].keys[s]
    ensures m1.nodes[qx].edge[ax + 1] == rb && m1.nodes[qx].keys.len() == m1.nodes[qx].len
    ensures m1.nodes[qx].edge.len() == m1.nodes[qx].len + 1 && m1.nodes[qx].h == m0.nodes[c].h + 1
    ensures m1.nodes[qx].ptr == m0.nodes[qx].ptr && 0 <= ax && ax < m1.nodes[qx].len
{
    m0.split_model(m1, c, s, rp, rb);
    m0.split_at_p(m1, c, s, rp, rb);
    m0.split_unfold(m1, c, s, rp, rb);
    m0.parent_of(c);
    let q = m0.nodes[c].par;
    let e = m0.nodes[c].pidx;
    assert m0.nodes[q].keys.len() == m0.nodes[q].len && m0.nodes[q].edge.len() == m0.nodes[q].len + 1 && m0.nodes[c].keys.len() == m0.nodes[c].len by {
        assert m0.over_ok(c) by {};
        assert m0.inner_lens(q) by {};
    };
    ins_get::<(K, V)>(m0.nodes[q].keys, e, m0.nodes[c].keys[s]);
    ins_get::<usize>(m0.nodes[q].edge, e + 1, rb);
    assert m1.nodes[q].keys.len() == m1.nodes[q].len && m1.nodes[q].edge.len() == m1.nodes[q].len + 1 by {};
    m0.split_get(m1, c, s, rp, rb, q);
}

spec fn split_kept<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int) bool {
    if m0.nodes.len() == 0 || m1.nodes.len() != m0.nodes.len() + 1 || c < 0 || c >= m0.nodes.len() {
        return false;
    }
    return m1.gk == m0.gk && m1.nodes[0].off == m0.nodes[0].off && m1.nodes[0].sz == m0.nodes[0].sz;
}

spec fn kept_at<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int, x: int) bool {
    if x < 0 || x >= m0.nodes.len() || m1.nodes.len() < m0.nodes.len() || c < 0 || c >= m0.nodes.len() {
        return false;
    }
    return m1.nodes[x].ptr == m0.nodes[x].ptr && m1.nodes[x].h == m0.nodes[x].h && (x == c || x == m0.nodes[c].par || m1.nodes[x].len == m0.nodes[x].len) && (m0.nodes[x].par == c || m1.nodes[x].par == m0.nodes[x].par);
}

lemma split_kept_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
    x: int,
)
    requires m0.split_rel(m1, c, s, rp, rb) && 0 <= x && x < m0.nodes.len()
    ensures kept_at::<K, V>(m0, m1, c, x)
{
    m0.split_lens(m1, c, s, rp, rb);
    if x == c {
        m0.split_at_c(m1, c, s, rp, rb);
    } else if x == m0.nodes[c].par {
        m0.split_at_p(m1, c, s, rp, rb);
    } else {
        m0.split_at_other(m1, c, s, rp, rb, x);
    }
}

lemma split_frame<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    s: int,
    rp: *mut Leaf<K, V>,
    rb: usize,
)
    requires m0.split_rel(m1, c, s, rp, rb)
    ensures split_kept::<K, V>(m0, m1, c) && forall x in 0..m0.nodes.len() { kept_at::<K, V>(m0, m1, c, x) }
{
    split_lens_of::<K, V>(m0, m1, c, s, rp, rb);
    split_par::<K, V>(m0, m1, c, s, rp, rb);
    let n = m0.nodes.len();
    let mut x: int = 0;
    while x < n
        invariant 0 <= x && x <= n && forall y in 0..x { kept_at::<K, V>(m0, m1, c, y) }
        decreases n - x
    {
        split_kept_at::<K, V>(m0, m1, c, s, rp, rb, x);
        x = x + 1;
    }
    m0.split_lens(m1, c, s, rp, rb);
    if m0.nodes[c].par == 0 {
        m0.split_at_p(m1, c, s, rp, rb);
    } else {
        m0.split_at_other(m1, c, s, rp, rb, 0);
    }
    assert forall y in 0..n { kept_at::<K, V>(m0, m1, c, y) } by {};
    assert m1.gk == m0.gk by {};
    assert m1.nodes[0].off == m0.nodes[0].off by {};
    assert m1.nodes[0].sz == m0.nodes[0].sz by {};
    assert m0.nodes.len() != 0 && m1.nodes.len() == m0.nodes.len() + 1 by {};
    assert 0 <= c && c < m0.nodes.len() by {};
}

lemma grow_at<K, V>(w: Work<K, V>, wg: Work<K, V>, c: *mut Leaf<K, V>, at: int, key: (K, V))
    requires at_node::<K, V>(&w, c, at, key) && w.ci == 0
    requires wg.ci == w.m.nodes.len() && wg.ex == wg.ci && wg.exat == w.exat && wg.ex2 == -1
    requires wg.m.nodes.len() == w.m.nodes.len() + 1 && wg.m.nodes[wg.ci].ptr == c
    requires wg.m.nodes[wg.ci].len == w.m.nodes[0].len && wg.m.nodes[wg.ci].keys == w.m.nodes[0].keys
    ensures at_node::<K, V>(&wg, c, at, key)
{}

lemma grow_edge<K, V>(w: Work<K, V>, wg: Work<K, V>, at: int, eb: usize)
    requires at_edge::<K, V>(&w, at, eb) && w.ci == 0
    requires wg.ci == w.m.nodes.len() && wg.m.nodes.len() == w.m.nodes.len() + 1
    requires wg.m.nodes[wg.ci].len == w.m.nodes[0].len && wg.m.nodes[wg.ci].edge == w.m.nodes[0].edge
    ensures at_edge::<K, V>(&wg, at, eb)
{}

lemma grow_root_at<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, pg: *mut Leaf<K, V>, rb: usize, h: int)
    requires m0.root_rel(m1, pg, rb) && m0.nodes[0].h + 1 == h && (pg as usize & 1) == 0 && pg != null && node_at::<
        K,
        V
    >(pg as usize) == pg
    ensures root_at::<K, V>(m1, pg as usize, h)
{
    m0.root_lens(m1, pg, rb);
    m0.root_split_at_root(m1, pg, rb);
}

lemma root_apart<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rp: *mut Leaf<K, V>,
    rb: usize,
    keep: *mut Leaf<K, V>,
)
    requires m0.root_rel(m1, rp, rb) && keep != rp && forall i in 0..m0.nodes.len() { m0.nodes[i].ptr != keep }
    ensures forall i in 0..m1.nodes.len() { m1.nodes[i].ptr != keep }
{
    m0.root_lens(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    let n = m0.nodes.len();
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n && forall q in 1..i { m1.nodes[q].ptr != keep }
        decreases n - i
    {
        m0.root_at_other(m1, rp, rb, i);
        i = i + 1;
    }
}

lemma leaf_no_kid<K, V>(m: &Model<(K, V), K, V>, p: int, i: int)
    requires m.wf_over(p) && m.nodes[p].h == 0 && 0 <= i && i < m.nodes.len()
    ensures m.nodes[i].par != p
{
    if i == p {
        assert m.up_ok(i) by {};
    } else if i == 0 {
        assert m.model_ok(0) && m.up_ok(0) by {};
    } else {
        assert m.model_ok(i) && m.up_ok(i) by {};
        m.up_of(i);
    }
}

lemma leaf_links<K, V>(w: Work<K, V>)
    requires w.m.wf_over(w.ex) && w.m.nodes[w.ex].h == 0
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) }
{
    let n = w.m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_link::<K, V>(&w.m, q) }
        decreases n - i
    {
        if !mem_link::<K, V>(&w.m, i) {
            leaf_no_kid::<K, V>(&w.m, w.ex, i);
            assert false by {};
        }
        i = i + 1;
    }
}

lemma par_hs<K, V>(m: &Model<(K, V), K, V>, c: int, x: int)
    requires m.wf_over(c) && 0 < x && x < m.nodes.len()
    ensures 0 <= m.nodes[x].par && m.nodes[x].par < m.nodes.len() && m.nodes[m.nodes[x].par].h == m.nodes[x].h + 1
{
    if x == c {
        assert m.up_ok(x) by {};
    } else {
        assert m.model_ok(x) && m.up_ok(x) by {};
    }
    m.up_of(x);
}

lemma path_step<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int, p: Seq<int>, k: int, d: int, q: int)
    requires 0 <= k && k < d && p.len() == d + 1 && p[k] == c && m0.nodes[c].h == k && 0 <= c && c < m0.nodes.len()
    requires m1.nodes.len() == m0.nodes.len() + 1
    requires forall j in k + 1..d + 1 { m0.path_at(p, j) }
    requires forall x in 0..m0.nodes.len() { kept_at::<K, V>(m0, m1, c, x) }
    requires q < 0 || 0 <= q && q < m0.nodes.len() && m0.nodes[q].h == d + 1 && m0.nodes[p[d]].par == q
    ensures forall j in k + 2..d + 1 { m1.path_at(p, j) }
    ensures q < 0 || m1.nodes[q].len == m0.nodes[q].len && m1.nodes[p[d]].par == q && m1.nodes[q].h == d + 1
{
    assert m0.path_at(p, k + 1) by {};
    let mut j: int = k + 2;
    while j < d + 1
        invariant k + 2 <= j && j <= d + 1 && forall t in k + 2..j { m1.path_at(p, t) }
        decreases d + 1 - j
    {
        assert m0.path_at(p, j) && m0.path_at(p, j - 1) by {};
        assert kept_at::<K, V>(m0, m1, c, p[j]) && kept_at::<K, V>(m0, m1, c, p[j - 1]) by {};
        assert m1.path_at(p, j) by {};
        j = j + 1;
    }
    if q >= 0 {
        assert m0.path_at(p, d) by {};
        assert kept_at::<K, V>(m0, m1, c, q) && kept_at::<K, V>(m0, m1, c, p[d]) by {};
    }
}

pub(module) lemma leaf_bits<K, V>(p: *mut Leaf<K, V>)
    requires (p as usize & 1) == 0 && p != null
    ensures p as usize < usize::MAX && node_at::<K, V>(p as usize + 1) == p && (p as usize + 1 & 1) == 1 && p as usize + 1 != 0
{}

pub(module) lemma in_bits<K, V>(p: *mut Leaf<K, V>)
    requires (p as usize & 1) == 0 && p != null
    ensures node_at::<K, V>(p as usize) == p && (p as usize & 1) == 0 && p as usize != 0
{}

lemma up_node<K, V>(w1: Work<K, V>, pn: *mut Leaf<K, V>, pi: int, k: (K, V), eb: usize)
    requires w1.ex == w1.ci && w1.ex2 == -1 && w1.exat == pi && 0 <= w1.ci && w1.ci < w1.m.nodes.len()
    requires w1.m.nodes[w1.ci].ptr == pn && w1.m.nodes[w1.ci].keys.len() == w1.m.nodes[w1.ci].len && 0 <= pi && pi < w1.m.nodes[w1.ci].len
    requires w1.m.nodes[w1.ci].keys[pi] == k && w1.m.nodes[w1.ci].edge.len() == w1.m.nodes[w1.ci].len + 1 && w1.m.nodes[w1.ci].edge[pi + 1] == eb
    ensures at_node::<K, V>(&w1, pn, pi, k) && at_edge::<K, V>(&w1, pi, eb)
{}

lemma at_open<K, V>(w: Work<K, V>, c: *mut Leaf<K, V>, at: int, key: (K, V))
    requires at_node::<K, V>(&w, c, at, key)
    ensures w.ex == w.ci && w.exat == at && w.ex2 == -1 && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    ensures 0 <= at && at < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys[at] == key
{}

lemma edge_open<K, V>(w: Work<K, V>, at: int, eb: usize)
    requires at_edge::<K, V>(&w, at, eb)
    ensures w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].edge[at + 1] == eb
{}

fn split_up_in<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
    e: Edge<K, V, A>,
) (Work<K, V>, K, V, usize, *mut Leaf<K, V>, usize)
    requires 0 < w.ci && w.m.wf_over(w.ci) && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<K, V>(&w, c, idx as int, (key, value)) && at_edge::<
        K,
        V
    >(&w, idx as int, e.bits)
    requires work_ok::<K, V, A>(&w)
    requires nheld::<K, V, A>(pr, 1) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    ensures |r| r.0.ex == w.m.nodes[w.ci].par && r.0.ci == r.0.ex && r.0.ex2 == -1
    ensures |r| r.0.m.wf_over(r.0.ci) && r.0.m.nodes[r.0.ex].len == w.m.nodes[r.0.ex].len + 1 && r.0.m.nodes[r.0.ex].h > 0
    ensures |r| split_kept::<K, V>(&w.m, &r.0.m, w.ci) && kept_all::<K, V>(&w.m, &r.0.m, w.ci) && work_ok::<K, V, A>(
        &r.0,
    )
    ensures |r| r.0.m.nodes.len() == w.m.nodes.len() + 1 && r.0.m.nodes[w.m.nodes.len()].ptr == pr && forall x in 0..w.m.nodes.len() {
        r.0.m.nodes[x].ptr == w.m.nodes[x].ptr
    }
    ensures |r| at_node::<K, V>(&r.0, r.4, r.5 as int, (r.1, r.2)) && at_edge::<K, V>(&r.0, r.5 as int, r.3)
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m)
    panics if false
{
    work_out::<K, V, A>(w);
    at_open::<K, V>(w, c, idx as int, (key, value));
    edge_open::<K, V>(w, idx as int, e.bits);
    ci_link::<K, V>(w);
    par_hs::<K, V>(&w.m, w.ci, w.ci);
    par_node::<K, V>(&w.m, w.ci);
    let pn = c.parent();
    let pi = c.parent_idx() as u16;
    in_bits::<K, V>(pr);
    let rb = pr as usize;
    w.m.parent_of(w.ci);
    assert w.m.over_ok(w.ci) && w.m.nodes[w.ci].keys.len() == CAPACITY as int + 1 by {};
    ghost let sc = w.ci;
    ghost let ss = split_s(idx as int);
    ghost let sm0 = w.m;
    ghost let sq = sm0.nodes[sc].par;
    ghost let se = sm0.nodes[sc].pidx;
    let mut w1 = w;
    ghost w1.m.nodes = sm0.nodes_split(sc, ss, pr, rb);
    ghost w1.ex = sq;
    ghost w1.exat = se;
    ghost w1.ex2 = -1;
    ghost w1.ci = sq;
    mk_split::<K, V>(&w, idx, pr, rb, &w1);
    let (k2, v2) = split_at_inner::<K, V, A>(w, w1, c, pr, rb, idx, key, value, e);
    split_up_facts::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb, w1.ci, w1.exat);
    up_node::<K, V>(w1, pn, pi as int, (k2, v2), rb);
    split_frame::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb);
    nodes_kept::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb);
    kept_all_in::<K, V>(&w.m, &w1.m, w.ci);
    assert forall i in 0..w1.m.nodes.len() { mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i) } by {};
    work_in::<K, V, A>(w1);
    return (w1, k2, v2, rb, pn, pi as usize);
}

fn split_up_leaf<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
) (Work<K, V>, K, V, usize, *mut Leaf<K, V>, usize)
    requires 0 < w.ci && w.m.wf_over(w.ci) && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h == 0
    requires w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<K, V>(&w, c, idx as int, (key, value))
    requires work_ok::<K, V, A>(&w)
    requires nheld::<K, V, A>(pr, 0) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    ensures |r| r.0.ex == w.m.nodes[w.ci].par && r.0.ci == r.0.ex && r.0.ex2 == -1
    ensures |r| r.0.m.wf_over(r.0.ci) && r.0.m.nodes[r.0.ex].len == w.m.nodes[r.0.ex].len + 1 && r.0.m.nodes[r.0.ex].h > 0
    ensures |r| split_kept::<K, V>(&w.m, &r.0.m, w.ci) && kept_all::<K, V>(&w.m, &r.0.m, w.ci) && work_ok::<K, V, A>(
        &r.0,
    )
    ensures |r| r.0.m.nodes.len() == w.m.nodes.len() + 1 && r.0.m.nodes[w.m.nodes.len()].ptr == pr && forall x in 0..w.m.nodes.len() {
        r.0.m.nodes[x].ptr == w.m.nodes[x].ptr
    }
    ensures |r| at_node::<K, V>(&r.0, r.4, r.5 as int, (r.1, r.2)) && at_edge::<K, V>(&r.0, r.5 as int, r.3)
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m)
    panics if false
{
    work_out::<K, V, A>(w);
    at_open::<K, V>(w, c, idx as int, (key, value));
    leaf_links::<K, V>(w);
    par_hs::<K, V>(&w.m, w.ci, w.ci);
    par_node::<K, V>(&w.m, w.ci);
    let pn = c.parent();
    let pi = c.parent_idx() as u16;
    leaf_bits::<K, V>(pr);
    let rb = pr as usize + 1;
    w.m.parent_of(w.ci);
    assert w.m.over_ok(w.ci) && w.m.nodes[w.ci].keys.len() == CAPACITY as int + 1 by {};
    ghost let sc = w.ci;
    ghost let ss = split_s(idx as int);
    ghost let sm0 = w.m;
    ghost let sq = sm0.nodes[sc].par;
    ghost let se = sm0.nodes[sc].pidx;
    let mut w1 = w;
    ghost w1.m.nodes = sm0.nodes_split(sc, ss, pr, rb);
    ghost w1.ex = sq;
    ghost w1.exat = se;
    ghost w1.ex2 = -1;
    ghost w1.ci = sq;
    mk_split::<K, V>(&w, idx, pr, rb, &w1);
    let (k2, v2) = split_at_leaf::<K, V, A>(w, w1, c, pr, rb, idx, key, value);
    split_up_facts::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb, w1.ci, w1.exat);
    up_node::<K, V>(w1, pn, pi as int, (k2, v2), rb);
    split_frame::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb);
    nodes_kept::<K, V>(&w.m, &w1.m, w.ci, split_s(idx as int), pr, rb);
    kept_all_in::<K, V>(&w.m, &w1.m, w.ci);
    stale_form::<K, V>(w1);
    work_in::<K, V, A>(w1);
    return (w1, k2, v2, rb, pn, pi as usize);
}

lemma kids_fit<K, V>(m: &Model<(K, V), K, V>, ci: int, at: int)
    requires m.wf_over(ci) && m.nodes[ci].h > 0 && m.nodes[ci].len <= CAPACITY as int && 0 <= at
    ensures m.model_wf() && forall j in at + 1..m.nodes[ci].len + 1 { kid_at::<K, V>(m, ci, j) }
    ensures forall i in 0..m.nodes.len() {
        m.nodes[i].par != ci || m.nodes[i].pidx < 0 || m.nodes[i].pidx >= m.nodes[ci].ch.len() || m.nodes[ci].ch[m.nodes[i].pidx] == i
    }
{
    m.over_wf(ci);
    m.wf_at(ci);
    kids_of::<K, V>(m, ci);
    ups_of::<K, V>(m, ci);
    assert forall i in 0..m.nodes.len() { m.up_ok(i) } by {};
    let n = m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            m.nodes[q].par != ci || m.nodes[q].pidx < 0 || m.nodes[q].pidx >= m.nodes[ci].ch.len() || m.nodes[ci].ch[m.nodes[q].pidx] == q
        }
        decreases n - i
    {
        if m.nodes[i].par == ci && i != 0 {
            assert m.up_ok(i) by {};
            m.up_of(i);
        } else if i == 0 {
            assert m.up_ok(0) by {};
        }
        i = i + 1;
    }
}

fn fit_up<K, V, A: Allocator>(w: Work<K, V>, c: *mut Leaf<K, V>, at: usize, key: K, value: V, e: Edge<K, V, A>)
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].h > 0 && w.m.nodes[w.ci].len <= CAPACITY as int
    requires at_node::<K, V>(&w, c, at as int, (key, value)) && at_edge::<K, V>(&w, at as int, e.bits) && work_ok::<
        K,
        V,
        A
    >(&w)
    ensures done_ok::<K, V, A>(&w.m)
    panics if false
{
    work_out::<K, V, A>(w);
    kids_fit::<K, V>(&w.m, w.ci, at as int);
    let mut w2 = w;
    ghost w2.slo = at as int + 1;
    same_work::<K, V, A>(w, w2);

    assert forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w2.m, i) || up_stale::<K, V>(&w2, i) || w2.m.nodes[i].par == w2.ci && w2.slo <= w2.m.nodes[i].pidx && w2.m.nodes[i].pidx < w2.m.nodes[w2.ci].len + 1
    } by {};
    fit_at_inner::<K, V, A>(w2, c, at, key, value, e);
    assert forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) } by {};
    work_map::<K, V, A>(&w.m);
    thin_def::<K, V>(&w.m, w.ci);
    done_in::<K, V, A>(&w.m);
}

lemma over_model<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, idx: int, kv: (K, V))
    requires m0.model_wf() && m0.nodes[0].off == 0 && 0 <= g && g < m0.nodes.len() && m0.nodes[g].h == 0
    requires m0.nodes[g].len == CAPACITY as int && 0 <= idx && idx <= m0.nodes[g].len && m0.filled(-1)
    requires m0.nodes[g].keys.len() == CAPACITY as int && 0 <= m0.nodes[g].off + idx && m0.nodes[g].off + idx <= m0.gk.len()
    requires m1.nodes == m0.nodes_ins(g, idx, kv, m0.nodes[g].off + idx, m0.nodes.len())
    requires m1.gk == m0.gk.take(m0.nodes[g].off + idx).push(kv).concat(m0.gk.skip(m0.nodes[g].off + idx))
    ensures m0.ins_rel(m1, g, idx, kv) && m0.same_shape(m1) && m0.same_ptrs_hs(m1)
    ensures wf_at::<K, V>(m1, g) && m1.filled(-1)
    ensures m1.nodes[g].len == CAPACITY as int + 1 && m1.nodes[g].keys.len() == m1.nodes[g].len && m1.nodes[g].keys[idx] == kv
    ensures m1.gk.len() == m0.gk.len() + 1 && m1.nodes[0].off == 0 && m1.nodes[0].sz == m0.nodes[0].sz + 1 && m1.nodes[g].off == m0.nodes[g].off
    ensures gk_ins::<K, V>(m1.gk, m0.gk, m0.nodes[g].off + idx, kv)
    ensures forall i in 0..m0.nodes.len() { i == g || m1.nodes[i].len == m0.nodes[i].len }
    ensures forall i in 0..m0.nodes.len() { i == g || m1.nodes[i].keys == m0.nodes[i].keys }
{
    m0.leaf_facts(g);
    let p = m0.nodes[g].off + idx;
    m0.ins_fold(m1, g, idx, kv);
    m0.ins_unfold(m1, g, idx, kv);
    m0.ins_get(m1, g, idx, kv, g);
    m0.ins_model(m1, g, idx, kv);
    wf_in::<K, V>(m1, g);
    ins_get::<(K, V)>(m0.nodes[g].keys, idx, kv);
    gk_ins_intro::<K, V>(m1.gk, m0.gk, p, kv);
    m0.ins_filled(m1, g, idx, kv, -1);
    assert m0.anc(g, g, m0.nodes[g].h) && m1.nodes[g].off == m0.nodes[g].off by {};
}

@opaque
spec fn kept_all<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int) bool {
    return forall x in 0..m0.nodes.len() { kept_at::<K, V>(m0, m1, c, x) };
}

lemma kept_all_in<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int)
    requires forall x in 0..m0.nodes.len() { kept_at::<K, V>(m0, m1, c, x) }
    ensures kept_all::<K, V>(m0, m1, c)
{}

lemma kept_all_out<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int)
    requires kept_all::<K, V>(m0, m1, c)
    ensures forall x in 0..m0.nodes.len() { kept_at::<K, V>(m0, m1, c, x) }
{}

spec fn done_ok<K, V, A: Allocator>(m: &Model<(K, V), K, V>) bool {
    return m.model_wf() && forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) } && m.filled(-1);
}

lemma done_in<K, V, A: Allocator>(m: &Model<(K, V), K, V>)
    requires m.model_wf() && forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) } && m.filled(-1)
    ensures done_ok::<K, V, A>(m)
{}

pub(module) lemma done_out<K, V, A: Allocator>(m: &Model<(K, V), K, V>)
    requires done_ok::<K, V, A>(m)
    ensures m.model_wf() && forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) } && m.filled(-1)
{}

spec fn work_ok<K, V, A: Allocator>(w: &Work<K, V>) bool {
    return pend_ok::<K, V, A>(w) && forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(w, i) } && forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(w, i)
    } && w.m.filled(thin_of::<K, V>(&w.m, w.ci));
}

@opaque
spec fn thin_of<K, V>(m: &Model<(K, V), K, V>, ci: int) int {
    return if 0 < ci && ci < m.nodes.len() && ci < m.nodes.len() && m.nodes[ci].len == CAPACITY as int + 1 && m.nodes[ci].par == 0 {
        0
    } else {
        -1
    };
}

lemma thin_def<K, V>(m: &Model<(K, V), K, V>, ci: int)
    ensures thin_of::<K, V>(m, ci) == if 0 < ci && ci < m.nodes.len() && ci < m.nodes.len() && m.nodes[ci].len == CAPACITY as int + 1 && m.nodes[ci].par == 0 {
        0
    } else {
        -1
    }
{}

lemma work_in<K, V, A: Allocator>(w: Work<K, V>)
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    requires w.m.filled(thin_of::<K, V>(&w.m, w.ci))
    ensures work_ok::<K, V, A>(&w)
{}

lemma work_out<K, V, A: Allocator>(w: Work<K, V>)
    requires work_ok::<K, V, A>(&w)
    ensures pend_ok::<K, V, A>(&w)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures w.m.filled(thin_of::<K, V>(&w.m, w.ci))
{}

@opaque
spec fn path_ok<K, V>(m: &Model<(K, V), K, V>, p: Seq<int>, lo: int, hi: int) bool {
    return forall j in lo..hi { m.path_at(p, j) };
}

lemma path_in<K, V>(m: &Model<(K, V), K, V>, p: Seq<int>, lo: int, hi: int)
    requires forall j in lo..hi { m.path_at(p, j) }
    ensures path_ok::<K, V>(m, p, lo, hi)
{}

lemma path_out<K, V>(m: &Model<(K, V), K, V>, p: Seq<int>, lo: int, hi: int)
    requires path_ok::<K, V>(m, p, lo, hi)
    ensures forall j in lo..hi { m.path_at(p, j) }
{}

spec fn grow_n(d: int, height: int) int {
    return if d == height {
        1
    } else {
        0
    };
}

spec fn at_node<K, V>(w: &Work<K, V>, c: *mut Leaf<K, V>, at: int, key: (K, V)) bool {
    return 0 <= w.ci && w.ci < w.m.nodes.len() && w.ex == w.ci && w.exat == at && w.ex2 == -1 && w.m.nodes[w.ci].ptr == c && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len && 0 <= at && at < w.m.nodes[w.ci].len && w.m.nodes[w.ci].keys[at] == key;
}

spec fn at_edge<K, V>(w: &Work<K, V>, at: int, eb: usize) bool {
    return 0 <= w.ci && w.ci < w.m.nodes.len() && 0 <= at && w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && at + 1 < w.m.nodes[w.ci].edge.len() && w.m.nodes[w.ci].edge[at + 1] == eb;
}

spec fn root_at<K, V>(m: &Model<(K, V), K, V>, rb: usize, h: int) bool {
    return m.nodes.len() != 0 && m.nodes[0].ptr == node_at::<K, V>(rb) && rb != 0 && (rb & 1) == 1 == (m.nodes[0].h == 0) && m.nodes[0].h == h && m.nodes[0].par == -1;
}

spec fn top_at<K, V>(m: &Model<(K, V), K, V>, p: Seq<int>, d: int, height: int) bool {
    return p.len() == d + 1 && 0 <= d && d <= height && 0 <= p[d] && p[d] < m.nodes.len() && (d == height ==> p[d] == 0) && (d < height ==> 0 <= m.nodes[p[d]].par && m.nodes[p[d]].par < m.nodes.len() && m.nodes[m.nodes[p[d]].par].h == d + 1 && m.nodes[m.nodes[p[d]].par].len < CAPACITY as int);
}

spec fn keys_kept<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>) bool {
    return m0.nodes.len() != 0 && m1.nodes.len() != 0 && m1.gk == m0.gk && m1.nodes[0].off == m0.nodes[0].off && m1.nodes[0].sz == m0.nodes[0].sz;
}

lemma kept_up<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    c: int,
    p: Seq<int>,
    k: int,
    d: int,
    height: int,
    rb: usize,
)
    requires 0 <= k && k < d && d <= height && p.len() == d + 1 && p[k] == c && m0.nodes[c].h == k && 0 < c && c < m0.nodes.len()
    requires m1.nodes.len() == m0.nodes.len() + 1
    requires path_ok::<K, V>(m0, p, k + 1, d + 1) && top_at::<K, V>(m0, p, d, height) && root_at::<K, V>(m0, rb, height)
    requires split_kept::<K, V>(m0, m1, c) && kept_all::<K, V>(m0, m1, c) && m1.nodes[m0.nodes[c].par].len == m0.nodes[m0.nodes[c].par].len + 1
    ensures path_ok::<K, V>(m1, p, k + 2, d + 1) && top_at::<K, V>(m1, p, d, height) && root_at::<K, V>(m1, rb, height)
    ensures keys_kept::<K, V>(m0, m1) && m0.path_at(p, k + 1) && m1.nodes[p[k + 1]].h == k + 1
    ensures p[k + 1] == m0.nodes[c].par && m1.nodes[p[k + 1]].len == CAPACITY as int + 1
{
    path_out::<K, V>(m0, p, k + 1, d + 1);
    kept_all_out::<K, V>(m0, m1, c);
    let q = if d < height {
        m0.nodes[p[d]].par
    } else {
        0 - 1
    };
    assert m0.path_at(p, d) by {};
    path_step::<K, V>(m0, m1, c, p, k, d, q);
    path_in::<K, V>(m1, p, k + 2, d + 1);
    assert m0.path_at(p, k + 1) by {};
    assert kept_at::<K, V>(m0, m1, c, 0) by {};
    assert kept_at::<K, V>(m0, m1, c, p[k + 1]) by {};
}

lemma par_node<K, V>(m: &Model<(K, V), K, V>, i: int)
    requires mem_link::<K, V>(m, i) && 0 <= m.nodes[i].par && m.nodes[i].par < m.nodes.len()
    ensures raw_parent(m.nodes[i].ptr) == m.nodes[m.nodes[i].par].ptr && raw_pidx(m.nodes[i].ptr) as int == m.nodes[i].pidx
{}

lemma ci_link<K, V>(w: Work<K, V>)
    requires w.m.wf_over(w.ci) && w.ex == w.ci && 0 < w.ci
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures mem_link::<K, V>(&w.m, w.ci)
{
    par_hs::<K, V>(&w.m, w.ci, w.ci);
    assert mem_link::<K, V>(&w.m, w.ci) || ex_stale::<K, V>(&w, w.ci) by {};
}

fn up_leaf<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
    pt: Path,
    d: usize,
    height: usize,
    rb: usize,
) (Work<K, V>, K, V, usize, *mut Leaf<K, V>, usize)
    requires 0 < d && d <= height && pt.p.len() == d as int + 1 && pt.p[0] == w.ci
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].h == 0 && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(&w, c, idx as int, (key, value))
    requires nheld::<K, V, A>(pr, 0) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires path_ok::<K, V>(&w.m, pt.p, 1, d as int + 1)
    requires top_at::<K, V>(&w.m, pt.p, d as int, height as int) && root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| r.0.ci == pt.p[1] && r.0.m.wf_over(r.0.ci) && r.0.m.nodes[r.0.ci].h == 1 && r.0.m.nodes[r.0.ci].len == CAPACITY as int + 1
    ensures |r| at_node::<K, V>(&r.0, r.4, r.5 as int, (r.1, r.2)) && at_edge::<K, V>(&r.0, r.5 as int, r.3)
    ensures |r| work_ok::<K, V, A>(&r.0) && path_ok::<K, V>(&r.0.m, pt.p, 2, d as int + 1)
    ensures |r| top_at::<K, V>(&r.0.m, pt.p, d as int, height as int) && root_at::<K, V>(&r.0.m, rb, height as int) && keys_kept::<
        K,
        V
    >(&w.m, &r.0.m)
    ensures |r| r.0.m.nodes.len() == w.m.nodes.len() + 1 && r.0.m.nodes[w.m.nodes.len()].ptr == pr && forall x in 0..w.m.nodes.len() {
        r.0.m.nodes[x].ptr == w.m.nodes[x].ptr
    }
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m)
    panics if false
{
    assert w.m.nodes[0].h == height as int && 0 < w.ci by {};
    let (w1, k1, v1, e1, pn, pi) = split_up_leaf::<K, V, A>(w, c, pr, idx, key, value);
    kept_up::<K, V>(&w.m, &w1.m, w.ci, pt.p, 0, d as int, height as int, rb);
    return (w1, k1, v1, e1, pn, pi);
}

fn up_inner<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    at: usize,
    key: K,
    value: V,
    eb: usize,
    pt: Path,
    k: usize,
    d: usize,
    height: usize,
    rb: usize,
) (Work<K, V>, K, V, usize, *mut Leaf<K, V>, usize)
    requires 0 < k && k < d && d <= height && pt.p.len() == d as int + 1 && pt.p[k as int] == w.ci
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].h == k as int && w.m.nodes[w.ci].len == CAPACITY as int + 1
    requires at_node::<K, V>(&w, c, at as int, (key, value)) && at_edge::<K, V>(&w, at as int, eb)
    requires nheld::<K, V, A>(pr, 1) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires path_ok::<K, V>(&w.m, pt.p, k as int + 1, d as int + 1)
    requires top_at::<K, V>(&w.m, pt.p, d as int, height as int) && root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| r.0.ci == pt.p[k as int + 1] && r.0.m.wf_over(r.0.ci) && r.0.m.nodes[r.0.ci].h == k as int + 1 && r.0.m.nodes[r.0.ci].len == CAPACITY as int + 1
    ensures |r| at_node::<K, V>(&r.0, r.4, r.5 as int, (r.1, r.2)) && at_edge::<K, V>(&r.0, r.5 as int, r.3)
    ensures |r| work_ok::<K, V, A>(&r.0) && path_ok::<K, V>(&r.0.m, pt.p, k as int + 2, d as int + 1)
    ensures |r| top_at::<K, V>(&r.0.m, pt.p, d as int, height as int) && root_at::<K, V>(&r.0.m, rb, height as int) && keys_kept::<
        K,
        V
    >(&w.m, &r.0.m)
    ensures |r| r.0.m.nodes.len() == w.m.nodes.len() + 1 && r.0.m.nodes[w.m.nodes.len()].ptr == pr && forall x in 0..w.m.nodes.len() {
        r.0.m.nodes[x].ptr == w.m.nodes[x].ptr
    }
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m)
    panics if false
{
    assert w.m.nodes[0].h == height as int && 0 < w.ci by {};
    let (w1, k1, v1, e1, pn, pi) = split_up_in::<K, V, A>(w, c, pr, at, key, value, Edge::<K, V, A> { bits: eb });
    kept_up::<K, V>(&w.m, &w1.m, w.ci, pt.p, k as int, d as int, height as int, rb);
    assert w1.ci == pt.p[k as int + 1] by {};
    assert w1.m.wf_over(w1.ci) by {};
    assert w1.m.nodes[w1.ci].h == k as int + 1 by {};
    assert w1.m.nodes[w1.ci].len == CAPACITY as int + 1 by {};
    assert w1.m.nodes[w1.ci].ptr == pn by {};
    assert at_node::<K, V>(&w1, pn, pi as int, (k1, v1)) by {};
    assert at_edge::<K, V>(&w1, pi as int, e1) by {};
    return (w1, k1, v1, e1, pn, pi);
}

lemma root_keep<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, c: int, rb: usize, h: int)
    requires split_kept::<K, V>(m0, m1, c) && kept_all::<K, V>(m0, m1, c) && root_at::<K, V>(m0, rb, h) && 0 < c
    ensures root_at::<K, V>(m1, rb, h) && keys_kept::<K, V>(m0, m1)
{
    kept_all_out::<K, V>(m0, m1, c);
    assert kept_at::<K, V>(m0, m1, c, 0) by {};
}

fn up_last<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    at: usize,
    key: K,
    value: V,
    eb: usize,
    pt: Path,
    d: usize,
    height: usize,
    rb: usize,
) Work<K, V>
    requires 0 < d && d < height && pt.p.len() == d as int + 1 && pt.p[d as int] == w.ci
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].h == d as int && w.m.nodes[w.ci].len == CAPACITY as int + 1
    requires at_node::<K, V>(&w, c, at as int, (key, value)) && at_edge::<K, V>(&w, at as int, eb)
    requires nheld::<K, V, A>(pr, 1) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires top_at::<K, V>(&w.m, pt.p, d as int, height as int) && root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| done_ok::<K, V, A>(&r.m)
    ensures |r| root_at::<K, V>(&r.m, rb, height as int) && keys_kept::<K, V>(&w.m, &r.m)
    ensures |r| pre_kept::<K, V>(&w.m, &r.m)
    panics if false
{
    assert w.m.nodes[0].h == height as int && 0 < w.ci by {};
    let (w1, k1, v1, e1, pn, pi) = split_up_in::<K, V, A>(w, c, pr, at, key, value, Edge::<K, V, A> { bits: eb });
    root_keep::<K, V>(&w.m, &w1.m, w.ci, rb, height as int);
    assert w1.m.nodes[w1.ci].len <= CAPACITY as int by {};
    fit_up::<K, V, A>(w1, pn, pi, k1, v1, Edge::<K, V, A> { bits: e1 });
    return w1;
}

fn up_last_leaf<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
    pt: Path,
    height: usize,
    rb: usize,
) Work<K, V>
    requires 0 < height && pt.p.len() == 1 && pt.p[0] == w.ci
    requires w.m.wf_over(w.ci) && w.m.nodes[w.ci].h == 0 && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(&w, c, idx as int, (key, value))
    requires nheld::<K, V, A>(pr, 0) && (pr as usize & 1) == 0 && pr != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires top_at::<K, V>(&w.m, pt.p, 0, height as int) && root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| done_ok::<K, V, A>(&r.m)
    ensures |r| root_at::<K, V>(&r.m, rb, height as int) && keys_kept::<K, V>(&w.m, &r.m)
    ensures |r| pre_kept::<K, V>(&w.m, &r.m)
    panics if false
{
    assert w.m.nodes[0].h == height as int && 0 < w.ci by {};
    let (w1, k1, v1, e1, pn, pi) = split_up_leaf::<K, V, A>(w, c, pr, idx, key, value);
    root_keep::<K, V>(&w.m, &w1.m, w.ci, rb, height as int);
    assert w1.m.nodes[w1.ci].len <= CAPACITY as int by {};
    fit_up::<K, V, A>(w1, pn, pi, k1, v1, Edge::<K, V, A> { bits: e1 });
    return w1;
}

fn root_grow<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pg: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    height: usize,
    rb: usize,
) Work<K, V>
    requires w.ci == 0 && w.ex == 0 && w.ex2 == -1 && w.m.wf_over(0) && w.m.nodes[0].len == CAPACITY as int + 1 && w.m.nodes[0].ptr == c
    requires nheld::<K, V, A>(pg, 1) && (pg as usize & 1) == 0 && pg != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pg
    }
    requires pr != pg && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != pr }
    requires work_ok::<K, V, A>(&w) && root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| 0 < r.ci && r.m.wf_over(r.ci) && r.m.nodes[r.ci].ptr == c && r.m.nodes[r.ci].h == height as int && r.m.nodes[r.ci].len == CAPACITY as int + 1
    ensures |r| r.ci == w.m.nodes.len() && r.ex == r.ci && r.exat == w.exat && r.ex2 == -1
    ensures |r| r.m.nodes.len() == w.m.nodes.len() + 1 && r.m.nodes[r.ci].len == w.m.nodes[0].len && r.m.nodes[r.ci].keys == w.m.nodes[0].keys && r.m.nodes[r.ci].edge == w.m.nodes[0].edge
    ensures |r| work_ok::<K, V, A>(&r) && forall i in 0..r.m.nodes.len() { r.m.nodes[i].ptr != pr }
    ensures |r| r.m.nodes[r.ci].par == 0 && r.m.nodes[0].len == 0
    ensures |r| root_at::<K, V>(&r.m, pg as usize, height as int + 1) && keys_kept::<K, V>(&w.m, &r.m)
    ensures |r| pre_kept::<K, V>(&w.m, &r.m) && r.m.nodes[r.ci].off == w.m.nodes[0].off
    panics if false
{
    work_out::<K, V, A>(w);
    thin_def::<K, V>(&w.m, w.ci);
    let wg = grow_root::<K, V, A>(w, c, rb, pg);
    w.m.root_model(&wg.m, pg, rb);
    w.m.root_lens(&wg.m, pg, rb);
    w.m.root_split_at_root(&wg.m, pg, rb);
    w.m.root_at_n(&wg.m, pg, rb);
    thin_def::<K, V>(&wg.m, wg.ci);
    work_in::<K, V, A>(wg);
    w.m.root_unfold(&wg.m, pg, rb);
    pre_root::<K, V>(&w.m, &wg.m, pg, rb);
    root_apart::<K, V>(&w.m, &wg.m, pg, rb, pr);
    in_bits::<K, V>(pg);
    grow_root_at::<K, V>(&w.m, &wg.m, pg, rb, height as int + 1);
    return wg;
}

pub(module) fn up_root<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pg: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    at: usize,
    key: K,
    value: V,
    eb: usize,
    height: usize,
    rb: usize,
) Work<K, V>
    requires w.ci == 0 && 0 < height && w.m.wf_over(0) && w.m.nodes[0].len == CAPACITY as int + 1
    requires at_node::<K, V>(&w, c, at as int, (key, value)) && at_edge::<K, V>(&w, at as int, eb)
    requires nheld::<K, V, A>(pg, 1) && (pg as usize & 1) == 0 && pg != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pg
    }
    requires nheld::<K, V, A>(pr, 1) && (pr as usize & 1) == 0 && pr != null && pr != pg && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires root_at::<K, V>(&w.m, rb, height as int)
    ensures |r| done_ok::<K, V, A>(&r.m)
    ensures |r| root_at::<K, V>(&r.m, pg as usize, height as int + 1) && keys_kept::<K, V>(&w.m, &r.m)
    ensures |r| pre_kept::<K, V>(&w.m, &r.m)
    panics if false
{
    at_open::<K, V>(w, c, at as int, (key, value));
    let wg = root_grow::<K, V, A>(w, c, pg, pr, height, rb);
    grow_at::<K, V>(w, wg, c, at as int, (key, value));
    grow_edge::<K, V>(w, wg, at as int, eb);
    let (w1, k1, v1, e1, pn, pi) = split_up_in::<K, V, A>(wg, c, pr, at, key, value, Edge::<K, V, A> { bits: eb });
    pre_trans::<K, V>(&w.m, &wg.m, &w1.m);
    root_keep::<K, V>(&wg.m, &w1.m, wg.ci, pg as usize, height as int + 1);
    assert w1.ci == 0 by {};
    assert w1.m.nodes[w1.ci].len <= CAPACITY as int by {};
    fit_up::<K, V, A>(w1, pn, pi, k1, v1, Edge::<K, V, A> { bits: e1 });
    return w1;
}

fn up_root_leaf<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    pg: *mut Leaf<K, V>,
    pr: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
    rb: usize,
) Work<K, V>
    requires w.ci == 0 && w.m.wf_over(0) && w.m.nodes[0].h == 0 && w.m.nodes[0].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(&w, c, idx as int, (key, value))
    requires nheld::<K, V, A>(pg, 1) && (pg as usize & 1) == 0 && pg != null && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pg
    }
    requires nheld::<K, V, A>(pr, 0) && (pr as usize & 1) == 0 && pr != null && pr != pg && forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].ptr != pr
    }
    requires work_ok::<K, V, A>(&w)
    requires root_at::<K, V>(&w.m, rb, 0)
    ensures |r| done_ok::<K, V, A>(&r.m)
    ensures |r| root_at::<K, V>(&r.m, pg as usize, 1) && keys_kept::<K, V>(&w.m, &r.m)
    ensures |r| pre_kept::<K, V>(&w.m, &r.m) && w.m.nodes.len() < r.m.nodes.len() && r.m.nodes[w.m.nodes.len()].ptr == w.m.nodes[0].ptr && r.m.nodes[w.m.nodes.len()].h == w.m.nodes[0].h && r.m.nodes[w.m.nodes.len()].off == w.m.nodes[0].off
    panics if false
{
    at_open::<K, V>(w, c, idx as int, (key, value));
    let wg = root_grow::<K, V, A>(w, c, pg, pr, 0, rb);
    grow_at::<K, V>(w, wg, c, idx as int, (key, value));
    let (w1, k1, v1, e1, pn, pi) = split_up_leaf::<K, V, A>(wg, c, pr, idx, key, value);
    pre_trans::<K, V>(&w.m, &wg.m, &w1.m);
    root_keep::<K, V>(&wg.m, &w1.m, wg.ci, pg as usize, 1);
    assert w1.ci == 0 by {};
    assert w1.m.nodes[w1.ci].len <= CAPACITY as int by {};
    fit_up::<K, V, A>(w1, pn, pi, k1, v1, Edge::<K, V, A> { bits: e1 });
    return w1;
}

pub(module) const SPARES: usize = 64;

// Ghost sequence of pre-allocated spare `Leaf`/`Internal` pointers held before an infallible insert split.
pub(module) struct Spares<K, V> {
    pub(module) ghost s: Seq<*mut Leaf<K, V>>,
}

pub(module) fn spare_arr<K, V, A: Allocator>(alloc: &mut A, a: &mut [*mut Leaf<K, V>; SPARES], k: usize, w: Work<K, V>) Spares<
    K,
    V
>
    requires k < SPARES && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    ensures |r| r.s.len() == k as int + 1 && forall j in 0..k as int + 1 { (*a)[j as usize] == r.s[j] }
    ensures |r| forall j in 0..r.s.len() as int { spare_k::<K, V, A>(r.s, j) && nheld::<K, V, A>(r.s[j], spare_h(j)) }
    ensures |r| w.m.spares_ok(r.s, 0)
    panics if false
{
    let mut sp = Spares::<K, V> {};
    let n0 = spare_leaf::<K, V, A>(alloc);
    assert forall x in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, x) && w.m.nodes[x].ptr != n0 } by {};
    (*a)[0] = n0;
    ghost sp.s = Seq::<*mut Leaf<K, V>>::empty().push(n0);
    let mut i: usize = 0;
    while i < k
        invariant i <= k && sp.s.len() == i as int + 1 && forall j in 0..i as int + 1 { (*a)[j as usize] == sp.s[j] }
        invariant forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
        invariant forall j in 0..i as int + 1 { forall x in 0..w.m.nodes.len() { w.m.nodes[x].ptr != sp.s[j] } }
        invariant forall j in 0..i as int + 1 { spare_k::<K, V, A>(sp.s, j) }
        invariant forall j in 0..i as int + 1 { nheld::<K, V, A>(sp.s[j], spare_h(j)) }
        invariant forall a2 in 0..i as int + 1 { forall b in 0..a2 { sp.s[b] != sp.s[a2] } }
        decreases k - i
    {
        ghost let o = sp.s;
        let n = spare_in::<K, V, A>(alloc);
        assert forall x in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, x) && w.m.nodes[x].ptr != n } by {};
        assert forall j in 0..i as int + 1 { o[j] != n } by {};
        (*a)[i + 1] = n;
        ghost sp.s = o.push(n);
        assert forall j in 0..i as int + 1 { sp.s[j] == o[j] } && sp.s[i as int + 1] == n by {};
        assert spare_k::<K, V, A>(sp.s, i as int + 1) && forall b in 0..i as int + 1 { sp.s[b] != sp.s[i as int + 1] } by {};
        spare_keep::<K, V, A>(o, sp.s, i as int + 1);
        spare_ext::<K, V, A>(sp.s, i as int + 1);
        assert forall j in 0..i as int + 2 { nheld::<K, V, A>(sp.s[j], spare_h(j)) } by {};
        apart_ext::<K, V>(o, sp.s, &w.m, i as int + 1);
        i += 1;
    }
    spare_done::<K, V, A>(sp.s, &w.m, i as int, k as int);
    assert forall j in 0..sp.s.len() as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) } by {};
    w.m.apart_arr(sp.s, k as int);
    return sp;
}

spec fn step_ok<K, V, A: Allocator>(
    w: &Work<K, V>,
    c: *mut Leaf<K, V>,
    at: int,
    key: (K, V),
    eb: usize,
    pt: Path,
    k: int,
    d: int,
    height: int,
    rb: usize,
) bool {
    return 0 <= k && k < pt.p.len() && 0 <= w.ci && w.ci < w.m.nodes.len() && wf_at::<K, V>(&w.m, w.ci) && w.ci == pt.p[k] && w.m.nodes[w.ci].h == k && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(w, c, at, key) && at_edge::<K, V>(w, at, eb) && work_ok::<K, V, A>(w) && path_ok::<K, V>(&w.m, pt.p, k + 1, d + 1) && top_at::<
        K,
        V
    >(&w.m, pt.p, d, height) && root_at::<K, V>(&w.m, rb, height);
}

lemma step_in<K, V, A: Allocator>(
    w: &Work<K, V>,
    c: *mut Leaf<K, V>,
    at: int,
    key: (K, V),
    eb: usize,
    pt: Path,
    k: int,
    d: int,
    height: int,
    rb: usize,
)
    requires 0 <= k && k < pt.p.len() && 0 <= w.ci && w.ci < w.m.nodes.len() && wf_at::<K, V>(&w.m, w.ci) && w.ci == pt.p[k] && w.m.nodes[w.ci].h == k && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(w, c, at, key) && at_edge::<K, V>(w, at, eb) && work_ok::<K, V, A>(w) && path_ok::<K, V>(&w.m, pt.p, k + 1, d + 1) && top_at::<
        K,
        V
    >(&w.m, pt.p, d, height) && root_at::<K, V>(&w.m, rb, height)
    ensures step_ok::<K, V, A>(w, c, at, key, eb, pt, k, d, height, rb)
{}

lemma step_out<K, V, A: Allocator>(
    w: &Work<K, V>,
    c: *mut Leaf<K, V>,
    at: int,
    key: (K, V),
    eb: usize,
    pt: Path,
    k: int,
    d: int,
    height: int,
    rb: usize,
)
    requires step_ok::<K, V, A>(w, c, at, key, eb, pt, k, d, height, rb)
    ensures 0 <= k && k < pt.p.len() && 0 <= w.ci && w.ci < w.m.nodes.len() && wf_at::<K, V>(&w.m, w.ci) && w.ci == pt.p[k] && w.m.nodes[w.ci].h == k && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(w, c, at, key) && at_edge::<K, V>(w, at, eb) && work_ok::<K, V, A>(w) && path_ok::<K, V>(&w.m, pt.p, k + 1, d + 1) && top_at::<
        K,
        V
    >(&w.m, pt.p, d, height) && root_at::<K, V>(&w.m, rb, height)
{}

pub(module) fn up_from<K, V, A: Allocator>(
    w: Work<K, V>,
    c: *mut Leaf<K, V>,
    sv: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    at: usize,
    key: K,
    value: V,
    eb: usize,
    pt: Path,
    k: usize,
    d: usize,
    height: usize,
    rb: usize,
) (Work<K, V>, usize, usize)
    requires sp.s.len() <= SPARES as int && forall j in 0..sp.s.len() as int { (*sv)[j as usize] == sp.s[j] }
    requires 0 < k && k <= d && d <= height && height < usize::MAX && pt.p.len() == d as int + 1
    requires step_ok::<K, V, A>(&w, c, at as int, (key, value), eb, pt, k as int, d as int, height as int, rb)
    requires sp.s.len() == d as int + 1 + grow_n(d as int, height as int)
    requires forall j in k as int..sp.s.len() as int {
        spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j))
    }
    requires w.m.spares_ok(sp.s, k as int)
    ensures |r| done_ok::<K, V, A>(&r.0.m) && root_at::<K, V>(&r.0.m, r.1, r.2 as int) && keys_kept::<K, V>(
        &w.m,
        &r.0.m,
    )
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m)
    panics if false
    decreases d - k
{
    step_out::<K, V, A>(&w, c, at as int, (key, value), eb, pt, k as int, d as int, height as int, rb);
    wf_out::<K, V>(&w.m, w.ci);
    let pr = (*sv)[k];
    assert spare_k::<K, V, A>(sp.s, k as int) && nheld::<K, V, A>(pr, 1) by {};
    w.m.spare_get(sp.s, k as int, k as int);
    if k == d {
        if d == height {
            let pg = (*sv)[d + 1];
            assert spare_k::<K, V, A>(sp.s, d as int + 1) && nheld::<K, V, A>(pg, 1) by {};
            w.m.spare_get(sp.s, k as int, d as int + 1);
            assert w.ci == 0 by {};
            let wr = up_root::<K, V, A>(w, c, pg, pr, at, key, value, eb, d, rb);
            return (wr, pg as usize, height + 1);
        }
        let wl = up_last::<K, V, A>(w, c, pr, at, key, value, eb, pt, d, height, rb);
        return (wl, rb, height);
    }
    w.m.spare_rest(sp.s, k as int);
    let (w2, k2, v2, e2, c2, a2) = up_inner::<K, V, A>(w, c, pr, at, key, value, eb, pt, k, d, height, rb);
    w.m.apart_push_node(&w2.m, sp.s, k as int);
    wf_in::<K, V>(&w2.m, w2.ci);
    step_in::<K, V, A>(&w2, c2, a2 as int, (k2, v2), e2, pt, k as int + 1, d as int, height as int, rb);
    let (wr, rr, hr) = up_from::<K, V, A>(w2, c2, sv, sp, a2, k2, v2, e2, pt, k + 1, d, height, rb);
    pre_trans::<K, V>(&w.m, &w2.m, &wr.m);
    return (wr, rr, hr);
}

lemma path_keep<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, t: Seq<int>, lo: int, hi: int, g: int)
    requires 1 <= lo && m0.same_shape(m1) && 0 <= g && g < m0.nodes.len() && m0.nodes[g].h == 0 && forall i in 0..m0.nodes.len() {
        i == g || m1.nodes[i].len == m0.nodes[i].len
    }
    requires forall j in lo..hi { m0.path_at(t, j) }
    ensures forall j in lo..hi { m1.path_at(t, j) }
{
    let mut j = lo;
    while j < hi
        invariant lo <= j && (j <= hi || hi < lo) && forall q in lo..j { m1.path_at(t, q) }
        decreases hi - j
    {
        assert m0.path_at(t, j) by {};
        m0.same_shape_at(m1, t[j]);
        m0.same_shape_at(m1, t[j - 1]);
        assert t[j] != g by {};
        j = j + 1;
    }
}

lemma top_keep<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, p: Seq<int>, d: int, height: int, g: int)
    requires top_at::<K, V>(m0, p, d, height) && m0.same_shape(m1)
    requires 0 <= g && g < m0.nodes.len() && m0.nodes[g].h == 0
    requires forall i in 0..m0.nodes.len() { i == g || m1.nodes[i].len == m0.nodes[i].len }
    ensures top_at::<K, V>(m1, p, d, height)
{
    m0.same_shape_at(m1, 0);
    m0.same_shape_at(m1, p[d]);
    if d < height {
        m0.same_shape_at(m1, m0.nodes[p[d]].par);
        assert m0.nodes[m0.nodes[p[d]].par].h == d + 1 && m0.nodes[p[d]].par != g by {};
    }
}

fn insert_steps<K, V, A: Allocator>(
    w: Work<K, V>,
    leaf: *mut Leaf<K, V>,
    sv: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    idx: usize,
    key: K,
    value: V,
    pt: Path,
    d: usize,
    height: usize,
    rb: usize,
) (Work<K, V>, usize, usize)
    requires sp.s.len() <= SPARES as int && forall j in 0..sp.s.len() as int { (*sv)[j as usize] == sp.s[j] }
    requires d <= height && height < usize::MAX && pt.p.len() == d as int + 1 && pt.p[0] == w.ci
    requires wf_at::<K, V>(&w.m, w.ci) && w.m.nodes[w.ci].h == 0 && w.m.nodes[w.ci].len == CAPACITY as int + 1 && at_node::<
        K,
        V
    >(&w, leaf, idx as int, (key, value))
    requires work_ok::<K, V, A>(&w) && forall j in 1..d as int + 1 { w.m.path_at(pt.p, j) }
    requires top_at::<K, V>(&w.m, pt.p, d as int, height as int) && root_at::<K, V>(&w.m, rb, height as int)
    requires sp.s.len() == d as int + 1 + grow_n(d as int, height as int)
    requires forall j in 0..sp.s.len() as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    requires w.m.spares_ok(sp.s, 0)
    ensures |r| done_ok::<K, V, A>(&r.0.m) && root_at::<K, V>(&r.0.m, r.1, r.2 as int) && keys_kept::<K, V>(
        &w.m,
        &r.0.m,
    )
    ensures |r| pre_kept::<K, V>(&w.m, &r.0.m) && (height != 0 || w.m.nodes.len() < r.0.m.nodes.len() && r.0.m.nodes[w.m.nodes.len()].ptr == w.m.nodes[0].ptr && r.0.m.nodes[w.m.nodes.len()].h == w.m.nodes[0].h && r.0.m.nodes[w.m.nodes.len()].off == w.m.nodes[0].off)
    panics if false
{
    let pr = (*sv)[0];
    assert spare_k::<K, V, A>(sp.s, 0) && nheld::<K, V, A>(pr, 0) by {};
    w.m.spare_get(sp.s, 0, 0);
    wf_out::<K, V>(&w.m, w.ci);
    if d == 0 {
        if height == 0 {
            let pg = (*sv)[1];
            assert spare_k::<K, V, A>(sp.s, 1) && nheld::<K, V, A>(pg, 1) by {};
            w.m.spare_get(sp.s, 0, 1);
            assert w.ci == 0 by {};
            let wr = up_root_leaf::<K, V, A>(w, leaf, pg, pr, idx, key, value, rb);
            return (wr, pg as usize, 1);
        }
        let wl = up_last_leaf::<K, V, A>(w, leaf, pr, idx, key, value, pt, height, rb);
        return (wl, rb, height);
    }
    w.m.spare_rest(sp.s, 0);
    path_in::<K, V>(&w.m, pt.p, 1, d as int + 1);
    let (w1, k1, v1, e1, c1, a1) = up_leaf::<K, V, A>(w, leaf, pr, idx, key, value, pt, d, height, rb);
    w.m.apart_push_node(&w1.m, sp.s, 0);
    wf_in::<K, V>(&w1.m, w1.ci);
    step_in::<K, V, A>(&w1, c1, a1 as int, (k1, v1), e1, pt, 1, d as int, height as int, rb);
    let (wr, rr, hr) = up_from::<K, V, A>(w1, c1, sv, sp, a1, k1, v1, e1, pt, 1, d, height, rb);
    pre_trans::<K, V>(&w.m, &w1.m, &wr.m);
    return (wr, rr, hr);
}

lemma over_prep<K, V, A: Allocator>(
    w0: Work<K, V>,
    w: Work<K, V>,
    leaf: *mut Leaf<K, V>,
    sp: Spares<K, V>,
    idx: int,
    kv: (K, V),
    pt: Path,
    d: int,
    height: int,
    rb: usize,
)
    requires w0.kv.len() == 1 && w0.kv[0] == kv && w0.ex == -1 && w0.ex2 == -1
    requires w0.m.model_wf() && w0.m.nodes[0].off == 0 && forall i in 0..w0.m.nodes.len() {
        held_m::<K, V, A>(&w0.m, i)
    }
    requires 0 <= w0.ci && w0.ci < w0.m.nodes.len() && w0.m.nodes[w0.ci].ptr == leaf && w0.m.nodes[w0.ci].h == 0 && w0.m.filled(
        -1,
    )
    requires w0.m.nodes[w0.ci].len == CAPACITY as int && 0 <= idx && idx <= CAPACITY as int && root_at::<K, V>(
        &w0.m,
        rb,
        height,
    )
    requires 0 <= d && d <= height && pt.p.len() == d + 1 && pt.p[0] == w0.ci
    requires forall j in 0..d + 1 { w0.m.path_at(pt.p, j) } && top_at::<K, V>(&w0.m, pt.p, d, height)
    requires w0.m.spares_ok(sp.s, 0)
    requires w.ci == w0.ci && w.kv == w0.kv && w.ex == w0.ci && w.exat == idx && w.ex2 == -1 && w.exat2 == 0 && w.slo == 0
    requires w.m.nodes == w0.m.nodes_ins(w0.ci, idx, kv, w0.m.nodes[w0.ci].off + idx, w0.m.nodes.len())
    requires w.m.gk == w0.m.gk.take(w0.m.nodes[w0.ci].off + idx).push(kv).concat(
        w0.m.gk.skip(w0.m.nodes[w0.ci].off + idx),
    )
    ensures wf_at::<K, V>(&w.m, w.ci) && w.m.nodes[w.ci].h == 0 && w.m.nodes[w.ci].len == CAPACITY as int + 1
    ensures at_node::<K, V>(&w, leaf, idx, kv) && work_ok::<K, V, A>(&w) && root_at::<K, V>(&w.m, rb, height)
    ensures forall j in 1..d + 1 { w.m.path_at(pt.p, j) } && top_at::<K, V>(&w.m, pt.p, d, height) && w.m.spares_ok(
        sp.s,
        0,
    )
    ensures w.m.gk.len() == w0.m.gk.len() + 1 && w.m.nodes[0].off == 0 && w.m.nodes[0].sz == w0.m.nodes[0].sz + 1
    ensures gk_ins::<K, V>(w.m.gk, w0.m.gk, w0.m.nodes[w0.ci].off + idx, kv)
    ensures w0.m.same_shape(&w.m) && w0.m.same_ptrs_hs(&w.m) && w.m.nodes[w0.ci].off == w0.m.nodes[w0.ci].off && w0.m.nodes[w0.ci].h == 0
{
    let g = w0.ci;
    w0.m.spares_distinct(sp.s);
    w0.m.leaf_facts(g);
    over_model::<K, V>(&w0.m, &w.m, g, idx, kv);
    pend_of::<K, V, A>(&w0.m, &w.m, g, idx, kv);
    map_work::<K, V, A>(&w0.m, w, g);
    path_keep::<K, V>(&w0.m, &w.m, pt.p, 1, d + 1, g);
    w.m.fill_wide(thin_of::<K, V>(&w.m, w.ci));
    work_in::<K, V, A>(w);
    w0.m.same_shape_ptrs_pars(&w.m);
    w0.m.apart_same(&w.m, sp.s, 0);
    top_keep::<K, V>(&w0.m, &w.m, pt.p, d, height, g);
    w0.m.same_shape_at(&w.m, 0);
    w0.m.same_shape_at(&w.m, g);
}

fn insert_over<K, V, A: Allocator>(
    w0: Work<K, V>,
    leaf: *mut Leaf<K, V>,
    sv: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    idx: usize,
    key: K,
    value: V,
    pt: Path,
    d: usize,
    height: usize,
    rb: usize,
) (Work<K, V>, usize, usize)
    requires w0.kv.len() == 1 && w0.kv[0] == (key, value)
    requires height < SPARES - 1 && w0.ex == -1 && w0.ex2 == -1
    requires w0.m.model_wf() && w0.m.nodes[0].off == 0 && forall i in 0..w0.m.nodes.len() {
        held_m::<K, V, A>(&w0.m, i)
    }
    requires 0 <= w0.ci && w0.ci < w0.m.nodes.len() && w0.m.nodes[w0.ci].ptr == leaf && w0.m.nodes[w0.ci].h == 0 && w0.m.filled(
        -1,
    )
    requires w0.m.nodes[w0.ci].len == CAPACITY as int && idx as int <= CAPACITY as int && root_at::<K, V>(
        &w0.m,
        rb,
        height as int,
    )
    requires d <= height && pt.p.len() == d as int + 1 && pt.p[0] == w0.ci
    requires forall j in 0..d as int + 1 { w0.m.path_at(pt.p, j) }
    requires top_at::<K, V>(&w0.m, pt.p, d as int, height as int)
    requires sp.s.len() == d as int + 1 + grow_n(d as int, height as int)
    requires sp.s.len() <= SPARES as int && forall j in 0..sp.s.len() as int { (*sv)[j as usize] == sp.s[j] }
    requires forall j in 0..sp.s.len() as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    requires w0.m.spares_ok(sp.s, 0)
    ensures |r| done_ok::<K, V, A>(&r.0.m) && root_at::<K, V>(&r.0.m, r.1, r.2 as int)
    ensures |r| r.0.m.gk.len() == w0.m.gk.len() + 1 && r.0.m.nodes[0].off == 0 && r.0.m.nodes[0].sz == w0.m.nodes[0].sz + 1
    ensures |r| gk_ins::<K, V>(r.0.m.gk, w0.m.gk, w0.m.nodes[w0.ci].off + idx as int, w0.kv[0])
    ensures |r| leaf_kept::<K, V>(&w0.m, &r.0.m, w0.ci)
    panics if false
{
    ghost let g = w0.ci;
    w0.m.leaf_facts(g);
    ghost let p = w0.m.nodes[g].off + idx as int;
    ghost let n = w0.m.nodes.len();
    let mut w = w0;
    ghost w.m.nodes = w0.m.nodes_ins(g, idx as int, w0.kv[0], p, n);
    ghost w.m.gk = w0.m.gk.take(p).push(w0.kv[0]).concat(w0.m.gk.skip(p));
    ghost w.ex = g;
    ghost w.exat = idx as int;
    ghost w.ex2 = -1;
    ghost w.exat2 = 0;
    ghost w.slo = 0;
    over_prep::<K, V, A>(w0, w, leaf, sp, idx as int, w0.kv[0], pt, d as int, height as int, rb);
    ghost let gk1 = w.m.gk;
    let (wr, rr, hr) = insert_steps::<K, V, A>(w, leaf, sv, sp, idx, key, value, pt, d, height, rb);
    assert wr.m.gk == gk1 by {};
    assert g != 0 || height == 0 by {};
    leaf_kept_in::<K, V>(&w0.m, &w.m, &wr.m, g);
    return (wr, rr, hr);
}

pub(module) fn insert_work<K, V, A: Allocator>(
    w0: Work<K, V>,
    alloc: &mut A,
    leaf: *mut Leaf<K, V>,
    idx: usize,
    key: K,
    value: V,
    height: usize,
    rb: usize,
) (Work<K, V>, usize, usize)
    requires w0.kv.len() == 1 && w0.kv[0] == (key, value)
    requires height < SPARES - 1 && w0.ex == -1 && w0.ex2 == -1
    requires w0.m.model_wf() && w0.m.nodes[0].off == 0 && forall i in 0..w0.m.nodes.len() {
        held_m::<K, V, A>(&w0.m, i)
    }
    requires 0 <= w0.ci && w0.ci < w0.m.nodes.len() && w0.m.nodes[w0.ci].ptr == leaf && w0.m.nodes[w0.ci].h == 0 && w0.m.filled(
        -1,
    )
    requires w0.m.nodes[w0.ci].len == CAPACITY as int && idx as int <= CAPACITY as int && root_at::<K, V>(
        &w0.m,
        rb,
        height as int,
    )
    ensures |r| done_ok::<K, V, A>(&r.0.m) && root_at::<K, V>(&r.0.m, r.1, r.2 as int)
    ensures |r| r.0.m.gk.len() == w0.m.gk.len() + 1 && r.0.m.nodes[0].off == 0 && r.0.m.nodes[0].sz == w0.m.nodes[0].sz + 1
    ensures |r| gk_ins::<K, V>(r.0.m.gk, w0.m.gk, w0.m.nodes[w0.ci].off + idx as int, w0.kv[0])
    ensures |r| leaf_kept::<K, V>(&w0.m, &r.0.m, w0.ci)
    panics if false
{
    let pa = Path {};
    let (d, _top, pt) = full_path_w::<K, V, A>(w0, height, leaf, pa);
    let k = if d == height {
        d + 1
    } else {
        d
    };
    let z: *mut Leaf<K, V> = null;
    let mut sv = [z; SPARES];
    let sp = spare_arr::<K, V, A>(alloc, &mut sv, k, w0);
    return insert_over::<K, V, A>(w0, leaf, &mut sv, sp, idx, key, value, pt, d, height, rb);
}
