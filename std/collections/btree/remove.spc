// B-tree leaf removal, successor swap, and local borrow/merge helpers.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::collections::btree::model_rebalance as *;
import std::collections::btree::model_split as *;
import std::collections::btree::insert as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

// Ghost state for B-tree removal and underflow repair: tracks the sole possibly-underfull node `z`,
// active parent/child indices (`ci`, `cx`, `cy`), and optional live gap cursor `(gf, gp)`.
pub(module) struct Rem<K, V> {
    pub(module) ghost m: Model<(K, V), K, V>,
    pub(module) ghost z: int,
    pub(module) ghost ci: int,
    pub(module) ghost cx: int,
    pub(module) ghost cy: int,
    pub(module) ghost gf: int,
    pub(module) ghost gp: int,
}

pub(module) spec fn leaf_gap<K, V>(m: &Model<(K, V), K, V>, gf: int, gl: *mut Leaf<K, V>, gi: int, p: int) bool {
    return 0 <= gf && gf < m.nodes.len() && m.nodes[gf].ptr == gl && m.nodes[gf].h == 0 && 0 <= gi && gi <= m.nodes[gf].len && m.nodes[gf].off + gi == p;
}

pub(module) spec fn rm_ok<K, V, A: Allocator>(w: &Rem<K, V>) bool {
    return w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && w.m.filled(w.z);
}

pub(module) lemma rm_out<K, V, A: Allocator>(w: &Rem<K, V>)
    requires rm_ok::<K, V, A>(w)
    ensures w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && w.m.filled(w.z)
{}

pub(module) lemma rm_in<K, V, A: Allocator>(w: &Rem<K, V>)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && w.m.filled(w.z)
    ensures rm_ok::<K, V, A>(w)
{}

lemma swap_other_keys<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    g: int,
    idx: int,
    q: int,
)
    requires 0 <= g && g < m0.nodes.len() && 0 <= idx && idx < m0.nodes[g].keys.len()
    requires 0 <= q && q < m0.nodes.len() && 0 < m0.nodes[q].keys.len()
    requires set_rel::<K, V>(m0, m1, g, idx, m0.nodes[q].keys[0])
    requires set_rel::<K, V>(m1, m2, q, 0, m0.nodes[g].keys[idx])
    ensures forall r in 0..m0.nodes.len() {
        r == g || r == q || m2.nodes[r].len == m0.nodes[r].len && m2.nodes[r].keys == m0.nodes[r].keys
    }
{
    let n = m0.nodes.len();
    let mut k_i: int = 0;
    while k_i < n
        invariant 0 <= k_i && k_i <= n
        invariant forall r in 0..k_i {
            r == g || r == q || m2.nodes[r].len == m0.nodes[r].len && m2.nodes[r].keys == m0.nodes[r].keys
        }
        decreases n - k_i
    {
        if k_i != g && k_i != q {
            set_get::<K, V>(m0, m1, g, idx, m0.nodes[q].keys[0], k_i);
            set_get::<K, V>(m1, m2, q, 0, m0.nodes[g].keys[idx], k_i);
        }
        k_i += 1;
    }
}

lemma del_other_nodes<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int)
    requires m0.del_rel(m1, g, j)
    ensures forall r in 0..m0.nodes.len() {
        r == g || m1.nodes[r].len == m0.nodes[r].len && m1.nodes[r].keys == m0.nodes[r].keys
    }
    ensures forall r in 0..m0.nodes.len() {
        m0.nodes[r].off <= m0.nodes[g].off + j ==> m1.nodes[r].off == m0.nodes[r].off
    }
{
    let n = m0.nodes.len();
    let mut q_i: int = 0;
    while q_i < n
        invariant 0 <= q_i && q_i <= n
        invariant forall r in 0..q_i {
            r == g || m1.nodes[r].len == m0.nodes[r].len && m1.nodes[r].keys == m0.nodes[r].keys
        }
        invariant forall r in 0..q_i { m0.nodes[r].off <= m0.nodes[g].off + j ==> m1.nodes[r].off == m0.nodes[r].off }
        decreases n - q_i
    {
        m0.del_get(m1, g, j, q_i);
        q_i += 1;
    }
}

pub(module) lemma del_swap<T>(s: Seq<T>, p: int)
    requires 0 <= p && p + 1 < s.len()
    ensures del::<T>(s.update(p, s[p + 1]).update(p + 1, s[p]), p + 1) == del::<T>(s, p)
{
    let t = s.update(p, s[p + 1]).update(p + 1, s[p]);
    del_at::<T>(t, p + 1);
    del_at::<T>(s, p);

    assert del::<T>(t, p + 1).len() == del::<T>(s, p).len() && forall q in 0..s.len() - 1 {
        del::<T>(t, p + 1)[q] == del::<T>(s, p)[q]
    } by {};
}

pub(module) fn swap_succ<K, V, A: Allocator>(w: Rem<K, V>, node: *mut Leaf<K, V>, idx: usize, leaf: *mut Leaf<K, V>) Rem<
    K,
    V
>
    requires rm_ok::<K, V, A>(&w) && w.z == -1 && 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == node && w.m.nodes[w.ci].h > 0
    requires idx as int < w.m.nodes[w.ci].len
    requires leaf == first_at::<K, V>(
        node_at::<K, V>(slot_edges::<K, V>(node)[idx as int + 1].bits),
        w.m.nodes[w.ci].h - 1,
    )
    ensures |r| rm_ok::<K, V, A>(&r) && r.z == -1 && 0 <= r.ci && r.ci < r.m.nodes.len() && r.m.nodes[r.ci].ptr == leaf && r.m.nodes[r.ci].h == 0 && r.m.nodes[r.ci].len >= 1
    ensures |r| r.m.nodes[r.ci].off == key_pos::<K, V>(&w.m, w.ci, idx as int) + 1 && 0 <= key_pos::<K, V>(
        &w.m,
        w.ci,
        idx as int,
    ) && r.m.nodes[r.ci].off < w.m.gk.len()
    ensures |r| r.m.gk == w.m.gk.update(r.m.nodes[r.ci].off - 1, w.m.gk[r.m.nodes[r.ci].off]).update(
        r.m.nodes[r.ci].off,
        w.m.gk[r.m.nodes[r.ci].off - 1],
    )
    ensures |r| w.m.same_layout(&r.m)
    panics if false
{
    rm_out::<K, V, A>(&w);
    ghost let g = w.ci;
    ghost let m0 = w.m;
    ghost let n = m0.nodes.len();
    held_links::<K, V, A>(&m0);
    held_works::<K, V, A>(&m0);
    next_first::<K, V>(&m0, g, idx as int);
    ghost let q = raw_gi(leaf);
    m0.fill_at(-1, q);
    pos_ok::<K, V>(&m0, g, idx as int);
    pos_ok::<K, V>(&m0, q, 0);
    assert key_pos::<K, V>(&m0, g, idx as int) == gap_pos::<K, V>(&m0, g, idx as int) by {};
    ghost let p = key_pos::<K, V>(&m0, g, idx as int);
    assert key_pos::<K, V>(&m0, q, 0) == p + 1 && q != g by {};
    kv_pre::<K, V, A>(&m0, g, idx as int, m0.nodes[q].keys[0]);
    kv_pre::<K, V, A>(&m0, q, 0, m0.nodes[g].keys[idx as int]);
    assert forall i in 0..n { i == g || m0.nodes[i].ptr != node } by {};
    assert forall i in 0..n { i == q || m0.nodes[i].ptr != leaf } by {};
    assert nheld::<K, V, A>(node, 1) && nheld::<K, V, A>(leaf, 0) && node != leaf by {};
    ghost let ks = slot_keys::<K, V>(node);
    ghost let vs = slot_vals::<K, V>(node);
    ghost let lks = slot_keys::<K, V>(leaf);
    ghost let lvs = slot_vals::<K, V>(leaf);
    node.swap_kv::<A>(idx, leaf, 0);
    ghost let mut m1 = m0;
    ghost m1.nodes = m0.nodes.update(g, m0.nodes[g].with_keys(m0.nodes[g].keys.update(idx as int, m0.nodes[q].keys[0])));
    ghost m1.gk = m0.gk.update(p, m0.nodes[q].keys[0]);
    set_intro::<K, V>(&m0, &m1, g, idx as int, m0.nodes[q].keys[0]);
    set_layout::<K, V>(&m0, &m1, g, idx as int, m0.nodes[q].keys[0]);
    set_get::<K, V>(&m0, &m1, g, idx as int, m0.nodes[q].keys[0], q);
    set_get::<K, V>(&m0, &m1, g, idx as int, m0.nodes[q].keys[0], g);
    set_wf::<K, V>(&m0, &m1, g, idx as int, m0.nodes[q].keys[0]);
    ghost let mut m2 = m1;
    ghost m2.nodes = m1.nodes.update(q, m1.nodes[q].with_keys(m1.nodes[q].keys.update(0, m0.nodes[g].keys[idx as int])));
    ghost m2.gk = m1.gk.update(p + 1, m0.nodes[g].keys[idx as int]);
    assert key_pos::<K, V>(&m1, q, 0) == p + 1 by {};
    set_intro::<K, V>(&m1, &m2, q, 0, m0.nodes[g].keys[idx as int]);
    set_layout::<K, V>(&m1, &m2, q, 0, m0.nodes[g].keys[idx as int]);
    set_get::<K, V>(&m1, &m2, q, 0, m0.nodes[g].keys[idx as int], g);
    set_get::<K, V>(&m1, &m2, q, 0, m0.nodes[g].keys[idx as int], q);
    set_wf::<K, V>(&m1, &m2, q, 0, m0.nodes[g].keys[idx as int]);
    assert m2.gk == m0.gk.update(p, m0.gk[p + 1]).update(p + 1, m0.gk[p]) && m2.nodes[q].off == p + 1 by {};
    m0.same_layout_trans(&m1, &m2);
    m0.same_layout_shape(&m2);
    m0.same_layout_filled(&m2, -1);
    m0.mparent_same(&m2, m0.nodes[g].par);
    m0.mparent_same(&m2, m0.nodes[q].par);
    assert node_kvs::<K, V>(node) == m2.nodes[g].keys by {};
    assert ks[idx as int] == m0.nodes[g].keys[idx as int].0 && vs[idx as int] == m0.nodes[g].keys[idx as int].1 by {};

    assert slot_keys::<K, V>(leaf) == lks.update(0, m0.nodes[g].keys[idx as int].0) && slot_vals::<K, V>(leaf) == lvs.update(
        0,
        m0.nodes[g].keys[idx as int].1,
    ) by {};
    assert m2.nodes[q].keys == m0.nodes[q].keys.update(0, m0.nodes[g].keys[idx as int]) by {};
    assert node_kvs::<K, V>(leaf) == m2.nodes[q].keys by {};
    body_of::<K, V, A>(&m2, g);
    body_of::<K, V, A>(&m2, q);

    assert mem_held::<K, V, A>(&m2, g) && mem_link::<K, V>(&m2, g) && mem_held::<K, V, A>(&m2, q) && mem_link::<K, V>(
        &m2,
        q,
    ) by {};
    swap_other_keys::<K, V>(&m0, &m1, &m2, g, idx as int, q);
    but_held::<K, V, A>(&m0, &m2, g, q);
    assert m0.gk[p + 1] == m0.nodes[q].keys[0] && m0.gk[p] == m0.nodes[g].keys[idx as int] && m0.nodes[q].off == p + 1 by {};
    let mut w1 = w;
    ghost w1.m = m2;
    ghost w1.ci = q;
    rm_in::<K, V, A>(&w1);
    return w1;
}

pub(module) fn rem_leaf<K, V, A: Allocator>(w: Rem<K, V>, leaf: *mut Leaf<K, V>, j: usize) (K, V, Rem<K, V>)
    requires rm_ok::<K, V, A>(&w) && w.z == -1 && w.m.nodes[0].off == 0
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == leaf && w.m.nodes[w.ci].h == 0 && j as int < w.m.nodes[w.ci].len
    ensures |r| (r.0, r.1) == w.m.gk[w.m.nodes[w.ci].off + j as int] && w.m.nodes[w.ci].off + j as int < w.m.gk.len()
    ensures |r| rm_ok::<K, V, A>(&r.2) && r.2.ci == w.ci && r.2.z == if w.m.nodes[w.ci].len == 1 {
        w.ci
    } else {
        -1
    }
    ensures |r| w.m.del_rel(&r.2.m, w.ci, j as int) && w.m.same_shape(&r.2.m) && w.m.same_ptrs_hs(&r.2.m)
    ensures |r| r.2.m.gk == del::<(K, V)>(w.m.gk, w.m.nodes[w.ci].off + j as int) && r.2.m.nodes[w.ci].len == w.m.nodes[w.ci].len - 1
    ensures |r| r.2.m.nodes[0].off == 0 && r.2.m.nodes[0].sz == w.m.nodes[0].sz - 1
    ensures |r| forall q in 0..w.m.nodes.len() {
        w.m.nodes[q].off <= w.m.nodes[w.ci].off + j as int ==> r.2.m.nodes[q].off == w.m.nodes[q].off
    }
    panics if false
{
    rm_out::<K, V, A>(&w);
    ghost let g = w.ci;
    ghost let m0 = w.m;
    ghost let p = m0.nodes[g].off + j as int;
    ghost let n = m0.nodes.len();
    held_works::<K, V, A>(&m0);
    assert forall i in 0..n { i == g || m0.nodes[i].ptr != leaf } by {};
    m0.leaf_facts(g);
    take_pre::<K, V, A>(&m0, g, j as int);
    ghost let mut m1 = m0;
    ghost m1.nodes = m0.nodes_del(g, j as int, p, n);
    ghost m1.gk = del::<(K, V)>(m0.gk, p);
    m0.del_fold(&m1, g, j as int);
    m0.del_unfold(&m1, g, j as int);
    m0.del_shape(&m1, g, j as int);
    m0.del_get(&m1, g, j as int, g);
    m0.del_get(&m1, g, j as int, 0);
    m0.del_model(&m1, g, j as int);
    m0.wf_at(g);
    m0.leaf_of(g);
    assert m0.leaf_keys(g) by {};
    assert m0.gk[p] == m0.nodes[g].keys[j as int] by {};
    assert mem_held::<K, V, A>(&m0, g) && mem_link::<K, V>(&m0, g) && m0.nodes[g].ptr == leaf && m0.nodes[g].h == 0 by {};
    ghost let par0 = raw_parent(leaf);
    ghost let pidx0 = raw_pidx(leaf);
    let (k, v) = leaf.remove_fit::<A>(j);
    assert node_kvs::<K, V>(leaf) == m1.nodes[g].keys && raw_len(leaf) as int == m1.nodes[g].len by {};
    body_of::<K, V, A>(&m1, g);
    m0.same_shape_ptrs_pars(&m1);
    m0.mparent_same(&m1, m0.nodes[g].par);
    assert nheld::<K, V, A>(leaf, 0) && raw_parent(leaf) == par0 && raw_pidx(leaf) == pidx0 by {};
    assert mem_held::<K, V, A>(&m1, g) && mem_body::<K, V, A>(&m1, g) && mem_link::<K, V>(&m1, g) by {};
    del_other_nodes::<K, V>(&m0, &m1, g, j as int);
    but_held::<K, V, A>(&m0, &m1, g, g);
    ghost let z1 = if m0.nodes[g].len == 1 {
        g
    } else {
        -1
    };
    m0.del_filled(&m1, g, j as int, z1);
    let mut w1 = w;
    ghost w1.m = m1;
    ghost w1.z = z1;
    rm_in::<K, V, A>(&w1);
    return (k, v, w1);
}

// Ghost parent-link repair window covering unpatched child ranges `[lo, hi1)` on `c1` and `[lo2, hi2)` on `c2`.
pub(module) struct Ad<K, V> {
    pub(module) ghost m: Model<(K, V), K, V>,
    pub(module) ghost c1: int,
    pub(module) ghost hi1: int,
    pub(module) ghost c2: int,
    pub(module) ghost lo2: int,
    pub(module) ghost hi2: int,
}

spec fn ad_st<K, V>(w: &Ad<K, V>, i: int, lo: int) bool {
    let m = &w.m;
    return 0 <= i && i < m.nodes.len() && i < m.nodes.len() && (m.nodes[i].par == w.c1 && lo <= m.nodes[i].pidx && m.nodes[i].pidx < w.hi1 || m.nodes[i].par == w.c2 && w.lo2 <= m.nodes[i].pidx && m.nodes[i].pidx < w.hi2);
}

lemma ad_next<K, V>(w: &Ad<K, V>, w2: &Ad<K, V>)
    requires w2.m == w.m && w2.c1 == w.c2 && w2.hi1 == w.hi2 && w2.lo2 >= w2.hi2
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ad_st::<K, V>(w, i, w.hi1) }
    ensures forall i in 0..w2.m.nodes.len() { mem_link::<K, V>(&w2.m, i) || ad_st::<K, V>(w2, i, w.lo2) }
{}

lemma ad_done<K, V>(w: &Ad<K, V>)
    requires w.lo2 >= w.hi2 && forall i in 0..w.m.nodes.len() {
        mem_link::<K, V>(&w.m, i) || ad_st::<K, V>(w, i, w.hi1)
    }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) }
{}

fn adopt_ad<K, V, A: Allocator>(w: &Ad<K, V>, c: *mut Leaf<K, V>, lo: usize, hi: usize)
    requires 0 <= w.c1 && w.c1 < w.m.nodes.len() && w.m.nodes[w.c1].ptr == c && w.m.nodes[w.c1].h > 0 && w.c1 != w.c2
    requires lo <= hi && hi as int == w.hi1 && w.hi1 <= w.m.nodes[w.c1].len + 1 && w.m.nodes[w.c1].len <= CAPACITY as int
    requires forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ad_st::<K, V>(w, i, lo as int) }
    requires forall j in lo as int..hi as int { kid_at::<K, V>(&w.m, w.c1, j) }
    requires forall i in 0..w.m.nodes.len() {
        w.m.nodes[i].par != w.c1 || w.m.nodes[i].pidx < 0 || w.m.nodes[i].pidx >= w.m.nodes[w.c1].ch.len() || w.m.nodes[w.c1].ch[w.m.nodes[i].pidx] == i
    }
    ensures forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ad_st::<K, V>(w, i, hi as int) }
    panics if false
{
    let mut j = lo;
    while j < hi
        invariant lo <= j && j <= hi
        invariant forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) }
        invariant forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ad_st::<K, V>(w, i, j as int) }
    {
        assert kid_at::<K, V>(&w.m, w.c1, j as int) by {};
        ghost let x = w.m.nodes[w.c1].ch[j as int];
        assert mem_held::<K, V, A>(&w.m, w.c1) && mem_body::<K, V, A>(&w.m, w.c1) by {};
        fits_def::<K, V, A>(
            c,
            w.m.nodes[w.c1].h,
            w.m.nodes[w.c1].len,
            w.m.nodes[w.c1].keys,
            raw_parent(c),
            raw_pidx(c) as int,
            w.m.nodes[w.c1].edge,
        );
        bits_at::<K, V>(slot_edges::<K, V>(c), w.m.nodes[w.c1].edge.len());
        let e = unsafe (*(c as *mut Internal<K, V, A>)).edges[j].bits;
        assert e == w.m.nodes[w.c1].edge[j as int] by {};
        let child = edge_node::<K, V>(e);
        assert child == w.m.nodes[x].ptr && mem_held::<K, V, A>(&w.m, x) by {};
        kid_unique::<K, V>(&w.m, w.c1, j as int);
        assert forall i in 0..w.m.nodes.len() { i == x || w.m.nodes[i].ptr != child } by {};
        assert mem_held::<K, V, A>(&w.m, x) && mem_body::<K, V, A>(&w.m, x) by {};
        relink_pre::<K, V, A>(&w.m, child);
        child.set_parent(c, j);
        relink_post::<K, V, A>(&w.m, child, c, j);
        j += 1;
    }
}

lemma body_same<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, i: int)
    requires 0 <= i && i < m0.nodes.len() && m1.nodes.len() == m0.nodes.len()
    requires m1.nodes[i].ptr == m0.nodes[i].ptr && m1.nodes[i].h == m0.nodes[i].h && m1.nodes[i].len == m0.nodes[i].len && m1.nodes[i].keys == m0.nodes[i].keys && m1.nodes[i].edge == m0.nodes[i].edge
    requires mem_body::<K, V, A>(m0, i)
    ensures mem_body::<K, V, A>(m1, i)
{}

pub(module) lemma link_same<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, i: int)
    requires 0 <= i && i < m0.nodes.len() && m0.same_ptrs(m1)
    requires m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx && mem_link::<K, V>(m0, i)
    ensures mem_link::<K, V>(m1, i)
{
    m0.same_ptrs_at(m1, i);
    m0.mparent_same(m1, m0.nodes[i].par);
}

pub(module) lemma bodies_after_steal<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    x: int,
    y: int,
    z: int,
)
    requires m0.same_ptrs_hs(m1)
    requires forall i in 0..m0.nodes.len() { i == x || i == y || i == z || mem_held::<K, V, A>(m0, i) }
    requires forall i in 0..m1.nodes.len() { i == x || i == y || i == z || mem_body::<K, V, A>(m1, i) }
    requires mem_held::<K, V, A>(m0, x) && mem_held::<K, V, A>(m0, y) && mem_held::<K, V, A>(m0, z)
    requires mem_body::<K, V, A>(m1, x) && mem_body::<K, V, A>(m1, y) && mem_body::<K, V, A>(m1, z)
    ensures forall i in 0..m1.nodes.len() { mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) }
{
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { mem_held::<K, V, A>(m1, q) && mem_body::<K, V, A>(m1, q) }
        decreases n - i
    {
        m0.same_ptrs_hs_at(m1, i);
        i += 1;
    }
}

pub(module) lemma links_after_steal<K, V>(ad: &Ad<K, V>, x: int, y: int, z: int)
    requires forall i in 0..ad.m.nodes.len() {
        i == x || i == y || i == z || mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0)
    }
    requires mem_link::<K, V>(&ad.m, x) && mem_link::<K, V>(&ad.m, y) && mem_link::<K, V>(&ad.m, z)
    ensures forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0) }
{}

lemma ird_link_at<K, V>(m0: &Model<(K, V), K, V>, ad: &Ad<K, V>, p: int, k: int, a: int, right: bool, i: int)
    requires m0.ird_rel(&ad.m, p, k, a) && m0.ird_ups(&ad.m, p, k, a) && 0 <= p && p < m0.nodes.len() && m0.nodes[p].h > 1 && 0 <= k && k + 1 < m0.nodes[p].ch.len()
    requires right ==> a == m0.nodes[m0.nodes[p].ch[k]].len + 1
    requires !right ==> 0 <= a && a < m0.nodes[m0.nodes[p].ch[k]].len
    requires ad.c1 == m0.nodes[p].ch[k + 1] && (right ==> ad.hi1 == m0.nodes[m0.nodes[p].ch[k + 1]].len && m0.nodes[m0.nodes[p].ch[k + 1]].len >= 1)
    requires !right ==> ad.hi1 == m0.nodes[m0.nodes[p].ch[k + 1]].len + m0.nodes[m0.nodes[p].ch[k]].len - a + 1
    requires right ==> ad.c2 == m0.nodes[p].ch[k] && ad.lo2 == a && ad.hi2 == a + 1
    requires !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    requires 0 <= i && i < m0.nodes.len() && i != m0.nodes[p].ch[k] && i != m0.nodes[p].ch[k + 1] && i != p
    requires mem_link::<K, V>(m0, i)
    ensures mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0)
{
    let m1 = &ad.m;
    m0.ird_pos(m1, p, k, a, right, i);
    m0.ird_root(m1, p, k, a);
    if m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx {
        link_same::<K, V>(m0, m1, i);
    }
}

lemma ird_mem_at<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    ad: &Ad<K, V>,
    p: int,
    k: int,
    a: int,
    right: bool,
    i: int,
)
    requires m0.ird_rel(&ad.m, p, k, a) && m0.ird_ups(&ad.m, p, k, a) && 0 <= p && p < m0.nodes.len() && m0.nodes[p].h > 1 && 0 <= k && k + 1 < m0.nodes[p].ch.len()
    requires right ==> a == m0.nodes[m0.nodes[p].ch[k]].len + 1
    requires !right ==> 0 <= a && a < m0.nodes[m0.nodes[p].ch[k]].len
    requires ad.c1 == m0.nodes[p].ch[k + 1] && (right ==> ad.hi1 == m0.nodes[m0.nodes[p].ch[k + 1]].len && m0.nodes[m0.nodes[p].ch[k + 1]].len >= 1)
    requires !right ==> ad.hi1 == m0.nodes[m0.nodes[p].ch[k + 1]].len + m0.nodes[m0.nodes[p].ch[k]].len - a + 1
    requires right ==> ad.c2 == m0.nodes[p].ch[k] && ad.lo2 == a && ad.hi2 == a + 1
    requires !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    requires 0 <= i && i < m0.nodes.len() && i != m0.nodes[p].ch[k] && i != m0.nodes[p].ch[k + 1] && i != p
    requires mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i)
    ensures mem_body::<K, V, A>(&ad.m, i)
    ensures mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0)
{
    let m1 = &ad.m;
    ird_link_at::<K, V>(m0, ad, p, k, a, right, i);
    m0.ird_get(m1, p, k, a, i);
    body_same::<K, V, A>(m0, m1, i);
}

lemma ird_mems<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    ad: &Ad<K, V>,
    p: int,
    k: int,
    a: int,
    right: bool,
    l: int,
    r: int,
)
    requires m0.ird_rel(&ad.m, p, k, a) && m0.ird_ups(&ad.m, p, k, a) && 0 <= p && p < m0.nodes.len() && m0.nodes[p].h > 1 && 0 <= k && k + 1 < m0.nodes[p].ch.len()
    requires m0.same_ptrs_hs(&ad.m) && l == m0.nodes[p].ch[k] && r == m0.nodes[p].ch[k + 1]
    requires right ==> a == m0.nodes[l].len + 1
    requires !right ==> 0 <= a && a < m0.nodes[l].len
    requires ad.c1 == r && (right ==> ad.hi1 == m0.nodes[r].len && m0.nodes[r].len >= 1)
    requires !right ==> ad.hi1 == m0.nodes[r].len + m0.nodes[l].len - a + 1
    requires right ==> ad.c2 == l && ad.lo2 == a && ad.hi2 == a + 1
    requires !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    requires forall i in 0..m0.nodes.len() {
        i == l || i == r || i == p || mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i)
    }
    ensures forall i in 0..ad.m.nodes.len() { i == l || i == r || i == p || mem_body::<K, V, A>(&ad.m, i) }
    ensures forall i in 0..ad.m.nodes.len() {
        i == l || i == r || i == p || mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0)
    }
{
    let m1 = &ad.m;
    let n = m1.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { q == l || q == r || q == p || mem_body::<K, V, A>(m1, q) }
        invariant forall q in 0..i { q == l || q == r || q == p || mem_link::<K, V>(m1, q) || ad_st::<K, V>(ad, q, 0) }
        decreases n - i
    {
        if i != l && i != r && i != p {
            ird_mem_at::<K, V, A>(m0, ad, p, k, a, right, i);
        }
        i += 1;
    }
}

lemma mem_other_after_steal<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    x: int,
    y: int,
    z: int,
)
    requires m0.same_shape(m1)
    requires forall i in 0..m0.nodes.len() { i == x || i == y || m1.nodes[i].len == m0.nodes[i].len }
    requires forall i in 0..m0.nodes.len() { i == x || i == y || i == z || m1.nodes[i].keys == m0.nodes[i].keys }
    requires forall i in 0..m0.nodes.len() {
        i == x || i == y || i == z || mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(
            m0,
            i,
        )
    }
    ensures forall i in 0..m1.nodes.len() {
        i == x || i == y || i == z || mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(
            m1,
            i,
        )
    }
{
    m0.same_shape_ptrs_pars(m1);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i {
            q == x || q == y || q == z || mem_held::<K, V, A>(m1, q) && mem_body::<K, V, A>(m1, q) && mem_link::<K, V>(
                m1,
                q,
            )
        }
        decreases n - i
    {
        if i != x && i != y && i != z {
            m0.same_shape_at(m1, i);
            m0.mparent_same(m1, m0.nodes[i].par);
            assert mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i) by {};
            assert mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(m1, i) by {};
        }
        i += 1;
    }
}

lemma held_after_steal<K, V, A: Allocator>(m1: &Model<(K, V), K, V>, x: int, y: int, z: int)
    requires 0 <= x && x < m1.nodes.len() && 0 <= y && y < m1.nodes.len() && 0 <= z && z < m1.nodes.len()
    requires forall i in 0..m1.nodes.len() {
        i == x || i == y || i == z || mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(
            m1,
            i,
        )
    }
    requires mem_held::<K, V, A>(m1, x) && mem_body::<K, V, A>(m1, x) && mem_link::<K, V>(m1, x)
    requires mem_held::<K, V, A>(m1, y) && mem_body::<K, V, A>(m1, y) && mem_link::<K, V>(m1, y)
    requires mem_held::<K, V, A>(m1, z) && mem_body::<K, V, A>(m1, z) && mem_link::<K, V>(m1, z)
    ensures forall i in 0..m1.nodes.len() { held_m::<K, V, A>(m1, i) }
{
    assert forall i in 0..m1.nodes.len() { mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) } by {};
    assert forall i in 0..m1.nodes.len() { mem_link::<K, V>(m1, i) } by {};
    work_map::<K, V, A>(m1);
}

lemma pk_cut_lo<T>(lk: Seq<T>, x: T, rk: Seq<T>, s: Seq<T>, a: int)
    requires s == lk.push(x).concat(rk) && 0 <= a && a < lk.len()
    ensures s.take(a) == lk.take(a) && s[a] == lk[a] && s.skip(a + 1) == lk.skip(a + 1).push(x).concat(rk)
{
    run3_at::<T>(lk, x, rk, s);
    let u = lk.skip(a + 1);
    let t = u.push(x).concat(rk);
    run3_at::<T>(u, x, rk, t);
    assert forall q in 0..a { s.take(a)[q] == lk.take(a)[q] } by {};
    assert forall q in 0..u.len() { u[q] == lk[a + 1 + q] && s.skip(a + 1)[q] == s[a + 1 + q] } by {};
    assert s.skip(a + 1).len() == t.len() by {};
    assert forall q in 0..u.len() { s.skip(a + 1)[q] == t[q] } by {};
    assert s.skip(a + 1)[u.len()] == t[u.len()] by {};
    assert forall q in 0..rk.len() { s.skip(a + 1)[u.len() + 1 + q] == t[u.len() + 1 + q] } by {};
    assert forall q in 0..t.len() { s.skip(a + 1)[q] == t[q] } by {
        assert forall q in u.len() as int + 1..t.len() as int {
            s.skip(a + 1)[u.len() + 1 + (q - u.len() - 1)] == t[u.len() + 1 + (q - u.len() - 1)]
        } by {};
    };
}

lemma pk_cut_hi<T>(lk: Seq<T>, x: T, rk: Seq<T>, s: Seq<T>)
    requires s == lk.push(x).concat(rk) && rk.len() > 0
    ensures s.take(lk.len() + 1) == lk.push(x) && s[lk.len() + 1] == rk[0] && s.skip(lk.len() + 2) == rk.skip(1)
{
    run3_at::<T>(lk, x, rk, s);
    let n = lk.len();
    assert forall q in 0..n + 1 { s.take(n + 1)[q] == lk.push(x)[q] } by {};
    assert forall q in 0..rk.len() - 1 { s.skip(n + 2)[q] == s[n + 1 + (q + 1)] && rk.skip(1)[q] == rk[q + 1] } by {};
}

pub(module) lemma held_links<K, V, A: Allocator>(m: &Model<(K, V), K, V>)
    requires forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) }
    ensures links_ok::<K, V>(m) && forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) }
{
    let n = m.nodes.len();
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n && forall r in 0..q { link_mem::<K, V>(m, r) }
        decreases n - q
    {
        let x = m.nodes[q].ptr;

        assert mem_held::<K, V, A>(m, q) && node_matches::<K, V, A>(
            x,
            m.nodes[q].h,
            m.nodes[q].len,
            m.nodes[q].keys,
            m.mparent(m.nodes[q].par),
            m.nodes[q].pidx,
            m.nodes[q].edge,
        ) by {};
        assert link_mem::<K, V>(m, q) by {};
        q += 1;
    }
    links_intro::<K, V>(m);
}

lemma nodes_apart<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires links_ok::<K, V>(m) && 0 <= x && x < m.nodes.len()
    ensures forall i in 0..m.nodes.len() { i == x || m.nodes[i].ptr != m.nodes[x].ptr }
{
    link_at::<K, V>(m, x);
    assert forall i in 0..m.nodes.len() { raw_gi(m.nodes[i].ptr) == i } by {
        assert forall i in 0..m.nodes.len() { link_mem::<K, V>(m, i) } by {};
    };
}

pub(module) lemma edges_link<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires links_ok::<K, V>(m) && 0 <= q && q < m.nodes.len() && m.nodes[q].h > 0
    ensures m.nodes[q].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m.nodes[q].ptr),
        m.nodes[q].edge.len(),
    ) == m.nodes[q].edge
{
    assert link_mem::<K, V>(m, q) by {};
}

lemma node_link<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires links_ok::<K, V>(m) && m.model_wf() && 0 <= q && q < m.nodes.len()
    ensures raw_len(m.nodes[q].ptr) as int == m.nodes[q].len && node_kvs::<K, V>(m.nodes[q].ptr) == m.nodes[q].keys
    ensures m.nodes[q].h > 0 ==> bits_of::<K, V>(slot_edges::<K, V>(m.nodes[q].ptr), m.nodes[q].len + 1) == m.nodes[q].edge
{
    kvs_link::<K, V>(m, q);
    if m.nodes[q].h > 0 {
        m.kid_lens(q, q);
        edges_link::<K, V>(m, q);
    }
}

pub(module) lemma kvs_link<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires links_ok::<K, V>(m) && 0 <= q && q < m.nodes.len()
    ensures node_kvs::<K, V>(m.nodes[q].ptr) == m.nodes[q].keys && raw_len(m.nodes[q].ptr) as int == m.nodes[q].len
{
    assert link_mem::<K, V>(m, q) by {};
    kvs_is::<K, V>(m.nodes[q].ptr, slot_keys::<K, V>(m.nodes[q].ptr), slot_vals::<K, V>(m.nodes[q].ptr), m.nodes[q].len);
}

pub(module) lemma pair_nodes<K, V>(m: &Model<(K, V), K, V>, pi: int, k: int, li: int, ri: int, p: *mut Leaf<K, V>)
    requires m.model_wf() && links_ok::<K, V>(m) && 0 <= pi && pi < m.nodes.len() && m.nodes[pi].ptr == p && m.nodes[pi].h > 0
    requires 0 <= k && k < m.nodes[pi].len && k + 1 < m.nodes[pi].ch.len() && li == m.nodes[pi].ch[k] && ri == m.nodes[pi].ch[k + 1]
    ensures li != ri && li != pi && ri != pi && m.nodes[li].h == m.nodes[pi].h - 1 && m.nodes[ri].h == m.nodes[pi].h - 1
    ensures 0 <= li && li < m.nodes.len() && 0 <= ri && ri < m.nodes.len()
    ensures node_at::<K, V>(slot_edges::<K, V>(p)[k].bits) == m.nodes[li].ptr && node_at::<K, V>(
        slot_edges::<K, V>(p)[k + 1].bits,
    ) == m.nodes[ri].ptr
    ensures p != m.nodes[li].ptr && p != m.nodes[ri].ptr && m.nodes[li].ptr != m.nodes[ri].ptr && m.nodes[pi].len <= CAPACITY as int
    ensures raw_len(m.nodes[li].ptr) as int == m.nodes[li].len && raw_len(m.nodes[ri].ptr) as int == m.nodes[ri].len
    ensures raw_len(p) as int == m.nodes[pi].len && m.nodes[li].len <= CAPACITY as int && m.nodes[ri].len <= CAPACITY as int
    ensures forall i in 0..m.nodes.len() {
        i == li || i == ri || i == pi || m.nodes[i].ptr != m.nodes[li].ptr && m.nodes[i].ptr != m.nodes[ri].ptr && m.nodes[i].ptr != p
    }
    ensures mem_link::<K, V>(m, li) && mem_link::<K, V>(m, ri) && mem_link::<K, V>(m, pi)
{
    edge_kid::<K, V>(m, pi, k);
    edge_kid::<K, V>(m, pi, k + 1);
    edge_at::<K, V>(m, pi, k);
    edge_at::<K, V>(m, pi, k + 1);
    link_at::<K, V>(m, li);
    link_at::<K, V>(m, ri);
    link_at::<K, V>(m, pi);
    m.pair_of(pi, k, li, ri);
    nodes_apart_triple::<K, V>(m, li, ri, pi);
}

lemma nodes_apart_triple<K, V>(m: &Model<(K, V), K, V>, x: int, y: int, z: int)
    requires links_ok::<K, V>(m) && 0 <= x && x < m.nodes.len() && 0 <= y && y < m.nodes.len() && 0 <= z && z < m.nodes.len()
    ensures forall i in 0..m.nodes.len() {
        i == x || i == y || i == z || m.nodes[i].ptr != m.nodes[x].ptr && m.nodes[i].ptr != m.nodes[y].ptr && m.nodes[i].ptr != m.nodes[z].ptr
    }
{
    nodes_apart::<K, V>(m, x);
    nodes_apart::<K, V>(m, y);
    nodes_apart::<K, V>(m, z);
}

fn steal_lf_mem<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, right: bool, c: usize)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    requires in_pair::<K, V>(&w, k as int, right, c as int) && w.m.nodes[w.ci].h == 1 && w.m.nodes[w.ci].ptr == p
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<
            K,
            V
        >(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.cy) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.cy) && mem_link::<K, V>(&w.m, w.ci)
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len
    ensures w.m.nodes[w.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.ci].ptr),
        w.m.nodes[w.ci].edge.len(),
    ) == w.m.nodes[w.ci].edge
    ensures right ==> raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 && raw_len(w.m.nodes[w.cy].ptr) as int == w.m.nodes[w.cy].len - 1
    ensures !right ==> raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len - c as int && raw_len(
        w.m.nodes[w.cy].ptr,
    ) as int == w.m.nodes[w.cy].len + c as int
    ensures right ==> node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k as int]) && node_kvs::<
        K,
        V
    >(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cy].keys.skip(1)
    ensures right ==> node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys.update(
        k as int,
        w.m.nodes[w.cy].keys[0],
    )
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.take(
        w.m.nodes[w.cx].len - c as int,
    )
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cx].keys.skip(
        w.m.nodes[w.cx].len - c as int + 1,
    ).push(w.m.nodes[w.ci].keys[k as int]).concat(w.m.nodes[w.cy].keys)
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys.update(
        k as int,
        w.m.nodes[w.cx].keys[w.m.nodes[w.cx].len - c as int],
    )
    panics if false
{
    ghost let pi = w.ci;
    ghost let li = w.cx;
    ghost let ri = w.cy;
    held_links::<K, V, A>(&w.m);
    held_works::<K, V, A>(&w.m);
    in_hs::<K, V>(&w, k as int, right, c as int);
    pair_nodes::<K, V>(&w.m, pi, k as int, li, ri, p);
    assert mem_held::<K, V, A>(&w.m, li) && mem_held::<K, V, A>(&w.m, ri) && mem_held::<K, V, A>(&w.m, pi) by {};
    kvs_link::<K, V>(&w.m, li);
    kvs_link::<K, V>(&w.m, ri);
    kvs_link::<K, V>(&w.m, pi);
    edges_link::<K, V>(&w.m, pi);
    let l = p.edge(k);
    let r = p.edge(k + 1);
    assert nheld::<K, V, A>(p, 1) && nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0) by {};
    if right {
        p.steal_right_kv::<A>(k, l, r);
    } else {
        p.steal_left_kv::<A>(k, l, r, c);
    }
}

lemma seq_tr<T>(x: Seq<T>, y: Seq<T>, z: Seq<T>)
    requires x == z && y == z
    ensures x == y
{}

lemma bits_n<K, V>(s: Seq<Edge<K, V, Global>>, n1: int, n2: int, x: Seq<usize>)
    requires n1 == n2 && 0 <= n1 && n1 <= s.len() && bits_of::<K, V>(s, n1) == x
    ensures bits_of::<K, V>(s, n2) == x
{}

lemma in_eseq<T>(el: Seq<T>, er: Seq<T>, ed: Seq<T>, a: int, right: bool, nl: Seq<T>, nr: Seq<T>)
    requires ed == el.concat(er)
    requires right ==> er.len() > 0 && a + 1 == el.len() + 1 && nl == el.push(er[0]) && nr == er.skip(1)
    requires !right ==> 0 <= a + 1 && a + 1 < el.len() && nl == el.take(a + 1) && nr == el.skip(a + 1).concat(er)
    ensures nl == ed.take(a + 1) && nr == ed.skip(a + 1)
{
    if right {
        assert ed.take(a + 1) == el.push(er[0]) by {};
        assert ed.skip(a + 1) == er.skip(1) by {};
    } else {
        assert ed.take(a + 1) == el.take(a + 1) by {};
        assert ed.skip(a + 1) == el.skip(a + 1).concat(er) by {};
    }
}

lemma lf_seq<T>(
    lk: Seq<T>,
    x: T,
    rk: Seq<T>,
    pr: Seq<T>,
    k: int,
    right: bool,
    s: Seq<T>,
    a: int,
    nl: Seq<T>,
    nr: Seq<T>,
    np: Seq<T>,
)
    requires s == lk.push(x).concat(rk) && 0 <= k && k < pr.len()
    requires right ==> rk.len() > 0 && a == lk.len() + 1 && nl == lk.push(x) && nr == rk.skip(1) && np == pr.update(
        k,
        rk[0],
    )
    requires !right ==> 0 <= a && a < lk.len() && nl == lk.take(a) && nr == lk.skip(a + 1).push(x).concat(rk) && np == pr.update(
        k,
        lk[a],
    )
    ensures nl == s.take(a) && nr == s.skip(a + 1) && np == pr.update(k, s[a])
{
    if right {
        pk_cut_hi::<T>(lk, x, rk, s);
    } else {
        pk_cut_lo::<T>(lk, x, rk, s, a);
    }
}

pub(module) spec fn lf_cut<K, V>(w: &Rem<K, V>, right: bool, c: int) int {
    if w.cx < 0 || w.cx >= w.m.nodes.len() {
        return 0;
    }
    return if right {
        w.m.nodes[w.cx].len + 1
    } else {
        w.m.nodes[w.cx].len - c
    };
}

pub(module) lemma rm_fill<K, V, A: Allocator>(w: &Rem<K, V>)
    requires rm_ok::<K, V, A>(w)
    ensures rm_ok::<K, V, A>(w) && w.m.filled(w.z)
{
    rm_out::<K, V, A>(w);
}

pub(module) spec fn in_pair<K, V>(w: &Rem<K, V>, k: int, right: bool, c: int) bool {
    let m = &w.m;
    let p = w.ci;
    if p < 0 || p >= m.nodes.len() || k < 0 || k + 1 >= m.nodes[p].ch.len() {
        return false;
    }
    let l = w.cx;
    let r = w.cy;
    return m.model_wf() && m.nodes[p].h > 0 && k < m.nodes[p].len && l == m.nodes[p].ch[k] && r == m.nodes[p].ch[k + 1] && 0 <= l && l < m.nodes.len() && 0 <= r && r < m.nodes.len() && (right ==> c == 1 && m.nodes[r].len >= 2 && m.nodes[l].len < CAPACITY as int) && (!right ==> 1 <= c && c < m.nodes[l].len && m.nodes[r].len + c <= CAPACITY as int);
}

lemma pair_mem<K, V>(m: &Model<(K, V), K, V>, li: int, ri: int, pi: int, p: *mut Leaf<K, V>)
    requires m.model_wf() && links_ok::<K, V>(m) && 0 <= pi && pi < m.nodes.len() && m.nodes[pi].ptr == p && m.nodes[pi].h > 0
    requires 0 <= li && li < m.nodes.len() && 0 <= ri && ri < m.nodes.len() && m.nodes[li].h > 0 && m.nodes[ri].h > 0
    ensures node_kvs::<K, V>(m.nodes[li].ptr) == m.nodes[li].keys && node_kvs::<K, V>(m.nodes[ri].ptr) == m.nodes[ri].keys && node_kvs::<
        K,
        V
    >(p) == m.nodes[pi].keys
    ensures m.nodes[li].edge.len() == m.nodes[li].len + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m.nodes[li].ptr),
        m.nodes[li].len + 1,
    ) == m.nodes[li].edge
    ensures m.nodes[ri].edge.len() == m.nodes[ri].len + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m.nodes[ri].ptr),
        m.nodes[ri].len + 1,
    ) == m.nodes[ri].edge
    ensures m.nodes[pi].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(p),
        m.nodes[pi].edge.len(),
    ) == m.nodes[pi].edge
{
    m.kid_lens(li, ri);
    kvs_link::<K, V>(m, li);
    kvs_link::<K, V>(m, ri);
    kvs_link::<K, V>(m, pi);
    edges_link::<K, V>(m, li);
    edges_link::<K, V>(m, ri);
    edges_link::<K, V>(m, pi);
}

pub(module) lemma in_hs<K, V>(w: &Rem<K, V>, k: int, right: bool, c: int)
    requires in_pair::<K, V>(w, k, right, c)
    ensures w.m.nodes[w.ci].h > 0 && w.m.nodes[w.cx].h == w.m.nodes[w.ci].h - 1 && w.m.nodes[w.cy].h == w.m.nodes[w.ci].h - 1 && 0 <= k && k < w.m.nodes[w.ci].keys.len() && w.m.nodes[w.ci].len <= CAPACITY as int
    ensures 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    ensures w.cx != w.cy && w.cx != w.ci && w.cy != w.ci && w.m.nodes[w.ci].ch.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    ensures w.m.nodes[w.cx].keys.len() == w.m.nodes[w.cx].len && w.m.nodes[w.cy].keys.len() == w.m.nodes[w.cy].len
    ensures w.m.nodes[w.ci].h > 1 ==> w.m.nodes[w.cx].h > 0 && w.m.nodes[w.cy].h > 0 && w.m.nodes[w.cx].ch.len() == w.m.nodes[w.cx].len + 1 && w.m.nodes[w.cx].edge.len() == w.m.nodes[w.cx].len + 1
    ensures w.m.nodes[w.ci].h > 1 ==> w.m.nodes[w.cy].ch.len() == w.m.nodes[w.cy].len + 1 && w.m.nodes[w.cy].edge.len() == w.m.nodes[w.cy].len + 1
    ensures w.m.model_wf() && k < w.m.nodes[w.ci].len && w.cx == w.m.nodes[w.ci].ch[k] && w.cy == w.m.nodes[w.ci].ch[k + 1]
    ensures right ==> c == 1 && w.m.nodes[w.cy].len >= 2 && w.m.nodes[w.cx].len < CAPACITY as int
    ensures !right ==> 1 <= c && c < w.m.nodes[w.cx].len && w.m.nodes[w.cy].len + c <= CAPACITY as int
{
    assert in_pair::<K, V>(w, k, right, c) by {};
    w.m.keys_len(w.ci);
    w.m.kid_lens(w.ci, w.ci);
    w.m.pair_of(w.ci, k, w.cx, w.cy);
    w.m.keys_len(w.cx);
    w.m.keys_len(w.cy);
    if w.m.nodes[w.ci].h > 1 {
        w.m.kid_lens(w.cx, w.cy);
    }
}

pub(module) lemma in_g<K, V>(w: &Rem<K, V>, k: int, right: bool, c: int)
    requires in_pair::<K, V>(w, k, right, c)
    ensures w.m.ird_g(w.ci, k, lf_cut::<K, V>(w, right, c))
    ensures right ==> lf_cut::<K, V>(w, right, c) == w.m.nodes[w.cx].len + 1
    ensures !right ==> lf_cut::<K, V>(w, right, c) == w.m.nodes[w.cx].len - c
{
    if right {
        in_g_r::<K, V>(w, k);
    } else {
        in_g_l::<K, V>(w, k, c);
    }
}

lemma in_g_r<K, V>(w: &Rem<K, V>, k: int)
    requires in_pair::<K, V>(w, k, true, 1)
    ensures w.m.ird_g(w.ci, k, lf_cut::<K, V>(w, true, 1)) && lf_cut::<K, V>(w, true, 1) == w.m.nodes[w.cx].len + 1
{
    in_hs::<K, V>(w, k, true, 1);
    let l = w.m.nodes[w.ci].ch[k];
    let r = w.m.nodes[w.ci].ch[k + 1];
    w.m.keys_len(l);
    w.m.keys_len(r);
    w.m.pk_len(l, w.m.nodes[w.ci].keys[k], r);
    let a = lf_cut::<K, V>(w, true, 1);
    if w.m.nodes[w.ci].h > 1 {
        w.m.kid_lens(l, r);
        assert a == w.m.nodes[l].len + 1 && a == w.m.nodes[l].ch.len() by {};
        w.m.pch_at(l, r, a);
        w.m.pch_at(l, r, a + 1);
        kid_in::<K, V>(&w.m, r, a - w.m.nodes[l].ch.len());
        kid_in::<K, V>(&w.m, r, a + 1 - w.m.nodes[l].ch.len());
    }
    w.m.ird_g_in(w.ci, k, a);
}

lemma in_g_l<K, V>(w: &Rem<K, V>, k: int, c: int)
    requires in_pair::<K, V>(w, k, false, c)
    ensures w.m.ird_g(w.ci, k, lf_cut::<K, V>(w, false, c)) && lf_cut::<K, V>(w, false, c) == w.m.nodes[w.cx].len - c
{
    in_hs::<K, V>(w, k, false, c);
    let l = w.m.nodes[w.ci].ch[k];
    let r = w.m.nodes[w.ci].ch[k + 1];
    w.m.keys_len(l);
    w.m.keys_len(r);
    w.m.pk_len(l, w.m.nodes[w.ci].keys[k], r);
    let a = lf_cut::<K, V>(w, false, c);
    if w.m.nodes[w.ci].h > 1 {
        w.m.kid_lens(l, r);
        assert a == w.m.nodes[l].len - c by {};
        w.m.pch_at(l, r, a);
        w.m.pch_at(l, r, a + 1);
        kid_in::<K, V>(&w.m, l, a);
        kid_in::<K, V>(&w.m, l, a + 1);
    }
    w.m.ird_g_in(w.ci, k, a);
}

lemma in_model_loop<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, k: int, a: int, l: int, r: int)
    requires w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a)
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && 0 <= k && k + 1 < w.m.nodes[w.ci].ch.len()
    requires l == w.m.nodes[w.ci].ch[k] && r == w.m.nodes[w.ci].ch[k + 1] && 0 <= l && l < w.m.nodes.len() && 0 <= r && r < w.m.nodes.len()
    ensures w.m.same_but2_lc(m1, l, r)
    ensures forall i in 0..w.m.nodes.len() { i == l || i == r || m1.nodes[i].len == w.m.nodes[i].len }
    ensures forall i in 0..w.m.nodes.len() { i == l || i == r || i == w.ci || m1.nodes[i].keys == w.m.nodes[i].keys }
    ensures forall i in 0..w.m.nodes.len() { i == r || m1.nodes[i].off == w.m.nodes[i].off }
    ensures w.m.nodes[w.ci].h == 1 ==> w.m.same_shape(m1)
{
    let n = w.m.nodes.len();
    w.m.ird_in(m1, w.ci, k, a);
    w.m.pair_of(w.ci, k, l, r);
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            q == l || q == r || m1.nodes[q].len == w.m.nodes[q].len && m1.nodes[q].ch == w.m.nodes[q].ch
        }
        invariant forall q in 0..i { q == l || q == r || q == w.ci || m1.nodes[q].keys == w.m.nodes[q].keys }
        invariant forall q in 0..i { q == r || m1.nodes[q].off == w.m.nodes[q].off }
        invariant w.m.nodes[w.ci].h == 1 ==> forall q in 0..i {
            m1.nodes[q].ptr == w.m.nodes[q].ptr && m1.nodes[q].h == w.m.nodes[q].h && m1.nodes[q].edge == w.m.nodes[q].edge && m1.nodes[q].par == w.m.nodes[q].par && m1.nodes[q].pidx == w.m.nodes[q].pidx && m1.nodes[q].ch == w.m.nodes[q].ch
        }
        decreases n - i
    {
        w.m.ird_get(m1, w.ci, k, a, i);
        if w.m.nodes[w.ci].h == 1 {
            w.m.ird_link(m1, w.ci, k, a, i);
            if i == 0 {
                w.m.root_par();
            } else {
                w.m.wf_at(i);
                w.m.below_root(i);
            }
            assert w.m.nodes[i].par != l && w.m.nodes[i].par != r by {};
            irdp_o(w.m.nodes[i].par, w.m.nodes[i].pidx, l, r, w.m.nodes[l].len, a);
        }
        i += 1;
    }
    w.m.same_but2_lc_in(m1, l, r);
    if w.m.nodes[w.ci].h == 1 {
        w.m.same_shape_in(m1);
    }
}

pub(module) lemma in_model<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, k: int, right: bool, c: int, a: int)
    requires in_pair::<K, V>(w, k, right, c)
    requires a == lf_cut::<K, V>(w, right, c) && m1.nodes == w.m.nodes_ird(w.ci, k, a, w.m.nodes.len()) && m1.gk == w.m.gk
    ensures w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a) && m1.model_wf()
    ensures w.m.same_but2_lc(m1, w.cx, w.cy) && w.m.same_ptrs_hs(m1) && w.m.same_ptrs(m1)
    ensures forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || m1.nodes[i].len == w.m.nodes[i].len }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || m1.nodes[i].keys == w.m.nodes[i].keys
    }
    ensures forall i in 0..w.m.nodes.len() { i == w.cy || m1.nodes[i].off == w.m.nodes[i].off }
    ensures m1.nodes[w.cx].len >= 1 && m1.nodes[w.cy].len >= 1 && m1.nodes[w.cx].len <= CAPACITY as int && m1.nodes[w.cy].len <= CAPACITY as int && m1.nodes[w.ci].len == w.m.nodes[w.ci].len && m1.nodes[w.ci].len <= CAPACITY as int
    ensures right ==> m1.nodes[w.cx].len == w.m.nodes[w.cx].len + 1 && m1.nodes[w.cy].len == w.m.nodes[w.cy].len - 1
    ensures !right ==> m1.nodes[w.cx].len == w.m.nodes[w.cx].len - c && m1.nodes[w.cy].len == w.m.nodes[w.cy].len + c
    ensures w.m.nodes[w.ci].h > 1 ==> 0 <= m1.nodes[w.cy].len && m1.nodes[w.cy].len < m1.nodes[w.cy].ch.len() && 0 <= w.m.nodes[w.cy].len && w.m.nodes[w.cy].len < w.m.nodes[w.cy].ch.len() && m1.nodes[w.cy].ch[m1.nodes[w.cy].len] == w.m.nodes[w.cy].ch[w.m.nodes[w.cy].len]
    ensures w.m.nodes[w.ci].h == 1 ==> w.m.same_shape(m1) && m1.nodes[w.cy].off == w.m.nodes[w.cx].off + a + 1 && w.m.nodes[w.cy].off == w.m.nodes[w.cx].off + w.m.nodes[w.cx].len + 1
    ensures m1.nodes[0].off == w.m.nodes[0].off && m1.nodes[0].sz == w.m.nodes[0].sz && m1.gk == w.m.gk
{
    in_hs::<K, V>(w, k, right, c);
    in_g::<K, V>(w, k, right, c);
    let l = w.m.nodes[w.ci].ch[k];
    let r = w.m.nodes[w.ci].ch[k + 1];
    w.m.keys_len(l);
    w.m.keys_len(r);
    w.m.pk_len(l, w.m.nodes[w.ci].keys[k], r);
    w.m.ird_build(m1, w.ci, k, a);
    in_model_loop::<K, V>(w, m1, k, a, l, r);
    w.m.ird_get(m1, w.ci, k, a, l);
    w.m.ird_get(m1, w.ci, k, a, r);
    w.m.ird_get(m1, w.ci, k, a, w.ci);
    assert m1.nodes[l].len == a && m1.nodes[r].len == w.m.pk(l, w.m.nodes[w.ci].keys[k], r).len() - 1 - a && m1.nodes[w.ci].len == w.m.nodes[w.ci].len by {};
    if w.m.nodes[w.ci].h > 1 {
        w.m.ird_last(m1, w.ci, k, a);
    } else {
        w.m.pair_of(w.ci, k, l, r);
        w.m.wf_at(l);
        w.m.leaf_of(l);
        assert m1.nodes[r].off == w.m.nodes[l].off + a + 1 && w.m.nodes[r].off == w.m.nodes[l].off + w.m.nodes[l].len + 1 by {};
    }
}

lemma in_vals<K, V>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    k: int,
    right: bool,
    c: int,
    a: int,
    s: Seq<(K, V)>,
    ch: Seq<int>,
    ed: Seq<usize>,
)
    requires in_pair::<K, V>(w, k, right, c) && a == lf_cut::<K, V>(w, right, c) && w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(
        m1,
        w.ci,
        k,
        a,
    )
    requires s == w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy) && ch == w.m.pch(w.cx, w.cy) && ed == w.m.ped(w.cx, w.cy)
    ensures m1.nodes[w.cx].len == a && m1.nodes[w.cy].len == s.len() - 1 - a && m1.nodes[w.ci].len == w.m.nodes[w.ci].len
    ensures m1.nodes[w.cx].keys == s.take(a) && m1.nodes[w.cy].keys == s.skip(a + 1) && m1.nodes[w.ci].keys == w.m.nodes[w.ci].keys.update(
        k,
        s[a],
    )
    ensures w.m.nodes[w.ci].h > 1 ==> m1.nodes[w.cx].edge == ed.take(a + 1) && m1.nodes[w.cy].edge == ed.skip(a + 1)
    ensures m1.nodes[w.ci].edge == w.m.nodes[w.ci].edge
    ensures s == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]).concat(w.m.nodes[w.cy].keys) && ed == w.m.nodes[w.cx].edge.concat(
        w.m.nodes[w.cy].edge,
    )
    ensures m1.nodes[w.cx].par == w.m.nodes[w.cx].par && m1.nodes[w.cx].pidx == w.m.nodes[w.cx].pidx && m1.nodes[w.cy].par == w.m.nodes[w.cy].par && m1.nodes[w.cy].pidx == w.m.nodes[w.cy].pidx
    ensures m1.nodes[w.ci].par == w.m.nodes[w.ci].par && m1.nodes[w.ci].pidx == w.m.nodes[w.ci].pidx
{
    let m0 = &w.m;
    in_hs::<K, V>(w, k, right, c);
    m0.pair_of(w.ci, k, w.cx, w.cy);
    m0.par_not_kid(w.ci, w.cx, w.cy);
    m0.ird_fixed(m1, w.ci, k, a, w.cx);
    m0.ird_fixed(m1, w.ci, k, a, w.cy);
    m0.ird_fixed(m1, w.ci, k, a, w.ci);
    m0.ird_open(m1, w.ci, k, a, w.cx, w.cy, s, ch);
    m0.ird_get(m1, w.ci, k, a, w.ci);
    m0.pk_def(w.cx, m0.nodes[w.ci].keys[k], w.cy);
    m0.pch_def(w.cx, w.cy);
}

pub(module) lemma in_kv_r<K, V>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    k: int,
    a: int,
    nl: Seq<(K, V)>,
    nr: Seq<(K, V)>,
    np: Seq<(K, V)>,
    ll: int,
    lr: int,
)
    requires in_pair::<K, V>(w, k, true, 1)
    requires a == lf_cut::<K, V>(w, true, 1) && w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a)
    requires ll == w.m.nodes[w.cx].len + 1 && lr == w.m.nodes[w.cy].len - 1
    requires nl == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]) && nr == w.m.nodes[w.cy].keys.skip(1)
    requires np == w.m.nodes[w.ci].keys.update(k, w.m.nodes[w.cy].keys[0])
    ensures nl == m1.nodes[w.cx].keys && nr == m1.nodes[w.cy].keys && np == m1.nodes[w.ci].keys
    ensures ll == m1.nodes[w.cx].len && lr == m1.nodes[w.cy].len && m1.nodes[w.cx].len == w.m.nodes[w.cx].len + 1 && m1.nodes[w.cy].len == w.m.nodes[w.cy].len - 1
{
    let s = w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    let ch = w.m.pch(w.cx, w.cy);
    let ed = w.m.ped(w.cx, w.cy);
    in_hs::<K, V>(w, k, true, 1);
    in_vals::<K, V>(w, m1, k, true, 1, a, s, ch, ed);
    lf_seq::<(K, V)>(
        w.m.nodes[w.cx].keys,
        w.m.nodes[w.ci].keys[k],
        w.m.nodes[w.cy].keys,
        w.m.nodes[w.ci].keys,
        k,
        true,
        s,
        a,
        nl,
        nr,
        np,
    );
    seq_tr::<(K, V)>(nl, m1.nodes[w.cx].keys, s.take(a));
    seq_tr::<(K, V)>(nr, m1.nodes[w.cy].keys, s.skip(a + 1));
    seq_tr::<(K, V)>(np, m1.nodes[w.ci].keys, w.m.nodes[w.ci].keys.update(k, s[a]));
}

pub(module) lemma in_kv_l<K, V>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    k: int,
    c: int,
    a: int,
    nl: Seq<(K, V)>,
    nr: Seq<(K, V)>,
    np: Seq<(K, V)>,
    ll: int,
    lr: int,
)
    requires in_pair::<K, V>(w, k, false, c)
    requires a == lf_cut::<K, V>(w, false, c) && w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a)
    requires ll == w.m.nodes[w.cx].len - c && lr == w.m.nodes[w.cy].len + c
    requires nl == w.m.nodes[w.cx].keys.take(w.m.nodes[w.cx].len - c)
    requires nr == w.m.nodes[w.cx].keys.skip(w.m.nodes[w.cx].len - c + 1).push(w.m.nodes[w.ci].keys[k]).concat(
        w.m.nodes[w.cy].keys,
    )
    requires np == w.m.nodes[w.ci].keys.update(k, w.m.nodes[w.cx].keys[w.m.nodes[w.cx].len - c])
    ensures nl == m1.nodes[w.cx].keys && nr == m1.nodes[w.cy].keys && np == m1.nodes[w.ci].keys
    ensures ll == m1.nodes[w.cx].len && lr == m1.nodes[w.cy].len && m1.nodes[w.cx].len == w.m.nodes[w.cx].len - c && m1.nodes[w.cy].len == w.m.nodes[w.cy].len + c
{
    let s = w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    let ch = w.m.pch(w.cx, w.cy);
    let ed = w.m.ped(w.cx, w.cy);
    in_hs::<K, V>(w, k, false, c);
    in_vals::<K, V>(w, m1, k, false, c, a, s, ch, ed);
    lf_seq::<(K, V)>(
        w.m.nodes[w.cx].keys,
        w.m.nodes[w.ci].keys[k],
        w.m.nodes[w.cy].keys,
        w.m.nodes[w.ci].keys,
        k,
        false,
        s,
        a,
        nl,
        nr,
        np,
    );
    seq_tr::<(K, V)>(nl, m1.nodes[w.cx].keys, s.take(a));
    seq_tr::<(K, V)>(nr, m1.nodes[w.cy].keys, s.skip(a + 1));
    seq_tr::<(K, V)>(np, m1.nodes[w.ci].keys, w.m.nodes[w.ci].keys.update(k, s[a]));
}

pub(module) lemma in_ed_r<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, k: int, a: int)
    requires in_pair::<K, V>(w, k, true, 1) && w.m.nodes[w.ci].h > 1 && m1.model_wf() && w.m.same_ptrs_hs(m1)
    requires a == lf_cut::<K, V>(w, true, 1) && w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a)
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 2) == w.m.nodes[w.cx].edge.push(
        w.m.nodes[w.cy].edge[0],
    )
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len) == w.m.nodes[w.cy].edge.skip(
        1,
    )
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()) == m1.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()) == m1.nodes[w.cy].edge
{
    let s = w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    let ch = w.m.pch(w.cx, w.cy);
    let ed = w.m.ped(w.cx, w.cy);
    in_hs::<K, V>(w, k, true, 1);
    w.m.same_ptrs_hs_at(m1, w.cx);
    w.m.same_ptrs_hs_at(m1, w.cy);
    in_vals::<K, V>(w, m1, k, true, 1, a, s, ch, ed);
    w.m.pk_len(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    m1.kid_lens(w.cx, w.cy);
    assert m1.nodes[w.cx].edge.len() == w.m.nodes[w.cx].len + 2 && m1.nodes[w.cy].edge.len() == w.m.nodes[w.cy].len by {};
    bits_n::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + 2,
        m1.nodes[w.cx].edge.len(),
        w.m.nodes[w.cx].edge.push(w.m.nodes[w.cy].edge[0]),
    );
    bits_n::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cy].ptr),
        w.m.nodes[w.cy].len,
        m1.nodes[w.cy].edge.len(),
        w.m.nodes[w.cy].edge.skip(1),
    );
    in_eseq::<usize>(
        w.m.nodes[w.cx].edge,
        w.m.nodes[w.cy].edge,
        ed,
        a,
        true,
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()),
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()),
    );
    seq_tr::<usize>(
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()),
        m1.nodes[w.cx].edge,
        ed.take(a + 1),
    );
    seq_tr::<usize>(
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()),
        m1.nodes[w.cy].edge,
        ed.skip(a + 1),
    );
}

pub(module) lemma in_ed_l<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, k: int, c: int, a: int)
    requires in_pair::<K, V>(w, k, false, c) && w.m.nodes[w.ci].h > 1 && m1.model_wf() && w.m.same_ptrs_hs(m1)
    requires a == lf_cut::<K, V>(w, false, c) && w.m.ird_rel(m1, w.ci, k, a) && w.m.ird_ups(m1, w.ci, k, a)
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1 - c) == w.m.nodes[w.cx].edge.take(
        w.m.nodes[w.cx].len + 1 - c,
    )
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len + 1 + c) == w.m.nodes[w.cx].edge.skip(
        w.m.nodes[w.cx].len + 1 - c,
    ).concat(w.m.nodes[w.cy].edge)
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()) == m1.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()) == m1.nodes[w.cy].edge
{
    let s = w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    let ch = w.m.pch(w.cx, w.cy);
    let ed = w.m.ped(w.cx, w.cy);
    in_hs::<K, V>(w, k, false, c);
    w.m.same_ptrs_hs_at(m1, w.cx);
    w.m.same_ptrs_hs_at(m1, w.cy);
    in_vals::<K, V>(w, m1, k, false, c, a, s, ch, ed);
    w.m.pk_len(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    m1.kid_lens(w.cx, w.cy);
    assert m1.nodes[w.cx].edge.len() == w.m.nodes[w.cx].len + 1 - c && m1.nodes[w.cy].edge.len() == w.m.nodes[w.cy].len + 1 + c by {};
    bits_n::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + 1 - c,
        m1.nodes[w.cx].edge.len(),
        w.m.nodes[w.cx].edge.take(w.m.nodes[w.cx].len + 1 - c),
    );
    bits_n::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cy].ptr),
        w.m.nodes[w.cy].len + 1 + c,
        m1.nodes[w.cy].edge.len(),
        w.m.nodes[w.cx].edge.skip(w.m.nodes[w.cx].len + 1 - c).concat(w.m.nodes[w.cy].edge),
    );
    in_eseq::<usize>(
        w.m.nodes[w.cx].edge,
        w.m.nodes[w.cy].edge,
        ed,
        a,
        false,
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()),
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()),
    );
    seq_tr::<usize>(
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()),
        m1.nodes[w.cx].edge,
        ed.take(a + 1),
    );
    seq_tr::<usize>(
        bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()),
        m1.nodes[w.cy].edge,
        ed.skip(a + 1),
    );
}

pub(module) lemma in_three<K, V, A: Allocator>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    k: int,
    right: bool,
    c: int,
    a: int,
)
    requires in_pair::<K, V>(w, k, right, c) && w.m.nodes[w.ci].h > 1 && a == lf_cut::<K, V>(w, right, c) && w.m.ird_rel(
        m1,
        w.ci,
        k,
        a,
    ) && w.m.ird_ups(m1, w.ci, k, a)
    requires m1.model_wf() && w.m.same_ptrs_hs(m1)
    requires mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.cy) && mem_link::<K, V>(&w.m, w.ci)
    requires raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len
    requires w.m.nodes[w.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.ci].ptr),
        w.m.nodes[w.ci].edge.len(),
    ) == w.m.nodes[w.ci].edge
    requires node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == m1.nodes[w.cx].keys && node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == m1.nodes[w.cy].keys && node_kvs::<
        K,
        V
    >(w.m.nodes[w.ci].ptr) == m1.nodes[w.ci].keys
    requires raw_len(w.m.nodes[w.cx].ptr) as int == m1.nodes[w.cx].len && raw_len(w.m.nodes[w.cy].ptr) as int == m1.nodes[w.cy].len
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), m1.nodes[w.cx].edge.len()) == m1.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), m1.nodes[w.cy].edge.len()) == m1.nodes[w.cy].edge
    ensures mem_body::<K, V, A>(m1, w.cx) && mem_link::<K, V>(m1, w.cx)
    ensures mem_body::<K, V, A>(m1, w.cy) && mem_link::<K, V>(m1, w.cy)
    ensures mem_body::<K, V, A>(m1, w.ci) && mem_link::<K, V>(m1, w.ci)
{
    let s = w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    let ch = w.m.pch(w.cx, w.cy);
    let ed = w.m.ped(w.cx, w.cy);
    in_hs::<K, V>(w, k, right, c);
    w.m.same_ptrs_hs_ptrs(m1);
    w.m.same_ptrs_hs_at(m1, w.cx);
    w.m.same_ptrs_hs_at(m1, w.cy);
    w.m.same_ptrs_hs_at(m1, w.ci);
    in_vals::<K, V>(w, m1, k, right, c, a, s, ch, ed);
    m1.kid_lens(w.cx, w.cy);
    m1.keys_len(w.cx);
    m1.keys_len(w.cy);
    m1.keys_len(w.ci);
    body_of::<K, V, A>(m1, w.cx);
    body_of::<K, V, A>(m1, w.cy);
    body_of::<K, V, A>(m1, w.ci);
    link_same::<K, V>(&w.m, m1, w.cx);
    link_same::<K, V>(&w.m, m1, w.cy);
    link_same::<K, V>(&w.m, m1, w.ci);
}

pub(module) fn steal_in_pre<K, V, A: Allocator>(
    w: Rem<K, V>,
    p: *mut Leaf<K, V>,
    k: usize,
    right: bool,
    h: usize,
    c: usize,
) (*mut Leaf<K, V>, *mut Leaf<K, V>)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && in_pair::<K, V>(
        &w,
        k as int,
        right,
        c as int,
    ) && w.m.nodes[w.ci].h > 1 && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.0 == w.m.nodes[w.cx].ptr && r.1 == w.m.nodes[w.cy].ptr
    ensures 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    ensures w.cx != w.cy && w.cx != w.ci && w.cy != w.ci && k as int < w.m.nodes[w.ci].keys.len() && k as int < w.m.nodes[w.ci].len
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<
            K,
            V
        >(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.cy) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.cy) && mem_link::<K, V>(&w.m, w.ci)
    ensures w.m.nodes[w.cx].h == h as int && w.m.nodes[w.cy].h == h as int && w.m.nodes[w.ci].h == h as int + 1
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len && raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len && raw_len(
        w.m.nodes[w.cy].ptr,
    ) as int == w.m.nodes[w.cy].len
    ensures 0 <= w.m.nodes[w.cx].len && 0 <= w.m.nodes[w.cy].len && w.m.nodes[w.ci].len <= CAPACITY as int && w.m.nodes[w.cx].len <= CAPACITY as int && w.m.nodes[w.cy].len <= CAPACITY as int
    ensures node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys && node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cy].keys && node_kvs::<
        K,
        V
    >(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1) == w.m.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len + 1) == w.m.nodes[w.cy].edge
    ensures w.m.nodes[w.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.ci].ptr),
        w.m.nodes[w.ci].edge.len(),
    ) == w.m.nodes[w.ci].edge
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    panics if false
{
    ghost let pi = w.ci;
    ghost let li = w.cx;
    ghost let ri = w.cy;
    in_hs::<K, V>(&w, k as int, right, c as int);
    let l = p.edge(k);
    let r = p.edge(k + 1);
    assert in_pair::<K, V>(&w, k as int, right, c as int) by {};
    held_links::<K, V, A>(&w.m);
    held_works::<K, V, A>(&w.m);
    pair_nodes::<K, V>(&w.m, pi, k as int, li, ri, p);
    pair_mem::<K, V>(&w.m, li, ri, pi, p);
    return (l, r);
}

pub(module) fn steal_in_op<K, V, A: Allocator>(
    w: Rem<K, V>,
    p: *mut Leaf<K, V>,
    l: *mut Leaf<K, V>,
    r: *mut Leaf<K, V>,
    k: usize,
    right: bool,
    h: usize,
    c: usize,
)
    requires w.m.nodes[w.ci].ptr == p && w.m.nodes[w.cx].ptr == l && w.m.nodes[w.cy].ptr == r && 1 <= h
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires w.cx != w.cy && w.cx != w.ci && w.cy != w.ci && k as int < w.m.nodes[w.ci].keys.len() && k as int < w.m.nodes[w.ci].len
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<
            K,
            V
        >(&w.m, i)
    }
    requires mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.cy) && mem_held::<K, V, A>(&w.m, w.ci)
    requires mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.cy) && mem_link::<K, V>(&w.m, w.ci)
    requires w.m.nodes[w.cx].h == h as int && w.m.nodes[w.cy].h == h as int && w.m.nodes[w.ci].h == h as int + 1
    requires raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len && raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len && raw_len(
        w.m.nodes[w.cy].ptr,
    ) as int == w.m.nodes[w.cy].len
    requires 0 <= w.m.nodes[w.cx].len && 0 <= w.m.nodes[w.cy].len && w.m.nodes[w.ci].len <= CAPACITY as int && w.m.nodes[w.cx].len <= CAPACITY as int && w.m.nodes[w.cy].len <= CAPACITY as int
    requires node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys && node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cy].keys && node_kvs::<
        K,
        V
    >(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1) == w.m.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len + 1) == w.m.nodes[w.cy].edge
    requires w.m.nodes[w.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.ci].ptr),
        w.m.nodes[w.ci].edge.len(),
    ) == w.m.nodes[w.ci].edge
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    requires right ==> c == 1 && w.m.nodes[w.cy].len >= 2 && w.m.nodes[w.cx].len < CAPACITY as int
    requires !right ==> 1 <= c as int && c as int < w.m.nodes[w.cx].len && w.m.nodes[w.cy].len + c as int <= CAPACITY as int
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<
            K,
            V
        >(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.cy) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.cy) && mem_link::<K, V>(&w.m, w.ci)
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len
    ensures w.m.nodes[w.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.ci].ptr),
        w.m.nodes[w.ci].edge.len(),
    ) == w.m.nodes[w.ci].edge
    ensures right ==> raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 && raw_len(w.m.nodes[w.cy].ptr) as int == w.m.nodes[w.cy].len - 1
    ensures !right ==> raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len - c as int && raw_len(
        w.m.nodes[w.cy].ptr,
    ) as int == w.m.nodes[w.cy].len + c as int
    ensures right ==> node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k as int]) && node_kvs::<
        K,
        V
    >(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cy].keys.skip(1)
    ensures right ==> node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys.update(
        k as int,
        w.m.nodes[w.cy].keys[0],
    )
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.take(
        w.m.nodes[w.cx].len - c as int,
    )
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cx].keys.skip(
        w.m.nodes[w.cx].len - c as int + 1,
    ).push(w.m.nodes[w.ci].keys[k as int]).concat(w.m.nodes[w.cy].keys)
    ensures !right ==> node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys.update(
        k as int,
        w.m.nodes[w.cx].keys[w.m.nodes[w.cx].len - c as int],
    )
    ensures right ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 2) == w.m.nodes[w.cx].edge.push(
        w.m.nodes[w.cy].edge[0],
    )
    ensures right ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len) == w.m.nodes[w.cy].edge.skip(
        1,
    )
    ensures !right ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1 - c as int) == w.m.nodes[w.cx].edge.take(
        w.m.nodes[w.cx].len + 1 - c as int,
    )
    ensures !right ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len + 1 + c as int) == w.m.nodes[w.cx].edge.skip(
        w.m.nodes[w.cx].len + 1 - c as int,
    ).concat(w.m.nodes[w.cy].edge)
    panics if false
{
    assert nheld::<K, V, A>(p, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) by {};
    assert p != l && p != r && l != r by {};
    if right {
        p.steal_right_in::<A>(k, l, r, h);
    } else {
        p.steal_left_in::<A>(k, l, r, h, c);
    }
}

pub(module) fn steal_lf<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, right: bool, c: usize) Rem<K, V>
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && in_pair::<K, V>(
        &w,
        k as int,
        right,
        c as int,
    ) && w.m.nodes[w.ci].h == 1 && w.m.nodes[w.ci].ptr == p
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) } && r.z == -1 && r.ci == w.ci && r.cx == w.cx && r.cy == w.cy
    ensures |r| w.m.same_but2_lc(&r.m, w.cx, w.cy) && w.m.same_shape(&r.m) && w.m.same_ptrs_hs(&r.m)
    ensures |r| r.m.nodes[w.cx].len >= 1 && r.m.nodes[w.cy].len >= 1 && r.m.gk == w.m.gk
    ensures |r| r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| right ==> r.m.nodes[w.cx].len == w.m.nodes[w.cx].len + 1 && r.m.nodes[w.cy].len == w.m.nodes[w.cy].len - 1
    ensures |r| !right ==> r.m.nodes[w.cx].len == w.m.nodes[w.cx].len - c as int && r.m.nodes[w.cy].len == w.m.nodes[w.cy].len + c as int
    ensures |r| forall i in 0..w.m.nodes.len() { i == w.cy || r.m.nodes[i].off == w.m.nodes[i].off }
    ensures |r| r.m.nodes[w.cy].off == w.m.nodes[w.cx].off + r.m.nodes[w.cx].len + 1 && w.m.nodes[w.cy].off == w.m.nodes[w.cx].off + w.m.nodes[w.cx].len + 1
    panics if false
{
    ghost let pi = w.ci;
    ghost let li = w.cx;
    ghost let ri = w.cy;
    in_hs::<K, V>(&w, k as int, right, c as int);
    in_g::<K, V>(&w, k as int, right, c as int);
    ghost let a = lf_cut::<K, V>(&w, right, c as int);
    ghost let mut m1 = w.m;
    ghost m1.nodes = w.m.nodes_ird(pi, k as int, a, w.m.nodes.len());
    in_model::<K, V>(&w, &m1, k as int, right, c as int, a);
    steal_lf_mem::<K, V, A>(w, p, k, right, c);
    if right {
        in_kv_r::<K, V>(
            &w,
            &m1,
            k as int,
            a,
            node_kvs::<K, V>(w.m.nodes[li].ptr),
            node_kvs::<K, V>(w.m.nodes[ri].ptr),
            node_kvs::<K, V>(w.m.nodes[pi].ptr),
            raw_len(w.m.nodes[li].ptr) as int,
            raw_len(w.m.nodes[ri].ptr) as int,
        );
    } else {
        in_kv_l::<K, V>(
            &w,
            &m1,
            k as int,
            c as int,
            a,
            node_kvs::<K, V>(w.m.nodes[li].ptr),
            node_kvs::<K, V>(w.m.nodes[ri].ptr),
            node_kvs::<K, V>(w.m.nodes[pi].ptr),
            raw_len(w.m.nodes[li].ptr) as int,
            raw_len(w.m.nodes[ri].ptr) as int,
        );
    }
    let mut w1 = Rem::<K, V> {};
    ghost w1.m = m1;
    ghost w1.z = -1;
    ghost w1.ci = pi;
    ghost w1.cx = li;
    ghost w1.cy = ri;
    close_steal_leaf::<K, V, A>(&w, &w1);
    return w1;
}

pub(module) lemma ad_kids<K, V>(ad: &Ad<K, V>, lo: int, a: int, b: int, right: bool)
    requires ad.m.model_wf() && 0 <= ad.c1 && ad.c1 < ad.m.nodes.len() && ad.m.nodes[ad.c1].h > 0 && ad.hi1 == ad.m.nodes[ad.c1].len + 1
    requires right ==> 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.m.nodes[ad.c2].h > 0 && b == ad.m.nodes[ad.c2].len + 1
    requires 0 <= lo && lo <= ad.hi1 && 0 <= a && a <= b
    ensures forall j in lo..ad.hi1 { kid_at::<K, V>(&ad.m, ad.c1, j) }
    ensures forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c1 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c1].ch.len() || ad.m.nodes[ad.c1].ch[ad.m.nodes[i].pidx] == i
    }
    ensures right ==> forall j in a..b { kid_at::<K, V>(&ad.m, ad.c2, j) }
    ensures right ==> forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }
{
    kids_range::<K, V>(&ad.m, ad.c1, lo, ad.hi1);
    kids_one::<K, V>(&ad.m, ad.c1);
    if right {
        kids_range::<K, V>(&ad.m, ad.c2, a, b);
        kids_one::<K, V>(&ad.m, ad.c2);
    }
}

pub(module) lemma in_mems<K, V, A: Allocator>(w: &Rem<K, V>, ad: &Ad<K, V>, k: int, right: bool, c: int, a: int)
    requires in_pair::<K, V>(w, k, right, c) && w.m.nodes[w.ci].h > 1 && a == lf_cut::<K, V>(w, right, c) && w.m.ird_rel(
        &ad.m,
        w.ci,
        k,
        a,
    ) && w.m.ird_ups(&ad.m, w.ci, k, a)
    requires ad.m.model_wf() && w.m.same_ptrs_hs(&ad.m)
    requires ad.c1 == w.cy && (right ==> ad.hi1 == w.m.nodes[w.cy].len) && (!right ==> ad.hi1 == w.m.nodes[w.cy].len + c + 1)
    requires right ==> ad.c2 == w.cx && ad.lo2 == a && ad.hi2 == a + 1
    requires !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures forall i in 0..ad.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&ad.m, i) }
    ensures forall i in 0..ad.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, 0)
    }
{
    in_hs::<K, V>(w, k, right, c);
    in_g::<K, V>(w, k, right, c);
    ird_mems::<K, V, A>(&w.m, ad, w.ci, k, a, right, w.cx, w.cy);
}

pub(module) spec fn mg_pair<K, V>(w: &Rem<K, V>, k: int) bool {
    let m = &w.m;
    let p = w.ci;
    if p < 0 || p >= m.nodes.len() || k < 0 || k + 1 >= m.nodes[p].ch.len() {
        return false;
    }
    let l = w.cx;
    let r = w.cy;
    return m.model_wf() && m.nodes[p].h > 0 && k < m.nodes[p].len && l == m.nodes[p].ch[k] && r == m.nodes[p].ch[k + 1] && 0 <= l && l < m.nodes.len() && 0 <= r && r < m.nodes.len() && m.nodes[l].len + 1 + m.nodes[r].len <= CAPACITY as int;
}

pub(module) lemma mg_hs<K, V>(w: &Rem<K, V>, k: int)
    requires mg_pair::<K, V>(w, k)
    ensures w.m.model_wf() && w.m.nodes[w.ci].h > 0 && w.m.nodes[w.cx].h == w.m.nodes[w.ci].h - 1 && w.m.nodes[w.cy].h == w.m.nodes[w.ci].h - 1
    ensures 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    ensures w.cx != w.cy && w.cx != w.ci && w.cy != w.ci && w.cy != 0 && 0 <= k && k < w.m.nodes[w.ci].len && w.m.nodes[w.ci].len <= CAPACITY as int
    ensures w.m.nodes[w.ci].ch.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].edge.len() == w.m.nodes[w.ci].len + 1 && w.m.nodes[w.ci].keys.len() == w.m.nodes[w.ci].len
    ensures w.m.nodes[w.cx].keys.len() == w.m.nodes[w.cx].len && w.m.nodes[w.cy].keys.len() == w.m.nodes[w.cy].len && w.m.nodes[w.cx].len >= 0 && w.m.nodes[w.cy].len >= 0
    ensures w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len <= CAPACITY as int && w.cx == w.m.nodes[w.ci].ch[k] && w.cy == w.m.nodes[w.ci].ch[k + 1]
    ensures w.m.mg_g(w.ci, k) && w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy).len() == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
{
    assert mg_pair::<K, V>(w, k) by {};
    w.m.keys_len(w.ci);
    w.m.inner_at(w.ci);
    w.m.pair_of(w.ci, k, w.cx, w.cy);
    w.m.pk_len(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
}

@opaque
spec fn merge_models<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int) bool {
    return mg_pair::<K, V>(w, k) && w.m.filled(w.z) && (w.z == -1 || w.z == w.cx || w.z == w.cy) && w.m.mg_rel(
        m1,
        w.ci,
        k,
    ) && m1.drop_rel(m2, w.cy);
}

pub(module) lemma mgd_in<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires mg_pair::<K, V>(w, k) && w.m.filled(w.z) && (w.z == -1 || w.z == w.cx || w.z == w.cy)
    requires w.m.mg_rel(m1, w.ci, k) && m1.drop_rel(m2, w.cy)
    ensures merge_models::<K, V>(w, m1, m2, k)
{}

lemma mgd_out<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k)
    ensures mg_pair::<K, V>(w, k) && w.m.filled(w.z) && (w.z == -1 || w.z == w.cx || w.z == w.cy)
    ensures w.m.mg_rel(m1, w.ci, k) && m1.drop_rel(m2, w.cy)
{}

lemma merge_fill_at<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int, i: int)
    requires merge_models::<K, V>(w, m1, m2, k) && 0 <= i && i < w.m.nodes.len() - 1
    ensures i == ren(w.ci, w.cy, w.m.nodes.len()) || m2.nodes[i].len >= 1
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    let l = w.cx;
    let r = w.cy;
    let p = w.ci;
    w.m.mg_open(m1, p, k, l, r, w.m.pk(l, w.m.nodes[p].keys[k], r));
    assert m1.nodes.len() == n by {};
    m1.drop_get(m2, r, i, src(i, r, n));
    let s = src(i, r, n);
    ren_src(i, r, n, p);
    if s == p {
        assert i == ren(p, r, n) by {};
    } else if s == l {
        assert m2.nodes[i].len == m1.nodes[l].len && m1.nodes[l].len >= 1 by {};
    } else {
        w.m.mg_get(m1, p, k, s);
        w.m.fill_at(w.z, s);
        assert m2.nodes[i].len >= 1 by {};
    }
}

pub(module) lemma ren_src(i: int, x: int, n: int, p: int)
    requires 0 <= i && i < n - 1 && 0 <= p && p < n && p != x && 0 <= x && x < n
    ensures src(i, x, n) == p == (i == ren(p, x, n)) && src(i, x, n) != x && 0 <= src(i, x, n) && src(i, x, n) < n
{}

pub(module) lemma mg_model<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires mg_pair::<K, V>(w, k) && w.m.filled(w.z) && (w.z == -1 || w.z == w.cx || w.z == w.cy)
    requires m1.nodes == w.m.nodes_mg(w.ci, k, w.m.nodes.len()) && m1.nodes.len() == w.m.nodes.len() && m1.gk == w.m.gk
    requires m2.nodes == m1.nodes_drop(w.cy, m1.nodes.len(), m1.nodes.len() - 1) && m2.gk == m1.gk
    ensures w.m.mg_rel(m1, w.ci, k) && m1.drop_rel(m2, w.cy) && w.m.drop_ptrs_hs(m2, w.cy)
    ensures m2.model_wf() && m2.nodes.len() == w.m.nodes.len() - 1 && m2.gk == w.m.gk
    ensures m2.nodes[0].off == w.m.nodes[0].off && m2.nodes[0].sz == w.m.nodes[0].sz
    ensures m2.filled(ren(w.ci, w.cy, w.m.nodes.len()))
{
    mg_hs::<K, V>(w, k);
    w.m.mg_intro(m1, w.ci, k);
    w.m.mg_wf(m1, w.ci, k);
    w.m.mg_nodes(m1, w.ci, k);
    m1.drop_mk(m2, w.cy);
    m1.drop_wf(m2, w.cy);
    m1.drop_to_ptrs_hs(m2, w.cy);
    w.m.drop_ptrs_hs_pre(m1, m2, w.cy);
    mgd_in::<K, V>(w, m1, m2, k);
    mg_fills::<K, V>(w, m1, m2, k);
}

lemma mg_fills<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k) && m2.nodes.len() == w.m.nodes.len() - 1
    ensures m2.filled(ren(w.ci, w.cy, w.m.nodes.len()))
{
    let n = w.m.nodes.len();
    let z = ren(w.ci, w.cy, n);
    let mut i: int = 0;
    while i < n - 1
        invariant 0 <= i && i <= n - 1 && forall j in 0..i { j == z || m2.nodes[j].len >= 1 }
        decreases n - 1 - i
    {
        merge_fill_at::<K, V>(w, m1, m2, k, i);
        i += 1;
    }
    m2.fill_of_n(z, n - 1);
}

@opaque
spec fn mg_ad<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>, _k: int) bool {
    let n = w.m.nodes.len();
    if w.cx < 0 || w.cx >= n || w.cy < 0 || w.cy >= n || w.ci < 0 || w.ci >= n {
        return false;
    }
    let ln = w.m.nodes[w.cx].len;
    let rn = w.m.nodes[w.cy].len;
    return ad.c1 == ren(w.ci, w.cy, n) && ad.hi1 == w.m.nodes[w.ci].len && (w.m.nodes[w.cy].h > 0 ==> ad.c2 == ren(
        w.cx,
        w.cy,
        n,
    ) && ad.lo2 == ln + 1 && ad.hi2 == ln + rn + 2) && (w.m.nodes[w.cy].h <= 0 ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0);
}

lemma link_mv<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, s: int, j: int)
    requires 0 <= s && s < m0.nodes.len() && 0 <= j && j < m1.nodes.len()
    requires m1.nodes[j].ptr == m0.nodes[s].ptr && m1.mparent(m1.nodes[j].par) == m0.mparent(m0.nodes[s].par) && m1.nodes[j].pidx == m0.nodes[s].pidx
    requires mem_link::<K, V>(m0, s)
    ensures mem_link::<K, V>(m1, j)
{}

pub(module) lemma mg_ad_in<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>, k: int)
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires ad.c1 == ren(w.ci, w.cy, w.m.nodes.len()) && ad.hi1 == w.m.nodes[w.ci].len
    requires w.m.nodes[w.cy].h > 0 ==> ad.c2 == ren(w.cx, w.cy, w.m.nodes.len()) && ad.lo2 == w.m.nodes[w.cx].len + 1 && ad.hi2 == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    requires w.m.nodes[w.cy].h <= 0 ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    ensures mg_ad::<K, V>(w, ad, k)
{}

lemma body_mv<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, s: int, j: int)
    requires 0 <= s && s < m0.nodes.len() && 0 <= j && j < m1.nodes.len()
    requires m1.nodes[j].ptr == m0.nodes[s].ptr && m1.nodes[j].h == m0.nodes[s].h && m1.nodes[j].len == m0.nodes[s].len && m1.nodes[j].keys == m0.nodes[s].keys && m1.nodes[j].edge == m0.nodes[s].edge
    requires mem_body::<K, V, A>(m0, s)
    ensures mem_body::<K, V, A>(m1, j)
{}

lemma merge_body_at<K, V, A: Allocator>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    k: int,
    j: int,
)
    requires merge_models::<K, V>(w, m1, m2, k) && 0 <= j && j < w.m.nodes.len() - 1
    requires src(j, w.cy, w.m.nodes.len()) != w.cx && src(j, w.cy, w.m.nodes.len()) != w.ci
    requires mem_body::<K, V, A>(&w.m, src(j, w.cy, w.m.nodes.len()))
    ensures mem_body::<K, V, A>(m2, j)
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    let s = src(j, w.cy, n);
    ren_src(j, w.cy, n, w.ci);
    w.m.mg_get(m1, w.ci, k, s);
    m1.drop_get(m2, w.cy, j, s);
    body_mv::<K, V, A>(&w.m, m2, s, j);
}

lemma merge_link_at<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, ad: &Ad<K, V>, k: int, j: int)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k) && 0 <= j && j < w.m.nodes.len() - 1
    requires src(j, w.cy, w.m.nodes.len()) != w.cx && src(j, w.cy, w.m.nodes.len()) != w.ci
    requires mem_link::<K, V>(&w.m, src(j, w.cy, w.m.nodes.len()))
    ensures mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k + 1)
{
    mgd_out::<K, V>(w, m1, &ad.m, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    let s = src(j, w.cy, n);
    ren_src(j, w.cy, n, w.ci);
    w.m.mg_nodes(m1, w.ci, k);
    m1.drop_get(&ad.m, w.cy, j, s);
    w.m.mg_pos(m1, w.ci, k, s);
    if m1.nodes[s].par == w.m.nodes[s].par && m1.nodes[s].pidx == w.m.nodes[s].pidx && w.m.nodes[s].par != w.cy {
        w.m.same_ptrs_hs_at(m1, s);
        w.m.mparent_same(m1, w.m.nodes[s].par);
        m1.drop_par(&ad.m, w.cy, w.m.nodes[s].par);
        assert ad.m.nodes[j].par == ren(w.m.nodes[s].par, w.cy, n) && ad.m.nodes[j].pidx == w.m.nodes[s].pidx && ad.m.nodes[j].ptr == w.m.nodes[s].ptr by {};
        link_mv::<K, V>(&w.m, &ad.m, s, j);
    } else if w.m.nodes[s].par == w.cy {
        assert m1.nodes[s].par == w.cx && w.m.nodes[w.cx].len + 1 <= m1.nodes[s].pidx && m1.nodes[s].pidx < w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2 && w.m.nodes[w.cy].h > 0 by {};
        assert ad.c2 == ren(w.cx, w.cy, n) && ad.lo2 == w.m.nodes[w.cx].len + 1 && ad.hi2 == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2 by {};
        adopt_stale_second::<K, V>(ad, j, k + 1);
    } else {
        assert m1.nodes[s].par == w.ci && k + 1 <= m1.nodes[s].pidx && m1.nodes[s].pidx < w.m.nodes[w.ci].len by {};
        assert ad.c1 == ren(w.ci, w.cy, n) && ad.hi1 == w.m.nodes[w.ci].len by {};
        adopt_stale_first::<K, V>(ad, j, k + 1);
    }
}

lemma adopt_stale_first<K, V>(ad: &Ad<K, V>, i: int, lo: int)
    requires 0 <= i && i < ad.m.nodes.len() && i < ad.m.nodes.len() && ad.m.nodes[i].par == ad.c1 && lo <= ad.m.nodes[i].pidx && ad.m.nodes[i].pidx < ad.hi1
    ensures ad_st::<K, V>(ad, i, lo)
{}

lemma adopt_stale_second<K, V>(ad: &Ad<K, V>, i: int, lo: int)
    requires 0 <= i && i < ad.m.nodes.len() && i < ad.m.nodes.len() && ad.m.nodes[i].par == ad.c2 && ad.lo2 <= ad.m.nodes[i].pidx && ad.m.nodes[i].pidx < ad.hi2
    ensures ad_st::<K, V>(ad, i, lo)
{}

lemma mgd_mems<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, ad: &Ad<K, V>, k: int)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k)
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures forall j in 0..w.m.nodes.len() - 1 {
        j == ren(w.cx, w.cy, w.m.nodes.len()) || j == ren(w.ci, w.cy, w.m.nodes.len()) || mem_body::<K, V, A>(&ad.m, j)
    }
    ensures forall j in 0..w.m.nodes.len() - 1 {
        j == ren(w.cx, w.cy, w.m.nodes.len()) || j == ren(w.ci, w.cy, w.m.nodes.len()) || mem_link::<K, V>(&ad.m, j) || ad_st::<
            K,
            V
        >(ad, j, k + 1)
    }
{
    mgd_out::<K, V>(w, m1, &ad.m, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    let lx = ren(w.cx, w.cy, n);
    let px = ren(w.ci, w.cy, n);
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1
        invariant forall q in 0..j { q == lx || q == px || mem_body::<K, V, A>(&ad.m, q) }
        invariant forall q in 0..j { q == lx || q == px || mem_link::<K, V>(&ad.m, q) || ad_st::<K, V>(ad, q, k + 1) }
        decreases n - 1 - j
    {
        if j != lx && j != px {
            ren_src(j, w.cy, n, w.cx);
            ren_src(j, w.cy, n, w.ci);
            merge_body_at::<K, V, A>(w, m1, &ad.m, k, j);
            merge_link_at::<K, V>(w, m1, ad, k, j);
        }
        j += 1;
    }
}

lemma mgd_l<K, V>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    k: int,
    nl: Seq<(K, V)>,
    ll: int,
    el: Seq<usize>,
)
    requires merge_models::<K, V>(w, m1, m2, k)
    requires nl == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]).concat(w.m.nodes[w.cy].keys) && ll == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    requires w.m.nodes[w.cx].h > 0 ==> el == w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge)
    ensures 0 <= ren(w.cx, w.cy, w.m.nodes.len()) && ren(w.cx, w.cy, w.m.nodes.len()) < m2.nodes.len() && m2.nodes[ren(
        w.cx,
        w.cy,
        w.m.nodes.len(),
    )].ptr == w.m.nodes[w.cx].ptr && m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].h == w.m.nodes[w.cx].h
    ensures m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].len == ll && m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].keys == nl && ll <= CAPACITY as int
    ensures w.m.nodes[w.cx].h > 0 ==> m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].edge == el && el.len() == ll + 1
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    w.m.mg_open(m1, w.ci, k, w.cx, w.cy, w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy));
    w.m.pk_def(w.cx, w.m.nodes[w.ci].keys[k], w.cy);
    ren_src(ren(w.cx, w.cy, w.m.nodes.len()), w.cy, n, w.cx);
    m1.drop_get(m2, w.cy, ren(w.cx, w.cy, w.m.nodes.len()), w.cx);
    if w.m.nodes[w.cx].h > 0 {
        w.m.kid_lens(w.cx, w.cy);
    }
}

lemma mgd_lx<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k)
    ensures 0 <= ren(w.cx, w.cy, w.m.nodes.len()) && ren(w.cx, w.cy, w.m.nodes.len()) < m2.nodes.len() && m2.nodes[ren(
        w.cx,
        w.cy,
        w.m.nodes.len(),
    )].ptr == w.m.nodes[w.cx].ptr && m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].h == w.m.nodes[w.cx].h
    ensures m2.nodes[ren(w.cx, w.cy, w.m.nodes.len())].len == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    w.m.mg_open(m1, w.ci, k, w.cx, w.cy, w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy));
    ren_src(ren(w.cx, w.cy, w.m.nodes.len()), w.cy, n, w.cx);
    m1.drop_get(m2, w.cy, ren(w.cx, w.cy, w.m.nodes.len()), w.cx);
}

lemma mgd_p<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k)
    ensures 0 <= ren(w.ci, w.cy, w.m.nodes.len()) && ren(w.ci, w.cy, w.m.nodes.len()) < m2.nodes.len() && m2.nodes[ren(
        w.ci,
        w.cy,
        w.m.nodes.len(),
    )].ptr == w.m.nodes[w.ci].ptr && m2.nodes[ren(w.ci, w.cy, w.m.nodes.len())].h == w.m.nodes[w.ci].h
    ensures m2.nodes[ren(w.ci, w.cy, w.m.nodes.len())].len == w.m.nodes[w.ci].len - 1 && m2.nodes[ren(
        w.ci,
        w.cy,
        w.m.nodes.len(),
    )].keys == del::<(K, V)>(w.m.nodes[w.ci].keys, k)
    ensures m2.nodes[ren(w.ci, w.cy, w.m.nodes.len())].edge == del::<usize>(w.m.nodes[w.ci].edge, k + 1) && m2.nodes[ren(
        w.ci,
        w.cy,
        w.m.nodes.len(),
    )].edge.len() == w.m.nodes[w.ci].len && w.m.nodes[w.ci].len <= CAPACITY as int
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    w.m.mg_open(m1, w.ci, k, w.cx, w.cy, w.m.pk(w.cx, w.m.nodes[w.ci].keys[k], w.cy));
    ren_src(ren(w.ci, w.cy, w.m.nodes.len()), w.cy, n, w.ci);
    m1.drop_get(m2, w.cy, ren(w.ci, w.cy, w.m.nodes.len()), w.ci);
    del_len::<usize>(w.m.nodes[w.ci].edge, k + 1);
}

lemma mgd_lnk<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int, x: int)
    requires merge_models::<K, V>(w, m1, m2, k) && 0 <= x && x < w.m.nodes.len() && x != w.cy && w.m.nodes[x].par != w.cy
    requires w.m.nodes[x].par != w.ci || w.m.nodes[x].pidx <= k + 1
    ensures m2.mparent(m2.nodes[ren(x, w.cy, w.m.nodes.len())].par) == w.m.mparent(w.m.nodes[x].par)
    ensures m2.nodes[ren(x, w.cy, w.m.nodes.len())].pidx == w.m.nodes[x].pidx && m2.nodes[ren(x, w.cy, w.m.nodes.len())].ptr == w.m.nodes[x].ptr
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    let n = w.m.nodes.len();
    w.m.mg_nodes(m1, w.ci, k);
    ren_src(ren(x, w.cy, n), w.cy, n, x);
    m1.drop_get(m2, w.cy, ren(x, w.cy, n), x);
    w.m.mg_link(m1, w.ci, k, x);
    w.m.same_ptrs_hs_at(m1, x);
    w.m.mparent_same(m1, w.m.nodes[x].par);
    m1.drop_par(m2, w.cy, w.m.nodes[x].par);
}

lemma mgd_lb<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k) && mem_link::<K, V>(&w.m, w.cx)
    requires raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    requires node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]).concat(
        w.m.nodes[w.cy].keys,
    )
    requires w.m.nodes[w.cx].h > 0 ==> bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2,
    ) == w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge)
    ensures mem_body::<K, V, A>(m2, ren(w.cx, w.cy, w.m.nodes.len())) && mem_link::<K, V>(
        m2,
        ren(w.cx, w.cy, w.m.nodes.len()),
    )
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    w.m.pair_of(w.ci, k, w.cx, w.cy);
    let nl = w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]).concat(w.m.nodes[w.cy].keys);
    let el = w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge);
    mgd_l::<K, V>(w, m1, m2, k, nl, w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len, el);
    if w.m.nodes[w.cx].h > 0 {
        bits_n::<K, V>(
            slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
            w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2,
            el.len(),
            el,
        );
    }
    body_of::<K, V, A>(m2, ren(w.cx, w.cy, w.m.nodes.len()));
    mgd_lnk::<K, V>(w, m1, m2, k, w.cx);
    link_mv::<K, V>(&w.m, m2, w.cx, ren(w.cx, w.cy, w.m.nodes.len()));
}

lemma mgd_pb<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, k: int)
    requires merge_models::<K, V>(w, m1, m2, k) && mem_link::<K, V>(&w.m, w.ci)
    requires raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len - 1 && node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == del::<
        (K, V)
    >(w.m.nodes[w.ci].keys, k)
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.ci].ptr), w.m.nodes[w.ci].len) == del::<usize>(
        w.m.nodes[w.ci].edge,
        k + 1,
    )
    ensures mem_body::<K, V, A>(m2, ren(w.ci, w.cy, w.m.nodes.len())) && mem_link::<K, V>(
        m2,
        ren(w.ci, w.cy, w.m.nodes.len()),
    )
{
    mgd_out::<K, V>(w, m1, m2, k);
    mg_hs::<K, V>(w, k);
    w.m.par_range(w.ci);
    w.m.keys_len(w.ci);
    mgd_p::<K, V>(w, m1, m2, k);
    body_of::<K, V, A>(m2, ren(w.ci, w.cy, w.m.nodes.len()));
    mgd_lnk::<K, V>(w, m1, m2, k, w.ci);
    link_mv::<K, V>(&w.m, m2, w.ci, ren(w.ci, w.cy, w.m.nodes.len()));
}

lemma merge_mem_pair<K, V, A: Allocator>(ad: &Ad<K, V>, n: int, x: int, y: int, lo: int)
    requires ad.m.nodes.len() == n
    requires forall j in 0..n { j == x || j == y || mem_body::<K, V, A>(&ad.m, j) }
    requires forall j in 0..n { j == x || j == y || mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, lo) }
    requires mem_body::<K, V, A>(&ad.m, x) && mem_link::<K, V>(&ad.m, x) && mem_body::<K, V, A>(&ad.m, y) && mem_link::<
        K,
        V
    >(&ad.m, y)
    ensures forall j in 0..n { mem_body::<K, V, A>(&ad.m, j) }
    ensures forall j in 0..n { mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, lo) }
{}

lemma edge_held<K, V, A: Allocator>(bits: usize, n: *mut Leaf<K, V>, h: int)
    requires bits != 0 && node_at::<K, V>(bits) == n && (bits & 1) == 1 == (h == 0) && nheld::<K, V, A>(n, h)
    ensures edge_ok::<K, V, A>(bits)
{}

lemma held_after_merge<K, V, A: Allocator>(m: &Model<(K, V), K, V>, x: int, y: int, z: int)
    requires forall i in 0..m.nodes.len() { i == x || i == y || i == z || mem_held::<K, V, A>(m, i) }
    requires mem_held::<K, V, A>(m, x) && mem_held::<K, V, A>(m, z)
    ensures forall i in 0..m.nodes.len() { i == y || mem_held::<K, V, A>(m, i) }
{}

spec fn mg_tj<K, V>(w: &Rem<K, V>) int {
    return if w.cy + 1 == w.m.nodes.len() {
        w.ci
    } else {
        w.cy
    };
}

lemma mg_wgi<K, V, A: Allocator>(w: Rem<K, V>, ad: &Ad<K, V>, k: usize)
    requires w.m.nodes.len() >= 2 && ad.m.nodes.len() == w.m.nodes.len() - 1
    requires 0 <= mg_tj::<K, V>(&w) && mg_tj::<K, V>(&w) < w.m.nodes.len() - 1 && ad.m.nodes[mg_tj::<K, V>(&w)].h >= 0
    requires forall j in 0..w.m.nodes.len() - 1 { j == mg_tj::<K, V>(&w) || mem_held::<K, V, A>(&ad.m, j) }
    requires nheld::<K, V, A>(ad.m.nodes[mg_tj::<K, V>(&w)].ptr, ad.m.nodes[mg_tj::<K, V>(&w)].h)
    requires forall j in 0..w.m.nodes.len() - 1 {
        j == mg_tj::<K, V>(&w) || ad.m.nodes[j].ptr != ad.m.nodes[mg_tj::<K, V>(&w)].ptr
    }
    requires forall j in 0..w.m.nodes.len() - 1 { mem_body::<K, V, A>(&ad.m, j) }
    requires forall j in 0..w.m.nodes.len() - 1 { mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k as int + 1) }
    ensures forall j in 0..ad.m.nodes.len() { mem_held::<K, V, A>(&ad.m, j) && mem_body::<K, V, A>(&ad.m, j) }
    ensures forall j in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k as int + 1) }
{
    let tj = mg_tj::<K, V>(&w);
    let n = w.m.nodes.len() - 1;
    let t = ad.m.nodes[tj].ptr;
    assert mem_body::<K, V, A>(&ad.m, tj) && (mem_link::<K, V>(&ad.m, tj) || ad_st::<K, V>(ad, tj, k as int + 1)) by {};
    assert forall j in 0..n { j == tj || mem_body::<K, V, A>(&ad.m, j) } by {};
    assert forall j in 0..n { j == tj || mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k as int + 1) } by {};
    fits_def::<K, V, A>(
        t,
        ad.m.nodes[tj].h,
        ad.m.nodes[tj].len,
        ad.m.nodes[tj].keys,
        raw_parent(t),
        raw_pidx(t) as int,
        ad.m.nodes[tj].edge,
    );
    let l0 = raw_len(t);
    let kv0 = kvs_take::<K, V>(t, ad.m.nodes[tj].len);
    let e0 = slot_edges::<K, V>(t);
    let p0 = raw_parent(t);
    let i0 = raw_pidx(t);
    ghost unsafe (*t).gi = tj;
    assert raw_len(t) == l0 && raw_parent(t) == p0 && raw_pidx(t) == i0 by {};
    assert kvs_take::<K, V>(t, ad.m.nodes[tj].len) == kv0 by {};
    assert slot_edges::<K, V>(t) == e0 by {};
    fits_def::<K, V, A>(
        t,
        ad.m.nodes[tj].h,
        ad.m.nodes[tj].len,
        ad.m.nodes[tj].keys,
        raw_parent(t),
        raw_pidx(t) as int,
        ad.m.nodes[tj].edge,
    );
    assert mem_held::<K, V, A>(&ad.m, tj) by {};
    assert mem_body::<K, V, A>(&ad.m, tj) by {};
    assert mem_link::<K, V>(&ad.m, tj) || ad_st::<K, V>(ad, tj, k as int + 1) by {};
    assert forall j in 0..n { j == tj || mem_body::<K, V, A>(&ad.m, j) } by {};
    assert forall j in 0..n { j == tj || mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k as int + 1) } by {};
}

lemma mg_held_mv<K, V, A: Allocator>(w: &Rem<K, V>, ad: &Ad<K, V>)
    requires w.m.nodes.len() >= 2 && 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires w.cx != w.cy && w.cx != w.ci && w.cy != w.ci
    requires w.m.drop_ptrs_hs(&ad.m, w.cy)
    requires forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    requires mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures forall j in 0..w.m.nodes.len() - 1 { j == mg_tj::<K, V>(w) || mem_held::<K, V, A>(&ad.m, j) }
    ensures 0 <= mg_tj::<K, V>(w) && mg_tj::<K, V>(w) < w.m.nodes.len() - 1 && ad.m.nodes[mg_tj::<K, V>(w)].h >= 0
    ensures nheld::<K, V, A>(ad.m.nodes[mg_tj::<K, V>(w)].ptr, ad.m.nodes[mg_tj::<K, V>(w)].h)
    ensures forall j in 0..w.m.nodes.len() - 1 {
        j == mg_tj::<K, V>(w) || ad.m.nodes[j].ptr != ad.m.nodes[mg_tj::<K, V>(w)].ptr
    }
{
    let n = w.m.nodes.len();
    held_after_merge::<K, V, A>(&w.m, w.cx, w.cy, w.ci);
    if w.cy == n - 1 {
        held_mv_b::<K, V, A>(&w.m, &ad.m, w.cy, w.ci);
    } else {
        held_mv_a::<K, V, A>(&w.m, &ad.m, w.cy);
    }
}

lemma held_mv_a<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, y: int)
    requires m0.nodes.len() >= 2 && 0 <= y && y < m0.nodes.len() - 1 && m0.drop_ptrs_hs(m2, y)
    requires forall i in 0..m0.nodes.len() { i == y || mem_held::<K, V, A>(m0, i) }
    ensures forall j in 0..m0.nodes.len() - 1 { j == y || mem_held::<K, V, A>(m2, j) }
    ensures m2.nodes[y].h >= 0 && nheld::<K, V, A>(m2.nodes[y].ptr, m2.nodes[y].h) && raw_gi(m2.nodes[y].ptr) == m0.nodes.len() - 1
    ensures forall j in 0..m0.nodes.len() - 1 { j == y || m2.nodes[j].ptr != m2.nodes[y].ptr }
{
    let n = m0.nodes.len();
    m0.drop_ptrs_hs_at(m2, y, y);
    assert mem_held::<K, V, A>(m0, n - 1) by {};
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1
        invariant forall q in 0..j { q == y || mem_held::<K, V, A>(m2, q) && m2.nodes[q].ptr != m2.nodes[y].ptr }
        decreases n - 1 - j
    {
        if j != y {
            m0.drop_ptrs_hs_at(m2, y, j);
            assert mem_held::<K, V, A>(m0, j) by {};
        }
        j += 1;
    }
}

lemma held_mv_b<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, y: int, z: int)
    requires m0.nodes.len() >= 2 && y == m0.nodes.len() - 1 && 0 <= z && z < y && m0.drop_ptrs_hs(m2, y)
    requires forall i in 0..m0.nodes.len() { i == y || mem_held::<K, V, A>(m0, i) }
    ensures forall j in 0..m0.nodes.len() - 1 { j == z || mem_held::<K, V, A>(m2, j) }
    ensures m2.nodes[z].h >= 0 && nheld::<K, V, A>(m2.nodes[z].ptr, m2.nodes[z].h) && raw_gi(m2.nodes[z].ptr) == z
    ensures forall j in 0..m0.nodes.len() - 1 { j == z || m2.nodes[j].ptr != m2.nodes[z].ptr }
{
    let n = m0.nodes.len();
    m0.drop_ptrs_hs_at(m2, y, z);
    assert mem_held::<K, V, A>(m0, z) && m2.nodes[z].ptr == m0.nodes[z].ptr && m2.nodes[z].h == m0.nodes[z].h by {};
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1
        invariant forall q in 0..j { q == z || mem_held::<K, V, A>(m2, q) && m2.nodes[q].ptr != m2.nodes[z].ptr }
        decreases n - 1 - j
    {
        if j != z {
            m0.drop_ptrs_hs_at(m2, y, j);
            assert mem_held::<K, V, A>(m0, j) by {};
        }
        j += 1;
    }
}

pub(module) fn free_node<K, V, A: Allocator>(alloc: &mut A, e: Edge<K, V, A>, n: *mut Leaf<K, V>, h: usize)
    requires e.bits != 0 && node_at::<K, V>(e.bits) == n && (e.bits & 1) == 1 == (h == 0) && nheld::<K, V, A>(
        n,
        h as int,
    )
{
    edge_held::<K, V, A>(e.bits, n, h as int);
    free_edge::<K, V, A>(alloc, e);
}

pub(module) lemma mg_gone<K, V>(w: &Rem<K, V>, k: int)
    requires mg_pair::<K, V>(w, k)
    ensures w.m.nodes[w.ci].edge[k + 1] != 0 && node_at::<K, V>(w.m.nodes[w.ci].edge[k + 1]) == w.m.nodes[w.cy].ptr
    ensures (w.m.nodes[w.ci].edge[k + 1] & 1) == 1 == (w.m.nodes[w.cy].h == 0)
{
    assert mg_pair::<K, V>(w, k) by {};
    w.m.wf_at(w.ci);
    w.m.inner_at(w.ci);
    w.m.link_of(w.ci, k + 1);
    w.m.pair_of(w.ci, k, w.cx, w.cy);
}

lemma mgd_apart<K, V>(w: &Rem<K, V>, m2: &Model<(K, V), K, V>)
    requires w.m.nodes.len() >= 2 && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires w.m.drop_ptrs_hs(m2, w.cy)
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    requires w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    ensures forall j in 0..w.m.nodes.len() - 1 { m2.nodes[j].ptr != w.m.nodes[w.cy].ptr }
{
    let n = w.m.nodes.len();
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1 && forall q in 0..j { m2.nodes[q].ptr != w.m.nodes[w.cy].ptr }
        decreases n - 1 - j
    {
        w.m.drop_ptrs_hs_at(m2, w.cy, j);
        j += 1;
    }
}

pub(module) lemma mgd_all<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, ad: &Ad<K, V>, k: int)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k) && ad.m.nodes.len() + 1 == w.m.nodes.len()
    requires w.m.drop_ptrs_hs(&ad.m, w.cy)
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    requires mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.ci)
    requires forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    requires w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    requires raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    requires node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k]).concat(
        w.m.nodes[w.cy].keys,
    )
    requires w.m.nodes[w.cx].h > 0 ==> bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2,
    ) == w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge)
    requires raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len - 1 && node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == del::<
        (K, V)
    >(w.m.nodes[w.ci].keys, k)
    requires bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.ci].ptr), w.m.nodes[w.ci].len) == del::<usize>(
        w.m.nodes[w.ci].edge,
        k + 1,
    )
    ensures forall j in 0..w.m.nodes.len() - 1 { mem_body::<K, V, A>(&ad.m, j) }
    ensures forall j in 0..w.m.nodes.len() - 1 { mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k + 1) }
    ensures forall j in 0..w.m.nodes.len() - 1 { ad.m.nodes[j].ptr != w.m.nodes[w.cy].ptr }
{
    mgd_mems::<K, V, A>(w, m1, ad, k);
    mgd_lb::<K, V, A>(w, m1, &ad.m, k);
    mgd_pb::<K, V, A>(w, m1, &ad.m, k);
    merge_mem_pair::<K, V, A>(
        ad,
        w.m.nodes.len() - 1,
        ren(w.cx, w.cy, w.m.nodes.len()),
        ren(w.ci, w.cy, w.m.nodes.len()),
        k + 1,
    );
    mgd_apart::<K, V>(w, &ad.m);
}

pub(module) lemma merge_adopt_parent<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, ad: &Ad<K, V>, k: int)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k) && ad.m.model_wf()
    ensures ad.hi1 == ad.m.nodes[ad.c1].len + 1 && 0 <= ad.c1 && ad.c1 < ad.m.nodes.len() && ad.m.nodes[ad.c1].h > 0 && ad.m.nodes[ad.c1].len <= CAPACITY as int
    ensures ad.m.nodes[ad.c1].ptr == w.m.nodes[w.ci].ptr && 0 <= k + 1 && k + 1 <= ad.hi1
    ensures ad.c1 == ren(w.ci, w.cy, w.m.nodes.len()) && ad.m.nodes[ad.c1].h == w.m.nodes[w.ci].h && ad.hi1 == w.m.nodes[w.ci].len
    ensures forall j in k + 1..ad.hi1 { kid_at::<K, V>(&ad.m, ad.c1, j) }
    ensures forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c1 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c1].ch.len() || ad.m.nodes[ad.c1].ch[ad.m.nodes[i].pidx] == i
    }
{
    mgd_out::<K, V>(w, m1, &ad.m, k);
    mgd_p::<K, V>(w, m1, &ad.m, k);
    assert mg_pair::<K, V>(w, k) by {};
    assert ad.c1 == ren(w.ci, w.cy, w.m.nodes.len()) && ad.hi1 == w.m.nodes[w.ci].len by {};
    kids_range::<K, V>(&ad.m, ad.c1, k + 1, ad.hi1);
    kids_one::<K, V>(&ad.m, ad.c1);
    ad.m.keys_len(ad.c1);
}

lemma merge_adopt_left<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, ad: &Ad<K, V>, k: int, a: int, b: int)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k) && ad.m.model_wf() && w.m.nodes[w.cx].h > 0
    requires a == w.m.nodes[w.cx].len + 1 && b == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    ensures 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.c2 != ad.c1 && ad.m.nodes[ad.c2].h > 0 && b == ad.m.nodes[ad.c2].len + 1 && ad.m.nodes[ad.c2].len <= CAPACITY as int
    ensures ad.m.nodes[ad.c2].ptr == w.m.nodes[w.cx].ptr && ad.lo2 == a && ad.hi2 == b && a <= b
    ensures forall j in ad.lo2..ad.hi2 { kid_at::<K, V>(&ad.m, ad.c2, j) }
    ensures forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }
{
    mgd_out::<K, V>(w, m1, &ad.m, k);
    mgd_lx::<K, V>(w, m1, &ad.m, k);
    mgd_p::<K, V>(w, m1, &ad.m, k);
    mg_hs::<K, V>(w, k);
    assert ad.c2 == ren(w.cx, w.cy, w.m.nodes.len()) && ad.c1 == ren(w.ci, w.cy, w.m.nodes.len()) && ad.lo2 == a && ad.hi2 == b by {};
    kids_range::<K, V>(&ad.m, ad.c2, a, b);
    kids_one::<K, V>(&ad.m, ad.c2);
    ad.m.keys_len(ad.c2);
}

@opaque
spec fn adopt_second_group<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>, right: bool) bool {
    return (right ==> 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.c2 != ad.c1 && ad.m.nodes[ad.c2].h > 0 && ad.m.nodes[ad.c2].len <= CAPACITY as int && ad.m.nodes[ad.c2].ptr == w.m.nodes[w.cx].ptr && ad.lo2 == w.m.nodes[w.cx].len + 1 && ad.hi2 == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2 && ad.hi2 == ad.m.nodes[ad.c2].len + 1 && ad.lo2 <= ad.hi2 && forall j in ad.lo2..ad.hi2 {
        kid_at::<K, V>(&ad.m, ad.c2, j)
    } && forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }) && (!right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0);
}

lemma ad_c2_r<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>)
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len()
    requires 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.c2 != ad.c1 && ad.m.nodes[ad.c2].h > 0 && ad.m.nodes[ad.c2].len <= CAPACITY as int && ad.m.nodes[ad.c2].ptr == w.m.nodes[w.cx].ptr
    requires ad.lo2 == w.m.nodes[w.cx].len + 1 && ad.hi2 == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2 && ad.hi2 == ad.m.nodes[ad.c2].len + 1 && ad.lo2 <= ad.hi2
    requires forall j in ad.lo2..ad.hi2 { kid_at::<K, V>(&ad.m, ad.c2, j) }
    requires forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }
    ensures adopt_second_group::<K, V>(w, ad, true)
{}

lemma ad_c2_l<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>)
    requires ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    ensures adopt_second_group::<K, V>(w, ad, false)
{}

lemma ad_c2_out<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>, right: bool, l: *mut Leaf<K, V>, a: int, b: int)
    requires adopt_second_group::<K, V>(w, ad, right) && l == w.m.nodes[w.cx].ptr && a == w.m.nodes[w.cx].len + 1 && b == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    ensures right ==> 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.c2 != ad.c1 && ad.m.nodes[ad.c2].ptr == l && ad.m.nodes[ad.c2].h > 0
    ensures right ==> a <= b && ad.lo2 == a && ad.hi2 == b && ad.hi2 == ad.m.nodes[ad.c2].len + 1 && ad.m.nodes[ad.c2].len <= CAPACITY as int
    ensures !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    ensures right ==> forall j in a..b { kid_at::<K, V>(&ad.m, ad.c2, j) }
    ensures right ==> forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }
{}

pub(module) lemma mgd_c2h<K, V>(
    w: &Rem<K, V>,
    m1: &Model<(K, V), K, V>,
    ad: &Ad<K, V>,
    k: int,
    a: int,
    b: int,
    right: bool,
)
    requires merge_models::<K, V>(w, m1, &ad.m, k) && mg_ad::<K, V>(w, ad, k) && ad.m.model_wf()
    requires a == w.m.nodes[w.cx].len + 1 && b == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2 && right == w.m.nodes[w.cx].h > 0
    ensures adopt_second_group::<K, V>(w, ad, right)
{
    mgd_out::<K, V>(w, m1, &ad.m, k);
    mg_hs::<K, V>(w, k);
    if right {
        merge_adopt_left::<K, V>(w, m1, ad, k, a, b);
        ad_c2_r::<K, V>(w, ad);
    } else {
        mgd_c2z::<K, V>(w, ad, k);
        ad_c2_l::<K, V>(w, ad);
    }
}

lemma mgd_c2z<K, V>(w: &Rem<K, V>, ad: &Ad<K, V>, k: int)
    requires mg_ad::<K, V>(w, ad, k) && w.m.nodes[w.cy].h <= 0
    ensures ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
{}

lemma sh_pre<K, V>(w: &Rem<K, V>)
    requires w.m.model_wf() && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0
    ensures w.m.nodes[0].ch.len() == 1 && w.m.nodes[0].edge.len() == 1 && w.m.nodes[0].par == -1 && w.m.nodes.len() >= 2
    ensures 0 < w.m.nodes[0].ch[0] && w.m.nodes[0].ch[0] < w.m.nodes.len() && w.m.nodes[w.m.nodes[0].ch[0]].h == w.m.nodes[0].h - 1
    ensures w.m.nodes[w.m.nodes[0].ch[0]].par == 0 && w.m.nodes[w.m.nodes[0].ch[0]].pidx == 0
    ensures w.m.nodes[0].edge[0] != 0 && node_at::<K, V>(w.m.nodes[0].edge[0]) == w.m.nodes[w.m.nodes[0].ch[0]].ptr && (w.m.nodes[0].edge[0] & 1) == 1 == (w.m.nodes[0].h == 1)
{
    w.m.wf_at(0);
    w.m.inner_at(0);
    w.m.link_of(0, 0);
    w.m.root_par();
    w.m.sh_kid(w.m.nodes[0].ch[0]);
}

@opaque
spec fn shrink_models<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>) bool {
    return w.m.model_wf() && w.m.nodes.len() >= 2 && w.m.nodes[0].h > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0] && w.m.sh_rel(
        m1,
    ) && m1.drop_rel(m2, w.cx);
}

lemma shd_in<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires w.m.model_wf() && w.m.nodes.len() >= 2 && w.m.nodes[0].h > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0]
    requires w.m.sh_rel(m1) && m1.drop_rel(m2, w.cx)
    ensures shrink_models::<K, V>(w, m1, m2)
{}

lemma shd_out<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires shrink_models::<K, V>(w, m1, m2)
    ensures w.m.model_wf() && w.m.nodes.len() >= 2 && w.m.nodes[0].h > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0]
    ensures w.m.sh_rel(m1) && m1.drop_rel(m2, w.cx)
{}

lemma sh_fills<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires shrink_models::<K, V>(w, m1, m2) && w.m.filled(0)
    ensures m2.filled(-1)
{
    shd_out::<K, V>(w, m1, m2);
    let n = w.m.nodes.len();
    let c = w.cx;
    w.m.sh_kid(c);
    w.m.sh_wf(m1);
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { m1.nodes[q].len >= 1 }
        decreases n - i
    {
        w.m.sh_get(m1, c, i);
        i += 1;
    }
    m1.drop_get(m2, c, 0, 0);
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1 && forall q in 0..j { m2.nodes[q].len >= 1 }
        decreases n - 1 - j
    {
        m1.drop_get(m2, c, j, src(j, c, n));
        j += 1;
    }
    m2.fill_of_n(-1, n - 1);
}

lemma sh_model<K, V>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires w.m.model_wf() && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0 && w.m.filled(0)
    requires w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0]
    requires m1.nodes == w.m.nodes_sh(w.cx, w.m.nodes.len()) && m1.nodes.len() == w.m.nodes.len() && m1.gk == w.m.gk
    requires m2.nodes == m1.nodes_drop(w.cx, m1.nodes.len(), m1.nodes.len() - 1) && m2.gk == m1.gk
    ensures shrink_models::<K, V>(w, m1, m2) && m1.drop_ptrs_hs(m2, w.cx)
    ensures m2.model_wf() && m2.nodes.len() + 1 == w.m.nodes.len() && m2.gk == w.m.gk
    ensures m2.nodes[0].off == w.m.nodes[0].off && m2.nodes[0].sz == w.m.nodes[0].sz && m2.nodes[0].h == w.m.nodes[0].h - 1 && m2.nodes[0].par == -1
    ensures m2.nodes[0].ptr == w.m.nodes[w.cx].ptr && m2.filled(-1)
{
    w.m.sh_mk(m1);
    w.m.sh_wf(m1);
    m1.drop_mk(m2, w.cx);
    m1.drop_wf(m2, w.cx);
    m1.drop_to_ptrs_hs(m2, w.cx);
    m2.root_par();
    m1.drop_get(m2, w.cx, 0, 0);
    w.m.sh_get(m1, w.cx, 0);
    shd_in::<K, V>(w, m1, m2);
    sh_fills::<K, V>(w, m1, m2);
}

pub(module) lemma fits_body<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int, n: *mut Leaf<K, V>)
    requires 0 <= i && i < m.nodes.len() && m.nodes[i].ptr == n
    requires node_fits::<K, V, A>(
        n,
        m.nodes[i].h,
        m.nodes[i].len,
        m.nodes[i].keys,
        raw_parent(n),
        raw_pidx(n) as int,
        m.nodes[i].edge,
    )
    ensures mem_body::<K, V, A>(m, i)
{}

@opaque
spec fn sh_at<K, V>(w: &Rem<K, V>, p: *mut Leaf<K, V>, h: int) bool {
    return w.ci == 0 && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0 && w.m.nodes[0].ptr == p && h == w.m.nodes[0].h && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0];
}

lemma sh_at_in<K, V>(w: &Rem<K, V>, p: *mut Leaf<K, V>, h: int)
    requires w.ci == 0 && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0 && w.m.nodes[0].ptr == p && h == w.m.nodes[0].h && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0]
    ensures sh_at::<K, V>(w, p, h)
{}

lemma sh_at_out<K, V>(w: &Rem<K, V>, p: *mut Leaf<K, V>, h: int)
    requires sh_at::<K, V>(w, p, h)
    ensures w.ci == 0 && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0 && w.m.nodes[0].ptr == p && h == w.m.nodes[0].h && w.m.nodes[0].ch.len() == 1 && w.cx == w.m.nodes[0].ch[0]
{}

fn sh_pre_m<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, h: usize) *mut Leaf<K, V>
    requires rm_ok::<K, V, A>(&w) && sh_at::<K, V>(&w, p, h as int)
    ensures w.m.nodes[w.ci].ch.len() == 1 && w.m.nodes[w.ci].edge.len() == 1
    ensures 0 <= w.ci && w.ci < w.m.nodes.len() && 0 <= w.cx && w.cx < w.m.nodes.len() && w.ci != w.cx
    ensures w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.ci].h && w.m.nodes[w.ci].h > 0
    ensures |r| r == w.m.nodes[w.cx].ptr && r != p
    ensures slot_edges::<K, V>(p)[0].bits == w.m.nodes[w.ci].edge[0] && node_at::<K, V>(w.m.nodes[w.ci].edge[0]) == w.m.nodes[w.cx].ptr
    ensures forall i in 0..w.m.nodes.len() { i == w.ci || i == w.cx || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.ci || i == w.cx || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        i == w.ci || i == w.cx || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    ensures w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr
    ensures 0 <= w.m.nodes[w.cx].len && w.m.nodes[w.cx].len <= CAPACITY as int && w.m.nodes[w.cx].h == w.m.nodes[w.ci].h - 1
    ensures raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len && node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys
    ensures w.m.nodes[w.cx].h > 0 ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1) == w.m.nodes[w.cx].edge
    panics if false
{
    rm_out::<K, V, A>(&w);
    sh_at_out::<K, V>(&w, p, h as int);
    sh_pre::<K, V>(&w);
    ghost let c = w.cx;
    held_links::<K, V, A>(&w.m);
    held_works::<K, V, A>(&w.m);
    edges_link::<K, V>(&w.m, 0);
    bits_at::<K, V>(slot_edges::<K, V>(p), 1);
    nodes_apart::<K, V>(&w.m, 0);
    nodes_apart::<K, V>(&w.m, c);
    w.m.keys_len(c);
    node_link::<K, V>(&w.m, c);
    let ch = p.edge(0);
    return ch;
}

const fn shrink_nodes<K, V, A: Allocator>(
    w: Rem<K, V>,
    p: *mut Leaf<K, V>,
    c: *mut Leaf<K, V>,
    h: usize,
    e: Edge<K, V, A>,
) (Edge<K, V, A>, Edge<K, V, A>)
    requires nheld::<K, V, A>(p, h as int) && nheld::<K, V, A>(c, h as int - 1) && p != c && h > 0
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && w.m.nodes[w.cx].ptr == c
    ensures |g| g.0.bits == old(slot_edges::<K, V>(p))[0].bits && g.1.bits == e.bits
    ensures raw_parent(w.m.nodes[w.cx].ptr) == null && raw_pidx(w.m.nodes[w.cx].ptr) == 0
    ensures raw_len(w.m.nodes[w.cx].ptr) == old(raw_len(w.m.nodes[w.cx].ptr)) && raw_gi(w.m.nodes[w.cx].ptr) == 0
    ensures slot_edges::<K, V>(w.m.nodes[w.cx].ptr) == old(slot_edges::<K, V>(w.m.nodes[w.cx].ptr))
    ensures slot_keys::<K, V>(w.m.nodes[w.cx].ptr) == old(slot_keys::<K, V>(w.m.nodes[w.cx].ptr)) && slot_vals::<K, V>(
        w.m.nodes[w.cx].ptr,
    ) == old(slot_vals::<K, V>(w.m.nodes[w.cx].ptr))
    ensures nheld::<K, V, A>(p, h as int) && nheld::<K, V, A>(c, h as int - 1)
    panics if false
{
    let g = take_edge::<K, V, A>(p, 0);
    c.set_parent(null, 0);
    ghost unsafe (*c).gi = 0;
    return (g, e);
}

lemma sh_not_root<K, V>(m: &Model<(K, V), K, V>, c: int, s: int)
    requires m.model_wf() && m.nodes.len() > 0 && m.nodes[0].ch.len() == 1 && c == m.nodes[0].ch[0] && 0 < s && s < m.nodes.len() && s != c
    ensures m.nodes[s].par != 0
{
    m.wf_at(s);
    assert m.up_ok(s) by {};
}

lemma shd_one<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, j: int)
    requires shrink_models::<K, V>(w, m1, m2) && 0 < j && j < w.m.nodes.len() - 1
    requires src(j, w.cx, w.m.nodes.len()) != w.cx
    requires mem_body::<K, V, A>(&w.m, src(j, w.cx, w.m.nodes.len())) && mem_link::<K, V>(
        &w.m,
        src(j, w.cx, w.m.nodes.len()),
    )
    ensures mem_body::<K, V, A>(m2, j) && mem_link::<K, V>(m2, j)
{
    shd_out::<K, V>(w, m1, m2);
    let n = w.m.nodes.len();
    let c = w.cx;
    let s = src(j, c, n);
    w.m.sh_kid(c);
    w.m.sh_wf(m1);
    m1.drop_get(m2, c, j, s);
    w.m.sh_get(m1, c, s);
    body_mv::<K, V, A>(&w.m, m2, s, j);
    w.m.wf_at(s);
    w.m.below_root(s);
    let q = w.m.nodes[s].par;
    sh_not_root::<K, V>(&w.m, c, s);
    if q == c {
        m1.drop_get(m2, c, 0, 0);
        w.m.sh_get(m1, c, 0);
        assert m1.nodes[s].par == 0 by {};
        assert m2.nodes[j].par == ren(m1.nodes[s].par, c, n) by {};
        assert ren(0, c, n) == 0 by {};
        assert m2.nodes[j].par == 0 by {};
        assert m2.nodes[0].ptr == w.m.nodes[c].ptr && m2.nodes.len() + 1 == n by {};
        assert m2.mparent(0) == m2.nodes[0].ptr && w.m.mparent(c) == w.m.nodes[c].ptr by {};
        assert m2.mparent(m2.nodes[j].par) == w.m.mparent(w.m.nodes[s].par) by {};
    } else {
        w.m.sh_get(m1, c, q);
        m1.drop_par(m2, c, q);
        assert m1.nodes[s].par == q && m2.nodes[j].par == ren(q, c, n) by {};
        assert m1.mparent(q) == w.m.mparent(q) by {};
        assert m2.mparent(m2.nodes[j].par) == w.m.mparent(w.m.nodes[s].par) by {};
    }
    assert m2.nodes[j].ptr == w.m.nodes[s].ptr && m2.nodes[j].pidx == w.m.nodes[s].pidx by {};
    link_mv::<K, V>(&w.m, m2, s, j);
}

lemma shd_root<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires shrink_models::<K, V>(w, m1, m2) && mem_body::<K, V, A>(&w.m, w.cx)
    requires raw_parent(w.m.nodes[w.cx].ptr) == null && raw_pidx(w.m.nodes[w.cx].ptr) == 0
    ensures mem_body::<K, V, A>(m2, 0) && mem_link::<K, V>(m2, 0)
{
    shd_out::<K, V>(w, m1, m2);
    let c = w.cx;
    w.m.sh_kid(c);
    w.m.root_par();
    w.m.sh_get(m1, c, 0);
    m1.drop_get(m2, c, 0, 0);
    body_mv::<K, V, A>(&w.m, m2, c, 0);
}

lemma shd_all<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>)
    requires shrink_models::<K, V>(w, m1, m2)
    requires forall i in 0..w.m.nodes.len() {
        i == 0 || i == w.cx || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    requires mem_body::<K, V, A>(&w.m, w.cx)
    requires raw_parent(w.m.nodes[w.cx].ptr) == null && raw_pidx(w.m.nodes[w.cx].ptr) == 0
    ensures forall j in 0..m1.nodes.len() - 1 { mem_body::<K, V, A>(m2, j) }
    ensures forall j in 0..m1.nodes.len() - 1 { mem_link::<K, V>(m2, j) }
{
    shd_out::<K, V>(w, m1, m2);
    let n = w.m.nodes.len();
    let c = w.cx;
    w.m.sh_kid(c);
    w.m.sh_wf(m1);
    shd_root::<K, V, A>(w, m1, m2);
    let mut j: int = 1;
    while j < n - 1
        invariant 1 <= j && j <= n - 1
        invariant forall q in 0..j { mem_body::<K, V, A>(m2, q) && mem_link::<K, V>(m2, q) }
        decreases n - 1 - j
    {
        m1.drop_get(m2, c, j, src(j, c, n));
        shd_one::<K, V, A>(w, m1, m2, j);
        j += 1;
    }
}

lemma shrink_held_at<K, V, A: Allocator>(w: &Rem<K, V>, m1: &Model<(K, V), K, V>)
    requires w.m.nodes.len() > 0 && w.m.nodes[0].ch.len() > 0 && w.cx == w.m.nodes[0].ch[0] && w.m.sh_rel(m1)
    requires forall i in 0..w.m.nodes.len() { i == 0 || i == w.cx || mem_held::<K, V, A>(&w.m, i) }
    requires w.m.nodes[w.cx].h >= 0 && nheld::<K, V, A>(w.m.nodes[w.cx].ptr, w.m.nodes[w.cx].h) && raw_gi(
        w.m.nodes[w.cx].ptr,
    ) == 0
    ensures forall i in 0..m1.nodes.len() { i == w.cx || mem_held::<K, V, A>(m1, i) }
{
    let n = w.m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { q == w.cx || mem_held::<K, V, A>(m1, q) }
        decreases n - i
    {
        w.m.sh_get(m1, w.cx, i);
        i += 1;
    }
}

lemma held_mv<K, V, A: Allocator>(w: &Rem<K, V>, ad: &Ad<K, V>)
    requires w.m.nodes.len() >= 2 && 0 <= w.ci && w.ci < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && w.cy != w.ci
    requires w.m.drop_ptrs_hs(&ad.m, w.cy)
    requires forall i in 0..w.m.nodes.len() { i == w.cy || mem_held::<K, V, A>(&w.m, i) }
    ensures forall j in 0..w.m.nodes.len() - 1 { j == mg_tj::<K, V>(w) || mem_held::<K, V, A>(&ad.m, j) }
    ensures 0 <= mg_tj::<K, V>(w) && mg_tj::<K, V>(w) < w.m.nodes.len() - 1 && ad.m.nodes[mg_tj::<K, V>(w)].h >= 0
    ensures nheld::<K, V, A>(ad.m.nodes[mg_tj::<K, V>(w)].ptr, ad.m.nodes[mg_tj::<K, V>(w)].h)
    ensures forall j in 0..w.m.nodes.len() - 1 {
        j == mg_tj::<K, V>(w) || ad.m.nodes[j].ptr != ad.m.nodes[mg_tj::<K, V>(w)].ptr
    }
{
    if w.cy == w.m.nodes.len() - 1 {
        held_mv_b::<K, V, A>(&w.m, &ad.m, w.cy, w.ci);
    } else {
        held_mv_a::<K, V, A>(&w.m, &ad.m, w.cy);
    }
}

lemma ad_none<K, V>(ad: &Ad<K, V>, lo: int)
    requires ad.c1 == -1 && ad.c2 == -1 && ad.hi1 <= lo && ad.hi2 <= ad.lo2
    requires forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, lo) }
    ensures forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) }
{}

lemma ad_any<K, V>(ad: &Ad<K, V>, lo: int)
    requires forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) }
    ensures forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, lo) }
{}

fn sh_mem<K, V, A: Allocator>(w: Rem<K, V>, alloc: &mut A, e: Edge<K, V, A>, p: *mut Leaf<K, V>, h: usize) Edge<K, V, A>
    requires rm_ok::<K, V, A>(&w) && sh_at::<K, V>(&w, p, h as int)
    requires e.bits != 0 && node_at::<K, V>(e.bits) == p && (e.bits & 1) == 0
    ensures |r| r.bits == w.m.nodes[w.ci].edge[0]
    ensures forall i in 0..w.m.nodes.len() { i == w.ci || i == w.cx || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.ci || i == w.cx || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures w.m.nodes[w.cx].h >= 0 && nheld::<K, V, A>(w.m.nodes[w.cx].ptr, w.m.nodes[w.cx].h) && raw_gi(
        w.m.nodes[w.cx].ptr,
    ) == 0
    ensures mem_body::<K, V, A>(&w.m, w.cx)
    ensures raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len
    ensures raw_parent(w.m.nodes[w.cx].ptr) == null && raw_pidx(w.m.nodes[w.cx].ptr) == 0
    panics if false
{
    let ch = sh_pre_m::<K, V, A>(w, p, h);
    assert nheld::<K, V, A>(p, h as int) && nheld::<K, V, A>(ch, h as int - 1) by {};
    let (ce, pe) = shrink_nodes::<K, V, A>(w, p, ch, h, e);
    free_node::<K, V, A>(alloc, pe, p, h);
    return ce;
}

lemma sh_gap_step<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, m2: &Model<(K, V), K, V>, c: int, q: int)
    requires m0.nodes.len() >= 2 && m0.nodes[0].h > 0 && 0 < c && c < m0.nodes.len() && m0.nodes[0].ch.len() == 1 && c == m0.nodes[0].ch[0]
    requires m0.sh_rel(m1) && m1.drop_rel(m2, c)
    ensures 0 <= q && q < m0.nodes.len() && m0.nodes[q].h == 0 ==> 0 <= if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    } && if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    } < m2.nodes.len() && m2.nodes[if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    }].ptr == m0.nodes[q].ptr && m2.nodes[if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    }].h == 0 && m2.nodes[if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    }].len == m0.nodes[q].len && m2.nodes[if q == c {
        0
    } else {
        ren(q, c, m0.nodes.len())
    }].off == m0.nodes[q].off
{
    let n = m0.nodes.len();
    if 0 <= q && q < n && m0.nodes[q].h == 0 {
        if q == c {
            m0.sh_get(m1, c, 0);
            m1.drop_get(m2, c, 0, 0);
        } else {
            let j = ren(q, c, n);
            ren_src(j, c, n, q);
            m0.sh_get(m1, c, q);
            m1.drop_get(m2, c, j, q);
        }
    }
}

pub(module) fn shrink_in<K, V, A: Allocator>(
    w: Rem<K, V>,
    alloc: &mut A,
    e: Edge<K, V, A>,
    p: *mut Leaf<K, V>,
    h: usize,
) (Rem<K, V>, Edge<K, V, A>)
    requires rm_ok::<K, V, A>(&w) && w.z == 0 && w.m.nodes.len() > 0 && w.m.nodes[0].len == 0 && w.m.nodes[0].h > 0 && w.m.nodes[0].ptr == p && h as int == w.m.nodes[0].h
    requires e.bits != 0 && node_at::<K, V>(e.bits) == p && (e.bits & 1) == 0
    ensures |r| rm_ok::<K, V, A>(&r.0) && r.0.z == -1 && r.0.m.gk == w.m.gk && r.0.m.nodes.len() + 1 == w.m.nodes.len() && r.0.m.nodes.len() > 0
    ensures |r| r.0.m.nodes[0].off == w.m.nodes[0].off && r.0.m.nodes[0].sz == w.m.nodes[0].sz && r.0.m.nodes[0].h == w.m.nodes[0].h - 1 && r.0.m.nodes[0].par == -1
    ensures |r| r.1.bits != 0 && r.0.m.nodes[0].ptr == node_at::<K, V>(r.1.bits) && (r.1.bits & 1) == 1 == (r.0.m.nodes[0].h == 0)
    ensures |r| 0 <= w.gf && w.gf < w.m.nodes.len() && w.m.nodes[w.gf].h == 0 ==> 0 <= r.0.gf && r.0.gf < r.0.m.nodes.len() && r.0.m.nodes[r.0.gf].ptr == w.m.nodes[w.gf].ptr && r.0.m.nodes[r.0.gf].h == 0 && r.0.m.nodes[r.0.gf].len == w.m.nodes[w.gf].len && r.0.m.nodes[r.0.gf].off == w.m.nodes[w.gf].off
    panics if false
{
    rm_out::<K, V, A>(&w);
    sh_pre::<K, V>(&w);
    ghost let n = w.m.nodes.len();
    ghost let c = w.m.nodes[0].ch[0];
    let mut w0 = w;
    ghost w0.cx = c;
    ghost w0.ci = 0;
    ghost let mut m1 = w.m;
    ghost m1.nodes = w.m.nodes_sh(c, n);
    w.m.nodes_sh_len(c, n);
    ghost let mut m2 = m1;
    ghost m2.nodes = m1.nodes_drop(c, n, n - 1);
    let mut ad = Ad::<K, V> {};
    ghost ad.m = m2;
    ghost ad.c1 = -1;
    ghost ad.hi1 = 0;
    ghost ad.c2 = -1;
    ghost ad.lo2 = 0;
    ghost ad.hi2 = 0;
    sh_model::<K, V>(&w0, &m1, &ad.m);
    rm_in::<K, V, A>(&w0);
    sh_at_in::<K, V>(&w0, p, h as int);
    let ce = sh_mem::<K, V, A>(w0, alloc, e, p, h);
    shd_all::<K, V, A>(&w0, &m1, &ad.m);
    shd_out::<K, V>(&w0, &m1, &ad.m);
    shrink_held_at::<K, V, A>(&w0, &m1);
    let mut w1 = Rem::<K, V> {};
    ghost w1.m = m1;
    ghost w1.ci = 0;
    ghost w1.cy = c;
    held_mv::<K, V, A>(&w1, &ad);
    ad_any::<K, V>(&ad, 1);
    mg_wgi::<K, V, A>(w1, &ad, 0);
    ad_none::<K, V>(&ad, 1);
    work_map::<K, V, A>(&ad.m);
    let mut r = Rem::<K, V> {};
    ghost r.m = ad.m;
    ghost r.z = -1;
    ghost r.gf = if w.gf == c {
        0
    } else {
        ren(w.gf, c, n)
    };
    sh_gap_step::<K, V>(&w.m, &m1, &ad.m, c, w.gf);
    rm_in::<K, V, A>(&r);
    return (r, ce);
}

pub(module) fn mg_fin<K, V, A: Allocator>(
    w: Rem<K, V>,
    ad: &Ad<K, V>,
    l: *mut Leaf<K, V>,
    p: *mut Leaf<K, V>,
    k: usize,
    a: usize,
    b: usize,
    hi: usize,
    right: bool,
) Rem<K, V>
    requires w.m.nodes.len() >= 2 && 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires w.cx != w.cy && w.cx != w.ci && w.cy != w.ci && w.cy != 0
    requires ad.m.model_wf() && w.m.drop_ptrs_hs(&ad.m, w.cy)
    requires ad.m.filled(ren(w.ci, w.cy, w.m.nodes.len())) && ad.m.gk == w.m.gk && ad.m.nodes[0].off == w.m.nodes[0].off && ad.m.nodes[0].sz == w.m.nodes[0].sz && ad.m.nodes.len() + 1 == w.m.nodes.len()
    requires forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    requires mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci)
    requires forall j in 0..w.m.nodes.len() - 1 { mem_body::<K, V, A>(&ad.m, j) }
    requires forall j in 0..w.m.nodes.len() - 1 { mem_link::<K, V>(&ad.m, j) || ad_st::<K, V>(ad, j, k as int + 1) }
    requires p == w.m.nodes[w.ci].ptr && l == w.m.nodes[w.cx].ptr && a as int == w.m.nodes[w.cx].len + 1 && hi as int == w.m.nodes[w.ci].len
    requires b as int == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    requires ad.hi1 == ad.m.nodes[ad.c1].len + 1 && 0 <= ad.c1 && ad.c1 < ad.m.nodes.len() && ad.m.nodes[ad.c1].h > 0 && ad.m.nodes[ad.c1].len <= CAPACITY as int
    requires ad.m.nodes[ad.c1].ptr == w.m.nodes[w.ci].ptr && 0 <= k as int + 1 && k as int + 1 <= ad.hi1
    requires ad.c1 == ren(w.ci, w.cy, w.m.nodes.len()) && ad.m.nodes[ad.c1].h == w.m.nodes[w.ci].h && ad.hi1 == w.m.nodes[w.ci].len
    requires forall j in k as int + 1..ad.hi1 { kid_at::<K, V>(&ad.m, ad.c1, j) }
    requires forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c1 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c1].ch.len() || ad.m.nodes[ad.c1].ch[ad.m.nodes[i].pidx] == i
    }
    requires adopt_second_group::<K, V>(&w, ad, right)
    ensures |r| rm_ok::<K, V, A>(&r) && r.m == ad.m && r.z == r.ci && r.ci == ren(w.ci, w.cy, w.m.nodes.len()) && r.m.gk == w.m.gk
    ensures |r| r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz && r.m.nodes.len() + 1 == w.m.nodes.len()
    ensures |r| r.m.nodes[r.ci].ptr == p && r.m.nodes[r.ci].h == w.m.nodes[w.ci].h
    ensures |r| r.m.nodes[0].ptr == w.m.nodes[0].ptr && r.m.nodes[0].h == w.m.nodes[0].h
    panics if false
{
    w.m.drop_ptrs_hs_at(&ad.m, w.cy, 0);
    mg_held_mv::<K, V, A>(&w, ad);
    mg_wgi::<K, V, A>(w, ad, k);
    ad_c2_out::<K, V>(&w, ad, right, l, a as int, b as int);
    in_adopt::<K, V, A>(ad, l, p, right, k + 1, a, b, hi);
    work_map::<K, V, A>(&ad.m);
    let mut w1 = Rem::<K, V> {};
    ghost w1.m = ad.m;
    ghost w1.z = ren(w.ci, w.cy, w.m.nodes.len());
    ghost w1.ci = ren(w.ci, w.cy, w.m.nodes.len());
    ghost w1.cx = ren(w.cx, w.cy, w.m.nodes.len());
    ghost w1.cy = -1;
    return w1;
}

pub(module) fn in_adopt<K, V, A: Allocator>(
    ad: &Ad<K, V>,
    l: *mut Leaf<K, V>,
    r: *mut Leaf<K, V>,
    right: bool,
    lo: usize,
    a: usize,
    b: usize,
    hi: usize,
)
    requires 0 <= ad.c1 && ad.c1 < ad.m.nodes.len() && ad.m.nodes[ad.c1].ptr == r && ad.m.nodes[ad.c1].h > 0
    requires lo <= hi && hi as int == ad.hi1 && ad.hi1 == ad.m.nodes[ad.c1].len + 1 && ad.m.nodes[ad.c1].len <= CAPACITY as int
    requires right ==> 0 <= ad.c2 && ad.c2 < ad.m.nodes.len() && ad.c2 != ad.c1 && ad.m.nodes[ad.c2].ptr == l && ad.m.nodes[ad.c2].h > 0
    requires right ==> a <= b && ad.lo2 == a as int && ad.hi2 == b as int && ad.hi2 == ad.m.nodes[ad.c2].len + 1 && ad.m.nodes[ad.c2].len <= CAPACITY as int
    requires !right ==> ad.c2 == -1 && ad.lo2 == 0 && ad.hi2 == 0
    requires forall i in 0..ad.m.nodes.len() { mem_held::<K, V, A>(&ad.m, i) && mem_body::<K, V, A>(&ad.m, i) }
    requires forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) || ad_st::<K, V>(ad, i, lo as int) }
    requires forall j in lo as int..ad.hi1 { kid_at::<K, V>(&ad.m, ad.c1, j) }
    requires forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c1 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c1].ch.len() || ad.m.nodes[ad.c1].ch[ad.m.nodes[i].pidx] == i
    }
    requires right ==> forall j in a as int..b as int { kid_at::<K, V>(&ad.m, ad.c2, j) }
    requires right ==> forall i in 0..ad.m.nodes.len() {
        ad.m.nodes[i].par != ad.c2 || ad.m.nodes[i].pidx < 0 || ad.m.nodes[i].pidx >= ad.m.nodes[ad.c2].ch.len() || ad.m.nodes[ad.c2].ch[ad.m.nodes[i].pidx] == i
    }
    ensures forall i in 0..ad.m.nodes.len() { mem_held::<K, V, A>(&ad.m, i) && mem_body::<K, V, A>(&ad.m, i) }
    ensures forall i in 0..ad.m.nodes.len() { mem_link::<K, V>(&ad.m, i) }
    panics if false
{
    adopt_ad::<K, V, A>(ad, r, lo, hi);
    if right {
        let mut ad2 = Ad::<K, V> {};
        ghost ad2.m = ad.m;
        ghost ad2.c1 = ad.c2;
        ghost ad2.hi1 = ad.hi2;
        ghost ad2.c2 = -1;
        ghost ad2.lo2 = 0;
        ghost ad2.hi2 = 0;
        ad_next::<K, V>(ad, &ad2);
        adopt_ad::<K, V, A>(&ad2, l, a, b);
        ad_done::<K, V>(&ad2);
    } else {
        ad_done::<K, V>(ad);
    }
}

lemma close_steal_leaf<K, V, A: Allocator>(w0: &Rem<K, V>, w1: &Rem<K, V>)
    requires w1.cx == w0.cx && w1.cy == w0.cy && w1.ci == w0.ci
    requires w1.m.model_wf() && w0.m.same_shape(&w1.m)
    requires w1.m.gk == w0.m.gk && w1.m.nodes[0].off == w0.m.nodes[0].off && w1.m.nodes[0].sz == w0.m.nodes[0].sz
    requires forall i in 0..w0.m.nodes.len() { i == w0.cx || i == w0.cy || w1.m.nodes[i].len == w0.m.nodes[i].len }
    requires forall i in 0..w0.m.nodes.len() {
        i == w0.cx || i == w0.cy || i == w0.ci || w1.m.nodes[i].keys == w0.m.nodes[i].keys
    }
    requires 0 <= w0.cx && w0.cx < w0.m.nodes.len() && 0 <= w0.cy && w0.cy < w0.m.nodes.len() && 0 <= w0.ci && w0.ci < w0.m.nodes.len()
    requires forall i in 0..w0.m.nodes.len() {
        i == w0.cx || i == w0.cy || i == w0.ci || mem_held::<K, V, A>(&w0.m, i) && mem_body::<K, V, A>(&w0.m, i) && mem_link::<
            K,
            V
        >(&w0.m, i)
    }
    requires mem_held::<K, V, A>(&w0.m, w0.cx) && mem_held::<K, V, A>(&w0.m, w0.cy) && mem_held::<K, V, A>(&w0.m, w0.ci)
    requires mem_link::<K, V>(&w0.m, w0.cx) && mem_link::<K, V>(&w0.m, w0.cy) && mem_link::<K, V>(&w0.m, w0.ci)
    requires raw_len(w0.m.nodes[w0.cx].ptr) as int == w1.m.nodes[w0.cx].len && w1.m.nodes[w0.cx].len <= CAPACITY as int && node_kvs::<
        K,
        V
    >(w0.m.nodes[w0.cx].ptr) == w1.m.nodes[w0.cx].keys
    requires raw_len(w0.m.nodes[w0.cy].ptr) as int == w1.m.nodes[w0.cy].len && w1.m.nodes[w0.cy].len <= CAPACITY as int && node_kvs::<
        K,
        V
    >(w0.m.nodes[w0.cy].ptr) == w1.m.nodes[w0.cy].keys
    requires raw_len(w0.m.nodes[w0.ci].ptr) as int == w1.m.nodes[w0.ci].len && w1.m.nodes[w0.ci].len <= CAPACITY as int && node_kvs::<
        K,
        V
    >(w0.m.nodes[w0.ci].ptr) == w1.m.nodes[w0.ci].keys
    requires w0.m.nodes[w0.cx].h == 0 || w0.m.nodes[w0.cx].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w0.m.nodes[w0.cx].ptr),
        w0.m.nodes[w0.cx].edge.len(),
    ) == w0.m.nodes[w0.cx].edge
    requires w0.m.nodes[w0.cy].h == 0 || w0.m.nodes[w0.cy].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w0.m.nodes[w0.cy].ptr),
        w0.m.nodes[w0.cy].edge.len(),
    ) == w0.m.nodes[w0.cy].edge
    requires w0.m.nodes[w0.ci].h == 0 || w0.m.nodes[w0.ci].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(w0.m.nodes[w0.ci].ptr),
        w0.m.nodes[w0.ci].edge.len(),
    ) == w0.m.nodes[w0.ci].edge
    ensures forall i in 0..w1.m.nodes.len() { held_m::<K, V, A>(&w1.m, i) }
{
    let m0 = w0.m;
    let m1 = w1.m;
    let x = w0.cx;
    let y = w0.cy;
    let z = w0.ci;
    m0.same_shape_ptrs_pars(&m1);
    m0.same_shape_at(&m1, x);
    m0.same_shape_at(&m1, y);
    m0.same_shape_at(&m1, z);
    m0.mparent_same(&m1, m0.nodes[x].par);
    m0.mparent_same(&m1, m0.nodes[y].par);
    m0.mparent_same(&m1, m0.nodes[z].par);
    body_of::<K, V, A>(&m1, x);
    body_of::<K, V, A>(&m1, y);
    body_of::<K, V, A>(&m1, z);
    assert mem_held::<K, V, A>(&m1, x) && mem_link::<K, V>(&m1, x) by {};
    assert mem_held::<K, V, A>(&m1, y) && mem_link::<K, V>(&m1, y) by {};
    assert mem_held::<K, V, A>(&m1, z) && mem_link::<K, V>(&m1, z) by {};
    mem_other_after_steal::<K, V, A>(&m0, &m1, x, y, z);
    held_after_steal::<K, V, A>(&m1, x, y, z);
}
