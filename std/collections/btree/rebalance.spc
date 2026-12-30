// B-tree bulk spine construction and removal rebalancing.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::collections::btree::model_rebalance as *;
import std::collections::btree::model_split as *;
import std::collections::btree::insert as *;
import std::collections::btree::remove as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

// Ghost state threaded through sorted bulk-build (`Builder`) operations: tree model plus the
// right-spine node index path `rbn` from root down to the rightmost leaf.
pub(module) struct Bs<K, V> {
    pub(module) ghost m: Model<(K, V), K, V>,
    pub(module) ghost rbn: Seq<int>,
}

lemma root_old_b<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires m0.root_rel(m1, rp, rb) && mem_body::<K, V, A>(m0, 0)
    requires nheld::<K, V, A>(m0.nodes[0].ptr, m0.nodes[0].h) && raw_gi(m0.nodes[0].ptr) == m0.nodes.len()
    requires raw_parent(m0.nodes[0].ptr) == rp && raw_pidx(m0.nodes[0].ptr) == 0
    ensures mem_held::<K, V, A>(m1, m0.nodes.len()) && mem_body::<K, V, A>(m1, m0.nodes.len()) && mem_link::<K, V>(
        m1,
        m0.nodes.len(),
    )
{
    m0.root_lens(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
}

lemma root_node_b<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rp: *mut Leaf<K, V>,
    rb: usize,
    i: int,
)
    requires m0.root_rel(m1, rp, rb) && 0 < i && i < m0.nodes.len()
    requires mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i)
    ensures mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(m1, i)
{
    m0.root_lens(m1, rp, rb);
    m0.root_at_other(m1, rp, rb, i);
    m0.root_at_n(m1, rp, rb);
    up_in::<K, V>(m0, i);
    let p = m0.nodes[i].par;
    if p == 0 {
        assert m1.nodes[i].par == m0.nodes.len() by {};
    } else {
        m0.root_at_other(m1, rp, rb, p);
        assert m1.nodes[i].par == p && m1.nodes[p].ptr == m0.nodes[p].ptr by {};
    }
    assert m1.mparent(m1.nodes[i].par) == m0.mparent(m0.nodes[i].par) by {};
}

lemma bump_model<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires m0.root_rel(m1, rp, rb) && m0.model_wf()
    ensures m1.model_wf() && m1.nodes.len() == m0.nodes.len() + 1
    ensures m1.nodes[0].ptr == rp && m1.nodes[0].h == m0.nodes[0].h + 1 && m1.nodes[0].len == 0 && m1.nodes[0].par == -1
    ensures m1.gk == m0.gk && m1.nodes[0].off == m0.nodes[0].off && m1.nodes[0].sz == m0.nodes[0].sz
{
    m0.root_unfold(m1, rp, rb);
    m0.wf_at(0);
    m0.root_model(m1, rp, rb);
    m0.root_lens(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
    m1.over_wf(m0.nodes.len());
}

lemma border_bump<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rp: *mut Leaf<K, V>,
    rb: usize,
    rbn: Seq<int>,
)
    requires m0.root_rel(m1, rp, rb) && border_ok::<K, V>(m0, rbn)
    ensures border_ok::<K, V>(m1, Seq::<int>::empty().push(0).push(m0.nodes.len()).concat(rbn.skip(1)))
    ensures m1.nodes[Seq::<int>::empty().push(0).push(m0.nodes.len()).concat(rbn.skip(1))[m1.nodes[0].h]].ptr == m0.nodes[rbn[m0.nodes[0].h]].ptr
{
    let n = m0.nodes.len();
    let r1 = Seq::<int>::empty().push(0).push(n).concat(rbn.skip(1));
    border_out::<K, V>(m0, rbn);
    m0.root_lens(m1, rp, rb);
    m0.root_split_at_root(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    let h = m0.nodes[0].h;
    assert r1.len() == h + 2 && r1[0] == 0 && r1[1] == n by {};
    assert forall k in 1..h + 1 { r1[k + 1] == rbn[k] } by {};
    let mut k: int = 0;
    while k < h + 2
        invariant 0 <= k && k <= h + 2
        invariant forall q in 0..k { bd_at::<K, V>(m1, r1, q) }
        invariant forall q in 0..k { q >= h + 1 || bd_next::<K, V>(m1, r1, q) }
        decreases h + 2 - k
    {
        if k == 0 {
            assert m1.nodes[0].len == 0 && m1.nodes[0].ch[0] == n && r1[1] == n by {};
            assert bd_at::<K, V>(m1, r1, 0) && bd_next::<K, V>(m1, r1, 0) by {};
        } else if k == 1 {
            assert bd_at::<K, V>(m1, r1, 1) by {};
            if h >= 1 {
                assert bd_next::<K, V>(m0, rbn, 0) && r1[2] == rbn[1] by {};
                assert m1.nodes[n].len == m0.nodes[0].len && m1.nodes[n].ch == m0.nodes[0].ch && rbn[1] == m0.nodes[0].ch[m0.nodes[0].len] by {};
                assert bd_next::<K, V>(m1, r1, 1) by {};
            }
        } else {
            let x = rbn[k - 1];
            assert bd_at::<K, V>(m0, rbn, k - 1) && r1[k] == x && 0 < x && x < n by {};
            m0.root_at_other(m1, rp, rb, x);
            assert bd_at::<K, V>(m1, r1, k) by {};
            if k < h + 1 {
                assert bd_next::<K, V>(m0, rbn, k - 1) && r1[k + 1] == rbn[k] && rbn[k] == m0.nodes[x].ch[m0.nodes[x].len] by {};
                assert bd_next::<K, V>(m1, r1, k) by {};
            }
        }
        k += 1;
    }
    let mut i: int = 0;
    while i < n + 1
        invariant 0 <= i && i <= n + 1
        invariant forall q in 0..i { bd_full::<K, V>(m1, r1, q) }
        decreases n + 1 - i
    {
        if i == 0 {
            assert bd_full::<K, V>(m1, r1, 0) by {};
        } else if i == n {
            assert m1.nodes[n].h == h && bd_full::<K, V>(m1, r1, n) by {};
        } else {
            assert bd_full::<K, V>(m0, rbn, i) by {};
            m0.root_at_other(m1, rp, rb, i);
            let d = h - m0.nodes[i].h;
            assert m1.nodes[i].h == m0.nodes[i].h && m1.nodes[0].h - m1.nodes[i].h == d + 1 by {};
            if d >= 1 {
                assert r1[d + 1] == rbn[d] && r1[m1.nodes[0].h - m1.nodes[i].h] == rbn[d] by {};
            } else {
                assert rbn[d] == 0 && m0.nodes[i].len == CAPACITY as int by {};
            }
            assert bd_full::<K, V>(m1, r1, i) by {};
        }
        i += 1;
    }
    border_in::<K, V>(m1, r1);
    assert bd_at::<K, V>(m0, rbn, h) by {};
    if h >= 1 {
        m0.root_at_other(m1, rp, rb, rbn[h]);
    }
}

lemma full_bump<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rp: *mut Leaf<K, V>, rb: usize, rbn: Seq<int>)
    requires m0.root_rel(m1, rp, rb) && border_ok::<K, V>(m0, rbn)
    ensures full_below::<K, V>(m0, rbn, 0) && m0.nodes[0].len == CAPACITY as int ==> full_below::<K, V>(
        m1,
        Seq::<int>::empty().push(0).push(m0.nodes.len()).concat(rbn.skip(1)),
        0,
    )
{
    if !full_below::<K, V>(m0, rbn, 0) || m0.nodes[0].len != CAPACITY as int {
        return;
    }
    let n = m0.nodes.len();
    let r1 = Seq::<int>::empty().push(0).push(n).concat(rbn.skip(1));
    border_out::<K, V>(m0, rbn);
    m0.root_lens(m1, rp, rb);
    m0.root_at_n(m1, rp, rb);
    assert r1.len() == rbn.len() + 1 && r1[1] == n by {};
    let mut k: int = 1;
    while k < r1.len()
        invariant 1 <= k && k <= r1.len()
        invariant forall q in 1..k { 0 <= r1[q] && r1[q] < m1.nodes.len() && m1.nodes[r1[q]].len == CAPACITY as int }
        decreases r1.len() - k
    {
        if k > 1 {
            assert r1[k] == rbn[k - 1] by {};
            full_at::<K, V>(m0, rbn, 0, k - 1);
            assert bd_at::<K, V>(m0, rbn, k - 1) by {};
            m0.root_at_other(m1, rp, rb, rbn[k - 1]);
        }
        assert 0 <= r1[k] && r1[k] < m1.nodes.len() && m1.nodes[r1[k]].len == CAPACITY as int by {};
        k += 1;
    }
}

pub(module) lemma work_at<K, V, A: Allocator>(s: &Bs<K, V>, w: &Work<K, V>)
    requires forall i in 0..s.m.nodes.len() { held_m::<K, V, A>(&s.m, i) }
    requires w.m == s.m && w.ex == -1 && w.ex2 == -1 && w.ci == 0
    ensures pend_ok::<K, V, A>(w)
    ensures forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(w, i) }
    ensures forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(w, i) }
{
    held_works::<K, V, A>(&s.m);
}

lemma work_all<K, V, A: Allocator>(w: Work<K, V>)
    requires w.ex == -1 && w.ex2 == -1
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
{
    assert forall i in 0..w.m.nodes.len() { mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) } by {};
    assert forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) } by {};
    work_map::<K, V, A>(&w.m);
}

fn root_down_w<K, V, A: Allocator>(w: Work<K, V>, r: *mut Leaf<K, V>, rp: *mut Leaf<K, V>)
    requires w.m.nodes.len() > 0 && w.m.nodes[0].ptr == r && w.ex == -1 && w.ex2 == -1
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures pend_ok::<K, V, A>(&w)
    ensures forall i in 1..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    ensures forall i in 1..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures mem_body::<K, V, A>(&w.m, 0) && nheld::<K, V, A>(r, w.m.nodes[0].h) && raw_gi(r) == w.m.nodes.len()
    ensures raw_parent(r) == rp && raw_pidx(r) == 0
    panics if false
{
    assert mem_ok::<K, V, A>(&w, 0) && mem_held::<K, V, A>(&w.m, 0) && mem_body::<K, V, A>(&w.m, 0) by {};
    assert forall i in 1..w.m.nodes.len() { w.m.nodes[i].ptr != r } by {};
    fits_def::<K, V, A>(
        r,
        w.m.nodes[0].h,
        w.m.nodes[0].len,
        w.m.nodes[0].keys,
        raw_parent(r),
        raw_pidx(r) as int,
        w.m.nodes[0].edge,
    );
    r.set_parent(rp, 0);
    ghost unsafe (*r).gi = w.m.nodes.len();
    fits_def::<K, V, A>(
        r,
        w.m.nodes[0].h,
        w.m.nodes[0].len,
        w.m.nodes[0].keys,
        raw_parent(r),
        raw_pidx(r) as int,
        w.m.nodes[0].edge,
    );
    fits_body::<K, V, A>(&w.m, 0, r);
}

lemma root_work_b<K, V, A: Allocator>(w: Work<K, V>, w1: Work<K, V>, rp: *mut Leaf<K, V>, rb: usize)
    requires w.m.root_rel(&w1.m, rp, rb) && w.ex == -1 && w.ex2 == -1 && w1.ex == -1 && w1.ex2 == -1
    requires forall i in 1..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 1..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    requires nheld::<K, V, A>(rp, 1) && raw_gi(rp) == 0 && raw_len(rp) == 0 && raw_parent(rp) == null
    requires raw_pidx(rp) as int == w.m.nodes[0].pidx && bits_of::<K, V>(slot_edges::<K, V>(rp), 1) == Seq::<usize>::empty().push(
        rb,
    )
    requires mem_body::<K, V, A>(&w.m, 0) && nheld::<K, V, A>(w.m.nodes[0].ptr, w.m.nodes[0].h) && raw_gi(
        w.m.nodes[0].ptr,
    ) == w.m.nodes.len()
    requires raw_parent(w.m.nodes[0].ptr) == rp && raw_pidx(w.m.nodes[0].ptr) == 0
    ensures pend_ok::<K, V, A>(&w1)
    ensures forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures forall i in 0..w1.m.nodes.len() { mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i) }
{
    let n = w.m.nodes.len();
    w.m.root_lens(&w1.m, rp, rb);
    let mut i: int = 0;
    while i < n + 1
        invariant 0 <= i && i <= n + 1
        invariant forall q in 0..i {
            mem_ok::<K, V, A>(&w1, q) && (mem_link::<K, V>(&w1.m, q) || ex_stale::<K, V>(&w1, q))
        }
        decreases n + 1 - i
    {
        if i == 0 {
            root_top::<K, V, A>(&w.m, &w1.m, rp, rb);
        } else if i == n {
            root_old_b::<K, V, A>(&w.m, &w1.m, rp, rb);
        } else {
            assert mem_ok::<K, V, A>(&w, i) && (mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i)) by {};
            root_node_b::<K, V, A>(&w.m, &w1.m, rp, rb, i);
        }
        assert mem_ok::<K, V, A>(&w1, i) && (mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i)) by {};
        i = i + 1;
    }
}

fn bump_mem<K, V, A: Allocator>(w: Work<K, V>, r: *mut Leaf<K, V>, rp: *mut Leaf<K, V>, rb: usize) Work<K, V>
    requires w.m.model_wf() && w.m.nodes.len() > 0 && w.m.nodes[0].ptr == r && w.ex == -1 && w.ex2 == -1
    requires node_at::<K, V>(rb) == r && rb != 0 && (rb & 1) == 1 == (w.m.nodes[0].h == 0)
    requires nheld::<K, V, A>(rp, 1) && forall i in 0..w.m.nodes.len() { w.m.nodes[i].ptr != rp }
    requires pend_ok::<K, V, A>(&w)
    requires forall i in 0..w.m.nodes.len() { mem_ok::<K, V, A>(&w, i) }
    requires forall i in 0..w.m.nodes.len() { mem_link::<K, V>(&w.m, i) || ex_stale::<K, V>(&w, i) }
    ensures |w1| w.m.root_rel(&w1.m, rp, rb) && w1.ex == -1 && w1.ex2 == -1
    ensures |w1| pend_ok::<K, V, A>(&w1)
    ensures |w1| forall i in 0..w1.m.nodes.len() { mem_ok::<K, V, A>(&w1, i) }
    ensures |w1| forall i in 0..w1.m.nodes.len() { mem_link::<K, V>(&w1.m, i) || ex_stale::<K, V>(&w1, i) }
    panics if false
{
    assert mem_link::<K, V>(&w.m, 0) || ex_stale::<K, V>(&w, 0) by {};
    assert mem_link::<K, V>(&w.m, 0) by {};
    let pidx = r.parent_idx() as u16;
    root_init::<K, V, A>(w, rp, rb, pidx);
    root_down_w::<K, V, A>(w, r, rp);
    ghost let m0 = w.m;
    ghost let mut m1 = w.m;
    ghost m1.nodes = m0.nodes_root(rp, rb);
    m0.wf_to_over(0);
    m0.root_build(&m1, rp, rb);
    let mut w1 = w;
    ghost w1.m = m1;
    root_work_b::<K, V, A>(w, w1, rp, rb);
    return w1;
}

fn bump_at<K, V, A: Allocator>(s: Bs<K, V>, root: *mut Leaf<K, V>, rb: usize, rp: *mut Leaf<K, V>) Bs<K, V>
    requires s.m.model_wf() && s.m.nodes[0].off == 0 && forall i in 0..s.m.nodes.len() { held_m::<K, V, A>(&s.m, i) }
    requires border_ok::<K, V>(&s.m, s.rbn) && s.m.nodes[0].ptr == root && node_at::<K, V>(rb) == root && rb != 0 && (rb & 1) == 1 == (s.m.nodes[0].h == 0)
    requires nheld::<K, V, A>(rp, 1) && (rp as usize & 1) == 0 && rp != null && forall i in 0..s.m.nodes.len() {
        s.m.nodes[i].ptr != rp
    }
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) }
    ensures |r| s.m.root_rel(&r.m, rp, rb)
    ensures |r| r.m.gk == s.m.gk && r.m.nodes[0].off == 0 && r.m.nodes[0].sz == s.m.nodes[0].sz
    ensures |r| r.m.nodes[0].ptr == rp && r.m.nodes[0].h == s.m.nodes[0].h + 1 && r.m.nodes[0].len == 0 && r.m.nodes[0].par == -1
    ensures |r| border_ok::<K, V>(&r.m, r.rbn) && r.m.nodes[r.rbn[r.m.nodes[0].h]].ptr == s.m.nodes[s.rbn[s.m.nodes[0].h]].ptr
    ensures |r| full_below::<K, V>(&s.m, s.rbn, 0) && s.m.nodes[0].len == CAPACITY as int ==> full_below::<K, V>(
        &r.m,
        r.rbn,
        0,
    )
    panics if false
{
    ghost let m0 = s.m;
    ghost let n = m0.nodes.len();
    border_out::<K, V>(&m0, s.rbn);
    let mut w = Work::<K, V> {};
    ghost w.m = s.m;
    ghost w.ex = -1;
    ghost w.ex2 = -1;
    ghost w.ci = 0;
    work_at::<K, V, A>(&s, &w);
    let w1 = bump_mem::<K, V, A>(w, root, rp, rb);
    m0.root_unfold(&w1.m, rp, rb);
    work_all::<K, V, A>(w1);
    bump_model::<K, V>(&m0, &w1.m, rp, rb);
    border_bump::<K, V>(&m0, &w1.m, rp, rb, s.rbn);
    full_bump::<K, V>(&m0, &w1.m, rp, rb, s.rbn);
    let mut r = s;
    ghost r.m = w1.m;
    ghost r.rbn = Seq::<int>::empty().push(0).push(n).concat(s.rbn.skip(1));
    return r;
}

lemma full_none<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    ensures full_below::<K, V>(m, rbn, rbn.len() as int - 1)
{}

lemma full_up<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int)
    requires full_below::<K, V>(m, rbn, d) && 0 < d && d < rbn.len() && 0 <= rbn[d] && rbn[d] < m.nodes.len() && m.nodes[rbn[d]].len == CAPACITY as int
    ensures full_below::<K, V>(m, rbn, d - 1)
{}

pub(module) lemma held_read<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && held_m::<K, V, A>(m, i)
    ensures held_m::<K, V, A>(m, i)
    ensures raw_len(m.nodes[i].ptr) as int == m.nodes[i].len && raw_parent(m.nodes[i].ptr) == m.mparent(m.nodes[i].par)
{
    held_work::<K, V, A>(m, i);
    held_slots::<K, V, A>(m, i);
    work_held::<K, V, A>(m, i);
}

pub(module) fn climb<K, V, A: Allocator>(s: Bs<K, V>, t: *mut Leaf<K, V>, height: usize) (*mut Leaf<K, V>, usize)
    requires s.m.model_wf() && border_ok::<K, V>(&s.m, s.rbn) && forall i in 0..s.m.nodes.len() {
        held_m::<K, V, A>(&s.m, i)
    }
    requires height as int == s.m.nodes[0].h && t == s.m.nodes[s.rbn[s.m.nodes[0].h]].ptr
    ensures |r| r.1 <= height && r.0 == s.m.nodes[s.rbn[r.1 as int]].ptr && full_below::<K, V>(&s.m, s.rbn, r.1 as int)
    ensures |r| s.m.nodes[s.rbn[r.1 as int]].len < CAPACITY as int || r.1 == 0
    ensures |r| forall i in 0..s.m.nodes.len() { held_m::<K, V, A>(&s.m, i) }
    panics if false
{
    ghost let m = s.m;
    border_out::<K, V>(&m, s.rbn);
    full_none::<K, V>(&m, s.rbn);
    let mut p = t;
    let mut k = height;
    while k > 0
        invariant k <= height && 0 <= s.rbn[k as int] && s.rbn[k as int] < m.nodes.len() && p == m.nodes[s.rbn[k as int]].ptr
        invariant full_below::<K, V>(&m, s.rbn, k as int)
        invariant forall i in 0..m.nodes.len() { held_m::<K, V, A>(&m, i) }
        decreases k
    {
        assert bd_at::<K, V>(&m, s.rbn, k as int) by {};
        held_read::<K, V, A>(&m, s.rbn[k as int]);
        m.wf_at(s.rbn[k as int]);
        if p.len() < CAPACITY {
            return (p, k);
        }
        assert m.nodes[s.rbn[k as int]].len == CAPACITY as int by {};
        border_par::<K, V>(&m, s.rbn, k as int);
        full_up::<K, V>(&m, s.rbn, k as int);
        p = p.parent();
        k -= 1;
    }
    return (p, k);
}

@opaque
spec fn chain_node<K, V, A: Allocator>(
    b: *mut Leaf<K, V>,
    hh: int,
    par: *mut Leaf<K, V>,
    pidx: int,
    gi: int,
    es: Seq<usize>,
) bool {
    return raw_len(b) == 0 && raw_parent(b) == par && raw_pidx(b) as int == pidx && raw_gi(b) == gi && (hh == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(b), es.len()) == es);
}

lemma chain_node_in<K, V, A: Allocator>(
    b: *mut Leaf<K, V>,
    hh: int,
    par: *mut Leaf<K, V>,
    pidx: int,
    gi: int,
    es: Seq<usize>,
)
    requires raw_len(b) == 0 && raw_parent(b) == par && raw_pidx(b) as int == pidx && raw_gi(b) == gi
    requires hh == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<K, V>(slot_edges::<K, V>(b), es.len()) == es
    ensures chain_node::<K, V, A>(b, hh, par, pidx, gi, es)
{}

lemma chain_node_out<K, V, A: Allocator>(
    b: *mut Leaf<K, V>,
    hh: int,
    par: *mut Leaf<K, V>,
    pidx: int,
    gi: int,
    es: Seq<usize>,
)
    requires chain_node::<K, V, A>(b, hh, par, pidx, gi, es)
    ensures raw_len(b) == 0 && raw_parent(b) == par && raw_pidx(b) as int == pidx && raw_gi(b) == gi
    ensures hh == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<K, V>(slot_edges::<K, V>(b), es.len()) == es
{}

// Ghost single-node index wrapper passed to `chain_node_set` during right-spine construction.
pub(module) struct Gi {
    pub(module) ghost i: int,
}

fn chain_node_set<K, V, A: Allocator>(
    b: *mut Leaf<K, V>,
    hh: usize,
    par: *mut Leaf<K, V>,
    pidx: usize,
    g: Gi,
    edge: usize,
)
    requires hh <= 1 && pidx <= CAPACITY
    ensures raw_len(b) == 0 && raw_parent(b) == par && raw_pidx(b) as int == pidx as int && raw_gi(b) == g.i
    ensures hh == 0 || bits_of::<K, V>(slot_edges::<K, V>(b), 1) == Seq::<usize>::empty().push(edge)
    panics if false
{
    ghost unsafe (*b).gi = g.i;
    b.set_len(0);
    b.set_parent(par, pidx);
    if hh == 1 {
        put_edge::<K, V, A>(b, 0, Edge::<K, V, A> { bits: edge });
        bits_ext::<K, V>(slot_edges::<K, V>(b), 1, Seq::<usize>::empty().push(edge));
    }
}

spec fn spine_at<K, V, A: Allocator>(s: Seq<*mut Leaf<K, V>>, h: int, t: int, o: *mut Leaf<K, V>, l: int, n: int) bool {
    if t < 0 || t >= h || h > s.len() {
        return false;
    }
    return chain_node::<K, V, A>(
        s[h - 1 - t],
        spare_h(h - 1 - t),
        if t == 0 {
            o
        } else {
            s[h - t]
        },
        if t == 0 {
            l + 1
        } else {
            0
        },
        n + t,
        if t + 1 == h {
            Seq::<usize>::empty()
        } else {
            Seq::<usize>::empty().push(ebits::<K, V>(s[h - 2 - t], t + 2 == h))
        },
    );
}

fn spine_init<K, V, A: Allocator>(
    b: Bs<K, V>,
    a: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    h: usize,
    o: *mut Leaf<K, V>,
    g: Gi,
    l: usize,
)
    requires forall i in 0..b.m.nodes.len() { held_m::<K, V, A>(&b.m, i) }
    requires 1 <= h && h <= SPARES && sp.s.len() == h as int && forall j in 0..h as int { (*a)[j as usize] == sp.s[j] }
    requires forall j in 0..h as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    requires b.m.spares_ok(sp.s, 0) && l < CAPACITY && 0 <= g.i && g.i < b.m.nodes.len() && b.m.nodes[g.i].ptr == o && b.m.nodes[g.i].h > 0
    ensures *a == old(*a)
    ensures forall i in 0..b.m.nodes.len() { held_m::<K, V, A>(&b.m, i) }
    ensures forall j in 0..h as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    ensures forall t in 0..h as int { spine_at::<K, V, A>(sp.s, h as int, t, o, l as int, b.m.nodes.len()) }
    panics if false
{
    b.m.spares_distinct(sp.s);
    b.m.apart_out(sp.s, 0);
    ghost let n = b.m.nodes.len();
    let mut j: usize = 0;
    while j < h
        invariant j <= h && *a == old(*a) && forall i in 0..b.m.nodes.len() { held_m::<K, V, A>(&b.m, i) }
        invariant forall q2 in 0..h as int { spare_k::<K, V, A>(sp.s, q2) && nheld::<K, V, A>(sp.s[q2], spare_h(q2)) }
        invariant forall t in 0..j as int { spine_at::<K, V, A>(sp.s, h as int, t, o, l as int, n) }
        decreases h - j
    {
        let q = h - 1 - j;
        let nb = (*a)[q];
        b.m.spare_get(sp.s, 0, q as int);
        assert spare_k::<K, V, A>(sp.s, q as int) && nheld::<K, V, A>(sp.s[q as int], spare_h(q as int)) && nb != o by {};
        assert forall t in 0..j as int { sp.s[h as int - 1 - t] != nb } by {};
        let par = if j == 0 {
            o
        } else {
            (*a)[q + 1]
        };
        let pidx = if j == 0 {
            l + 1
        } else {
            0
        };
        let edge = if q == 0 {
            0
        } else if q == 1 {
            (*a)[q - 1] as usize | 1
        } else {
            (*a)[q - 1] as usize
        };
        assert j == 0 || q as int + 1 == h as int - j as int && par == sp.s[h as int - j as int] by {};
        assert q == 0 || edge == ebits::<K, V>(sp.s[h as int - 2 - j as int], j as int + 2 == h as int) by {};
        let mut g = Gi {};
        ghost g.i = n + j as int;
        let hh: usize = if q == 0 {
            0
        } else {
            1
        };
        assert hh as int == spare_h(q as int) by {};
        chain_node_set::<K, V, A>(nb, hh, par, pidx, g, edge);
        ghost let es = if q == 0 {
            Seq::<usize>::empty()
        } else {
            Seq::<usize>::empty().push(edge)
        };
        chain_node_in::<K, V, A>(nb, hh as int, par, pidx as int, n + j as int, es);
        assert spine_at::<K, V, A>(sp.s, h as int, j as int, o, l as int, n) by {};
        assert forall t in 0..j as int { spine_at::<K, V, A>(sp.s, h as int, t, o, l as int, n) } by {};
        j += 1;
    }
}

lemma held_node<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int)
    requires held_m::<K, V, A>(m, i) && m.nodes[i].h > 0
    ensures nheld::<K, V, A>(m.nodes[i].ptr, m.nodes[i].h) && raw_gi(m.nodes[i].ptr) == i && raw_len(m.nodes[i].ptr) as int == m.nodes[i].len
    ensures node_kvs::<K, V>(m.nodes[i].ptr) == m.nodes[i].keys
    ensures m.nodes[i].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m.nodes[i].ptr),
        m.nodes[i].edge.len(),
    ) == m.nodes[i].edge
    ensures raw_parent(m.nodes[i].ptr) == m.mparent(m.nodes[i].par) && raw_pidx(m.nodes[i].ptr) as int == m.nodes[i].pidx
{}

lemma nheld_as<K, V, A: Allocator>(n: *mut Leaf<K, V>, a: int, b: int)
    requires nheld::<K, V, A>(n, a) && a == 0 == (b == 0)
    ensures nheld::<K, V, A>(n, b)
{}

spec fn tops<T>(s: Seq<T>, k: int) Seq<T>
    decreases k
{
    return if k <= 0 || k > s.len() {
        Seq::<T>::empty()
    } else {
        tops(s, k - 1).push(s[s.len() - k])
    };
}

lemma tops_at<T>(s: Seq<T>, k: int)
    requires 0 <= k && k <= s.len()
    ensures tops(s, k).len() == k && forall j in 0..k { tops(s, k)[j] == s[s.len() - 1 - j] }
    decreases k
{
    if k > 0 {
        tops_at::<T>(s, k - 1);
    }
}

lemma bits_push<K, V>(s: Seq<Edge<K, V, Global>>, n: int, es: Seq<usize>, x: usize)
    requires 0 <= n && n < s.len() && bits_of::<K, V>(s, n) == es
    ensures bits_of::<K, V>(s.update(n, Edge::<K, V, Global> { bits: x }), n + 1) == es.push(x)
{
    let t = s.update(n, Edge::<K, V, Global> { bits: x });
    bits_eq_at::<K, V>(s, n, es);
    assert forall j in 0..n { t[j].bits == es[j] } && t[n].bits == x by {};
    bits_ext::<K, V>(t, n + 1, es.push(x));
}

fn chain_top<K, V, A: Allocator>(b: Bs<K, V>, o: *mut Leaf<K, V>, g: Gi, key: K, value: V, bits: usize)
    requires forall i in 0..b.m.nodes.len() { held_m::<K, V, A>(&b.m, i) }
    requires 0 <= g.i && g.i < b.m.nodes.len() && b.m.nodes[g.i].ptr == o && b.m.nodes[g.i].h > 0
    requires b.m.nodes[g.i].len < CAPACITY as int && b.m.nodes[g.i].keys.len() == b.m.nodes[g.i].len && b.m.nodes[g.i].edge.len() == b.m.nodes[g.i].len + 1
    ensures forall i in 0..b.m.nodes.len() { mem_held::<K, V, A>(&b.m, i) }
    ensures forall i in 0..b.m.nodes.len() { i == g.i || mem_body::<K, V, A>(&b.m, i) && mem_link::<K, V>(&b.m, i) }
    ensures raw_len(o) as int == b.m.nodes[g.i].len + 1
    ensures node_kvs::<K, V>(o) == b.m.nodes[g.i].keys.push((key, value))
    ensures bits_of::<K, V>(slot_edges::<K, V>(o), b.m.nodes[g.i].len + 2) == b.m.nodes[g.i].edge.push(bits)
    ensures raw_parent(o) == b.m.mparent(b.m.nodes[g.i].par) && raw_pidx(o) as int == b.m.nodes[g.i].pidx
    panics if false
{
    ghost let m = b.m;
    held_node::<K, V, A>(&m, g.i);
    nheld_as::<K, V, A>(o, m.nodes[g.i].h, 1);
    held_works::<K, V, A>(&m);
    assert forall i in 0..m.nodes.len() { i == g.i || m.nodes[i].ptr != o } by {};
    let l = o.len();
    ghost let e0 = slot_edges::<K, V>(o);
    o.insert_fit_edge::<A>(l, key, value, Edge::<K, V, A> { bits: bits });
    nheld_as::<K, V, A>(o, 1, m.nodes[g.i].h);
    ins_kv_end::<K, V>(m.nodes[g.i].keys, (key, value));
    moved_none::<Edge<K, V, Global>>(e0, l as int + 2, l as int + 1);
    assert slot_edges::<K, V>(o) == e0.update(l as int + 1, Edge::<K, V, Global> { bits: bits }) by {};
    bits_push::<K, V>(e0, l as int + 1, m.nodes[g.i].edge, bits);
}

lemma spares_bump<K, V>(m0: &Model<(K, V), K, V>, s: Seq<*mut Leaf<K, V>>, k: int, m1: &Model<(K, V), K, V>, rb: usize)
    requires m0.spares_ok(s, 0) && s.len() == k + 1 && 0 <= k && m0.nodes.len() > 0 && m0.root_rel(m1, s[k], rb)
    ensures m1.spares_ok(s.take(k), 0) && s.take(k).len() == k && forall j in 0..k { s.take(k)[j] == s[j] }
{
    m0.apart_out(s, 0);
    m0.root_unfold(m1, s[k], rb);
    m0.root_split_at_root(m1, s[k], rb);
    m0.root_at_n(m1, s[k], rb);
    let t = s.take(k);
    let n = m0.nodes.len();
    let mut j: int = 0;
    while j < k
        invariant 0 <= j && j <= k && forall q in 0..j { forall x in 0..m1.nodes.len() { m1.nodes[x].ptr != t[q] } }
        decreases k - j
    {
        let mut x: int = 0;
        while x < n + 1
            invariant 0 <= x && x <= n + 1 && forall y in 0..x { m1.nodes[y].ptr != t[j] }
            decreases n + 1 - x
        {
            if 0 < x && x < n {
                m0.root_at_other(m1, s[k], rb, x);
            }
            x += 1;
        }
        j += 1;
    }
    m1.apart_in(t, 0);
}

lemma tops_get<T>(s: Seq<T>, k: int, j: int, q: int)
    requires 0 <= j && j < k && k <= s.len() && q == s.len() - 1 - j
    ensures tops(s, k)[j] == s[q] && tops(s, k).len() == k
{
    tops_at::<T>(s, k);
}

fn chain_mem<K, V, A: Allocator>(
    b: Bs<K, V>,
    a: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    o: *mut Leaf<K, V>,
    g: Gi,
    h: usize,
    key: K,
    value: V,
)
    requires forall i in 0..b.m.nodes.len() { held_m::<K, V, A>(&b.m, i) }
    requires 0 <= g.i && g.i < b.m.nodes.len() && b.m.nodes[g.i].ptr == o && b.m.nodes[g.i].h == h as int && 1 <= h && h <= SPARES
    requires b.m.nodes[g.i].len < CAPACITY as int && b.m.nodes[g.i].keys.len() == b.m.nodes[g.i].len && b.m.nodes[g.i].edge.len() == b.m.nodes[g.i].len + 1
    requires sp.s.len() == h as int && forall j in 0..h as int { (*a)[j as usize] == sp.s[j] } && b.m.spares_ok(sp.s, 0)
    requires forall j in 0..h as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    ensures *a == old(*a)
    ensures forall j in 0..h as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    ensures forall i in 0..b.m.nodes.len() { mem_held::<K, V, A>(&b.m, i) }
    ensures forall i in 0..b.m.nodes.len() { i == g.i || mem_body::<K, V, A>(&b.m, i) && mem_link::<K, V>(&b.m, i) }
    ensures forall t in 0..h as int { spine_at::<K, V, A>(sp.s, h as int, t, o, b.m.nodes[g.i].len, b.m.nodes.len()) }
    ensures raw_len(o) as int == b.m.nodes[g.i].len + 1
    ensures node_kvs::<K, V>(o) == b.m.nodes[g.i].keys.push((key, value))
    ensures bits_of::<K, V>(slot_edges::<K, V>(o), b.m.nodes[g.i].len + 2) == b.m.nodes[g.i].edge.push(
        ebits::<K, V>(sp.s[h as int - 1], h == 1),
    )
    ensures raw_parent(o) == b.m.mparent(b.m.nodes[g.i].par) && raw_pidx(o) as int == b.m.nodes[g.i].pidx
    panics if false
{
    held_node::<K, V, A>(&b.m, g.i);
    b.m.apart_out(sp.s, 0);
    b.m.spares_distinct(sp.s);
    let l = o.len();
    spine_init::<K, V, A>(b, a, sp, h, o, g, l);
    assert forall j in 0..h as int { sp.s[j] != o } by {};
    let top = (*a)[h - 1];
    let bits = if h == 1 {
        top as usize | 1
    } else {
        top as usize
    };
    assert bits == ebits::<K, V>(sp.s[h as int - 1], h == 1) by {};
    chain_top::<K, V, A>(b, o, g, key, value, bits);
}

pub(module) fn push_room_w<K, V, A: Allocator>(s: Bs<K, V>, t: *mut Leaf<K, V>, key: K, value: V) Bs<K, V>
    requires s.m.model_wf() && s.m.nodes[0].off == 0 && s.m.nodes[0].sz == s.m.gk.len() && forall i in 0..s.m.nodes.len() {
        held_m::<K, V, A>(&s.m, i)
    }
    requires border_ok::<K, V>(&s.m, s.rbn) && t == s.m.nodes[s.rbn[s.m.nodes[0].h]].ptr && raw_len(t) as usize < CAPACITY
    requires s.m.nodes[0].h == 0 || s.m.nodes[0].len >= 1
    ensures |r| r.rbn == s.rbn && r.m.model_wf() && border_ok::<K, V>(&r.m, r.rbn)
    ensures |r| r.m.nodes[0].h == 0 || r.m.nodes[0].len >= 1
    ensures |r| forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) }
    ensures |r| r.m.gk == s.m.gk.push((key, value)) && r.m.nodes[0].off == 0 && r.m.nodes[0].sz == s.m.nodes[0].sz + 1
    ensures |r| s.m.same_shape(&r.m) && s.m.same_ptrs_hs(&r.m)
    panics if false
{
    ghost let m0 = s.m;
    border_out::<K, V>(&m0, s.rbn);
    ghost let g = s.rbn[m0.nodes[0].h];
    held_works::<K, V, A>(&m0);
    m0.leaf_facts(g);
    held_work::<K, V, A>(&m0, g);
    held_slots::<K, V, A>(&m0, g);
    let idx = t.len();
    ghost let p = m0.nodes[g].off + idx as int;
    border_end::<K, V>(&m0, s.rbn);
    assert p == m0.gk.len() by {};
    let mut w0 = Work::<K, V> {};
    ghost w0.m = m0;
    ghost w0.ex = -1;
    ghost w0.exat = 0;
    ghost w0.ex2 = -1;
    ghost w0.exat2 = 0;
    ghost w0.ci = g;
    ghost w0.slo = 0;
    ghost w0.kv = Seq::<(K, V)>::empty().push((key, value));
    let wr = room_work::<K, V, A>(w0, t, idx, key, value);
    gk_ins_elim::<K, V>(wr.m.gk, m0.gk, p, (key, value));
    ins_kv_end::<K, V>(m0.gk, (key, value));
    border_leaf::<K, V>(&m0, &wr.m, s.rbn, idx as int, (key, value));
    m0.ins_get(&wr.m, g, idx as int, (key, value), 0);
    let mut r = s;
    ghost r.m = wr.m;
    return r;
}

pub(module) spec fn fan_pow(h: int) int
    decreases h
{
    return if h <= 0 {
        1
    } else {
        (CAPACITY as int + 1) * fan_pow(h - 1)
    };
}

@opaque
pub(module) spec fn fan_ok(h: int, n: int) bool {
    return fan_pow(h) <= n + 1;
}

pub(module) lemma fan_ok_out(h: int, n: int)
    requires fan_ok(h, n)
    ensures fan_pow(h) <= n + 1
{}

pub(module) lemma fan_ok_in(h: int, n: int)
    requires fan_pow(h) <= n + 1
    ensures fan_ok(h, n)
{}

pub(module) lemma fan_ok_more(h: int, n: int)
    requires fan_ok(h, n)
    ensures fan_ok(h, n + 1)
{}

lemma fan_mono(a: int, b: int)
    requires 0 <= a && a <= b
    ensures 1 <= fan_pow(a) && fan_pow(a) <= fan_pow(b)
    decreases b
{
    if b > a {
        fan_mono(a, b - 1);
    } else if a > 0 {
        fan_mono(0, a - 1);
    }
}

pub(module) lemma fan_bound(h: int, n: int)
    requires 0 <= h && fan_pow(h) <= n + 1 && n < usize::MAX as int
    ensures h < 16
{
    if h >= 16 {
        fan_mono(16, h);
        assert fan_pow(1) == 16 && fan_pow(2) == 256 && fan_pow(3) == 4096 && fan_pow(4) == 65536 by {};
        assert fan_pow(5) == 1048576 && fan_pow(6) == 16777216 && fan_pow(7) == 268435456 && fan_pow(8) == 4294967296 by {};
        assert fan_pow(9) == 68719476736 && fan_pow(10) == 1099511627776 && fan_pow(11) == 17592186044416 by {};
        assert fan_pow(12) == 281474976710656 && fan_pow(13) == 4503599627370496 && fan_pow(14) == 72057594037927936 by {};
        assert fan_pow(15) == 1152921504606846976 && fan_pow(16) == 18446744073709551616 by {};
    }
}

lemma kids_size<K, V>(m: &Model<(K, V), K, V>, i: int, s: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h > 0 && m.nodes[i].len == CAPACITY as int && 0 <= s
    requires forall e in 0..m.nodes[i].len + 1 {
        0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && m.nodes[m.nodes[i].ch[e]].sz >= s
    }
    ensures m.nodes[i].sz >= (CAPACITY as int + 1) * (s + 1) - 1
{
    m.wf_at(i);
    let n = m.nodes[i].len;
    m.child_at(i, 0);
    let mut e: int = 0;
    while e < n
        invariant 0 <= e && e <= n && m.nodes[i].ch.len() == n + 1 && m.nodes[m.nodes[i].ch[e]].off >= m.nodes[i].off + e * (s + 1)
        decreases n - e
    {
        m.child_at(i, e);
        m.child_at(i, e + 1);
        assert m.child_next(i, e) by {};
        assert (e + 1) * (s + 1) == e * (s + 1) + s + 1 by {};
        e += 1;
    }
    m.child_at(i, n);
    let c = m.nodes[i].ch[n];
    assert m.nodes[c].off + m.nodes[c].sz == m.nodes[i].off + m.nodes[i].sz && m.nodes[c].sz >= s by {};
    assert m.nodes[c].off >= m.nodes[i].off + n * (s + 1) by {};
    assert n * (s + 1) == CAPACITY as int * s + CAPACITY as int by {};
}

lemma kids_links<K, V>(m: &Model<(K, V), K, V>, i: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h > 0
    ensures m.nodes[i].ch.len() == m.nodes[i].len + 1
    ensures forall e in 0..m.nodes[i].len + 1 {
        0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && m.nodes[m.nodes[i].ch[e]].h == m.nodes[i].h - 1
    }
{
    m.wf_at(i);
    m.keys_len(i);
    let n = m.nodes[i].len;
    let mut e: int = 0;
    while e <= n
        invariant 0 <= e && e <= n + 1 && m.nodes[i].ch.len() == n + 1
        invariant forall f in 0..e {
            0 <= m.nodes[i].ch[f] && m.nodes[i].ch[f] < m.nodes.len() && m.nodes[m.nodes[i].ch[f]].h == m.nodes[i].h - 1
        }
        decreases n + 1 - e
    {
        m.link_of(i, e);

        assert forall f in 0..e + 1 {
            0 <= m.nodes[i].ch[f] && m.nodes[i].ch[f] < m.nodes.len() && m.nodes[m.nodes[i].ch[f]].h == m.nodes[i].h - 1
        } by {};
        e += 1;
    }
}

lemma level_node<K, V>(m: &Model<(K, V), K, V>, d: int, i: int)
    requires m.model_wf() && 0 <= d && 0 <= i && i < m.nodes.len() && forall j in 0..m.nodes.len() {
        m.nodes[j].len == CAPACITY as int
    }
    requires d == 0 || forall j in 0..m.nodes.len() { m.nodes[j].h != d - 1 || m.nodes[j].sz >= fan_pow(d) - 1 }
    ensures m.nodes[i].h != d || m.nodes[i].sz >= fan_pow(d + 1) - 1
{
    if m.nodes[i].h != d {
        return;
    }
    m.wf_at(i);
    fan_mono(0, d);
    if d == 0 {
        assert m.leaf_ok(i) && fan_pow(1) == CAPACITY as int + 1 by {};
        return;
    }
    kids_links::<K, V>(m, i);

    assert forall e in 0..m.nodes[i].len + 1 {
        0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && m.nodes[m.nodes[i].ch[e]].sz >= fan_pow(d) - 1
    } by {};
    kids_size::<K, V>(m, i, fan_pow(d) - 1);
    assert (CAPACITY as int + 1) * fan_pow(d) == fan_pow(d + 1) by {};
}

lemma full_size<K, V>(m: &Model<(K, V), K, V>)
    requires m.model_wf() && m.nodes.len() > 0 && forall j in 0..m.nodes.len() { m.nodes[j].len == CAPACITY as int }
    ensures m.nodes[0].sz >= fan_pow(m.nodes[0].h + 1) - 1
{
    m.keys_len(0);
    let n = m.nodes.len() as int;
    let mut d: int = 0;
    while d <= m.nodes[0].h
        invariant 0 <= d && d <= m.nodes[0].h + 1 && forall j in 0..m.nodes.len() {
            m.nodes[j].h >= d || m.nodes[j].sz >= fan_pow(m.nodes[j].h + 1) - 1
        }
        decreases m.nodes[0].h + 1 - d
    {
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall j in 0..m.nodes.len() {
                m.nodes[j].h >= d || m.nodes[j].sz >= fan_pow(m.nodes[j].h + 1) - 1
            }
            invariant forall j in 0..i { m.nodes[j].h != d || m.nodes[j].sz >= fan_pow(d + 1) - 1 }
            decreases n - i
        {
            assert d == 0 || forall j in 0..m.nodes.len() { m.nodes[j].h != d - 1 || m.nodes[j].sz >= fan_pow(d) - 1 } by {};
            level_node::<K, V>(m, d, i);
            assert forall j in 0..i + 1 { m.nodes[j].h != d || m.nodes[j].sz >= fan_pow(d + 1) - 1 } by {};
            i += 1;
        }
        assert forall j in 0..m.nodes.len() { m.nodes[j].h >= d + 1 || m.nodes[j].sz >= fan_pow(m.nodes[j].h + 1) - 1 } by {};
        d += 1;
    }
    assert m.nodes[0].h < d by {};
}

spec fn two_pow(h: int) int
    decreases h
{
    return if h <= 0 {
        1
    } else {
        2 * two_pow(h - 1)
    };
}

lemma two_add(a: int, b: int)
    requires 0 <= a && 0 <= b
    ensures two_pow(a + b) == two_pow(a) * two_pow(b)
    decreases b
{
    if b > 0 {
        two_add(a, b - 1);
        assert two_pow(a + (b - 1)) == two_pow(a + b - 1) by {};
        assert two_pow(a + b) == 2 * two_pow(a + b - 1) && two_pow(b) == 2 * two_pow(b - 1) by {};
        assert 2 * (two_pow(a) * two_pow(b - 1)) == two_pow(a) * (2 * two_pow(b - 1)) by {};
    } else {
        assert two_pow(b) == 1 && a + b == a by {};
    }
}

lemma two_mono(a: int, b: int)
    requires 0 <= a && a <= b
    ensures 1 <= two_pow(a) && two_pow(a) <= two_pow(b)
    decreases b
{
    if b > a {
        two_mono(a, b - 1);
    } else if a > 0 {
        two_mono(0, a - 1);
    }
}

lemma two_pow_64()
    ensures two_pow(64) == 18446744073709551616 && two_pow(65) == 2 * two_pow(64)
{
    assert two_pow(1) == 2 by {};
    two_add(1, 1);
    two_add(2, 2);
    two_add(4, 4);
    two_add(8, 8);
    two_add(16, 16);
    two_add(32, 32);
}

pub(module) lemma two_bound(h: int, n: int)
    requires 0 <= h && two_pow(h + 1) - 1 <= n && n <= usize::MAX as int
    ensures h < 64 && (n < usize::MAX as int ==> h < 63)
{
    if h >= 63 {
        two_mono(64, h + 1);
        two_pow_64();
        if h >= 64 {
            two_mono(65, h + 1);
        }
    }
}

lemma kids_two<K, V>(m: &Model<(K, V), K, V>, i: int, s: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h > 0 && m.nodes[i].len >= 1 && 0 <= s
    requires forall e in 0..m.nodes[i].len + 1 {
        0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && m.nodes[m.nodes[i].ch[e]].sz >= s
    }
    ensures m.nodes[i].sz >= 2 * s + 1
{
    m.wf_at(i);
    let n = m.nodes[i].len;
    m.child_at(i, 0);
    let mut e: int = 0;
    while e < n
        invariant 0 <= e && e <= n && m.nodes[i].ch.len() == n + 1 && m.nodes[m.nodes[i].ch[e]].off >= m.nodes[i].off && (e == 0 || m.nodes[m.nodes[i].ch[e]].off >= m.nodes[i].off + s + 1)
        decreases n - e
    {
        m.child_at(i, e);
        m.child_at(i, e + 1);
        assert m.child_next(i, e) by {};
        e += 1;
    }
    m.child_at(i, n);
    let c = m.nodes[i].ch[n];
    assert m.nodes[c].off + m.nodes[c].sz == m.nodes[i].off + m.nodes[i].sz && m.nodes[c].sz >= s by {};
}

lemma level_two<K, V>(m: &Model<(K, V), K, V>, d: int, i: int)
    requires m.model_wf() && 0 <= d && 0 <= i && i < m.nodes.len() && m.filled(-1)
    requires d == 0 || forall j in 0..m.nodes.len() { m.nodes[j].h != d - 1 || m.nodes[j].sz >= two_pow(d) - 1 }
    ensures m.nodes[i].h != d || m.nodes[i].sz >= two_pow(d + 1) - 1
{
    if m.nodes[i].h != d {
        return;
    }
    m.wf_at(i);
    two_mono(0, d);
    assert m.nodes[i].len >= 1 by {};
    if d == 0 {
        assert m.leaf_ok(i) && two_pow(1) == 2 by {};
        return;
    }
    kids_links::<K, V>(m, i);

    assert forall e in 0..m.nodes[i].len + 1 {
        0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && m.nodes[m.nodes[i].ch[e]].sz >= two_pow(d) - 1
    } by {};
    kids_two::<K, V>(m, i, two_pow(d) - 1);
    assert 2 * two_pow(d) == two_pow(d + 1) by {};
}

pub(module) lemma two_size<K, V>(m: &Model<(K, V), K, V>)
    requires m.model_wf() && m.nodes.len() > 0 && m.filled(-1)
    ensures m.nodes[0].sz >= two_pow(m.nodes[0].h + 1) - 1
{
    m.keys_len(0);
    let n = m.nodes.len() as int;
    let mut d: int = 0;
    while d <= m.nodes[0].h
        invariant 0 <= d && d <= m.nodes[0].h + 1 && forall j in 0..m.nodes.len() {
            m.nodes[j].h >= d || m.nodes[j].sz >= two_pow(m.nodes[j].h + 1) - 1
        }
        decreases m.nodes[0].h + 1 - d
    {
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall j in 0..m.nodes.len() {
                m.nodes[j].h >= d || m.nodes[j].sz >= two_pow(m.nodes[j].h + 1) - 1
            }
            invariant forall j in 0..i { m.nodes[j].h != d || m.nodes[j].sz >= two_pow(d + 1) - 1 }
            decreases n - i
        {
            assert d == 0 || forall j in 0..m.nodes.len() { m.nodes[j].h != d - 1 || m.nodes[j].sz >= two_pow(d) - 1 } by {};
            level_two::<K, V>(m, d, i);
            assert forall j in 0..i + 1 { m.nodes[j].h != d || m.nodes[j].sz >= two_pow(d + 1) - 1 } by {};
            i += 1;
        }
        assert forall j in 0..m.nodes.len() { m.nodes[j].h >= d + 1 || m.nodes[j].sz >= two_pow(m.nodes[j].h + 1) - 1 } by {};
        d += 1;
    }
    assert m.nodes[0].h < d by {};
}

pub(module) lemma grow_bound<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires border_ok::<K, V>(m, rbn) && m.model_wf() && m.nodes[0].len == CAPACITY as int && full_below::<K, V>(
        m,
        rbn,
        0,
    )
    ensures fan_ok(m.nodes[0].h + 1, m.nodes[0].sz + 1)
{
    all_full::<K, V>(m, rbn);
    border_out::<K, V>(m, rbn);
    full_size::<K, V>(m);
    fan_ok_in(m.nodes[0].h + 1, m.nodes[0].sz + 1);
}

lemma full_all<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int)
    requires full_below::<K, V>(m, rbn, d)
    ensures forall k in d + 1..rbn.len() as int {
        0 <= rbn[k] && rbn[k] < m.nodes.len() && m.nodes[rbn[k]].len == CAPACITY as int
    }
{}

lemma all_full<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires border_ok::<K, V>(m, rbn) && m.nodes[0].len == CAPACITY as int && full_below::<K, V>(m, rbn, 0)
    ensures forall j in 0..m.nodes.len() { m.nodes[j].len == CAPACITY as int }
{
    border_out::<K, V>(m, rbn);
    full_all::<K, V>(m, rbn, 0);
    assert forall j in 0..m.nodes.len() { m.nodes[j].len == CAPACITY as int } by {};
}

spec fn fin_at<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, i: int) bool {
    if i < 0 || i >= m.nodes.len() {
        return false;
    }
    return if m.nodes[0].h - m.nodes[i].h <= d {
        m.nodes[i].len >= 1
    } else {
        bd_full::<K, V>(m, rbn, i)
    };
}

@opaque
spec fn fin_ok<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int) bool {
    if m.nodes.len() == 0 || m.nodes[0].h < 0 || rbn.len() != m.nodes[0].h + 1 || d < 0 || d > m.nodes[0].h {
        return false;
    }
    return rbn[0] == 0 && forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) } && forall k in d..m.nodes[0].h {
        bd_next::<K, V>(m, rbn, k)
    } && forall i in 0..m.nodes.len() { fin_at::<K, V>(m, rbn, d, i) };
}

lemma fin_out<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int)
    requires fin_ok::<K, V>(m, rbn, d)
    ensures m.nodes.len() > 0 && 0 <= m.nodes[0].h && rbn.len() == m.nodes[0].h + 1 && 0 <= d && d <= m.nodes[0].h && rbn[0] == 0
    ensures forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) }
    ensures forall k in d..m.nodes[0].h { bd_next::<K, V>(m, rbn, k) }
    ensures forall i in 0..m.nodes.len() { fin_at::<K, V>(m, rbn, d, i) }
{}

lemma fin_in<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int)
    requires m.nodes.len() > 0 && 0 <= m.nodes[0].h && rbn.len() == m.nodes[0].h + 1 && 0 <= d && d <= m.nodes[0].h && rbn[0] == 0
    requires forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) }
    requires forall k in d..m.nodes[0].h { bd_next::<K, V>(m, rbn, k) }
    requires forall i in 0..m.nodes.len() { fin_at::<K, V>(m, rbn, d, i) }
    ensures fin_ok::<K, V>(m, rbn, d)
{}

pub(module) lemma fin_start<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires border_ok::<K, V>(m, rbn) && m.nodes[0].len >= 1
    ensures fin_ok::<K, V>(m, rbn, 0)
{
    border_out::<K, V>(m, rbn);
    assert forall i in 0..m.nodes.len() { fin_at::<K, V>(m, rbn, 0, i) } by {};
    fin_in::<K, V>(m, rbn, 0);
}

lemma fin_end<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int)
    requires fin_ok::<K, V>(m, rbn, d) && d == m.nodes[0].h
    ensures m.filled(-1)
{
    fin_out::<K, V>(m, rbn, d);
    assert forall i in 0..m.nodes.len() as int { m.nodes[i].len >= 1 } by {};
    m.fill_of_n(-1, m.nodes.len());
}

lemma fin_next_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rbn: Seq<int>,
    d: int,
    li: int,
    ri: int,
    k: int,
)
    requires m0.same_but2_lc(m1, li, ri) && d + 1 <= k
    requires bd_at::<K, V>(m0, rbn, k) && bd_next::<K, V>(m0, rbn, k) && ri == rbn[d + 1] && 0 <= li && li < m0.nodes.len() && m0.nodes[li].h == m0.nodes[0].h - d - 1 && m0.nodes[ri].h == m0.nodes[0].h - d - 1
    requires k != d + 1 || 0 <= m1.nodes[ri].len && m1.nodes[ri].len < m1.nodes[ri].ch.len() && m1.nodes[ri].ch[m1.nodes[ri].len] == m0.nodes[ri].ch[m0.nodes[ri].len]
    ensures bd_next::<K, V>(m1, rbn, k)
{
    m0.same_but2_lc_at(m1, li, ri, 0);
    m0.same_but2_lc_at(m1, li, ri, rbn[k]);
    if k != d + 1 {
        assert rbn[k] != li && rbn[k] != ri by {};
    }
}

lemma fin_at_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    rbn: Seq<int>,
    d: int,
    li: int,
    ri: int,
    i: int,
)
    requires m0.same_but2_lc(m1, li, ri) && 0 <= i && i < m0.nodes.len()
    requires fin_at::<K, V>(m0, rbn, d, i) && 0 <= d + 1 && d + 1 < rbn.len() && ri == rbn[d + 1] && 0 <= li && li < m0.nodes.len() && m0.nodes[li].h == m0.nodes[0].h - d - 1 && m0.nodes[ri].h == m0.nodes[0].h - d - 1
    requires m1.nodes[li].len >= 1 && m1.nodes[ri].len >= 1
    ensures fin_at::<K, V>(m1, rbn, d + 1, i)
{
    m0.same_but2_lc_at(m1, li, ri, 0);
    m0.same_but2_lc_at(m1, li, ri, i);
}

lemma fin_nexts<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, li: int, ri: int)
    requires m0.same_but2_lc(m1, li, ri) && 0 <= d + 1
    requires forall k in 0..m0.nodes[0].h + 1 { bd_at::<K, V>(m0, rbn, k) } && forall k in d..m0.nodes[0].h {
        bd_next::<K, V>(m0, rbn, k)
    }
    requires d + 1 < rbn.len() && ri == rbn[d + 1] && 0 <= li && li < m0.nodes.len() && m0.nodes[li].h == m0.nodes[0].h - d - 1 && m0.nodes[ri].h == m0.nodes[0].h - d - 1
    requires d + 1 == m0.nodes[0].h || 0 <= m1.nodes[ri].len && m1.nodes[ri].len < m1.nodes[ri].ch.len() && m1.nodes[ri].ch[m1.nodes[ri].len] == m0.nodes[ri].ch[m0.nodes[ri].len]
    ensures forall k in d + 1..m0.nodes[0].h { bd_next::<K, V>(m1, rbn, k) }
{
    let mut k = d + 1;
    while k < m0.nodes[0].h
        invariant d + 1 <= k && (k <= m0.nodes[0].h || k == d + 1) && forall j in d + 1..k {
            bd_next::<K, V>(m1, rbn, j)
        }
        decreases m0.nodes[0].h - k
    {
        fin_next_at::<K, V>(m0, m1, rbn, d, li, ri, k);
        assert forall j in d + 1..k + 1 { bd_next::<K, V>(m1, rbn, j) } by {};
        k += 1;
    }
}

lemma fin_ats<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, li: int, ri: int)
    requires m0.same_but2_lc(m1, li, ri)
    requires forall i in 0..m0.nodes.len() { fin_at::<K, V>(m0, rbn, d, i) } && 0 <= d + 1 && d + 1 < rbn.len() && ri == rbn[d + 1]
    requires 0 <= li && li < m0.nodes.len() && m0.nodes[li].h == m0.nodes[0].h - d - 1 && m0.nodes[ri].h == m0.nodes[0].h - d - 1
    requires m1.nodes[li].len >= 1 && m1.nodes[ri].len >= 1
    ensures forall i in 0..m1.nodes.len() { fin_at::<K, V>(m1, rbn, d + 1, i) }
{
    m0.same_but2_lc_at(m1, li, ri, li);
    let n = m0.nodes.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall j in 0..i { fin_at::<K, V>(m1, rbn, d + 1, j) }
        decreases n - i
    {
        fin_at_at::<K, V>(m0, m1, rbn, d, li, ri, i);
        assert forall j in 0..i + 1 { fin_at::<K, V>(m1, rbn, d + 1, j) } by {};
        i += 1;
    }
}

lemma fin_step<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, li: int, ri: int)
    requires fin_ok::<K, V>(m0, rbn, d) && d < m0.nodes[0].h && m0.same_but2_lc(m1, li, ri)
    requires 0 <= d + 1 && d + 1 < rbn.len() && ri == rbn[d + 1] && 0 <= li && li < m0.nodes.len() && m0.nodes[li].h == m0.nodes[0].h - d - 1
    requires m1.nodes[li].len >= 1 && m1.nodes[ri].len >= 1
    requires d + 1 == m0.nodes[0].h || 0 <= m1.nodes[ri].len && m1.nodes[ri].len < m1.nodes[ri].ch.len() && m1.nodes[ri].ch[m1.nodes[ri].len] == m0.nodes[ri].ch[m0.nodes[ri].len]
    ensures fin_ok::<K, V>(m1, rbn, d + 1)
{
    fin_out::<K, V>(m0, rbn, d);
    m0.same_but2_lc_at(m1, li, ri, 0);
    assert bd_at::<K, V>(m0, rbn, d + 1) by {};
    let mut k: int = 0;
    while k <= m0.nodes[0].h
        invariant 0 <= k && k <= m0.nodes[0].h + 1 && forall j in 0..k { bd_at::<K, V>(m1, rbn, j) }
        decreases m0.nodes[0].h + 1 - k
    {
        assert bd_at::<K, V>(m0, rbn, k) by {};
        m0.same_but2_lc_at(m1, li, ri, rbn[k]);
        k += 1;
    }
    fin_nexts::<K, V>(m0, m1, rbn, d, li, ri);
    fin_ats::<K, V>(m0, m1, rbn, d, li, ri);
    fin_in::<K, V>(m1, rbn, d + 1);
}

fn steal_left<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, h: usize, c: usize) Rem<K, V>
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    requires 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == p && w.m.nodes[w.ci].h == h as int + 1
    requires k as int < w.m.nodes[w.ci].len && k as int + 1 < w.m.nodes[w.ci].ch.len() && w.cx == w.m.nodes[w.ci].ch[k as int] && w.cy == w.m.nodes[w.ci].ch[k as int + 1]
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len()
    requires 0 < c && c as int < w.m.nodes[w.cx].len && w.m.nodes[w.cy].len + c as int <= CAPACITY as int
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) }
    ensures |r| r.ci == w.ci && r.cx == w.cx && r.cy == w.cy && r.z == -1
    ensures |r| r.m.gk == w.m.gk && w.m.same_but2_lc(&r.m, w.cx, w.cy) && r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| r.m.nodes[w.cx].len == w.m.nodes[w.cx].len - c as int && r.m.nodes[w.cy].len == w.m.nodes[w.cy].len + c as int
    ensures |r| h == 0 || 0 <= r.m.nodes[w.cy].len && r.m.nodes[w.cy].len < r.m.nodes[w.cy].ch.len() && 0 <= w.m.nodes[w.cy].len && w.m.nodes[w.cy].len < w.m.nodes[w.cy].ch.len() && r.m.nodes[w.cy].ch[r.m.nodes[w.cy].len] == w.m.nodes[w.cy].ch[w.m.nodes[w.cy].len]
    panics if false
{
    if h == 0 {
        assert in_pair::<K, V>(&w, k as int, false, c as int) by {};
        let r = steal_lf::<K, V, A>(w, p, k, false, c);
        return r;
    }
    assert in_pair::<K, V>(&w, k as int, false, c as int) by {};
    held_links::<K, V, A>(&w.m);
    kid_mem::<K, V>(&w.m, w.ci, k as int);
    return steal_in::<K, V, A>(w, p, k, false, h, c);
}

// Ghost right-border node path passed to `fix_level` when finalizing an underfull bulk-built spine.
pub(module) struct Bd {
    pub(module) ghost rbn: Seq<int>,
}

fn fix_level<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, d: usize, h: usize, b: Bd) (
    Rem<K, V>,
    *mut Leaf<K, V>
)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    requires fin_ok::<K, V>(&w.m, b.rbn, d as int) && d as int < w.m.nodes[0].h && h as int == w.m.nodes[0].h - d as int - 1 && p == w.m.nodes[b.rbn[d as int]].ptr
    ensures |r| r.0.m.model_wf() && forall i in 0..r.0.m.nodes.len() { held_m::<K, V, A>(&r.0.m, i) }
    ensures |r| fin_ok::<K, V>(&r.0.m, b.rbn, d as int + 1) && r.1 == r.0.m.nodes[b.rbn[d as int + 1]].ptr
    ensures |r| r.0.m.gk == w.m.gk && w.m.same_ptrs_hs(&r.0.m) && r.0.m.nodes[0].off == w.m.nodes[0].off && r.0.m.nodes[0].sz == w.m.nodes[0].sz
    panics if false
{
    fin_out::<K, V>(&w.m, b.rbn, d as int);
    ghost let rbn = b.rbn;
    ghost let pi = rbn[d as int];

    assert bd_at::<K, V>(&w.m, b.rbn, d as int) && bd_next::<K, V>(&w.m, b.rbn, d as int) && fin_at::<K, V>(
        &w.m,
        b.rbn,
        d as int,
        pi,
    ) by {};
    assert bd_at::<K, V>(&w.m, b.rbn, d as int + 1) by {};
    held_links::<K, V, A>(&w.m);
    ghost let k0 = w.m.nodes[pi].len - 1;
    kid_mem::<K, V>(&w.m, pi, k0 + 1);
    kid_mem::<K, V>(&w.m, pi, k0);
    w.m.keys_len(pi);
    ghost let li = w.m.nodes[pi].ch[k0];
    ghost let ri = w.m.nodes[pi].ch[k0 + 1];
    w.m.pair_of(pi, k0, li, ri);
    assert fin_at::<K, V>(&w.m, b.rbn, d as int, li) && w.m.nodes[li].len == CAPACITY as int by {};
    held_read::<K, V, A>(&w.m, pi);
    let k = p.len() - 1;
    let r = p.edge(k + 1);
    let mut w1 = w;
    ghost w1.ci = pi;
    ghost w1.cx = li;
    ghost w1.cy = ri;
    ghost w1.z = -1;
    if h > 0 {
        kid_mem::<K, V>(&w.m, ri, 0);
    }
    let rn = r.len();
    if rn < MIN_LEN {
        assert rn as int == w.m.nodes[ri].len && w1.m == w.m by {};
        w1 = steal_left::<K, V, A>(w1, p, k, h, MIN_LEN - rn);
    } else {
        w.m.same_but2_lc_refl(li, ri);
    }
    w.m.same_but2_lc_at(&w1.m, li, ri, ri);
    w.m.same_but2_lc_ptrs_hs(&w1.m, li, ri);
    fin_step::<K, V>(&w.m, &w1.m, b.rbn, d as int, li, ri);
    return (w1, r);
}

pub(module) fn fix_border<K, V, A: Allocator>(w: Rem<K, V>, root: *mut Leaf<K, V>, height: usize, b: Bd) Rem<K, V>
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) }
    requires fin_ok::<K, V>(&w.m, b.rbn, 0) && w.m.nodes[0].h == height as int && root == w.m.nodes[0].ptr
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) } && r.m.filled(-1)
    ensures |r| r.m.gk == w.m.gk && w.m.same_ptrs_hs(&r.m) && r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz
    panics if false
{
    fin_out::<K, V>(&w.m, b.rbn, 0);
    w.m.same_ptrs_hs_refl();
    let mut w0 = w;
    let mut node = root;
    let mut d: usize = 0;
    while d < height
        invariant w0.m.model_wf() && forall i in 0..w0.m.nodes.len() { held_m::<K, V, A>(&w0.m, i) }
        invariant fin_ok::<K, V>(&w0.m, b.rbn, d as int) && d <= height && node == w0.m.nodes[b.rbn[d as int]].ptr
        invariant w0.m.gk == w.m.gk && w.m.same_ptrs_hs(&w0.m) && w0.m.nodes[0].off == w.m.nodes[0].off && w0.m.nodes[0].sz == w.m.nodes[0].sz
        decreases height - d
    {
        ghost let m_pre = w0.m;
        w.m.same_ptrs_hs_at(&w0.m, 0);
        let (w1, next) = fix_level::<K, V, A>(w0, node, d, height - d - 1, b);
        w.m.same_ptrs_hs_trans(&m_pre, &w1.m);
        w0 = w1;
        node = next;
        d += 1;
    }
    w.m.same_ptrs_hs_at(&w0.m, 0);
    fin_end::<K, V>(&w0.m, b.rbn, d as int);
    return w0;
}

pub(module) fn remove_work<K, V, A: Allocator>(
    w: Rem<K, V>,
    alloc: &mut A,
    node: *mut Leaf<K, V>,
    idx: usize,
    h: usize,
    e: Edge<K, V, A>,
    height: usize,
    gl: *mut Leaf<K, V>,
    gi: usize,
    track: bool,
) (K, V, Rem<K, V>, Edge<K, V, A>, usize, *mut Leaf<K, V>, usize)
    requires rm_ok::<K, V, A>(&w) && w.z == -1 && w.m.nodes[0].off == 0 && 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == node
    requires w.m.nodes[w.ci].h == h as int && idx as int < w.m.nodes[w.ci].len
    requires e.bits != 0 && w.m.nodes[0].ptr == node_at::<K, V>(e.bits) && w.m.nodes[0].h == height as int && (e.bits & 1) == 1 == (height == 0)
    requires track ==> leaf_gap::<K, V>(&w.m, w.gf, gl, gi as int, key_pos::<K, V>(&w.m, w.ci, idx as int)) && (h == 0 ==> w.gf == w.ci && gi == idx)
    ensures |r| 0 <= key_pos::<K, V>(&w.m, w.ci, idx as int) && key_pos::<K, V>(&w.m, w.ci, idx as int) < w.m.gk.len()
    ensures |r| (r.0, r.1) == w.m.gk[key_pos::<K, V>(&w.m, w.ci, idx as int)]
    ensures |r| rm_ok::<K, V, A>(&r.2) && r.2.z == -1 && r.2.m.gk == del::<(K, V)>(
        w.m.gk,
        key_pos::<K, V>(&w.m, w.ci, idx as int),
    )
    ensures |r| r.2.m.nodes.len() == 0 == (r.3.bits == 0) && (r.2.m.nodes.len() == 0 ==> w.m.nodes[0].sz == 1)
    ensures |r| r.2.m.nodes.len() > 0 ==> r.2.m.nodes[0].ptr == node_at::<K, V>(r.3.bits) && r.2.m.nodes[0].h == r.4 as int && (r.3.bits & 1) == 1 == (r.4 == 0)
    ensures |r| r.2.m.nodes.len() > 0 ==> r.2.m.nodes[0].par == -1 && r.2.m.nodes[0].off == 0 && r.2.m.nodes[0].sz == w.m.nodes[0].sz - 1
    ensures |r| track && r.2.m.nodes.len() > 0 ==> leaf_gap::<K, V>(
        &r.2.m,
        r.2.gf,
        r.5,
        r.6 as int,
        key_pos::<K, V>(&w.m, w.ci, idx as int),
    )
    panics if false
{
    rm_out::<K, V, A>(&w);
    ghost let g = w.ci;
    ghost let m0 = w.m;
    pos_ok::<K, V>(&m0, g, idx as int);
    ghost let p = key_pos::<K, V>(&m0, g, idx as int);
    let mut s = w;
    let mut leaf = node;
    let mut i = idx;
    if h > 0 {
        held_links::<K, V, A>(&m0);
        kid_mem::<K, V>(&m0, g, idx as int + 1);
        leaf = node.edge(idx + 1).first_leaf(h - 1);
        i = 0;
        s = swap_succ::<K, V, A>(s, node, idx, leaf);
        del_swap::<(K, V)>(m0.gk, p);
    } else {
        m0.same_layout_refl();
    }
    rm_out::<K, V, A>(&s);
    m0.same_layout_at(&s.m, 0);
    m0.same_layout_at(&s.m, s.ci);
    if track {
        m0.same_layout_at(&s.m, w.gf);
    }
    assert rm_ok::<K, V, A>(&s) && s.z == -1 && 0 <= s.ci && s.ci < s.m.nodes.len() && s.m.nodes[s.ci].ptr == leaf && s.m.nodes[s.ci].h == 0 by {};
    assert i as int < s.m.nodes[s.ci].len && s.m.nodes[0].off == 0 && s.m.nodes[0].sz == m0.nodes[0].sz by {};
    assert s.m.nodes[s.ci].off + i as int < s.m.gk.len() && s.m.gk[s.m.nodes[s.ci].off + i as int] == m0.gk[p] by {};
    assert del::<(K, V)>(s.m.gk, s.m.nodes[s.ci].off + i as int) == del::<(K, V)>(m0.gk, p) by {};
    let (k, v, mut w1) = rem_leaf::<K, V, A>(s, leaf, i);
    rm_out::<K, V, A>(&w1);
    s.m.del_get(&w1.m, s.ci, i as int, 0);
    s.m.same_shape_at(&w1.m, 0);
    s.m.same_shape_at(&w1.m, s.ci);
    s.m.del_get(&w1.m, s.ci, i as int, s.ci);
    ghost w1.gf = w.gf;
    ghost w1.gp = p;
    if track {
        s.m.del_get(&w1.m, s.ci, i as int, w.gf);
        assert h == 0 ==> w.gf == s.ci && w1.m.nodes[w.gf].len == s.m.nodes[s.ci].len - 1 && w1.m.nodes[w.gf].off == s.m.nodes[w.gf].off by {};
        assert h > 0 ==> w.gf != s.ci && s.m.nodes[w.gf].off <= s.m.nodes[s.ci].off && w1.m.nodes[w.gf].len == s.m.nodes[w.gf].len && w1.m.nodes[w.gf].off == s.m.nodes[w.gf].off by {};
        assert leaf_gap::<K, V>(&w1.m, w1.gf, gl, gi as int, p) && p <= w1.m.nodes[w1.ci].off + w1.m.nodes[w1.ci].len by {};
    }
    let (w2, e2, hr, gl1, gi1) = rebalance_w::<K, V, A>(w1, alloc, leaf, 0, e, height, gl, gi, track);
    return (k, v, w2, e2, hr, gl1, gi1);
}

lemma root_height<K, V>(m: &Model<(K, V), K, V>, i: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h == m.nodes[0].h
    ensures i == 0
{
    if i > 0 {
        m.below_root(i);
    }
}

pub(module) lemma dict_rm<K: Ord, V>(s: Seq<(K, V)>, p: int, key: K)
    requires sorted_kv::<K, V>(s) && 0 <= p && p < s.len() && K::equiv(&key, &s[p].0)
    ensures dict_of::<K, V>(del::<(K, V)>(s, p)) == dict_of::<K, V>(s).remove(key)
    ensures dict_of::<K, V>(s).has(key) && dict_of::<K, V>(s).get(key) == s[p].1
{
    dict_del::<K, V>(s, p);
    K::equiv_sym(&key, &s[p].0);
    remove_equiv::<K, V>(dict_of::<K, V>(s), s[p].0, key);
    dict_at::<K, V>(s, p, key);
}

spec fn ebits<K, V>(p: *mut Leaf<K, V>, leaf: bool) usize {
    return if leaf {
        p as usize | 1
    } else {
        p as usize
    };
}

pub(module) lemma ebits_of<K, V>(p: *mut Leaf<K, V>, leaf: bool)
    requires (p as usize & 1) == 0 && p != null
    ensures node_at::<K, V>(ebits::<K, V>(p, leaf)) == p && ebits::<K, V>(p, leaf) != 0 && (ebits::<K, V>(p, leaf) & 1) == 1 == leaf
{
    if leaf {
        leaf_bits::<K, V>(p);
        assert (p as usize | 1) == p as usize + 1 by {};
    } else {
        in_bits::<K, V>(p);
    }
}

spec fn chain_old_len<K, V>(m0: &Model<(K, V), K, V>, o: int, i: int) int
    requires 0 <= o && o < m0.nodes.len() && 0 <= i && i < m0.nodes.len()
{
    return if i == o {
        m0.nodes[o].len + 1
    } else {
        m0.nodes[i].len
    };
}

spec fn chain_new_h(h: int, j: int) int {
    return h - 1 - j;
}

spec fn chain_new_par(o: int, t: int, j: int) int {
    return if j == 0 {
        o
    } else {
        t - 1
    };
}

spec fn chain_new_pidx(ol: int, j: int) int {
    return if j == 0 {
        ol + 1
    } else {
        0
    };
}

spec fn chain_new_off(gkl: int) int {
    return gkl + 1;
}

spec fn nodes_chain<K, V>(m0: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V), k: int) Seq<
    NodeModel<(K, V), K, V>
>
    requires 0 <= o && o < m0.nodes.len() && ns.len() >= 1 && k <= m0.nodes.len() + ns.len()
    decreases k
{
    if k <= 0 {
        return Seq::<NodeModel<(K, V), K, V>>::empty();
    }
    let n = m0.nodes.len();
    let h = ns.len();
    let i = k - 1;
    let mut nd = NodeModel::<(K, V), K, V> {};
    if i < n {
        nd.ptr = m0.nodes[i].ptr;
        nd.h = m0.nodes[i].h;
        nd.len = chain_old_len::<K, V>(m0, o, i);
        nd.keys = if i == o {
            m0.nodes[o].keys.push(x)
        } else {
            m0.nodes[i].keys
        };
        nd.edge = if i == o {
            m0.nodes[o].edge.push(ebits::<K, V>(ns[0], h == 1))
        } else {
            m0.nodes[i].edge
        };
        nd.par = m0.nodes[i].par;
        nd.pidx = m0.nodes[i].pidx;
        nd.ch = if i == o {
            m0.nodes[o].ch.push(n)
        } else {
            m0.nodes[i].ch
        };
        nd.off = m0.nodes[i].off;
        nd.sz = m0.size_after(o, i);
    } else {
        let j = i - n;
        nd.ptr = ns[j];
        nd.h = chain_new_h(h, j);
        nd.len = 0;
        nd.keys = Seq::<(K, V)>::empty();
        nd.edge = if j + 1 < h {
            Seq::<usize>::empty().push(ebits::<K, V>(ns[j + 1], j + 1 == h - 1))
        } else {
            Seq::<usize>::empty()
        };
        nd.par = chain_new_par(o, i, j);
        nd.pidx = chain_new_pidx(m0.nodes[o].len, j);
        nd.ch = if j + 1 < h {
            Seq::<int>::empty().push(i + 1)
        } else {
            Seq::<int>::empty()
        };
        nd.off = chain_new_off(m0.gk.len());
        nd.sz = 0;
    }
    return nodes_chain::<K, V>(m0, o, ns, x, k - 1).push(nd);
}

lemma nodes_chain_len<K, V>(m0: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V), k: int)
    requires 0 <= o && o < m0.nodes.len() && ns.len() >= 1 && 0 <= k && k <= m0.nodes.len() + ns.len()
    ensures nodes_chain::<K, V>(m0, o, ns, x, k).len() == k
    decreases k
{
    if k > 0 {
        nodes_chain_len::<K, V>(m0, o, ns, x, k - 1);
    }
}

lemma nodes_chain_get<K, V>(m0: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V), k: int, i: int)
    requires 0 <= o && o < m0.nodes.len() && ns.len() >= 1 && 0 <= i && i < k && k <= m0.nodes.len() + ns.len()
    ensures nodes_chain::<K, V>(m0, o, ns, x, k).len() == k
    ensures i < m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].ptr == m0.nodes[i].ptr && nodes_chain::<K, V>(
        m0,
        o,
        ns,
        x,
        k,
    )[i].h == m0.nodes[i].h && nodes_chain::<K, V>(m0, o, ns, x, k)[i].par == m0.nodes[i].par && nodes_chain::<K, V>(
        m0,
        o,
        ns,
        x,
        k,
    )[i].pidx == m0.nodes[i].pidx && nodes_chain::<K, V>(m0, o, ns, x, k)[i].off == m0.nodes[i].off && nodes_chain::<
        K,
        V
    >(m0, o, ns, x, k)[i].sz == m0.size_after(o, i)
    ensures i < m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].len == if i == o {
        m0.nodes[o].len + 1
    } else {
        m0.nodes[i].len
    }
    ensures i < m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].keys == if i == o {
        m0.nodes[o].keys.push(x)
    } else {
        m0.nodes[i].keys
    }
    ensures i < m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].edge == if i == o {
        m0.nodes[o].edge.push(ebits::<K, V>(ns[0], ns.len() == 1))
    } else {
        m0.nodes[i].edge
    }
    ensures i < m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].ch == if i == o {
        m0.nodes[o].ch.push(m0.nodes.len())
    } else {
        m0.nodes[i].ch
    }
    ensures i >= m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].ptr == ns[i - m0.nodes.len()] && nodes_chain::<
        K,
        V
    >(m0, o, ns, x, k)[i].h == ns.len() - 1 - (i - m0.nodes.len()) && nodes_chain::<K, V>(m0, o, ns, x, k)[i].len == 0 && nodes_chain::<
        K,
        V
    >(m0, o, ns, x, k)[i].keys == Seq::<(K, V)>::empty() && nodes_chain::<K, V>(m0, o, ns, x, k)[i].off == m0.gk.len() + 1 && nodes_chain::<
        K,
        V
    >(m0, o, ns, x, k)[i].sz == 0
    ensures i >= m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].edge == if i - m0.nodes.len() + 1 < ns.len() {
        Seq::<usize>::empty().push(ebits::<K, V>(ns[i - m0.nodes.len() + 1], i - m0.nodes.len() + 1 == ns.len() - 1))
    } else {
        Seq::<usize>::empty()
    }
    ensures i >= m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].ch == if i - m0.nodes.len() + 1 < ns.len() {
        Seq::<int>::empty().push(i + 1)
    } else {
        Seq::<int>::empty()
    }
    ensures i >= m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].par == if i == m0.nodes.len() {
        o
    } else {
        i - 1
    }
    ensures i >= m0.nodes.len() ==> nodes_chain::<K, V>(m0, o, ns, x, k)[i].pidx == if i == m0.nodes.len() {
        m0.nodes[o].len + 1
    } else {
        0
    }
    decreases k
{
    nodes_chain_len::<K, V>(m0, o, ns, x, k - 1);
    if i < k - 1 {
        nodes_chain_get::<K, V>(m0, o, ns, x, k - 1, i);
    } else {
        let n = m0.nodes.len();
        let h = ns.len();
        let mut nd = NodeModel::<(K, V), K, V> {};
        if i < n {
            nd.ptr = m0.nodes[i].ptr;
            nd.h = m0.nodes[i].h;
            nd.len = chain_old_len::<K, V>(m0, o, i);
            nd.keys = if i == o {
                m0.nodes[o].keys.push(x)
            } else {
                m0.nodes[i].keys
            };
            nd.edge = if i == o {
                m0.nodes[o].edge.push(ebits::<K, V>(ns[0], h == 1))
            } else {
                m0.nodes[i].edge
            };
            nd.par = m0.nodes[i].par;
            nd.pidx = m0.nodes[i].pidx;
            nd.ch = if i == o {
                m0.nodes[o].ch.push(n)
            } else {
                m0.nodes[i].ch
            };
            nd.off = m0.nodes[i].off;
            nd.sz = m0.size_after(o, i);
        } else {
            let j = i - n;
            nd.ptr = ns[j];
            nd.h = chain_new_h(h, j);
            nd.len = 0;
            nd.keys = Seq::<(K, V)>::empty();
            nd.edge = if j + 1 < h {
                Seq::<usize>::empty().push(ebits::<K, V>(ns[j + 1], j + 1 == h - 1))
            } else {
                Seq::<usize>::empty()
            };
            nd.par = chain_new_par(o, i, j);
            nd.pidx = chain_new_pidx(m0.nodes[o].len, j);
            nd.ch = if j + 1 < h {
                Seq::<int>::empty().push(i + 1)
            } else {
                Seq::<int>::empty()
            };
            nd.off = chain_new_off(m0.gk.len());
            nd.sz = 0;
        }
        nm_eq::<(K, V), K, V>(nodes_chain::<K, V>(m0, o, ns, x, k)[i], nd);
    }
}

@opaque
spec fn chain_rel<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V)) bool {
    let n = m0.nodes.len();
    let h = ns.len();
    if o < 0 || o >= n || h < 1 || m0.nodes[o].h != h {
        return false;
    }
    return m1.nodes == nodes_chain::<K, V>(m0, o, ns, x, n + h) && m1.gk == m0.gk.push(x);
}

lemma chain_lens<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V))
    requires chain_rel::<K, V>(m0, m1, o, ns, x)
    ensures m1.nodes.len() == m0.nodes.len() + ns.len() && m1.gk.len() == m0.gk.len() + 1
{
    nodes_chain_len::<K, V>(m0, o, ns, x, m0.nodes.len() + ns.len());
}

lemma chain_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && 0 <= i && i < m0.nodes.len()
    ensures 0 <= o && o < m0.nodes.len() && ns.len() >= 1 && m0.nodes[o].h == ns.len()
    ensures m1.nodes[i].ptr == m0.nodes[i].ptr && m1.nodes[i].h == m0.nodes[i].h && m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx && m1.nodes[i].off == m0.nodes[i].off
    ensures m1.nodes[i].len == if i == o {
        m0.nodes[o].len + 1
    } else {
        m0.nodes[i].len
    }
    ensures m1.nodes[i].keys == if i == o {
        m0.nodes[o].keys.push(x)
    } else {
        m0.nodes[i].keys
    }
    ensures m1.nodes[i].edge == if i == o {
        m0.nodes[o].edge.push(ebits::<K, V>(ns[0], ns.len() == 1))
    } else {
        m0.nodes[i].edge
    }
    ensures m1.nodes[i].ch == if i == o {
        m0.nodes[o].ch.push(m0.nodes.len())
    } else {
        m0.nodes[i].ch
    }
    ensures m1.nodes[i].sz == m0.size_after(o, i) && m1.gk == m0.gk.push(x)
    ensures m1.nodes.len() == m0.nodes.len() + ns.len()
{
    nodes_chain_get::<K, V>(m0, o, ns, x, m0.nodes.len() + ns.len(), i);
}

lemma chain_new<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    j: int,
    t: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && 0 <= j && j < ns.len() && t == m0.nodes.len() + j
    ensures m1.nodes[t].ptr == ns[j] && m1.nodes[t].h == ns.len() - 1 - j
    ensures m1.nodes[t].len == 0 && m1.nodes[t].keys == Seq::<(K, V)>::empty()
    ensures m1.nodes[t].edge == if j + 1 < ns.len() {
        Seq::<usize>::empty().push(ebits::<K, V>(ns[j + 1], j + 1 == ns.len() - 1))
    } else {
        Seq::<usize>::empty()
    }
    ensures m1.nodes[t].ch == if j + 1 < ns.len() {
        Seq::<int>::empty().push(t + 1)
    } else {
        Seq::<int>::empty()
    }
    ensures m1.nodes[t].par == if j == 0 {
        o
    } else {
        t - 1
    }
    ensures m1.nodes[t].pidx == if j == 0 {
        m0.nodes[o].len + 1
    } else {
        0
    }
    ensures m1.nodes[t].off == m0.gk.len() + 1 && m1.nodes[t].sz == 0
{
    nodes_chain_get::<K, V>(m0, o, ns, x, m0.nodes.len() + ns.len(), t);
}

spec fn ups(n: int, k: int) Seq<int>
    decreases k
{
    return if k <= 0 {
        Seq::<int>::empty()
    } else {
        ups(n, k - 1).push(n + k - 1)
    };
}

lemma ups_at(n: int, k: int)
    requires 0 <= k
    ensures ups(n, k).len() == k && forall j in 0..k { ups(n, k)[j] == n + j }
    decreases k
{
    if k > 0 {
        ups_at(n, k - 1);
    }
}

spec fn chain_rbn(rbn: Seq<int>, d: int, n: int, h: int) Seq<int>
    requires 0 <= d && d < rbn.len()
{
    return rbn.take(d + 1).concat(ups(n, h));
}

lemma chain_rbn_at(rbn: Seq<int>, d: int, n: int, h: int, k: int, t: int)
    requires 0 <= d && d < rbn.len() && 0 <= h && 0 <= k && k < d + 1 + h && t == n + k - d - 1
    ensures chain_rbn(rbn, d, n, h).len() == d + 1 + h && chain_rbn(rbn, d, n, h)[k] == if k <= d {
        rbn[k]
    } else {
        t
    }
{
    ups_at(n, h);
    let a = rbn.take(d + 1);
    assert a.len() == d + 1 by {};
    if k <= d {
        cat_lo::<int>(a, ups(n, h), k);
        assert a[k] == rbn[k] by {};
    } else {
        cat_hi::<int>(a, ups(n, h), k - d - 1, k);
    }
}

pub(module) spec fn bd_at<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, k: int) bool {
    return 0 <= k && k < rbn.len() && 0 <= rbn[k] && rbn[k] < m.nodes.len() && m.nodes[rbn[k]].h == m.nodes[0].h - k;
}

spec fn bd_next<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, k: int) bool {
    if k < 0 || k + 1 >= rbn.len() || rbn[k] < 0 || rbn[k] >= m.nodes.len() {
        return false;
    }
    let x = rbn[k];
    return 0 <= m.nodes[x].len && m.nodes[x].len < m.nodes[x].ch.len() && rbn[k + 1] == m.nodes[x].ch[m.nodes[x].len];
}

spec fn bd_full<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, i: int) bool {
    if i < 0 || i >= m.nodes.len() {
        return false;
    }
    let d = m.nodes[0].h - m.nodes[i].h;
    return 0 <= m.nodes[i].h && 0 <= d && d < rbn.len() && (i == rbn[d] || m.nodes[i].len == CAPACITY as int);
}

@opaque
pub(module) spec fn border_ok<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>) bool {
    if m.nodes.len() == 0 || m.nodes[0].h < 0 || rbn.len() != m.nodes[0].h + 1 {
        return false;
    }
    return rbn[0] == 0 && forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) } && forall k in 0..m.nodes[0].h {
        bd_next::<K, V>(m, rbn, k)
    } && forall i in 0..m.nodes.len() { bd_full::<K, V>(m, rbn, i) };
}

pub(module) lemma border_out<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires border_ok::<K, V>(m, rbn)
    ensures m.nodes.len() > 0 && m.nodes[0].h >= 0 && rbn.len() == m.nodes[0].h + 1 && rbn[0] == 0
    ensures forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) }
    ensures forall k in 0..m.nodes[0].h { bd_next::<K, V>(m, rbn, k) }
    ensures forall i in 0..m.nodes.len() { bd_full::<K, V>(m, rbn, i) }
{}

pub(module) lemma border_in<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires m.nodes.len() > 0 && m.nodes[0].h >= 0 && rbn.len() == m.nodes[0].h + 1 && rbn[0] == 0
    requires forall k in 0..m.nodes[0].h + 1 { bd_at::<K, V>(m, rbn, k) }
    requires forall k in 0..m.nodes[0].h { bd_next::<K, V>(m, rbn, k) }
    requires forall i in 0..m.nodes.len() { bd_full::<K, V>(m, rbn, i) }
    ensures border_ok::<K, V>(m, rbn)
{}

spec fn chain_at<K, V>(m0: &Model<(K, V), K, V>, rbn: Seq<int>, o: int, d: int, ns: Seq<*mut Leaf<K, V>>) bool {
    if !m0.model_wf() || !border_ok::<K, V>(m0, rbn) || m0.nodes.len() == 0 || d < 0 || d >= m0.nodes[0].h || d >= rbn.len() {
        return false;
    }
    return o == rbn[d] && 0 <= o && o < m0.nodes.len() && m0.nodes[o].h == ns.len() && ns.len() == m0.nodes[0].h - d && m0.nodes[o].len < CAPACITY as int && m0.nodes[o].off + m0.nodes[o].sz == m0.gk.len() && blocks_ok::<
        K,
        V
    >(ns) && full_below::<K, V>(m0, rbn, d);
}

@opaque
pub(module) spec fn full_below<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int) bool {
    return forall k in d + 1..rbn.len() as int {
        0 <= rbn[k] && rbn[k] < m.nodes.len() && m.nodes[rbn[k]].len == CAPACITY as int
    };
}

lemma full_at<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, k: int)
    requires full_below::<K, V>(m, rbn, d) && d < k && k < rbn.len()
    ensures 0 <= rbn[k] && rbn[k] < m.nodes.len() && m.nodes[rbn[k]].len == CAPACITY as int
{}

@opaque
spec fn blocks_ok<K, V>(ns: Seq<*mut Leaf<K, V>>) bool {
    return forall j in 0..ns.len() { (ns[j] as usize & 1) == 0 && ns[j] != null };
}

lemma block_at<K, V>(ns: Seq<*mut Leaf<K, V>>, j: int)
    requires blocks_ok::<K, V>(ns) && 0 <= j && j < ns.len()
    ensures (ns[j] as usize & 1) == 0 && ns[j] != null
{}

lemma chain_up_new<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    j: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && m0.model_wf() && 0 <= j && j < ns.len()
    ensures m1.up_ok(m0.nodes.len() + j)
{
    let n = m0.nodes.len();
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_new::<K, V>(m0, m1, o, ns, x, j, n + j);
    let i = n + j;
    if j == 0 {
        chain_old::<K, V>(m0, m1, o, ns, x, o);
        m0.wf_at(o);
        m0.inner_at(o);
        push_last::<int>(m0.nodes[o].ch, n);
        assert m1.nodes[o].ch[m0.nodes[o].len + 1] == i && m1.nodes[o].h == m1.nodes[i].h + 1 by {};
        m1.parent_at(i, o, m0.nodes[o].len + 1);
    } else {
        chain_new::<K, V>(m0, m1, o, ns, x, j - 1, n + j - 1);
        assert m1.nodes[n + j - 1].ch[0] == i && m1.nodes[n + j - 1].h == m1.nodes[i].h + 1 by {};
        m1.parent_at(i, n + j - 1, 0);
    }
}

lemma chain_kid_new<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    j: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && 0 <= j && j + 1 < ns.len()
    requires (ns[j + 1] as usize & 1) == 0 && ns[j + 1] != null
    ensures m1.inner_ok(m0.nodes.len() + j)
{
    let n = m0.nodes.len();
    let h = ns.len();
    let i = n + j;
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_new::<K, V>(m0, m1, o, ns, x, j, i);
    chain_new::<K, V>(m0, m1, o, ns, x, j + 1, n + j + 1);
    ebits_of::<K, V>(ns[j + 1], j + 1 == h - 1);
    let c = n + j + 1;
    let b = ebits::<K, V>(ns[j + 1], j + 1 == h - 1);
    assert m1.nodes[i].ch.len() == 1 && m1.nodes[i].edge.len() == 1 && m1.nodes[i].len == 0 && m1.nodes[i].keys.len() == 0 by {};
    assert m1.nodes[i].ch[0] == c && m1.nodes[i].edge[0] == b by {};
    assert 0 <= c && c < m1.nodes.len() && m1.nodes[c].h == m1.nodes[i].h - 1 && m1.nodes[c].par == i && m1.nodes[c].pidx == 0 by {};
    assert m1.nodes[c].ptr == ns[j + 1] by {};
    assert node_at::<K, V>(b) == m1.nodes[c].ptr by {};
    assert b != 0 by {};
    assert (b & 1) == 1 == (m1.nodes[i].h == 1) by {};
    assert m1.child_link(i, 0) by {};
    assert m1.child_range(i, 0) by {};
    assert m1.child_step(i, 0) by {};
    m1.inner_one(i);
}

lemma chain_kid_size<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
    e: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    requires 0 <= i && i < m0.nodes.len() && m0.nodes[i].h > 0 && 0 <= e && e <= m0.nodes[i].len
    ensures 0 <= m0.nodes[i].ch[e] && m0.nodes[i].ch[e] < m0.nodes.len() && m0.child_ok(i, e)
    ensures m1.nodes[m0.nodes[i].ch[e]].sz == m0.nodes[m0.nodes[i].ch[e]].sz + if m0.anc(
        m0.nodes[i].ch[e],
        o,
        m0.nodes[m0.nodes[i].ch[e]].h,
    ) {
        1
    } else {
        0
    }
    ensures m0.anc(m0.nodes[i].ch[e], o, m0.nodes[m0.nodes[i].ch[e]].h) ==> e == m0.nodes[i].len && m0.anc(
        i,
        o,
        m0.nodes[i].h,
    )
    ensures m0.anc(i, o, m0.nodes[i].h) && i != o ==> m0.anc(
        m0.nodes[i].ch[m0.nodes[i].len],
        o,
        m0.nodes[m0.nodes[i].ch[m0.nodes[i].len]].h,
    )
{
    m0.wf_at(i);
    m0.inner_at(i);
    m0.child_at(i, e);
    let c = m0.nodes[i].ch[e];
    chain_old::<K, V>(m0, m1, o, ns, x, c);
    m0.wf_at(c);
    let h0 = m0.nodes[0].h;
    assert m0.child_link(i, e) by {};
    assert m0.nodes[c].h == m0.nodes[i].h - 1 && m0.nodes[i].h <= h0 by {};
    if m0.anc(c, o, m0.nodes[c].h) {
        border_anc::<K, V>(m0, rbn, d, c, m0.nodes[c].h);
        let kc = h0 - m0.nodes[c].h;
        assert kc > 0 by {};
        border_par::<K, V>(m0, rbn, kc);
        assert m0.nodes[c].par == i && m0.nodes[c].pidx == e by {};
        m0.anc_par(c, o, m0.nodes[c].h);
        assert m0.nodes[i].h == m0.nodes[c].h + 1 by {};
    }
    if m0.anc(i, o, m0.nodes[i].h) && i != o {
        m0.below_child(i, o, m0.nodes[i].h);
        let cb = m0.chain_below(i, o, m0.nodes[i].h);
        m0.wf_at(cb);
        assert m0.up_ok(cb) by {};
        border_anc::<K, V>(m0, rbn, d, i, m0.nodes[i].h);
        assert m0.anc(cb, o, m0.nodes[i].h - 1) by {};
        m0.wf_at(i);
        assert m0.nodes[cb].h == m0.nodes[i].h - 1 by {};
        border_anc::<K, V>(m0, rbn, d, cb, m0.nodes[i].h - 1);
        border_par::<K, V>(m0, rbn, h0 - m0.nodes[cb].h);
        assert m0.nodes[cb].pidx == m0.nodes[i].len && m0.nodes[i].ch[m0.nodes[i].len] == cb by {};
    }
}

lemma chain_kid_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
    e: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    requires 0 <= i && i < m0.nodes.len() && i != o && m0.nodes[i].h > 0 && 0 <= e && e <= m0.nodes[i].len
    ensures m1.nodes[i].len == m0.nodes[i].len && m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1
    ensures m1.nodes[i].keys.len() == m1.nodes[i].len && m1.child_ok(i, e)
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    m0.wf_at(i);
    m0.inner_at(i);
    m0.child_at(i, e);
    chain_kid_size::<K, V>(m0, m1, o, ns, x, rbn, d, i, e);
    chain_old::<K, V>(m0, m1, o, ns, x, i);
    let c = m0.nodes[i].ch[e];
    chain_old::<K, V>(m0, m1, o, ns, x, c);
    assert m0.child_link(i, e) && m0.child_range(i, e) && m0.child_step(i, e) by {};
    assert m1.nodes[i].ch == m0.nodes[i].ch && m1.nodes[i].edge == m0.nodes[i].edge && m1.nodes[i].keys == m0.nodes[i].keys by {};
    assert m1.child_link(i, e) by {};
    let gi: int = if m0.anc(i, o, m0.nodes[i].h) {
        1
    } else {
        0
    };
    let gc: int = if m0.anc(c, o, m0.nodes[c].h) {
        1
    } else {
        0
    };
    assert m1.nodes[i].sz == m0.nodes[i].sz + gi && m1.nodes[c].sz == m0.nodes[c].sz + gc && gc <= gi by {};
    assert e < m0.nodes[i].len || gc == gi by {};
    m0.range_after(m1, i, e, 0, gi, 0, gc);
    if e < m0.nodes[i].len {
        let dn = m0.nodes[i].ch[e + 1];
        chain_old::<K, V>(m0, m1, o, ns, x, dn);
        let s0 = m0.nodes[c].off + m0.nodes[c].sz;
        assert gc == 0 && s0 < m0.gk.len() by {};
        push_at::<(K, V)>(m0.gk, x, s0);
        m0.step_after(m1, i, e, 0, gi, 0, 0);
    }
    assert m1.child_step(i, e) by {};
}

lemma chain_step_o<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    e: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= e && e <= m0.nodes[o].len
    ensures m1.nodes[o].len == m0.nodes[o].len + 1 && m1.nodes[o].ch.len() == m1.nodes[o].len + 1 && m1.nodes[o].keys.len() == m1.nodes[o].len
    ensures m1.child_step(o, e)
{
    let n = m0.nodes.len();
    let l = m0.nodes[o].len;
    let p = m0.gk.len();
    chain_lens::<K, V>(m0, m1, o, ns, x);
    m0.wf_at(o);
    m0.inner_at(o);
    chain_old::<K, V>(m0, m1, o, ns, x, o);
    assert m0.anc(o, o, m0.nodes[o].h) && m1.nodes[o].sz == m0.nodes[o].sz + 1 && m1.nodes[o].off == m0.nodes[o].off by {};
    assert m0.nodes[o].off + m0.nodes[o].sz == p by {};
    m0.child_at(o, e);
    let c = m0.nodes[o].ch[e];
    chain_old::<K, V>(m0, m1, o, ns, x, c);
    push_at::<int>(m0.nodes[o].ch, n, e);
    assert m1.nodes[o].ch[e] == c by {};
    m0.wf_at(c);
    assert m0.child_link(o, e) && m0.child_range(o, e) && m0.nodes[c].h == m0.nodes[o].h - 1 by {};
    if m0.anc(c, o, m0.nodes[c].h) {
        border_anc::<K, V>(m0, rbn, d, c, m0.nodes[c].h);
    }
    assert m1.nodes[c].sz == m0.nodes[c].sz by {};
    if e < l {
        m0.child_at(o, e + 1);
        let dn = m0.nodes[o].ch[e + 1];
        chain_old::<K, V>(m0, m1, o, ns, x, dn);
        assert m0.child_next(o, e) by {};
        let s0 = m0.nodes[c].off + m0.nodes[c].sz;
        push_at::<(K, V)>(m0.gk, x, s0);
        push_at::<int>(m0.nodes[o].ch, n, e + 1);
        push_at::<(K, V)>(m0.nodes[o].keys, x, e);
        assert m1.nodes[o].ch[e + 1] == dn && m1.nodes[o].keys[e] == m0.nodes[o].keys[e] && m1.gk[s0] == m0.gk[s0] by {};
        assert m1.nodes[c].off + m1.nodes[c].sz == s0 && m1.nodes[dn].off == s0 + 1 by {};
        assert 0 <= s0 && s0 < m1.nodes[o].off + m1.nodes[o].sz && s0 < m1.gk.len() && m1.gk[s0] == m1.nodes[o].keys[e] by {};
        m1.next_at(o, e, c, dn, s0);
    } else {
        chain_new::<K, V>(m0, m1, o, ns, x, 0, n);
        push_last::<int>(m0.nodes[o].ch, n);
        push_last::<(K, V)>(m0.nodes[o].keys, x);
        push_last::<(K, V)>(m0.gk, x);
        assert m0.nodes[c].off + m0.nodes[c].sz == p by {};
        assert m1.nodes[o].ch[l + 1] == n && m1.nodes[n].off == p + 1 && m1.nodes[o].keys[l] == x && m1.gk[p] == x by {};
        assert m1.nodes[c].off + m1.nodes[c].sz == p && m1.nodes[o].ch[e + 1] == n by {};
        assert 0 <= p && p < m1.nodes[o].off + m1.nodes[o].sz && p < m1.gk.len() && m1.gk[p] == m1.nodes[o].keys[e] by {};
        m1.next_at(o, e, c, n, p);
    }
    assert m1.child_step(o, e) by {};
}

lemma chain_kid_o<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    e: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= e && e <= m0.nodes[o].len
    ensures m1.nodes[o].len == m0.nodes[o].len + 1 && m1.nodes[o].ch.len() == m1.nodes[o].len + 1 && m1.nodes[o].edge.len() == m1.nodes[o].len + 1
    ensures m1.nodes[o].keys.len() == m1.nodes[o].len && m1.child_ok(o, e)
{
    let n = m0.nodes.len();
    let p = m0.gk.len();
    chain_lens::<K, V>(m0, m1, o, ns, x);
    m0.wf_at(o);
    m0.inner_at(o);
    chain_old::<K, V>(m0, m1, o, ns, x, o);
    assert m0.anc(o, o, m0.nodes[o].h) && m1.nodes[o].sz == m0.nodes[o].sz + 1 && m1.nodes[o].off == m0.nodes[o].off by {};
    assert m0.nodes[o].off + m0.nodes[o].sz == p by {};
    m0.child_at(o, e);
    let c = m0.nodes[o].ch[e];
    chain_old::<K, V>(m0, m1, o, ns, x, c);
    push_at::<int>(m0.nodes[o].ch, n, e);
    push_at::<usize>(m0.nodes[o].edge, ebits::<K, V>(ns[0], ns.len() == 1), e);
    assert m0.child_link(o, e) && m0.child_range(o, e) by {};
    assert m1.nodes[o].ch[e] == c && m1.nodes[o].edge[e] == m0.nodes[o].edge[e] by {};
    m0.wf_at(c);
    assert m0.nodes[c].h == m0.nodes[o].h - 1 by {};
    if m0.anc(c, o, m0.nodes[c].h) {
        border_anc::<K, V>(m0, rbn, d, c, m0.nodes[c].h);
    }
    assert m1.nodes[c].sz == m0.nodes[c].sz by {};
    assert m1.child_link(o, e) by {};
    assert m1.child_range(o, e) by {};
    chain_step_o::<K, V>(m0, m1, o, ns, x, rbn, d, e);
    assert m1.child_step(o, e) by {};
}

lemma chain_kid_top<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    ensures m1.nodes[o].len == m0.nodes[o].len + 1 && m1.nodes[o].ch.len() == m1.nodes[o].len + 1 && m1.nodes[o].edge.len() == m1.nodes[o].len + 1
    ensures m1.nodes[o].keys.len() == m1.nodes[o].len && m1.child_ok(o, m0.nodes[o].len + 1)
{
    let e = m0.nodes[o].len + 1;
    let n = m0.nodes.len();
    let p = m0.gk.len();
    chain_lens::<K, V>(m0, m1, o, ns, x);
    m0.wf_at(o);
    m0.inner_at(o);
    chain_old::<K, V>(m0, m1, o, ns, x, o);
    assert m0.anc(o, o, m0.nodes[o].h) && m1.nodes[o].sz == m0.nodes[o].sz + 1 && m1.nodes[o].off == m0.nodes[o].off by {};
    assert m0.nodes[o].off + m0.nodes[o].sz == p by {};
    chain_new::<K, V>(m0, m1, o, ns, x, 0, n);
    push_last::<int>(m0.nodes[o].ch, n);
    push_last::<usize>(m0.nodes[o].edge, ebits::<K, V>(ns[0], ns.len() == 1));
    block_at::<K, V>(ns, 0);
    ebits_of::<K, V>(ns[0], ns.len() == 1);
    assert m1.nodes[o].ch[e] == n && m1.nodes[o].edge[e] == ebits::<K, V>(ns[0], ns.len() == 1) by {};
    assert m1.child_link(o, e) by {};
    assert m1.child_range(o, e) by {};
    assert m1.child_step(o, e) by {};
}

lemma chain_leaf_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    requires 0 <= i && i < m0.nodes.len() && m0.nodes[i].h == 0
    ensures m1.leaf_ok(i)
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, i);
    m0.wf_at(i);
    assert i != o && !m0.anc(i, o, m0.nodes[i].h) by {};
    assert m1.nodes[i].sz == m0.nodes[i].sz && m1.nodes[i].off == m0.nodes[i].off && m1.nodes[i].len == m0.nodes[i].len && m1.nodes[i].keys == m0.nodes[i].keys by {};
    m0.leaf_push(m1, i, i, x);
}

lemma chain_up_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= i && i < m0.nodes.len()
    ensures m1.up_ok(i)
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, i);
    m0.wf_at(i);
    assert m0.up_ok(i) by {};
    if i == 0 {
        assert m1.nodes[0].par == -1 by {};
    } else {
        let q = m0.nodes[i].par;
        let e = m0.nodes[i].pidx;
        chain_old::<K, V>(m0, m1, o, ns, x, q);
        if q == o {
            push_at::<int>(m0.nodes[o].ch, m0.nodes.len(), e);
        }
        assert m1.nodes[q].ch[e] == i && m1.nodes[q].ch.len() >= m0.nodes[q].ch.len() && m1.nodes[q].h == m1.nodes[i].h + 1 by {};
        m1.parent_at(i, q, e);
    }
}

lemma chain_edges_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    requires 0 <= i && i < m0.nodes.len() && m0.nodes[i].h > 0 && 0 <= k && k <= m0.nodes[i].len + 1 + if i == o {
        1
    } else {
        0
    }
    ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
    ensures m1.nodes[i].len == m0.nodes[i].len + if i == o {
        1
    } else {
        0
    } && forall e in 0..k { m1.child_ok(i, e) }
    decreases k
{
    m0.wf_at(i);
    assert 0 <= m0.nodes[i].len by {};
    if i == o {
        chain_kid_top::<K, V>(m0, m1, o, ns, x, rbn, d);
    } else {
        chain_kid_old::<K, V>(m0, m1, o, ns, x, rbn, d, i, 0);
    }
    if k > 0 {
        chain_edges_old::<K, V>(m0, m1, o, ns, x, rbn, d, i, k - 1);
        if i != o {
            chain_kid_old::<K, V>(m0, m1, o, ns, x, rbn, d, i, k - 1);
        } else if k - 1 <= m0.nodes[o].len {
            chain_kid_o::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        }
    }
}

lemma chain_ok_old<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= i && i < m0.nodes.len()
    ensures m1.model_ok(i)
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, i);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    chain_up_old::<K, V>(m0, m1, o, ns, x, rbn, d, i);
    m0.wf_at(i);
    assert m1.nodes[i].sz <= m0.nodes[i].sz + 1 && m1.nodes[i].sz >= m0.nodes[i].sz by {};
    assert 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len() by {};
    if m0.nodes[i].h == 0 {
        chain_leaf_old::<K, V>(m0, m1, o, ns, x, rbn, d, i);
        m1.model_intro_leaf(i);
    } else {
        chain_edges_old::<K, V>(m0, m1, o, ns, x, rbn, d, i, m1.nodes[i].len + 1);
        m1.inner_intro(i);
        m1.model_intro_inner(i);
    }
}

lemma chain_all<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= k && k <= m0.nodes.len() + ns.len()
    ensures m1.nodes.len() == m0.nodes.len() + ns.len() && forall i in 0..k { m1.model_ok(i) }
    decreases k
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    if k > 0 {
        chain_all::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        if k - 1 < m0.nodes.len() {
            chain_ok_old::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        } else {
            chain_ok_new::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1 - m0.nodes.len());
        }
    }
}

lemma chain_model<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && m0.nodes[0].off == 0
    ensures m1.model_wf() && m1.nodes[0].off == 0 && m1.nodes[0].sz == m0.nodes[0].sz + 1 && m1.gk == m0.gk.push(x) && m1.nodes.len() == m0.nodes.len() + ns.len()
{
    chain_all::<K, V>(m0, m1, o, ns, x, rbn, d, m0.nodes.len() + ns.len());
    assert forall i in 0..m1.nodes.len() { trigger(m1.model_ok(i)) } by {};
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    m0.root_anc(o);
    m0.wf_at(o);
    m0.anc_deep(0, o, m0.nodes[0].h - m0.nodes[o].h, m0.nodes[0].h);
}

lemma chain_bd_at<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= k && k <= m0.nodes[0].h
    ensures bd_at::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), k)
{
    let n = m0.nodes.len();
    let h = ns.len();
    let t = n + k - d - 1;
    let r1 = chain_rbn(rbn, d, n, h);
    chain_lens::<K, V>(m0, m1, o, ns, x);
    border_out::<K, V>(m0, rbn);
    chain_rbn_at(rbn, d, n, h, k, t);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    if k <= d {
        assert bd_at::<K, V>(m0, rbn, k) && r1[k] == rbn[k] by {};
        chain_old::<K, V>(m0, m1, o, ns, x, rbn[k]);
    } else {
        chain_new::<K, V>(m0, m1, o, ns, x, k - d - 1, t);
        assert r1[k] == t && m1.nodes[t].h == m1.nodes[0].h - k by {};
    }
}

lemma chain_bd_next<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= k && k < m0.nodes[0].h
    ensures bd_next::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), k)
{
    let n = m0.nodes.len();
    let h = ns.len();
    let r1 = chain_rbn(rbn, d, n, h);
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    border_out::<K, V>(m0, rbn);
    chain_rbn_at(rbn, d, n, h, k, n + k - d - 1);
    chain_rbn_at(rbn, d, n, h, k + 1, n + k - d);
    if k < d {
        let y = rbn[k];
        assert bd_at::<K, V>(m0, rbn, k) && bd_at::<K, V>(m0, rbn, d) && bd_next::<K, V>(m0, rbn, k) by {};
        assert y != o && r1[k] == y && r1[k + 1] == rbn[k + 1] by {};
        chain_old::<K, V>(m0, m1, o, ns, x, y);
    } else if k == d {
        m0.wf_at(o);
        m0.inner_at(o);
        chain_old::<K, V>(m0, m1, o, ns, x, o);
        push_last::<int>(m0.nodes[o].ch, n);
        assert r1[k] == o && r1[k + 1] == n && m1.nodes[o].ch[m1.nodes[o].len] == n by {};
    } else {
        let t = n + k - d - 1;
        chain_new::<K, V>(m0, m1, o, ns, x, k - d - 1, t);
        assert k - d - 1 + 1 < h by {};
        assert r1[k] == t by {};
        assert r1[k + 1] == t + 1 by {};
        assert m1.nodes[t].len == 0 by {};
        assert m1.nodes[t].ch[0] == t + 1 by {};
    }
}

lemma chain_bd_full<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= i && i < m0.nodes.len() + ns.len()
    ensures bd_full::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), i)
{
    let n = m0.nodes.len();
    let h = ns.len();
    let r1 = chain_rbn(rbn, d, n, h);
    chain_lens::<K, V>(m0, m1, o, ns, x);
    border_out::<K, V>(m0, rbn);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    if i >= n {
        let j = i - n;
        chain_new::<K, V>(m0, m1, o, ns, x, j, i);
        let lv = d + 1 + j;
        chain_rbn_at(rbn, d, n, h, lv, i);
        assert m1.nodes[0].h - m1.nodes[i].h == lv && r1[lv] == i by {};
    } else {
        chain_old::<K, V>(m0, m1, o, ns, x, i);
        assert bd_full::<K, V>(m0, rbn, i) by {};
        let lv = m0.nodes[0].h - m0.nodes[i].h;
        chain_rbn_at(rbn, d, n, h, lv, n + lv - d - 1);
        assert m1.nodes[0].h - m1.nodes[i].h == lv by {};
        if i == rbn[lv] && lv > d {
            full_at::<K, V>(m0, rbn, d, lv);
        }
        if i != o {
            assert m1.nodes[i].len == m0.nodes[i].len by {};
        } else {
            assert bd_at::<K, V>(m0, rbn, d) && lv == d && r1[d] == o by {};
        }
    }
}

lemma chain_bds<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= k && k <= m0.nodes[0].h + 1
    ensures forall q in 0..k { bd_at::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), q) }
    ensures forall q in 0..k {
        q >= m0.nodes[0].h || bd_next::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), q)
    }
    decreases k
{
    if k > 0 {
        chain_bds::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        chain_bd_at::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        if k - 1 < m0.nodes[0].h {
            chain_bd_next::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        }
    }
}

lemma chain_bd_fulls<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    k: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= k && k <= m0.nodes.len() + ns.len()
    ensures forall i in 0..k { bd_full::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()), i) }
    decreases k
{
    if k > 0 {
        chain_bd_fulls::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
        chain_bd_full::<K, V>(m0, m1, o, ns, x, rbn, d, k - 1);
    }
}

lemma chain_border<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns)
    ensures border_ok::<K, V>(m1, chain_rbn(rbn, d, m0.nodes.len(), ns.len()))
{
    let n = m0.nodes.len();
    let h = ns.len();
    let r1 = chain_rbn(rbn, d, n, h);
    chain_lens::<K, V>(m0, m1, o, ns, x);
    border_out::<K, V>(m0, rbn);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    chain_rbn_at(rbn, d, n, h, 0, n - d - 1);
    assert r1.len() == m1.nodes[0].h + 1 && r1[0] == 0 by {};
    chain_bds::<K, V>(m0, m1, o, ns, x, rbn, d, m0.nodes[0].h + 1);
    chain_bd_fulls::<K, V>(m0, m1, o, ns, x, rbn, d, n + h);
    border_in::<K, V>(m1, r1);
}

lemma blocks_in<K, V>(ns: Seq<*mut Leaf<K, V>>)
    requires forall j in 0..ns.len() { (ns[j] as usize & 1) == 0 && ns[j] != null }
    ensures blocks_ok::<K, V>(ns)
{}

lemma chain_intro<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, o: int, ns: Seq<*mut Leaf<K, V>>, x: (K, V))
    requires 0 <= o && o < m0.nodes.len() && ns.len() >= 1 && m0.nodes[o].h == ns.len()
    requires m1.nodes == nodes_chain::<K, V>(m0, o, ns, x, m0.nodes.len() + ns.len()) && m1.gk == m0.gk.push(x)
    ensures chain_rel::<K, V>(m0, m1, o, ns, x)
{}

lemma chain_body_old<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    i: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len() && i != o
    requires mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i)
    ensures mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(m1, i)
    ensures m1.nodes[i].ptr == m0.nodes[i].ptr && m1.nodes[i].h == m0.nodes[i].h
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, i);
    m0.wf_at(i);
    assert m0.up_ok(i) by {};
    if m0.nodes[i].par >= 0 {
        chain_old::<K, V>(m0, m1, o, ns, x, m0.nodes[i].par);
    }
}

lemma chain_body_o<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && m0.model_wf() && m0.nodes[o].len < CAPACITY as int
    requires raw_len(m0.nodes[o].ptr) as int == m0.nodes[o].len + 1 && node_kvs::<K, V>(m0.nodes[o].ptr) == m0.nodes[o].keys.push(
        x,
    )
    requires bits_of::<K, V>(slot_edges::<K, V>(m0.nodes[o].ptr), m0.nodes[o].len + 2) == m0.nodes[o].edge.push(
        ebits::<K, V>(ns[0], ns.len() == 1),
    )
    requires raw_parent(m0.nodes[o].ptr) == m0.mparent(m0.nodes[o].par) && raw_pidx(m0.nodes[o].ptr) as int == m0.nodes[o].pidx
    ensures mem_body::<K, V, A>(m1, o) && mem_link::<K, V>(m1, o)
    ensures m1.nodes[o].ptr == m0.nodes[o].ptr && m1.nodes[o].h == m0.nodes[o].h
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_old::<K, V>(m0, m1, o, ns, x, o);
    m0.wf_at(o);
    m0.inner_at(o);
    assert m0.up_ok(o) by {};
    if m0.nodes[o].par >= 0 {
        chain_old::<K, V>(m0, m1, o, ns, x, m0.nodes[o].par);
    }
    assert m1.nodes[o].len == m0.nodes[o].len + 1 && m1.nodes[o].keys == m0.nodes[o].keys.push(x) by {};
    assert m1.nodes[o].edge == m0.nodes[o].edge.push(ebits::<K, V>(ns[0], ns.len() == 1)) && m1.nodes[o].edge.len() == m0.nodes[o].len + 2 by {};
    body_of::<K, V, A>(m1, o);
}

lemma chain_body_new<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    s: Seq<*mut Leaf<K, V>>,
    hn: int,
    op: *mut Leaf<K, V>,
    t: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && 0 <= t && t < ns.len() && s.len() == hn && ns.len() == hn && ns == tops(
        s,
        hn,
    )
    requires m0.nodes[o].ptr == op && spine_at::<K, V, A>(s, hn, t, op, m0.nodes[o].len, m0.nodes.len())
    ensures mem_body::<K, V, A>(m1, m0.nodes.len() + t) && mem_link::<K, V>(m1, m0.nodes.len() + t)
    ensures m1.nodes[m0.nodes.len() + t].ptr == s[hn - 1 - t] && m1.nodes[m0.nodes.len() + t].h == hn - 1 - t
    ensures raw_gi(s[hn - 1 - t]) == m0.nodes.len() + t
{
    let h = hn;
    let n = m0.nodes.len();
    let i = n + t;
    tops_get::<*mut Leaf<K, V>>(s, h, t, h - 1 - t);
    chain_lens::<K, V>(m0, m1, o, ns, x);
    chain_new::<K, V>(m0, m1, o, ns, x, t, i);
    chain_old::<K, V>(m0, m1, o, ns, x, o);
    let b = s[h - 1 - t];
    let par = if t == 0 {
        m0.nodes[o].ptr
    } else {
        s[h - t]
    };
    let pidx = if t == 0 {
        m0.nodes[o].len + 1
    } else {
        0
    };
    let es = if t + 1 == h {
        Seq::<usize>::empty()
    } else {
        Seq::<usize>::empty().push(ebits::<K, V>(s[h - 2 - t], t + 2 == h))
    };
    assert chain_node::<K, V, A>(b, spare_h(h - 1 - t), par, pidx, i, es) by {};
    chain_node_out::<K, V, A>(b, spare_h(h - 1 - t), par, pidx, i, es);
    assert m1.nodes[i].ptr == b && m1.nodes[i].h == h - 1 - t by {};
    if t + 1 < h {
        tops_get::<*mut Leaf<K, V>>(s, h, t + 1, h - 2 - t);
        assert t + 1 == ns.len() - 1 == (t + 2 == h) by {};
        assert m1.nodes[i].edge == Seq::<usize>::empty().push(ebits::<K, V>(ns[t + 1], t + 1 == ns.len() - 1)) by {};
    }
    assert m1.nodes[i].edge == es by {};
    if t == 0 {
        assert m1.nodes[i].par == o && m1.mparent(o) == m0.nodes[o].ptr by {};
    } else {
        chain_new::<K, V>(m0, m1, o, ns, x, t - 1, i - 1);
        tops_get::<*mut Leaf<K, V>>(s, h, t - 1, h - t);
        assert m1.nodes[i].par == i - 1 && m1.nodes[i - 1].ptr == s[h - t] by {};
    }
    assert m1.mparent(m1.nodes[i].par) == par && m1.nodes[i].pidx == pidx by {};
    kvs_def::<K, V>(b);
    pairs_nil::<K, V>(slot_keys::<K, V>(b).take(0), slot_vals::<K, V>(b).take(0));
    assert node_kvs::<K, V>(b) == m1.nodes[i].keys && m1.nodes[i].len == 0 by {};
    body_of::<K, V, A>(m1, i);
}

lemma height_same<K, V, A: Allocator>(a: int, b: int)
    requires a == 0 == (b == 0)
    ensures height_bytes::<K, V, A>(a) == height_bytes::<K, V, A>(b)
{}

lemma chain_held<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    s: Seq<*mut Leaf<K, V>>,
    hn: int,
    op: *mut Leaf<K, V>,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && m0.model_wf() && m0.nodes[o].len < CAPACITY as int && s.len() == hn && ns.len() == hn && ns == tops(
        s,
        hn,
    ) && m0.nodes[o].ptr == op
    requires forall i in 0..m0.nodes.len() { mem_held::<K, V, A>(m0, i) }
    requires forall i in 0..m0.nodes.len() { i == o || mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i) }
    requires raw_len(op) as int == m0.nodes[o].len + 1 && node_kvs::<K, V>(op) == m0.nodes[o].keys.push(x)
    requires bits_of::<K, V>(slot_edges::<K, V>(op), m0.nodes[o].len + 2) == m0.nodes[o].edge.push(
        ebits::<K, V>(s[hn - 1], hn == 1),
    )
    requires raw_parent(op) == m0.mparent(m0.nodes[o].par) && raw_pidx(op) as int == m0.nodes[o].pidx
    requires forall t in 0..hn { spine_at::<K, V, A>(s, hn, t, op, m0.nodes[o].len, m0.nodes.len()) }
    requires forall j in 0..hn { nheld::<K, V, A>(s[j], spare_h(j)) }
    ensures forall i in 0..m1.nodes.len() { held_m::<K, V, A>(m1, i) }
{
    chain_lens::<K, V>(m0, m1, o, ns, x);
    tops_at::<*mut Leaf<K, V>>(s, hn);
    assert ns[0] == s[hn - 1] && ns.len() == 1 == (hn == 1) by {};
    let n = m0.nodes.len();
    let n1 = m1.nodes.len();
    let h = hn;
    let mut i: int = 0;
    while i < n1
        invariant 0 <= i && i <= n1 && forall r in 0..i {
            mem_held::<K, V, A>(m1, r) && mem_body::<K, V, A>(m1, r) && mem_link::<K, V>(m1, r)
        }
        decreases n1 - i
    {
        if i < n {
            if i == o {
                chain_body_o::<K, V, A>(m0, m1, o, ns, x);
            } else {
                chain_body_old::<K, V, A>(m0, m1, o, ns, x, i);
            }
            assert mem_held::<K, V, A>(m0, i) by {};
        } else {
            chain_body_new::<K, V, A>(m0, m1, o, ns, x, s, hn, op, i - n);
            height_same::<K, V, A>(spare_h(h - 1 - (i - n)), h - 1 - (i - n));
            assert nheld::<K, V, A>(s[h - 1 - (i - n)], spare_h(h - 1 - (i - n))) by {};
        }
        assert mem_held::<K, V, A>(m1, i) by {};
        i += 1;
    }
    assert forall r in 0..m1.nodes.len() { mem_held::<K, V, A>(m1, r) && mem_body::<K, V, A>(m1, r) } by {};
    assert forall r in 0..m1.nodes.len() { mem_link::<K, V>(m1, r) } by {};
    work_map::<K, V, A>(m1);
}

pub(module) fn chain_w<K, V, A: Allocator>(
    s: Bs<K, V>,
    a: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    o: *mut Leaf<K, V>,
    d: usize,
    h: usize,
    key: K,
    value: V,
) (Bs<K, V>, *mut Leaf<K, V>)
    requires s.m.model_wf() && s.m.nodes[0].off == 0 && s.m.nodes[0].sz == s.m.gk.len() && forall i in 0..s.m.nodes.len() {
        held_m::<K, V, A>(&s.m, i)
    }
    requires border_ok::<K, V>(&s.m, s.rbn) && d as int < s.m.nodes[0].h && h as int == s.m.nodes[0].h - d as int && h <= SPARES
    requires o == s.m.nodes[s.rbn[d as int]].ptr && s.m.nodes[s.rbn[d as int]].len < CAPACITY as int && full_below::<
        K,
        V
    >(&s.m, s.rbn, d as int)
    requires sp.s.len() == h as int && forall j in 0..h as int { (*a)[j as usize] == sp.s[j] } && s.m.spares_ok(sp.s, 0)
    requires forall j in 0..h as int { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    ensures |r| r.0.m.model_wf()
    ensures |r| r.0.m.nodes[0].off == 0 && r.0.m.nodes[0].sz == s.m.nodes[0].sz + 1
    ensures |r| r.0.m.gk == s.m.gk.push((key, value))
    ensures |r| forall i in 0..r.0.m.nodes.len() { held_m::<K, V, A>(&r.0.m, i) }
    ensures |r| border_ok::<K, V>(&r.0.m, r.0.rbn) && r.0.m.nodes[0].h == s.m.nodes[0].h && r.0.m.nodes[0].ptr == s.m.nodes[0].ptr && r.0.m.nodes[0].par == s.m.nodes[0].par
    ensures |r| r.0.m.nodes[0].len == if s.rbn[d as int] == 0 {
        s.m.nodes[0].len + 1
    } else {
        s.m.nodes[0].len
    }
    ensures |r| 0 <= r.0.rbn[r.0.m.nodes[0].h] && r.0.rbn[r.0.m.nodes[0].h] < r.0.m.nodes.len() && r.1 == r.0.m.nodes[r.0.rbn[r.0.m.nodes[0].h]].ptr
    panics if false
{
    ghost let m0 = s.m;
    ghost let kv = Seq::<(K, V)>::empty().push((key, value));
    border_out::<K, V>(&m0, s.rbn);
    ghost let g = s.rbn[d as int];
    assert bd_at::<K, V>(&m0, s.rbn, d as int) && 0 <= g && g < m0.nodes.len() && m0.nodes[g].h == h as int by {};
    m0.wf_at(g);
    m0.inner_at(g);
    border_end::<K, V>(&m0, s.rbn);
    let mut gg = Gi {};
    ghost gg.i = g;
    chain_mem::<K, V, A>(s, a, sp, o, gg, h, key, value);
    ghost let hh = h as int;
    ghost let ns = tops(sp.s, hh);
    tops_at::<*mut Leaf<K, V>>(sp.s, hh);
    ghost let n = m0.nodes.len();
    ghost let mut m1 = m0;
    ghost m1.nodes = nodes_chain::<K, V>(&m0, g, ns, kv[0], n + hh);
    ghost m1.gk = m0.gk.push(kv[0]);
    chain_intro::<K, V>(&m0, &m1, g, ns, kv[0]);
    assert forall j in 0..hh { spare_k::<K, V, A>(sp.s, hh - 1 - j) } by {};
    assert forall j in 0..hh { (ns[j] as usize & 1) == 0 && ns[j] != null } by {};
    blocks_in::<K, V>(ns);
    assert chain_at::<K, V>(&m0, s.rbn, g, d as int, ns) by {};
    chain_model::<K, V>(&m0, &m1, g, ns, kv[0], s.rbn, d as int);
    chain_border::<K, V>(&m0, &m1, g, ns, kv[0], s.rbn, d as int);
    chain_old::<K, V>(&m0, &m1, g, ns, kv[0], 0);
    m0.apart_out(sp.s, 0);
    m0.spares_distinct(sp.s);
    chain_held::<K, V, A>(&m0, &m1, g, ns, kv[0], sp.s, hh, o);
    ghost let r1 = chain_rbn(s.rbn, d as int, n, hh);
    chain_rbn_at(s.rbn, d as int, n, hh, m0.nodes[0].h, n + hh - 1);
    chain_new::<K, V>(&m0, &m1, g, ns, kv[0], hh - 1, n + hh - 1);
    assert ns[hh - 1] == sp.s[0] && (*a)[0] == sp.s[0] by {};
    let mut r = s;
    ghost r.m = m1;
    ghost r.rbn = r1;
    return (r, (*a)[0]);
}

pub(module) fn grow_w<K, V, A: Allocator>(
    s: Bs<K, V>,
    a: &mut [*mut Leaf<K, V>; SPARES],
    sp: Spares<K, V>,
    root: *mut Leaf<K, V>,
    rb: usize,
    h: usize,
    key: K,
    value: V,
) (Bs<K, V>, *mut Leaf<K, V>, *mut Leaf<K, V>)
    requires s.m.model_wf() && s.m.nodes[0].off == 0 && s.m.nodes[0].sz == s.m.gk.len() && forall i in 0..s.m.nodes.len() {
        held_m::<K, V, A>(&s.m, i)
    }
    requires border_ok::<K, V>(&s.m, s.rbn) && s.m.nodes[0].ptr == root && node_at::<K, V>(rb) == root && rb != 0 && (rb & 1) == 1 == (s.m.nodes[0].h == 0)
    requires s.m.nodes[0].len == CAPACITY as int && full_below::<K, V>(&s.m, s.rbn, 0) && h as int == s.m.nodes[0].h + 1 && h < SPARES
    requires sp.s.len() == h as int + 1 && forall j in 0..h as int + 1 { (*a)[j as usize] == sp.s[j] } && s.m.spares_ok(
        sp.s,
        0,
    )
    requires forall j in 0..h as int + 1 { spare_k::<K, V, A>(sp.s, j) && nheld::<K, V, A>(sp.s[j], spare_h(j)) }
    ensures |r| r.0.m.model_wf()
    ensures |r| r.0.m.nodes[0].off == 0 && r.0.m.nodes[0].sz == s.m.nodes[0].sz + 1
    ensures |r| r.0.m.gk == s.m.gk.push((key, value))
    ensures |r| forall i in 0..r.0.m.nodes.len() { held_m::<K, V, A>(&r.0.m, i) }
    ensures |r| border_ok::<K, V>(&r.0.m, r.0.rbn) && r.0.m.nodes[0].h == h as int && r.0.m.nodes[0].ptr == r.2 && r.0.m.nodes[0].par == -1
    ensures |r| r.0.m.nodes[0].len == 1
    ensures |r| 0 <= r.0.rbn[r.0.m.nodes[0].h] && r.0.rbn[r.0.m.nodes[0].h] < r.0.m.nodes.len() && r.1 == r.0.m.nodes[r.0.rbn[r.0.m.nodes[0].h]].ptr
    ensures |r| (r.2 as usize & 1) == 0 && r.2 != null
    panics if false
{
    border_out::<K, V>(&s.m, s.rbn);
    let rp = (*a)[h];
    assert rp == sp.s[h as int] && spare_h(h as int) == 1 by {};
    s.m.apart_out(sp.s, 0);
    assert spare_k::<K, V, A>(sp.s, h as int) && nheld::<K, V, A>(rp, 1) by {};
    let s1 = bump_at::<K, V, A>(s, root, rb, rp);
    spares_bump::<K, V>(&s.m, sp.s, h as int, &s1.m, rb);
    let mut sp1 = Spares::<K, V> {};
    ghost sp1.s = sp.s.take(h as int);
    border_out::<K, V>(&s1.m, s1.rbn);

    assert forall j in 0..h as int {
        sp1.s[j] == sp.s[j] && spare_k::<K, V, A>(sp1.s, j) && nheld::<K, V, A>(sp1.s[j], spare_h(j))
    } by {};
    s1.m.apart_out(sp1.s, 0);
    let (r, tail) = chain_w::<K, V, A>(s1, a, sp1, rp, 0, h, key, value);
    return (r, tail, rp);
}

lemma chain_ok_new<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    o: int,
    ns: Seq<*mut Leaf<K, V>>,
    x: (K, V),
    rbn: Seq<int>,
    d: int,
    j: int,
)
    requires chain_rel::<K, V>(m0, m1, o, ns, x) && chain_at::<K, V>(m0, rbn, o, d, ns) && 0 <= j && j < ns.len()
    ensures m1.model_ok(m0.nodes.len() + j)
{
    let n = m0.nodes.len();
    let h = ns.len();
    chain_up_new::<K, V>(m0, m1, o, ns, x, j);
    chain_new::<K, V>(m0, m1, o, ns, x, j, n + j);
    chain_old::<K, V>(m0, m1, o, ns, x, 0);
    assert m1.nodes[0].h == m0.nodes[0].h && h <= m0.nodes[0].h by {};
    if j + 1 == h {
        m1.model_intro_leaf(n + j);
    } else {
        block_at::<K, V>(ns, j + 1);
        chain_kid_new::<K, V>(m0, m1, o, ns, x, j);
        m1.model_intro_inner(n + j);
    }
}

lemma border_par<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, k: int)
    requires m.model_wf() && border_ok::<K, V>(m, rbn) && 0 < k && k <= m.nodes[0].h
    ensures 0 <= rbn[k - 1] && rbn[k - 1] < m.nodes.len() && 0 <= rbn[k] && rbn[k] < m.nodes.len()
    ensures m.nodes[rbn[k]].par == rbn[k - 1] && m.nodes[rbn[k]].pidx == m.nodes[rbn[k - 1]].len && m.nodes[rbn[k - 1]].h == m.nodes[0].h - k + 1
{
    border_out::<K, V>(m, rbn);
    assert bd_at::<K, V>(m, rbn, k - 1) && bd_at::<K, V>(m, rbn, k) && bd_next::<K, V>(m, rbn, k - 1) by {};
    let p = rbn[k - 1];
    m.wf_at(p);
    m.inner_at(p);
    m.child_at(p, m.nodes[p].len);
}

lemma border_anc<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>, d: int, i: int, dd: int)
    requires m.model_wf() && border_ok::<K, V>(m, rbn) && 0 <= d && d <= m.nodes[0].h && 0 <= i && i < m.nodes.len()
    requires m.anc(i, rbn[d], dd)
    ensures 0 <= m.nodes[0].h - m.nodes[i].h && m.nodes[0].h - m.nodes[i].h <= d && i == rbn[m.nodes[0].h - m.nodes[i].h]
    decreases d
{
    border_out::<K, V>(m, rbn);
    assert bd_at::<K, V>(m, rbn, d) by {};
    if i == rbn[d] {
        assert m.nodes[i].h == m.nodes[0].h - d by {};
        assert m.nodes[0].h - m.nodes[i].h == d by {};
        assert rbn[m.nodes[0].h - m.nodes[i].h] == rbn[d] by {};
        return;
    }
    if d == 0 {
        m.wf_at(0);
        m.anc_top(i, rbn[0], dd);
        return;
    }
    border_par::<K, V>(m, rbn, d);
    assert dd > 0 && m.anc(i, rbn[d - 1], dd - 1) by {};
    border_anc::<K, V>(m, rbn, d - 1, i, dd - 1);
}

lemma border_end<K, V>(m: &Model<(K, V), K, V>, rbn: Seq<int>)
    requires m.model_wf() && border_ok::<K, V>(m, rbn)
    ensures forall k in 0..m.nodes[0].h + 1 {
        m.nodes[rbn[k]].off + m.nodes[rbn[k]].sz == m.nodes[0].off + m.nodes[0].sz
    }
{
    border_out::<K, V>(m, rbn);
    let mut k: int = 0;
    while k < m.nodes[0].h
        invariant 0 <= k && k <= m.nodes[0].h && forall q in 0..k + 1 {
            m.nodes[rbn[q]].off + m.nodes[rbn[q]].sz == m.nodes[0].off + m.nodes[0].sz
        }
        decreases m.nodes[0].h - k
    {
        assert bd_at::<K, V>(m, rbn, k) && bd_next::<K, V>(m, rbn, k) && bd_at::<K, V>(m, rbn, k + 1) by {};
        let x = rbn[k];
        m.wf_at(x);
        m.inner_at(x);
        m.range_of(x, m.nodes[x].len);
        k += 1;
    }
}

lemma border_leaf<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, rbn: Seq<int>, idx: int, kv: (K, V))
    requires border_ok::<K, V>(m0, rbn) && m0.ins_rel(m1, rbn[m0.nodes[0].h], idx, kv)
    ensures border_ok::<K, V>(m1, rbn)
{
    border_out::<K, V>(m0, rbn);
    let n = m0.nodes.len();
    let h = m0.nodes[0].h;
    let g = rbn[h];
    assert bd_at::<K, V>(m0, rbn, h) by {};
    m0.ins_get(m1, g, idx, kv, 0);
    let mut k: int = 0;
    while k < h + 1
        invariant 0 <= k && k <= h + 1
        invariant forall q in 0..k { bd_at::<K, V>(m1, rbn, q) }
        invariant forall q in 0..k { q >= h || bd_next::<K, V>(m1, rbn, q) }
        decreases h + 1 - k
    {
        assert bd_at::<K, V>(m0, rbn, k) by {};
        m0.ins_get(m1, g, idx, kv, rbn[k]);
        assert bd_at::<K, V>(m1, rbn, k) by {};
        if k < h {
            assert bd_next::<K, V>(m0, rbn, k) && rbn[k] != g by {};
            assert bd_next::<K, V>(m1, rbn, k) by {};
        }
        k += 1;
    }
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { bd_full::<K, V>(m1, rbn, q) }
        decreases n - i
    {
        assert bd_full::<K, V>(m0, rbn, i) by {};
        m0.ins_get(m1, g, idx, kv, i);
        assert bd_full::<K, V>(m1, rbn, i) by {};
        i += 1;
    }
    border_in::<K, V>(m1, rbn);
}

pub(module) lemma sorted_push<K: Ord, V>(s: Seq<(K, V)>, x: (K, V))
    requires sorted_kv::<K, V>(s) && (s.len() == 0 || K::less(&s[s.len() - 1].0, &x.0))
    ensures sorted_kv::<K, V>(s.push(x))
{
    assert forall i in 1..s.len() + 1 { K::less(&s.push(x)[i - 1].0, &s.push(x)[i].0) } by {};
}

pub(module) lemma gk_some<K, V>(m: &Model<(K, V), K, V>)
    requires m.model_wf() && m.filled(-1)
    ensures m.nodes.len() > 0 ==> m.gk.len() > 0
{
    if m.nodes.len() > 0 {
        m.fill_at(-1, 0);
        pos_ok::<K, V>(m, 0, 0);
    }
}

pub(module) lemma wf_none<K, V>(m: &Model<(K, V), K, V>)
    requires m.nodes.len() == 0
    ensures m.model_wf() && m.filled(-1)
{}

lemma kid_mem<K, V>(m: &Model<(K, V), K, V>, q: int, e: int)
    requires links_ok::<K, V>(m) && m.model_wf() && 0 <= q && q < m.nodes.len() && m.nodes[q].h > 0 && 0 <= e && e <= m.nodes[q].len
    ensures m.nodes[q].ch.len() == m.nodes[q].len + 1 && m.nodes[q].len <= CAPACITY as int
    ensures 0 <= m.nodes[q].ch[e] && m.nodes[q].ch[e] < m.nodes.len() && m.nodes[m.nodes[q].ch[e]].h == m.nodes[q].h - 1
    ensures node_at::<K, V>(slot_edges::<K, V>(m.nodes[q].ptr)[e].bits) == m.nodes[m.nodes[q].ch[e]].ptr
    ensures raw_len(m.nodes[m.nodes[q].ch[e]].ptr) as int == m.nodes[m.nodes[q].ch[e]].len
{
    edge_kid::<K, V>(m, q, e);
    edge_at::<K, V>(m, q, e);
    link_at::<K, V>(m, m.nodes[q].ch[e]);
}

lemma par_mem<K, V>(m: &Model<(K, V), K, V>, i: int)
    requires links_ok::<K, V>(m) && m.model_wf() && 0 < i && i < m.nodes.len()
    ensures 0 <= m.nodes[i].par && m.nodes[i].par < m.nodes.len() && 0 <= m.nodes[i].pidx && m.nodes[i].pidx <= m.nodes[m.nodes[i].par].len
    ensures m.nodes[m.nodes[i].par].h == m.nodes[i].h + 1 && m.nodes[m.nodes[i].par].ch[m.nodes[i].pidx] == i
    ensures raw_parent(m.nodes[i].ptr) == m.nodes[m.nodes[i].par].ptr && raw_pidx(m.nodes[i].ptr) as int == m.nodes[i].pidx
    ensures raw_len(m.nodes[i].ptr) as int == m.nodes[i].len
{
    up_at::<K, V>(m, i);
    m.wf_at(i);
    link_at::<K, V>(m, i);
}

// Repair one underfull non-root `node` at height `h` during deletion rebalancing.
// Steals one entry from an adjacent sibling when `sib.len > MIN_LEN` (returning `done = true`), or
// merges `node` with `sib` (returning `parent` and `done = false` to continue upward); updates optional
// tracked leaf gap `(gl, gi)` when `track == true`.
fn rb_step<K, V, A: Allocator>(
    w: Rem<K, V>,
    alloc: &mut A,
    node: *mut Leaf<K, V>,
    h: usize,
    gl: *mut Leaf<K, V>,
    gi: usize,
    track: bool,
) (Rem<K, V>, *mut Leaf<K, V>, bool, *mut Leaf<K, V>, usize)
    requires rm_ok::<K, V, A>(&w) && 0 < w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == node && w.m.nodes[w.ci].h == h as int
    requires (w.z == -1 || w.z == w.ci) && w.m.nodes[w.ci].len < MIN_LEN as int
    requires track ==> leaf_gap::<K, V>(&w.m, w.gf, gl, gi as int, w.gp) && (w.m.nodes[w.ci].pidx == 0 && h == 0 ==> w.gp <= w.m.nodes[w.ci].off + w.m.nodes[w.ci].len)
    ensures |r| rm_ok::<K, V, A>(&r.0) && r.0.m.gk == w.m.gk && r.0.m.nodes[0].off == w.m.nodes[0].off && r.0.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| r.0.m.nodes.len() > 0 && r.0.m.nodes[0].ptr == w.m.nodes[0].ptr && r.0.m.nodes[0].h == w.m.nodes[0].h
    ensures |r| r.2 ==> r.0.z == -1
    ensures |r| !r.2 ==> 0 <= r.0.ci && r.0.ci < r.0.m.nodes.len() && r.0.m.nodes[r.0.ci].ptr == r.1 && r.0.m.nodes[r.0.ci].h == h as int + 1 && r.0.z == r.0.ci
    ensures |r| r.0.gp == w.gp
    ensures |r| track ==> leaf_gap::<K, V>(&r.0.m, r.0.gf, r.3, r.4 as int, w.gp)
    panics if false
{
    rm_out::<K, V, A>(&w);
    ghost let i = w.ci;
    held_links::<K, V, A>(&w.m);
    par_mem::<K, V>(&w.m, i);
    ghost let q = w.m.nodes[i].par;
    ghost let e = w.m.nodes[i].pidx;
    let parent = node.parent();
    let pi = node.parent_idx();
    let right = pi == 0;
    if right {
        w.m.fill_at(w.z, q);
        kid_mem::<K, V>(&w.m, q, 1);
    } else {
        kid_mem::<K, V>(&w.m, q, e - 1);
    }
    ghost let si = if right {
        w.m.nodes[q].ch[1]
    } else {
        w.m.nodes[q].ch[e - 1]
    };
    if track && !right {
        link_at::<K, V>(&w.m, w.gf);
        link_at::<K, V>(&w.m, i);
        link_at::<K, V>(&w.m, si);
    }
    let k = if right {
        0
    } else {
        pi - 1
    };
    let sib = parent.edge(
        if right {
            1
        } else {
            pi - 1
        },
    );
    let sn = sib.len();
    let mut w1 = w;
    ghost w1.ci = q;
    ghost w1.cx = if right {
        i
    } else {
        si
    };
    ghost w1.cy = if right {
        si
    } else {
        i
    };
    // Fast path: steal 1 entry from sibling `sib` without shrinking parent; fix up tracked leaf cursor.
    if sn > MIN_LEN {
        rm_out::<K, V, A>(&w1);
        let mut r = if h == 0 {
            steal_lf::<K, V, A>(w1, parent, k, right, 1)
        } else {
            steal_in::<K, V, A>(w1, parent, k, right, h, 1)
        };
        w1.m.same_but2_lc_at(&r.m, w1.cx, w1.cy, 0);
        w1.m.fill_but2(w1.z, &r.m, w1.cx, w1.cy);
        let mut gl1 = gl;
        let mut gi1 = gi;
        ghost r.gf = w.gf;
        ghost r.gp = w.gp;
        if track {
            w1.m.same_but2_lc_at(&r.m, w1.cx, w1.cy, w.gf);
            if !right && h == 0 {
                if gl1 == node {
                    assert w.gf == i by {};
                    gi1 += 1;
                } else if gl1 == sib && gi1 == sn {
                    assert w.gf == si by {};
                    w1.m.same_but2_lc_at(&r.m, w1.cx, w1.cy, i);
                    gl1 = node;
                    gi1 = 0;
                    ghost r.gf = i;
                } else {
                    assert w.gf != i && (w.gf != si || gi < sn) by {};
                }
            } else if right {
                assert w.gf != si by {};
            } else {
                assert w.gf != si && w.gf != i by {};
            }
        }
        rm_in::<K, V, A>(&r);
        return (r, node, true, gl1, gi1);
    }
    // Slow path: `sib` is at `MIN_LEN`, so merge the sibling pair and propagate underflow to `parent`.
    let mut r = merge_in::<K, V, A>(w1, alloc, parent, k, h);
    let mut gl1 = gl;
    let mut gi1 = gi;
    ghost r.gp = w.gp;
    if track {
        if !right {
            rm_out::<K, V, A>(&r);
            if h == 0 && gl1 == node {
                assert w.gf == i by {};
                gl1 = sib;
                gi1 = sn + 1 + gi1;
                ghost r.gf = ren(si, i, w.m.nodes.len());
            } else {
                assert w.gf != i by {};
                ghost r.gf = ren(w.gf, i, w.m.nodes.len());
            }
        } else {
            assert w.gf != si by {};
            ghost r.gf = ren(w.gf, si, w.m.nodes.len());
        }
    }
    return (r, parent, false, gl1, gi1);
}

fn rb_root<K, V, A: Allocator>(
    w: Rem<K, V>,
    alloc: &mut A,
    e: Edge<K, V, A>,
    node: *mut Leaf<K, V>,
    h: usize,
    gl: *mut Leaf<K, V>,
    gi: usize,
    track: bool,
) (Rem<K, V>, Edge<K, V, A>, usize)
    requires rm_ok::<K, V, A>(&w) && w.m.nodes.len() > 0 && w.m.nodes[0].ptr == node && w.m.nodes[0].h == h as int && (w.z == -1 || w.z == 0)
    requires e.bits != 0 && node_at::<K, V>(e.bits) == node && (e.bits & 1) == 1 == (h == 0)
    requires track ==> leaf_gap::<K, V>(&w.m, w.gf, gl, gi as int, w.gp)
    ensures |r| rm_ok::<K, V, A>(&r.0) && r.0.z == -1 && r.0.m.gk == w.m.gk && r.0.m.nodes.len() == 0 == (r.1.bits == 0)
    ensures |r| r.0.m.nodes.len() > 0 ==> r.0.m.nodes[0].ptr == node_at::<K, V>(r.1.bits) && r.0.m.nodes[0].h == r.2 as int && (r.1.bits & 1) == 1 == (r.2 == 0)
    ensures |r| r.0.m.nodes.len() > 0 ==> r.0.m.nodes[0].par == -1 && r.0.m.nodes[0].off == w.m.nodes[0].off && r.0.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| r.0.m.nodes.len() == 0 ==> w.m.nodes[0].len == 0 && w.m.nodes[0].h == 0
    ensures |r| track && r.0.m.nodes.len() > 0 ==> leaf_gap::<K, V>(&r.0.m, r.0.gf, gl, gi as int, w.gp)
    panics if false
{
    rm_out::<K, V, A>(&w);
    held_links::<K, V, A>(&w.m);
    held_works::<K, V, A>(&w.m);
    link_at::<K, V>(&w.m, 0);
    w.m.root_par();
    let len = node.len();
    if len == 0 {
        if h == 0 {
            assert mem_held::<K, V, A>(&w.m, 0) && nheld::<K, V, A>(node, 0) by {};
            free_node::<K, V, A>(alloc, e, node, 0);
            let mut w1 = w;
            ghost w1.m = Model::<(K, V), K, V>::empty();
            ghost w1.m.gk = w.m.gk;
            ghost w1.z = -1;
            assert w1.m.nodes.len() == 0 by {};
            wf_none::<K, V>(&w1.m);
            rm_in::<K, V, A>(&w1);
            return (w1, Edge::<K, V, A> { bits: 0 }, 0);
        }
        let mut w1 = w;
        ghost w1.z = 0;
        w.m.fill_to_zero(w.z);
        rm_in::<K, V, A>(&w1);
        assert (e.bits & 1) == 0 && w1.m.nodes[0].len == 0 && w1.m.nodes[0].h > 0 by {};
        let (r, ce) = shrink_in::<K, V, A>(w1, alloc, e, node, h);
        return (r, ce, h - 1);
    }
    let mut w1 = w;
    ghost w1.z = -1;
    w.m.fill_close(w.z, 0);
    rm_in::<K, V, A>(&w1);
    return (w1, e, h);
}

fn rebalance_w<K, V, A: Allocator>(
    w: Rem<K, V>,
    alloc: &mut A,
    node: *mut Leaf<K, V>,
    h: usize,
    e: Edge<K, V, A>,
    height: usize,
    gl: *mut Leaf<K, V>,
    gi: usize,
    track: bool,
) (Rem<K, V>, Edge<K, V, A>, usize, *mut Leaf<K, V>, usize)
    requires rm_ok::<K, V, A>(&w) && 0 <= w.ci && w.ci < w.m.nodes.len() && w.m.nodes[w.ci].ptr == node && w.m.nodes[w.ci].h == h as int
    requires w.z == -1 || w.z == w.ci
    requires e.bits != 0 && w.m.nodes[0].ptr == node_at::<K, V>(e.bits) && w.m.nodes[0].h == height as int && (e.bits & 1) == 1 == (height == 0)
    requires track ==> leaf_gap::<K, V>(&w.m, w.gf, gl, gi as int, w.gp) && (h == 0 ==> w.gp <= w.m.nodes[w.ci].off + w.m.nodes[w.ci].len)
    ensures |r| rm_ok::<K, V, A>(&r.0) && r.0.z == -1 && r.0.m.gk == w.m.gk && r.0.m.nodes.len() == 0 == (r.1.bits == 0)
    ensures |r| r.0.m.nodes.len() > 0 ==> r.0.m.nodes[0].ptr == node_at::<K, V>(r.1.bits) && r.0.m.nodes[0].h == r.2 as int && (r.1.bits & 1) == 1 == (r.2 == 0)
    ensures |r| r.0.m.nodes.len() > 0 ==> r.0.m.nodes[0].par == -1 && r.0.m.nodes[0].off == w.m.nodes[0].off && r.0.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| r.0.m.nodes.len() == 0 ==> w.m.nodes[0].sz == 0
    ensures |r| track && r.0.m.nodes.len() > 0 ==> leaf_gap::<K, V>(&r.0.m, r.0.gf, r.3, r.4 as int, w.gp)
    panics if false
{
    let mut st = w;
    let mut n = node;
    let mut hn = h;
    let mut glc = gl;
    let mut gic = gi;
    loop
        invariant rm_ok::<K, V, A>(&st) && 0 <= st.ci && st.ci < st.m.nodes.len() && st.m.nodes[st.ci].ptr == n && st.m.nodes[st.ci].h == hn as int
        invariant (st.z == -1 || st.z == st.ci) && st.m.gk == w.m.gk && st.m.nodes[0].off == w.m.nodes[0].off && st.m.nodes[0].sz == w.m.nodes[0].sz
        invariant st.m.nodes[0].ptr == w.m.nodes[0].ptr && st.m.nodes[0].h == w.m.nodes[0].h
        invariant st.gp == w.gp
        invariant track ==> leaf_gap::<K, V>(&st.m, st.gf, glc, gic as int, w.gp) && (hn == 0 ==> w.gp <= st.m.nodes[st.ci].off + st.m.nodes[st.ci].len)
        decreases height as int - hn as int
    {
        rm_out::<K, V, A>(&st);
        held_links::<K, V, A>(&st.m);
        link_at::<K, V>(&st.m, st.ci);
        st.m.wf_at(st.ci);
        let len = n.len();
        if len >= MIN_LEN {
            st.m.fill_close(st.z, st.ci);
            ghost st.z = -1;
            rm_in::<K, V, A>(&st);
            st.m.root_par();
            return (st, e, height, glc, gic);
        }
        if hn == height {
            root_height::<K, V>(&st.m, st.ci);
            let (r, er, hr) = rb_root::<K, V, A>(st, alloc, e, n, hn, glc, gic, track);
            return (r, er, hr, glc, gic);
        }
        let (r, nx, stop, gl1, gi1) = rb_step::<K, V, A>(st, alloc, n, hn, glc, gic, track);
        if stop {
            r.m.root_par();
            return (r, e, height, gl1, gi1);
        }
        rm_out::<K, V, A>(&r);
        r.m.wf_at(r.ci);
        assert hn as int < height as int by {};
        st = r;
        n = nx;
        hn += 1;
        glc = gl1;
        gic = gi1;
    }
}

lemma mg_gap_step<K, V>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    m2: &Model<(K, V), K, V>,
    pi: int,
    k: int,
    li: int,
    ri: int,
    q: int,
)
    requires m0.model_wf() && m0.mg_rel(m1, pi, k) && m1.drop_rel(m2, ri) && m0.nodes[pi].h > 0
    requires li == m0.nodes[pi].ch[k] && ri == m0.nodes[pi].ch[k + 1]
    ensures m0.nodes[li].h == 0 ==> m0.nodes[ri].off == m0.nodes[li].off + m0.nodes[li].len + 1
    ensures 0 <= q && q < m0.nodes.len() && m0.nodes[q].h == 0 && q != ri ==> 0 <= ren(q, ri, m0.nodes.len()) && ren(
        q,
        ri,
        m0.nodes.len(),
    ) < m2.nodes.len() && m2.nodes[ren(q, ri, m0.nodes.len())].ptr == m0.nodes[q].ptr && m2.nodes[ren(
        q,
        ri,
        m0.nodes.len(),
    )].h == 0 && m2.nodes[ren(q, ri, m0.nodes.len())].off == m0.nodes[q].off && (q == li ==> m2.nodes[ren(
        q,
        ri,
        m0.nodes.len(),
    )].len == m0.nodes[li].len + 1 + m0.nodes[ri].len) && (q != li ==> m2.nodes[ren(q, ri, m0.nodes.len())].len == m0.nodes[q].len)
{
    m0.pair_of(pi, k, li, ri);
    if m0.nodes[li].h == 0 {
        m0.wf_at(li);
        m0.leaf_of(li);
    }
    if 0 <= q && q < m0.nodes.len() && m0.nodes[q].h == 0 && q != ri {
        let n = m0.nodes.len();
        m0.mg_get(m1, pi, k, q);
        m0.keys_len(li);
        m0.keys_len(ri);
        m0.pk_len(li, m0.nodes[pi].keys[k], ri);
        let q1 = ren(q, ri, n);
        ren_src(q1, ri, n, q);
        m1.drop_get(m2, ri, q1, q);
    }
}

fn merge_in<K, V, A: Allocator>(w: Rem<K, V>, alloc: &mut A, p: *mut Leaf<K, V>, k: usize, h: usize) Rem<K, V>
    requires rm_ok::<K, V, A>(&w) && mg_pair::<K, V>(&w, k as int) && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    requires w.z == -1 || w.z == w.cx || w.z == w.cy
    ensures |r| rm_ok::<K, V, A>(&r) && r.z == r.ci && r.ci == ren(w.ci, w.cy, w.m.nodes.len()) && r.m.gk == w.m.gk
    ensures |r| r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz && r.m.nodes.len() + 1 == w.m.nodes.len()
    ensures |r| r.m.nodes[r.ci].ptr == p && r.m.nodes[r.ci].h == w.m.nodes[w.ci].h && r.m.nodes[0].ptr == w.m.nodes[0].ptr && r.m.nodes[0].h == w.m.nodes[0].h
    ensures |r| w.m.nodes[w.cx].h == 0 ==> w.m.nodes[w.cy].off == w.m.nodes[w.cx].off + w.m.nodes[w.cx].len + 1
    ensures |r| w.m.nodes[w.cx].h == 0 ==> 0 <= ren(w.cx, w.cy, w.m.nodes.len()) && ren(w.cx, w.cy, w.m.nodes.len()) < r.m.nodes.len() && r.m.nodes[ren(
        w.cx,
        w.cy,
        w.m.nodes.len(),
    )].ptr == w.m.nodes[w.cx].ptr && r.m.nodes[ren(w.cx, w.cy, w.m.nodes.len())].h == 0 && r.m.nodes[ren(
        w.cx,
        w.cy,
        w.m.nodes.len(),
    )].off == w.m.nodes[w.cx].off && r.m.nodes[ren(w.cx, w.cy, w.m.nodes.len())].len == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    ensures |r| 0 <= w.gf && w.gf < w.m.nodes.len() && w.m.nodes[w.gf].h == 0 && w.gf != w.cy ==> 0 <= ren(
        w.gf,
        w.cy,
        w.m.nodes.len(),
    ) && ren(w.gf, w.cy, w.m.nodes.len()) < r.m.nodes.len() && r.m.nodes[ren(w.gf, w.cy, w.m.nodes.len())].ptr == w.m.nodes[w.gf].ptr && r.m.nodes[ren(
        w.gf,
        w.cy,
        w.m.nodes.len(),
    )].h == 0 && r.m.nodes[ren(w.gf, w.cy, w.m.nodes.len())].off == w.m.nodes[w.gf].off && (w.gf == w.cx ==> r.m.nodes[ren(
        w.gf,
        w.cy,
        w.m.nodes.len(),
    )].len == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len) && (w.gf != w.cx ==> r.m.nodes[ren(
        w.gf,
        w.cy,
        w.m.nodes.len(),
    )].len == w.m.nodes[w.gf].len)
    panics if false
{
    ghost let n = w.m.nodes.len();
    ghost let pi = w.ci;
    ghost let li = w.cx;
    ghost let ri = w.cy;
    rm_fill::<K, V, A>(&w);
    mg_hs::<K, V>(&w, k as int);
    w.m.wf_at(pi);
    assert ri != 0 by {};
    ghost let mut m1 = w.m;
    ghost m1.nodes = w.m.nodes_mg(pi, k as int, n);
    w.m.nodes_mg_len(pi, k as int, n);
    ghost let mut m2 = m1;
    ghost m2.nodes = m1.nodes_drop(ri, n, n - 1);
    let mut ad = Ad::<K, V> {};
    ghost ad.m = m2;
    ghost ad.c1 = ren(pi, ri, n);
    ghost ad.hi1 = w.m.nodes[pi].len;
    ghost ad.c2 = if w.m.nodes[ri].h > 0 {
        ren(li, ri, n)
    } else {
        -1
    };
    ghost ad.lo2 = if w.m.nodes[ri].h > 0 {
        w.m.nodes[li].len + 1
    } else {
        0
    };
    ghost ad.hi2 = if w.m.nodes[ri].h > 0 {
        w.m.nodes[li].len + w.m.nodes[ri].len + 2
    } else {
        0
    };
    mg_model::<K, V>(&w, &m1, &ad.m, k as int);
    if h == 0 {
        mg_gap_step::<K, V>(&w.m, &m1, &ad.m, pi, k as int, li, ri, li);
    }
    mg_gap_step::<K, V>(&w.m, &m1, &ad.m, pi, k as int, li, ri, w.gf);
    mgd_in::<K, V>(&w, &m1, &ad.m, k as int);
    mg_ad_in::<K, V>(&w, &ad, k as int);
    merge_adopt_parent::<K, V>(&w, &m1, &ad, k as int);
    mgd_c2h::<K, V>(&w, &m1, &ad, k as int, w.m.nodes[li].len + 1, w.m.nodes[li].len + w.m.nodes[ri].len + 2, h > 0);
    let (l, a, pn, b) = mg_mem::<K, V, A>(w, alloc, p, k, h);
    mgd_all::<K, V, A>(&w, &m1, &ad, k as int);
    return mg_fin::<K, V, A>(w, &ad, l, p, k, a, b, pn, h > 0);
}

fn mg_pre<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, h: usize) (*mut Leaf<K, V>, *mut Leaf<K, V>)
    requires rm_ok::<K, V, A>(&w) && mg_pair::<K, V>(&w, k as int) && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.0 == w.m.nodes[w.cx].ptr && r.1 == w.m.nodes[w.cy].ptr
    ensures forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci) && mem_held::<K, V, A>(&w.m, w.cy)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    ensures w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len && raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len && raw_len(
        w.m.nodes[w.cy].ptr,
    ) as int == w.m.nodes[w.cy].len
    ensures node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys && node_kvs::<K, V>(w.m.nodes[w.cy].ptr) == w.m.nodes[w.cy].keys && node_kvs::<
        K,
        V
    >(w.m.nodes[w.ci].ptr) == w.m.nodes[w.ci].keys
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.ci].ptr), w.m.nodes[w.ci].len + 1) == w.m.nodes[w.ci].edge
    ensures h > 0 ==> bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.cx].ptr), w.m.nodes[w.cx].len + 1) == w.m.nodes[w.cx].edge && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(w.m.nodes[w.cy].ptr), w.m.nodes[w.cy].len + 1) == w.m.nodes[w.cy].edge
    panics if false
{
    mg_hs::<K, V>(&w, k as int);
    let l = p.edge(k);
    let r = p.edge(k + 1);
    rm_out::<K, V, A>(&w);
    held_links::<K, V, A>(&w.m);
    held_works::<K, V, A>(&w.m);
    pair_nodes::<K, V>(&w.m, w.ci, k as int, w.cx, w.cy, p);
    kvs_link::<K, V>(&w.m, w.cx);
    kvs_link::<K, V>(&w.m, w.cy);
    kvs_link::<K, V>(&w.m, w.ci);
    edges_link::<K, V>(&w.m, w.ci);
    if h > 0 {
        w.m.kid_lens(w.cx, w.cy);
        edges_link::<K, V>(&w.m, w.cx);
        edges_link::<K, V>(&w.m, w.cy);
    }
    return (l, r);
}

fn mg_merge_step<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, h: usize) (
    *mut Leaf<K, V>,
    *mut Leaf<K, V>,
    Edge<K, V, A>,
    usize,
    usize,
    usize
)
    requires rm_ok::<K, V, A>(&w) && mg_pair::<K, V>(&w, k as int) && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.0 == w.m.nodes[w.cx].ptr && r.1 == w.m.nodes[w.cy].ptr
    ensures |r| r.3 as int == w.m.nodes[w.cx].len + 1 && r.4 as int == w.m.nodes[w.ci].len && r.5 as int == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    ensures |r| r.2.bits != 0 && node_at::<K, V>(r.2.bits) == r.1 && (r.2.bits & 1) == 1 == (h == 0) && nheld::<K, V, A>(
        r.1,
        h as int,
    )
    ensures forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    ensures w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len - 1 && raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    ensures node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k as int]).concat(
        w.m.nodes[w.cy].keys,
    )
    ensures node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == del::<(K, V)>(w.m.nodes[w.ci].keys, k as int)
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.ci].ptr), w.m.nodes[w.ci].len) == del::<usize>(
        w.m.nodes[w.ci].edge,
        k as int + 1,
    )
    ensures h > 0 ==> bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2,
    ) == w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge)
    panics if false
{
    mg_hs::<K, V>(&w, k as int);
    mg_gone::<K, V>(&w, k as int);
    let (l, r) = mg_pre::<K, V, A>(w, p, k, h);
    assert nheld::<K, V, A>(p, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) by {};
    let ln = l.len();
    let pn = p.len();
    let b = ln + r.len() + 2;
    let g = merge_nodes::<K, V, A>(p, k, l, r, h);
    return (l, r, g, ln + 1, pn, b);
}

@opaque
pub(module) spec fn mg_other<K, V>(w: &Rem<K, V>, i: int) bool {
    return 0 <= i && i < w.m.nodes.len() && i != w.cx && i != w.cy && i != w.ci;
}

lemma mg_other_all<K, V>(w: &Rem<K, V>)
    ensures forall i in 0..w.m.nodes.len() { trigger(mg_other::<K, V>(w, i)) == (i != w.cx && i != w.cy && i != w.ci) }
{}

fn mg_free_node<K, V, A: Allocator>(w: Rem<K, V>, alloc: &mut A, g: Edge<K, V, A>, r: *mut Leaf<K, V>, h: usize)
    requires 0 <= w.cx && w.cx < w.m.nodes.len() && 0 <= w.cy && w.cy < w.m.nodes.len() && 0 <= w.ci && w.ci < w.m.nodes.len()
    requires w.m.nodes[w.ci].h > 0 && w.m.nodes[w.cx].h == h as int
    requires r == w.m.nodes[w.cy].ptr && g.bits != 0 && node_at::<K, V>(g.bits) == r && (g.bits & 1) == 1 == (h == 0) && nheld::<
        K,
        V,
        A
    >(r, h as int)
    requires w.m.nodes[w.cx].ptr != r && w.m.nodes[w.ci].ptr != r && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr
    requires forall i in 0..w.m.nodes.len() {
        trigger(mg_other::<K, V>(&w, i)) ==> w.m.nodes[i].ptr != r && w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr && mem_held::<
            K,
            V,
            A
        >(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    requires mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci) && mem_link::<K, V>(&w.m, w.cx) && mem_link::<
        K,
        V
    >(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        trigger(mg_other::<K, V>(&w, i)) ==> mem_held::<K, V, A>(&w.m, i) && mem_body::<K, V, A>(&w.m, i) && mem_link::<
            K,
            V
        >(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci) && mem_link::<K, V>(&w.m, w.cx) && mem_link::<
        K,
        V
    >(&w.m, w.ci)
    ensures raw_len(w.m.nodes[w.ci].ptr) == old(raw_len(w.m.nodes[w.ci].ptr)) && raw_len(w.m.nodes[w.cx].ptr) == old(raw_len(
        w.m.nodes[w.cx].ptr,
    ))
    ensures node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == old(node_kvs::<K, V>(w.m.nodes[w.cx].ptr)) && node_kvs::<K, V>(
        w.m.nodes[w.ci].ptr,
    ) == old(node_kvs::<K, V>(w.m.nodes[w.ci].ptr))
    ensures slot_edges::<K, V>(w.m.nodes[w.ci].ptr) == old(slot_edges::<K, V>(w.m.nodes[w.ci].ptr))
    ensures h > 0 ==> slot_edges::<K, V>(w.m.nodes[w.cx].ptr) == old(slot_edges::<K, V>(w.m.nodes[w.cx].ptr))
    panics if false
{
    free_node::<K, V, A>(alloc, g, r, h);
}

fn mg_mem<K, V, A: Allocator>(w: Rem<K, V>, alloc: &mut A, p: *mut Leaf<K, V>, k: usize, h: usize) (
    *mut Leaf<K, V>,
    usize,
    usize,
    usize
)
    requires rm_ok::<K, V, A>(&w) && mg_pair::<K, V>(&w, k as int) && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.0 == w.m.nodes[w.cx].ptr && r.1 as int == w.m.nodes[w.cx].len + 1 && r.2 as int == w.m.nodes[w.ci].len
    ensures |r| r.3 as int == w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2
    ensures forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
    }
    ensures mem_held::<K, V, A>(&w.m, w.cx) && mem_held::<K, V, A>(&w.m, w.ci)
    ensures mem_link::<K, V>(&w.m, w.cx) && mem_link::<K, V>(&w.m, w.ci)
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    ensures w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    ensures raw_len(w.m.nodes[w.ci].ptr) as int == w.m.nodes[w.ci].len - 1 && raw_len(w.m.nodes[w.cx].ptr) as int == w.m.nodes[w.cx].len + 1 + w.m.nodes[w.cy].len
    ensures node_kvs::<K, V>(w.m.nodes[w.cx].ptr) == w.m.nodes[w.cx].keys.push(w.m.nodes[w.ci].keys[k as int]).concat(
        w.m.nodes[w.cy].keys,
    )
    ensures node_kvs::<K, V>(w.m.nodes[w.ci].ptr) == del::<(K, V)>(w.m.nodes[w.ci].keys, k as int)
    ensures bits_of::<K, V>(slot_edges::<K, V>(w.m.nodes[w.ci].ptr), w.m.nodes[w.ci].len) == del::<usize>(
        w.m.nodes[w.ci].edge,
        k as int + 1,
    )
    ensures h > 0 ==> bits_of::<K, V>(
        slot_edges::<K, V>(w.m.nodes[w.cx].ptr),
        w.m.nodes[w.cx].len + w.m.nodes[w.cy].len + 2,
    ) == w.m.nodes[w.cx].edge.concat(w.m.nodes[w.cy].edge)
    panics if false
{
    let (l, r, g, a, pn, b) = mg_merge_step::<K, V, A>(w, p, k, h);
    mg_other_all::<K, V>(&w);
    mg_free_node::<K, V, A>(w, alloc, g, r, h);

    assert forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mg_other::<K, V>(&w, i) && mem_held::<K, V, A>(&w.m, i) && mem_body::<
            K,
            V,
            A
        >(&w.m, i) && mem_link::<K, V>(&w.m, i)
    } by {};
    return (l, a, pn, b);
}

fn steal_in_mem<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, right: bool, h: usize, c: usize) (
    *mut Leaf<K, V>,
    *mut Leaf<K, V>
)
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && in_pair::<K, V>(
        &w,
        k as int,
        right,
        c as int,
    ) && w.m.nodes[w.ci].h > 1 && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.0 == w.m.nodes[w.cx].ptr && r.1 == w.m.nodes[w.cy].ptr
    ensures forall i in 0..w.m.nodes.len() { i == w.cx || i == w.cy || i == w.ci || mem_held::<K, V, A>(&w.m, i) }
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || mem_body::<K, V, A>(&w.m, i) && mem_link::<K, V>(&w.m, i)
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
    ensures forall i in 0..w.m.nodes.len() {
        i == w.cx || i == w.cy || i == w.ci || w.m.nodes[i].ptr != w.m.nodes[w.cx].ptr && w.m.nodes[i].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[i].ptr != w.m.nodes[w.ci].ptr
    }
    ensures w.m.nodes[w.cx].ptr != w.m.nodes[w.cy].ptr && w.m.nodes[w.cx].ptr != w.m.nodes[w.ci].ptr && w.m.nodes[w.cy].ptr != w.m.nodes[w.ci].ptr
    panics if false
{
    in_hs::<K, V>(&w, k as int, right, c as int);
    let (l, r) = steal_in_pre::<K, V, A>(w, p, k, right, h, c);
    steal_in_op::<K, V, A>(w, p, l, r, k, right, h, c);
    return (l, r);
}

fn steal_in<K, V, A: Allocator>(w: Rem<K, V>, p: *mut Leaf<K, V>, k: usize, right: bool, h: usize, c: usize) Rem<K, V>
    requires w.m.model_wf() && forall i in 0..w.m.nodes.len() { held_m::<K, V, A>(&w.m, i) } && in_pair::<K, V>(
        &w,
        k as int,
        right,
        c as int,
    ) && w.m.nodes[w.ci].h > 1 && w.m.nodes[w.ci].ptr == p && h as int == w.m.nodes[w.cx].h
    ensures |r| r.m.model_wf() && forall i in 0..r.m.nodes.len() { held_m::<K, V, A>(&r.m, i) } && r.z == -1 && r.ci == w.ci && r.cx == w.cx && r.cy == w.cy
    ensures |r| w.m.same_but2_lc(&r.m, w.cx, w.cy) && w.m.same_ptrs_hs(&r.m) && r.m.nodes[w.cx].len >= 1 && r.m.nodes[w.cy].len >= 1 && r.m.gk == w.m.gk
    ensures |r| r.m.nodes[0].off == w.m.nodes[0].off && r.m.nodes[0].sz == w.m.nodes[0].sz
    ensures |r| right ==> r.m.nodes[w.cx].len == w.m.nodes[w.cx].len + 1 && r.m.nodes[w.cy].len == w.m.nodes[w.cy].len - 1
    ensures |r| !right ==> r.m.nodes[w.cx].len == w.m.nodes[w.cx].len - c as int && r.m.nodes[w.cy].len == w.m.nodes[w.cy].len + c as int
    ensures |r| 0 <= r.m.nodes[w.cy].len && r.m.nodes[w.cy].len < r.m.nodes[w.cy].ch.len()
    ensures |r| 0 <= w.m.nodes[w.cy].len && w.m.nodes[w.cy].len < w.m.nodes[w.cy].ch.len() && r.m.nodes[w.cy].ch[r.m.nodes[w.cy].len] == w.m.nodes[w.cy].ch[w.m.nodes[w.cy].len]
    ensures |r| forall i in 0..w.m.nodes.len() { i == w.cy || r.m.nodes[i].off == w.m.nodes[i].off }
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
    let mut ad = Ad::<K, V> {};
    ghost ad.m = m1;
    ghost ad.c1 = ri;
    ghost ad.hi1 = if right {
        w.m.nodes[ri].len
    } else {
        w.m.nodes[ri].len + c as int + 1
    };
    ghost ad.c2 = if right {
        li
    } else {
        -1
    };
    ghost ad.lo2 = if right {
        a
    } else {
        0
    };
    ghost ad.hi2 = if right {
        a + 1
    } else {
        0
    };
    in_model::<K, V>(&w, &ad.m, k as int, right, c as int, a);
    let (l, r) = steal_in_mem::<K, V, A>(w, p, k, right, h, c);
    if right {
        in_kv_r::<K, V>(
            &w,
            &ad.m,
            k as int,
            a,
            node_kvs::<K, V>(l),
            node_kvs::<K, V>(r),
            node_kvs::<K, V>(p),
            raw_len(l) as int,
            raw_len(r) as int,
        );
        in_ed_r::<K, V>(&w, &ad.m, k as int, a);
    } else {
        in_kv_l::<K, V>(
            &w,
            &ad.m,
            k as int,
            c as int,
            a,
            node_kvs::<K, V>(l),
            node_kvs::<K, V>(r),
            node_kvs::<K, V>(p),
            raw_len(l) as int,
            raw_len(r) as int,
        );
        in_ed_l::<K, V>(&w, &ad.m, k as int, c as int, a);
    }
    in_three::<K, V, A>(&w, &ad.m, k as int, right, c as int, a);
    in_mems::<K, V, A>(&w, &ad, k as int, right, c as int, a);
    bodies_after_steal::<K, V, A>(&w.m, &ad.m, w.cx, w.cy, w.ci);
    links_after_steal::<K, V>(&ad, w.cx, w.cy, w.ci);
    ad.m.keys_len(li);
    ad.m.keys_len(ri);
    let hi = r.len() + 1;
    let al = l.len();
    w.m.same_ptrs_hs_at(&ad.m, li);
    w.m.same_ptrs_hs_at(&ad.m, ri);
    ad_kids::<K, V>(&ad, 0, al as int, al as int + 1, right);
    in_adopt::<K, V, A>(&ad, l, r, right, 0, al, al + 1, hi);
    work_map::<K, V, A>(&ad.m);
    let mut w1 = Rem::<K, V> {};
    ghost w1.m = ad.m;
    ghost w1.z = -1;
    ghost w1.ci = w.ci;
    ghost w1.cx = w.cx;
    ghost w1.cy = w.cy;
    return w1;
}
