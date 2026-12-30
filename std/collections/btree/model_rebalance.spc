// B-tree model proofs for node drop, merge, shrink, and sibling steal.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

extend<E, K, V> Model<E, K, V> {
    pub(module) spec fn drop_entry(self: &Model<E, K, V>, x: int, n: int, i: int) NodeModel<E, K, V>
        requires n == self.nodes.len() && 0 < x && x < n && 0 <= i && i < n - 1
    {
        let s = src(i, x, n);
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[s].ptr;
        nd.h = self.nodes[s].h;
        nd.len = self.nodes[s].len;
        nd.keys = self.nodes[s].keys;
        nd.edge = self.nodes[s].edge;
        nd.par = ren(self.nodes[s].par, x, n);
        nd.pidx = self.nodes[s].pidx;
        nd.ch = ren_seq(self.nodes[s].ch, x, n, self.nodes[s].ch.len());
        nd.off = self.nodes[s].off;
        nd.sz = self.nodes[s].sz;
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_drop(self: &Model<E, K, V>, x: int, n: int, k: int) Seq<NodeModel<E, K, V>>
        requires n == self.nodes.len() && 0 < x && x < n && 0 <= k && k <= n - 1
        decreases k
    {
        return if k == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_drop(x, n, k - 1).push(self.drop_entry(x, n, k - 1))
        };
    }

    pub(module) lemma nodes_drop_len(self: &Model<E, K, V>, x: int, n: int, k: int)
        requires n == self.nodes.len() && 0 < x && x < n && 0 <= k && k <= n - 1
        ensures self.nodes_drop(x, n, k).len() == k
        decreases k
    {
        if k > 0 {
            self.nodes_drop_len(x, n, k - 1);
        }
    }

    pub(module) lemma nodes_drop_get(self: &Model<E, K, V>, x: int, n: int, k: int, i: int)
        requires n == self.nodes.len() && 0 < x && x < n && 0 <= k && k <= n - 1 && 0 <= i && i < k
        ensures self.nodes_drop(x, n, k).len() == k
        ensures self.nodes_drop(x, n, k)[i].ptr == self.nodes[src(i, x, n)].ptr
        ensures self.nodes_drop(x, n, k)[i].h == self.nodes[src(i, x, n)].h
        ensures self.nodes_drop(x, n, k)[i].len == self.nodes[src(i, x, n)].len
        ensures self.nodes_drop(x, n, k)[i].keys == self.nodes[src(i, x, n)].keys
        ensures self.nodes_drop(x, n, k)[i].edge == self.nodes[src(i, x, n)].edge
        ensures self.nodes_drop(x, n, k)[i].off == self.nodes[src(i, x, n)].off
        ensures self.nodes_drop(x, n, k)[i].sz == self.nodes[src(i, x, n)].sz
        ensures self.nodes_drop(x, n, k)[i].pidx == self.nodes[src(i, x, n)].pidx
        ensures self.nodes_drop(x, n, k)[i].par == ren(self.nodes[src(i, x, n)].par, x, n)
        ensures ren_all(self.nodes_drop(x, n, k)[i].ch, self.nodes[src(i, x, n)].ch, x, n)
        decreases k
    {
        self.nodes_drop_len(x, n, k - 1);
        if i < k - 1 {
            self.nodes_drop_get(x, n, k - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_drop(x, n, k)[k - 1], self.drop_entry(x, n, k - 1));
            ren_mk(self.nodes[src(k - 1, x, n)].ch, x, n);
        }
    }

    pub(module) lemma drop_up(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, i: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x) && 0 <= i && i < self.nodes.len() - 1
        ensures m1.up_ok(i)
    {
        let n = self.nodes.len();
        let s = src(i, x, n);
        self.drop_get(m1, x, i, s);
        assert self.model_ok(s) by {};
        assert self.up_ok(s) by {};
        if i == 0 {
            assert s == 0 && self.nodes[0].par == -1 by {};
            assert m1.nodes[0].par == -1 by {};
        } else {
            self.up_of(s);
            let q = self.nodes[s].par;
            assert q != x by {};
            let q1 = ren(q, x, n);
            assert 0 <= q1 && q1 < n - 1 && src(q1, x, n) == q by {};
            self.drop_get(m1, x, q1, q);
            ren_get(m1.nodes[q1].ch, self.nodes[q].ch, x, n, self.nodes[s].pidx);
            assert ren(s, x, n) == i by {};
            m1.up_intro(i);
        }
    }

    pub(module) lemma drop_edge(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, i: int, e: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x) && 0 <= i && i < self.nodes.len() - 1
        requires self.nodes[src(i, x, self.nodes.len())].h > 0 && 0 <= e && e <= self.nodes[src(i, x, self.nodes.len())].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_ok(i, e)
    {
        let n = self.nodes.len();
        let s = src(i, x, n);
        self.drop_get(m1, x, i, s);
        assert self.model_ok(s) by {};
        self.inner_at(s);
        self.link_of(s, e);
        self.range_of(s, e);
        let c = self.nodes[s].ch[e];
        assert c != x by {};
        let c1 = ren(c, x, n);
        assert 0 <= c1 && c1 < n - 1 && src(c1, x, n) == c && ren(s, x, n) == i by {};
        ren_len(m1.nodes[i].ch, self.nodes[s].ch, x, n);
        ren_get(m1.nodes[i].ch, self.nodes[s].ch, x, n, e);
        self.drop_get(m1, x, c1, c);
        m1.link_intro(i, e, c1, self.nodes[s].edge[e]);
        m1.range_vals(
            i,
            e,
            c1,
            self.nodes[s].off,
            self.nodes[s].sz,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[s].len,
        );
        if e < self.nodes[s].len {
            self.next_of(s, e);
            self.link_of(s, e + 1);
            let d = self.nodes[s].ch[e + 1];
            assert d != x by {};
            let d1 = ren(d, x, n);
            assert 0 <= d1 && d1 < n - 1 && src(d1, x, n) == d by {};
            ren_get(m1.nodes[i].ch, self.nodes[s].ch, x, n, e + 1);
            self.drop_get(m1, x, d1, d);
            m1.next_vals(
                i,
                e,
                c1,
                d1,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[s].keys[e],
            );
        } else {
            m1.step_last(i, e);
        }
        m1.ok_parts(i, e);
    }

    pub(module) lemma drop_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, i: int, q: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x) && 0 <= i && i < self.nodes.len() - 1
        requires self.nodes[src(i, x, self.nodes.len())].h > 0 && 0 <= q && q <= self.nodes[src(i, x, self.nodes.len())].len + 1
        requires 0 <= self.nodes[src(i, x, self.nodes.len())].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures forall e in 0..q { m1.child_ok(i, e) }
        decreases q
    {
        self.drop_edge(m1, x, i, 0);
        if q > 0 {
            self.drop_edges(m1, x, i, q - 1);
            self.drop_edge(m1, x, i, q - 1);
        }
    }

    pub(module) lemma drop_ok(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, i: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x) && 0 <= i && i < self.nodes.len() - 1
        ensures m1.model_ok(i)
    {
        let n = self.nodes.len();
        let s = src(i, x, n);
        self.drop_get(m1, x, i, s);
        self.drop_get(m1, x, 0, 0);
        assert self.model_ok(s) by {};
        self.drop_up(m1, x, i);
        if self.nodes[s].h == 0 {
            self.leaf_same(m1, s, i);
            m1.model_intro_leaf(i);
        } else {
            self.inner_at(s);
            self.drop_edges(m1, x, i, self.nodes[s].len + 1);
            m1.inner_intro(i);
            m1.model_intro_inner(i);
        }
    }

    pub(module) lemma drop_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, q: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x) && 0 <= q && q <= self.nodes.len() - 1
        ensures forall i in 0..q { trigger(m1.model_ok(i)) }
        decreases q
    {
        if q > 0 {
            self.drop_all(m1, x, q - 1);
            self.drop_ok(m1, x, q - 1);
        }
    }

    pub(module) lemma drop_wf(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int)
        requires self.drop_rel(m1, x) && self.wf_but(x) && self.detached(x)
        ensures m1.model_wf() && m1.nodes.len() == self.nodes.len() - 1 && m1.gk == self.gk
        ensures m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && m1.nodes[0].h == self.nodes[0].h
    {
        self.drop_get(m1, x, 0, 0);
        self.drop_all(m1, x, self.nodes.len() - 1);
        assert m1.model_wf() by {};
    }

    pub(module) lemma drop_mk(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int)
        requires 0 < x && x < self.nodes.len()
        requires m1.nodes == self.nodes_drop(x, self.nodes.len(), self.nodes.len() - 1) && m1.gk == self.gk
        ensures self.drop_rel(m1, x)
    {
        let n = self.nodes.len();
        self.nodes_drop_len(x, n, n - 1);
        let mut i: int = 0;
        while i < n - 1
            invariant 0 <= i && i <= n - 1
            invariant forall q in 0..i {
                m1.nodes[q].ptr == self.nodes[src(q, x, n)].ptr && m1.nodes[q].h == self.nodes[src(q, x, n)].h && m1.nodes[q].len == self.nodes[src(
                    q,
                    x,
                    n,
                )].len && m1.nodes[q].keys == self.nodes[src(q, x, n)].keys && m1.nodes[q].edge == self.nodes[src(
                    q,
                    x,
                    n,
                )].edge && m1.nodes[q].off == self.nodes[src(q, x, n)].off && m1.nodes[q].sz == self.nodes[src(q, x, n)].sz && m1.nodes[q].pidx == self.nodes[src(
                    q,
                    x,
                    n,
                )].pidx && m1.nodes[q].par == ren(self.nodes[src(q, x, n)].par, x, n) && ren_all(
                    m1.nodes[q].ch,
                    self.nodes[src(q, x, n)].ch,
                    x,
                    n,
                )
            }
            decreases n - 1 - i
        {
            self.nodes_drop_get(x, n, n - 1, i);
            i += 1;
        }
    }

    pub(module) spec fn mg_g(self: &Model<E, K, V>, p: int, k: int) bool {
        let n = self.nodes.len();
        if p < 0 || p >= n || k < 0 || k >= self.nodes[p].len || self.nodes[p].ch.len() != self.nodes[p].len + 1 {
            return false;
        }
        if self.nodes[p].edge.len() != self.nodes[p].len + 1 || self.nodes[p].keys.len() != self.nodes[p].len {
            return false;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return 0 <= l && l < n && 0 <= r && r < n && l != r && l != p && r != p;
    }

    pub(module) spec fn mg_len_at(self: &Model<E, K, V>, p: int, k: int, i: int) int
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            self.pk(l, self.nodes[p].keys[k], r).len()
        } else if i == p {
            self.nodes[p].len - 1
        } else {
            self.nodes[i].len
        };
    }

    pub(module) spec fn mg_keys_at(self: &Model<E, K, V>, p: int, k: int, i: int) Seq<E>
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            self.pk(l, self.nodes[p].keys[k], r)
        } else if i == p {
            del::<E>(self.nodes[p].keys, k)
        } else {
            self.nodes[i].keys
        };
    }

    pub(module) spec fn mg_ch_at(self: &Model<E, K, V>, p: int, k: int, i: int) Seq<int>
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            self.nodes[l].ch.concat(self.nodes[r].ch)
        } else if i == p {
            del::<int>(self.nodes[p].ch, k + 1)
        } else {
            self.nodes[i].ch
        };
    }

    pub(module) spec fn mg_edge_at(self: &Model<E, K, V>, p: int, k: int, i: int) Seq<usize>
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            self.nodes[l].edge.concat(self.nodes[r].edge)
        } else if i == p {
            del::<usize>(self.nodes[p].edge, k + 1)
        } else {
            self.nodes[i].edge
        };
    }

    pub(module) spec fn mg_sz_at(self: &Model<E, K, V>, p: int, k: int, i: int) int
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            self.nodes[l].sz + 1 + self.nodes[r].sz
        } else {
            self.nodes[i].sz
        };
    }

    pub(module) spec fn mg_entry(self: &Model<E, K, V>, p: int, k: int, i: int) NodeModel<E, K, V>
        requires self.mg_g(p, k) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[i].ptr;
        nd.h = self.nodes[i].h;
        nd.len = self.mg_len_at(p, k, i);
        nd.keys = self.mg_keys_at(p, k, i);
        nd.edge = self.mg_edge_at(p, k, i);
        nd.par = mg_par(self.nodes[i].par, i, r, l);
        nd.pidx = mg_pidx(self.nodes[i].par, self.nodes[i].pidx, i, p, k, r, self.nodes[l].len);
        nd.ch = self.mg_ch_at(p, k, i);
        nd.off = self.nodes[i].off;
        nd.sz = self.mg_sz_at(p, k, i);
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_mg(self: &Model<E, K, V>, p: int, k: int, q: int) Seq<NodeModel<E, K, V>>
        requires self.mg_g(p, k) && 0 <= q && q <= self.nodes.len()
        decreases q
    {
        return if q == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_mg(p, k, q - 1).push(self.mg_entry(p, k, q - 1))
        };
    }

    pub(module) lemma nodes_mg_len(self: &Model<E, K, V>, p: int, k: int, q: int)
        requires self.mg_g(p, k) && 0 <= q && q <= self.nodes.len()
        ensures self.nodes_mg(p, k, q).len() == q
        decreases q
    {
        if q > 0 {
            self.nodes_mg_len(p, k, q - 1);
        }
    }

    pub(module) lemma nodes_mg_get(self: &Model<E, K, V>, p: int, k: int, q: int, i: int)
        requires self.mg_g(p, k) && 0 <= q && q <= self.nodes.len() && 0 <= i && i < q
        ensures self.nodes_mg(p, k, q).len() == q
        ensures self.nodes_mg(p, k, q)[i].ptr == self.nodes[i].ptr && self.nodes_mg(p, k, q)[i].h == self.nodes[i].h
        ensures self.nodes_mg(p, k, q)[i].off == self.nodes[i].off
        ensures self.nodes_mg(p, k, q)[i].len == self.mg_len_at(p, k, i)
        ensures self.nodes_mg(p, k, q)[i].keys == self.mg_keys_at(p, k, i)
        ensures self.nodes_mg(p, k, q)[i].ch == self.mg_ch_at(p, k, i)
        ensures self.nodes_mg(p, k, q)[i].edge == self.mg_edge_at(p, k, i)
        ensures self.nodes_mg(p, k, q)[i].sz == self.mg_sz_at(p, k, i)
        ensures self.nodes_mg(p, k, q)[i].par == mg_par(
            self.nodes[i].par,
            i,
            self.nodes[p].ch[k + 1],
            self.nodes[p].ch[k],
        )
        ensures self.nodes_mg(p, k, q)[i].pidx == mg_pidx(
            self.nodes[i].par,
            self.nodes[i].pidx,
            i,
            p,
            k,
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
        )
        decreases q
    {
        self.nodes_mg_len(p, k, q - 1);
        if i < q - 1 {
            self.nodes_mg_get(p, k, q - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_mg(p, k, q)[q - 1], self.mg_entry(p, k, q - 1));
        }
    }

    @opaque
    pub(module) spec fn mg_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int) bool {
        let n = self.nodes.len();
        if !self.mg_g(p, k) || self.nodes[p].h <= 0 || m1.nodes.len() != n {
            return false;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        if s.len() > CAPACITY as int {
            return false;
        }
        return self.model_wf() && self.same_ptrs_hs(m1) && m1.gk == self.gk && forall i in 0..n {
            m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].len == self.mg_len_at(p, k, i) && m1.nodes[i].keys == self.mg_keys_at(
                p,
                k,
                i,
            ) && m1.nodes[i].ch == self.mg_ch_at(p, k, i) && m1.nodes[i].edge == self.mg_edge_at(p, k, i) && m1.nodes[i].sz == self.mg_sz_at(
                p,
                k,
                i,
            ) && m1.nodes[i].par == mg_par(self.nodes[i].par, i, r, l) && m1.nodes[i].pidx == mg_pidx(
                self.nodes[i].par,
                self.nodes[i].pidx,
                i,
                p,
                k,
                r,
                self.nodes[l].len,
            )
        };
    }

    pub(module) lemma mg_rel_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.model_wf() && self.mg_g(p, k) && self.nodes[p].h > 0 && self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        requires self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len() <= CAPACITY as int
        requires forall i in 0..self.nodes.len() {
            m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].len == self.mg_len_at(p, k, i) && m1.nodes[i].keys == self.mg_keys_at(
                p,
                k,
                i,
            ) && m1.nodes[i].ch == self.mg_ch_at(p, k, i) && m1.nodes[i].edge == self.mg_edge_at(p, k, i) && m1.nodes[i].sz == self.mg_sz_at(
                p,
                k,
                i,
            ) && m1.nodes[i].par == mg_par(self.nodes[i].par, i, self.nodes[p].ch[k + 1], self.nodes[p].ch[k]) && m1.nodes[i].pidx == mg_pidx(
                self.nodes[i].par,
                self.nodes[i].pidx,
                i,
                p,
                k,
                self.nodes[p].ch[k + 1],
                self.nodes[self.nodes[p].ch[k]].len,
            )
        }
        ensures self.mg_rel(m1, p, k)
    {}

    pub(module) lemma mg_intro(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.model_wf() && self.mg_g(p, k) && self.nodes[p].h > 0
        requires self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len() <= CAPACITY as int
        requires m1.nodes == self.nodes_mg(p, k, self.nodes.len()) && m1.gk == self.gk
        ensures self.mg_rel(m1, p, k)
    {
        let n = self.nodes.len();
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.nodes_mg_len(p, k, n);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall q in 0..i { m1.nodes[q].ptr == self.nodes[q].ptr && m1.nodes[q].h == self.nodes[q].h }
            invariant forall q in 0..i {
                m1.nodes[q].off == self.nodes[q].off && m1.nodes[q].len == self.mg_len_at(p, k, q) && m1.nodes[q].keys == self.mg_keys_at(
                    p,
                    k,
                    q,
                ) && m1.nodes[q].ch == self.mg_ch_at(p, k, q) && m1.nodes[q].edge == self.mg_edge_at(p, k, q) && m1.nodes[q].sz == self.mg_sz_at(
                    p,
                    k,
                    q,
                ) && m1.nodes[q].par == mg_par(self.nodes[q].par, q, r, l) && m1.nodes[q].pidx == mg_pidx(
                    self.nodes[q].par,
                    self.nodes[q].pidx,
                    q,
                    p,
                    k,
                    r,
                    self.nodes[l].len,
                )
            }
            decreases n - i
        {
            self.nodes_mg_get(p, k, n, i);
            i += 1;
        }
        self.same_ptrs_hs_in(m1);
        self.mg_rel_in(m1, p, k);
    }

    pub(module) lemma mg_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures self.model_wf() && self.mg_g(p, k) && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 0
        ensures self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].edge.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len
        ensures 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len() && 0 <= self.nodes[p].ch[k + 1] && self.nodes[p].ch[k + 1] < self.nodes.len()
        ensures self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
    {}

    pub(module) lemma mg_nodes(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures self.same_ptrs_hs(m1) && self.same_ptrs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
    {
        self.same_ptrs_hs_ptrs(m1);
    }

    pub(module) lemma mg_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off
        ensures m1.nodes[i].len == self.mg_len_at(p, k, i) && m1.nodes[i].keys == self.mg_keys_at(p, k, i)
        ensures m1.nodes[i].ch == self.mg_ch_at(p, k, i) && m1.nodes[i].edge == self.mg_edge_at(p, k, i)
        ensures m1.nodes[i].sz == self.mg_sz_at(p, k, i)
        ensures m1.nodes[i].par == mg_par(self.nodes[i].par, i, self.nodes[p].ch[k + 1], self.nodes[p].ch[k])
        ensures m1.nodes[i].pidx == mg_pidx(
            self.nodes[i].par,
            self.nodes[i].pidx,
            i,
            p,
            k,
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
        )
    {
        self.same_ptrs_hs_at(m1, i);
    }

    pub(module) lemma mg_open(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>)
        requires self.mg_rel(m1, p, k)
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        requires l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1] && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires s == self.pk(l, self.nodes[p].keys[k], r)
        ensures s.len() <= CAPACITY as int && self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[l].ptr == self.nodes[l].ptr && m1.nodes[l].h == self.nodes[l].h && m1.nodes[l].off == self.nodes[l].off
        ensures m1.nodes[p].ptr == self.nodes[p].ptr && m1.nodes[p].h == self.nodes[p].h && m1.nodes[p].off == self.nodes[p].off
        ensures m1.nodes[r].ptr == self.nodes[r].ptr && m1.nodes[r].h == self.nodes[r].h && m1.nodes[r].off == self.nodes[r].off
        ensures m1.nodes[0].h == self.nodes[0].h && m1.nodes[0].off == self.nodes[0].off
        ensures m1.nodes[l].len == s.len() && m1.nodes[p].len == self.nodes[p].len - 1
        ensures m1.nodes[l].keys == s && m1.nodes[p].keys == del::<E>(self.nodes[p].keys, k)
        ensures m1.nodes[l].ch == self.nodes[l].ch.concat(self.nodes[r].ch) && m1.nodes[p].ch == del::<int>(
            self.nodes[p].ch,
            k + 1,
        )
        ensures m1.nodes[l].edge == self.nodes[l].edge.concat(self.nodes[r].edge) && m1.nodes[p].edge == del::<usize>(
            self.nodes[p].edge,
            k + 1,
        )
        ensures m1.nodes[l].sz == self.nodes[l].sz + 1 + self.nodes[r].sz && m1.nodes[p].sz == self.nodes[p].sz
    {
        self.mg_get(m1, p, k, l);
        self.mg_get(m1, p, k, p);
        self.mg_get(m1, p, k, r);
        self.mg_get(m1, p, k, 0);
    }

    pub(module) lemma mg_link(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len()
        ensures 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        ensures 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off
        ensures m1.nodes[i].par == mg_par(self.nodes[i].par, i, self.nodes[p].ch[k + 1], self.nodes[p].ch[k])
        ensures m1.nodes[i].pidx == mg_pidx(
            self.nodes[i].par,
            self.nodes[i].pidx,
            i,
            p,
            k,
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
        )
    {
        self.mg_get(m1, p, k, i);
    }

    pub(module) lemma mg_pos(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1]
        ensures m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx && self.nodes[i].par != self.nodes[p].ch[k + 1] || self.nodes[i].par == self.nodes[p].ch[k + 1] && self.nodes[self.nodes[p].ch[k + 1]].h > 0 && m1.nodes[i].par == self.nodes[p].ch[k] && self.nodes[self.nodes[p].ch[k]].len + 1 <= m1.nodes[i].pidx && m1.nodes[i].pidx < self.nodes[self.nodes[p].ch[k]].len + self.nodes[self.nodes[p].ch[k + 1]].len + 2 || self.nodes[i].par == p && m1.nodes[i].par == p && k + 1 <= m1.nodes[i].pidx && m1.nodes[i].pidx < self.nodes[p].len
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.pair_of(p, k, l, r);
        self.par_range(i);
        self.keys_len(i);
        self.mg_link(m1, p, k, i);
        if self.nodes[i].par == r {
            self.kid_lens(r, r);
        }
        mgp_case(
            self.nodes[i].par,
            self.nodes[i].pidx,
            i,
            p,
            k,
            r,
            l,
            self.nodes[l].len,
            self.nodes[r].len,
            self.nodes[p].len,
            m1.nodes[i].par,
            m1.nodes[i].pidx,
            self.nodes[r].h,
        );
    }

    pub(module) lemma drop_par(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, q: int)
        requires self.drop_rel(m1, x) && q != x
        ensures m1.mparent(ren(q, x, self.nodes.len())) == self.mparent(q)
    {
        let n = self.nodes.len();
        if 0 <= q && q < n {
            let j = ren(q, x, n);
            self.drop_get(m1, x, j, src(j, x, n));
        } else {
            self.drop_get(m1, x, 0, src(0, x, n));
        }
    }

    pub(module) lemma pair_of(self: &Model<E, K, V>, p: int, k: int, l: int, r: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 0
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        ensures 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        ensures l != r && l != p && r != p && l != 0 && r != 0 && self.nodes[l].h == self.nodes[p].h - 1 && self.nodes[r].h == self.nodes[p].h - 1
        ensures self.nodes[l].par == p && self.nodes[r].par == p && self.nodes[l].pidx == k && self.nodes[r].pidx == k + 1
        ensures self.nodes[p].off <= self.nodes[l].off && (k > 0 || self.nodes[l].off == self.nodes[p].off) && 0 <= self.nodes[l].sz && 0 <= self.nodes[r].sz
        ensures self.nodes[r].off == self.nodes[l].off + self.nodes[l].sz + 1 && self.nodes[r].off + self.nodes[r].sz <= self.nodes[p].off + self.nodes[p].sz
        ensures k + 1 < self.nodes[p].len || self.nodes[r].off + self.nodes[r].sz == self.nodes[p].off + self.nodes[p].sz
        ensures self.nodes[l].off + self.nodes[l].sz < self.gk.len() && self.gk[self.nodes[l].off + self.nodes[l].sz] == self.nodes[p].keys[k]
        ensures self.nodes[l].len >= 0 && self.nodes[r].len >= 0 && self.nodes[l].keys.len() == self.nodes[l].len && self.nodes[r].keys.len() == self.nodes[r].len
        ensures 0 <= self.nodes[l].off && self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len
    {
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, k);
        self.link_of(p, k + 1);
        self.range_of(p, k);
        self.range_of(p, k + 1);
        self.next_of(p, k);
        self.wf_at(l);
        self.wf_at(r);
        self.root_par();
    }

    pub(module) lemma pk_at(self: &Model<E, K, V>, l: int, x: E, r: int, s: Seq<E>)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(l, x, r)
        ensures s.len() == self.nodes[l].keys.len() + 1 + self.nodes[r].keys.len() && s[self.nodes[l].keys.len()] == x
        ensures forall q in 0..self.nodes[l].keys.len() { s[q] == self.nodes[l].keys[q] }
        ensures forall q in 0..self.nodes[r].keys.len() { s[self.nodes[l].keys.len() + 1 + q] == self.nodes[r].keys[q] }
    {
        self.pk_def(l, x, r);
        run3_at::<E>(self.nodes[l].keys, x, self.nodes[r].keys, s);
    }

    pub(module) lemma pk_lo(self: &Model<E, K, V>, l: int, x: E, r: int, s: Seq<E>, q: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(l, x, r) && 0 <= q && q < self.nodes[l].keys.len()
        ensures s[q] == self.nodes[l].keys[q]
    {
        self.pk_at(l, x, r, s);
    }

    pub(module) lemma pk_mid(self: &Model<E, K, V>, l: int, x: E, r: int, s: Seq<E>, q: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(l, x, r) && q == self.nodes[l].keys.len()
        ensures s[q] == x && s.len() == self.nodes[l].keys.len() + 1 + self.nodes[r].keys.len()
    {
        self.pk_at(l, x, r, s);
    }

    pub(module) lemma pk_hi(self: &Model<E, K, V>, l: int, x: E, r: int, s: Seq<E>, j: int, q: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(l, x, r)
        requires 0 <= j && j < self.nodes[r].keys.len() && q == self.nodes[l].keys.len() + 1 + j
        ensures s[q] == self.nodes[r].keys[j] && s.len() == self.nodes[l].keys.len() + 1 + self.nodes[r].keys.len()
    {
        self.pk_at(l, x, r, s);
    }

    pub(module) lemma mg_up_r(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 < i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1] && self.nodes[i].par == self.nodes[p].ch[k + 1]
        ensures m1.up_ok(i)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_link(m1, p, k, i);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        let e = self.nodes[i].pidx;
        assert self.nodes[l].h > 0 by {};
        self.wf_at(l);
        self.inner_at(l);
        self.child_at(l, 0);
        self.mg_get(m1, p, k, i);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, e, e + self.nodes[l].len + 1);
        mgp_r(r, e, i, p, k, r, l, self.nodes[l].len);
        m1.up_intro(i);
    }

    pub(module) lemma mg_up_p(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 < i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1] && self.nodes[i].par == p
        ensures m1.up_ok(i)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_link(m1, p, k, i);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        let e = self.nodes[i].pidx;
        assert e != k + 1 by {};
        if e <= k {
            del_lo::<int>(self.nodes[p].ch, k + 1, e);
            mgp_o(p, e, i, p, k, r, l, self.nodes[l].len);
        } else {
            del_hi::<int>(self.nodes[p].ch, k + 1, e - 1);
            mgp_p(p, e, i, p, k, r, l, self.nodes[l].len);
        }
        m1.up_intro(i);
    }

    pub(module) lemma mg_up_o(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1]
        requires self.nodes[i].par != p && self.nodes[i].par != self.nodes[p].ch[k + 1]
        ensures m1.up_ok(i)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_link(m1, p, k, i);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        mgp_o(self.nodes[i].par, self.nodes[i].pidx, i, p, k, r, l, self.nodes[l].len);
        if i == 0 {
            assert self.nodes[i].par == -1 by {};
            m1.up_root(i);
        } else {
            self.up_of(i);
            let q = self.nodes[i].par;
            let e = self.nodes[i].pidx;
            if q == l {
                cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, e);
            } else {
                self.mg_get(m1, p, k, q);
            }
            m1.up_intro(i);
        }
    }

    pub(module) lemma mg_up(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1]
        ensures m1.up_ok(i)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.pair_of(p, k, l, r);
        if self.nodes[i].par == p && i != 0 {
            self.mg_up_p(m1, p, k, i);
        } else if self.nodes[i].par == r && i != 0 {
            self.mg_up_r(m1, p, k, i);
        } else {
            self.wf_at(0);
            self.root_par();
            self.mg_up_o(m1, p, k, i);
        }
    }

    pub(module) lemma mg_pe_lo(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, e: int)
        requires self.mg_rel(m1, p, k) && 0 <= e && e < k
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, e) && m1.child_range(p, e) && m1.child_step(p, e)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, e);
        self.range_of(p, e);
        self.next_of(p, e);
        let c = self.nodes[p].ch[e];
        let d = self.nodes[p].ch[e + 1];
        del_lo::<int>(self.nodes[p].ch, k + 1, e);
        del_lo::<int>(self.nodes[p].ch, k + 1, e + 1);
        del_lo::<usize>(self.nodes[p].edge, k + 1, e);
        del_lo::<E>(self.nodes[p].keys, k, e);
        self.mg_link(m1, p, k, c);
        mgp_o(p, e, c, p, k, r, l, self.nodes[l].len);
        self.mg_get(m1, p, k, c);
        self.mg_get(m1, p, k, d);
        m1.link_intro(p, e, c, self.nodes[p].edge[e]);
        m1.range_vals(
            p,
            e,
            c,
            self.nodes[p].off,
            self.nodes[p].sz,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[p].len - 1,
        );
        m1.next_vals(
            p,
            e,
            c,
            d,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[c].off + self.nodes[c].sz,
            self.nodes[p].keys[e],
        );
    }

    pub(module) lemma mg_pe_k(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, k) && m1.child_range(p, k) && m1.child_step(p, k)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, k);
        del_lo::<int>(self.nodes[p].ch, k + 1, k);
        del_lo::<usize>(self.nodes[p].edge, k + 1, k);
        del_len::<E>(self.nodes[p].keys, k);
        self.mg_link(m1, p, k, l);
        mgp_o(p, k, l, p, k, r, l, self.nodes[l].len);
        m1.link_intro(p, k, l, self.nodes[p].edge[k]);
        let sz = self.nodes[l].sz + 1 + self.nodes[r].sz;
        m1.range_vals(p, k, l, self.nodes[p].off, self.nodes[p].sz, self.nodes[l].off, sz, self.nodes[p].len - 1);
        if k + 1 < self.nodes[p].len {
            self.next_of(p, k + 1);
            self.link_of(p, k + 2);
            let d = self.nodes[p].ch[k + 2];
            self.mg_get(m1, p, k, d);
            del_hi::<int>(self.nodes[p].ch, k + 1, k + 1);
            del_hi::<E>(self.nodes[p].keys, k, k);
            m1.next_vals(
                p,
                k,
                l,
                d,
                self.nodes[l].off,
                sz,
                self.nodes[r].off + self.nodes[r].sz,
                self.nodes[p].keys[k + 1],
            );
        } else {
            m1.step_last(p, k);
        }
    }

    pub(module) lemma mg_pe_hi(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, e: int)
        requires self.mg_rel(m1, p, k) && k < e && e < self.nodes[p].len
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, e) && m1.child_range(p, e) && m1.child_step(p, e)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, e + 1);
        self.range_of(p, e + 1);
        let c = self.nodes[p].ch[e + 1];
        del_hi::<int>(self.nodes[p].ch, k + 1, e);
        del_hi::<usize>(self.nodes[p].edge, k + 1, e);
        del_len::<E>(self.nodes[p].keys, k);
        self.mg_link(m1, p, k, c);
        mgp_p(p, e + 1, c, p, k, r, l, self.nodes[l].len);
        self.mg_get(m1, p, k, c);
        m1.link_intro(p, e, c, self.nodes[p].edge[e + 1]);
        m1.range_vals(
            p,
            e,
            c,
            self.nodes[p].off,
            self.nodes[p].sz,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[p].len - 1,
        );
        if e + 1 < self.nodes[p].len {
            self.next_of(p, e + 1);
            self.link_of(p, e + 2);
            let d = self.nodes[p].ch[e + 2];
            self.mg_get(m1, p, k, d);
            del_hi::<int>(self.nodes[p].ch, k + 1, e + 1);
            del_hi::<E>(self.nodes[p].keys, k, e);
            m1.next_vals(
                p,
                e,
                c,
                d,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[p].keys[e + 1],
            );
        } else {
            m1.step_last(p, e);
        }
    }

    pub(module) lemma mg_pes(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, q: int)
        requires self.mg_rel(m1, p, k) && 0 <= q && q <= self.nodes[p].len
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures forall e in 0..q { m1.child_ok(p, e) }
        decreases q
    {
        self.mg_pe_k(m1, p, k);
        if q > 0 {
            self.mg_pes(m1, p, k, q - 1);
            let e = q - 1;
            if e < k {
                self.mg_pe_lo(m1, p, k, e);
            } else if e > k {
                self.mg_pe_hi(m1, p, k, e);
            }
            m1.ok_parts(p, e);
        }
    }

    pub(module) lemma mg_p(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures m1.model_ok(p) && m1.nodes[p].len == self.nodes[p].len - 1
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_pes(m1, p, k, self.nodes[p].len);
        self.mg_up(m1, p, k, p);
        self.wf_at(p);
        m1.inner_intro(p);
        m1.model_intro_inner(p);
    }

    pub(module) lemma mg_lf(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h == 0
        ensures m1.model_ok(self.nodes[p].ch[k])
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_leaves(p, k, l, r, s);
        run_eq::<E>(self.gk, m1.gk, self.nodes[l].off, s);
        m1.leaf_vals(l, s, self.nodes[l].off);
        self.mg_up(m1, p, k, l);
        self.root_par();
        m1.model_intro_leaf(l);
    }

    pub(module) lemma mg_le_lnk(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, e: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= e && e <= self.nodes[self.nodes[p].ch[k]].len
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_link(self.nodes[p].ch[k], e)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.wf_at(l);
        self.wf_at(r);
        self.inner_at(l);
        self.inner_at(r);
        self.child_at(l, 0);
        self.child_at(r, 0);
        self.link_of(l, e);
        let c = self.nodes[l].ch[e];
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, e);
        cat_lo::<usize>(self.nodes[l].edge, self.nodes[r].edge, e);
        self.mg_link(m1, p, k, c);
        mgp_o(l, e, c, p, k, r, l, self.nodes[l].len);
        m1.link_intro(l, e, c, self.nodes[l].edge[e]);
    }

    pub(module) lemma mg_le_lo(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, e: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= e && e <= self.nodes[self.nodes[p].ch[k]].len
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_range(self.nodes[p].ch[k], e) && (e == self.nodes[self.nodes[p].ch[k]].len || m1.child_step(
            self.nodes[p].ch[k],
            e,
        ))
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.wf_at(l);
        self.wf_at(r);
        self.inner_at(l);
        self.inner_at(r);
        self.child_at(l, 0);
        self.child_at(r, 0);
        self.range_of(l, e);
        self.link_of(l, e);
        let c = self.nodes[l].ch[e];
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, e);
        self.mg_get(m1, p, k, c);
        let sz = self.nodes[l].sz + 1 + self.nodes[r].sz;
        m1.range_vals(l, e, c, self.nodes[l].off, sz, self.nodes[c].off, self.nodes[c].sz, s.len());
        if e < self.nodes[l].len {
            self.next_of(l, e);
            let d = self.nodes[l].ch[e + 1];
            self.mg_get(m1, p, k, d);
            cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, e + 1);
            self.pk_lo(l, self.nodes[p].keys[k], r, s, e);
            m1.next_vals(
                l,
                e,
                c,
                d,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[l].keys[e],
            );
        }
    }

    pub(module) lemma pair_mid(self: &Model<E, K, V>, p: int, k: int, l: int, r: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        ensures self.nodes[l].ch.len() == self.nodes[l].len + 1 && self.nodes[r].ch.len() == self.nodes[r].len + 1
        ensures self.nodes[l].edge.len() == self.nodes[l].len + 1 && self.nodes[r].edge.len() == self.nodes[r].len + 1
        ensures 0 <= self.nodes[l].ch[self.nodes[l].len] && self.nodes[l].ch[self.nodes[l].len] < self.nodes.len() && self.nodes[l].ch[self.nodes[l].len] != l
        ensures self.nodes[self.nodes[l].ch[self.nodes[l].len]].off + self.nodes[self.nodes[l].ch[self.nodes[l].len]].sz == self.nodes[l].off + self.nodes[l].sz
        ensures 0 <= self.nodes[r].ch[0] && self.nodes[r].ch[0] < self.nodes.len() && self.nodes[self.nodes[r].ch[0]].off == self.nodes[r].off
    {
        self.pair_of(p, k, l, r);
        self.wf_at(l);
        self.wf_at(r);
        self.inner_at(l);
        self.inner_at(r);
        self.link_of(l, self.nodes[l].len);
        self.range_of(l, self.nodes[l].len);
        self.link_of(r, 0);
        self.range_of(r, 0);
    }

    pub(module) lemma mg_le_mid(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_step(self.nodes[p].ch[k], self.nodes[self.nodes[p].ch[k]].len)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        let e = self.nodes[l].len;
        let c = self.nodes[l].ch[e];
        let d = self.nodes[r].ch[0];
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, e);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, 0, e + 1);
        self.mg_get(m1, p, k, c);
        self.mg_get(m1, p, k, d);
        m1.next_vals(
            l,
            e,
            c,
            d,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[l].off + self.nodes[l].sz,
            self.nodes[p].keys[k],
        );
    }

    pub(module) lemma mg_le_hnk(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, j: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= j && j <= self.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_link(self.nodes[p].ch[k], self.nodes[self.nodes[p].ch[k]].len + 1 + j)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.wf_at(l);
        self.wf_at(r);
        self.inner_at(l);
        self.inner_at(r);
        self.child_at(l, 0);
        self.child_at(r, 0);
        self.link_of(r, j);
        let e = self.nodes[l].len + 1 + j;
        let c = self.nodes[r].ch[j];
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j, e);
        cat_hi::<usize>(self.nodes[l].edge, self.nodes[r].edge, j, e);
        self.mg_link(m1, p, k, c);
        mgp_r(r, j, c, p, k, r, l, self.nodes[l].len);
        m1.link_intro(l, e, c, self.nodes[r].edge[j]);
    }

    pub(module) lemma mg_le_hi(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, j: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= j && j <= self.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_range(self.nodes[p].ch[k], self.nodes[self.nodes[p].ch[k]].len + 1 + j)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.wf_at(l);
        self.wf_at(r);
        self.inner_at(l);
        self.inner_at(r);
        self.child_at(l, 0);
        self.child_at(r, 0);
        self.link_of(r, j);
        self.range_of(r, j);
        let e = self.nodes[l].len + 1 + j;
        let c = self.nodes[r].ch[j];
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j, e);
        self.mg_get(m1, p, k, c);
        let sz = self.nodes[l].sz + 1 + self.nodes[r].sz;
        assert self.nodes[l].off + sz == self.nodes[r].off + self.nodes[r].sz by {};
        m1.range_vals(l, e, c, self.nodes[l].off, sz, self.nodes[c].off, self.nodes[c].sz, s.len());
    }

    pub(module) lemma mg_le_hs(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, j: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= j && j <= self.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_step(self.nodes[p].ch[k], self.nodes[self.nodes[p].ch[k]].len + 1 + j)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        let e = self.nodes[l].len + 1 + j;
        if j < self.nodes[r].len {
            self.wf_at(r);
            self.inner_at(r);
            self.link_of(r, j);
            self.next_of(r, j);
            let c = self.nodes[r].ch[j];
            let d = self.nodes[r].ch[j + 1];
            cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j, e);
            cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j + 1, e + 1);
            self.mg_get(m1, p, k, c);
            self.mg_get(m1, p, k, d);
            self.pk_hi(l, self.nodes[p].keys[k], r, s, j, e);
            m1.next_vals(
                l,
                e,
                c,
                d,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[r].keys[j],
            );
        } else {
            m1.step_last(l, e);
        }
    }

    pub(module) lemma mg_les(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, q: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0 && 0 <= q && q <= m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures forall e in 0..q { m1.child_ok(self.nodes[p].ch[k], e) }
        decreases q
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.mg_le_lo(m1, p, k, 0);
        if q > 0 {
            self.mg_les(m1, p, k, q - 1);
            let e = q - 1;
            if e <= self.nodes[l].len {
                self.mg_le_lnk(m1, p, k, e);
                self.mg_le_lo(m1, p, k, e);
                if e == self.nodes[l].len {
                    self.mg_le_mid(m1, p, k);
                }
            } else {
                self.mg_le_hnk(m1, p, k, e - self.nodes[l].len - 1);
                self.mg_le_hi(m1, p, k, e - self.nodes[l].len - 1);
                self.mg_le_hs(m1, p, k, e - self.nodes[l].len - 1);
            }
            m1.ok_parts(l, e);
        }
    }

    pub(module) lemma mg_li(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k) && self.nodes[self.nodes[p].ch[k]].h > 0
        ensures m1.model_ok(self.nodes[p].ch[k])
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_les(m1, p, k, s.len() + 1);
        m1.inner_intro(l);
        self.mg_up(m1, p, k, l);
        self.wf_at(l);
        self.wf_at(p);
        self.root_par();
        m1.model_intro_inner(l);
    }

    pub(module) lemma mg_kids(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int, q: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != p && i != self.nodes[p].ch[k + 1] && self.inner_ok(
            i,
        )
        requires 0 <= q && q <= self.nodes[i].len + 1
        ensures forall e in 0..q {
            e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
        }
        decreases q
    {
        if q > 0 {
            self.mg_kids(m1, p, k, i, q - 1);
            self.mg_kid(m1, p, k, i, q - 1);
        }
    }

    pub(module) lemma mg_kid(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int, e: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != p && i != self.nodes[p].ch[k + 1] && self.inner_ok(
            i,
        )
        requires 0 <= e && e <= self.nodes[i].len
        ensures e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.link_of(i, e);
        let c = self.nodes[i].ch[e];
        self.mg_get(m1, p, k, c);
        mgp_o(i, e, c, p, k, r, l, self.nodes[l].len);
    }

    pub(module) lemma mg_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len()
        requires i != p && i != self.nodes[p].ch[k] && i != self.nodes[p].ch[k + 1]
        ensures m1.model_ok(i)
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.wf_at(i);
        self.mg_get(m1, p, k, i);
        if self.nodes[i].h > 0 {
            self.inner_at(i);
            self.mg_kids(m1, p, k, i, self.nodes[i].len + 1);
        }
        self.mg_up(m1, p, k, i);
        self.ok_up(m1, i);
    }

    pub(module) lemma mg_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, i: int)
        requires self.mg_rel(m1, p, k) && 0 <= i && i < self.nodes.len() && i != self.nodes[p].ch[k + 1]
        ensures m1.model_ok(i)
    {
        self.mg_in(m1, p, k);
        self.pair_of(p, k, self.nodes[p].ch[k], self.nodes[p].ch[k + 1]);
        if i == p {
            self.mg_p(m1, p, k);
        } else if i == self.nodes[p].ch[k] {
            if self.nodes[i].h == 0 {
                self.mg_lf(m1, p, k);
            } else {
                self.mg_li(m1, p, k);
            }
        } else {
            self.mg_other(m1, p, k, i);
        }
    }

    pub(module) lemma mg_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, x: int, q: int)
        requires self.mg_rel(m1, p, k) && 0 <= q && q <= self.nodes.len() && 0 <= p && p < self.nodes.len()
        requires 0 <= k && k + 1 < self.nodes[p].ch.len() && x == self.nodes[p].ch[k + 1]
        ensures forall i in 0..q { i == x || trigger(m1.model_ok(i)) }
        decreases q
    {
        self.mg_in(m1, p, k);
        if q > 0 {
            self.mg_all(m1, p, k, x, q - 1);
            if q - 1 != x {
                self.mg_node(m1, p, k, q - 1);
            }
        }
    }

    pub(module) lemma mg_detached(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures m1.detached(self.nodes[p].ch[k + 1])
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_off(m1, p, k, m1.nodes.len());
        self.mg_link(m1, p, k, r);
        assert m1.nodes[r].par == -1 by {};
        m1.detached_intro(r);
    }

    pub(module) lemma mg_off(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, q: int)
        requires self.mg_rel(m1, p, k) && 0 <= q && q <= self.nodes.len()
        ensures forall i in 0..q { i == self.nodes[p].ch[k + 1] || m1.nodes[i].par != self.nodes[p].ch[k + 1] }
        decreases q
    {
        self.mg_in(m1, p, k);
        if q > 0 {
            self.mg_off(m1, p, k, q - 1);
            let i = q - 1;
            let l = self.nodes[p].ch[k];
            let r = self.nodes[p].ch[k + 1];
            self.pair_of(p, k, l, r);
            self.mg_link(m1, p, k, i);
            if i != r {
                if self.nodes[i].par == r {
                    mgp_r(r, self.nodes[i].pidx, i, p, k, r, l, self.nodes[l].len);
                } else {
                    assert m1.nodes[i].par == self.nodes[i].par by {};
                }
            }
        }
    }

    pub(module) lemma mg_wf(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int)
        requires self.mg_rel(m1, p, k)
        ensures m1.wf_but(self.nodes[p].ch[k + 1])
        ensures m1.detached(self.nodes[p].ch[k + 1])
        ensures m1.gk == self.gk && m1.nodes.len() == self.nodes.len()
        ensures m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && self.same_ptrs_hs(m1) && self.nodes[p].ch[k + 1] != 0
    {
        self.mg_in(m1, p, k);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.mg_open(m1, p, k, l, r, s);
        self.pair_of(p, k, l, r);
        self.mg_all(m1, p, k, r, m1.nodes.len());
        m1.wf_but_intro(r);
        self.mg_detached(m1, p, k);
        self.mg_get(m1, p, k, 0);
    }

    pub(module) lemma ok_gen(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i) && m1.up_ok(i)
        requires m1.nodes.len() == self.nodes.len() && m1.gk == self.gk && m1.nodes[i].h == self.nodes[i].h && self.nodes[i].h <= m1.nodes[0].h
        requires m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        requires self.nodes[i].h > 0 ==> forall e in 0..self.nodes[i].len + 1 { self.kid_same(m1, i, e) }
        ensures m1.model_ok(i)
    {
        if self.nodes[i].h == 0 {
            self.leaf_same(m1, i, i);
            m1.model_intro_leaf(i);
        } else {
            self.inner_at(i);
            self.gen_edges(m1, i, self.nodes[i].len + 1);
            m1.inner_intro(i);
            m1.model_intro_inner(i);
        }
    }

    pub(module) spec fn kid_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, e: int) bool {
        if i < 0 || i >= self.nodes.len() || e < 0 || e >= self.nodes[i].ch.len() {
            return true;
        }
        let c = self.nodes[i].ch[e];
        return c < 0 || c >= self.nodes.len() || c < m1.nodes.len() && m1.nodes[c].ptr == self.nodes[c].ptr && m1.nodes[c].h == self.nodes[c].h && m1.nodes[c].off == self.nodes[c].off && m1.nodes[c].sz == self.nodes[c].sz && m1.nodes[c].par == self.nodes[c].par && m1.nodes[c].pidx == self.nodes[c].pidx;
    }

    pub(module) lemma gen_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, q: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= q && q <= self.nodes[i].len + 1
        requires m1.nodes.len() == self.nodes.len() && m1.gk == self.gk && m1.nodes[i].h == self.nodes[i].h
        requires m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        requires forall e in 0..self.nodes[i].len + 1 { self.kid_same(m1, i, e) }
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures forall e in 0..q { m1.child_ok(i, e) }
        decreases q
    {
        self.child_at(i, 0);
        if q > 0 {
            self.gen_edges(m1, i, q - 1);
            self.gen_edge(m1, i, q - 1);
        }
    }

    pub(module) lemma gen_edge(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        requires m1.nodes.len() == self.nodes.len() && m1.gk == self.gk && m1.nodes[i].h == self.nodes[i].h
        requires m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        requires forall e1 in 0..self.nodes[i].len + 1 { self.kid_same(m1, i, e1) }
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_ok(i, e)
    {
        self.link_of(i, e);
        self.range_of(i, e);
        let c = self.nodes[i].ch[e];
        assert self.kid_same(m1, i, e) by {};
        m1.link_intro(i, e, c, self.nodes[i].edge[e]);
        m1.range_vals(
            i,
            e,
            c,
            self.nodes[i].off,
            self.nodes[i].sz,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[i].len,
        );
        if e < self.nodes[i].len {
            self.next_of(i, e);
            self.link_of(i, e + 1);
            let d = self.nodes[i].ch[e + 1];
            assert self.kid_same(m1, i, e + 1) by {};
            m1.next_vals(
                i,
                e,
                c,
                d,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[i].keys[e],
            );
        } else {
            m1.step_last(i, e);
        }
        m1.ok_parts(i, e);
    }

    pub(module) spec fn sh_entry(self: &Model<E, K, V>, c: int, i: int) NodeModel<E, K, V>
        requires 0 <= c && c < self.nodes.len() && 0 <= i && i < self.nodes.len()
    {
        let s = if i == 0 {
            c
        } else {
            i
        };
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[s].ptr;
        nd.h = self.nodes[s].h;
        nd.len = self.nodes[s].len;
        nd.keys = self.nodes[s].keys;
        nd.edge = self.nodes[s].edge;
        nd.par = sh_par(self.nodes[i].par, i, c);
        nd.pidx = if i == 0 {
            0
        } else {
            self.nodes[i].pidx
        };
        nd.ch = self.nodes[s].ch;
        nd.off = self.nodes[s].off;
        nd.sz = self.nodes[s].sz;
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_sh(self: &Model<E, K, V>, c: int, q: int) Seq<NodeModel<E, K, V>>
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q <= self.nodes.len()
        decreases q
    {
        return if q == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_sh(c, q - 1).push(self.sh_entry(c, q - 1))
        };
    }

    pub(module) lemma nodes_sh_len(self: &Model<E, K, V>, c: int, q: int)
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q <= self.nodes.len()
        ensures self.nodes_sh(c, q).len() == q
        decreases q
    {
        if q > 0 {
            self.nodes_sh_len(c, q - 1);
        }
    }

    pub(module) lemma nodes_sh_get(self: &Model<E, K, V>, c: int, q: int, i: int)
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q <= self.nodes.len() && 0 <= i && i < q
        ensures self.nodes_sh(c, q).len() == q
        ensures self.nodes_sh(c, q)[i].par == sh_par(self.nodes[i].par, i, c)
        ensures i == 0 || self.nodes_sh(c, q)[i].ptr == self.nodes[i].ptr && self.nodes_sh(c, q)[i].h == self.nodes[i].h && self.nodes_sh(
            c,
            q,
        )[i].len == self.nodes[i].len && self.nodes_sh(c, q)[i].keys == self.nodes[i].keys
        ensures i == 0 || self.nodes_sh(c, q)[i].ch == self.nodes[i].ch && self.nodes_sh(c, q)[i].edge == self.nodes[i].edge && self.nodes_sh(
            c,
            q,
        )[i].off == self.nodes[i].off && self.nodes_sh(c, q)[i].sz == self.nodes[i].sz && self.nodes_sh(c, q)[i].pidx == self.nodes[i].pidx
        ensures i != 0 || self.nodes_sh(c, q)[0].ptr == self.nodes[c].ptr && self.nodes_sh(c, q)[0].h == self.nodes[c].h && self.nodes_sh(
            c,
            q,
        )[0].len == self.nodes[c].len && self.nodes_sh(c, q)[0].keys == self.nodes[c].keys
        ensures i != 0 || self.nodes_sh(c, q)[0].ch == self.nodes[c].ch && self.nodes_sh(c, q)[0].edge == self.nodes[c].edge && self.nodes_sh(
            c,
            q,
        )[0].off == self.nodes[c].off && self.nodes_sh(c, q)[0].sz == self.nodes[c].sz && self.nodes_sh(c, q)[0].pidx == 0
        decreases q
    {
        self.nodes_sh_len(c, q - 1);
        if i < q - 1 {
            self.nodes_sh_get(c, q - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_sh(c, q)[q - 1], self.sh_entry(c, q - 1));
        }
    }

    @opaque
    pub(module) spec fn sh_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        let n = self.nodes.len();
        if n == 0 || self.nodes[0].h <= 0 || self.nodes[0].len != 0 || self.nodes[0].ch.len() != 1 {
            return false;
        }
        let c = self.nodes[0].ch[0];
        if c < 0 || c >= n || m1.nodes.len() != n {
            return false;
        }
        return self.model_wf() && m1.gk == self.gk && m1.nodes[0].ptr == self.nodes[c].ptr && m1.nodes[0].h == self.nodes[c].h && m1.nodes[0].len == self.nodes[c].len && m1.nodes[0].keys == self.nodes[c].keys && m1.nodes[0].ch == self.nodes[c].ch && m1.nodes[0].edge == self.nodes[c].edge && m1.nodes[0].off == self.nodes[c].off && m1.nodes[0].sz == self.nodes[c].sz && m1.nodes[0].pidx == 0 && forall i in 0..n {
            m1.nodes[i].par == sh_par(self.nodes[i].par, i, c) && (i == 0 || m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].pidx == self.nodes[i].pidx)
        };
    }

    pub(module) lemma sh_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, i: int)
        requires self.sh_rel(m1) && 0 <= i && i < self.nodes.len() && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0
        requires c == self.nodes[0].ch[0]
        ensures self.model_wf() && self.nodes[0].h > 0 && self.nodes[0].len == 0 && self.nodes[0].ch.len() == 1 && 0 <= c && c < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.gk == self.gk && m1.nodes[i].par == sh_par(
            self.nodes[i].par,
            i,
            c,
        )
        ensures i == 0 || m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        ensures i == 0 || m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        ensures i == 0 || m1.nodes[i].pidx == self.nodes[i].pidx
        ensures m1.nodes[0].ptr == self.nodes[c].ptr && m1.nodes[0].h == self.nodes[c].h && m1.nodes[0].len == self.nodes[c].len && m1.nodes[0].keys == self.nodes[c].keys
        ensures m1.nodes[0].ch == self.nodes[c].ch && m1.nodes[0].edge == self.nodes[c].edge && m1.nodes[0].off == self.nodes[c].off && m1.nodes[0].sz == self.nodes[c].sz && m1.nodes[0].pidx == 0
    {}

    pub(module) lemma sh_kid(self: &Model<E, K, V>, c: int)
        requires self.model_wf() && self.nodes.len() > 0 && self.nodes[0].h > 0 && self.nodes[0].len == 0
        requires self.nodes[0].ch.len() == 1 && c == self.nodes[0].ch[0]
        ensures 0 < c && c < self.nodes.len() && self.nodes[c].par == 0 && self.nodes[c].pidx == 0 && self.nodes[c].h == self.nodes[0].h - 1
        ensures self.nodes[c].off == self.nodes[0].off && self.nodes[c].sz == self.nodes[0].sz
    {
        self.wf_at(0);
        self.inner_at(0);
        self.link_of(0, 0);
        self.range_of(0, 0);
        self.root_par();
    }

    pub(module) lemma below_root(self: &Model<E, K, V>, i: int)
        requires self.model_wf() && 0 < i && i < self.nodes.len()
        ensures self.nodes[i].h < self.nodes[0].h && 0 <= self.nodes[i].par && self.nodes[i].par < self.nodes.len() && self.nodes[self.nodes[i].par].h == self.nodes[i].h + 1
    {
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        self.wf_at(self.nodes[i].par);
    }

    pub(module) lemma sh_root(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.sh_rel(m1)
        ensures m1.model_ok(0)
    {
        assert self.nodes.len() > 0 && self.nodes[0].ch.len() == 1 by {};
        let c = self.nodes[0].ch[0];
        self.sh_get(m1, c, 0);
        self.sh_kid(c);
        self.wf_at(c);
        self.root_par();
        assert sh_par(self.nodes[0].par, 0, c) == -1 by {};
        m1.up_root(0);
        if self.nodes[c].h == 0 {
            self.leaf_same(m1, c, 0);
            m1.model_intro_leaf(0);
        } else {
            self.inner_at(c);
            self.sh_edges(m1, c, self.nodes[c].len + 1);
            m1.inner_intro(0);
            m1.model_intro_inner(0);
        }
    }

    pub(module) lemma sh_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, q: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 <= c && c < self.nodes.len() && self.inner_ok(c) && 0 <= q && q <= self.nodes[c].len + 1
        ensures m1.nodes[0].ch.len() == m1.nodes[0].len + 1 && m1.nodes[0].edge.len() == m1.nodes[0].len + 1 && m1.nodes[0].keys.len() == m1.nodes[0].len
        ensures forall e in 0..q { m1.child_ok(0, e) }
        decreases q
    {
        self.sh_get(m1, c, 0);
        self.child_at(c, 0);
        if q > 0 {
            self.sh_edges(m1, c, q - 1);
            self.sh_edge(m1, c, q - 1);
        }
    }

    pub(module) lemma sh_edge(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, e: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 <= c && c < self.nodes.len() && self.inner_ok(c) && 0 <= e && e <= self.nodes[c].len
        ensures m1.nodes[0].ch.len() == m1.nodes[0].len + 1 && m1.nodes[0].edge.len() == m1.nodes[0].len + 1 && m1.nodes[0].keys.len() == m1.nodes[0].len
        ensures m1.child_ok(0, e)
    {
        self.sh_get(m1, c, 0);
        self.sh_kid(c);
        self.link_of(c, e);
        self.range_of(c, e);
        let d = self.nodes[c].ch[e];
        self.sh_get(m1, c, d);
        assert d != 0 && d != c by {};
        assert sh_par(self.nodes[d].par, d, c) == 0 by {};
        m1.link_intro(0, e, d, self.nodes[c].edge[e]);
        m1.range_vals(
            0,
            e,
            d,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[d].off,
            self.nodes[d].sz,
            self.nodes[c].len,
        );
        if e < self.nodes[c].len {
            self.next_of(c, e);
            self.link_of(c, e + 1);
            let f = self.nodes[c].ch[e + 1];
            self.sh_get(m1, c, f);
            assert f != 0 by {};
            m1.next_vals(
                0,
                e,
                d,
                f,
                self.nodes[d].off,
                self.nodes[d].sz,
                self.nodes[d].off + self.nodes[d].sz,
                self.nodes[c].keys[e],
            );
        } else {
            m1.step_last(0, e);
        }
        m1.ok_parts(0, e);
    }

    pub(module) lemma sh_up_c(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, i: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 < i && i < self.nodes.len() && self.nodes[i].par == c
        ensures m1.up_ok(i)
    {
        self.sh_get(m1, c, i);
        self.sh_get(m1, c, 0);
        self.sh_kid(c);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        assert i != c && sh_par(self.nodes[i].par, i, c) == 0 by {};
        m1.up_intro(i);
    }

    pub(module) lemma sh_up_o(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, i: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 < i && i < self.nodes.len() && i != c && self.nodes[i].par != c
        ensures m1.up_ok(i)
    {
        self.sh_get(m1, c, i);
        self.sh_kid(c);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        let q = self.nodes[i].par;
        assert q != 0 by {
            if q == 0 {
                assert self.nodes[0].ch[self.nodes[i].pidx] == i by {};
            }
        };
        self.sh_get(m1, c, q);
        assert sh_par(q, i, c) == q by {};
        m1.up_intro(i);
    }

    pub(module) lemma sh_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, i: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 < i && i < self.nodes.len() && i != c
        ensures m1.model_ok(i)
    {
        self.sh_get(m1, c, i);
        self.sh_get(m1, c, 0);
        self.sh_kid(c);
        self.wf_at(i);
        if self.nodes[i].par == c {
            self.sh_up_c(m1, c, i);
            assert self.nodes[i].h == self.nodes[c].h - 1 by {
                self.below_root(i);
            };
        } else {
            self.sh_up_o(m1, c, i);
            self.below_root(i);
            let q = self.nodes[i].par;
            assert q != 0 by {
                if q == 0 {
                    self.wf_at(0);
                    self.inner_at(0);
                    self.link_of(0, 0);
                    assert self.up_ok(i) by {};
                    self.up_of(i);
                }
            };
            self.below_root(q);
        }
        if self.nodes[i].h > 0 {
            self.inner_at(i);
            self.sh_kids(m1, c, i, self.nodes[i].len + 1);
        }
        self.ok_gen(m1, i);
    }

    pub(module) lemma sh_kids(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, i: int, q: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 < i && i < self.nodes.len() && i != c && self.inner_ok(i) && 0 <= q && q <= self.nodes[i].len + 1
        ensures forall e in 0..q { self.kid_same(m1, i, e) }
        decreases q
    {
        if q > 0 {
            self.sh_kids(m1, c, i, q - 1);
            let e = q - 1;
            self.sh_kid(c);
            self.root_par();
            self.link_of(i, e);
            let d = self.nodes[i].ch[e];
            self.sh_get(m1, c, d);
            assert d != 0 && d != c by {};
            assert sh_par(self.nodes[d].par, d, c) == self.nodes[d].par by {};
            assert self.kid_same(m1, i, e) by {};
        }
    }

    pub(module) lemma sh_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, q: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 <= q && q <= self.nodes.len()
        ensures forall i in 0..q { i == c || trigger(m1.model_ok(i)) }
        decreases q
    {
        if q > 0 {
            self.sh_all(m1, c, q - 1);
            if q - 1 == 0 {
                self.sh_root(m1);
            } else if q - 1 != c {
                self.sh_node(m1, c, q - 1);
            }
        }
    }

    pub(module) lemma sh_off(self: &Model<E, K, V>, m1: &Model<E, K, V>, c: int, q: int)
        requires self.sh_rel(m1) && self.nodes.len() > 0 && self.nodes[0].ch.len() > 0 && c == self.nodes[0].ch[0]
        requires 0 <= q && q <= self.nodes.len()
        ensures forall i in 0..q { i == c || m1.nodes[i].par != c }
        decreases q
    {
        if q > 0 {
            self.sh_off(m1, c, q - 1);
            let i = q - 1;
            self.sh_get(m1, c, i);
            self.sh_kid(c);
            if i != c && self.nodes[i].par != c {
                assert sh_par(self.nodes[i].par, i, c) == self.nodes[i].par by {};
            }
        }
    }

    pub(module) lemma sh_wf(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.sh_rel(m1)
        ensures self.nodes.len() > 0 && self.nodes[0].ch.len() == 1
        ensures m1.wf_but(self.nodes[0].ch[0])
        ensures m1.detached(self.nodes[0].ch[0])
        ensures m1.gk == self.gk && m1.nodes.len() == self.nodes.len() && self.nodes[0].ch[0] != 0
        ensures m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && m1.nodes[0].h == self.nodes[0].h - 1
    {
        assert self.nodes.len() > 0 && self.nodes[0].ch.len() == 1 by {};
        let c = self.nodes[0].ch[0];
        self.sh_get(m1, c, c);
        self.sh_get(m1, c, 0);
        self.sh_kid(c);
        self.sh_all(m1, c, m1.nodes.len());
        m1.wf_but_intro(c);
        self.sh_off(m1, c, m1.nodes.len());
        assert sh_par(self.nodes[c].par, c, c) == -1 by {};
        m1.detached_intro(c);
    }

    pub(module) lemma sh_mk(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.model_wf() && self.nodes.len() > 0 && self.nodes[0].h > 0 && self.nodes[0].len == 0 && self.nodes[0].ch.len() == 1
        requires m1.nodes == self.nodes_sh(self.nodes[0].ch[0], self.nodes.len()) && m1.gk == self.gk
        ensures self.sh_rel(m1)
    {
        let c = self.nodes[0].ch[0];
        let n = self.nodes.len();
        self.sh_kid(c);
        self.nodes_sh_len(c, n);
        self.nodes_sh_get(c, n, 0);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall q in 0..i {
                m1.nodes[q].par == sh_par(self.nodes[q].par, q, c) && (q == 0 || m1.nodes[q].ptr == self.nodes[q].ptr && m1.nodes[q].h == self.nodes[q].h && m1.nodes[q].len == self.nodes[q].len && m1.nodes[q].keys == self.nodes[q].keys && m1.nodes[q].ch == self.nodes[q].ch && m1.nodes[q].edge == self.nodes[q].edge && m1.nodes[q].off == self.nodes[q].off && m1.nodes[q].sz == self.nodes[q].sz && m1.nodes[q].pidx == self.nodes[q].pidx)
            }
            decreases n - i
        {
            self.nodes_sh_get(c, n, i);
            i += 1;
        }
    }

    pub(module) spec fn pch(self: &Model<E, K, V>, l: int, r: int) Seq<int>
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
    {
        return self.nodes[l].ch.concat(self.nodes[r].ch);
    }

    pub(module) spec fn ped(self: &Model<E, K, V>, l: int, r: int) Seq<usize>
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
    {
        return self.nodes[l].edge.concat(self.nodes[r].edge);
    }

    pub(module) lemma pch_at(self: &Model<E, K, V>, l: int, r: int, j: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && 0 <= j && j < self.nodes[l].ch.len() + self.nodes[r].ch.len()
        ensures self.pch(l, r).len() == self.nodes[l].ch.len() + self.nodes[r].ch.len() && self.ped(l, r).len() == self.nodes[l].edge.len() + self.nodes[r].edge.len()
        ensures j < self.nodes[l].ch.len() ==> self.pch(l, r)[j] == self.nodes[l].ch[j]
        ensures j >= self.nodes[l].ch.len() ==> self.pch(l, r)[j] == self.nodes[r].ch[j - self.nodes[l].ch.len()]
    {
        self.pch_def(l, r);
        if j < self.nodes[l].ch.len() {
            cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, j);
        } else {
            cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j - self.nodes[l].ch.len(), j);
        }
    }

    pub(module) lemma pk_len(self: &Model<E, K, V>, l: int, x: E, r: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        ensures self.pk(l, x, r).len() == self.nodes[l].keys.len() + 1 + self.nodes[r].keys.len()
    {}

    pub(module) lemma pch_def(self: &Model<E, K, V>, l: int, r: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        ensures self.pch(l, r) == self.nodes[l].ch.concat(self.nodes[r].ch) && self.ped(l, r) == self.nodes[l].edge.concat(
            self.nodes[r].edge,
        )
        ensures self.pch(l, r).len() == self.nodes[l].ch.len() + self.nodes[r].ch.len() && self.ped(l, r).len() == self.nodes[l].edge.len() + self.nodes[r].edge.len()
    {}

    pub(module) lemma cv_kl(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, j: int, c: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires 0 <= j && j <= self.nodes[l].len && c == self.pch(l, r)[j]
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && self.ped(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len
        ensures 0 <= c && c < self.nodes.len() && c != l && c != r && c != p && self.nodes[c].h == self.nodes[l].h - 1
        ensures self.ped(l, r)[j] != 0 && node_at::<K, V>(self.ped(l, r)[j]) == self.nodes[c].ptr && (self.ped(l, r)[j] & 1) == 1 == (self.nodes[l].h == 1)
        ensures self.nodes[l].off <= self.nodes[c].off && 0 <= self.nodes[c].sz && self.nodes[c].off + self.nodes[c].sz <= self.nodes[r].off + self.nodes[r].sz
        ensures j > 0 || self.nodes[c].off == self.nodes[l].off
        ensures j < self.nodes[l].len + 1 + self.nodes[r].len || self.nodes[c].off + self.nodes[c].sz == self.nodes[r].off + self.nodes[r].sz
        ensures self.nodes[c].par == l && self.nodes[c].pidx == j
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.wf_at(l);
        self.inner_at(l);
        self.link_of(l, j);
        self.range_of(l, j);
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, j);
        cat_lo::<usize>(self.nodes[l].edge, self.nodes[r].edge, j);
    }

    pub(module) lemma cv_kr(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, j: int, c: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires self.nodes[l].len < j && j <= self.nodes[l].len + 1 + self.nodes[r].len && c == self.pch(l, r)[j]
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && self.ped(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len
        ensures 0 <= c && c < self.nodes.len() && c != l && c != r && c != p && self.nodes[c].h == self.nodes[l].h - 1
        ensures self.ped(l, r)[j] != 0 && node_at::<K, V>(self.ped(l, r)[j]) == self.nodes[c].ptr && (self.ped(l, r)[j] & 1) == 1 == (self.nodes[l].h == 1)
        ensures self.nodes[l].off <= self.nodes[c].off && 0 <= self.nodes[c].sz && self.nodes[c].off + self.nodes[c].sz <= self.nodes[r].off + self.nodes[r].sz
        ensures j > 0 || self.nodes[c].off == self.nodes[l].off
        ensures j < self.nodes[l].len + 1 + self.nodes[r].len || self.nodes[c].off + self.nodes[c].sz == self.nodes[r].off + self.nodes[r].sz
        ensures self.nodes[c].par == r && self.nodes[c].pidx == j - self.nodes[l].len - 1
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.wf_at(r);
        self.inner_at(r);
        let ln = self.nodes[l].len;
        self.link_of(r, j - ln - 1);
        self.range_of(r, j - ln - 1);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j - ln - 1, j);
        cat_hi::<usize>(self.nodes[l].edge, self.nodes[r].edge, j - ln - 1, j);
    }

    pub(module) lemma cv_kid(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, j: int, c: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires 0 <= j && j <= self.nodes[l].len + 1 + self.nodes[r].len && c == self.pch(l, r)[j]
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && self.ped(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len
        ensures 0 <= c && c < self.nodes.len() && c != l && c != r && c != p && self.nodes[c].h == self.nodes[l].h - 1
        ensures self.ped(l, r)[j] != 0 && node_at::<K, V>(self.ped(l, r)[j]) == self.nodes[c].ptr && (self.ped(l, r)[j] & 1) == 1 == (self.nodes[l].h == 1)
        ensures self.nodes[l].off <= self.nodes[c].off && 0 <= self.nodes[c].sz && self.nodes[c].off + self.nodes[c].sz <= self.nodes[r].off + self.nodes[r].sz
        ensures j > 0 || self.nodes[c].off == self.nodes[l].off
        ensures j < self.nodes[l].len + 1 + self.nodes[r].len || self.nodes[c].off + self.nodes[c].sz == self.nodes[r].off + self.nodes[r].sz
    {
        self.pair_of(p, k, l, r);
        if j <= self.nodes[l].len {
            self.cv_kl(p, k, l, r, j, c);
        } else {
            self.cv_kr(p, k, l, r, j, c);
        }
    }

    pub(module) lemma cv_sl(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>, j: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(
            l,
            self.nodes[p].keys[k],
            r,
        )
        requires 0 <= j && j < self.nodes[l].len
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= self.pch(l, r)[j] && self.pch(l, r)[j] < self.nodes.len() && 0 <= self.pch(l, r)[j + 1] && self.pch(
            l,
            r,
        )[j + 1] < self.nodes.len()
        ensures self.nodes[self.pch(l, r)[j + 1]].off == self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz + 1
        ensures 0 <= self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz && self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(
            l,
            r,
        )[j]].sz < self.gk.len()
        ensures self.gk[self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz] == s[j]
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        self.wf_at(l);
        self.inner_at(l);
        self.link_of(l, j);
        self.next_of(l, j);
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, j);
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, j + 1);
        self.pk_lo(l, self.nodes[p].keys[k], r, s, j);
    }

    pub(module) lemma cv_sm(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>, j: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(
            l,
            self.nodes[p].keys[k],
            r,
        )
        requires j == self.nodes[l].len
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= self.pch(l, r)[j] && self.pch(l, r)[j] < self.nodes.len() && 0 <= self.pch(l, r)[j + 1] && self.pch(
            l,
            r,
        )[j + 1] < self.nodes.len()
        ensures self.nodes[self.pch(l, r)[j + 1]].off == self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz + 1
        ensures 0 <= self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz && self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(
            l,
            r,
        )[j]].sz < self.gk.len()
        ensures self.gk[self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz] == s[j]
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, j);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, 0, j + 1);
    }

    pub(module) lemma cv_sr(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>, j: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(
            l,
            self.nodes[p].keys[k],
            r,
        )
        requires self.nodes[l].len < j && j < self.nodes[l].len + 1 + self.nodes[r].len
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= self.pch(l, r)[j] && self.pch(l, r)[j] < self.nodes.len() && 0 <= self.pch(l, r)[j + 1] && self.pch(
            l,
            r,
        )[j + 1] < self.nodes.len()
        ensures self.nodes[self.pch(l, r)[j + 1]].off == self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz + 1
        ensures 0 <= self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz && self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(
            l,
            r,
        )[j]].sz < self.gk.len()
        ensures self.gk[self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz] == s[j]
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.pk_mid(l, self.nodes[p].keys[k], r, s, self.nodes[l].len);
        let ln = self.nodes[l].len;
        self.wf_at(r);
        self.inner_at(r);
        self.link_of(r, j - ln - 1);
        self.next_of(r, j - ln - 1);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j - ln - 1, j);
        cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, j - ln, j + 1);
        self.pk_hi(l, self.nodes[p].keys[k], r, s, j - ln - 1, j);
    }

    pub(module) lemma cv_step(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>, j: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(
            l,
            self.nodes[p].keys[k],
            r,
        )
        requires 0 <= j && j < self.nodes[l].len + 1 + self.nodes[r].len
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len && s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= self.pch(l, r)[j] && self.pch(l, r)[j] < self.nodes.len() && 0 <= self.pch(l, r)[j + 1] && self.pch(
            l,
            r,
        )[j + 1] < self.nodes.len()
        ensures self.nodes[self.pch(l, r)[j + 1]].off == self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz + 1
        ensures 0 <= self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz && self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(
            l,
            r,
        )[j]].sz < self.gk.len()
        ensures self.gk[self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz] == s[j]
    {
        self.pair_of(p, k, l, r);
        if j < self.nodes[l].len {
            self.cv_sl(p, k, l, r, s, j);
        } else if j == self.nodes[l].len {
            self.cv_sm(p, k, l, r, s, j);
        } else {
            self.cv_sr(p, k, l, r, s, j);
        }
    }

    pub(module) lemma cv_mono(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>, j: int, f: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 1
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && s == self.pk(
            l,
            self.nodes[p].keys[k],
            r,
        )
        requires 0 <= j && j <= f && f <= self.nodes[l].len + 1 + self.nodes[r].len
        ensures self.pch(l, r).len() == self.nodes[l].len + 2 + self.nodes[r].len
        ensures self.nodes[self.pch(l, r)[j]].off <= self.nodes[self.pch(l, r)[f]].off
        ensures self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz <= self.nodes[self.pch(l, r)[f]].off + self.nodes[self.pch(
            l,
            r,
        )[f]].sz
        ensures j == f || self.nodes[self.pch(l, r)[j]].off + self.nodes[self.pch(l, r)[j]].sz < self.nodes[self.pch(
            l,
            r,
        )[f]].off
        decreases f - j
    {
        self.pch_def(l, r);
        self.pair_of(p, k, l, r);
        self.pair_mid(p, k, l, r);
        self.cv_kid(p, k, l, r, j, self.pch(l, r)[j]);
        self.cv_kid(p, k, l, r, f, self.pch(l, r)[f]);
        if j < f {
            self.cv_mono(p, k, l, r, s, j, f - 1);
            self.cv_step(p, k, l, r, s, f - 1);
            self.cv_kid(p, k, l, r, f - 1, self.pch(l, r)[f - 1]);
        }
    }

    pub(module) spec fn ird_g(self: &Model<E, K, V>, p: int, k: int, a: int) bool {
        let n = self.nodes.len();
        if p < 0 || p >= n || self.nodes[p].h <= 0 || k < 0 || k >= self.nodes[p].keys.len() || k + 1 >= self.nodes[p].ch.len() {
            return false;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        if l < 0 || l >= n || r < 0 || r >= n || l == r || l == p || r == p {
            return false;
        }
        if !(0 <= a && a < self.pk(l, self.nodes[p].keys[k], r).len()) {
            return false;
        }
        if self.nodes[p].h == 1 {
            return true;
        }
        let ch = self.pch(l, r);
        return a + 1 < ch.len() && self.ped(l, r).len() == ch.len() && 0 <= ch[a] && ch[a] < n && 0 <= ch[a + 1] && ch[a + 1] < n;
    }

    pub(module) lemma ird_g_in(self: &Model<E, K, V>, p: int, k: int, a: int)
        requires 0 <= p && p < self.nodes.len() && self.nodes[p].h > 0 && 0 <= k && k < self.nodes[p].keys.len() && k + 1 < self.nodes[p].ch.len()
        requires 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len() && 0 <= self.nodes[p].ch[k + 1] && self.nodes[p].ch[k + 1] < self.nodes.len() && self.nodes[p].ch[k] != self.nodes[p].ch[k + 1] && self.nodes[p].ch[k] != p && self.nodes[p].ch[k + 1] != p
        requires 0 <= a && a < self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len()
        requires self.nodes[p].h > 1 ==> a + 1 < self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1]).len() && self.ped(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        ).len() == self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1]).len()
        requires self.nodes[p].h > 1 ==> 0 <= self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[a] && self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[a] < self.nodes.len()
        requires self.nodes[p].h > 1 ==> 0 <= self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[a + 1] && self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[a + 1] < self.nodes.len()
        ensures self.ird_g(p, k, a)
    {}

    pub(module) spec fn ird_len_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) int
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        return if i == l {
            a
        } else if i == r {
            self.pk(l, self.nodes[p].keys[k], r).len() - 1 - a
        } else {
            self.nodes[i].len
        };
    }

    pub(module) spec fn ird_keys_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) Seq<E>
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        return if i == l {
            s.take(a)
        } else if i == r {
            s.skip(a + 1)
        } else if i == p {
            self.nodes[p].keys.update(k, s[a])
        } else {
            self.nodes[i].keys
        };
    }

    pub(module) spec fn ird_ch_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) Seq<int>
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        if self.nodes[p].h == 1 {
            return self.nodes[i].ch;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let ch = self.pch(l, r);
        return if i == l {
            ch.take(a + 1)
        } else if i == r {
            ch.skip(a + 1)
        } else {
            self.nodes[i].ch
        };
    }

    pub(module) spec fn ird_edge_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) Seq<usize>
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        if self.nodes[p].h == 1 {
            return self.nodes[i].edge;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let ed = self.ped(l, r);
        return if i == l {
            ed.take(a + 1)
        } else if i == r {
            ed.skip(a + 1)
        } else {
            self.nodes[i].edge
        };
    }

    pub(module) spec fn ird_off_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) int
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        if i != r {
            return self.nodes[i].off;
        }
        return if self.nodes[p].h == 1 {
            self.nodes[l].off + a + 1
        } else {
            self.nodes[self.pch(l, r)[a + 1]].off
        };
    }

    pub(module) spec fn ird_sz_at(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) int
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        if i == l {
            return if self.nodes[p].h == 1 {
                a
            } else {
                let ca = self.pch(l, r)[a];
                self.nodes[ca].off + self.nodes[ca].sz - self.nodes[l].off
            };
        }
        if i == r {
            return if self.nodes[p].h == 1 {
                self.pk(l, self.nodes[p].keys[k], r).len() - 1 - a
            } else {
                let cb = self.pch(l, r)[a + 1];
                self.nodes[r].off + self.nodes[r].sz - self.nodes[cb].off
            };
        }
        return self.nodes[i].sz;
    }

    pub(module) spec fn ird_entry(self: &Model<E, K, V>, p: int, k: int, a: int, i: int) NodeModel<E, K, V>
        requires self.ird_g(p, k, a) && 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[i].ptr;
        nd.h = self.nodes[i].h;
        nd.len = self.ird_len_at(p, k, a, i);
        nd.keys = self.ird_keys_at(p, k, a, i);
        nd.edge = self.ird_edge_at(p, k, a, i);
        nd.par = ird_par(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a);
        nd.pidx = ird_pidx(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a);
        nd.ch = self.ird_ch_at(p, k, a, i);
        nd.off = self.ird_off_at(p, k, a, i);
        nd.sz = self.ird_sz_at(p, k, a, i);
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_ird(self: &Model<E, K, V>, p: int, k: int, a: int, q: int) Seq<NodeModel<E, K, V>>
        requires self.ird_g(p, k, a) && 0 <= q && q <= self.nodes.len()
        decreases q
    {
        return if q == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_ird(p, k, a, q - 1).push(self.ird_entry(p, k, a, q - 1))
        };
    }

    pub(module) lemma nodes_ird_len(self: &Model<E, K, V>, p: int, k: int, a: int, q: int)
        requires self.ird_g(p, k, a) && 0 <= q && q <= self.nodes.len()
        ensures self.nodes_ird(p, k, a, q).len() == q
        decreases q
    {
        if q > 0 {
            self.nodes_ird_len(p, k, a, q - 1);
        }
    }

    pub(module) lemma nodes_ird_get(self: &Model<E, K, V>, p: int, k: int, a: int, q: int, i: int)
        requires self.ird_g(p, k, a) && 0 <= q && q <= self.nodes.len() && 0 <= i && i < q
        ensures self.nodes_ird(p, k, a, q).len() == q
        ensures self.nodes_ird(p, k, a, q)[i].ptr == self.nodes[i].ptr && self.nodes_ird(p, k, a, q)[i].h == self.nodes[i].h
        ensures self.nodes_ird(p, k, a, q)[i].len == self.ird_len_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].keys == self.ird_keys_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].ch == self.ird_ch_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].edge == self.ird_edge_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].off == self.ird_off_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].sz == self.ird_sz_at(p, k, a, i)
        ensures self.nodes_ird(p, k, a, q)[i].par == ird_par(
            self.nodes[i].par,
            self.nodes[i].pidx,
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
            a,
        )
        ensures self.nodes_ird(p, k, a, q)[i].pidx == ird_pidx(
            self.nodes[i].par,
            self.nodes[i].pidx,
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
            a,
        )
        decreases q
    {
        self.nodes_ird_len(p, k, a, q - 1);
        if i < q - 1 {
            self.nodes_ird_get(p, k, a, q - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_ird(p, k, a, q)[q - 1], self.ird_entry(p, k, a, q - 1));
        }
    }

    @opaque
    pub(module) spec fn ird_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int) bool {
        let n = self.nodes.len();
        if !self.ird_g(p, k, a) || k >= self.nodes[p].len || self.nodes[p].ch.len() != self.nodes[p].len + 1 || self.nodes[p].keys.len() != self.nodes[p].len || m1.nodes.len() != n {
            return false;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let b = s.len() - 1 - a;
        if a < 0 || b < 0 || a > CAPACITY as int || b > CAPACITY as int {
            return false;
        }
        if self.nodes[p].h == 1 && self.nodes[l].h != 0 {
            return false;
        }
        if self.nodes[p].h > 1 && (self.nodes[l].ch.len() != self.nodes[l].len + 1 || self.nodes[r].ch.len() != self.nodes[r].len + 1 || self.nodes[l].keys.len() != self.nodes[l].len || self.nodes[r].keys.len() != self.nodes[r].len || self.nodes[l].edge.len() != self.nodes[l].len + 1 || self.nodes[r].edge.len() != self.nodes[r].len + 1) {
            return false;
        }
        return self.model_wf() && self.same_ptrs_hs(m1) && m1.gk == self.gk && forall i in 0..n {
            m1.nodes[i].len == self.ird_len_at(p, k, a, i) && m1.nodes[i].keys == self.ird_keys_at(p, k, a, i) && m1.nodes[i].ch == self.ird_ch_at(
                p,
                k,
                a,
                i,
            ) && m1.nodes[i].edge == self.ird_edge_at(p, k, a, i) && m1.nodes[i].off == self.ird_off_at(p, k, a, i) && m1.nodes[i].sz == self.ird_sz_at(
                p,
                k,
                a,
                i,
            )
        };
    }

    @opaque
    pub(module) spec fn ird_ups(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int) bool {
        let n = self.nodes.len();
        if p < 0 || p >= n || k < 0 || k + 1 >= self.nodes[p].ch.len() {
            return false;
        }
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        if l < 0 || l >= n || m1.nodes.len() != n {
            return false;
        }
        return forall i in 0..n {
            m1.nodes[i].par == ird_par(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a)
        } && forall i in 0..n {
            m1.nodes[i].pidx == ird_pidx(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a)
        };
    }

    pub(module) lemma ird_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures m1.nodes[i].len == self.ird_len_at(p, k, a, i) && m1.nodes[i].keys == self.ird_keys_at(p, k, a, i)
        ensures m1.nodes[i].ch == self.ird_ch_at(p, k, a, i) && m1.nodes[i].edge == self.ird_edge_at(p, k, a, i)
        ensures m1.nodes[i].off == self.ird_off_at(p, k, a, i) && m1.nodes[i].sz == self.ird_sz_at(p, k, a, i)
    {
        self.same_ptrs_hs_at(m1, i);
    }

    pub(module) lemma ird_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a)
        ensures self.model_wf() && self.ird_g(p, k, a) && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].h > 0
        ensures self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len
        ensures 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len() && 0 <= self.nodes[p].ch[k + 1] && self.nodes[p].ch[k + 1] < self.nodes.len()
        ensures 0 <= a && a < self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len() && a <= CAPACITY as int && self.pk(
            self.nodes[p].ch[k],
            self.nodes[p].keys[k],
            self.nodes[p].ch[k + 1],
        ).len() - 1 - a <= CAPACITY as int
        ensures self.nodes[p].h == 1 ==> self.nodes[self.nodes[p].ch[k]].h == 0
        ensures self.nodes[p].h > 1 ==> self.nodes[self.nodes[p].ch[k]].ch.len() == self.nodes[self.nodes[p].ch[k]].len + 1 && self.nodes[self.nodes[p].ch[k + 1]].ch.len() == self.nodes[self.nodes[p].ch[k + 1]].len + 1 && self.nodes[self.nodes[p].ch[k]].keys.len() == self.nodes[self.nodes[p].ch[k]].len && self.nodes[self.nodes[p].ch[k + 1]].keys.len() == self.nodes[self.nodes[p].ch[k + 1]].len && self.nodes[self.nodes[p].ch[k]].edge.len() == self.nodes[self.nodes[p].ch[k]].len + 1 && self.nodes[self.nodes[p].ch[k + 1]].edge.len() == self.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
    {}

    pub(module) lemma ird_open_inner(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        p: int,
        k: int,
        a: int,
        l: int,
        r: int,
        ch: Seq<int>,
    )
        requires self.ird_rel(m1, p, k, a) && self.nodes[p].h > 1
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        requires l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1] && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires ch == self.pch(l, r) && a + 1 < ch.len() && 0 <= ch[a] && ch[a] < self.nodes.len() && 0 <= ch[a + 1] && ch[a + 1] < self.nodes.len()
        ensures m1.nodes[r].off == self.nodes[ch[a + 1]].off
        ensures m1.nodes[l].sz == self.nodes[ch[a]].off + self.nodes[ch[a]].sz - self.nodes[l].off
        ensures m1.nodes[r].sz == self.nodes[r].off + self.nodes[r].sz - self.nodes[ch[a + 1]].off
        ensures m1.nodes[l].ch == ch.take(a + 1) && m1.nodes[r].ch == ch.skip(a + 1) && m1.nodes[l].edge == self.ped(
            l,
            r,
        ).take(a + 1) && m1.nodes[r].edge == self.ped(l, r).skip(a + 1)
    {
        self.ird_get(m1, p, k, a, l);
        self.ird_get(m1, p, k, a, r);
    }

    pub(module) lemma ird_open_base(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        p: int,
        k: int,
        a: int,
        l: int,
        r: int,
        s: Seq<E>,
        ch: Seq<int>,
    )
        requires self.ird_rel(m1, p, k, a)
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        requires l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1] && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires s == self.pk(l, self.nodes[p].keys[k], r) && ch == self.pch(l, r)
        ensures self.nodes[l].keys.len() == self.nodes[l].len && self.nodes[r].keys.len() == self.nodes[r].len
        ensures s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= a && a < s.len() && a <= CAPACITY as int && s.len() - 1 - a <= CAPACITY as int
        ensures self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[l].ptr == self.nodes[l].ptr && m1.nodes[l].h == self.nodes[l].h && m1.nodes[l].off == self.nodes[l].off
        ensures m1.nodes[r].ptr == self.nodes[r].ptr && m1.nodes[r].h == self.nodes[r].h
        ensures m1.nodes[p].ptr == self.nodes[p].ptr && m1.nodes[p].h == self.nodes[p].h && m1.nodes[p].off == self.nodes[p].off && m1.nodes[p].sz == self.nodes[p].sz
        ensures m1.nodes[p].len == self.nodes[p].len && m1.nodes[p].ch == self.nodes[p].ch && m1.nodes[p].edge == self.nodes[p].edge
        ensures m1.nodes[0].h == self.nodes[0].h && m1.nodes[0].off == self.nodes[0].off
        ensures m1.nodes[l].len == a && m1.nodes[r].len == s.len() - 1 - a
        ensures m1.nodes[l].keys == s.take(a) && m1.nodes[r].keys == s.skip(a + 1) && m1.nodes[p].keys == self.nodes[p].keys.update(
            k,
            s[a],
        )
        ensures self.nodes[p].h == 1 ==> self.nodes[l].h == 0 && m1.nodes[l].ch == self.nodes[l].ch && m1.nodes[r].ch == self.nodes[r].ch && m1.nodes[l].edge == self.nodes[l].edge && m1.nodes[r].edge == self.nodes[r].edge && m1.nodes[r].off == self.nodes[l].off + a + 1 && m1.nodes[l].sz == a && m1.nodes[r].sz == s.len() - 1 - a
        ensures self.nodes[p].h > 1 ==> self.nodes[l].ch.len() == self.nodes[l].len + 1 && self.nodes[r].ch.len() == self.nodes[r].len + 1 && ch.len() == s.len() + 1 && 0 <= ch[a] && ch[a] < self.nodes.len() && 0 <= ch[a + 1] && ch[a + 1] < self.nodes.len()
    {
        self.ird_in(m1, p, k, a);
        self.pair_of(p, k, l, r);
        self.keys_len(l);
        self.keys_len(r);
        self.pk_def(l, self.nodes[p].keys[k], r);
        self.pch_def(l, r);
        self.ird_get(m1, p, k, a, l);
        self.ird_get(m1, p, k, a, r);
        self.ird_get(m1, p, k, a, p);
        self.ird_get(m1, p, k, a, 0);
    }

    pub(module) lemma ird_open(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        p: int,
        k: int,
        a: int,
        l: int,
        r: int,
        s: Seq<E>,
        ch: Seq<int>,
    )
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        requires l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1] && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires s == self.pk(l, self.nodes[p].keys[k], r) && ch == self.pch(l, r)
        ensures self.nodes[l].keys.len() == self.nodes[l].len && self.nodes[r].keys.len() == self.nodes[r].len
        ensures s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures 0 <= a && a < s.len() && a <= CAPACITY as int && s.len() - 1 - a <= CAPACITY as int
        ensures self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[l].ptr == self.nodes[l].ptr && m1.nodes[l].h == self.nodes[l].h && m1.nodes[l].off == self.nodes[l].off
        ensures m1.nodes[r].ptr == self.nodes[r].ptr && m1.nodes[r].h == self.nodes[r].h
        ensures m1.nodes[p].ptr == self.nodes[p].ptr && m1.nodes[p].h == self.nodes[p].h && m1.nodes[p].off == self.nodes[p].off && m1.nodes[p].sz == self.nodes[p].sz
        ensures m1.nodes[p].len == self.nodes[p].len && m1.nodes[p].ch == self.nodes[p].ch && m1.nodes[p].edge == self.nodes[p].edge
        ensures m1.nodes[0].h == self.nodes[0].h && m1.nodes[0].off == self.nodes[0].off
        ensures m1.nodes[l].len == a && m1.nodes[r].len == s.len() - 1 - a
        ensures m1.nodes[l].keys == s.take(a) && m1.nodes[r].keys == s.skip(a + 1) && m1.nodes[p].keys == self.nodes[p].keys.update(
            k,
            s[a],
        )
        ensures self.nodes[p].h == 1 ==> self.nodes[l].h == 0 && m1.nodes[l].ch == self.nodes[l].ch && m1.nodes[r].ch == self.nodes[r].ch && m1.nodes[l].edge == self.nodes[l].edge && m1.nodes[r].edge == self.nodes[r].edge && m1.nodes[r].off == self.nodes[l].off + a + 1 && m1.nodes[l].sz == a && m1.nodes[r].sz == s.len() - 1 - a
        ensures self.nodes[p].h > 1 ==> self.nodes[l].ch.len() == self.nodes[l].len + 1 && self.nodes[r].ch.len() == self.nodes[r].len + 1 && ch.len() == s.len() + 1 && 0 <= ch[a] && ch[a] < self.nodes.len() && 0 <= ch[a + 1] && ch[a + 1] < self.nodes.len()
        ensures self.nodes[p].h > 1 ==> m1.nodes[l].ch == ch.take(a + 1) && m1.nodes[r].ch == ch.skip(a + 1) && m1.nodes[l].edge == self.ped(
            l,
            r,
        ).take(a + 1) && m1.nodes[r].edge == self.ped(l, r).skip(a + 1)
        ensures self.nodes[p].h > 1 ==> m1.nodes[r].off == self.nodes[ch[a + 1]].off && m1.nodes[l].sz == self.nodes[ch[a]].off + self.nodes[ch[a]].sz - self.nodes[l].off && m1.nodes[r].sz == self.nodes[r].off + self.nodes[r].sz - self.nodes[ch[a + 1]].off
    {
        self.ird_in(m1, p, k, a);
        self.ird_open_base(m1, p, k, a, l, r, s, ch);
        if self.nodes[p].h > 1 {
            self.ird_open_inner(m1, p, k, a, l, r, ch);
        }
    }

    pub(module) lemma ird_last(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1
        ensures 0 <= self.nodes[p].ch[k + 1] && self.nodes[p].ch[k + 1] < self.nodes.len()
        ensures 0 <= m1.nodes[self.nodes[p].ch[k + 1]].len && m1.nodes[self.nodes[p].ch[k + 1]].len < m1.nodes[self.nodes[p].ch[k + 1]].ch.len()
        ensures 0 <= self.nodes[self.nodes[p].ch[k + 1]].len && self.nodes[self.nodes[p].ch[k + 1]].len < self.nodes[self.nodes[p].ch[k + 1]].ch.len()
        ensures m1.nodes[self.nodes[p].ch[k + 1]].ch[m1.nodes[self.nodes[p].ch[k + 1]].len] == self.nodes[self.nodes[p].ch[k + 1]].ch[self.nodes[self.nodes[p].ch[k + 1]].len]
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pch_at(l, r, ch.len() - 1);
        skip_at::<int>(ch, a + 1, s.len() - 1 - a);
    }

    pub(module) lemma ird_ofs(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        p: int,
        k: int,
        a: int,
        l: int,
        r: int,
        n: int,
        ch: Seq<int>,
        t: int,
        u: int,
    )
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && t == a && u == a + 1
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        requires l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1] && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires n == self.nodes[l].len + 1 + self.nodes[r].len && ch == self.pch(l, r)
        ensures ch.len() == n + 1 && 0 <= t && t < n && t <= CAPACITY as int && n - 1 - t <= CAPACITY as int
        ensures 0 <= ch[t] && ch[t] < self.nodes.len() && 0 <= ch[u] && ch[u] < self.nodes.len()
        ensures self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        ensures m1.nodes[l].off == self.nodes[l].off && m1.nodes[l].h == self.nodes[l].h && m1.nodes[r].h == self.nodes[r].h && m1.nodes[0].h == self.nodes[0].h
        ensures m1.nodes[l].len == t && m1.nodes[r].len == n - 1 - t && m1.nodes[l].ch == ch.take(u) && m1.nodes[r].ch == ch.skip(
            u,
        )
        ensures m1.nodes[l].keys.len() == t && m1.nodes[r].keys.len() == n - 1 - t
        ensures m1.nodes[r].off == self.nodes[ch[u]].off
        ensures m1.nodes[l].sz == self.nodes[ch[t]].off + self.nodes[ch[t]].sz - self.nodes[l].off
        ensures m1.nodes[r].sz == self.nodes[r].off + self.nodes[r].sz - self.nodes[ch[u]].off
    {
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        take_len::<E>(s, a);
        skip_len::<E>(s, a + 1);
    }

    pub(module) lemma ird_link(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        ensures 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len && self.nodes[p].ch.len() == self.nodes[p].len + 1
        ensures 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures m1.nodes[i].par == ird_par(
            self.nodes[i].par,
            self.nodes[i].pidx,
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
            a,
        )
        ensures m1.nodes[i].pidx == ird_pidx(
            self.nodes[i].par,
            self.nodes[i].pidx,
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
            a,
        )
    {
        self.ird_get(m1, p, k, a, i);
    }

    pub(module) lemma ird_pos(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, right: bool, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= i && i < self.nodes.len()
        requires right ==> a == self.nodes[self.nodes[p].ch[k]].len + 1
        requires !right ==> 0 <= a && a < self.nodes[self.nodes[p].ch[k]].len
        requires right ==> self.nodes[self.nodes[p].ch[k + 1]].len >= 1
        ensures m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx || m1.nodes[i].par == self.nodes[p].ch[k + 1] && 0 <= m1.nodes[i].pidx && (right && m1.nodes[i].pidx < self.nodes[self.nodes[p].ch[k + 1]].len || !right && m1.nodes[i].pidx < self.nodes[self.nodes[p].ch[k + 1]].len + self.nodes[self.nodes[p].ch[k]].len - a + 1) || right && m1.nodes[i].par == self.nodes[p].ch[k] && m1.nodes[i].pidx == a
    {
        self.ird_in(m1, p, k, a);
        self.par_range(i);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.pair_of(p, k, l, r);
        self.kid_lens(l, r);
        self.ird_link(m1, p, k, a, i);
        ird_case(
            self.nodes[i].par,
            self.nodes[i].pidx,
            l,
            r,
            self.nodes[l].len,
            self.nodes[r].len,
            a,
            right,
            m1.nodes[i].par,
            m1.nodes[i].pidx,
        );
    }

    pub(module) lemma ird_fixed(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        requires self.nodes[i].par != self.nodes[p].ch[k] && self.nodes[i].par != self.nodes[p].ch[k + 1]
        ensures m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx
    {
        self.ird_link(m1, p, k, a, i);
        irdp_o(
            self.nodes[i].par,
            self.nodes[i].pidx,
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
            self.nodes[self.nodes[p].ch[k]].len,
            a,
        );
    }

    pub(module) lemma ird_run_kid(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, j: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= j && j < self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        ).len()
        ensures self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1]).len() == self.nodes[self.nodes[p].ch[k]].len + 2 + self.nodes[self.nodes[p].ch[k + 1]].len && self.ped(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        ).len() == self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1]).len()
        ensures 0 <= self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j] && self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[j] < self.nodes.len() && self.nodes[self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j]].h == self.nodes[self.nodes[p].ch[k]].h - 1 && self.nodes[self.nodes[p].ch[k + 1]].h == self.nodes[self.nodes[p].ch[k]].h
        ensures self.ped(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j] != 0 && node_at::<K, V>(
            self.ped(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j],
        ) == self.nodes[self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j]].ptr && (self.ped(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[j] & 1) == 1 == (self.nodes[self.nodes[p].ch[k]].h == 1)
        ensures j <= a ==> m1.nodes[self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j]].par == self.nodes[p].ch[k] && m1.nodes[self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[j]].pidx == j
        ensures j > a ==> m1.nodes[self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1])[j]].par == self.nodes[p].ch[k + 1] && m1.nodes[self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[j]].pidx == j - a - 1
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.pair_of(p, k, l, r);
        let c = self.pch(l, r)[j];
        if j <= self.nodes[l].len {
            self.cv_kl(p, k, l, r, j, c);
        } else {
            self.cv_kr(p, k, l, r, j, c);
        }
        self.ird_link(m1, p, k, a, c);
        if j <= a {
            irdp_lo(self.nodes[c].par, self.nodes[c].pidx, l, r, self.nodes[l].len, a, j);
        } else {
            irdp_hi(self.nodes[c].par, self.nodes[c].pidx, l, r, self.nodes[l].len, a, j);
        }
    }

    pub(module) lemma ird_lnk(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= a
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_link(self.nodes[p].ch[k], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.ird_run_kid(m1, p, k, a, e);
        let c = ch[e];
        self.ird_get(m1, p, k, a, c);
        take_at::<int>(ch, a + 1, e);
        take_at::<usize>(self.ped(l, r), a + 1, e);
        m1.link_intro(l, e, c, self.ped(l, r)[e]);
    }

    pub(module) lemma ird_lrs(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= a
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_range(self.nodes[p].ch[k], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let n = self.nodes[l].len + 1 + self.nodes[r].len;
        let ch = self.pch(l, r);
        let s = self.pk(l, self.nodes[p].keys[k], r);
        self.pair_of(p, k, l, r);
        if e < a {
            self.ird_ofs(m1, p, k, a, l, r, n, ch, a, a + 1);
            let ca = ch[a];
            self.cv_kid(p, k, l, r, a, ca);
            let sz = self.nodes[ca].off + self.nodes[ca].sz - self.nodes[l].off;
            let c = ch[e];
            self.cv_kid(p, k, l, r, e, c);
            self.cv_mono(p, k, l, r, s, e, a);
            take_at::<int>(ch, a + 1, e);
            self.ird_get(m1, p, k, a, c);
            m1.range_vals(l, e, c, self.nodes[l].off, sz, self.nodes[c].off, self.nodes[c].sz, a);
        } else {
            self.ird_ofs(m1, p, k, a, l, r, n, ch, e, e + 1);
            let ce = ch[e];
            self.cv_kid(p, k, l, r, e, ce);
            let sz = self.nodes[ce].off + self.nodes[ce].sz - self.nodes[l].off;
            take_at::<int>(ch, e + 1, e);
            self.ird_get(m1, p, k, a, ce);
            m1.range_vals(l, e, ce, self.nodes[l].off, sz, self.nodes[ce].off, self.nodes[ce].sz, e);
        }
    }

    pub(module) lemma ird_ls(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= a
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures m1.child_step(self.nodes[p].ch[k], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        take_at::<int>(ch, a + 1, e);
        take_len::<E>(s, a);
        if e < a {
            let c = ch[e];
            let d = ch[e + 1];
            self.cv_kid(p, k, l, r, e, c);
            self.cv_step(p, k, l, r, s, e);
            self.cv_kid(p, k, l, r, e + 1, d);
            self.cv_mono(p, k, l, r, s, e + 1, a);
            take_at::<int>(ch, a + 1, e + 1);
            take_at::<E>(s, a, e);
            self.ird_get(m1, p, k, a, d);
            self.ird_get(m1, p, k, a, c);
            m1.next_vals(l, e, c, d, self.nodes[c].off, self.nodes[c].sz, self.nodes[c].off + self.nodes[c].sz, s[e]);
        } else {
            m1.step_last(l, e);
        }
    }

    pub(module) lemma ird_rnk(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k + 1]].ch.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].edge.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].keys.len() == m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.child_link(self.nodes[p].ch[k + 1], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        let j = a + 1 + e;
        self.ird_run_kid(m1, p, k, a, j);
        let c = ch[j];
        self.ird_get(m1, p, k, a, c);
        skip_to::<int>(ch, a + 1, e, j);
        skip_to::<usize>(self.ped(l, r), a + 1, e, j);
        skip_len::<E>(s, a + 1);
        m1.link_intro(r, e, c, self.ped(l, r)[j]);
    }

    pub(module) lemma ird_rrs(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k + 1]].ch.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].keys.len() == m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.child_range(self.nodes[p].ch[k + 1], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let n = self.nodes[l].len + 1 + self.nodes[r].len;
        let ch = self.pch(l, r);
        self.pair_of(p, k, l, r);
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let b = n - 1 - a;
        let j = a + 1 + e;
        if e > 0 {
            self.ird_ofs(m1, p, k, a, l, r, n, ch, a, a + 1);
            let cb = ch[a + 1];
            let sz = self.nodes[r].off + self.nodes[r].sz - self.nodes[cb].off;
            let c = ch[j];
            self.cv_kid(p, k, l, r, j, c);
            self.cv_mono(p, k, l, r, s, a + 1, j);
            skip_to::<int>(ch, a + 1, e, j);
            self.ird_get(m1, p, k, a, c);
            m1.range_vals(r, e, c, self.nodes[cb].off, sz, self.nodes[c].off, self.nodes[c].sz, b);
        } else {
            self.ird_ofs(m1, p, k, a, l, r, n, ch, a, j);
            let cb = ch[j];
            let sz = self.nodes[r].off + self.nodes[r].sz - self.nodes[cb].off;
            self.cv_kid(p, k, l, r, j, cb);
            skip_to::<int>(ch, j, e, j);
            self.ird_get(m1, p, k, a, cb);
            m1.range_vals(r, e, cb, self.nodes[cb].off, sz, self.nodes[cb].off, self.nodes[cb].sz, b);
        }
    }

    pub(module) lemma ird_rs(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= e && e <= m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.nodes[self.nodes[p].ch[k + 1]].ch.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].keys.len() == m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures m1.child_step(self.nodes[p].ch[k + 1], e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        let b = s.len() - 1 - a;
        let j = a + 1 + e;
        skip_to::<int>(ch, a + 1, e, j);
        skip_len::<E>(s, a + 1);
        if e < b {
            let c = ch[j];
            let d = ch[j + 1];
            self.cv_kid(p, k, l, r, j, c);
            self.cv_step(p, k, l, r, s, j);
            self.cv_kid(p, k, l, r, j + 1, d);
            skip_to::<int>(ch, a + 1, e + 1, j + 1);
            skip_to::<E>(s, a + 1, e, j);
            self.ird_get(m1, p, k, a, d);
            self.ird_get(m1, p, k, a, c);
            m1.next_vals(r, e, c, d, self.nodes[c].off, self.nodes[c].sz, self.nodes[c].off + self.nodes[c].sz, s[j]);
        } else {
            m1.step_last(r, e);
        }
    }

    pub(module) lemma ird_les(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, q: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= q && q <= a + 1
        ensures m1.nodes[self.nodes[p].ch[k]].ch.len() == m1.nodes[self.nodes[p].ch[k]].len + 1 && m1.nodes[self.nodes[p].ch[k]].edge.len() == m1.nodes[self.nodes[p].ch[k]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k]].keys.len() == m1.nodes[self.nodes[p].ch[k]].len
        ensures forall e in 0..q { m1.child_ok(self.nodes[p].ch[k], e) }
        decreases q
    {
        self.ird_in(m1, p, k, a);
        self.ird_lnk(m1, p, k, a, 0);
        if q > 0 {
            self.ird_les(m1, p, k, a, q - 1);
            self.ird_lnk(m1, p, k, a, q - 1);
            self.ird_lrs(m1, p, k, a, q - 1);
            self.ird_ls(m1, p, k, a, q - 1);
            m1.ok_parts(self.nodes[p].ch[k], q - 1);
        }
    }

    pub(module) lemma ird_res(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, q: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 <= q && q <= m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].ch.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].edge.len() == m1.nodes[self.nodes[p].ch[k + 1]].len + 1
        ensures m1.nodes[self.nodes[p].ch[k + 1]].keys.len() == m1.nodes[self.nodes[p].ch[k + 1]].len
        ensures forall e in 0..q { m1.child_ok(self.nodes[p].ch[k + 1], e) }
        decreases q
    {
        self.ird_in(m1, p, k, a);
        self.ird_rnk(m1, p, k, a, 0);
        if q > 0 {
            self.ird_res(m1, p, k, a, q - 1);
            self.ird_rnk(m1, p, k, a, q - 1);
            self.ird_rrs(m1, p, k, a, q - 1);
            self.ird_rs(m1, p, k, a, q - 1);
            m1.ok_parts(self.nodes[p].ch[k + 1], q - 1);
        }
    }

    pub(module) lemma ird_parent_left(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, k) && m1.child_range(p, k) && m1.child_step(p, k)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, k);
        upd_same::<E>(self.nodes[p].keys, m1.nodes[p].keys, k, s[a]);
        self.ird_link(m1, p, k, a, l);
        irdp_o(p, k, l, r, self.nodes[l].len, a);
        m1.link_intro(p, k, l, self.nodes[p].edge[k]);
        if self.nodes[p].h == 1 {
            self.pair_leaves(p, k, l, r, s);
            run_take::<E>(self.gk, self.nodes[l].off, s, a);
            m1.range_vals(p, k, l, self.nodes[p].off, self.nodes[p].sz, self.nodes[l].off, a, self.nodes[p].len);
            m1.next_vals(p, k, l, r, self.nodes[l].off, a, self.nodes[l].off + a, s[a]);
        } else {
            let ca = ch[a];
            let cb = ch[a + 1];
            self.cv_kid(p, k, l, r, a, ca);
            self.cv_kid(p, k, l, r, a + 1, cb);
            self.cv_step(p, k, l, r, s, a);
            let sz = self.nodes[ca].off + self.nodes[ca].sz - self.nodes[l].off;
            m1.range_vals(p, k, l, self.nodes[p].off, self.nodes[p].sz, self.nodes[l].off, sz, self.nodes[p].len);
            m1.next_vals(p, k, l, r, self.nodes[l].off, sz, self.nodes[ca].off + self.nodes[ca].sz, s[a]);
        }
    }

    pub(module) lemma ird_parent_right(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, k + 1) && m1.child_range(p, k + 1) && m1.child_step(p, k + 1)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, k + 1);
        upd_keep::<E>(self.nodes[p].keys, m1.nodes[p].keys, k, s[a]);
        self.ird_link(m1, p, k, a, r);
        irdp_o(p, k + 1, l, r, self.nodes[l].len, a);
        m1.link_intro(p, k + 1, r, self.nodes[p].edge[k + 1]);
        let roff: int = if self.nodes[p].h == 1 {
            self.nodes[l].off + a + 1
        } else {
            self.nodes[ch[a + 1]].off
        };
        let sz: int = if self.nodes[p].h == 1 {
            s.len() - 1 - a
        } else {
            self.nodes[r].off + self.nodes[r].sz - self.nodes[ch[a + 1]].off
        };
        if self.nodes[p].h == 1 {
            self.pair_leaves(p, k, l, r, s);
        } else {
            self.cv_kid(p, k, l, r, a + 1, ch[a + 1]);
        }
        m1.range_vals(p, k + 1, r, self.nodes[p].off, self.nodes[p].sz, roff, sz, self.nodes[p].len);
        if k + 1 < self.nodes[p].len {
            self.next_of(p, k + 1);
            self.link_of(p, k + 2);
            let d = self.nodes[p].ch[k + 2];
            self.ird_get(m1, p, k, a, d);
            upd_other::<E>(self.nodes[p].keys, m1.nodes[p].keys, k, s[a], k + 1);
            m1.next_vals(p, k + 1, r, d, roff, sz, self.nodes[r].off + self.nodes[r].sz, self.nodes[p].keys[k + 1]);
        } else {
            m1.step_last(p, k + 1);
        }
    }

    pub(module) lemma ird_parent_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= e && e <= self.nodes[p].len && e != k && e != k + 1
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures m1.child_link(p, e) && m1.child_range(p, e) && m1.child_step(p, e)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        self.wf_at(p);
        self.inner_at(p);
        self.link_of(p, e);
        self.range_of(p, e);
        let c = self.nodes[p].ch[e];
        assert c != l && c != r by {
            self.wf_at(c);
            assert self.nodes[c].pidx == e && self.nodes[l].pidx == k && self.nodes[r].pidx == k + 1 by {};
        };
        self.ird_get(m1, p, k, a, c);
        upd_keep::<E>(self.nodes[p].keys, m1.nodes[p].keys, k, s[a]);
        self.ird_link(m1, p, k, a, c);
        irdp_o(p, e, l, r, self.nodes[l].len, a);
        m1.link_intro(p, e, c, self.nodes[p].edge[e]);
        m1.range_vals(
            p,
            e,
            c,
            self.nodes[p].off,
            self.nodes[p].sz,
            self.nodes[c].off,
            self.nodes[c].sz,
            self.nodes[p].len,
        );
        if e < self.nodes[p].len {
            self.next_of(p, e);
            self.link_of(p, e + 1);
            let d = self.nodes[p].ch[e + 1];
            self.ird_get(m1, p, k, a, d);
            upd_other::<E>(self.nodes[p].keys, m1.nodes[p].keys, k, s[a], e);
            m1.next_vals(
                p,
                e,
                c,
                d,
                self.nodes[c].off,
                self.nodes[c].sz,
                self.nodes[c].off + self.nodes[c].sz,
                self.nodes[p].keys[e],
            );
        } else {
            m1.step_last(p, e);
        }
    }

    pub(module) lemma ird_parent_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, q: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= q && q <= self.nodes[p].len + 1
        ensures m1.nodes[p].ch.len() == m1.nodes[p].len + 1 && m1.nodes[p].edge.len() == m1.nodes[p].len + 1 && m1.nodes[p].keys.len() == m1.nodes[p].len
        ensures forall e in 0..q { m1.child_ok(p, e) }
        decreases q
    {
        self.ird_parent_left(m1, p, k, a);
        self.ird_get(m1, p, k, a, p);
        if q > 0 {
            self.ird_parent_edges(m1, p, k, a, q - 1);
            let e = q - 1;
            if e == k {
                self.ird_parent_left(m1, p, k, a);
            } else if e == k + 1 {
                self.ird_parent_right(m1, p, k, a);
            } else {
                self.ird_parent_other(m1, p, k, a, e);
            }
            m1.ok_parts(p, e);
        }
    }

    pub(module) lemma ird_up(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        ensures m1.up_ok(i)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        self.ird_link(m1, p, k, a, i);
        self.root_par();
        self.wf_at(i);
        assert self.up_ok(i) by {};
        if i == 0 {
            irdp_o(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a);
            m1.up_root(i);
        } else {
            self.up_of(i);
            let q = self.nodes[i].par;
            if q == l || q == r {
                self.ird_up_kid(m1, p, k, a, i);
            } else {
                irdp_o(q, self.nodes[i].pidx, l, r, self.nodes[l].len, a);
                self.ird_get(m1, p, k, a, q);
                assert m1.nodes[q].ch == self.nodes[q].ch && m1.nodes[i].par == q && m1.nodes[i].pidx == self.nodes[i].pidx by {};
                m1.up_intro(i);
            }
        }
    }

    pub(module) lemma ird_up_kid(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 < i && i < self.nodes.len()
        requires self.nodes[i].par == self.nodes[p].ch[k] || self.nodes[i].par == self.nodes[p].ch[k + 1]
        ensures m1.up_ok(i)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.pair_of(p, k, l, r);
        self.wf_at(i);
        assert self.up_ok(i) by {};
        self.up_of(i);
        self.pair_mid(p, k, l, r);
        self.pch_def(l, r);
        let x = self.nodes[i].pidx;
        if self.nodes[i].par == l {
            cat_lo::<int>(self.nodes[l].ch, self.nodes[r].ch, x);
            self.ird_up_at(m1, p, k, a, i, x);
        } else {
            let j = self.nodes[l].len + 1 + x;
            cat_hi::<int>(self.nodes[l].ch, self.nodes[r].ch, x, j);
            self.ird_up_at(m1, p, k, a, i, j);
        }
    }

    pub(module) lemma ird_up_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int, j: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && self.nodes[p].h > 1 && 0 < i && i < self.nodes.len() && 0 <= p && p < self.nodes.len()
        requires 0 <= k && k + 1 < self.nodes[p].ch.len() && 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len()
        requires 0 <= self.nodes[p].ch[k + 1] && self.nodes[p].ch[k + 1] < self.nodes.len()
        requires 0 <= j && j < self.pch(self.nodes[p].ch[k], self.nodes[p].ch[k + 1]).len() && self.pch(
            self.nodes[p].ch[k],
            self.nodes[p].ch[k + 1],
        )[j] == i
        requires self.nodes[i].par == self.nodes[p].ch[k] && self.nodes[i].pidx == j && j <= self.nodes[self.nodes[p].ch[k]].len || self.nodes[i].par == self.nodes[p].ch[k + 1] && self.nodes[i].pidx == j - self.nodes[self.nodes[p].ch[k]].len - 1 && j > self.nodes[self.nodes[p].ch[k]].len
        requires self.nodes[self.nodes[i].par].h == self.nodes[i].h + 1
        ensures m1.up_ok(i)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let n = self.nodes[l].len + 1 + self.nodes[r].len;
        let ch = self.pch(l, r);
        self.pair_of(p, k, l, r);
        self.ird_link(m1, p, k, a, i);
        self.ird_ofs(m1, p, k, a, l, r, n, ch, a, a + 1);
        if j <= a {
            irdp_lo(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a, j);
            take_at::<int>(ch, a + 1, j);
            assert self.nodes[l].h == self.nodes[i].h + 1 by {};
        } else {
            irdp_hi(self.nodes[i].par, self.nodes[i].pidx, l, r, self.nodes[l].len, a, j);
            skip_to::<int>(ch, a + 1, j - a - 1, j);
            assert self.nodes[r].h == self.nodes[i].h + 1 by {};
        }
        m1.up_intro(i);
    }

    pub(module) lemma ird_p(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.model_ok(p)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.pair_of(p, k, l, r);
        self.ird_parent_edges(m1, p, k, a, self.nodes[p].len + 1);
        self.ird_up(m1, p, k, a, p);
        self.wf_at(p);
        m1.inner_intro(p);
        m1.model_intro_inner(p);
    }

    pub(module) lemma ird_l(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.model_ok(self.nodes[p].ch[k])
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.ird_up(m1, p, k, a, l);
        if self.nodes[p].h == 1 {
            let s = self.pk(l, self.nodes[p].keys[k], r);
            self.ird_open(m1, p, k, a, l, r, s, self.pch(l, r));
            self.pair_leaves(p, k, l, r, s);
            run_take::<E>(self.gk, self.nodes[l].off, s, a);
            assert forall j in 0..a { m1.gk[m1.nodes[l].off + j] == m1.nodes[l].keys[j] } by {};
            m1.leaf_intro(l);
            self.wf_at(0);
            m1.model_intro_leaf(l);
        } else {
            let n = self.nodes[l].len + 1 + self.nodes[r].len;
            let ch = self.pch(l, r);
            self.ird_ofs(m1, p, k, a, l, r, n, ch, a, a + 1);
            self.pair_of(p, k, l, r);
            self.cv_kid(p, k, l, r, a, ch[a]);
            self.ird_les(m1, p, k, a, a + 1);
            self.wf_at(l);
            self.wf_at(r);
            self.ok_range(l);
            self.ok_range(r);
            m1.inner_intro(l);
            m1.model_intro_inner(l);
        }
    }

    pub(module) lemma ird_r(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.model_ok(self.nodes[p].ch[k + 1])
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.ird_up(m1, p, k, a, r);
        if self.nodes[p].h == 1 {
            let s = self.pk(l, self.nodes[p].keys[k], r);
            self.ird_open(m1, p, k, a, l, r, s, self.pch(l, r));
            self.pair_leaves(p, k, l, r, s);
            run_skip::<E>(self.gk, self.nodes[l].off, s, a);
            assert forall j in 0..m1.nodes[r].len { m1.gk[m1.nodes[r].off + j] == m1.nodes[r].keys[j] } by {};
            m1.leaf_intro(r);
            self.wf_at(0);
            m1.model_intro_leaf(r);
        } else {
            let n = self.nodes[l].len + 1 + self.nodes[r].len;
            let ch = self.pch(l, r);
            self.ird_ofs(m1, p, k, a, l, r, n, ch, a, a + 1);
            self.pair_of(p, k, l, r);
            self.cv_kid(p, k, l, r, a + 1, ch[a + 1]);
            self.ird_res(m1, p, k, a, n - a);
            self.wf_at(r);
            self.ok_range(r);
            m1.inner_intro(r);
            m1.model_intro_inner(r);
        }
    }

    pub(module) lemma ird_kids(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int, q: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len() && i != p && i != self.nodes[p].ch[k] && i != self.nodes[p].ch[k + 1]
        requires self.inner_ok(i) && 0 <= q && q <= self.nodes[i].len + 1
        ensures forall e in 0..q {
            e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
        }
        decreases q
    {
        if q > 0 {
            self.ird_kids(m1, p, k, a, i, q - 1);
            self.ird_kid(m1, p, k, a, i, q - 1);
        }
    }

    pub(module) lemma ird_kid(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int, e: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len() && i != p && i != self.nodes[p].ch[k] && i != self.nodes[p].ch[k + 1]
        requires self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        ensures e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.ird_open(m1, p, k, a, l, r, self.pk(l, self.nodes[p].keys[k], r), self.pch(l, r));
        self.pair_of(p, k, l, r);
        self.link_of(i, e);
        let c = self.nodes[i].ch[e];
        self.ird_link(m1, p, k, a, c);
        irdp_o(i, e, l, r, self.nodes[l].len, a);
    }

    pub(module) lemma ird_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        requires i != p && i != self.nodes[p].ch[k] && i != self.nodes[p].ch[k + 1]
        ensures m1.model_ok(i)
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        let s = self.pk(l, self.nodes[p].keys[k], r);
        let ch = self.pch(l, r);
        self.ird_open(m1, p, k, a, l, r, s, ch);
        self.wf_at(i);
        self.ird_get(m1, p, k, a, i);
        if self.nodes[i].h > 0 {
            self.inner_at(i);
            self.ird_kids(m1, p, k, a, i, self.nodes[i].len + 1);
        }
        self.ird_up(m1, p, k, a, i);
        self.ok_up(m1, i);
    }

    pub(module) lemma ird_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, i: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= i && i < self.nodes.len()
        ensures m1.model_ok(i)
    {
        self.ird_in(m1, p, k, a);
        if i == p {
            self.ird_p(m1, p, k, a);
        } else if i == self.nodes[p].ch[k] {
            self.ird_l(m1, p, k, a);
        } else if i == self.nodes[p].ch[k + 1] {
            self.ird_r(m1, p, k, a);
        } else {
            self.ird_other(m1, p, k, a, i);
        }
    }

    pub(module) lemma ird_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int, q: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && 0 <= q && q <= self.nodes.len()
        ensures forall i in 0..q { trigger(m1.model_ok(i)) }
        decreases q
    {
        if q > 0 {
            self.ird_all(m1, p, k, a, q - 1);
            self.ird_node(m1, p, k, a, q - 1);
        }
    }

    pub(module) lemma ird_rel_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.model_wf() && self.ird_g(p, k, a) && k < self.nodes[p].len && self.nodes[p].h > 0
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len
        requires a <= CAPACITY as int && self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len() - 1 - a >= 0 && self.pk(
            self.nodes[p].ch[k],
            self.nodes[p].keys[k],
            self.nodes[p].ch[k + 1],
        ).len() - 1 - a <= CAPACITY as int
        requires self.nodes[p].h == 1 ==> self.nodes[self.nodes[p].ch[k]].h == 0
        requires self.nodes[p].h > 1 ==> self.nodes[self.nodes[p].ch[k]].ch.len() == self.nodes[self.nodes[p].ch[k]].len + 1 && self.nodes[self.nodes[p].ch[k + 1]].ch.len() == self.nodes[self.nodes[p].ch[k + 1]].len + 1 && self.nodes[self.nodes[p].ch[k]].keys.len() == self.nodes[self.nodes[p].ch[k]].len && self.nodes[self.nodes[p].ch[k + 1]].keys.len() == self.nodes[self.nodes[p].ch[k + 1]].len && self.nodes[self.nodes[p].ch[k]].edge.len() == self.nodes[self.nodes[p].ch[k]].len + 1 && self.nodes[self.nodes[p].ch[k + 1]].edge.len() == self.nodes[self.nodes[p].ch[k + 1]].len + 1
        requires self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == self.gk
        requires forall i in 0..self.nodes.len() {
            m1.nodes[i].len == self.ird_len_at(p, k, a, i) && m1.nodes[i].keys == self.ird_keys_at(p, k, a, i) && m1.nodes[i].ch == self.ird_ch_at(
                p,
                k,
                a,
                i,
            ) && m1.nodes[i].edge == self.ird_edge_at(p, k, a, i) && m1.nodes[i].off == self.ird_off_at(p, k, a, i) && m1.nodes[i].sz == self.ird_sz_at(
                p,
                k,
                a,
                i,
            )
        }
        ensures self.ird_rel(m1, p, k, a)
    {}

    pub(module) lemma ird_ups_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires 0 <= p && p < self.nodes.len() && 0 <= k && k + 1 < self.nodes[p].ch.len() && 0 <= self.nodes[p].ch[k] && self.nodes[p].ch[k] < self.nodes.len() && m1.nodes.len() == self.nodes.len()
        requires forall i in 0..self.nodes.len() {
            m1.nodes[i].par == ird_par(
                self.nodes[i].par,
                self.nodes[i].pidx,
                self.nodes[p].ch[k],
                self.nodes[p].ch[k + 1],
                self.nodes[self.nodes[p].ch[k]].len,
                a,
            ) && m1.nodes[i].pidx == ird_pidx(
                self.nodes[i].par,
                self.nodes[i].pidx,
                self.nodes[p].ch[k],
                self.nodes[p].ch[k + 1],
                self.nodes[self.nodes[p].ch[k]].len,
                a,
            )
        }
        ensures self.ird_ups(m1, p, k, a)
    {}

    pub(module) lemma ird_build(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.model_wf() && self.ird_g(p, k, a) && k < self.nodes[p].len && self.nodes[p].h > 0
        requires a <= CAPACITY as int && self.pk(self.nodes[p].ch[k], self.nodes[p].keys[k], self.nodes[p].ch[k + 1]).len() - 1 - a >= 0 && self.pk(
            self.nodes[p].ch[k],
            self.nodes[p].keys[k],
            self.nodes[p].ch[k + 1],
        ).len() - 1 - a <= CAPACITY as int
        requires m1.nodes == self.nodes_ird(p, k, a, self.nodes.len()) && m1.gk == self.gk
        ensures self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a) && m1.model_wf()
        ensures m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && self.same_ptrs_hs(m1) && self.same_ptrs(
            m1,
        ) && m1.gk == self.gk
    {
        let n = self.nodes.len();
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.keys_len(p);
        self.pair_of(p, k, l, r);
        if self.nodes[p].h > 1 {
            self.kid_lens(l, r);
        }
        self.nodes_ird_len(p, k, a, n);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall q in 0..i { m1.nodes[q].ptr == self.nodes[q].ptr && m1.nodes[q].h == self.nodes[q].h }
            invariant forall q in 0..i {
                m1.nodes[q].len == self.ird_len_at(p, k, a, q) && m1.nodes[q].keys == self.ird_keys_at(p, k, a, q) && m1.nodes[q].ch == self.ird_ch_at(
                    p,
                    k,
                    a,
                    q,
                ) && m1.nodes[q].edge == self.ird_edge_at(p, k, a, q) && m1.nodes[q].off == self.ird_off_at(p, k, a, q) && m1.nodes[q].sz == self.ird_sz_at(
                    p,
                    k,
                    a,
                    q,
                )
            }
            invariant forall q in 0..i {
                m1.nodes[q].par == ird_par(self.nodes[q].par, self.nodes[q].pidx, l, r, self.nodes[l].len, a) && m1.nodes[q].pidx == ird_pidx(
                    self.nodes[q].par,
                    self.nodes[q].pidx,
                    l,
                    r,
                    self.nodes[l].len,
                    a,
                )
            }
            decreases n - i
        {
            self.nodes_ird_get(p, k, a, n, i);
            i += 1;
        }
        self.same_ptrs_hs_in(m1);
        self.ird_rel_in(m1, p, k, a);
        self.ird_ups_in(m1, p, k, a);
        self.ird_wf(m1, p, k, a);
    }

    pub(module) lemma ird_wf(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures m1.model_wf() && m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && m1.gk == self.gk
        ensures self.same_ptrs_hs(m1) && self.same_ptrs(m1)
    {
        self.ird_root(m1, p, k, a);
        self.ird_all(m1, p, k, a, self.nodes.len());
        m1.wf_of_oks();
    }

    pub(module) lemma ird_root(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int, k: int, a: int)
        requires self.ird_rel(m1, p, k, a) && self.ird_ups(m1, p, k, a)
        ensures self.same_ptrs_hs(m1) && self.same_ptrs(m1) && m1.gk == self.gk
        ensures m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz
    {
        self.ird_in(m1, p, k, a);
        let l = self.nodes[p].ch[k];
        let r = self.nodes[p].ch[k + 1];
        self.ird_open(m1, p, k, a, l, r, self.pk(l, self.nodes[p].keys[k], r), self.pch(l, r));
        self.pair_of(p, k, l, r);
        self.ird_get(m1, p, k, a, 0);
        self.same_ptrs_hs_ptrs(m1);
    }
}
