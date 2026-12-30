// B-tree model split/root-growth proofs and memory-matching predicates.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::collections::btree::model_rebalance as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

extend<E, K, V> Model<E, K, V> {
    pub(module) lemma one_leaf(self: &Model<E, K, V>, key: E)
        requires self.nodes.len() == 1 && self.nodes[0].h == 0 && self.nodes[0].len == 1
        requires self.nodes[0].keys == Seq::<E>::empty().push(key) && self.nodes[0].edge == Seq::<usize>::empty()
        requires self.nodes[0].par == -1 && self.nodes[0].pidx == 0 && self.nodes[0].ch == Seq::<int>::empty()
        requires self.gk == Seq::<E>::empty().push(key) && self.nodes[0].off == 0 && self.nodes[0].sz == 1
        ensures self.model_wf() && self.nodes[0].off == 0 && self.nodes[0].sz == 1 && self.gk.len() == 1
    {
        assert self.up_ok(0) by {};
        assert forall j in 0..self.nodes[0].len { self.gk[self.nodes[0].off + j] == self.nodes[0].keys[j] } by {};
        self.leaf_intro(0);
        self.model_intro_leaf(0);
        assert forall i in 0..self.nodes.len() { self.model_ok(i) } by {};
    }

    pub(module) lemma parent_of(self: &Model<E, K, V>, c: int)
        requires self.wf_over(c) && c != 0
        ensures 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len() && self.nodes[c].par != c && self.nodes[self.nodes[c].par].h == self.nodes[c].h + 1
        ensures self.model_ok(self.nodes[c].par) && self.inner_lens(self.nodes[c].par)
        ensures 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].len && self.nodes[self.nodes[c].par].ch[self.nodes[c].pidx] == c
    {
        assert self.over_ok(c) by {};
        assert self.up_ok(c) by {};
        let q = self.nodes[c].par;
        assert 0 <= q && q < self.nodes.len() && self.nodes[q].h == self.nodes[c].h + 1 by {};
        assert q != c by {};
        assert self.model_ok(q) by {};
        assert self.nodes[q].h > 0 by {};
        assert self.inner_ok(q) by {};
        assert self.inner_lens(q) by {};
    }

    pub(module) spec fn split_len_at(self: &Model<E, K, V>, c: int, s: int, q: int, i: int) int
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q < self.nodes.len() && 0 <= i && i < self.nodes.len()
    {
        return if i == q {
            self.nodes[q].len + 1
        } else if i == c {
            s
        } else {
            self.nodes[i].len
        };
    }

    pub(module) spec fn split_keys_at(self: &Model<E, K, V>, c: int, s: int, q: int, e: int, i: int) Seq<E>
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q < self.nodes.len() && 0 <= i && i < self.nodes.len()
        requires 0 <= s && s < self.nodes[c].keys.len() && 0 <= e && e <= self.nodes[q].keys.len()
    {
        return if i == q {
            self.nodes[q].keys.take(e).push(self.nodes[c].keys[s]).concat(self.nodes[q].keys.skip(e))
        } else if i == c {
            self.nodes[c].keys.take(s)
        } else {
            self.nodes[i].keys
        };
    }

    pub(module) spec fn split_edge_at(self: &Model<E, K, V>, c: int, s: int, q: int, e: int, rb: usize, i: int) Seq<
        usize
    >
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q < self.nodes.len() && 0 <= i && i < self.nodes.len()
        requires 0 <= e && e + 1 <= self.nodes[q].edge.len()
    {
        return if i == q {
            self.nodes[q].edge.take(e + 1).push(rb).concat(self.nodes[q].edge.skip(e + 1))
        } else if i == c {
            cut_low::<usize>(self.nodes[c].edge, s, self.nodes[c].h)
        } else {
            self.nodes[i].edge
        };
    }

    pub(module) spec fn split_ch_at(self: &Model<E, K, V>, c: int, s: int, q: int, e: int, i: int) Seq<int>
        requires 0 <= c && c < self.nodes.len() && 0 <= q && q < self.nodes.len() && 0 <= i && i < self.nodes.len()
        requires 0 <= e && e + 1 <= self.nodes[q].ch.len()
    {
        return if i == q {
            self.nodes[q].ch.take(e + 1).push(self.nodes.len()).concat(self.nodes[q].ch.skip(e + 1))
        } else if i == c {
            cut_low::<int>(self.nodes[c].ch, s, self.nodes[c].h)
        } else {
            self.nodes[i].ch
        };
    }

    pub(module) spec fn split_sz_at(self: &Model<E, K, V>, c: int, s: int, i: int) int
        requires 0 <= c && c < self.nodes.len() && 0 <= i && i < self.nodes.len()
    {
        return if i == c {
            self.split_mid(c, s) - self.nodes[c].off
        } else {
            self.nodes[i].sz
        };
    }

    pub(module) spec fn split_old_entry(self: &Model<E, K, V>, c: int, s: int, rb: usize, i: int) NodeModel<E, K, V>
        requires 0 <= c && c < self.nodes.len() && 0 <= i && i < self.nodes.len()
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len()
        requires 0 <= s && s < self.nodes[c].keys.len()
        requires 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].keys.len()
        requires self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].edge.len() && self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].ch.len()
    {
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[i].ptr;
        nd.h = self.nodes[i].h;
        nd.len = self.split_len_at(c, s, q, i);
        nd.keys = self.split_keys_at(c, s, q, e, i);
        nd.edge = self.split_edge_at(c, s, q, e, rb, i);
        nd.par = self.par_after(c, s, self.nodes.len(), i);
        nd.pidx = self.pidx_after(q, e, c, s, i);
        nd.ch = self.split_ch_at(c, s, q, e, i);
        nd.off = self.nodes[i].off;
        nd.sz = self.split_sz_at(c, s, i);
        return nd;
    }

    pub(module) spec fn split_new_len(self: &Model<E, K, V>, s: int) int {
        return CAPACITY as int - s;
    }

    pub(module) spec fn split_new_off(self: &Model<E, K, V>, c: int, s: int) int
        requires 0 <= c && c < self.nodes.len()
    {
        return self.split_mid(c, s) + 1;
    }

    pub(module) spec fn split_new_sz(self: &Model<E, K, V>, c: int, s: int) int
        requires 0 <= c && c < self.nodes.len()
    {
        return self.nodes[c].off + self.nodes[c].sz - self.split_mid(c, s) - 1;
    }

    pub(module) spec fn split_new_pidx(self: &Model<E, K, V>, c: int) int
        requires 0 <= c && c < self.nodes.len()
    {
        return self.nodes[c].pidx + 1;
    }

    pub(module) spec fn split_new_entry(self: &Model<E, K, V>, c: int, s: int, rp: *mut Leaf<K, V>) NodeModel<E, K, V>
        requires 0 <= c && c < self.nodes.len() && 0 <= s + 1 && s + 1 <= self.nodes[c].keys.len()
    {
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = rp;
        nd.h = self.nodes[c].h;
        nd.len = self.split_new_len(s);
        nd.keys = self.nodes[c].keys.skip(s + 1);
        nd.edge = cut_high::<usize>(self.nodes[c].edge, s, self.nodes[c].h);
        nd.par = self.nodes[c].par;
        nd.pidx = self.split_new_pidx(c);
        nd.ch = cut_high::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        nd.off = self.split_new_off(c, s);
        nd.sz = self.split_new_sz(c, s);
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_split_pre(self: &Model<E, K, V>, c: int, s: int, rb: usize, k: int) Seq<
        NodeModel<E, K, V>
    >
        requires 0 <= c && c < self.nodes.len() && 0 <= k && k <= self.nodes.len()
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len()
        requires 0 <= s && s < self.nodes[c].keys.len()
        requires 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].keys.len()
        requires self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].edge.len() && self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].ch.len()
        decreases k
    {
        return if k == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_split_pre(c, s, rb, k - 1).push(self.split_old_entry(c, s, rb, k - 1))
        };
    }

    pub(module) spec fn nodes_split(self: &Model<E, K, V>, c: int, s: int, rp: *mut Leaf<K, V>, rb: usize) Seq<
        NodeModel<E, K, V>
    >
        requires 0 <= c && c < self.nodes.len()
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len()
        requires 0 <= s && s + 1 <= self.nodes[c].keys.len()
        requires 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].keys.len()
        requires self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].edge.len() && self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].ch.len()
    {
        return self.nodes_split_pre(c, s, rb, self.nodes.len()).push(self.split_new_entry(c, s, rp));
    }

    pub(module) lemma nodes_split_pre_len(self: &Model<E, K, V>, c: int, s: int, rb: usize, k: int)
        requires 0 <= c && c < self.nodes.len() && 0 <= k && k <= self.nodes.len()
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len()
        requires 0 <= s && s < self.nodes[c].keys.len()
        requires 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].keys.len()
        requires self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].edge.len() && self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].ch.len()
        ensures self.nodes_split_pre(c, s, rb, k).len() == k
        decreases k
    {
        if k > 0 {
            self.nodes_split_pre_len(c, s, rb, k - 1);
        }
    }

    pub(module) lemma nodes_split_pre_get(self: &Model<E, K, V>, c: int, s: int, rb: usize, k: int, i: int)
        requires 0 <= c && c < self.nodes.len() && 0 <= k && k <= self.nodes.len() && 0 <= i && i < k
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len()
        requires 0 <= s && s < self.nodes[c].keys.len()
        requires 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].keys.len()
        requires self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].edge.len() && self.nodes[c].pidx + 1 <= self.nodes[self.nodes[c].par].ch.len()
        ensures self.nodes_split_pre(c, s, rb, k).len() == k
        ensures self.nodes_split_pre(c, s, rb, k)[i].ptr == self.nodes[i].ptr && self.nodes_split_pre(c, s, rb, k)[i].h == self.nodes[i].h
        ensures self.nodes_split_pre(c, s, rb, k)[i].off == self.nodes[i].off
        ensures self.nodes_split_pre(c, s, rb, k)[i].len == self.split_len_at(c, s, self.nodes[c].par, i)
        ensures self.nodes_split_pre(c, s, rb, k)[i].keys == self.split_keys_at(
            c,
            s,
            self.nodes[c].par,
            self.nodes[c].pidx,
            i,
        )
        ensures self.nodes_split_pre(c, s, rb, k)[i].edge == self.split_edge_at(
            c,
            s,
            self.nodes[c].par,
            self.nodes[c].pidx,
            rb,
            i,
        )
        ensures self.nodes_split_pre(c, s, rb, k)[i].ch == self.split_ch_at(
            c,
            s,
            self.nodes[c].par,
            self.nodes[c].pidx,
            i,
        )
        ensures self.nodes_split_pre(c, s, rb, k)[i].sz == self.split_sz_at(c, s, i)
        ensures self.nodes_split_pre(c, s, rb, k)[i].par == self.par_after(c, s, self.nodes.len(), i)
        ensures self.nodes_split_pre(c, s, rb, k)[i].pidx == self.pidx_after(
            self.nodes[c].par,
            self.nodes[c].pidx,
            c,
            s,
            i,
        )
        decreases k
    {
        self.nodes_split_pre_len(c, s, rb, k - 1);
        if i < k - 1 {
            self.nodes_split_pre_get(c, s, rb, k - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_split_pre(c, s, rb, k)[k - 1], self.split_old_entry(c, s, rb, k - 1));
        }
    }

    @opaque
    pub(module) spec fn split_rel(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    ) bool {
        let n = self.nodes.len();
        if !self.wf_over(c) || self.nodes[c].len != CAPACITY as int + 1 || c == 0 || s < 1 || s > CAPACITY as int || m1.nodes.len() != n + 1 {
            return false;
        }
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        if q < 0 || q >= n || e < 0 || e > self.nodes[q].len || self.nodes[c].keys.len() != self.nodes[c].len {
            return false;
        }
        if self.nodes[q].keys.len() != self.nodes[q].len || self.nodes[q].edge.len() != self.nodes[q].len + 1 || self.nodes[q].ch.len() != self.nodes[q].len + 1 {
            return false;
        }
        return m1.gk == self.gk && node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (self.nodes[c].h == 0) && m1.nodes[n].ptr == rp && m1.nodes[n].h == self.nodes[c].h && m1.nodes[n].len == CAPACITY as int - s && m1.nodes[n].keys == self.nodes[c].keys.skip(
            s + 1,
        ) && m1.nodes[n].edge == cut_high::<usize>(self.nodes[c].edge, s, self.nodes[c].h) && m1.nodes[n].ch == cut_high::<
            int
        >(self.nodes[c].ch, s, self.nodes[c].h) && m1.nodes[n].par == q && m1.nodes[n].pidx == e + 1 && m1.nodes[n].off == self.split_mid(
            c,
            s,
        ) + 1 && m1.nodes[n].sz == self.nodes[c].off + self.nodes[c].sz - self.split_mid(c, s) - 1 && forall i in 0..n {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].len == self.split_len_at(
                c,
                s,
                q,
                i,
            ) && m1.nodes[i].keys == self.split_keys_at(c, s, q, e, i) && m1.nodes[i].edge == self.split_edge_at(
                c,
                s,
                q,
                e,
                rb,
                i,
            ) && m1.nodes[i].ch == self.split_ch_at(c, s, q, e, i) && m1.nodes[i].sz == self.split_sz_at(c, s, i) && m1.nodes[i].par == self.par_after(
                c,
                s,
                n,
                i,
            ) && m1.nodes[i].pidx == self.pidx_after(q, e, c, s, i)
        };
    }

    pub(module) lemma split_rel_in(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.wf_over(c) && self.nodes[c].len == CAPACITY as int + 1 && c != 0 && 1 <= s && s <= CAPACITY as int
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len() && 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].len
        requires self.nodes[c].keys.len() == self.nodes[c].len && self.nodes[self.nodes[c].par].keys.len() == self.nodes[self.nodes[c].par].len
        requires self.nodes[self.nodes[c].par].edge.len() == self.nodes[self.nodes[c].par].len + 1 && self.nodes[self.nodes[c].par].ch.len() == self.nodes[self.nodes[c].par].len + 1
        requires m1.nodes.len() == self.nodes.len() + 1 && m1.gk == self.gk && node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (self.nodes[c].h == 0)
        requires m1.nodes[self.nodes.len()].ptr == rp && m1.nodes[self.nodes.len()].h == self.nodes[c].h && m1.nodes[self.nodes.len()].len == CAPACITY as int - s && m1.nodes[self.nodes.len()].keys == self.nodes[c].keys.skip(
            s + 1,
        )
        requires m1.nodes[self.nodes.len()].edge == cut_high::<usize>(self.nodes[c].edge, s, self.nodes[c].h) && m1.nodes[self.nodes.len()].ch == cut_high::<
            int
        >(self.nodes[c].ch, s, self.nodes[c].h)
        requires m1.nodes[self.nodes.len()].par == self.nodes[c].par && m1.nodes[self.nodes.len()].pidx == self.nodes[c].pidx + 1 && m1.nodes[self.nodes.len()].off == self.split_mid(
            c,
            s,
        ) + 1 && m1.nodes[self.nodes.len()].sz == self.nodes[c].off + self.nodes[c].sz - self.split_mid(c, s) - 1
        requires forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].len == self.split_len_at(
                c,
                s,
                self.nodes[c].par,
                i,
            ) && m1.nodes[i].keys == self.split_keys_at(c, s, self.nodes[c].par, self.nodes[c].pidx, i)
        }
        requires forall i in 0..self.nodes.len() {
            m1.nodes[i].edge == self.split_edge_at(c, s, self.nodes[c].par, self.nodes[c].pidx, rb, i) && m1.nodes[i].ch == self.split_ch_at(
                c,
                s,
                self.nodes[c].par,
                self.nodes[c].pidx,
                i,
            ) && m1.nodes[i].sz == self.split_sz_at(c, s, i) && m1.nodes[i].par == self.par_after(
                c,
                s,
                self.nodes.len(),
                i,
            ) && m1.nodes[i].pidx == self.pidx_after(self.nodes[c].par, self.nodes[c].pidx, c, s, i)
        }
        ensures self.split_rel(m1, c, s, rp, rb)
    {}

    pub(module) lemma split_build_loop(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.wf_over(c) && self.nodes[c].len == CAPACITY as int + 1 && c != 0 && 1 <= s && s <= CAPACITY as int
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len() && 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].len
        requires self.nodes[c].keys.len() == self.nodes[c].len && self.nodes[self.nodes[c].par].keys.len() == self.nodes[self.nodes[c].par].len
        requires self.nodes[self.nodes[c].par].edge.len() == self.nodes[self.nodes[c].par].len + 1 && self.nodes[self.nodes[c].par].ch.len() == self.nodes[self.nodes[c].par].len + 1
        requires m1.nodes == self.nodes_split(c, s, rp, rb) && m1.gk == self.gk
        ensures m1.nodes.len() == self.nodes.len() + 1
        ensures forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].len == self.split_len_at(
                c,
                s,
                self.nodes[c].par,
                i,
            ) && m1.nodes[i].keys == self.split_keys_at(c, s, self.nodes[c].par, self.nodes[c].pidx, i)
        }
        ensures forall i in 0..self.nodes.len() {
            m1.nodes[i].edge == self.split_edge_at(c, s, self.nodes[c].par, self.nodes[c].pidx, rb, i) && m1.nodes[i].ch == self.split_ch_at(
                c,
                s,
                self.nodes[c].par,
                self.nodes[c].pidx,
                i,
            ) && m1.nodes[i].sz == self.split_sz_at(c, s, i) && m1.nodes[i].par == self.par_after(
                c,
                s,
                self.nodes.len(),
                i,
            ) && m1.nodes[i].pidx == self.pidx_after(self.nodes[c].par, self.nodes[c].pidx, c, s, i)
        }
    {
        let n = self.nodes.len();
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let pre = self.nodes_split_pre(c, s, rb, n);
        self.nodes_split_pre_len(c, s, rb, n);
        let ne = self.split_new_entry(c, s, rp);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall j in 0..i {
                m1.nodes[j].ptr == self.nodes[j].ptr && m1.nodes[j].h == self.nodes[j].h && m1.nodes[j].off == self.nodes[j].off && m1.nodes[j].len == self.split_len_at(
                    c,
                    s,
                    q,
                    j,
                ) && m1.nodes[j].keys == self.split_keys_at(c, s, q, e, j)
            }
            invariant forall j in 0..i {
                m1.nodes[j].edge == self.split_edge_at(c, s, q, e, rb, j) && m1.nodes[j].ch == self.split_ch_at(
                    c,
                    s,
                    q,
                    e,
                    j,
                ) && m1.nodes[j].sz == self.split_sz_at(c, s, j)
            }
            invariant forall j in 0..i {
                m1.nodes[j].par == self.par_after(c, s, n, j) && m1.nodes[j].pidx == self.pidx_after(q, e, c, s, j)
            }
            decreases n - i
        {
            push_at::<NodeModel<E, K, V>>(pre, ne, i);
            self.nodes_split_pre_get(c, s, rb, n, i);
            i += 1;
        }
    }

    pub(module) lemma split_build(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.wf_over(c) && self.nodes[c].len == CAPACITY as int + 1 && c != 0 && 1 <= s && s <= CAPACITY as int
        requires 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len() && 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].len
        requires self.nodes[c].keys.len() == self.nodes[c].len && self.nodes[self.nodes[c].par].keys.len() == self.nodes[self.nodes[c].par].len
        requires self.nodes[self.nodes[c].par].edge.len() == self.nodes[self.nodes[c].par].len + 1 && self.nodes[self.nodes[c].par].ch.len() == self.nodes[self.nodes[c].par].len + 1
        requires m1.nodes == self.nodes_split(c, s, rp, rb) && m1.gk == self.gk
        requires node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (self.nodes[c].h == 0)
        ensures self.split_rel(m1, c, s, rp, rb)
    {
        let n = self.nodes.len();
        let q = self.nodes[c].par;
        let pre = self.nodes_split_pre(c, s, rb, n);
        self.nodes_split_pre_len(c, s, rb, n);
        let ne = self.split_new_entry(c, s, rp);
        push_last::<NodeModel<E, K, V>>(pre, ne);
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = rp;
        nd.h = self.nodes[c].h;
        nd.len = self.split_new_len(s);
        nd.keys = self.nodes[c].keys.skip(s + 1);
        nd.edge = cut_high::<usize>(self.nodes[c].edge, s, self.nodes[c].h);
        nd.par = q;
        nd.pidx = self.split_new_pidx(c);
        nd.ch = cut_high::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        nd.off = self.split_new_off(c, s);
        nd.sz = self.split_new_sz(c, s);
        nm_eq::<E, K, V>(m1.nodes[n], nd);
        self.split_build_loop(m1, c, s, rp, rb);
        self.split_rel_in(m1, c, s, rp, rb);
    }

    pub(module) lemma split_unfold(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures 0 <= self.nodes[c].par && self.nodes[c].par < self.nodes.len() && 0 <= self.nodes[c].pidx && self.nodes[c].pidx <= self.nodes[self.nodes[c].par].len
        ensures self.nodes[c].keys.len() == self.nodes[c].len && self.nodes[self.nodes[c].par].keys.len() == self.nodes[self.nodes[c].par].len
        ensures self.nodes[self.nodes[c].par].edge.len() == self.nodes[self.nodes[c].par].len + 1 && self.nodes[self.nodes[c].par].ch.len() == self.nodes[self.nodes[c].par].len + 1
        ensures self.wf_over(c) && self.nodes[c].len == CAPACITY as int + 1 && c != 0 && 1 <= s && s <= CAPACITY as int
        ensures m1.nodes.len() == self.nodes.len() + 1 && m1.gk == self.gk
        ensures m1.nodes[self.nodes.len()].ptr == rp && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr
        }
        ensures node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (self.nodes[c].h == 0)
    {}

    pub(module) lemma split_get(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() + 1 && m1.gk == self.gk
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].off == self.nodes[i].off
        ensures m1.nodes[i].len == self.split_len_at(c, s, self.nodes[c].par, i)
        ensures m1.nodes[i].keys == self.split_keys_at(c, s, self.nodes[c].par, self.nodes[c].pidx, i)
        ensures m1.nodes[i].edge == self.split_edge_at(c, s, self.nodes[c].par, self.nodes[c].pidx, rb, i)
        ensures m1.nodes[i].ch == self.split_ch_at(c, s, self.nodes[c].par, self.nodes[c].pidx, i)
        ensures m1.nodes[i].sz == self.split_sz_at(c, s, i)
        ensures m1.nodes[i].par == self.par_after(c, s, self.nodes.len(), i)
        ensures m1.nodes[i].pidx == self.pidx_after(self.nodes[c].par, self.nodes[c].pidx, c, s, i)
    {}

    pub(module) lemma split_filled(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        z: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.filled(z) && (z < 0 || z == self.nodes[c].par || z == c)
        requires s < CAPACITY as int
        ensures m1.filled(-1)
    {
        let n = self.nodes.len();
        self.split_unfold(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_at_n(m1, c, s, rp, rb);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall j in 0..i { m1.nodes[j].len >= 1 }
            decreases n - i
        {
            self.split_get(m1, c, s, rp, rb, i);
            if i != c && i != self.nodes[c].par {
                self.fill_at(z, i);
            }
            i += 1;
        }
        m1.fill_of(-1);
    }

    pub(module) lemma split_lens(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.nodes.len() == self.nodes.len() + 1
        ensures self.wf_over(c) && self.nodes[c].len == CAPACITY as int + 1 && c != 0 && 1 <= s && s <= CAPACITY as int
        ensures m1.gk == self.gk
    {
        self.split_unfold(m1, c, s, rp, rb);
    }

    pub(module) lemma mid_leaf(self: &Model<E, K, V>, c: int, s: int)
        requires 0 <= c && c < self.nodes.len() && self.nodes[c].h == 0
        ensures self.split_mid(c, s) == self.nodes[c].off + s
    {}

    pub(module) lemma split_mid_of(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures self.nodes[c].keys.len() == self.nodes[c].len && self.nodes[c].off <= self.split_mid(c, s) && 0 <= self.split_mid(
            c,
            s,
        )
        ensures self.split_mid(c, s) < self.nodes[c].off + self.nodes[c].sz && self.split_mid(c, s) < self.gk.len()
        ensures self.gk[self.split_mid(c, s)] == self.nodes[c].keys[s] && self.nodes[c].h >= 0 && self.nodes[c].h <= self.nodes[0].h
        ensures self.nodes[c].h != 0 || self.split_mid(c, s) == self.nodes[c].off + s && self.nodes[c].sz == CAPACITY as int + 1
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        assert self.over_ok(c) by {};
        if self.nodes[c].h == 0 {
            self.over_leaf_of(c);
            self.over_key(c, s);
            self.mid_leaf(c, s);
        } else {
            self.over_inner_of(c);
            self.link_of(c, s);
            self.next_of(c, s);
            self.range_of(c, s);
            self.mid_inner(c, s);
        }
    }

    pub(module) lemma split_at_c(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.nodes[c].h == self.nodes[c].h && m1.nodes[c].len == s && m1.nodes[c].keys == self.nodes[c].keys.take(
            s,
        ) && m1.nodes[c].off == self.nodes[c].off
        ensures m1.nodes[c].sz == self.split_mid(c, s) - self.nodes[c].off && m1.nodes[c].ptr == self.nodes[c].ptr
        ensures m1.nodes[c].ch == cut_low::<int>(self.nodes[c].ch, s, self.nodes[c].h) && m1.nodes[c].edge == cut_low::<
            usize
        >(self.nodes[c].edge, s, self.nodes[c].h)
        ensures m1.nodes[c].par == self.nodes[c].par && m1.nodes[c].pidx == self.nodes[c].pidx && m1.nodes[self.nodes[c].par].ch[self.nodes[c].pidx] == c
        ensures m1.nodes[self.nodes[c].par].ch.len() == self.nodes[self.nodes[c].par].ch.len() + 1 && m1.nodes[self.nodes[c].par].h == self.nodes[c].h + 1 && m1.nodes[0].h == self.nodes[0].h
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.split_get(m1, c, s, rp, rb, c);
        self.split_get(m1, c, s, rp, rb, q);
        self.split_get(m1, c, s, rp, rb, 0);
        self.par_same(c, s, n, c);
        self.pidx_same(q, e, c, s, c);
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
    }

    pub(module) lemma split_at_n(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.nodes[self.nodes.len()].h == self.nodes[c].h && m1.nodes[self.nodes.len()].len == CAPACITY as int - s && m1.nodes[self.nodes.len()].ptr == rp
        ensures m1.nodes[self.nodes.len()].keys == self.nodes[c].keys.skip(s + 1)
        ensures m1.nodes[self.nodes.len()].off == self.split_mid(c, s) + 1
        ensures m1.nodes[self.nodes.len()].sz == self.nodes[c].off + self.nodes[c].sz - self.split_mid(c, s) - 1
        ensures m1.nodes[self.nodes.len()].ch == cut_high::<int>(self.nodes[c].ch, s, self.nodes[c].h)
        ensures m1.nodes[self.nodes.len()].edge == cut_high::<usize>(self.nodes[c].edge, s, self.nodes[c].h)
        ensures m1.nodes[self.nodes.len()].par == self.nodes[c].par && m1.nodes[self.nodes.len()].pidx == self.nodes[c].pidx + 1
        ensures m1.nodes[self.nodes[c].par].ch[self.nodes[c].pidx + 1] == self.nodes.len() && m1.nodes[self.nodes[c].par].edge[self.nodes[c].pidx + 1] == rb
        ensures node_at::<K, V>(rb) == rp && rb != 0 && (rb & 1) == 1 == (self.nodes[c].h == 0)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.split_get(m1, c, s, rp, rb, q);
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        ins_seq::<usize>(self.nodes[q].edge, e + 1, rb);
    }

    pub(module) lemma split_at_p(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.nodes[self.nodes[c].par].len == self.nodes[self.nodes[c].par].len + 1 && m1.nodes[self.nodes[c].par].h == self.nodes[self.nodes[c].par].h
        ensures m1.nodes[self.nodes[c].par].keys == self.nodes[self.nodes[c].par].keys.take(self.nodes[c].pidx).push(
            self.nodes[c].keys[s],
        ).concat(self.nodes[self.nodes[c].par].keys.skip(self.nodes[c].pidx))
        ensures m1.nodes[self.nodes[c].par].ch == self.nodes[self.nodes[c].par].ch.take(self.nodes[c].pidx + 1).push(
            self.nodes.len(),
        ).concat(self.nodes[self.nodes[c].par].ch.skip(self.nodes[c].pidx + 1))
        ensures m1.nodes[self.nodes[c].par].edge == self.nodes[self.nodes[c].par].edge.take(self.nodes[c].pidx + 1).push(
            rb,
        ).concat(self.nodes[self.nodes[c].par].edge.skip(self.nodes[c].pidx + 1))
        ensures m1.nodes[self.nodes[c].par].off == self.nodes[self.nodes[c].par].off && m1.nodes[self.nodes[c].par].sz == self.nodes[self.nodes[c].par].sz
        ensures m1.nodes[self.nodes[c].par].par == self.nodes[self.nodes[c].par].par && m1.nodes[self.nodes[c].par].pidx == self.nodes[self.nodes[c].par].pidx
        ensures m1.nodes[self.nodes[c].par].ptr == self.nodes[self.nodes[c].par].ptr
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.split_get(m1, c, s, rp, rb, q);
        if q != 0 {
            self.up_of(q);
        }
        self.par_same(c, s, n, q);
        self.pidx_same(q, e, c, s, q);
    }

    pub(module) lemma split_at_other(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i < self.nodes.len() && i != c && i != self.nodes[c].par
        ensures m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ptr == self.nodes[i].ptr
        ensures m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        ensures m1.nodes[i].par == self.par_after(c, s, self.nodes.len(), i)
        ensures m1.nodes[i].pidx == self.pidx_after(self.nodes[c].par, self.nodes[c].pidx, c, s, i)
    {
        self.split_get(m1, c, s, rp, rb, i);
    }

    pub(module) lemma split_ok_c(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires self.nodes[c].h == 0
        ensures m1.model_ok(c)
    {
        self.over_leaf_of(c);
        self.split_mid_of(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_c(m1, c, s, rp, rb);
        let o = self.nodes[c].off;
        take_keys::<E>(self.gk, m1.gk, o, CAPACITY as int + 1, self.nodes[c].keys, s, m1.nodes[c].keys);
        m1.leaf_intro(c);
        assert c != 0 && m1.nodes[c].par == self.nodes[c].par by {};
        assert m1.up_ok(c) by {};
        m1.model_intro_leaf(c);
    }

    pub(module) lemma split_hedge(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        requires 0 <= j && j <= if right {
            CAPACITY as int - s
        } else {
            s
        }
        ensures m1.child_ok(
            if right {
                self.nodes.len()
            } else {
                c
            },
            j,
        )
    {
        self.split_lens(m1, c, s, rp, rb);
        let h = if right {
            self.nodes.len() as int
        } else {
            c
        };
        if right {
            self.split_at_n(m1, c, s, rp, rb);
        } else {
            self.split_at_c(m1, c, s, rp, rb);
        }
        self.split_half_link(m1, c, s, rp, rb, right, j);
        self.split_half_range(m1, c, s, rp, rb, right, j);
        self.split_half_step(m1, c, s, rp, rb, right, j);
        m1.child_intro(h, j);
    }

    pub(module) lemma split_half_link(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        requires 0 <= j && j <= if right {
            CAPACITY as int - s
        } else {
            s
        }
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].ch.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len + 1
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].edge.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len + 1
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].keys.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len
        ensures j <= m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len && m1.child_link(
            if right {
                self.nodes.len()
            } else {
                c
            },
            j,
        )
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_mid_of(m1, c, s, rp, rb);
        self.over_inner_of(c);
        let n = self.nodes.len();
        let h: int = if right {
            n
        } else {
            c
        };
        let jj = if right {
            j + s + 1
        } else {
            j
        };
        assert self.nodes[c].ch.len() == CAPACITY as int + 2 && self.nodes[c].edge.len() == CAPACITY as int + 2 by {};
        cut_in::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        cut_in::<usize>(self.nodes[c].edge, s, self.nodes[c].h);
        if right {
            self.split_at_n(m1, c, s, rp, rb);
            skip_len::<int>(self.nodes[c].ch, s + 1);
            skip_len::<usize>(self.nodes[c].edge, s + 1);
            skip_len::<E>(self.nodes[c].keys, s + 1);
            skip_at::<int>(self.nodes[c].ch, s + 1, j);
            skip_at::<usize>(self.nodes[c].edge, s + 1, j);
        } else {
            self.split_at_c(m1, c, s, rp, rb);
            take_len::<int>(self.nodes[c].ch, s + 1);
            take_len::<usize>(self.nodes[c].edge, s + 1);
            take_len::<E>(self.nodes[c].keys, s);
            take_at::<int>(self.nodes[c].ch, s + 1, j);
            take_at::<usize>(self.nodes[c].edge, s + 1, j);
        }
        self.link_of(c, jj);
        let x = self.nodes[c].ch[jj];
        self.parent_of(c);
        assert self.nodes[x].h == self.nodes[c].h - 1 && self.nodes[self.nodes[c].par].h == self.nodes[c].h + 1 by {};
        assert x != c && x != self.nodes[c].par by {};
        self.split_at_other(m1, c, s, rp, rb, x);
        if right {
            self.par_moved(c, s, n, x);
            self.pidx_moved(self.nodes[c].par, self.nodes[c].pidx, c, s, x);
        } else {
            self.par_same(c, s, n, x);
            self.pidx_same(self.nodes[c].par, self.nodes[c].pidx, c, s, x);
        }
        tag_same(self.nodes[c].edge[jj], m1.nodes[h].edge[j], self.nodes[c].h, m1.nodes[h].h);
        m1.link_intro(h, j, x, self.nodes[c].edge[jj]);
    }

    pub(module) lemma split_half_range(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        requires 0 <= j && j <= if right {
            CAPACITY as int - s
        } else {
            s
        }
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].ch.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len + 1
        ensures j <= m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len && m1.child_range(
            if right {
                self.nodes.len()
            } else {
                c
            },
            j,
        )
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_mid_of(m1, c, s, rp, rb);
        self.over_inner_of(c);
        let n = self.nodes.len();
        let md = self.split_mid(c, s);
        let jj = if right {
            j + s + 1
        } else {
            j
        };
        assert self.nodes[c].ch.len() == CAPACITY as int + 2 && self.nodes[c].edge.len() == CAPACITY as int + 2 by {};
        cut_in::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        cut_in::<usize>(self.nodes[c].edge, s, self.nodes[c].h);
        if right {
            self.split_at_n(m1, c, s, rp, rb);
            skip_len::<int>(self.nodes[c].ch, s + 1);
            skip_len::<usize>(self.nodes[c].edge, s + 1);
            skip_len::<E>(self.nodes[c].keys, s + 1);
            skip_at::<int>(self.nodes[c].ch, s + 1, j);
        } else {
            self.split_at_c(m1, c, s, rp, rb);
            take_len::<int>(self.nodes[c].ch, s + 1);
            take_len::<usize>(self.nodes[c].edge, s + 1);
            take_len::<E>(self.nodes[c].keys, s);
            take_at::<int>(self.nodes[c].ch, s + 1, j);
        }
        self.link_of(c, jj);
        self.range_of(c, jj);
        let x = self.nodes[c].ch[jj];
        self.parent_of(c);
        assert self.nodes[x].h == self.nodes[c].h - 1 && self.nodes[self.nodes[c].par].h == self.nodes[c].h + 1 by {};
        assert x != c && x != self.nodes[c].par by {};
        self.split_at_other(m1, c, s, rp, rb, x);
        if right {
            self.mid_before(c, s, jj);
            m1.range_vals(
                n,
                j,
                x,
                md + 1,
                self.nodes[c].off + self.nodes[c].sz - md - 1,
                self.nodes[x].off,
                self.nodes[x].sz,
                CAPACITY as int - s,
            );
        } else {
            self.mid_after(c, s, j);
            m1.range_vals(c, j, x, self.nodes[c].off, md - self.nodes[c].off, self.nodes[x].off, self.nodes[x].sz, s);
        }
    }

    pub(module) lemma split_half_step(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        requires 0 <= j && j <= if right {
            CAPACITY as int - s
        } else {
            s
        }
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].ch.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len + 1
        ensures m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].keys.len() == m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len
        ensures j <= m1.nodes[if right {
            self.nodes.len()
        } else {
            c
        }].len && m1.child_step(
            if right {
                self.nodes.len()
            } else {
                c
            },
            j,
        )
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_mid_of(m1, c, s, rp, rb);
        self.over_inner_of(c);
        let n = self.nodes.len();
        let h: int = if right {
            n
        } else {
            c
        };
        let lim = if right {
            CAPACITY as int - s
        } else {
            s
        };
        let jj = if right {
            j + s + 1
        } else {
            j
        };
        assert self.nodes[c].ch.len() == CAPACITY as int + 2 && self.nodes[c].edge.len() == CAPACITY as int + 2 by {};
        cut_in::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        cut_in::<usize>(self.nodes[c].edge, s, self.nodes[c].h);
        if right {
            self.split_at_n(m1, c, s, rp, rb);
            skip_len::<int>(self.nodes[c].ch, s + 1);
            skip_len::<usize>(self.nodes[c].edge, s + 1);
            skip_len::<E>(self.nodes[c].keys, s + 1);
        } else {
            self.split_at_c(m1, c, s, rp, rb);
            take_len::<int>(self.nodes[c].ch, s + 1);
            take_len::<usize>(self.nodes[c].edge, s + 1);
            take_len::<E>(self.nodes[c].keys, s);
        }
        if j < lim {
            self.link_of(c, jj);
            self.link_of(c, jj + 1);
            self.next_of(c, jj);
            let x = self.nodes[c].ch[jj];
            let d = self.nodes[c].ch[jj + 1];
            self.parent_of(c);
            assert self.nodes[x].h == self.nodes[c].h - 1 && self.nodes[d].h == self.nodes[c].h - 1 && self.nodes[self.nodes[c].par].h == self.nodes[c].h + 1 by {};
            assert x != c && x != self.nodes[c].par && d != c && d != self.nodes[c].par by {};
            self.split_at_other(m1, c, s, rp, rb, x);
            self.split_at_other(m1, c, s, rp, rb, d);
            if right {
                skip_at::<int>(self.nodes[c].ch, s + 1, j);
                skip_at::<int>(self.nodes[c].ch, s + 1, j + 1);
                skip_at::<E>(self.nodes[c].keys, s + 1, j);
                m1.step_vals(n, j, x, d, self.nodes[c].off + self.nodes[c].sz, self.nodes[c].keys[jj]);
            } else {
                self.link_of(c, s);
                self.range_of(c, j + 1);
                self.edge_ends(c, j + 1, s);
                self.mid_inner(c, s);
                take_at::<int>(self.nodes[c].ch, s + 1, j);
                take_at::<int>(self.nodes[c].ch, s + 1, j + 1);
                take_at::<E>(self.nodes[c].keys, s, j);
                m1.step_intro(c, j, x, d);
            }
        } else {
            m1.step_intro(h, j, 0, 0);
        }
    }

    pub(module) lemma split_hedges(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
        k: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        requires 0 <= k && k <= if right {
            CAPACITY as int - s
        } else {
            s
        } + 1
        ensures forall j in 0..k {
            m1.child_ok(
                if right {
                    self.nodes.len()
                } else {
                    c
                },
                j,
            )
        }
        decreases k
    {
        if k > 0 {
            self.split_hedges(m1, c, s, rp, rb, right, k - 1);
            self.split_hedge(m1, c, s, rp, rb, right, k - 1);
        }
    }

    pub(module) lemma split_ok_half_in(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        right: bool,
    )
        requires self.split_rel(m1, c, s, rp, rb) && self.nodes[c].h > 0
        ensures m1.model_ok(
            if right {
                self.nodes.len()
            } else {
                c
            },
        )
    {
        self.split_lens(m1, c, s, rp, rb);
        self.split_mid_of(m1, c, s, rp, rb);
        self.split_at_c(m1, c, s, rp, rb);
        let h = if right {
            self.nodes.len() as int
        } else {
            c
        };
        let lim = if right {
            CAPACITY as int - s
        } else {
            s
        };
        if right {
            self.split_at_n(m1, c, s, rp, rb);
            self.split_up_n(m1, c, s, rp, rb);
        } else {
            self.split_up_c(m1, c, s, rp, rb);
        }
        self.split_half_link(m1, c, s, rp, rb, right, 0);
        self.split_hedges(m1, c, s, rp, rb, right, lim + 1);
        m1.inner_intro(h);
        assert m1.nodes[0].h == self.nodes[0].h && m1.nodes[h].h == self.nodes[c].h && m1.gk == self.gk && self.nodes[c].off + self.nodes[c].sz <= self.gk.len() by {};
        m1.model_intro_inner(h);
    }

    pub(module) lemma split_up_c(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.up_ok(c)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_at_c(m1, c, s, rp, rb);
        assert m1.nodes[c].par == self.nodes[c].par && 0 <= self.nodes[c].par && self.nodes[c].par < m1.nodes.len() by {};
        m1.up_intro(c);
    }

    pub(module) lemma split_up_n(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.up_ok(self.nodes.len())
    {
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_n(m1, c, s, rp, rb);
        let n = self.nodes.len();
        self.parent_of(c);
        self.split_at_p(m1, c, s, rp, rb);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        assert m1.nodes[q].ch.len() == self.nodes[q].len + 2 by {};
        assert 0 <= m1.nodes[n].par && m1.nodes[n].par < m1.nodes.len() by {};
        assert 0 <= m1.nodes[n].pidx && m1.nodes[n].pidx < m1.nodes[m1.nodes[n].par].ch.len() by {};
        assert m1.nodes[m1.nodes[n].par].ch[m1.nodes[n].pidx] == n by {};
        assert m1.nodes[n].par == q && m1.nodes[n].h == self.nodes[c].h by {};
        assert self.nodes[q].h == self.nodes[c].h + 1 && m1.nodes[q].h == self.nodes[q].h by {};
        assert m1.nodes[q].h == m1.nodes[n].h + 1 by {};
        assert n != 0 && 0 <= n && n < m1.nodes.len() by {};
        m1.up_intro(n);
    }

    pub(module) lemma split_ok_n(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires self.nodes[c].h == 0
        ensures m1.model_ok(self.nodes.len())
    {
        self.over_leaf_of(c);
        self.split_mid_of(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_n(m1, c, s, rp, rb);
        let n = self.nodes.len();
        let o = self.nodes[c].off + s + 1;
        skip_keys::<E>(
            self.gk,
            m1.gk,
            self.nodes[c].off,
            o,
            CAPACITY as int + 1,
            self.nodes[c].keys,
            s + 1,
            m1.nodes[n].keys,
        );
        assert self.nodes[c].sz == CAPACITY as int + 1 && self.nodes[c].off + self.nodes[c].sz <= self.gk.len() by {};
        assert 0 <= m1.nodes[n].off && m1.nodes[n].off + m1.nodes[n].sz <= m1.gk.len() by {};
        m1.leaf_intro(n);
        assert n != 0 by {};
        self.split_up_n(m1, c, s, rp, rb);
        self.split_get(m1, c, s, rp, rb, 0);
        assert self.nodes[c].h == 0 && self.nodes[c].h <= self.nodes[0].h by {};
        assert m1.nodes[n].h == 0 && 0 <= m1.nodes[0].h by {};
        assert 0 <= m1.nodes[n].len && m1.nodes[n].len <= CAPACITY as int && m1.nodes[n].keys.len() == m1.nodes[n].len by {};
        assert 0 <= m1.nodes[n].sz by {};
        m1.model_intro_leaf(n);
    }

    pub(module) spec fn same_child(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int) bool {
        return 0 <= x && x < self.nodes.len() && x < m1.nodes.len() && m1.nodes[x].h == self.nodes[x].h && m1.nodes[x].par == self.nodes[x].par && m1.nodes[x].pidx == self.nodes[x].pidx && m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz && m1.nodes[x].ptr == self.nodes[x].ptr;
    }

    pub(module) lemma same_edge(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && i < m1.nodes.len() && m1.gk == self.gk
        requires m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].off == self.nodes[i].off
        requires m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires self.nodes[i].h > 0 && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        requires self.same_child(m1, self.nodes[i].ch[e]) && (e >= self.nodes[i].len || self.same_child(
            m1,
            self.nodes[i].ch[e + 1],
        ))
        ensures m1.child_ok(i, e)
    {
        self.child_at(i, e);
        let x = self.nodes[i].ch[e];
        assert self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e) by {};
        assert m1.nodes[i].ch[e] == x && m1.nodes[i].edge[e] == self.nodes[i].edge[e] by {};
        assert m1.child_link(i, e) by {};
        assert m1.child_range(i, e) by {};
        if e < self.nodes[i].len {
            assert self.child_next(i, e) by {};
            assert m1.nodes[i].ch[e + 1] == self.nodes[i].ch[e + 1] && m1.nodes[i].keys[e] == self.nodes[i].keys[e] by {};
            assert m1.child_next(i, e) by {};
        }
        assert m1.child_step(i, e) by {};
    }

    pub(module) lemma same_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, k: int)
        requires 0 <= i && i < self.nodes.len() && i < m1.nodes.len() && m1.gk == self.gk
        requires m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].off == self.nodes[i].off
        requires m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires self.nodes[i].h > 0 && self.inner_ok(i) && 0 <= k && k <= self.nodes[i].len + 1
        requires forall e in 0..self.nodes[i].len + 1 { self.same_child(m1, self.nodes[i].ch[e]) }
        ensures forall e in 0..k { m1.child_ok(i, e) }
        decreases k
    {
        if k > 0 {
            self.same_edges(m1, i, k - 1);
            self.child_at(i, k - 1);
            self.same_edge(m1, i, k - 1);
        }
    }

    pub(module) lemma same_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && i < m1.nodes.len() && m1.gk == self.gk
        requires m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].off == self.nodes[i].off
        requires m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires self.model_ok(i) && m1.nodes[0].h >= self.nodes[0].h && m1.up_ok(i)
        requires self.nodes[i].h == 0 || forall e in 0..self.nodes[i].len + 1 {
            self.same_child(m1, self.nodes[i].ch[e])
        }
        ensures m1.model_ok(i)
    {
        if self.nodes[i].h == 0 {
            self.leaf_of(i);
            assert forall j in 0..self.nodes[i].len { self.gk[self.nodes[i].off + j] == self.nodes[i].keys[j] } by {};
            take_keys::<E>(
                self.gk,
                m1.gk,
                self.nodes[i].off,
                self.nodes[i].len,
                self.nodes[i].keys,
                self.nodes[i].len,
                m1.nodes[i].keys,
            );
            m1.leaf_intro(i);
            m1.model_intro_leaf(i);
        } else {
            self.inner_at(i);
            self.child_at(i, 0);
            self.same_edges(m1, i, self.nodes[i].len + 1);
            m1.inner_intro(i);
            m1.model_intro_inner(i);
        }
    }

    pub(module) lemma split_same(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        x: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= x && x < self.nodes.len() && x != c && self.nodes[x].par != self.nodes[c].par && self.nodes[x].par != c
        ensures self.same_child(m1, x)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        if x == self.nodes[c].par {
            self.split_at_p(m1, c, s, rp, rb);
        } else {
            self.split_at_other(m1, c, s, rp, rb, x);
            self.par_same(c, s, self.nodes.len(), x);
            self.pidx_same(self.nodes[c].par, self.nodes[c].pidx, c, s, x);
            assert m1.nodes[x].par == self.nodes[x].par && m1.nodes[x].pidx == self.nodes[x].pidx by {};
            assert m1.nodes[x].h == self.nodes[x].h && m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz && m1.nodes[x].ptr == self.nodes[x].ptr by {};
            assert x < m1.nodes.len() by {};
        }
    }

    pub(module) lemma split_children(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
        k: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].h > 0 && self.model_ok(
            i,
        )
        requires 0 <= k && k <= self.nodes[i].len + 1
        ensures forall e in 0..k { self.same_child(m1, self.nodes[i].ch[e]) }
        decreases k
    {
        if k > 0 {
            self.split_children(m1, c, s, rp, rb, i, k - 1);
            self.inner_at(i);
            self.child_at(i, k - 1);
            assert self.child_link(i, k - 1) by {};
            let x = self.nodes[i].ch[k - 1];
            assert 0 <= x && x < self.nodes.len() && self.nodes[x].par == i by {};
            assert x != c by {};
            self.split_same(m1, c, s, rp, rb, x);
        }
    }

    pub(module) lemma split_up_other(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i < self.nodes.len() && i != c && i != self.nodes[c].par
        ensures m1.up_ok(i)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_other(m1, c, s, rp, rb, i);
        assert self.model_ok(i) && self.up_ok(i) by {};
        if i == 0 {
            assert self.nodes[0].par == -1 by {};
            self.par_same(c, s, self.nodes.len(), 0);
            assert m1.nodes[0].par == -1 by {};
            m1.root_up();
        } else if self.nodes[i].par == self.nodes[c].par {
            self.split_up_sib(m1, c, s, rp, rb, i);
        } else if self.nodes[i].par == c {
            self.split_up_kid(m1, c, s, rp, rb, i);
        } else {
            self.split_up_far(m1, c, s, rp, rb, i);
        }
    }

    pub(module) lemma split_mpidx(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i < self.nodes.len()
        ensures m1.nodes[i].pidx == self.pidx_after(self.nodes[c].par, self.nodes[c].pidx, c, s, i) && m1.nodes[i].par == self.par_after(
            c,
            s,
            self.nodes.len(),
            i,
        )
    {
        self.split_get(m1, c, s, rp, rb, i);
    }

    pub(module) lemma split_up_sib(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 < i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].par == self.nodes[c].par
        ensures m1.up_ok(i)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.up_from(c, i);
        self.up_of(i);
        self.split_get(m1, c, s, rp, rb, i);
        self.split_at_p(m1, c, s, rp, rb);
        self.par_same(c, s, self.nodes.len(), i);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        assert self.nodes[i].pidx != e by {};
        if self.nodes[i].pidx < e {
            self.pidx_same(q, e, c, s, i);
            ins_before::<int>(self.nodes[q].ch, e + 1, n, self.nodes[i].pidx);
        } else {
            self.pidx_more(q, e, c, s, i);
            ins_after::<int>(self.nodes[q].ch, e + 1, n, self.nodes[i].pidx + 1);
        }
        m1.up_intro(i);
    }

    pub(module) lemma split_up_kept(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 < i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].par == c
        requires self.nodes[i].pidx <= s
        ensures m1.up_ok(i)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_other(m1, c, s, rp, rb, i);
        self.up_from(c, i);
        self.up_of(i);
        assert self.model_ok(i) by {};
        assert self.nodes[c].h > 0 by {};
        self.over_inner_of(c);
        let n = self.nodes.len();
        let k = self.nodes[i].pidx;
        assert self.nodes[c].ch.len() == CAPACITY as int + 2 by {};
        cut_in::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        self.split_at_c(m1, c, s, rp, rb);
        self.par_same(c, s, n, i);
        self.pidx_same(self.nodes[c].par, self.nodes[c].pidx, c, s, i);
        let t = self.nodes[c].ch.take(s + 1);
        assert m1.nodes[c].ch == t && t.len() == s + 1 by {};
        take_at::<int>(self.nodes[c].ch, s + 1, k);
        m1.up_intro(i);
    }

    pub(module) lemma split_up_moved(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 < i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].par == c
        requires self.nodes[i].pidx > s
        ensures m1.up_ok(i)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_other(m1, c, s, rp, rb, i);
        self.up_from(c, i);
        self.up_of(i);
        assert self.model_ok(i) by {};
        assert self.nodes[c].h > 0 by {};
        self.over_inner_of(c);
        let n = self.nodes.len();
        let k = self.nodes[i].pidx;
        assert self.nodes[c].ch.len() == CAPACITY as int + 2 by {};
        cut_in::<int>(self.nodes[c].ch, s, self.nodes[c].h);
        self.split_at_n(m1, c, s, rp, rb);
        self.par_moved(c, s, n, i);
        self.pidx_moved(self.nodes[c].par, self.nodes[c].pidx, c, s, i);
        let t = self.nodes[c].ch.skip(s + 1);
        assert m1.nodes[n].ch == t && k < self.nodes[c].ch.len() by {};
        assert t.len() == self.nodes[c].ch.len() - (s + 1) by {};
        skip_at::<int>(self.nodes[c].ch, s + 1, k - (s + 1));
        m1.up_intro(i);
    }

    pub(module) lemma split_up_kid(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 < i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].par == c
        ensures m1.up_ok(i)
    {
        if self.nodes[i].pidx <= s {
            self.split_up_kept(m1, c, s, rp, rb, i);
        } else {
            self.split_up_moved(m1, c, s, rp, rb, i);
        }
    }

    pub(module) lemma split_up_far(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 < i && i < self.nodes.len() && i != c && i != self.nodes[c].par && self.nodes[i].par != self.nodes[c].par && self.nodes[i].par != c
        ensures m1.up_ok(i)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_other(m1, c, s, rp, rb, i);
        assert self.model_ok(i) && self.up_ok(i) by {};
        self.up_of(i);
        let pi = self.nodes[i].par;
        self.par_same(c, s, self.nodes.len(), i);
        self.pidx_same(self.nodes[c].par, self.nodes[c].pidx, c, s, i);
        self.split_at_other(m1, c, s, rp, rb, pi);
        assert m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].par == pi && m1.nodes[pi].ch == self.nodes[pi].ch && m1.nodes[pi].h == self.nodes[pi].h by {};
        m1.up_intro(i);
    }

    pub(module) lemma split_ok_other(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i < self.nodes.len() && i != c && i != self.nodes[c].par
        ensures m1.model_ok(i)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.split_at_other(m1, c, s, rp, rb, i);
        self.split_up_other(m1, c, s, rp, rb, i);
        self.split_at_c(m1, c, s, rp, rb);
        assert self.model_ok(i) by {};
        if self.nodes[i].h > 0 {
            self.split_children(m1, c, s, rp, rb, i, self.nodes[i].len + 1);
        }
        self.same_node(m1, i);
    }

    pub(module) lemma split_pedge_link(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && 0 <= j && j <= self.nodes[self.nodes[c].par].len + 1
        ensures m1.nodes[self.nodes[c].par].ch.len() == m1.nodes[self.nodes[c].par].len + 1 && m1.nodes[self.nodes[c].par].edge.len() == m1.nodes[self.nodes[c].par].len + 1
        ensures m1.nodes[self.nodes[c].par].keys.len() == m1.nodes[self.nodes[c].par].len && j <= m1.nodes[self.nodes[c].par].len && m1.child_link(
            self.nodes[c].par,
            j,
        )
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_mid_of(m1, c, s, rp, rb);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.inner_at(q);
        self.split_at_p(m1, c, s, rp, rb);
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        ins_seq::<usize>(self.nodes[q].edge, e + 1, rb);
        ins_seq::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s]);
        if j == e {
            self.link_of(q, e);
            self.split_at_c(m1, c, s, rp, rb);
            ins_before::<usize>(self.nodes[q].edge, e + 1, rb, e);
            tag_same(self.nodes[q].edge[e], m1.nodes[q].edge[e], self.nodes[q].h, m1.nodes[q].h);
            m1.link_intro(q, e, c, self.nodes[q].edge[e]);
        } else if j == e + 1 {
            self.split_at_n(m1, c, s, rp, rb);
            tag_up(rb, self.nodes[c].h, m1.nodes[q].h);
            m1.link_intro(q, e + 1, n, rb);
        } else {
            let oj = if j < e {
                j
            } else {
                j - 1
            };
            self.link_of(q, oj);
            self.link_of(q, e);
            let x = self.nodes[q].ch[oj];
            assert x != c && x != q by {};
            self.split_at_other(m1, c, s, rp, rb, x);
            self.par_same(c, s, n, x);
            if j < e {
                self.pidx_same(q, e, c, s, x);
                ins_before::<int>(self.nodes[q].ch, e + 1, n, j);
                ins_before::<usize>(self.nodes[q].edge, e + 1, rb, j);
            } else {
                self.pidx_more(q, e, c, s, x);
                ins_after::<int>(self.nodes[q].ch, e + 1, n, j);
                ins_after::<usize>(self.nodes[q].edge, e + 1, rb, j);
            }
            tag_same(self.nodes[q].edge[oj], m1.nodes[q].edge[j], self.nodes[q].h, m1.nodes[q].h);
            m1.link_intro(q, j, x, self.nodes[q].edge[oj]);
        }
    }

    pub(module) lemma split_pedge_range(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && 0 <= j && j <= self.nodes[self.nodes[c].par].len + 1
        ensures m1.nodes[self.nodes[c].par].ch.len() == m1.nodes[self.nodes[c].par].len + 1 && j <= m1.nodes[self.nodes[c].par].len && m1.child_range(
            self.nodes[c].par,
            j,
        )
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_mid_of(m1, c, s, rp, rb);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.inner_at(q);
        self.split_at_p(m1, c, s, rp, rb);
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        ins_seq::<usize>(self.nodes[q].edge, e + 1, rb);
        ins_seq::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s]);
        if j == e {
            self.link_of(q, e);
            self.range_of(q, e);
            self.split_at_c(m1, c, s, rp, rb);
            m1.range_intro(q, e, c);
        } else if j == e + 1 {
            self.link_of(q, e);
            self.range_at(q, e, c);
            self.split_at_n(m1, c, s, rp, rb);
            if e == self.nodes[q].len {
                assert self.nodes[c].off + self.nodes[c].sz == self.nodes[q].off + self.nodes[q].sz by {};
            }
            m1.range_vals(
                q,
                e + 1,
                n,
                self.nodes[q].off,
                self.nodes[q].sz,
                self.split_mid(c, s) + 1,
                self.nodes[c].off + self.nodes[c].sz - self.split_mid(c, s) - 1,
                self.nodes[q].len + 1,
            );
        } else {
            let oj = if j < e {
                j
            } else {
                j - 1
            };
            self.link_of(q, oj);
            self.range_of(q, oj);
            self.link_of(q, e);
            let x = self.nodes[q].ch[oj];
            assert x != c && x != q by {};
            self.split_at_other(m1, c, s, rp, rb, x);
            if j < e {
                ins_before::<int>(self.nodes[q].ch, e + 1, n, j);
            } else {
                ins_after::<int>(self.nodes[q].ch, e + 1, n, j);
            }
            m1.range_intro(q, j, x);
        }
    }

    pub(module) lemma split_pedge_step(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb) && 0 <= j && j <= self.nodes[self.nodes[c].par].len + 1
        ensures m1.nodes[self.nodes[c].par].ch.len() == m1.nodes[self.nodes[c].par].len + 1 && m1.nodes[self.nodes[c].par].keys.len() == m1.nodes[self.nodes[c].par].len
        ensures j <= m1.nodes[self.nodes[c].par].len && m1.child_step(self.nodes[c].par, j)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_mid_of(m1, c, s, rp, rb);
        let q = self.nodes[c].par;
        let e = self.nodes[c].pidx;
        let n = self.nodes.len();
        self.inner_at(q);
        self.split_at_p(m1, c, s, rp, rb);
        ins_seq::<int>(self.nodes[q].ch, e + 1, n);
        ins_seq::<usize>(self.nodes[q].edge, e + 1, rb);
        ins_seq::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s]);
        if j < e {
            self.link_of(q, j);
            self.next_of(q, j);
            self.link_of(q, e);
            let x = self.nodes[q].ch[j];
            let d = self.nodes[q].ch[j + 1];
            assert x != c && x != q by {};
            self.split_at_other(m1, c, s, rp, rb, x);
            ins_before::<int>(self.nodes[q].ch, e + 1, n, j);
            ins_before::<int>(self.nodes[q].ch, e + 1, n, j + 1);
            ins_before::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s], j);
            if d == c {
                self.split_at_c(m1, c, s, rp, rb);
            } else {
                self.link_of(q, j + 1);
                self.split_at_other(m1, c, s, rp, rb, d);
            }
            m1.step_intro(q, j, x, d);
        } else if j == e {
            self.link_of(q, e);
            self.range_of(q, e);
            self.split_at_c(m1, c, s, rp, rb);
            self.split_at_n(m1, c, s, rp, rb);
            let md = self.split_mid(c, s);
            assert m1.nodes[c].off + m1.nodes[c].sz == md && m1.nodes[n].off == md + 1 && m1.gk[md] == m1.nodes[q].keys[e] by {};
            assert 0 <= md && md < m1.nodes[q].off + m1.nodes[q].sz && md < m1.gk.len() by {};
            m1.step_intro(q, e, c, n);
        } else if j == e + 1 {
            self.link_of(q, e);
            self.range_of(q, e);
            self.split_at_n(m1, c, s, rp, rb);
            if e < self.nodes[q].len {
                self.next_of(q, e);
                let d = self.nodes[q].ch[e + 1];
                self.link_of(q, e + 1);
                assert d != c && d != q by {};
                self.split_at_other(m1, c, s, rp, rb, d);
                ins_after::<int>(self.nodes[q].ch, e + 1, n, e + 2);
                ins_after::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s], e + 1);
                m1.step_intro(q, e + 1, n, d);
            } else {
                m1.step_intro(q, e + 1, n, n);
            }
        } else {
            self.link_of(q, j - 1);
            self.link_of(q, e);
            let x = self.nodes[q].ch[j - 1];
            assert x != c && x != q by {};
            self.split_at_other(m1, c, s, rp, rb, x);
            ins_after::<int>(self.nodes[q].ch, e + 1, n, j);
            if j - 1 < self.nodes[q].len {
                self.next_of(q, j - 1);
                let d = self.nodes[q].ch[j];
                self.link_of(q, j);
                assert d != c && d != q by {};
                self.split_at_other(m1, c, s, rp, rb, d);
                ins_after::<int>(self.nodes[q].ch, e + 1, n, j + 1);
                ins_after::<E>(self.nodes[q].keys, e, self.nodes[c].keys[s], j);
                m1.step_intro(q, j, x, d);
            } else {
                m1.step_intro(q, j, x, x);
            }
        }
    }

    pub(module) lemma split_pedge(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        j: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= j && j <= self.nodes[self.nodes[c].par].len + 1
        ensures m1.child_ok(self.nodes[c].par, j)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_pedge_link(m1, c, s, rp, rb, j);
        self.split_pedge_range(m1, c, s, rp, rb, j);
        self.split_pedge_step(m1, c, s, rp, rb, j);
        m1.child_intro(self.nodes[c].par, j);
    }

    pub(module) lemma split_pedges_to(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        k: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= k && k <= self.nodes[self.nodes[c].par].len + 2
        ensures forall j in 0..k { m1.child_ok(self.nodes[c].par, j) }
        decreases k
    {
        if k > 0 {
            self.split_pedges_to(m1, c, s, rp, rb, k - 1);
            self.split_pedge(m1, c, s, rp, rb, k - 1);
        }
    }

    pub(module) lemma split_pedges(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures forall j in 0..m1.nodes[self.nodes[c].par].len + 1 { m1.child_ok(self.nodes[c].par, j) }
    {
        self.parent_of(c);
        self.inner_at(self.nodes[c].par);
        self.split_at_p(m1, c, s, rp, rb);
        self.split_pedges_to(m1, c, s, rp, rb, self.nodes[self.nodes[c].par].len + 2);
    }

    pub(module) lemma split_up_p(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.up_ok(self.nodes[c].par)
    {
        self.split_unfold(m1, c, s, rp, rb);
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        self.split_at_p(m1, c, s, rp, rb);
        self.up_from(c, q);
        if q == 0 {
            assert m1.up_ok(q) by {};
        } else {
            self.up_of(q);
            let pq = self.nodes[q].par;
            assert pq != q && pq != c by {};
            self.split_at_other(m1, c, s, rp, rb, pq);
            m1.up_intro(q);
        }
    }

    pub(module) lemma split_plens(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures 0 <= self.nodes[c].par && self.nodes[c].par < m1.nodes.len() && m1.nodes[self.nodes[c].par].len == self.nodes[self.nodes[c].par].len + 1
        ensures 0 <= m1.nodes[self.nodes[c].par].len && m1.nodes[self.nodes[c].par].keys.len() == m1.nodes[self.nodes[c].par].len
        ensures m1.nodes[self.nodes[c].par].ch.len() == m1.nodes[self.nodes[c].par].len + 1 && m1.nodes[self.nodes[c].par].edge.len() == m1.nodes[self.nodes[c].par].len + 1
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        self.split_at_p(m1, c, s, rp, rb);
        self.inner_at(q);
        self.link_of(q, 0);
        ins_seq::<int>(self.nodes[q].ch, self.nodes[c].pidx + 1, self.nodes.len());
        ins_seq::<usize>(self.nodes[q].edge, self.nodes[c].pidx + 1, rb);
        self.split_mid_of(m1, c, s, rp, rb);
        ins_seq::<E>(self.nodes[q].keys, self.nodes[c].pidx, self.nodes[c].keys[s]);
    }

    pub(module) lemma split_inner_p(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.inner_ok(self.nodes[c].par)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_plens(m1, c, s, rp, rb);
        self.split_pedges(m1, c, s, rp, rb);
        m1.inner_intro(self.nodes[c].par);
    }

    pub(module) lemma split_rest_p(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.nodes[self.nodes[c].par].h > 0 && m1.nodes[self.nodes[c].par].h <= m1.nodes[0].h && 0 <= m1.nodes[self.nodes[c].par].len
        ensures m1.nodes[self.nodes[c].par].len <= CAPACITY as int + 1 && m1.nodes[self.nodes[c].par].keys.len() == m1.nodes[self.nodes[c].par].len
        ensures 0 <= m1.nodes[self.nodes[c].par].off && 0 <= m1.nodes[self.nodes[c].par].sz && m1.nodes[self.nodes[c].par].off + m1.nodes[self.nodes[c].par].sz <= m1.gk.len()
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        self.split_at_p(m1, c, s, rp, rb);
        self.inner_at(q);
        self.split_mid_of(m1, c, s, rp, rb);
        ins_seq::<E>(self.nodes[q].keys, self.nodes[c].pidx, self.nodes[c].keys[s]);
        assert self.model_ok(q) by {};
        assert self.nodes[q].len <= CAPACITY as int && self.nodes[q].h > 0 && self.nodes[q].h <= self.nodes[0].h by {};
        assert 0 <= self.nodes[q].off && 0 <= self.nodes[q].sz && self.nodes[q].off + self.nodes[q].sz <= self.gk.len() by {};
        self.split_get(m1, c, s, rp, rb, 0);
    }

    pub(module) lemma split_ok_p(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.over_ok(self.nodes[c].par)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        let q = self.nodes[c].par;
        self.split_inner_p(m1, c, s, rp, rb);
        self.split_up_p(m1, c, s, rp, rb);
        self.split_rest_p(m1, c, s, rp, rb);
        m1.over_intro_inner(q);
    }

    pub(module) lemma split_ok_at(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= i && i <= self.nodes.len() && i != self.nodes[c].par
        ensures m1.model_ok(i)
    {
        if i == c {
            if self.nodes[c].h == 0 {
                self.split_ok_c(m1, c, s, rp, rb);
            } else {
                self.split_ok_half_in(m1, c, s, rp, rb, false);
            }
        } else if i == self.nodes.len() {
            if self.nodes[c].h == 0 {
                self.split_ok_n(m1, c, s, rp, rb);
            } else {
                self.split_ok_half_in(m1, c, s, rp, rb, true);
            }
        } else {
            self.split_ok_other(m1, c, s, rp, rb, i);
        }
    }

    pub(module) lemma split_ok_to(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
        k: int,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        requires 0 <= k && k <= self.nodes.len() + 1
        ensures forall i in 0..k { i == self.nodes[c].par || m1.model_ok(i) }
        decreases k
    {
        if k > 0 {
            self.split_ok_to(m1, c, s, rp, rb, k - 1);
            if k - 1 != self.nodes[c].par {
                self.split_ok_at(m1, c, s, rp, rb, k - 1);
            }
        }
    }

    pub(module) lemma split_ok_all(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures forall i in 0..m1.nodes.len() { i == self.nodes[c].par || trigger(m1.model_ok(i)) }
    {
        self.split_lens(m1, c, s, rp, rb);
        self.split_ok_to(m1, c, s, rp, rb, self.nodes.len() + 1);
        assert m1.nodes.len() == self.nodes.len() + 1 by {};
    }

    pub(module) lemma split_model(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        c: int,
        s: int,
        rp: *mut Leaf<K, V>,
        rb: usize,
    )
        requires self.split_rel(m1, c, s, rp, rb)
        ensures m1.wf_over(self.nodes[c].par)
    {
        self.split_lens(m1, c, s, rp, rb);
        self.parent_of(c);
        self.split_ok_p(m1, c, s, rp, rb);
        self.split_ok_all(m1, c, s, rp, rb);
        m1.wf_over_intro(self.nodes[c].par);
    }

    pub(module) spec fn root_h0(self: &Model<E, K, V>) int
        requires self.nodes.len() > 0
    {
        return self.nodes[0].h + 1;
    }

    pub(module) spec fn root_old_entry(self: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int) NodeModel<E, K, V>
        requires 0 <= i && i < self.nodes.len()
    {
        let mut nd = NodeModel::<E, K, V> {};
        if i == 0 {
            nd.ptr = rp;
            nd.h = self.root_h0();
            nd.len = 0;
            nd.keys = Seq::<E>::empty();
            nd.edge = Seq::<usize>::empty().push(rb);
            nd.par = -1;
            nd.pidx = self.nodes[0].pidx;
            nd.ch = Seq::<int>::empty().push(self.nodes.len());
            nd.off = self.nodes[0].off;
            nd.sz = self.nodes[0].sz;
            return nd;
        }
        nd.ptr = self.nodes[i].ptr;
        nd.h = self.nodes[i].h;
        nd.len = self.nodes[i].len;
        nd.keys = self.nodes[i].keys;
        nd.edge = self.nodes[i].edge;
        nd.par = self.par_after(0, -1, self.nodes.len(), i);
        nd.pidx = self.nodes[i].pidx;
        nd.ch = self.nodes[i].ch;
        nd.off = self.nodes[i].off;
        nd.sz = self.nodes[i].sz;
        return nd;
    }

    pub(module) spec fn root_new_entry(self: &Model<E, K, V>) NodeModel<E, K, V>
        requires self.nodes.len() > 0
    {
        let mut nd = NodeModel::<E, K, V> {};
        nd.ptr = self.nodes[0].ptr;
        nd.h = self.nodes[0].h;
        nd.len = self.nodes[0].len;
        nd.keys = self.nodes[0].keys;
        nd.edge = self.nodes[0].edge;
        nd.par = 0;
        nd.pidx = 0;
        nd.ch = self.nodes[0].ch;
        nd.off = self.nodes[0].off;
        nd.sz = self.nodes[0].sz;
        return nd;
    }

    @opaque
    pub(module) spec fn nodes_root_pre(self: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, k: int) Seq<
        NodeModel<E, K, V>
    >
        requires 0 <= k && k <= self.nodes.len()
        decreases k
    {
        return if k == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_root_pre(rp, rb, k - 1).push(self.root_old_entry(rp, rb, k - 1))
        };
    }

    pub(module) spec fn nodes_root(self: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize) Seq<NodeModel<E, K, V>>
        requires self.nodes.len() > 0
    {
        return self.nodes_root_pre(rp, rb, self.nodes.len()).push(self.root_new_entry());
    }

    pub(module) lemma nodes_root_pre_len(self: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, k: int)
        requires 0 <= k && k <= self.nodes.len()
        ensures self.nodes_root_pre(rp, rb, k).len() == k
        decreases k
    {
        if k > 0 {
            self.nodes_root_pre_len(rp, rb, k - 1);
        }
    }

    pub(module) lemma nodes_root_pre_get(self: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, k: int, i: int)
        requires 0 <= k && k <= self.nodes.len() && 0 <= i && i < k
        ensures self.nodes_root_pre(rp, rb, k).len() == k
        ensures i != 0 || self.nodes_root_pre(rp, rb, k)[0].ptr == rp && self.nodes_root_pre(rp, rb, k)[0].h == self.nodes[0].h + 1 && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[0].len == 0 && self.nodes_root_pre(rp, rb, k)[0].keys == Seq::<E>::empty() && self.nodes_root_pre(rp, rb, k)[0].edge == Seq::<
            usize
        >::empty().push(rb) && self.nodes_root_pre(rp, rb, k)[0].ch == Seq::<int>::empty().push(self.nodes.len()) && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[0].par == -1 && self.nodes_root_pre(rp, rb, k)[0].pidx == self.nodes[0].pidx && self.nodes_root_pre(rp, rb, k)[0].off == self.nodes[0].off && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[0].sz == self.nodes[0].sz
        ensures i == 0 || self.nodes_root_pre(rp, rb, k)[i].ptr == self.nodes[i].ptr && self.nodes_root_pre(rp, rb, k)[i].h == self.nodes[i].h && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[i].len == self.nodes[i].len && self.nodes_root_pre(rp, rb, k)[i].keys == self.nodes[i].keys && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[i].edge == self.nodes[i].edge && self.nodes_root_pre(rp, rb, k)[i].ch == self.nodes[i].ch && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[i].par == self.par_after(0, -1, self.nodes.len(), i) && self.nodes_root_pre(rp, rb, k)[i].pidx == self.nodes[i].pidx && self.nodes_root_pre(
            rp,
            rb,
            k,
        )[i].off == self.nodes[i].off && self.nodes_root_pre(rp, rb, k)[i].sz == self.nodes[i].sz
        decreases k
    {
        self.nodes_root_pre_len(rp, rb, k - 1);
        if i < k - 1 {
            self.nodes_root_pre_get(rp, rb, k - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_root_pre(rp, rb, k)[k - 1], self.root_old_entry(rp, rb, k - 1));
        }
    }

    @opaque
    pub(module) spec fn root_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize) bool {
        let n = self.nodes.len();
        if !self.wf_over(0) || m1.nodes.len() != n + 1 {
            return false;
        }
        return m1.gk == self.gk && node_at::<K, V>(rb) == self.nodes[0].ptr && rb != 0 && (rb & 1) == 1 == (self.nodes[0].h == 0) && m1.nodes[0].ptr == rp && m1.nodes[0].h == self.nodes[0].h + 1 && m1.nodes[0].len == 0 && m1.nodes[0].keys == Seq::<
            E
        >::empty() && m1.nodes[0].edge == Seq::<usize>::empty().push(rb) && m1.nodes[0].ch == Seq::<int>::empty().push(
            n,
        ) && m1.nodes[0].par == -1 && m1.nodes[0].pidx == self.nodes[0].pidx && m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz && m1.nodes[n].ptr == self.nodes[0].ptr && m1.nodes[n].h == self.nodes[0].h && m1.nodes[n].len == self.nodes[0].len && m1.nodes[n].keys == self.nodes[0].keys && m1.nodes[n].edge == self.nodes[0].edge && m1.nodes[n].ch == self.nodes[0].ch && m1.nodes[n].par == 0 && m1.nodes[n].pidx == 0 && m1.nodes[n].off == self.nodes[0].off && m1.nodes[n].sz == self.nodes[0].sz && forall i in 1..n {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].par == self.par_after(
                0,
                -1,
                n,
                i,
            ) && m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        };
    }

    pub(module) lemma root_build(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.wf_over(0) && m1.nodes == self.nodes_root(rp, rb) && m1.gk == self.gk
        requires node_at::<K, V>(rb) == self.nodes[0].ptr && rb != 0 && (rb & 1) == 1 == (self.nodes[0].h == 0)
        ensures self.root_rel(m1, rp, rb)
    {
        let n = self.nodes.len();
        let pre = self.nodes_root_pre(rp, rb, n);
        self.nodes_root_pre_len(rp, rb, n);
        let ne = self.root_new_entry();
        push_last::<NodeModel<E, K, V>>(pre, ne);
        nm_eq::<E, K, V>(m1.nodes[n], ne);
        push_at::<NodeModel<E, K, V>>(pre, ne, 0);
        self.nodes_root_pre_get(rp, rb, n, 0);
        let mut i: int = 1;
        while i < n
            invariant 1 <= i && i <= n
            invariant forall j in 1..i {
                m1.nodes[j].ptr == self.nodes[j].ptr && m1.nodes[j].h == self.nodes[j].h && m1.nodes[j].len == self.nodes[j].len && m1.nodes[j].keys == self.nodes[j].keys && m1.nodes[j].edge == self.nodes[j].edge && m1.nodes[j].ch == self.nodes[j].ch && m1.nodes[j].par == self.par_after(
                    0,
                    -1,
                    n,
                    j,
                ) && m1.nodes[j].pidx == self.nodes[j].pidx && m1.nodes[j].off == self.nodes[j].off && m1.nodes[j].sz == self.nodes[j].sz
            }
            decreases n - i
        {
            push_at::<NodeModel<E, K, V>>(pre, ne, i);
            self.nodes_root_pre_get(rp, rb, n, i);
            i += 1;
        }
    }

    pub(module) lemma root_unfold(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures self.wf_over(0) && 0 < self.nodes.len() && m1.nodes.len() == self.nodes.len() + 1 && m1.gk == self.gk
        ensures m1.nodes[0].ptr == rp && m1.nodes[self.nodes.len()].ptr == self.nodes[0].ptr && forall i in 1..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr
        }
        ensures node_at::<K, V>(rb) == self.nodes[0].ptr && rb != 0 && (rb & 1) == 1 == (self.nodes[0].h == 0)
    {}

    pub(module) lemma root_filled(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb) && self.filled(-1)
        ensures m1.filled(0)
    {
        let n = self.nodes.len();
        self.root_unfold(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.fill_at(-1, 0);
        let mut i: int = 1;
        while i < n
            invariant 1 <= i && i <= n && forall j in 0..i { j == 0 || m1.nodes[j].len >= 1 }
            decreases n - i
        {
            self.root_at_other(m1, rp, rb, i);
            self.fill_at(-1, i);
            i += 1;
        }
        m1.fill_of(0);
    }

    pub(module) lemma root_lens(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.nodes.len() == self.nodes.len() + 1 && self.wf_over(0) && m1.gk == self.gk
    {
        self.root_unfold(m1, rp, rb);
    }

    pub(module) lemma root_split_at_root(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.nodes[0].h == self.nodes[0].h + 1 && m1.nodes[0].len == 0 && m1.nodes[0].keys == Seq::<E>::empty() && m1.nodes[0].ptr == rp
        ensures m1.nodes[0].edge == Seq::<usize>::empty().push(rb) && m1.nodes[0].ch == Seq::<int>::empty().push(
            self.nodes.len(),
        )
        ensures m1.nodes[0].par == -1 && m1.nodes[0].pidx == self.nodes[0].pidx && m1.nodes[0].off == self.nodes[0].off && m1.nodes[0].sz == self.nodes[0].sz
    {}

    pub(module) lemma root_at_n(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.nodes[self.nodes.len()].h == self.nodes[0].h && m1.nodes[self.nodes.len()].len == self.nodes[0].len && m1.nodes[self.nodes.len()].keys == self.nodes[0].keys
        ensures m1.nodes[self.nodes.len()].edge == self.nodes[0].edge && m1.nodes[self.nodes.len()].ch == self.nodes[0].ch && m1.nodes[self.nodes.len()].ptr == self.nodes[0].ptr
        ensures m1.nodes[self.nodes.len()].par == 0 && m1.nodes[self.nodes.len()].pidx == 0
        ensures m1.nodes[self.nodes.len()].off == self.nodes[0].off && m1.nodes[self.nodes.len()].sz == self.nodes[0].sz
    {}

    pub(module) lemma root_at_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
        requires self.root_rel(m1, rp, rb)
        requires 0 < i && i < self.nodes.len()
        ensures m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ptr == self.nodes[i].ptr
        ensures m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        ensures m1.nodes[i].par == self.par_after(0, -1, self.nodes.len(), i) && m1.nodes[i].pidx == self.nodes[i].pidx
    {}

    pub(module) lemma root_split_ok_root(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.model_ok(0)
    {
        self.root_lens(m1, rp, rb);
        self.root_split_at_root(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.root_unfold(m1, rp, rb);
        self.over_range(0);
        let n = self.nodes.len();
        tag_up(rb, self.nodes[0].h, m1.nodes[0].h);
        one_seq::<int>(n);
        one_seq::<usize>(rb);
        m1.link_intro(0, 0, n, rb);
        m1.range_vals(0, 0, n, self.nodes[0].off, self.nodes[0].sz, self.nodes[0].off, self.nodes[0].sz, 0);
        m1.step_intro(0, 0, 0, 0);
        m1.child_intro(0, 0);
        assert forall e in 0..m1.nodes[0].len + 1 { m1.child_ok(0, e) } by {};
        m1.inner_intro(0);
        m1.root_up();
        m1.model_intro_inner(0);
    }

    pub(module) lemma root_nedge(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, j: int)
        requires self.root_rel(m1, rp, rb)
        requires self.nodes[0].h > 0 && 0 <= j && j <= self.nodes[0].len
        ensures m1.child_ok(self.nodes.len(), j)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.root_nl(m1, rp, rb, j);
        self.root_nr(m1, rp, rb, j);
        self.root_ns(m1, rp, rb, j);
        m1.child_intro(self.nodes.len(), j);
    }

    pub(module) lemma root_nl(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, j: int)
        requires self.root_rel(m1, rp, rb)
        requires self.nodes[0].h > 0 && 0 <= j && j <= self.nodes[0].len
        ensures m1.nodes[self.nodes.len()].ch.len() == m1.nodes[self.nodes.len()].len + 1 && m1.nodes[self.nodes.len()].edge.len() == m1.nodes[self.nodes.len()].len + 1
        ensures m1.nodes[self.nodes.len()].keys.len() == m1.nodes[self.nodes.len()].len && j <= m1.nodes[self.nodes.len()].len
        ensures m1.child_link(self.nodes.len(), j)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.over_inner_of(0);
        self.link_of(0, j);
        let n = self.nodes.len();
        let x = self.nodes[0].ch[j];
        assert x != 0 by {};
        self.root_at_other(m1, rp, rb, x);
        self.par_moved(0, -1, n, x);
        tag_same(self.nodes[0].edge[j], m1.nodes[n].edge[j], self.nodes[0].h, m1.nodes[n].h);
        m1.link_intro(n, j, x, m1.nodes[n].edge[j]);
    }

    pub(module) lemma root_nr(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, j: int)
        requires self.root_rel(m1, rp, rb)
        requires self.nodes[0].h > 0 && 0 <= j && j <= self.nodes[0].len
        ensures m1.nodes[self.nodes.len()].ch.len() == m1.nodes[self.nodes.len()].len + 1 && j <= m1.nodes[self.nodes.len()].len
        ensures m1.child_range(self.nodes.len(), j)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.over_inner_of(0);
        self.link_of(0, j);
        self.range_of(0, j);
        let n = self.nodes.len();
        let x = self.nodes[0].ch[j];
        assert x != 0 by {};
        self.root_at_other(m1, rp, rb, x);
        m1.range_vals(
            n,
            j,
            x,
            self.nodes[0].off,
            self.nodes[0].sz,
            self.nodes[x].off,
            self.nodes[x].sz,
            self.nodes[0].len,
        );
    }

    pub(module) lemma root_ns(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, j: int)
        requires self.root_rel(m1, rp, rb)
        requires self.nodes[0].h > 0 && 0 <= j && j <= self.nodes[0].len
        ensures m1.nodes[self.nodes.len()].ch.len() == m1.nodes[self.nodes.len()].len + 1 && m1.nodes[self.nodes.len()].keys.len() == m1.nodes[self.nodes.len()].len
        ensures j <= m1.nodes[self.nodes.len()].len && m1.child_step(self.nodes.len(), j)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.over_inner_of(0);
        let n = self.nodes.len();
        if j < self.nodes[0].len {
            self.link_of(0, j);
            self.link_of(0, j + 1);
            self.next_of(0, j);
            let x = self.nodes[0].ch[j];
            let d = self.nodes[0].ch[j + 1];
            assert x != 0 && d != 0 by {};
            self.root_at_other(m1, rp, rb, x);
            self.root_at_other(m1, rp, rb, d);
            m1.step_vals(n, j, x, d, self.nodes[0].off + self.nodes[0].sz, self.nodes[0].keys[j]);
        } else {
            m1.step_intro(n, j, 0, 0);
        }
    }

    pub(module) lemma root_nedges(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, k: int)
        requires self.root_rel(m1, rp, rb)
        requires self.nodes[0].h > 0 && 0 <= k && k <= self.nodes[0].len + 1
        ensures forall j in 0..k { m1.child_ok(self.nodes.len(), j) }
        decreases k
    {
        if k > 0 {
            self.root_nedges(m1, rp, rb, k - 1);
            self.root_nedge(m1, rp, rb, k - 1);
        }
    }

    pub(module) lemma root_ok_n(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.over_ok(self.nodes.len())
    {
        self.root_lens(m1, rp, rb);
        self.root_split_at_root(m1, rp, rb);
        self.root_at_n(m1, rp, rb);
        self.over_range(0);
        let n = self.nodes.len();
        one_seq::<int>(n);
        m1.up_intro(n);
        if self.nodes[0].h == 0 {
            self.over_leaf_of(0);
            keys_same::<E>(
                self.gk,
                m1.gk,
                self.nodes[0].off,
                m1.nodes[n].off,
                self.nodes[0].len,
                self.nodes[0].keys,
                m1.nodes[n].keys,
            );
            m1.leaf_intro(n);
            m1.over_intro_leaf(n);
        } else {
            self.root_nl(m1, rp, rb, 0);
            self.root_nedges(m1, rp, rb, self.nodes[0].len + 1);
            m1.inner_intro(n);
            m1.over_intro_inner(n);
        }
    }

    pub(module) lemma root_up_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
        requires self.root_rel(m1, rp, rb)
        requires 0 < i && i < self.nodes.len()
        ensures m1.up_ok(i)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_other(m1, rp, rb, i);
        self.up_from(0, i);
        self.up_of(i);
        let n = self.nodes.len();
        let p = self.nodes[i].par;
        if p == 0 {
            self.root_at_n(m1, rp, rb);
            self.par_moved(0, -1, n, i);
        } else {
            self.par_same(0, -1, n, i);
            self.root_at_other(m1, rp, rb, p);
        }
        m1.up_intro(i);
    }

    pub(module) lemma root_children(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        rp: *mut Leaf<K, V>,
        rb: usize,
        i: int,
        k: int,
    )
        requires self.root_rel(m1, rp, rb)
        requires 0 < i && i < self.nodes.len() && self.nodes[i].h > 0 && self.model_ok(i) && 0 <= k && k <= self.nodes[i].len + 1
        ensures forall e in 0..k { self.same_child(m1, self.nodes[i].ch[e]) }
        decreases k
    {
        if k > 0 {
            self.root_children(m1, rp, rb, i, k - 1);
            self.root_lens(m1, rp, rb);
            self.inner_at(i);
            self.link_of(i, k - 1);
            let x = self.nodes[i].ch[k - 1];
            assert self.nodes[0].par == -1 by {};
            assert x != 0 by {};
            self.root_at_other(m1, rp, rb, x);
            self.par_same(0, -1, self.nodes.len(), x);
        }
    }

    pub(module) lemma root_ok_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, i: int)
        requires self.root_rel(m1, rp, rb)
        requires 0 < i && i < self.nodes.len()
        ensures m1.model_ok(i)
    {
        self.root_lens(m1, rp, rb);
        self.root_at_other(m1, rp, rb, i);
        self.root_split_at_root(m1, rp, rb);
        self.root_up_other(m1, rp, rb, i);
        assert self.model_ok(i) by {};
        if self.nodes[i].h > 0 {
            self.root_children(m1, rp, rb, i, self.nodes[i].len + 1);
        }
        self.same_node(m1, i);
    }

    pub(module) lemma root_ok_to(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize, k: int)
        requires self.root_rel(m1, rp, rb)
        requires 0 <= k && k <= self.nodes.len() + 1
        ensures forall i in 0..k { i == self.nodes.len() || m1.model_ok(i) }
        decreases k
    {
        if k > 0 {
            self.root_ok_to(m1, rp, rb, k - 1);
            if k - 1 == 0 {
                self.root_split_ok_root(m1, rp, rb);
            } else if k - 1 < self.nodes.len() {
                self.root_ok_other(m1, rp, rb, k - 1);
            }
        }
    }

    pub(module) lemma root_model(self: &Model<E, K, V>, m1: &Model<E, K, V>, rp: *mut Leaf<K, V>, rb: usize)
        requires self.root_rel(m1, rp, rb)
        ensures m1.wf_over(self.nodes.len())
    {
        self.root_lens(m1, rp, rb);
        self.root_ok_n(m1, rp, rb);
        self.root_ok_to(m1, rp, rb, self.nodes.len() + 1);
        assert forall i in 0..m1.nodes.len() { i == self.nodes.len() || trigger(m1.model_ok(i)) } by {};
        m1.wf_over_intro(self.nodes.len());
    }
}

pub(module) spec fn in_range<K: Ord, V>(m: &Model<(K, V), K, V>, i: int, key: K) bool
    requires 0 <= i && i < m.nodes.len()
{
    let o = m.nodes[i].off;
    let e = o + m.nodes[i].sz;
    return 0 <= o && o <= e && e <= m.gk.len() && (o == 0 || K::less(&m.gk[o - 1].0, &key)) && (e == m.gk.len() || K::less(
        &key,
        &m.gk[e].0,
    ));
}

pub(module) spec fn key_pos<K, V>(m: &Model<(K, V), K, V>, i: int, j: int) int
    requires 0 <= i && i < m.nodes.len() && 0 <= j && j < m.nodes[i].len
{
    if m.nodes[i].h == 0 {
        return m.nodes[i].off + j;
    }
    if j >= m.nodes[i].ch.len() || m.nodes[i].ch[j] < 0 || m.nodes[i].ch[j] >= m.nodes.len() {
        return -1;
    }
    let c = m.nodes[i].ch[j];
    return m.nodes[c].off + m.nodes[c].sz;
}

pub(module) lemma pos_ok<K, V>(m: &Model<(K, V), K, V>, i: int, j: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && 0 <= j && j < m.nodes[i].len
    ensures 0 <= key_pos::<K, V>(m, i, j) && key_pos::<K, V>(m, i, j) < m.gk.len() && m.nodes[i].keys.len() == m.nodes[i].len
    ensures m.gk[key_pos::<K, V>(m, i, j)] == m.nodes[i].keys[j]
{
    m.wf_at(i);
    if m.nodes[i].h != 0 {
        m.inner_at(i);
        m.child_at(i, j);
        assert m.child_next(i, j) by {};
    }
}

lemma child_in<K: Ord, V>(m: &Model<(K, V), K, V>, i: int, e: int, key: K)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h > 0 && 0 <= e && e <= m.nodes[i].len
    requires in_range::<K, V>(m, i, key) && m.nodes[i].keys.len() == m.nodes[i].len
    requires e == 0 || K::less(&m.nodes[i].keys[e - 1].0, &key)
    requires e == m.nodes[i].len || K::less(&key, &m.nodes[i].keys[e].0)
    ensures 0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len() && in_range::<K, V>(m, m.nodes[i].ch[e], key)
{
    m.wf_at(i);
    m.inner_at(i);
    m.child_at(i, e);
    let c = m.nodes[i].ch[e];
    assert m.child_range(i, e) && 0 <= c && c < m.nodes.len() by {};
    m.wf_at(c);
    let o = m.nodes[c].off;
    let en = o + m.nodes[c].sz;
    assert 0 <= o && o <= en && en <= m.gk.len() by {};
    let lo = o == 0 || K::less(&m.gk[o - 1].0, &key);
    if e > 0 {
        m.child_at(i, e - 1);
        assert m.child_next(i, e - 1) by {};
        let b = m.nodes[i].ch[e - 1];
        assert o - 1 == m.nodes[b].off + m.nodes[b].sz && m.gk[o - 1] == m.nodes[i].keys[e - 1] by {};
        assert lo by {};
    } else {
        assert o == m.nodes[i].off by {};
        assert lo by {};
    }
    let hi = en == m.gk.len() || K::less(&key, &m.gk[en].0);
    if e < m.nodes[i].len {
        assert m.child_next(i, e) by {};
        assert m.gk[en] == m.nodes[i].keys[e] by {};
        assert hi by {};
    } else {
        assert en == m.nodes[i].off + m.nodes[i].sz by {};
        assert hi by {};
    }
    assert in_range::<K, V>(m, c, key) by {};
}

lemma leaf_in<K: Ord, V>(m: &Model<(K, V), K, V>, i: int, idx: int, key: K)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h == 0 && 0 <= idx && idx <= m.nodes[i].len
    requires in_range::<K, V>(m, i, key) && m.nodes[i].keys.len() == m.nodes[i].len
    requires idx == 0 || K::less(&m.nodes[i].keys[idx - 1].0, &key)
    requires idx == m.nodes[i].len || K::less(&key, &m.nodes[i].keys[idx].0)
    ensures gap_ok::<K, V>(m.gk, m.nodes[i].off + idx, key)
{
    m.wf_at(i);
    m.leaf_facts(i);
    assert m.leaf_ok(i) && m.leaf_keys(i) by {};
}

pub(module) lemma held_slots<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && mem_body::<K, V, A>(m, i)
    ensures raw_len(m.nodes[i].ptr) as int == m.nodes[i].len && m.nodes[i].len <= CAPACITY as int
    ensures m.nodes[i].keys.len() == m.nodes[i].len
    ensures forall j in 0..m.nodes[i].len {
        slot_keys::<K, V>(m.nodes[i].ptr)[j] == m.nodes[i].keys[j].0 && slot_vals::<K, V>(m.nodes[i].ptr)[j] == m.nodes[i].keys[j].1
    }
    ensures m.nodes[i].h > 0 ==> forall e in 0..m.nodes[i].len + 1 {
        slot_edges::<K, V>(m.nodes[i].ptr)[e].bits == m.nodes[i].edge[e]
    }
{
    m.wf_at(i);
    let n = m.nodes[i].ptr;
    let l = m.nodes[i].len;

    assert node_fits::<K, V, A>(n, m.nodes[i].h, l, m.nodes[i].keys, raw_parent(n), raw_pidx(n) as int, m.nodes[i].edge) by {};
    fits_def::<K, V, A>(n, m.nodes[i].h, l, m.nodes[i].keys, raw_parent(n), raw_pidx(n) as int, m.nodes[i].edge);
    let ks = slot_keys::<K, V>(n);
    let vs = slot_vals::<K, V>(n);
    assert pairs::<K, V>(ks.take(l), vs.take(l)) == m.nodes[i].keys by {};
    pairs_at::<K, V>(ks.take(l), vs.take(l));
    assert forall j in 0..l { ks.take(l)[j] == ks[j] && vs.take(l)[j] == vs[j] } by {};
    if m.nodes[i].h > 0 {
        m.inner_at(i);
        assert m.inner_lens(i) && m.nodes[i].edge.len() == l + 1 by {};
        bits_eq_at::<K, V>(slot_edges::<K, V>(n), l + 1, m.nodes[i].edge);
    }
}

pub(module) spec fn slots_at<K: Ord, V>(n: *mut Leaf<K, V>, idx: int, key: K) bool {
    let l = raw_len(n) as int;
    return 0 <= idx && idx <= l && l <= CAPACITY as int && forall j in 0..idx {
        K::less(&slot_keys::<K, V>(n)[j], &key)
    } && (idx == l || K::less(&key, &slot_keys::<K, V>(n)[idx]));
}

lemma around_keys<K: Ord, V>(m: &Model<(K, V), K, V>, i: int, idx: int, key: K)
    requires 0 <= i && i < m.nodes.len() && slots_at::<K, V>(m.nodes[i].ptr, idx, key)
    requires raw_len(m.nodes[i].ptr) as int == m.nodes[i].len && m.nodes[i].keys.len() == m.nodes[i].len
    requires forall j in 0..m.nodes[i].len { slot_keys::<K, V>(m.nodes[i].ptr)[j] == m.nodes[i].keys[j].0 }
    ensures 0 <= idx && idx <= m.nodes[i].len
    ensures idx == 0 || K::less(&m.nodes[i].keys[idx - 1].0, &key)
    ensures idx == m.nodes[i].len || K::less(&key, &m.nodes[i].keys[idx].0)
{}

pub(module) lemma step_child<K: Ord, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int, idx: int, key: K)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && mem_body::<K, V, A>(m, i) && m.nodes[i].h > 0
    requires in_range::<K, V>(m, i, key) && slots_at::<K, V>(m.nodes[i].ptr, idx, key)
    ensures 0 <= idx && idx <= m.nodes[i].len && i < m.nodes.len() && idx < m.nodes[i].ch.len()
    ensures 0 <= m.nodes[i].ch[idx] && m.nodes[i].ch[idx] < m.nodes.len() && m.nodes[m.nodes[i].ch[idx]].h == m.nodes[i].h - 1
    ensures in_range::<K, V>(m, m.nodes[i].ch[idx], key)
    ensures m.nodes[m.nodes[i].ch[idx]].ptr == node_at::<K, V>(slot_edges::<K, V>(m.nodes[i].ptr)[idx].bits)
{
    held_slots::<K, V, A>(m, i);
    around_keys::<K, V>(m, i, idx, key);
    child_in::<K, V>(m, i, idx, key);
    m.wf_at(i);
    m.inner_at(i);
    m.link_of(i, idx);
}

pub(module) lemma step_leaf<K: Ord, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int, idx: int, key: K)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && mem_body::<K, V, A>(m, i) && raw_gi(m.nodes[i].ptr) == i && m.nodes[i].h == 0
    requires in_range::<K, V>(m, i, key) && slots_at::<K, V>(m.nodes[i].ptr, idx, key)
    ensures 0 <= idx && idx <= m.nodes[i].len
    ensures raw_len(m.nodes[i].ptr) as int == m.nodes[i].len && m.nodes[i].len <= CAPACITY as int
    ensures gap_ok::<K, V>(m.gk, m.nodes[i].off + idx, key)
{
    held_slots::<K, V, A>(m, i);
    around_keys::<K, V>(m, i, idx, key);
    leaf_in::<K, V>(m, i, idx, key);
}

pub(module) lemma step_found<K: Ord, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int, idx: int, key: K)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && mem_body::<K, V, A>(m, i)
    requires 0 <= idx && idx < raw_len(m.nodes[i].ptr) as int && K::equiv(&key, &slot_keys::<K, V>(m.nodes[i].ptr)[idx])
    ensures idx < m.nodes[i].len && m.nodes[i].keys.len() == m.nodes[i].len
    ensures K::equiv(&key, &m.nodes[i].keys[idx].0)
{
    held_slots::<K, V, A>(m, i);
}

lemma pos_in<K, V>(m: &Model<(K, V), K, V>, i: int, j: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && 0 <= j && j < m.nodes[i].len
    ensures m.nodes[i].off <= key_pos::<K, V>(m, i, j) && key_pos::<K, V>(m, i, j) < m.nodes[i].off + m.nodes[i].sz
{
    m.wf_at(i);
    if m.nodes[i].h == 0 {
        m.leaf_facts(i);
    } else {
        m.inner_at(i);
        m.child_at(i, j);
        assert m.child_range(i, j) && m.child_next(i, j) by {};
    }
}

lemma pos_out<K, V>(m: &Model<(K, V), K, V>, i: int, j: int, e: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && m.nodes[i].h > 0 && 0 <= j && j < m.nodes[i].len && 0 <= e && e <= m.nodes[i].len
    ensures 0 <= m.nodes[i].ch[e] && m.nodes[i].ch[e] < m.nodes.len()
    ensures key_pos::<K, V>(m, i, j) < m.nodes[m.nodes[i].ch[e]].off || key_pos::<K, V>(m, i, j) >= m.nodes[m.nodes[i].ch[e]].off + m.nodes[m.nodes[i].ch[e]].sz
{
    m.wf_at(i);
    m.inner_at(i);
    m.child_at(i, e);
    m.child_at(i, j);
    let c = m.nodes[i].ch[e];
    let cj = m.nodes[i].ch[j];
    assert m.child_range(i, e) && m.child_range(i, j) && 0 <= c && c < m.nodes.len() && 0 <= cj && cj < m.nodes.len() by {};
    let p = m.nodes[cj].off + m.nodes[cj].sz;
    assert key_pos::<K, V>(m, i, j) == p && 0 <= m.nodes[cj].sz && 0 <= m.nodes[c].sz by {};
    if e < j {
        m.child_order(i, e, j);
        assert p >= m.nodes[c].off + m.nodes[c].sz by {};
    } else if e > j {
        assert m.child_next(i, j) by {};
        let d = m.nodes[i].ch[j + 1];
        assert m.nodes[d].off == p + 1 by {};
        if e > j + 1 {
            m.child_order(i, j + 1, e);
            m.child_at(i, j + 1);
            assert m.child_range(i, j + 1) && 0 <= m.nodes[d].sz by {};
            assert m.nodes[c].off > p by {};
        } else {
            assert c == d by {};
        }
    }
}

lemma pos_unique<K, V>(m: &Model<(K, V), K, V>, i: int, j: int, g: int, k: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && 0 <= j && j < m.nodes[i].len
    requires 0 <= g && g < m.nodes.len() && 0 <= k && k < m.nodes[g].len && (i != g || j != k)
    ensures key_pos::<K, V>(m, i, j) != key_pos::<K, V>(m, g, k)
{
    if i == g {
        m.wf_at(i);
        if m.nodes[i].h == 0 {
            return;
        }
        m.inner_at(i);
        if j < k {
            m.child_order(i, j, k);
            m.child_at(i, k);
            assert m.child_range(i, k) by {};
        } else {
            m.child_order(i, k, j);
            m.child_at(i, j);
            assert m.child_range(i, j) by {};
        }
        return;
    }
    if m.nodes[i].h < m.nodes[g].h {
        pos_apart::<K, V>(m, g, k, i, j);
    } else {
        pos_apart::<K, V>(m, i, j, g, k);
    }
}

lemma pos_apart<K, V>(m: &Model<(K, V), K, V>, i: int, j: int, g: int, k: int)
    requires m.model_wf() && 0 <= i && i < m.nodes.len() && 0 <= j && j < m.nodes[i].len
    requires 0 <= g && g < m.nodes.len() && 0 <= k && k < m.nodes[g].len && i != g && m.nodes[g].h <= m.nodes[i].h
    ensures key_pos::<K, V>(m, i, j) != key_pos::<K, V>(m, g, k)
{
    pos_in::<K, V>(m, i, j);
    pos_in::<K, V>(m, g, k);
    m.side_any(i, g);
    let d = m.nodes[i].h - m.nodes[g].h;
    if m.anc(i, g, d) {
        m.below_child(i, g, d);
        let c = m.chain_below(i, g, d);
        m.wf_at(c);
        assert m.up_ok(c) by {};
        let e = m.nodes[c].pidx;
        m.wf_at(i);
        assert m.nodes[i].h > 0 && 0 <= e && e <= m.nodes[i].len && m.nodes[i].ch[e] == c by {
            m.inner_at(i);
        };
        m.anc_range(c, g, d - 1);
        pos_out::<K, V>(m, i, j, e);
    }
}

@opaque
spec fn but_at<T>(a: Seq<T>, b: Seq<T>, p: int) bool {
    return a.len() == b.len() && forall q in 0..b.len() { q == p || a[q] == b[q] };
}

lemma but_get<T>(a: Seq<T>, b: Seq<T>, p: int, q: int)
    requires but_at::<T>(a, b, p) && 0 <= q && q < b.len() && q != p
    ensures a.len() == b.len() && a[q] == b[q]
{}

lemma but_len<T>(a: Seq<T>, b: Seq<T>, p: int)
    requires but_at::<T>(a, b, p)
    ensures a.len() == b.len()
{}

lemma but_upd<T>(b: Seq<T>, p: int, x: T)
    requires 0 <= p && p < b.len()
    ensures but_at::<T>(b.update(p, x), b, p) && b.update(p, x)[p] == x && b.update(p, x).len() == b.len()
{}

@opaque
pub(module) spec fn set_rel<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V)) bool {
    if g < 0 || g >= m0.nodes.len() || j < 0 || j >= m0.nodes[g].len {
        return false;
    }
    let p = key_pos::<K, V>(m0, g, j);
    return m1.nodes.len() == m0.nodes.len() && but_at::<NodeModel<(K, V), K, V>>(m1.nodes, m0.nodes, g) && m1.nodes[g].ptr == m0.nodes[g].ptr && m1.nodes[g].h == m0.nodes[g].h && m1.nodes[g].len == m0.nodes[g].len && m1.nodes[g].edge == m0.nodes[g].edge && m1.nodes[g].par == m0.nodes[g].par && m1.nodes[g].pidx == m0.nodes[g].pidx && m1.nodes[g].ch == m0.nodes[g].ch && m1.nodes[g].off == m0.nodes[g].off && m1.nodes[g].sz == m0.nodes[g].sz && j < m0.nodes[g].keys.len() && m1.nodes[g].keys.len() == m0.nodes[g].keys.len() && but_at::<
        (K, V)
    >(m1.nodes[g].keys, m0.nodes[g].keys, j) && m1.nodes[g].keys[j] == x && 0 <= p && p < m0.gk.len() && m1.gk.len() == m0.gk.len() && but_at::<
        (K, V)
    >(m1.gk, m0.gk, p) && m1.gk[p] == x;
}

pub(module) lemma set_open<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires set_rel::<K, V>(m0, m1, g, j, x)
    ensures 0 <= g && g < m0.nodes.len() && 0 <= j && j < m0.nodes[g].len && m1.nodes.len() == m0.nodes.len()
    ensures but_at::<NodeModel<(K, V), K, V>>(m1.nodes, m0.nodes, g)
    ensures m1.nodes[g].ptr == m0.nodes[g].ptr && m1.nodes[g].h == m0.nodes[g].h && m1.nodes[g].len == m0.nodes[g].len && m1.nodes[g].edge == m0.nodes[g].edge && m1.nodes[g].par == m0.nodes[g].par && m1.nodes[g].pidx == m0.nodes[g].pidx && m1.nodes[g].ch == m0.nodes[g].ch && m1.nodes[g].off == m0.nodes[g].off && m1.nodes[g].sz == m0.nodes[g].sz
    ensures but_at::<(K, V)>(m1.nodes[g].keys, m0.nodes[g].keys, j) && m1.nodes[g].keys[j] == x
    ensures but_at::<(K, V)>(m1.gk, m0.gk, key_pos::<K, V>(m0, g, j)) && 0 <= key_pos::<K, V>(m0, g, j) && key_pos::<
        K,
        V
    >(m0, g, j) < m0.gk.len()
    ensures m1.gk[key_pos::<K, V>(m0, g, j)] == x
{}

pub(module) lemma set_get<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && 0 <= i && i < m0.nodes.len()
    ensures m1.nodes.len() == m0.nodes.len()
    ensures m1.nodes[i].ptr == m0.nodes[i].ptr && m1.nodes[i].h == m0.nodes[i].h && m1.nodes[i].len == m0.nodes[i].len
    ensures m1.nodes[i].edge == m0.nodes[i].edge && m1.nodes[i].par == m0.nodes[i].par && m1.nodes[i].pidx == m0.nodes[i].pidx
    ensures m1.nodes[i].ch == m0.nodes[i].ch && m1.nodes[i].off == m0.nodes[i].off && m1.nodes[i].sz == m0.nodes[i].sz
    ensures i == g || m1.nodes[i] == m0.nodes[i] && m1.nodes[i].keys == m0.nodes[i].keys
{
    set_open::<K, V>(m0, m1, g, j, x);
    if i != g {
        but_get::<NodeModel<(K, V), K, V>>(m1.nodes, m0.nodes, g, i);
    }
}

pub(module) lemma set_layout<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires set_rel::<K, V>(m0, m1, g, j, x)
    ensures m0.same_layout(m1) && m0.same_shape(m1) && m0.same_ptrs(m1) && m0.same_ptrs_hs(m1)
{
    set_open::<K, V>(m0, m1, g, j, x);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall r in 0..i {
            m1.nodes[r].ptr == m0.nodes[r].ptr && m1.nodes[r].h == m0.nodes[r].h && m1.nodes[r].len == m0.nodes[r].len && m1.nodes[r].edge == m0.nodes[r].edge && m1.nodes[r].par == m0.nodes[r].par && m1.nodes[r].pidx == m0.nodes[r].pidx && m1.nodes[r].ch == m0.nodes[r].ch && m1.nodes[r].off == m0.nodes[r].off && m1.nodes[r].sz == m0.nodes[r].sz
        }
        decreases n - i
    {
        set_get::<K, V>(m0, m1, g, j, x, i);
        i += 1;
    }
    m0.same_layout_shape(m1);
}

lemma set_row<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int, q: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    requires 0 <= q && q < m0.nodes[i].len
    ensures m0.nodes[i].keys.len() == m0.nodes[i].len && m1.nodes[i].keys.len() == m0.nodes[i].len
    ensures i == g && q == j && m1.nodes[i].keys[q] == x || m1.nodes[i].keys[q] == m0.nodes[i].keys[q]
{
    set_rowlen::<K, V>(m0, m1, g, j, x, i);
    set_open::<K, V>(m0, m1, g, j, x);
    if i == g {
        if q != j {
            but_get::<(K, V)>(m1.nodes[g].keys, m0.nodes[g].keys, j, q);
        }
    } else {
        set_get::<K, V>(m0, m1, g, j, x, i);
    }
}

lemma set_rowlen<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    ensures m0.nodes[i].keys.len() == m0.nodes[i].len && m1.nodes[i].keys.len() == m0.nodes[i].len && m1.nodes.len() == m0.nodes.len()
{
    set_open::<K, V>(m0, m1, g, j, x);
    m0.wf_at(i);
    if i == g {
        but_len::<(K, V)>(m1.nodes[g].keys, m0.nodes[g].keys, j);
    } else {
        set_get::<K, V>(m0, m1, g, j, x, i);
    }
}

lemma set_key<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), q: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && 0 <= q && q < m0.gk.len()
    ensures m1.gk.len() == m0.gk.len()
    ensures q == key_pos::<K, V>(m0, g, j) && m1.gk[q] == x || m1.gk[q] == m0.gk[q]
{
    set_open::<K, V>(m0, m1, g, j, x);
    but_len::<(K, V)>(m1.gk, m0.gk, key_pos::<K, V>(m0, g, j));
    if q != key_pos::<K, V>(m0, g, j) {
        but_get::<(K, V)>(m1.gk, m0.gk, key_pos::<K, V>(m0, g, j), q);
    }
}

lemma set_node<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    ensures m1.model_ok(i)
{
    set_open::<K, V>(m0, m1, g, j, x);
    set_layout::<K, V>(m0, m1, g, j, x);
    set_get::<K, V>(m0, m1, g, j, x, i);
    but_len::<(K, V)>(m1.gk, m0.gk, key_pos::<K, V>(m0, g, j));
    m0.wf_at(i);
    m0.up_same(m1, i);
    if m0.nodes[i].h == 0 {
        set_leaf::<K, V>(m0, m1, g, j, x, i);
    } else {
        set_inner::<K, V>(m0, m1, g, j, x, i);
    }
}

lemma set_leaf<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    requires m0.nodes[i].h == 0 && m1.up_ok(i)
    ensures m1.model_ok(i)
{
    m0.wf_at(i);
    m0.leaf_facts(i);
    assert m0.leaf_ok(i) && m0.leaf_keys(i) by {};
    set_open::<K, V>(m0, m1, g, j, x);
    set_get::<K, V>(m0, m1, g, j, x, i);
    set_get::<K, V>(m0, m1, g, j, x, 0);
    let l = m0.nodes[i].len;
    let mut q: int = 0;
    while q < l
        invariant 0 <= q && q <= l && forall r in 0..q { m1.gk[m0.nodes[i].off + r] == m1.nodes[i].keys[r] }
        decreases l - q
    {
        let pq = m0.nodes[i].off + q;
        assert m0.gk[pq] == m0.nodes[i].keys[q] && key_pos::<K, V>(m0, i, q) == pq && 0 <= pq && pq < m0.gk.len() by {};
        set_row::<K, V>(m0, m1, g, j, x, i, q);
        set_key::<K, V>(m0, m1, g, j, x, pq);
        if i != g || q != j {
            pos_unique::<K, V>(m0, i, q, g, j);
        }
        q += 1;
    }
    set_rowlen::<K, V>(m0, m1, g, j, x, i);
    set_key::<K, V>(m0, m1, g, j, x, 0);
    m1.leaf_intro(i);
    m1.model_intro_leaf(i);
}

lemma set_inner<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    requires m0.nodes[i].h > 0 && m1.up_ok(i)
    ensures m1.model_ok(i)
{
    m0.wf_at(i);
    m0.inner_at(i);
    assert m0.inner_lens(i) by {};
    set_open::<K, V>(m0, m1, g, j, x);
    set_get::<K, V>(m0, m1, g, j, x, i);
    set_get::<K, V>(m0, m1, g, j, x, 0);
    let l = m0.nodes[i].len;
    let mut e: int = 0;
    while e <= l
        invariant 0 <= e && e <= l + 1 && forall r in 0..e { m1.child_ok(i, r) }
        decreases l + 1 - e
    {
        set_edge::<K, V>(m0, m1, g, j, x, i, e);
        e += 1;
    }
    set_rowlen::<K, V>(m0, m1, g, j, x, i);
    m1.inner_intro(i);
    assert m0.model_ok(i) && 0 <= m0.nodes[i].len && m0.nodes[i].len <= CAPACITY as int && m0.nodes[i].h <= m0.nodes[0].h by {};
    assert 0 <= m0.nodes[i].off && 0 <= m0.nodes[i].sz && m0.nodes[i].off + m0.nodes[i].sz <= m0.gk.len() by {};
    set_key::<K, V>(m0, m1, g, j, x, 0);
    m1.model_intro_inner(i);
}

lemma set_edge<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V), i: int, e: int)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf() && 0 <= i && i < m0.nodes.len()
    requires m0.nodes[i].h > 0 && 0 <= e && e <= m0.nodes[i].len
    ensures m1.child_ok(i, e)
{
    m0.wf_at(i);
    m0.inner_at(i);
    m0.child_at(i, e);
    m0.link_of(i, e);
    set_open::<K, V>(m0, m1, g, j, x);
    set_get::<K, V>(m0, m1, g, j, x, i);
    set_rowlen::<K, V>(m0, m1, g, j, x, i);
    let l = m0.nodes[i].len;
    let c = m0.nodes[i].ch[e];
    set_get::<K, V>(m0, m1, g, j, x, c);
    m1.link_intro(i, e, c, m0.nodes[i].edge[e]);
    assert m0.child_range(i, e) by {};
    m1.range_intro(i, e, c);
    if e < l {
        set_row::<K, V>(m0, m1, g, j, x, i, e);
        assert m0.child_next(i, e) by {};
        let d = m0.nodes[i].ch[e + 1];
        set_get::<K, V>(m0, m1, g, j, x, d);
        let s0 = m0.nodes[c].off + m0.nodes[c].sz;
        assert key_pos::<K, V>(m0, i, e) == s0 && m0.gk[s0] == m0.nodes[i].keys[e] && 0 <= s0 && s0 < m0.gk.len() by {};
        set_key::<K, V>(m0, m1, g, j, x, s0);
        if i != g || e != j {
            pos_unique::<K, V>(m0, i, e, g, j);
        }
        assert m1.gk[s0] == m1.nodes[i].keys[e] by {};
        m1.step_intro(i, e, c, d);
    } else {
        m1.step_intro(i, e, c, c);
    }
    m1.child_intro(i, e);
}

pub(module) lemma set_wf<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf()
    ensures m1.model_wf()
{
    set_open::<K, V>(m0, m1, g, j, x);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && m1.nodes.len() == n && forall r in 0..i { m1.model_ok(r) }
        decreases n - i
    {
        set_node::<K, V>(m0, m1, g, j, x, i);
        i += 1;
    }
    set_node::<K, V>(m0, m1, g, j, x, g);
    m1.model_over(g);
    m1.wf_over_intro(g);
    m1.over_wf(g);
}

pub(module) lemma set_intro<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires m0.model_wf() && 0 <= g && g < m0.nodes.len() && 0 <= j && j < m0.nodes[g].len
    requires m1.nodes == m0.nodes.update(g, m0.nodes[g].with_keys(m0.nodes[g].keys.update(j, x)))
    requires m1.gk == m0.gk.update(key_pos::<K, V>(m0, g, j), x)
    ensures set_rel::<K, V>(m0, m1, g, j, x)
{
    m0.wf_at(g);
    pos_ok::<K, V>(m0, g, j);
    let nd = m0.nodes[g].with_keys(m0.nodes[g].keys.update(j, x));
    but_upd::<NodeModel<(K, V), K, V>>(m0.nodes, g, nd);
    nm_eq::<(K, V), K, V>(m1.nodes[g], nd);
    but_upd::<(K, V)>(m0.nodes[g].keys, j, x);
    but_upd::<(K, V)>(m0.gk, key_pos::<K, V>(m0, g, j), x);
}

lemma set_mem<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf()
    requires forall i in 0..m0.nodes.len() { i == g || mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) }
    requires forall i in 0..m0.nodes.len() { mem_link::<K, V>(m0, i) }
    ensures forall i in 0..m1.nodes.len() { i == g || mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) }
    ensures forall i in 0..m1.nodes.len() { mem_link::<K, V>(m1, i) }
{
    set_open::<K, V>(m0, m1, g, j, x);
    set_layout::<K, V>(m0, m1, g, j, x);
    but_len::<(K, V)>(m1.gk, m0.gk, key_pos::<K, V>(m0, g, j));
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall r in 0..i {
            r == g || mem_held::<K, V, A>(m1, r) && mem_body::<K, V, A>(m1, r)
        }
        invariant forall r in 0..i { mem_link::<K, V>(m1, r) }
        decreases n - i
    {
        set_get::<K, V>(m0, m1, g, j, x, i);
        m0.mparent_same(m1, m0.nodes[i].par);
        if i != g {
            assert mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) by {};
        }
        assert mem_link::<K, V>(m0, i) by {};
        i += 1;
    }
}

pub(module) lemma but_held<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, g2: int)
    requires m0.same_shape(m1)
    requires 0 <= g && g < m0.nodes.len() && 0 <= g2 && g2 < m0.nodes.len()
    requires forall i in 0..m0.nodes.len() {
        i == g || i == g2 || m1.nodes[i].len == m0.nodes[i].len && m1.nodes[i].keys == m0.nodes[i].keys
    }
    requires forall i in 0..m0.nodes.len() {
        i == g || i == g2 || mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i)
    }
    requires mem_held::<K, V, A>(m1, g) && mem_body::<K, V, A>(m1, g) && mem_link::<K, V>(m1, g)
    requires g2 == g || mem_held::<K, V, A>(m1, g2) && mem_body::<K, V, A>(m1, g2) && mem_link::<K, V>(m1, g2)
    ensures forall i in 0..m1.nodes.len() { held_m::<K, V, A>(m1, i) }
{
    m0.same_shape_ptrs_pars(m1);
    let n = m0.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall r in 0..i {
            mem_held::<K, V, A>(m1, r) && mem_body::<K, V, A>(m1, r) && mem_link::<K, V>(m1, r)
        }
        decreases n - i
    {
        if i != g && i != g2 {
            m0.same_shape_at(m1, i);
            m0.mparent_same(m1, m0.nodes[i].par);
            assert mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) && mem_link::<K, V>(m0, i) by {};
            assert m1.nodes[i].len == m0.nodes[i].len && m1.nodes[i].keys == m0.nodes[i].keys by {};
            assert mem_held::<K, V, A>(m1, i) && mem_body::<K, V, A>(m1, i) && mem_link::<K, V>(m1, i) by {};
        }
        i += 1;
    }
    assert forall r in 0..m1.nodes.len() { mem_held::<K, V, A>(m1, r) && mem_body::<K, V, A>(m1, r) } by {};
    assert forall r in 0..m1.nodes.len() { mem_link::<K, V>(m1, r) } by {};
    work_map::<K, V, A>(m1);
}

pub(module) lemma set_held<K, V, A: Allocator>(
    m0: &Model<(K, V), K, V>,
    m1: &Model<(K, V), K, V>,
    g: int,
    j: int,
    x: (K, V),
)
    requires set_rel::<K, V>(m0, m1, g, j, x) && m0.model_wf()
    requires forall i in 0..m0.nodes.len() { i == g || mem_held::<K, V, A>(m0, i) && mem_body::<K, V, A>(m0, i) }
    requires forall i in 0..m0.nodes.len() { mem_link::<K, V>(m0, i) }
    requires m0.nodes[g].h >= 0 && nheld::<K, V, A>(m0.nodes[g].ptr, m0.nodes[g].h) && raw_gi(m0.nodes[g].ptr) == g
    requires raw_len(m0.nodes[g].ptr) as int == m0.nodes[g].len && m0.nodes[g].len <= CAPACITY as int && node_kvs::<
        K,
        V
    >(m0.nodes[g].ptr) == m1.nodes[g].keys
    requires m0.nodes[g].h == 0 || m0.nodes[g].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m0.nodes[g].ptr),
        m0.nodes[g].edge.len(),
    ) == m0.nodes[g].edge
    ensures forall i in 0..m1.nodes.len() { held_m::<K, V, A>(m1, i) }
{
    set_open::<K, V>(m0, m1, g, j, x);
    set_mem::<K, V, A>(m0, m1, g, j, x);
    body_of::<K, V, A>(m1, g);
    assert mem_held::<K, V, A>(m1, g) by {};
    work_map::<K, V, A>(m1);
}

pub(module) lemma set_keys<K: Ord, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, g: int, j: int, v: V)
    requires m0.model_wf() && sorted_kv::<K, V>(m0.gk) && 0 <= g && g < m0.nodes.len() && 0 <= j && j < m0.nodes[g].len
    requires m1.nodes == m0.nodes.update(
        g,
        m0.nodes[g].with_keys(m0.nodes[g].keys.update(j, (m0.nodes[g].keys[j].0, v))),
    )
    requires m1.gk == m0.gk.update(key_pos::<K, V>(m0, g, j), (m0.nodes[g].keys[j].0, v))
    ensures set_rel::<K, V>(m0, m1, g, j, (m0.nodes[g].keys[j].0, v)) && m1.model_wf() && sorted_kv::<K, V>(m1.gk)
    ensures m0.same_layout(m1) && m0.same_shape(m1) && m0.same_ptrs(m1) && m0.same_ptrs_hs(m1)
    ensures m1.gk.len() == m0.gk.len() && dict_of::<K, V>(m1.gk) == dict_of::<K, V>(m0.gk).insert(
        m0.nodes[g].keys[j].0,
        v,
    )
{
    pos_ok::<K, V>(m0, g, j);
    let p = key_pos::<K, V>(m0, g, j);
    set_intro::<K, V>(m0, m1, g, j, (m0.nodes[g].keys[j].0, v));
    set_layout::<K, V>(m0, m1, g, j, (m0.nodes[g].keys[j].0, v));
    set_wf::<K, V>(m0, m1, g, j, (m0.nodes[g].keys[j].0, v));
    assert m1.gk == m0.gk.update(p, (m0.gk[p].0, v)) by {};
    sorted_set::<K, V>(m0.gk, p, v);
    dict_set::<K, V>(m0.gk, p, v);
}

pub(module) lemma take_pre<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, g: int, j: int)
    requires m0.model_wf() && 0 <= g && g < m0.nodes.len() && m0.nodes[g].h == 0 && held_m::<K, V, A>(m0, g) && 0 <= j && j < m0.nodes[g].len
    ensures nheld::<K, V, A>(m0.nodes[g].ptr, 0) && raw_gi(m0.nodes[g].ptr) == g
    ensures raw_len(m0.nodes[g].ptr) as int == m0.nodes[g].len && m0.nodes[g].len <= CAPACITY as int && m0.nodes[g].keys.len() == m0.nodes[g].len
    ensures node_kvs::<K, V>(m0.nodes[g].ptr) == m0.nodes[g].keys
    ensures (slot_keys::<K, V>(m0.nodes[g].ptr)[j], slot_vals::<K, V>(m0.nodes[g].ptr)[j]) == m0.nodes[g].keys[j]
{
    m0.wf_at(g);
    held_work::<K, V, A>(m0, g);
    held_slots::<K, V, A>(m0, g);
    let n = m0.nodes[g].ptr;
    let l = m0.nodes[g].len;

    assert mem_held::<K, V, A>(m0, g) && node_matches::<K, V, A>(
        n,
        m0.nodes[g].h,
        l,
        m0.nodes[g].keys,
        m0.mparent(m0.nodes[g].par),
        m0.nodes[g].pidx,
        m0.nodes[g].edge,
    ) by {};
    kvs_def::<K, V>(n);
}

pub(module) lemma val_pre<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, g: int, j: int, v: V)
    requires m0.model_wf() && 0 <= g && g < m0.nodes.len() && held_m::<K, V, A>(m0, g) && 0 <= j && j < m0.nodes[g].len
    ensures m0.nodes[g].h >= 0 && nheld::<K, V, A>(m0.nodes[g].ptr, m0.nodes[g].h) && raw_gi(m0.nodes[g].ptr) == g
    ensures raw_len(m0.nodes[g].ptr) as int == m0.nodes[g].len && m0.nodes[g].len <= CAPACITY as int && m0.nodes[g].keys.len() == m0.nodes[g].len
    ensures pairs::<K, V>(
        slot_keys::<K, V>(m0.nodes[g].ptr).take(m0.nodes[g].len),
        slot_vals::<K, V>(m0.nodes[g].ptr).update(j, v).take(m0.nodes[g].len),
    ) == m0.nodes[g].keys.update(j, (m0.nodes[g].keys[j].0, v))
    ensures m0.nodes[g].h == 0 || m0.nodes[g].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m0.nodes[g].ptr),
        m0.nodes[g].edge.len(),
    ) == m0.nodes[g].edge
{
    m0.wf_at(g);
    held_work::<K, V, A>(m0, g);
    held_slots::<K, V, A>(m0, g);
    let n = m0.nodes[g].ptr;
    let ks = slot_keys::<K, V>(n);
    let vs = slot_vals::<K, V>(n);
    let l = m0.nodes[g].len;

    assert mem_held::<K, V, A>(m0, g) && node_matches::<K, V, A>(
        n,
        m0.nodes[g].h,
        l,
        m0.nodes[g].keys,
        m0.mparent(m0.nodes[g].par),
        m0.nodes[g].pidx,
        m0.nodes[g].edge,
    ) by {};
    assert pairs::<K, V>(ks.take(l), vs.take(l)) == m0.nodes[g].keys by {};
    pairs_set::<K, V>(ks.take(l), vs.take(l), j, v);
    assert vs.update(j, v).take(l) == vs.take(l).update(j, v) && ks.take(l)[j] == m0.nodes[g].keys[j].0 by {};
}

pub(module) lemma kv_pre<K, V, A: Allocator>(m0: &Model<(K, V), K, V>, g: int, j: int, x: (K, V))
    requires m0.model_wf() && 0 <= g && g < m0.nodes.len() && held_m::<K, V, A>(m0, g) && 0 <= j && j < m0.nodes[g].len
    ensures m0.nodes[g].h >= 0 && nheld::<K, V, A>(m0.nodes[g].ptr, m0.nodes[g].h) && raw_gi(m0.nodes[g].ptr) == g
    ensures raw_len(m0.nodes[g].ptr) as int == m0.nodes[g].len && m0.nodes[g].len <= CAPACITY as int && m0.nodes[g].keys.len() == m0.nodes[g].len
    ensures (slot_keys::<K, V>(m0.nodes[g].ptr)[j], slot_vals::<K, V>(m0.nodes[g].ptr)[j]) == m0.nodes[g].keys[j]
    ensures pairs::<K, V>(
        slot_keys::<K, V>(m0.nodes[g].ptr).update(j, x.0).take(m0.nodes[g].len),
        slot_vals::<K, V>(m0.nodes[g].ptr).update(j, x.1).take(m0.nodes[g].len),
    ) == m0.nodes[g].keys.update(j, x)
    ensures m0.nodes[g].h == 0 || m0.nodes[g].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m0.nodes[g].ptr),
        m0.nodes[g].edge.len(),
    ) == m0.nodes[g].edge
{
    m0.wf_at(g);
    held_work::<K, V, A>(m0, g);
    held_slots::<K, V, A>(m0, g);
    let n = m0.nodes[g].ptr;
    let ks = slot_keys::<K, V>(n);
    let vs = slot_vals::<K, V>(n);
    let l = m0.nodes[g].len;

    assert mem_held::<K, V, A>(m0, g) && node_matches::<K, V, A>(
        n,
        m0.nodes[g].h,
        l,
        m0.nodes[g].keys,
        m0.mparent(m0.nodes[g].par),
        m0.nodes[g].pidx,
        m0.nodes[g].edge,
    ) by {};
    assert pairs::<K, V>(ks.take(l), vs.take(l)) == m0.nodes[g].keys by {};
    pairs_put::<K, V>(ks.take(l), vs.take(l), j, x);

    assert ks.update(j, x.0).take(l) == ks.take(l).update(j, x.0) && vs.update(j, x.1).take(l) == vs.take(l).update(
        j,
        x.1,
    ) by {};
}

lemma sorted_set<K: Ord, V>(s: Seq<(K, V)>, p: int, v: V)
    requires sorted_kv::<K, V>(s) && 0 <= p && p < s.len()
    ensures sorted_kv::<K, V>(s.update(p, (s[p].0, v)))
{
    let t = s.update(p, (s[p].0, v));
    assert t.len() == s.len() && forall q in 0..s.len() { t[q].0 == s[q].0 } by {};
}

pub(module) lemma sorted_one<K: Ord, V>(s: Seq<(K, V)>, a: int, b: int)
    requires sorted_kv::<K, V>(s) && 0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b]
    ensures a == b
{
    K::less_irrefl(&s[a].0);
    if a < b {
        sorted_at::<K, V>(s, a, b);
    } else if b < a {
        sorted_at::<K, V>(s, b, a);
    }
}

pub(module) lemma pos_same<K, V>(m0: &Model<(K, V), K, V>, m1: &Model<(K, V), K, V>, i: int, j: int)
    requires m0.model_wf() && 0 <= i && i < m0.nodes.len() && 0 <= j && j < m0.nodes[i].len
    requires m0.same_layout(m1)
    ensures key_pos::<K, V>(m1, i, j) == key_pos::<K, V>(m0, i, j)
{
    m0.same_layout_at(m1, i);
    if m0.nodes[i].h > 0 {
        m0.wf_at(i);
        m0.inner_at(i);
        m0.child_at(i, j);
        m0.link_of(i, j);
        m0.same_layout_at(m1, m0.nodes[i].ch[j]);
    }
}

pub(module) spec fn gap_pos<K, V>(m: &Model<(K, V), K, V>, x: int, i: int) int
    requires 0 <= x && x < m.nodes.len()
{
    if m.nodes[x].h == 0 {
        return m.nodes[x].off + i;
    }
    if i < 0 || i >= m.nodes[x].ch.len() || m.nodes[x].ch[i] < 0 || m.nodes[x].ch[i] >= m.nodes.len() {
        return -1;
    }
    let c = m.nodes[x].ch[i];
    return m.nodes[c].off + m.nodes[c].sz;
}

pub(module) spec fn link_mem<K, V>(m: &Model<(K, V), K, V>, q: int) bool {
    if q < 0 || q >= m.nodes.len() {
        return false;
    }
    let n = m.nodes[q].ptr;
    let l = m.nodes[q].len;
    return raw_gi(n) == q && 0 <= m.nodes[q].h && raw_len(n) as int == l && 0 <= l && l <= CAPACITY as int && pairs::<
        K,
        V
    >(slot_keys::<K, V>(n).take(l), slot_vals::<K, V>(n).take(l)) == m.nodes[q].keys && raw_parent(n) == m.mparent(
        m.nodes[q].par,
    ) && raw_pidx(n) as int == m.nodes[q].pidx && (m.nodes[q].h == 0 || m.nodes[q].edge.len() <= CAPACITY as int + 1 && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(n), m.nodes[q].edge.len()) == m.nodes[q].edge);
}

@opaque
pub(module) spec fn links_ok<K, V>(m: &Model<(K, V), K, V>) bool {
    return forall q in 0..m.nodes.len() { trigger(link_mem::<K, V>(m, q)) };
}

pub(module) lemma link_at<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires links_ok::<K, V>(m) && 0 <= q && q < m.nodes.len()
    ensures raw_gi(m.nodes[q].ptr) == q && 0 <= m.nodes[q].h && raw_len(m.nodes[q].ptr) as int == m.nodes[q].len && 0 <= m.nodes[q].len && m.nodes[q].len <= CAPACITY as int
    ensures raw_parent(m.nodes[q].ptr) == m.mparent(m.nodes[q].par) && raw_pidx(m.nodes[q].ptr) as int == m.nodes[q].pidx
{
    assert link_mem::<K, V>(m, q) by {};
}

pub(module) lemma edge_at<K, V>(m: &Model<(K, V), K, V>, q: int, e: int)
    requires links_ok::<K, V>(m) && 0 <= q && q < m.nodes.len() && m.nodes[q].h > 0 && 0 <= e && e < m.nodes[q].edge.len()
    ensures slot_edges::<K, V>(m.nodes[q].ptr)[e].bits == m.nodes[q].edge[e]
{
    assert link_mem::<K, V>(m, q) by {};
    bits_eq_at::<K, V>(slot_edges::<K, V>(m.nodes[q].ptr), m.nodes[q].edge.len(), m.nodes[q].edge);
}

pub(module) lemma links_intro<K, V>(m: &Model<(K, V), K, V>)
    requires forall q in 0..m.nodes.len() { link_mem::<K, V>(m, q) }
    ensures links_ok::<K, V>(m)
{}

pub(module) lemma edge_kid<K, V>(m: &Model<(K, V), K, V>, y: int, e: int)
    requires m.model_wf() && 0 <= y && y < m.nodes.len() && m.nodes[y].h > 0 && 0 <= e && e <= m.nodes[y].len
    ensures m.nodes[y].ch.len() == m.nodes[y].len + 1 && m.nodes[y].edge.len() == m.nodes[y].len + 1 && m.nodes[y].keys.len() == m.nodes[y].len && m.nodes[y].len <= CAPACITY as int
    ensures 0 <= m.nodes[y].ch[e] && m.nodes[y].ch[e] < m.nodes.len() && m.nodes[m.nodes[y].ch[e]].h == m.nodes[y].h - 1 && node_at::<
        K,
        V
    >(m.nodes[y].edge[e]) == m.nodes[m.nodes[y].ch[e]].ptr
    ensures 0 <= m.nodes[m.nodes[y].ch[e]].sz && m.nodes[y].off <= m.nodes[m.nodes[y].ch[e]].off && (e > 0 || m.nodes[m.nodes[y].ch[e]].off == m.nodes[y].off)
    ensures gap_pos::<K, V>(m, y, e) == m.nodes[m.nodes[y].ch[e]].off + m.nodes[m.nodes[y].ch[e]].sz
    ensures e < m.nodes[y].len ==> m.nodes[m.nodes[y].ch[e + 1]].off == gap_pos::<K, V>(m, y, e) + 1
{
    m.wf_at(y);
    m.inner_at(y);
    m.link_of(y, e);
    m.range_of(y, e);
    if e < m.nodes[y].len {
        m.next_of(y, e);
    }
}

pub(module) lemma up_at<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && 0 < x && x < m.nodes.len()
    ensures 0 <= m.nodes[x].par && m.nodes[x].par < m.nodes.len() && 0 <= m.nodes[x].pidx && m.nodes[x].pidx <= m.nodes[m.nodes[x].par].len
    ensures m.nodes[m.nodes[x].par].h == m.nodes[x].h + 1 && m.nodes[m.nodes[x].par].h <= m.nodes[0].h
    ensures gap_pos::<K, V>(m, m.nodes[x].par, m.nodes[x].pidx) == m.nodes[x].off + m.nodes[x].sz
{
    m.wf_at(x);
    m.up_of(x);
    let p = m.nodes[x].par;
    m.wf_at(p);
    m.inner_at(p);
    assert m.inner_lens(p) by {};
}

lemma off_at<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && 0 <= x && x < m.nodes.len()
    ensures 0 <= m.nodes[x].off && 0 <= m.nodes[x].sz && m.nodes[x].off + m.nodes[x].sz <= m.gk.len()
{
    m.wf_at(x);
}

lemma end_at<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && 0 <= x && x < m.nodes.len()
    ensures gap_pos::<K, V>(m, x, m.nodes[x].len) == m.nodes[x].off + m.nodes[x].sz && 0 <= m.nodes[x].h && m.nodes[x].h <= m.nodes[0].h
{
    m.wf_at(x);
    if m.nodes[x].h == 0 {
        m.leaf_of(x);
    } else {
        m.inner_at(x);
        m.range_of(x, m.nodes[x].len);
    }
}

lemma climb_one<K, V>(n: *mut Leaf<K, V>, i: int, f: int)
    requires f > 0 && i >= raw_len(n) as int
    ensures climb_node::<K, V>(n, i, f) == climb_node::<K, V>(raw_parent(n), raw_pidx(n) as int, f - 1)
    ensures climb_idx::<K, V>(n, i, f) == climb_idx::<K, V>(raw_parent(n), raw_pidx(n) as int, f - 1)
    ensures climb_up::<K, V>(n, i, f) == climb_up::<K, V>(raw_parent(n), raw_pidx(n) as int, f - 1) + 1
{}

lemma climb_stop<K, V>(n: *mut Leaf<K, V>, i: int, f: int)
    requires i < raw_len(n) as int
    ensures climb_node::<K, V>(n, i, f) == n && climb_idx::<K, V>(n, i, f) == i && climb_up::<K, V>(n, i, f) == 0
{}

lemma climb_at<K, V>(m: &Model<(K, V), K, V>, x: int, i: int, f: int)
    requires m.model_wf() && links_ok::<K, V>(m) && m.nodes.len() != 0 && m.nodes[0].off == 0 && m.nodes[0].sz == m.gk.len() && m.nodes[0].par == -1
    requires 0 <= x && x < m.nodes.len() && 0 <= i && i <= m.nodes[x].len && 0 <= gap_pos::<K, V>(m, x, i) && gap_pos::<
        K,
        V
    >(m, x, i) < m.gk.len()
    requires f >= m.nodes[0].h - m.nodes[x].h
    ensures climb_ends::<K, V>(m.nodes[x].ptr, i, f)
    ensures 0 <= raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f)) && raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f)) < m.nodes.len()
    ensures m.nodes[raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f))].ptr == climb_node::<K, V>(m.nodes[x].ptr, i, f)
    ensures climb_idx::<K, V>(m.nodes[x].ptr, i, f) < m.nodes[raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f))].len
    ensures gap_pos::<K, V>(
        m,
        raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f)),
        climb_idx::<K, V>(m.nodes[x].ptr, i, f),
    ) == gap_pos::<K, V>(m, x, i)
    ensures climb_up::<K, V>(m.nodes[x].ptr, i, f) == m.nodes[raw_gi(climb_node::<K, V>(m.nodes[x].ptr, i, f))].h - m.nodes[x].h
    ensures climb_up::<K, V>(m.nodes[x].ptr, i, f) >= 0
    ensures climb_up::<K, V>(m.nodes[x].ptr, i, f) == 0 ==> climb_node::<K, V>(m.nodes[x].ptr, i, f) == m.nodes[x].ptr && climb_idx::<
        K,
        V
    >(m.nodes[x].ptr, i, f) == i && i < m.nodes[x].len
    decreases f
{
    let n = m.nodes[x].ptr;
    link_at::<K, V>(m, x);
    if i < m.nodes[x].len {
        climb_stop::<K, V>(n, i, f);
        return;
    }
    end_at::<K, V>(m, x);
    assert x != 0 by {};
    up_at::<K, V>(m, x);
    let p = m.nodes[x].par;
    let pe = m.nodes[x].pidx;
    assert raw_parent(n) == m.nodes[p].ptr && raw_pidx(n) as int == pe by {};
    climb_one::<K, V>(n, i, f);
    climb_at::<K, V>(m, p, pe, f - 1);
}

pub(module) lemma first_ok<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && links_ok::<K, V>(m) && 0 <= x && x < m.nodes.len()
    ensures 0 <= raw_gi(first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h)) && raw_gi(
        first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h),
    ) < m.nodes.len()
    ensures m.nodes[raw_gi(first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].ptr == first_at::<K, V>(
        m.nodes[x].ptr,
        m.nodes[x].h,
    )
    ensures m.nodes[raw_gi(first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].h == 0 && m.nodes[raw_gi(
        first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h),
    )].off == m.nodes[x].off
    ensures 0 <= m.nodes[raw_gi(first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].len
    decreases m.nodes[x].h
{
    link_at::<K, V>(m, x);
    if m.nodes[x].h > 0 {
        edge_kid::<K, V>(m, x, 0);
        edge_at::<K, V>(m, x, 0);
        let c = m.nodes[x].ch[0];
        assert first_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h) == first_at::<K, V>(m.nodes[c].ptr, m.nodes[c].h) by {};
        first_ok::<K, V>(m, c);
    }
}

pub(module) lemma last_ok<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && links_ok::<K, V>(m) && 0 <= x && x < m.nodes.len()
    ensures last_path::<K, V>(m.nodes[x].ptr, m.nodes[x].h)
    ensures 0 <= raw_gi(last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h)) && raw_gi(
        last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h),
    ) < m.nodes.len()
    ensures m.nodes[raw_gi(last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].ptr == last_at::<K, V>(
        m.nodes[x].ptr,
        m.nodes[x].h,
    )
    ensures m.nodes[raw_gi(last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].h == 0
    ensures m.nodes[raw_gi(last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h))].off + m.nodes[raw_gi(
        last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h),
    )].sz == m.nodes[x].off + m.nodes[x].sz
    decreases m.nodes[x].h
{
    link_at::<K, V>(m, x);
    if m.nodes[x].h > 0 {
        let e = m.nodes[x].len;
        edge_kid::<K, V>(m, x, e);
        edge_at::<K, V>(m, x, e);
        m.wf_at(x);
        m.inner_at(x);
        m.range_of(x, e);
        let c = m.nodes[x].ch[e];
        assert last_at::<K, V>(m.nodes[x].ptr, m.nodes[x].h) == last_at::<K, V>(m.nodes[c].ptr, m.nodes[c].h) by {};
        last_ok::<K, V>(m, c);
    }
}

pub(module) lemma slot_at<K, V>(m: &Model<(K, V), K, V>, q: int, j: int)
    requires links_ok::<K, V>(m) && 0 <= q && q < m.nodes.len() && 0 <= j && j < m.nodes[q].len
    ensures j < CAPACITY as int && slot_keys::<K, V>(m.nodes[q].ptr)[j] == m.nodes[q].keys[j].0 && slot_vals::<K, V>(
        m.nodes[q].ptr,
    )[j] == m.nodes[q].keys[j].1
{
    assert link_mem::<K, V>(m, q) by {};
    let n = m.nodes[q].ptr;
    let l = m.nodes[q].len;
    pairs_at::<K, V>(slot_keys::<K, V>(n).take(l), slot_vals::<K, V>(n).take(l));

    assert slot_keys::<K, V>(n).take(l)[j] == slot_keys::<K, V>(n)[j] && slot_vals::<K, V>(n).take(l)[j] == slot_vals::<
        K,
        V
    >(n)[j] by {};
}

pub(module) lemma step_at<K, V>(m: &Model<(K, V), K, V>, g: int, j: int)
    requires m.model_wf() && links_ok::<K, V>(m) && m.nodes.len() != 0 && m.nodes[0].off == 0 && m.nodes[0].sz == m.gk.len() && m.nodes[0].par == -1
    requires m.nodes[0].h <= CLIMB as int && 0 <= g && g < m.nodes.len() && m.nodes[g].h == 0 && 0 <= j && j <= m.nodes[g].len && m.nodes[g].off + j < m.gk.len()
    ensures climb_ends::<K, V>(m.nodes[g].ptr, j, CLIMB as int) && climb_key::<K, V>(
        m,
        m.nodes[g].ptr,
        j,
        m.nodes[g].off + j,
    )
    ensures gap_at::<K, V>(
        m,
        next_front::<K, V>(m.nodes[g].ptr, j),
        next_idx::<K, V>(m.nodes[g].ptr, j),
        m.nodes[g].off + j + 1,
    )
    ensures m.nodes[raw_gi(climb_node::<K, V>(m.nodes[g].ptr, j, CLIMB as int))].h == 0 ==> raw_gi(
        climb_node::<K, V>(m.nodes[g].ptr, j, CLIMB as int),
    ) == g && climb_idx::<K, V>(m.nodes[g].ptr, j, CLIMB as int) == j
{
    let n = m.nodes[g].ptr;
    off_at::<K, V>(m, g);
    climb_at::<K, V>(m, g, j, CLIMB as int);
    let cn = climb_node::<K, V>(n, j, CLIMB as int);
    let ci = climb_idx::<K, V>(n, j, CLIMB as int);
    let up = climb_up::<K, V>(n, j, CLIMB as int);
    let y = raw_gi(cn);
    pos_ok::<K, V>(m, y, ci);
    assert key_pos::<K, V>(m, y, ci) == m.nodes[g].off + j by {};
    assert climb_key::<K, V>(m, n, j, m.nodes[g].off + j) by {};
    if up != 0 {
        next_first::<K, V>(m, y, ci);
        assert cn == m.nodes[y].ptr && up == m.nodes[y].h && gap_pos::<K, V>(m, y, ci) == m.nodes[g].off + j by {};
        let z = first_at::<K, V>(node_at::<K, V>(slot_edges::<K, V>(m.nodes[y].ptr)[ci + 1].bits), m.nodes[y].h - 1);
        assert front_at::<K, V>(m, z, m.nodes[g].off + j + 1) by {};
        assert next_front::<K, V>(n, j) == z && next_idx::<K, V>(n, j) == 0 by {};
    }
}

spec fn climb_key<K, V>(m: &Model<(K, V), K, V>, n: *mut Leaf<K, V>, j: int, r: int) bool {
    let cn = climb_node::<K, V>(n, j, CLIMB as int);
    let y = raw_gi(cn);
    let ci = climb_idx::<K, V>(n, j, CLIMB as int);
    return 0 <= y && y < m.nodes.len() && m.nodes[y].ptr == cn && 0 <= ci && ci < m.nodes[y].len && m.nodes[y].keys.len() == m.nodes[y].len && 0 <= r && r < m.gk.len() && m.nodes[y].keys[ci] == m.gk[r];
}

pub(module) spec fn gap_at<K, V>(m: &Model<(K, V), K, V>, z: *mut Leaf<K, V>, i: int, r: int) bool {
    let q = raw_gi(z);
    return 0 <= q && q < m.nodes.len() && m.nodes[q].ptr == z && m.nodes[q].h == 0 && 0 <= i && i <= m.nodes[q].len && m.nodes[q].off + i == r;
}

pub(module) lemma next_first<K, V>(m: &Model<(K, V), K, V>, y: int, ci: int)
    requires m.model_wf() && links_ok::<K, V>(m) && 0 <= y && y < m.nodes.len() && m.nodes[y].h > 0 && 0 <= ci && ci < m.nodes[y].len
    ensures front_at::<K, V>(
        m,
        first_at::<K, V>(node_at::<K, V>(slot_edges::<K, V>(m.nodes[y].ptr)[ci + 1].bits), m.nodes[y].h - 1),
        gap_pos::<K, V>(m, y, ci) + 1,
    )
{
    edge_kid::<K, V>(m, y, ci);
    edge_kid::<K, V>(m, y, ci + 1);
    edge_at::<K, V>(m, y, ci + 1);
    let c = m.nodes[y].ch[ci + 1];
    first_ok::<K, V>(m, c);

    assert first_at::<K, V>(node_at::<K, V>(slot_edges::<K, V>(m.nodes[y].ptr)[ci + 1].bits), m.nodes[y].h - 1) == first_at::<
        K,
        V
    >(m.nodes[c].ptr, m.nodes[c].h) by {};
}

spec fn front_at<K, V>(m: &Model<(K, V), K, V>, z: *mut Leaf<K, V>, r: int) bool {
    let q = raw_gi(z);
    return 0 <= q && q < m.nodes.len() && m.nodes[q].ptr == z && m.nodes[q].h == 0 && m.nodes[q].off == r && 0 <= m.nodes[q].len;
}

pub(module) spec fn mem_held<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int) bool {
    return 0 <= i && i < m.nodes.len() && i < m.nodes.len() && m.nodes[i].h >= 0 && nheld::<K, V, A>(
        m.nodes[i].ptr,
        m.nodes[i].h,
    ) && unsafe (*m.nodes[i].ptr).gi == i;
}

pub(module) spec fn mem_body<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int) bool {
    if i < 0 || i >= m.nodes.len() {
        return false;
    }
    let n = m.nodes[i].ptr;
    return node_fits::<K, V, A>(
        n,
        m.nodes[i].h,
        m.nodes[i].len,
        m.nodes[i].keys,
        raw_parent(n),
        raw_pidx(n) as int,
        m.nodes[i].edge,
    );
}

pub(module) spec fn mem_link<K, V>(m: &Model<(K, V), K, V>, i: int) bool {
    if i < 0 || i >= m.nodes.len() {
        return false;
    }
    let n = m.nodes[i].ptr;
    return raw_parent(n) == m.mparent(m.nodes[i].par) && raw_pidx(n) as int == m.nodes[i].pidx;
}

@opaque
pub(module) spec fn node_fits<K, V, A: Allocator>(
    n: *mut Leaf<K, V>,
    h: int,
    len: int,
    keys: Seq<(K, V)>,
    par: *mut Leaf<K, V>,
    pidx: int,
    es: Seq<usize>,
) bool {
    let l = raw_len(n) as int;
    let ks: []K = unsafe (*n).keys;
    let vs: []V = unsafe (*n).vals;
    return h >= 0 && l == len && l <= CAPACITY as int && pairs::<K, V>(ks.view().take(l), vs.view().take(l)) == keys && raw_parent(
        n,
    ) == par && raw_pidx(n) as int == pidx && (h == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(n),
        es.len(),
    ) == es);
}

pub(module) lemma fits_def<K, V, A: Allocator>(
    n: *mut Leaf<K, V>,
    h: int,
    len: int,
    keys: Seq<(K, V)>,
    par: *mut Leaf<K, V>,
    pidx: int,
    es: Seq<usize>,
)
    ensures node_fits::<K, V, A>(n, h, len, keys, par, pidx, es) == (h >= 0 && raw_len(n) as int == len && 0 <= len && len <= CAPACITY as int && kvs_take::<
        K,
        V
    >(n, len) == keys && raw_parent(n) == par && raw_pidx(n) as int == pidx && (h == 0 || es.len() <= CAPACITY as int + 1 && bits_of::<
        K,
        V
    >(slot_edges::<K, V>(n), es.len()) == es))
{}

lemma fits_matches<K, V, A: Allocator>(
    n: *mut Leaf<K, V>,
    h: int,
    len: int,
    keys: Seq<(K, V)>,
    par: *mut Leaf<K, V>,
    pidx: int,
    es: Seq<usize>,
)
    requires h >= 0 && nheld::<K, V, A>(n, h) && node_fits::<K, V, A>(n, h, len, keys, par, pidx, es)
    ensures node_matches::<K, V, A>(n, h, len, keys, par, pidx, es)
{}

pub(module) lemma matches_fits<K, V, A: Allocator>(
    n: *mut Leaf<K, V>,
    h: int,
    len: int,
    keys: Seq<(K, V)>,
    par: *mut Leaf<K, V>,
    pidx: int,
    es: Seq<usize>,
)
    requires node_matches::<K, V, A>(n, h, len, keys, par, pidx, es)
    ensures h >= 0 && nheld::<K, V, A>(n, h) && node_fits::<K, V, A>(n, h, len, keys, par, pidx, es)
{}

pub(module) lemma body_of<K, V, A: Allocator>(m: &Model<(K, V), K, V>, g: int)
    requires 0 <= g && g < m.nodes.len() && m.nodes[g].h >= 0
    requires raw_len(m.nodes[g].ptr) as int == m.nodes[g].len && m.nodes[g].len <= CAPACITY as int && node_kvs::<K, V>(
        m.nodes[g].ptr,
    ) == m.nodes[g].keys
    requires m.nodes[g].h == 0 || m.nodes[g].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
        slot_edges::<K, V>(m.nodes[g].ptr),
        m.nodes[g].edge.len(),
    ) == m.nodes[g].edge
    ensures mem_body::<K, V, A>(m, g)
{
    let n = m.nodes[g].ptr;
    fits_def::<K, V, A>(
        n,
        m.nodes[g].h,
        m.nodes[g].len,
        m.nodes[g].keys,
        raw_parent(n),
        raw_pidx(n) as int,
        m.nodes[g].edge,
    );
}

pub(module) spec fn held_m<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int) bool {
    if !mem_held::<K, V, A>(m, i) {
        return false;
    }
    return node_matches::<K, V, A>(
        m.nodes[i].ptr,
        m.nodes[i].h,
        m.nodes[i].len,
        m.nodes[i].keys,
        m.mparent(m.nodes[i].par),
        m.nodes[i].pidx,
        m.nodes[i].edge,
    );
}

pub(module) lemma held_works<K, V, A: Allocator>(m: &Model<(K, V), K, V>)
    requires forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) }
    ensures forall i in 0..m.nodes.len() { mem_held::<K, V, A>(m, i) && mem_body::<K, V, A>(m, i) }
    ensures forall i in 0..m.nodes.len() { mem_link::<K, V>(m, i) }
{
    let n = m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall j in 0..m.nodes.len() {
            j < i && mem_held::<K, V, A>(m, j) && mem_body::<K, V, A>(m, j) && mem_link::<K, V>(m, j) || j >= i && held_m::<
                K,
                V,
                A
            >(m, j)
        }
        decreases n - i
    {
        held_work::<K, V, A>(m, i);
        i += 1;
    }
}

pub(module) lemma held_work<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int)
    requires held_m::<K, V, A>(m, i)
    ensures mem_held::<K, V, A>(m, i) && mem_body::<K, V, A>(m, i) && mem_link::<K, V>(m, i)
{
    let n = m.nodes[i].ptr;
    matches_fits::<K, V, A>(
        n,
        m.nodes[i].h,
        m.nodes[i].len,
        m.nodes[i].keys,
        m.mparent(m.nodes[i].par),
        m.nodes[i].pidx,
        m.nodes[i].edge,
    );
}

pub(module) lemma work_held<K, V, A: Allocator>(m: &Model<(K, V), K, V>, i: int)
    requires mem_held::<K, V, A>(m, i) && mem_body::<K, V, A>(m, i) && mem_link::<K, V>(m, i)
    ensures held_m::<K, V, A>(m, i)
{
    let n = m.nodes[i].ptr;
    fits_matches::<K, V, A>(
        n,
        m.nodes[i].h,
        m.nodes[i].len,
        m.nodes[i].keys,
        m.mparent(m.nodes[i].par),
        m.nodes[i].pidx,
        m.nodes[i].edge,
    );
}

pub(module) lemma work_map<K, V, A: Allocator>(m: &Model<(K, V), K, V>)
    requires forall i in 0..m.nodes.len() { mem_held::<K, V, A>(m, i) && mem_body::<K, V, A>(m, i) }
    requires forall i in 0..m.nodes.len() { mem_link::<K, V>(m, i) }
    ensures forall i in 0..m.nodes.len() { held_m::<K, V, A>(m, i) }
{
    let n = m.nodes.len();
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall q in 0..i { held_m::<K, V, A>(m, q) }
        decreases n - i
    {
        assert mem_held::<K, V, A>(m, i) && mem_body::<K, V, A>(m, i) && mem_link::<K, V>(m, i) by {};
        work_held::<K, V, A>(m, i);
        i = i + 1;
    }
}

@opaque
pub(module) spec fn wf_at<K, V>(m: &Model<(K, V), K, V>, c: int) bool {
    return m.wf_over(c);
}

pub(module) lemma wf_in<K, V>(m: &Model<(K, V), K, V>, c: int)
    requires m.wf_over(c)
    ensures wf_at::<K, V>(m, c)
{}

pub(module) lemma wf_out<K, V>(m: &Model<(K, V), K, V>, c: int)
    requires wf_at::<K, V>(m, c)
    ensures m.wf_over(c)
{}
