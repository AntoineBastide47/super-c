// B-tree model invariants, well-formedness, and insert/delete proofs.
import std::collections::btree::core as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

extend<E, K, V> Model<E, K, V> {
    pub(module) spec fn empty() Model<E, K, V> {
        let mut m = Model::<E, K, V> {};
        m.nodes = Seq::<NodeModel<E, K, V>>::empty();
        m.gk = Seq::<E>::empty();
        return m;
    }

    pub(module) spec fn singleton(root: *mut Leaf<K, V>, key: E) Model<E, K, V> {
        let mut m = Model::<E, K, V> {};
        m.nodes = Seq::<NodeModel<E, K, V>>::empty().push(
            NodeModel::<E, K, V>::new(
                root,
                0,
                1,
                Seq::<E>::empty().push(key),
                Seq::<usize>::empty(),
                -1,
                0,
                Seq::<int>::empty(),
                0,
                1,
            ),
        );
        m.gk = Seq::<E>::empty().push(key);
        return m;
    }

    pub(module) spec fn mparent(self: &Model<E, K, V>, p: int) *mut Leaf<K, V> {
        return if p < 0 || p >= self.nodes.len() {
            null
        } else {
            self.nodes[p].ptr
        };
    }

    pub(module) spec fn anc(self: &Model<E, K, V>, i: int, g: int, d: int) bool
        decreases d
    {
        if i == g {
            return true;
        }
        if d <= 0 || g < 0 || g >= self.nodes.len() {
            return false;
        }
        return self.anc(i, self.nodes[g].par, d - 1);
    }

    pub(module) spec fn chain_below(self: &Model<E, K, V>, i: int, g: int, d: int) int
        decreases d
    {
        if d <= 0 || g < 0 || g >= self.nodes.len() || self.nodes[g].par == i {
            return g;
        }
        return self.chain_below(i, self.nodes[g].par, d - 1);
    }

    pub(module) lemma anc_none(self: &Model<E, K, V>, i: int, d: int)
        requires 0 <= i
        ensures !self.anc(i, -1, d)
    {}

    pub(module) lemma anc_top(self: &Model<E, K, V>, i: int, g: int, d: int)
        requires 0 < i && 0 < self.nodes.len() && self.nodes[0].par == -1 && g == 0
        ensures !self.anc(i, g, d)
    {
        self.anc_none(i, d - 1);
    }

    pub(module) lemma anc_par(self: &Model<E, K, V>, c: int, g: int, d: int)
        requires self.anc(c, g, d) && 0 <= c && c < self.nodes.len() && d >= 0
        ensures self.anc(self.nodes[c].par, g, d + 1)
        decreases d
    {
        if c == g {
            assert self.anc(self.nodes[c].par, self.nodes[g].par, d) by {};
        } else {
            self.anc_par(c, self.nodes[g].par, d - 1);
        }
        self.anc_more(self.nodes[c].par, self.nodes[g].par, g, d);
    }

    pub(module) lemma anc_deep(self: &Model<E, K, V>, i: int, g: int, d: int, d2: int)
        requires self.anc(i, g, d) && d <= d2
        ensures self.anc(i, g, d2)
        decreases d
    {
        if i != g {
            self.anc_deep(i, self.nodes[g].par, d - 1, d2 - 1);
        }
    }

    pub(module) lemma anc_more(self: &Model<E, K, V>, i: int, q: int, g: int, d: int)
        requires 0 <= g && g < self.nodes.len() && self.nodes[g].par == q && self.anc(i, q, d) && d >= 0
        ensures self.anc(i, g, d + 1)
    {}

    @opaque
    pub(module) spec fn same_ptrs_hs(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        return m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        };
    }

    pub(module) lemma same_ptrs_hs_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires self.same_ptrs_hs(m1) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
    {}

    pub(module) lemma same_ptrs_hs_ptrs(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.same_ptrs_hs(m1)
        ensures self.same_ptrs(m1)
    {}

    pub(module) lemma same_ptrs_hs_in(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        }
        ensures self.same_ptrs_hs(m1)
    {}

    pub(module) lemma same_ptrs_hs_refl(self: &Model<E, K, V>)
        ensures self.same_ptrs_hs(self)
    {}

    pub(module) lemma same_ptrs_hs_trans(self: &Model<E, K, V>, m1: &Model<E, K, V>, m2: &Model<E, K, V>)
        requires self.same_ptrs_hs(m1) && m1.same_ptrs_hs(m2)
        ensures self.same_ptrs_hs(m2)
    {}

    @opaque
    pub(module) spec fn same_but2_lc(self: &Model<E, K, V>, m1: &Model<E, K, V>, a: int, b: int) bool {
        return self.same_ptrs_hs(m1) && forall i in 0..self.nodes.len() {
            i == a || i == b || m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].ch == self.nodes[i].ch
        };
    }

    pub(module) lemma same_but2_lc_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, a: int, b: int, i: int)
        requires self.same_but2_lc(m1, a, b) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures i == a || i == b || m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].ch == self.nodes[i].ch
    {
        self.same_ptrs_hs_at(m1, i);
    }

    pub(module) lemma same_but2_lc_ptrs_hs(self: &Model<E, K, V>, m1: &Model<E, K, V>, a: int, b: int)
        requires self.same_but2_lc(m1, a, b)
        ensures self.same_ptrs_hs(m1)
    {}

    pub(module) lemma same_but2_lc_refl(self: &Model<E, K, V>, a: int, b: int)
        ensures self.same_but2_lc(self, a, b)
    {
        self.same_ptrs_hs_refl();
    }

    pub(module) lemma same_but2_lc_in(self: &Model<E, K, V>, m1: &Model<E, K, V>, a: int, b: int)
        requires self.same_ptrs_hs(m1) && forall i in 0..self.nodes.len() {
            i == a || i == b || m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].ch == self.nodes[i].ch
        }
        ensures self.same_but2_lc(m1, a, b)
    {}

    @opaque
    pub(module) spec fn drop_ptrs_hs(self: &Model<E, K, V>, m2: &Model<E, K, V>, y: int) bool {
        let n = self.nodes.len();
        return n >= 2 && 0 <= y && y < n && m2.nodes.len() == n - 1 && forall j in 0..n - 1 {
            m2.nodes[j].ptr == self.nodes[src(j, y, n)].ptr && m2.nodes[j].h == self.nodes[src(j, y, n)].h
        };
    }

    pub(module) lemma drop_ptrs_hs_at(self: &Model<E, K, V>, m2: &Model<E, K, V>, y: int, j: int)
        requires self.drop_ptrs_hs(m2, y) && 0 <= j && j < self.nodes.len() - 1
        ensures m2.nodes.len() == self.nodes.len() - 1
        ensures m2.nodes[j].ptr == self.nodes[src(j, y, self.nodes.len())].ptr && m2.nodes[j].h == self.nodes[src(
            j,
            y,
            self.nodes.len(),
        )].h
    {}

    pub(module) lemma drop_to_ptrs_hs(self: &Model<E, K, V>, m2: &Model<E, K, V>, y: int)
        requires self.drop_rel(m2, y)
        ensures self.drop_ptrs_hs(m2, y)
    {
        let n = self.nodes.len();
        let mut j: int = 0;
        while j < n - 1
            invariant 0 <= j && j <= n - 1
            invariant forall q in 0..j {
                m2.nodes[q].ptr == self.nodes[src(q, y, n)].ptr && m2.nodes[q].h == self.nodes[src(q, y, n)].h
            }
            decreases n - 1 - j
        {
            self.drop_get(m2, y, j, src(j, y, n));
            j += 1;
        }
    }

    pub(module) lemma drop_ptrs_hs_pre(self: &Model<E, K, V>, m1: &Model<E, K, V>, m2: &Model<E, K, V>, y: int)
        requires self.same_ptrs_hs(m1) && m1.drop_ptrs_hs(m2, y)
        ensures self.drop_ptrs_hs(m2, y)
    {
        let n = self.nodes.len();
        let mut j: int = 0;
        while j < n - 1
            invariant 0 <= j && j <= n - 1
            invariant forall q in 0..j {
                m2.nodes[q].ptr == self.nodes[src(q, y, n)].ptr && m2.nodes[q].h == self.nodes[src(q, y, n)].h
            }
            decreases n - 1 - j
        {
            m1.drop_ptrs_hs_at(m2, y, j);
            self.same_ptrs_hs_at(m1, src(j, y, n));
            j += 1;
        }
    }

    @opaque
    pub(module) spec fn same_ptrs(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        return m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr
        };
    }

    pub(module) lemma same_ptrs_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires self.same_ptrs(m1) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len() && m1.nodes[i].ptr == self.nodes[i].ptr
    {}

    pub(module) lemma mparent_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, p: int)
        requires self.same_ptrs(m1)
        ensures m1.mparent(p) == self.mparent(p)
    {}

    @opaque
    pub(module) spec fn same_pars(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        return m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].par == self.nodes[i].par
        };
    }

    @opaque
    pub(module) spec fn same_shape(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        return m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch
        };
    }

    pub(module) lemma same_shape_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires self.same_shape(m1) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par
        ensures m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch
    {}

    pub(module) lemma same_shape_in(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch
        }
        ensures self.same_shape(m1)
    {}

    pub(module) lemma same_shape_ptrs_pars(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.same_shape(m1)
        ensures self.same_ptrs(m1) && self.same_ptrs_hs(m1) && self.same_pars(m1)
    {}

    @opaque
    pub(module) spec fn same_layout(self: &Model<E, K, V>, m1: &Model<E, K, V>) bool {
        return m1.nodes.len() == self.nodes.len() && forall i in 0..self.nodes.len() {
            m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        };
    }

    pub(module) lemma same_layout_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires self.same_layout(m1) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h && m1.nodes[i].len == self.nodes[i].len
        ensures m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par && m1.nodes[i].pidx == self.nodes[i].pidx
        ensures m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
    {}

    pub(module) lemma same_layout_shape(self: &Model<E, K, V>, m1: &Model<E, K, V>)
        requires self.same_layout(m1)
        ensures self.same_shape(m1) && self.same_ptrs(m1) && self.same_ptrs_hs(m1) && self.same_pars(m1)
    {}

    pub(module) lemma same_layout_filled(self: &Model<E, K, V>, m1: &Model<E, K, V>, z: int)
        requires self.same_layout(m1) && self.filled(z)
        ensures m1.filled(z)
    {}

    pub(module) lemma same_layout_refl(self: &Model<E, K, V>)
        ensures self.same_layout(self)
    {}

    pub(module) lemma same_layout_trans(self: &Model<E, K, V>, m1: &Model<E, K, V>, m2: &Model<E, K, V>)
        requires self.same_layout(m1) && m1.same_layout(m2)
        ensures self.same_layout(m2)
    {}

    pub(module) spec fn off_after(self: &Model<E, K, V>, g: int, p: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.nodes[i].off > p || self.nodes[i].off == p && !self.anc(i, g, self.nodes[i].h) {
            self.nodes[i].off + 1
        } else {
            self.nodes[i].off
        };
    }

    pub(module) spec fn size_after(self: &Model<E, K, V>, g: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.anc(i, g, self.nodes[i].h) {
            self.nodes[i].sz + 1
        } else {
            self.nodes[i].sz
        };
    }

    pub(module) spec fn off_del(self: &Model<E, K, V>, p: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.nodes[i].off > p {
            self.nodes[i].off - 1
        } else {
            self.nodes[i].off
        };
    }

    pub(module) spec fn size_del(self: &Model<E, K, V>, g: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.anc(i, g, self.nodes[i].h) {
            self.nodes[i].sz - 1
        } else {
            self.nodes[i].sz
        };
    }

    pub(module) spec fn pidx_after(self: &Model<E, K, V>, p: int, e: int, c: int, s: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.nodes[i].par == p && self.nodes[i].pidx > e {
            self.nodes[i].pidx + 1
        } else if self.nodes[i].par == c && self.nodes[i].pidx > s {
            self.nodes[i].pidx - (s + 1)
        } else {
            self.nodes[i].pidx
        };
    }

    pub(module) lemma pidx_same(self: &Model<E, K, V>, p: int, e: int, c: int, s: int, i: int)
        requires 0 <= i && i < self.nodes.len() && (self.nodes[i].par != p || self.nodes[i].pidx <= e) && (self.nodes[i].par != c || self.nodes[i].pidx <= s)
        ensures self.pidx_after(p, e, c, s, i) == self.nodes[i].pidx
    {}

    pub(module) lemma pidx_more(self: &Model<E, K, V>, p: int, e: int, c: int, s: int, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].par == p && self.nodes[i].pidx > e
        ensures self.pidx_after(p, e, c, s, i) == self.nodes[i].pidx + 1
    {}

    pub(module) lemma pidx_moved(self: &Model<E, K, V>, p: int, e: int, c: int, s: int, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].par == c && self.nodes[i].pidx > s && c != p
        ensures self.pidx_after(p, e, c, s, i) == self.nodes[i].pidx - (s + 1)
    {}

    pub(module) spec fn par_after(self: &Model<E, K, V>, c: int, s: int, n: int, i: int) int
        requires 0 <= i && i < self.nodes.len()
    {
        return if self.nodes[i].par == c && self.nodes[i].pidx > s {
            n
        } else {
            self.nodes[i].par
        };
    }

    pub(module) lemma par_same(self: &Model<E, K, V>, c: int, s: int, n: int, i: int)
        requires 0 <= i && i < self.nodes.len() && (self.nodes[i].par != c || self.nodes[i].pidx <= s)
        ensures self.par_after(c, s, n, i) == self.nodes[i].par
    {}

    pub(module) lemma par_moved(self: &Model<E, K, V>, c: int, s: int, n: int, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].par == c && self.nodes[i].pidx > s
        ensures self.par_after(c, s, n, i) == n
    {}

    @opaque
    pub(module) spec fn filled(self: &Model<E, K, V>, z: int) bool {
        return forall i in 0..self.nodes.len() { i == z || self.nodes[i].len >= 1 };
    }

    pub(module) lemma fill_of_n(self: &Model<E, K, V>, z: int, n: int)
        requires self.nodes.len() == n && forall i in 0..n { i == z || self.nodes[i].len >= 1 }
        ensures self.filled(z)
    {}

    pub(module) lemma fill_of(self: &Model<E, K, V>, z: int)
        requires forall i in 0..self.nodes.len() { i == z || self.nodes[i].len >= 1 }
        ensures self.filled(z)
    {}

    pub(module) lemma fill_at(self: &Model<E, K, V>, z: int, i: int)
        requires self.filled(z) && 0 <= i && i < self.nodes.len() && i != z
        ensures self.nodes[i].len >= 1
    {}

    pub(module) lemma fill_wide(self: &Model<E, K, V>, z: int)
        requires self.filled(-1)
        ensures self.filled(z)
    {}

    pub(module) lemma fill_singleton(self: &Model<E, K, V>)
        requires self.nodes.len() == 1 && self.nodes[0].len == 1
        ensures self.filled(-1)
    {}

    pub(module) lemma fill_close(self: &Model<E, K, V>, z: int, x: int)
        requires self.filled(z) && (z == -1 || z == x && 0 <= x && x < self.nodes.len() && self.nodes[x].len >= 1)
        ensures self.filled(-1)
    {}

    pub(module) lemma fill_to_zero(self: &Model<E, K, V>, z: int)
        requires self.filled(z) && (z == -1 || z == 0)
        ensures self.filled(0)
    {}

    pub(module) lemma fill_but2(self: &Model<E, K, V>, z: int, m1: &Model<E, K, V>, a: int, b: int)
        requires self.filled(z) && (z == -1 || z == a || z == b) && self.same_but2_lc(m1, a, b)
        requires 0 <= a && a < self.nodes.len() && 0 <= b && b < self.nodes.len()
        requires m1.nodes[a].len >= 1 && m1.nodes[b].len >= 1
        ensures m1.filled(-1)
    {
        let n = self.nodes.len();
        self.same_but2_lc_at(m1, a, b, a);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall q in 0..i { m1.nodes[q].len >= 1 }
            decreases n - i
        {
            self.same_but2_lc_at(m1, a, b, i);
            if i != a && i != b {
                self.fill_at(z, i);
            }
            i += 1;
        }
        m1.fill_of_n(-1, n);
    }

    pub(module) spec fn path_at(self: &Model<E, K, V>, t: Seq<int>, k: int) bool {
        if k < 0 || k >= t.len() || t[k] < 0 || t[k] >= self.nodes.len() {
            return false;
        }
        return self.nodes[t[k]].len == CAPACITY as int && self.nodes[t[k]].h == k && (k == 0 || 0 <= t[k - 1] && t[k - 1] < self.nodes.len() && t[k] == self.nodes[t[k - 1]].par);
    }

    pub(module) lemma path_ext(self: &Model<E, K, V>, o: Seq<int>, d: int, pn: int)
        requires 0 <= d && o.len() == d + 1 && 0 <= o[d] && o[d] < self.nodes.len() && pn == self.nodes[o[d]].par
        requires 0 <= pn && pn < self.nodes.len() && self.nodes[pn].len == CAPACITY as int && self.nodes[pn].h == d + 1
        requires forall k in 0..d + 1 { self.path_at(o, k) }
        ensures o.push(pn).len() == d + 2 && o.push(pn)[d + 1] == pn && o.push(pn)[0] == o[0]
        ensures forall k in 0..d + 2 { self.path_at(o.push(pn), k) }
    {
        let t = o.push(pn);
        let mut k: int = 0;
        while k < d + 1
            invariant 0 <= k && k <= d + 1 && forall j in 0..k { self.path_at(t, j) }
            decreases d + 1 - k
        {
            assert self.path_at(o, k) by {};
            assert t[k] == o[k] && (k == 0 || t[k - 1] == o[k - 1]) by {};
            assert self.path_at(t, k) by {};
            k = k + 1;
        }
        assert self.path_at(t, d + 1) by {};
    }

    @opaque
    pub(module) spec fn spares_ok(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int) bool {
        return 0 <= k && forall j in k..s.len() as int { forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] } } && forall a in k..s.len() as int {
            forall b in k..a { s[b] != s[a] }
        };
    }

    pub(module) lemma spares_distinct(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>)
        requires self.spares_ok(s, 0)
        ensures forall a in 0..s.len() as int { forall b in 0..a { s[b] != s[a] } }
    {}

    pub(module) lemma apart_arr(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires s.len() == k + 1 && forall j in 0..k + 1 {
            forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] }
        }
        requires forall a in 0..k + 1 { forall b in 0..a { s[b] != s[a] } }
        ensures self.spares_ok(s, 0)
    {
        self.apart_in(s, 0);
    }

    pub(module) lemma apart_in(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires 0 <= k && forall j in k..s.len() as int {
            forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] }
        }
        requires forall a in k..s.len() as int { forall b in k..a { s[b] != s[a] } }
        ensures self.spares_ok(s, k)
    {}

    pub(module) lemma apart_out(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires self.spares_ok(s, k)
        ensures 0 <= k && forall j in k..s.len() as int {
            forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] }
        }
        ensures forall a in k..s.len() as int { forall b in k..a { s[b] != s[a] } }
    {}

    pub(module) lemma spare_get(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int, j: int)
        requires self.spares_ok(s, k) && k <= j && j < s.len()
        ensures forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] } && (j == k || s[k] != s[j])
    {
        self.apart_out(s, k);
    }

    pub(module) lemma spare_rest(self: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires self.spares_ok(s, k)
        ensures forall j in k + 1..s.len() as int { s[j] != s[k] }
    {
        self.apart_out(s, k);
    }

    pub(module) lemma apart_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires self.spares_ok(s, k) && self.same_ptrs(m1)
        ensures m1.spares_ok(s, k)
    {
        self.apart_out(s, k);
        let n = s.len() as int;
        let mut j: int = k;
        while j < n
            invariant k <= j && (j <= n || n < k) && forall q in k..j {
                forall x in 0..m1.nodes.len() { m1.nodes[x].ptr != s[q] }
            }
            decreases n - j
        {
            let mut x: int = 0;
            while x < m1.nodes.len()
                invariant 0 <= x && x <= m1.nodes.len() && forall y in 0..x { m1.nodes[y].ptr != s[j] }
                decreases m1.nodes.len() - x
            {
                self.same_ptrs_at(m1, x);
                x += 1;
            }
            j += 1;
        }
        m1.apart_in(s, k);
    }

    pub(module) lemma apart_push_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, s: Seq<*mut Leaf<K, V>>, k: int)
        requires self.spares_ok(s, k) && k < s.len() && m1.nodes.len() == self.nodes.len() + 1
        requires m1.nodes[self.nodes.len()].ptr == s[k] && forall x in 0..self.nodes.len() {
            m1.nodes[x].ptr == self.nodes[x].ptr
        }
        ensures m1.spares_ok(s, k + 1)
    {
        self.apart_out(s, k);
        let n = s.len() as int;
        let mut j: int = k + 1;
        while j < n
            invariant k + 1 <= j && j <= n && forall q in k + 1..j {
                forall x in 0..m1.nodes.len() { m1.nodes[x].ptr != s[q] }
            }
            decreases n - j
        {
            assert forall x in 0..self.nodes.len() { self.nodes[x].ptr != s[j] } && s[k] != s[j] by {};
            assert forall x in 0..m1.nodes.len() { m1.nodes[x].ptr != s[j] } by {};
            j = j + 1;
        }
        m1.apart_in(s, k + 1);
    }

    pub(module) spec fn model_ok(self: &Model<E, K, V>, i: int) bool
        requires 0 <= i && i < self.nodes.len()
    {
        let h = self.nodes[i].h;
        let l = self.nodes[i].len;
        let range = 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len();
        return h >= 0 && h <= self.nodes[0].h && 0 <= l && l <= CAPACITY as int && self.nodes[i].keys.len() == l && self.up_ok(
            i,
        ) && range && (h != 0 || self.leaf_ok(i)) && (h == 0 || self.inner_ok(i));
    }

    pub(module) spec fn over_ok(self: &Model<E, K, V>, i: int) bool
        requires 0 <= i && i < self.nodes.len()
    {
        let h = self.nodes[i].h;
        let l = self.nodes[i].len;
        let range = 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len();
        return h >= 0 && h <= self.nodes[0].h && 0 <= l && l <= CAPACITY as int + 1 && self.nodes[i].keys.len() == l && self.up_ok(
            i,
        ) && range && (h != 0 || self.leaf_ok(i)) && (h == 0 || self.inner_ok(i));
    }

    pub(module) spec fn inner_ok(self: &Model<E, K, V>, i: int) bool {
        return 0 <= i && i < self.nodes.len() && self.inner_lens(i) && forall e in 0..self.nodes[i].len + 1 {
            self.child_ok(i, e)
        };
    }

    pub(module) spec fn inner_lens(self: &Model<E, K, V>, i: int) bool
        requires 0 <= i && i < self.nodes.len()
    {
        let l = self.nodes[i].len;
        return 0 <= l && self.nodes[i].keys.len() == l && self.nodes[i].ch.len() == l + 1 && self.nodes[i].edge.len() == l + 1;
    }

    pub(module) spec fn up_ok(self: &Model<E, K, V>, i: int) bool
        requires 0 <= i && i < self.nodes.len()
    {
        let q = self.nodes[i].par;
        return if i == 0 {
            q == -1
        } else {
            0 <= q && q < self.nodes.len() && 0 <= self.nodes[i].pidx && self.nodes[i].pidx < self.nodes[q].ch.len() && self.nodes[q].ch[self.nodes[i].pidx] == i && self.nodes[q].h == self.nodes[i].h + 1
        };
    }

    pub(module) spec fn leaf_ok(self: &Model<E, K, V>, i: int) bool
        requires 0 <= i && i < self.nodes.len()
    {
        let o = self.nodes[i].off;
        return self.nodes[i].sz == self.nodes[i].len && self.nodes[i].keys.len() == self.nodes[i].len && 0 <= o && o + self.nodes[i].sz <= self.gk.len() && self.leaf_keys(
            i,
        );
    }

    pub(module) spec fn leaf_keys(self: &Model<E, K, V>, i: int) bool {
        return 0 <= i && i < self.nodes.len() && forall j in 0..self.nodes[i].len {
            0 <= self.nodes[i].off + j && self.nodes[i].off + j < self.gk.len() && j < self.nodes[i].keys.len() && self.gk[self.nodes[i].off + j] == self.nodes[i].keys[j]
        };
    }

    pub(module) spec fn child_ok(self: &Model<E, K, V>, i: int, e: int) bool
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
    {
        return self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e);
    }

    pub(module) spec fn child_link(self: &Model<E, K, V>, i: int, e: int) bool
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1
    {
        let c = self.nodes[i].ch[e];
        let b = self.nodes[i].edge[e];
        return 0 <= c && c < self.nodes.len() && self.nodes[c].h == self.nodes[i].h - 1 && self.nodes[c].par == i && self.nodes[c].pidx == e && node_at::<
            K,
            V
        >(b) == self.nodes[c].ptr && b != 0 && (b & 1) == 1 == (self.nodes[i].h == 1);
    }

    pub(module) spec fn child_range(self: &Model<E, K, V>, i: int, e: int) bool
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1
    {
        let c = self.nodes[i].ch[e];
        let o = self.nodes[i].off;
        return 0 <= c && c < self.nodes.len() && 0 <= self.nodes[c].sz && o <= self.nodes[c].off && self.nodes[c].off + self.nodes[c].sz <= o + self.nodes[i].sz && (e > 0 || self.nodes[c].off == o) && (e < self.nodes[i].len || self.nodes[c].off + self.nodes[c].sz == o + self.nodes[i].sz);
    }

    pub(module) spec fn child_step(self: &Model<E, K, V>, i: int, e: int) bool
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
    {
        return e >= self.nodes[i].len || self.child_next(i, e);
    }

    pub(module) spec fn child_next(self: &Model<E, K, V>, i: int, e: int) bool
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
    {
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        if c < 0 || c >= self.nodes.len() {
            return false;
        }
        let s = self.nodes[c].off + self.nodes[c].sz;
        return 0 <= d && d < self.nodes.len() && self.nodes[d].off == s + 1 && 0 <= s && s < self.nodes[i].off + self.nodes[i].sz && s < self.gk.len() && self.gk[s] == self.nodes[i].keys[e];
    }

    @opaque
    pub(module) spec fn model_wf(self: &Model<E, K, V>) bool {
        return forall i in 0..self.nodes.len() { trigger(self.model_ok(i)) };
    }

    pub(module) spec fn wf_over(self: &Model<E, K, V>, c: int) bool {
        return 0 <= c && c < self.nodes.len() && self.over_ok(c) && forall i in 0..self.nodes.len() {
            i == c || trigger(self.model_ok(i))
        };
    }

    pub(module) lemma wf_over_intro(self: &Model<E, K, V>, c: int)
        requires 0 <= c && c < self.nodes.len() && self.over_ok(c)
        requires forall i in 0..self.nodes.len() { i == c || trigger(self.model_ok(i)) }
        ensures self.wf_over(c)
    {}

    pub(module) lemma wf_to_over(self: &Model<E, K, V>, c: int)
        requires self.model_wf() && 0 <= c && c < self.nodes.len()
        ensures self.wf_over(c)
    {
        self.wf_at(c);
        self.model_over(c);
        assert forall i in 0..self.nodes.len() { i == c || trigger(self.model_ok(i)) } by {};
        self.wf_over_intro(c);
    }

    pub(module) lemma over_wf(self: &Model<E, K, V>, c: int)
        requires self.wf_over(c) && self.nodes[c].len <= CAPACITY as int
        ensures self.model_wf()
    {
        assert self.over_ok(c) by {};
        assert self.model_ok(c) by {};
        assert forall i in 0..self.nodes.len() { trigger(self.model_ok(i)) } by {};
    }

    pub(module) lemma wf_at(self: &Model<E, K, V>, i: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len()
        ensures self.model_ok(i)
    {}

    pub(module) lemma leaf_intro(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len()
        requires self.nodes[i].sz == self.nodes[i].len && self.nodes[i].keys.len() == self.nodes[i].len && 0 <= self.nodes[i].off && self.nodes[i].off + self.nodes[i].sz <= self.gk.len()
        requires forall j in 0..self.nodes[i].len { self.gk[self.nodes[i].off + j] == self.nodes[i].keys[j] }
        ensures self.leaf_ok(i)
    {}

    pub(module) lemma next_at(self: &Model<E, K, V>, i: int, e: int, c: int, d: int, s: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        requires self.nodes[i].ch[e] == c && self.nodes[i].ch[e + 1] == d && 0 <= c && c < self.nodes.len() && 0 <= d && d < self.nodes.len()
        requires self.nodes[c].off + self.nodes[c].sz == s && self.nodes[d].off == s + 1 && 0 <= s && s < self.nodes[i].off + self.nodes[i].sz
        requires s < self.gk.len() && self.gk[s] == self.nodes[i].keys[e]
        ensures self.child_next(i, e)
    {}

    pub(module) lemma parent_at(self: &Model<E, K, V>, i: int, q: int, e: int)
        requires 0 < i && i < self.nodes.len() && self.nodes[i].par == q && self.nodes[i].pidx == e
        requires 0 <= q && q < self.nodes.len() && 0 <= e && e < self.nodes[q].ch.len() && self.nodes[q].ch[e] == i && self.nodes[q].h == self.nodes[i].h + 1
        ensures self.up_ok(i)
    {}

    pub(module) lemma up_intro(self: &Model<E, K, V>, i: int)
        requires 0 < i && i < self.nodes.len() && 0 <= self.nodes[i].par && self.nodes[i].par < self.nodes.len()
        requires 0 <= self.nodes[i].pidx && self.nodes[i].pidx < self.nodes[self.nodes[i].par].ch.len() && self.nodes[self.nodes[i].par].ch[self.nodes[i].pidx] == i
        requires self.nodes[self.nodes[i].par].h == self.nodes[i].h + 1
        ensures self.up_ok(i)
    {}

    pub(module) lemma up_from(self: &Model<E, K, V>, c: int, i: int)
        requires self.wf_over(c) && 0 <= i && i < self.nodes.len()
        ensures self.up_ok(i)
    {
        if i == c {
            assert self.over_ok(c) by {};
        } else {
            assert self.model_ok(i) by {};
        }
    }

    pub(module) lemma over_kid(self: &Model<E, K, V>, c: int, i: int)
        requires self.wf_over(c) && 0 <= i && i < self.nodes.len() && 0 <= c && c < self.nodes.len() && self.nodes[i].par == c && self.nodes[c].h > 0
        ensures 0 <= self.nodes[i].pidx && self.nodes[i].pidx < self.nodes[c].len + 1
    {
        self.up_from(c, i);
        assert self.over_ok(c) by {};
        assert self.inner_ok(c) by {};
        assert self.inner_lens(c) by {};
    }

    pub(module) lemma no_leaf_kid(self: &Model<E, K, V>, c: int, i: int)
        requires self.wf_over(c) && 0 <= i && i < self.nodes.len() && 0 <= c && c < self.nodes.len() && self.nodes[c].h == 0
        ensures self.nodes[i].par != c
    {
        self.up_from(c, i);
        if i == c {
            assert self.over_ok(c) by {};
        } else {
            assert self.model_ok(i) by {};
        }
    }

    pub(module) lemma root_up(self: &Model<E, K, V>)
        requires 0 < self.nodes.len() && self.nodes[0].par == -1
        ensures self.up_ok(0)
    {}

    pub(module) lemma up_of(self: &Model<E, K, V>, i: int)
        requires 0 < i && i < self.nodes.len() && self.up_ok(i)
        ensures 0 <= self.nodes[i].par && self.nodes[i].par < self.nodes.len() && 0 <= self.nodes[i].pidx && self.nodes[i].pidx < self.nodes[self.nodes[i].par].ch.len()
        ensures self.nodes[self.nodes[i].par].ch[self.nodes[i].pidx] == i && self.nodes[self.nodes[i].par].h == self.nodes[i].h + 1
    {}

    pub(module) lemma inner_one(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].len == 0
        requires self.nodes[i].keys.len() == 0 && self.nodes[i].ch.len() == 1 && self.nodes[i].edge.len() == 1 && self.child_ok(
            i,
            0,
        )
        ensures self.inner_ok(i)
    {
        assert forall e in 0..self.nodes[i].len + 1 { self.child_ok(i, e) } by {};
        self.inner_intro(i);
    }

    pub(module) lemma inner_intro(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= self.nodes[i].len
        requires self.nodes[i].keys.len() == self.nodes[i].len && self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1
        requires forall e in 0..self.nodes[i].len + 1 { self.child_ok(i, e) }
        ensures self.inner_ok(i)
    {}

    pub(module) lemma over_intro_leaf(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && 0 <= self.nodes[0].h
        requires 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.up_ok(
            i,
        )
        requires 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len() && self.leaf_ok(
            i,
        )
        ensures self.over_ok(i)
    {}

    pub(module) lemma model_over(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i)
        ensures self.over_ok(i)
    {}

    pub(module) lemma model_intro_leaf(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && 0 <= self.nodes[0].h
        requires 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int && self.nodes[i].keys.len() == self.nodes[i].len && self.up_ok(
            i,
        )
        requires 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len() && self.leaf_ok(
            i,
        )
        ensures self.model_ok(i)
    {}

    pub(module) lemma model_intro_inner(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && self.nodes[i].h <= self.nodes[0].h
        requires 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int && self.nodes[i].keys.len() == self.nodes[i].len && self.up_ok(
            i,
        )
        requires 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len() && self.inner_ok(
            i,
        )
        ensures self.model_ok(i)
    {}

    pub(module) lemma up_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.up_ok(i) && self.same_shape(m1)
        ensures m1.up_ok(i)
    {
        self.same_shape_at(m1, i);
        if i != 0 {
            self.same_shape_at(m1, self.nodes[i].par);
        }
    }

    pub(module) lemma leaf_facts(self: &Model<E, K, V>, g: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0
        ensures self.nodes[g].sz == self.nodes[g].len && self.nodes[g].keys.len() == self.nodes[g].len && self.nodes[g].len <= CAPACITY as int
        ensures self.nodes[g].off >= 0 && self.nodes[g].off + self.nodes[g].sz <= self.gk.len()
    {
        self.wf_at(g);
        self.leaf_of(g);
    }

    pub(module) lemma leaf_of(self: &Model<E, K, V>, g: int)
        requires 0 <= g && g < self.nodes.len() && self.model_ok(g) && self.nodes[g].h == 0
        ensures self.leaf_ok(g) && self.nodes[g].sz == self.nodes[g].len && self.nodes[g].keys.len() == self.nodes[g].len
    {}

    pub(module) lemma over_leaf_of(self: &Model<E, K, V>, g: int)
        requires 0 <= g && g < self.nodes.len() && self.over_ok(g) && self.nodes[g].h == 0
        ensures self.leaf_ok(g) && self.nodes[g].sz == self.nodes[g].len && self.nodes[g].keys.len() == self.nodes[g].len
        ensures 0 <= self.nodes[g].off && self.nodes[g].off + self.nodes[g].sz <= self.gk.len() && self.up_ok(g) && self.nodes[g].h <= self.nodes[0].h
        ensures forall j in 0..self.nodes[g].len { self.gk[self.nodes[g].off + j] == self.nodes[g].keys[j] }
    {
        assert self.leaf_ok(g) by {};
        assert self.leaf_keys(g) by {};
    }

    pub(module) lemma over_inner_of(self: &Model<E, K, V>, g: int)
        requires 0 <= g && g < self.nodes.len() && self.over_ok(g) && self.nodes[g].h > 0
        ensures self.inner_ok(g) && self.nodes[g].keys.len() == self.nodes[g].len && 0 <= self.nodes[g].len && self.nodes[g].len <= CAPACITY as int + 1
        ensures 0 <= self.nodes[g].off && 0 <= self.nodes[g].sz && self.nodes[g].off + self.nodes[g].sz <= self.gk.len() && self.up_ok(
            g,
        ) && self.nodes[g].h <= self.nodes[0].h
    {}

    pub(module) lemma over_range(self: &Model<E, K, V>, g: int)
        requires 0 <= g && g < self.nodes.len() && self.over_ok(g)
        ensures 0 <= self.nodes[g].off && 0 <= self.nodes[g].sz && self.nodes[g].off + self.nodes[g].sz <= self.gk.len() && self.up_ok(
            g,
        )
        ensures 0 <= self.nodes[g].h && self.nodes[g].h <= self.nodes[0].h && 0 <= self.nodes[g].len && self.nodes[g].len <= CAPACITY as int + 1
        ensures self.nodes[g].keys.len() == self.nodes[g].len
    {}

    pub(module) lemma over_key(self: &Model<E, K, V>, g: int, j: int)
        requires 0 <= g && g < self.nodes.len() && self.over_ok(g) && self.nodes[g].h == 0 && 0 <= j && j < self.nodes[g].len
        ensures self.gk[self.nodes[g].off + j] == self.nodes[g].keys[j]
    {
        self.over_leaf_of(g);
        key_at::<E>(self.gk, self.nodes[g].off, self.nodes[g].len, self.nodes[g].keys, j);
    }

    pub(module) lemma over_intro_inner(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && self.nodes[i].h <= self.nodes[0].h
        requires 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.up_ok(
            i,
        )
        requires 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len() && self.inner_ok(
            i,
        )
        ensures self.over_ok(i)
    {}

    pub(module) lemma inner_at(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i) && self.nodes[i].h > 0
        ensures self.inner_ok(i)
    {}

    pub(module) lemma child_at(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        ensures self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        ensures self.child_ok(i, e)
    {}

    pub(module) lemma link_of(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        ensures self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        ensures 0 <= self.nodes[i].ch[e] && self.nodes[i].ch[e] < self.nodes.len() && self.nodes[self.nodes[i].ch[e]].h == self.nodes[i].h - 1
        ensures self.nodes[self.nodes[i].ch[e]].par == i && self.nodes[self.nodes[i].ch[e]].pidx == e && node_at::<K, V>(
            self.nodes[i].edge[e],
        ) == self.nodes[self.nodes[i].ch[e]].ptr
        ensures self.nodes[i].edge[e] != 0 && (self.nodes[i].edge[e] & 1) == 1 == (self.nodes[i].h == 1)
    {
        self.child_at(i, e);
        assert self.child_link(i, e) by {};
    }

    pub(module) lemma range_of(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        ensures 0 <= self.nodes[self.nodes[i].ch[e]].sz && self.nodes[i].off <= self.nodes[self.nodes[i].ch[e]].off
        ensures self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz <= self.nodes[i].off + self.nodes[i].sz
        ensures e > 0 || self.nodes[self.nodes[i].ch[e]].off == self.nodes[i].off
        ensures e < self.nodes[i].len || self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz == self.nodes[i].off + self.nodes[i].sz
    {
        self.child_at(i, e);
        assert self.child_range(i, e) by {};
    }

    pub(module) lemma range_at(self: &Model<E, K, V>, i: int, e: int, x: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].ch[e] == x
        ensures 0 <= self.nodes[x].sz && self.nodes[i].off <= self.nodes[x].off && self.nodes[x].off + self.nodes[x].sz <= self.nodes[i].off + self.nodes[i].sz
        ensures e > 0 || self.nodes[x].off == self.nodes[i].off
        ensures e < self.nodes[i].len || self.nodes[x].off + self.nodes[x].sz == self.nodes[i].off + self.nodes[i].sz
    {
        self.range_of(i, e);
    }

    pub(module) lemma next_of(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= e && e < self.nodes[i].len
        ensures 0 <= self.nodes[i].ch[e + 1] && self.nodes[i].ch[e + 1] < self.nodes.len()
        ensures self.nodes[self.nodes[i].ch[e + 1]].off == self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + 1
        ensures 0 <= self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz && self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz < self.nodes[i].off + self.nodes[i].sz
        ensures self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz < self.gk.len()
        ensures self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz] == self.nodes[i].keys[e]
    {
        self.child_at(i, e);
        assert self.child_step(i, e) by {};
        assert self.child_next(i, e) by {};
    }

    pub(module) lemma link_intro(self: &Model<E, K, V>, i: int, e: int, x: int, b: usize)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1
        requires self.nodes[i].ch[e] == x && self.nodes[i].edge[e] == b && 0 <= x && x < self.nodes.len() && self.nodes[x].h == self.nodes[i].h - 1
        requires self.nodes[x].par == i && self.nodes[x].pidx == e && node_at::<K, V>(b) == self.nodes[x].ptr && b != 0 && (b & 1) == 1 == (self.nodes[i].h == 1)
        ensures self.child_link(i, e)
    {}

    pub(module) lemma range_intro(self: &Model<E, K, V>, i: int, e: int, x: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len && self.nodes[i].ch.len() == self.nodes[i].len + 1
        requires self.nodes[i].ch[e] == x && 0 <= x && x < self.nodes.len() && 0 <= self.nodes[x].sz && self.nodes[i].off <= self.nodes[x].off
        requires self.nodes[x].off + self.nodes[x].sz <= self.nodes[i].off + self.nodes[i].sz && (e > 0 || self.nodes[x].off == self.nodes[i].off)
        requires e < self.nodes[i].len || self.nodes[x].off + self.nodes[x].sz == self.nodes[i].off + self.nodes[i].sz
        ensures self.child_range(i, e)
    {}

    pub(module) lemma range_vals(
        self: &Model<E, K, V>,
        i: int,
        e: int,
        x: int,
        o: int,
        sz: int,
        xo: int,
        xs: int,
        l: int,
    )
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].len == l && 0 <= e && e <= l && self.nodes[i].ch.len() == l + 1
        requires self.nodes[i].ch[e] == x && 0 <= x && x < self.nodes.len()
        requires self.nodes[i].off == o && self.nodes[i].sz == sz && self.nodes[x].off == xo && self.nodes[x].sz == xs
        requires 0 <= xs && o <= xo && xo + xs <= o + sz && (e > 0 || xo == o) && (e < l || xo + xs == o + sz)
        ensures self.child_range(i, e)
    {
        self.range_intro(i, e, x);
    }

    pub(module) lemma step_vals(self: &Model<E, K, V>, i: int, e: int, x: int, d: int, t: int, k: E)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        requires self.nodes[i].ch[e] == x && self.nodes[i].ch[e + 1] == d && 0 <= x && x < self.nodes.len() && 0 <= d && d < self.nodes.len()
        requires self.nodes[i].off + self.nodes[i].sz == t && self.nodes[i].keys[e] == k
        requires self.nodes[d].off == self.nodes[x].off + self.nodes[x].sz + 1 && 0 <= self.nodes[x].off + self.nodes[x].sz && self.nodes[x].off + self.nodes[x].sz < t
        requires self.nodes[x].off + self.nodes[x].sz < self.gk.len() && self.gk[self.nodes[x].off + self.nodes[x].sz] == k
        ensures self.child_step(i, e)
    {
        self.step_intro(i, e, x, d);
    }

    pub(module) lemma step_intro(self: &Model<E, K, V>, i: int, e: int, x: int, d: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        requires e >= self.nodes[i].len || self.nodes[i].ch[e] == x && self.nodes[i].ch[e + 1] == d && 0 <= x && x < self.nodes.len() && 0 <= d && d < self.nodes.len()
        requires e >= self.nodes[i].len || self.nodes[d].off == self.nodes[x].off + self.nodes[x].sz + 1 && 0 <= self.nodes[x].off + self.nodes[x].sz
        requires e >= self.nodes[i].len || self.nodes[x].off + self.nodes[x].sz < self.nodes[i].off + self.nodes[i].sz && self.nodes[x].off + self.nodes[x].sz < self.gk.len()
        requires e >= self.nodes[i].len || self.gk[self.nodes[x].off + self.nodes[x].sz] == self.nodes[i].keys[e]
        ensures self.child_step(i, e)
    {
        if e < self.nodes[i].len {
            assert self.child_next(i, e) by {};
        }
    }

    pub(module) lemma child_intro(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        requires self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e)
        ensures self.child_ok(i, e)
    {}

    pub(module) lemma edge_ends(self: &Model<E, K, V>, i: int, j: int, k: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= j && j <= k && k <= self.nodes[i].len
        ensures self.nodes[i].ch.len() == self.nodes[i].len + 1
        ensures self.nodes[self.nodes[i].ch[j]].off + self.nodes[self.nodes[i].ch[j]].sz <= self.nodes[self.nodes[i].ch[k]].off + self.nodes[self.nodes[i].ch[k]].sz
        decreases k
    {
        self.link_of(i, j);
        if k > j {
            self.edge_ends(i, j, k - 1);
            self.next_of(i, k - 1);
            self.range_of(i, k);
        }
    }

    pub(module) lemma mid_after(self: &Model<E, K, V>, c: int, s: int, j: int)
        requires 0 <= c && c < self.nodes.len() && self.inner_ok(c) && self.nodes[c].h != 0 && 0 <= j && j <= s && s <= self.nodes[c].len
        ensures self.nodes[c].ch.len() == self.nodes[c].len + 1
        ensures self.nodes[self.nodes[c].ch[j]].off + self.nodes[self.nodes[c].ch[j]].sz <= self.split_mid(c, s)
        ensures j < s || self.nodes[self.nodes[c].ch[j]].off + self.nodes[self.nodes[c].ch[j]].sz == self.split_mid(
            c,
            s,
        )
    {
        self.edge_ends(c, j, s);
        self.link_of(c, s);
        self.mid_inner(c, s);
    }

    pub(module) lemma mid_before(self: &Model<E, K, V>, c: int, s: int, k: int)
        requires 0 <= c && c < self.nodes.len() && self.inner_ok(c) && self.nodes[c].h != 0 && 0 <= s && s < k && k <= self.nodes[c].len
        ensures self.nodes[c].ch.len() == self.nodes[c].len + 1 && self.split_mid(c, s) + 1 <= self.nodes[self.nodes[c].ch[k]].off
        ensures k > s + 1 || self.nodes[self.nodes[c].ch[k]].off == self.split_mid(c, s) + 1
    {
        self.edge_starts(c, s + 1, k);
        self.link_of(c, s);
        self.next_of(c, s);
        self.mid_inner(c, s);
    }

    pub(module) lemma edge_starts(self: &Model<E, K, V>, i: int, j: int, k: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= j && j <= k && k <= self.nodes[i].len
        ensures self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[self.nodes[i].ch[j]].off <= self.nodes[self.nodes[i].ch[k]].off
        decreases k
    {
        self.link_of(i, j);
        if k > j {
            self.edge_starts(i, j, k - 1);
            self.next_of(i, k - 1);
            self.range_of(i, k - 1);
        }
    }

    pub(module) lemma root_anc(self: &Model<E, K, V>, g: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len()
        ensures self.anc(0, g, self.nodes[0].h - self.nodes[g].h)
        decreases self.nodes[0].h - self.nodes[g].h
    {
        self.wf_at(g);
        if g != 0 {
            let q = self.nodes[g].par;
            assert self.up_ok(g) by {};
            assert 0 <= q && q < self.nodes.len() && self.nodes[q].h == self.nodes[g].h + 1 by {};
            self.wf_at(q);
            assert self.nodes[q].h <= self.nodes[0].h by {};
            self.root_anc(q);
            self.anc_more(0, q, g, self.nodes[0].h - self.nodes[q].h);
        }
    }

    pub(module) lemma child_order(self: &Model<E, K, V>, i: int, e1: int, e2: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i)
        requires 0 <= e1 && e1 < e2 && e2 <= self.nodes[i].len
        ensures 0 <= self.nodes[i].ch[e1] && self.nodes[i].ch[e1] < self.nodes.len() && 0 <= self.nodes[i].ch[e2] && self.nodes[i].ch[e2] < self.nodes.len()
        ensures self.nodes[self.nodes[i].ch[e1]].off + self.nodes[self.nodes[i].ch[e1]].sz < self.nodes[self.nodes[i].ch[e2]].off
        decreases e2 - e1
    {
        self.child_at(i, e1);
        self.child_at(i, e2);
        assert self.child_link(i, e1) && self.child_link(i, e2) && self.child_step(i, e1) by {};
        assert self.child_next(i, e1) by {};
        let c1 = self.nodes[i].ch[e1];
        let c2 = self.nodes[i].ch[e1 + 1];
        assert 0 <= c2 && c2 < self.nodes.len() && self.nodes[c2].off == self.nodes[c1].off + self.nodes[c1].sz + 1 by {};
        if e2 > e1 + 1 {
            self.child_at(i, e1 + 1);
            assert self.child_range(i, e1 + 1) by {};
            assert 0 <= self.nodes[c2].sz by {};
            self.child_order(i, e1 + 1, e2);
        }
    }

    pub(module) lemma below_child(self: &Model<E, K, V>, i: int, g: int, d: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len() && 0 <= g && g < self.nodes.len()
        requires i != g && self.anc(i, g, d)
        ensures 0 <= self.chain_below(i, g, d) && self.chain_below(i, g, d) < self.nodes.len()
        ensures self.nodes[self.chain_below(i, g, d)].par == i
        ensures self.anc(self.chain_below(i, g, d), g, d - 1)
        decreases d
    {
        let q = self.nodes[g].par;
        assert d > 0 && self.anc(i, q, d - 1) by {};
        if q == i {
            assert self.chain_below(i, g, d) == g by {};
            assert self.anc(g, g, d - 1) by {};
        } else {
            if g == 0 {
                self.wf_at(0);
                assert self.up_ok(0) by {};
                assert q == -1 by {};
                assert !self.anc(i, q, d - 1) by {};
                assert false by {};
            }
            self.wf_at(g);
            assert self.up_ok(g) by {};
            assert 0 <= q && q < self.nodes.len() by {};
            self.below_child(i, q, d - 1);
            let c = self.chain_below(i, q, d - 1);
            assert self.chain_below(i, g, d) == c by {};
            assert d - 1 > 0 && self.anc(c, q, d - 2) by {};
            self.anc_more(c, q, g, d - 2);
        }
    }

    pub(module) lemma side(self: &Model<E, K, V>, i: int, g: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0
        ensures self.anc(i, g, self.nodes[i].h) || self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off || self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz
        decreases self.nodes[0].h - self.nodes[i].h
    {
        self.side_any(i, g);
        assert self.nodes[i].h - self.nodes[g].h == self.nodes[i].h by {};
    }

    pub(module) lemma side_any(self: &Model<E, K, V>, i: int, g: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len() && 0 <= g && g < self.nodes.len() && self.nodes[g].h <= self.nodes[i].h
        ensures self.anc(i, g, self.nodes[i].h - self.nodes[g].h) || self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off || self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz
        decreases self.nodes[0].h - self.nodes[i].h
    {
        self.wf_at(i);
        if i == 0 {
            self.root_anc(g);
            assert self.nodes[0].h == self.nodes[i].h by {};
            assert self.anc(i, g, self.nodes[i].h - self.nodes[g].h) by {};
            return;
        }
        let q = self.nodes[i].par;
        let ei = self.nodes[i].pidx;
        assert self.up_ok(i) by {};
        assert 0 <= q && q < self.nodes.len() && self.nodes[q].h == self.nodes[i].h + 1 && 0 <= ei && ei < self.nodes[q].ch.len() && self.nodes[q].ch[ei] == i by {};
        self.wf_at(q);
        self.side_any(q, g);
        self.inner_at(q);
        self.child_at(q, ei);
        assert self.child_range(q, ei) by {};
        assert self.nodes[q].off <= self.nodes[i].off && self.nodes[i].off + self.nodes[i].sz <= self.nodes[q].off + self.nodes[q].sz by {};
        if self.nodes[q].off + self.nodes[q].sz < self.nodes[g].off {
            assert self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off by {};
            assert self.anc(i, g, self.nodes[i].h - self.nodes[g].h) || self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off || self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
        } else if self.nodes[q].off > self.nodes[g].off + self.nodes[g].sz {
            assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
            assert self.anc(i, g, self.nodes[i].h - self.nodes[g].h) || self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off || self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
        } else if !self.anc(i, g, self.nodes[i].h - self.nodes[g].h) {
            assert self.anc(q, g, self.nodes[q].h - self.nodes[g].h) by {};
            assert q != g by {};
            self.below_child(q, g, self.nodes[q].h - self.nodes[g].h);
            let c = self.chain_below(q, g, self.nodes[q].h - self.nodes[g].h);
            self.wf_at(c);
            assert self.up_ok(c) by {};
            let ec = self.nodes[c].pidx;
            assert 0 <= ec && ec < self.nodes[q].ch.len() && self.nodes[q].ch[ec] == c && self.nodes[c].h == self.nodes[i].h by {};
            assert self.anc(c, g, self.nodes[c].h - self.nodes[g].h) by {};
            assert c != i by {};
            assert ec != ei by {};
            self.anc_range(c, g, self.nodes[c].h - self.nodes[g].h);
            if ei < ec {
                self.child_order(q, ei, ec);
                assert self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off by {};
            } else {
                self.child_order(q, ec, ei);
                assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
            }
        }
    }

    pub(module) lemma pos_left(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, x: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        requires 0 <= x && x < self.nodes.len() && x < m1.nodes.len()
        requires m1.nodes[x].off == self.off_after(g, self.nodes[g].off + idx, x) && m1.nodes[x].sz == self.size_after(
            g,
            x,
        )
        requires self.nodes[x].off + self.nodes[x].sz < self.nodes[g].off
        ensures m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz
    {
        self.wf_at(x);
        self.wf_at(g);
        if self.anc(x, g, self.nodes[x].h) {
            self.anc_range(x, g, self.nodes[x].h);
            assert false by {};
        }
        assert self.nodes[x].off < self.nodes[g].off + idx by {};
    }

    pub(module) lemma pos_right(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, x: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        requires 0 <= x && x < self.nodes.len() && x < m1.nodes.len()
        requires m1.nodes[x].off == self.off_after(g, self.nodes[g].off + idx, x) && m1.nodes[x].sz == self.size_after(
            g,
            x,
        )
        requires self.nodes[x].off > self.nodes[g].off + self.nodes[g].sz
        ensures m1.nodes[x].off == self.nodes[x].off + 1 && m1.nodes[x].sz == self.nodes[x].sz
    {
        self.wf_at(x);
        self.wf_at(g);
        if self.anc(x, g, self.nodes[x].h) {
            self.anc_range(x, g, self.nodes[x].h);
            assert false by {};
        }
        assert self.nodes[x].off > self.nodes[g].off + idx by {};
    }

    pub(module) lemma pos_anc(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, x: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        requires 0 <= x && x < self.nodes.len() && x < m1.nodes.len()
        requires m1.nodes[x].off == self.off_after(g, self.nodes[g].off + idx, x) && m1.nodes[x].sz == self.size_after(
            g,
            x,
        )
        requires self.anc(x, g, self.nodes[x].h)
        ensures m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz + 1
    {
        self.wf_at(x);
        self.wf_at(g);
        self.anc_range(x, g, self.nodes[x].h);
        assert self.nodes[x].off <= self.nodes[g].off + idx by {};
    }

    pub(module) lemma link_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.child_link(
            i,
            e,
        )
        requires self.same_shape(m1) && m1.nodes[i].len == self.nodes[i].len
        ensures m1.child_link(i, e)
    {
        self.same_shape_at(m1, i);
        self.same_shape_at(m1, self.nodes[i].ch[e]);
    }

    pub(module) lemma range_after(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        i: int,
        e: int,
        di: int,
        gi: int,
        dc: int,
        gc: int,
    )
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.child_range(i, e)
        requires m1.nodes.len() >= self.nodes.len() && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len
        requires m1.nodes[i].off == self.nodes[i].off + di && m1.nodes[i].sz == self.nodes[i].sz + gi
        requires m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off + dc && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz + gc
        requires di <= dc && dc + gc <= di + gi && gc >= 0 && (e > 0 || dc == di) && (e < self.nodes[i].len || dc + gc == di + gi)
        ensures m1.child_range(i, e)
    {}

    pub(module) lemma step_after(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        i: int,
        e: int,
        di: int,
        gi: int,
        dc: int,
        gc: int,
    )
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.child_range(
            i,
            e,
        ) && self.child_next(i, e)
        requires m1.nodes.len() >= self.nodes.len() && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        requires m1.nodes[i].off == self.nodes[i].off + di && m1.nodes[i].sz == self.nodes[i].sz + gi
        requires m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off + dc && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz + gc
        requires m1.nodes[self.nodes[i].ch[e + 1]].off == self.nodes[self.nodes[i].ch[e + 1]].off + dc + gc
        requires dc >= 0 && gc >= 0 && dc + gc <= di + gi && m1.gk.len() >= self.gk.len() + dc + gc
        requires m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + dc + gc] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        ensures m1.child_step(i, e)
    {
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        let s0 = self.nodes[c].off + self.nodes[c].sz;
        assert 0 <= c && c < self.nodes.len() by {};
        assert 0 <= d && d < self.nodes.len() && self.nodes[d].off == s0 + 1 && 0 <= s0 && s0 < self.nodes[i].off + self.nodes[i].sz && s0 < self.gk.len() && self.gk[s0] == self.nodes[i].keys[e] by {};
        assert m1.nodes[i].ch[e] == c && m1.nodes[i].ch[e + 1] == d by {};
        assert m1.nodes[d].off == m1.nodes[c].off + m1.nodes[c].sz + 1 by {};
        assert m1.nodes[c].off + m1.nodes[c].sz < m1.nodes[i].off + m1.nodes[i].sz by {};
        assert m1.gk[m1.nodes[c].off + m1.nodes[c].sz] == m1.nodes[i].keys[e] by {};
        assert m1.child_next(i, e) by {};
    }

    pub(module) spec fn ins_len(self: &Model<E, K, V>, g: int, i: int) int
        requires 0 <= g && g < self.nodes.len() && 0 <= i && i < self.nodes.len()
    {
        return if i == g {
            self.nodes[g].len + 1
        } else {
            self.nodes[i].len
        };
    }

    pub(module) spec fn ins_keys(self: &Model<E, K, V>, g: int, idx: int, key: E, i: int) Seq<E>
        requires 0 <= g && g < self.nodes.len() && 0 <= idx && idx <= self.nodes[g].keys.len()
        requires 0 <= i && i < self.nodes.len()
    {
        return if i == g {
            self.nodes[g].keys.take(idx).push(key).concat(self.nodes[g].keys.skip(idx))
        } else {
            self.nodes[i].keys
        };
    }

    pub(module) spec fn ins_entry(self: &Model<E, K, V>, g: int, idx: int, key: E, p: int, i: int) NodeModel<E, K, V>
        requires 0 <= g && g < self.nodes.len() && 0 <= idx && idx <= self.nodes[g].keys.len()
        requires 0 <= i && i < self.nodes.len()
    {
        let mut n = NodeModel::<E, K, V> {};
        n.ptr = self.nodes[i].ptr;
        n.h = self.nodes[i].h;
        n.len = self.ins_len(g, i);
        n.keys = self.ins_keys(g, idx, key, i);
        n.edge = self.nodes[i].edge;
        n.par = self.nodes[i].par;
        n.pidx = self.nodes[i].pidx;
        n.ch = self.nodes[i].ch;
        n.off = self.off_after(g, p, i);
        n.sz = self.size_after(g, i);
        return n;
    }

    @opaque
    pub(module) spec fn nodes_ins(self: &Model<E, K, V>, g: int, idx: int, key: E, p: int, k: int) Seq<
        NodeModel<E, K, V>
    >
        requires 0 <= g && g < self.nodes.len() && 0 <= idx && idx <= self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len()
        decreases k
    {
        return if k == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_ins(g, idx, key, p, k - 1).push(self.ins_entry(g, idx, key, p, k - 1))
        };
    }

    pub(module) lemma nodes_ins_len(self: &Model<E, K, V>, g: int, idx: int, key: E, p: int, k: int)
        requires 0 <= g && g < self.nodes.len() && 0 <= idx && idx <= self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len()
        ensures self.nodes_ins(g, idx, key, p, k).len() == k
        decreases k
    {
        if k > 0 {
            self.nodes_ins_len(g, idx, key, p, k - 1);
        }
    }

    pub(module) lemma nodes_ins_get(self: &Model<E, K, V>, g: int, idx: int, key: E, p: int, k: int, i: int)
        requires 0 <= g && g < self.nodes.len() && 0 <= idx && idx <= self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len() && 0 <= i && i < k
        ensures self.nodes_ins(g, idx, key, p, k).len() == k
        ensures self.nodes_ins(g, idx, key, p, k)[i].ptr == self.nodes[i].ptr
        ensures self.nodes_ins(g, idx, key, p, k)[i].h == self.nodes[i].h
        ensures self.nodes_ins(g, idx, key, p, k)[i].edge == self.nodes[i].edge
        ensures self.nodes_ins(g, idx, key, p, k)[i].par == self.nodes[i].par
        ensures self.nodes_ins(g, idx, key, p, k)[i].pidx == self.nodes[i].pidx
        ensures self.nodes_ins(g, idx, key, p, k)[i].ch == self.nodes[i].ch
        ensures self.nodes_ins(g, idx, key, p, k)[i].off == self.off_after(g, p, i)
        ensures self.nodes_ins(g, idx, key, p, k)[i].sz == self.size_after(g, i)
        ensures self.nodes_ins(g, idx, key, p, k)[i].len == if i == g {
            self.nodes[g].len + 1
        } else {
            self.nodes[i].len
        }
        ensures self.nodes_ins(g, idx, key, p, k)[i].keys == if i == g {
            self.nodes[g].keys.take(idx).push(key).concat(self.nodes[g].keys.skip(idx))
        } else {
            self.nodes[i].keys
        }
        decreases k
    {
        self.nodes_ins_len(g, idx, key, p, k - 1);
        if i < k - 1 {
            self.nodes_ins_get(g, idx, key, p, k - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_ins(g, idx, key, p, k)[k - 1], self.ins_entry(g, idx, key, p, k - 1));
        }
    }

    @opaque
    pub(module) spec fn ins_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E) bool {
        let n = self.nodes.len();
        if g < 0 || g >= n || self.nodes[g].h != 0 || idx < 0 || idx > self.nodes[g].len || m1.nodes.len() != n {
            return false;
        }
        if self.nodes[g].keys.len() != self.nodes[g].len || self.nodes[g].off < 0 || self.nodes[g].off + idx > self.gk.len() {
            return false;
        }
        let p = self.nodes[g].off + idx;
        return self.model_wf() && self.nodes[g].len <= CAPACITY as int && self.same_shape(m1) && m1.gk == self.gk.take(
            p,
        ).push(key).concat(self.gk.skip(p)) && forall i in 0..n {
            m1.nodes[i].off == self.off_after(g, p, i) && m1.nodes[i].sz == self.size_after(g, i) && m1.nodes[i].len == if i == g {
                self.nodes[g].len + 1
            } else {
                self.nodes[i].len
            } && m1.nodes[i].keys == if i == g {
                self.nodes[g].keys.take(idx).push(key).concat(self.nodes[g].keys.skip(idx))
            } else {
                self.nodes[i].keys
            }
        };
    }

    pub(module) lemma ins_fold(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        requires self.nodes[g].keys.len() == self.nodes[g].len && self.nodes[g].off >= 0 && self.nodes[g].off + idx <= self.gk.len()
        requires self.model_wf() && self.nodes[g].len <= CAPACITY as int
        requires m1.nodes == self.nodes_ins(g, idx, key, self.nodes[g].off + idx, self.nodes.len())
        requires m1.gk == self.gk.take(self.nodes[g].off + idx).push(key).concat(self.gk.skip(self.nodes[g].off + idx))
        ensures self.ins_rel(m1, g, idx, key)
    {
        let n = self.nodes.len();
        let p = self.nodes[g].off + idx;
        self.nodes_ins_len(g, idx, key, p, n);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall j in 0..i {
                m1.nodes[j].ptr == self.nodes[j].ptr && m1.nodes[j].h == self.nodes[j].h && m1.nodes[j].edge == self.nodes[j].edge && m1.nodes[j].par == self.nodes[j].par && m1.nodes[j].pidx == self.nodes[j].pidx && m1.nodes[j].ch == self.nodes[j].ch
            }
            invariant forall j in 0..i {
                m1.nodes[j].off == self.off_after(g, p, j) && m1.nodes[j].sz == self.size_after(g, j) && m1.nodes[j].len == if j == g {
                    self.nodes[g].len + 1
                } else {
                    self.nodes[j].len
                } && m1.nodes[j].keys == if j == g {
                    self.nodes[g].keys.take(idx).push(key).concat(self.nodes[g].keys.skip(idx))
                } else {
                    self.nodes[j].keys
                }
            }
            decreases n - i
        {
            self.nodes_ins_get(g, idx, key, p, n, i);
            i += 1;
        }
        self.same_shape_in(m1);
    }

    pub(module) lemma ins_others(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        ensures forall i in 0..self.nodes.len() {
            i == g || m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        }
    {
        let n = self.nodes.len();
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall q in 0..i {
                q == g || m1.nodes[q].len == self.nodes[q].len && m1.nodes[q].keys == self.nodes[q].keys
            }
            decreases n - i
        {
            self.ins_get(m1, g, idx, key, i);
            i += 1;
        }
    }

    pub(module) lemma ins_unfold(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        ensures self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        ensures self.nodes[g].keys.len() == self.nodes[g].len && 0 <= self.nodes[g].off && self.nodes[g].off + idx <= self.gk.len()
        ensures self.same_shape(m1) && m1.nodes.len() == self.nodes.len() && self.nodes[g].len <= CAPACITY as int
        ensures m1.gk == self.gk.take(self.nodes[g].off + idx).push(key).concat(self.gk.skip(self.nodes[g].off + idx))
    {}

    pub(module) lemma ins_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par
        ensures m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch
        ensures m1.nodes[i].off == self.off_after(g, self.nodes[g].off + idx, i)
        ensures m1.nodes[i].sz == self.size_after(g, i)
        ensures m1.nodes[i].len == if i == g {
            self.nodes[g].len + 1
        } else {
            self.nodes[i].len
        }
        ensures m1.nodes[i].keys == if i == g {
            self.nodes[g].keys.take(idx).push(key).concat(self.nodes[g].keys.skip(idx))
        } else {
            self.nodes[i].keys
        }
    {
        self.same_shape_at(m1, i);
    }

    pub(module) lemma ins_filled(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, z: int)
        requires self.ins_rel(m1, g, idx, key) && self.filled(z) && (z == g || z < 0)
        ensures m1.filled(-1)
    {
        let n = self.nodes.len();
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall j in 0..i { m1.nodes[j].len >= 1 }
            decreases n - i
        {
            self.ins_get(m1, g, idx, key, i);
            if i == g {
                self.wf_at(g);
            } else {
                self.fill_at(z, i);
            }
            i += 1;
        }
        m1.fill_of(-1);
    }

    pub(module) lemma ins_child_range(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        g: int,
        idx: int,
        key: E,
        i: int,
        e: int,
    )
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e <= self.nodes[i].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_link(i, e) && m1.child_range(i, e)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        assert self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e) by {};
        self.wf_at(g);
        let c = self.nodes[i].ch[e];
        self.ins_get(m1, g, idx, key, c);
        if self.anc(i, g, self.nodes[i].h) {
            self.pos_anc(m1, g, idx, i);
            self.below_child(i, g, self.nodes[i].h);
            let cs = self.chain_below(i, g, self.nodes[i].h);
            self.wf_at(cs);
            assert self.up_ok(cs) by {};
            let es = self.nodes[cs].pidx;
            assert 0 <= es && es <= self.nodes[i].len && self.nodes[i].ch[es] == cs && self.nodes[cs].h == self.nodes[i].h - 1 by {};
            assert self.anc(cs, g, self.nodes[cs].h) by {};
            self.ins_get(m1, g, idx, key, cs);
            self.pos_anc(m1, g, idx, cs);
            self.anc_range(cs, g, self.nodes[cs].h);
            if e == es {
                self.pos_anc(m1, g, idx, c);
                self.range_after(m1, i, e, 0, 1, 0, 1);
            } else if e < es {
                self.child_order(i, e, es);
                self.pos_left(m1, g, idx, c);
                self.range_after(m1, i, e, 0, 1, 0, 0);
            } else {
                self.child_order(i, es, e);
                self.pos_right(m1, g, idx, c);
                self.range_after(m1, i, e, 0, 1, 1, 0);
            }
        } else {
            self.side(i, g);
            if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
                self.pos_left(m1, g, idx, i);
                self.pos_left(m1, g, idx, c);
                self.range_after(m1, i, e, 0, 0, 0, 0);
            } else {
                assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
                self.pos_right(m1, g, idx, i);
                self.pos_right(m1, g, idx, c);
                self.range_after(m1, i, e, 1, 0, 1, 0);
            }
        }
        self.link_same(m1, i, e);
    }

    pub(module) lemma ins_child_step(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        g: int,
        idx: int,
        key: E,
        i: int,
        e: int,
    )
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_step(i, e)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.wf_at(i);
        self.wf_at(g);
        self.leaf_of(g);
        if self.anc(i, g, self.nodes[i].h) {
            self.step_path(m1, g, idx, key, i, e);
        } else {
            self.step_side(m1, g, idx, key, i, e);
        }
    }

    pub(module) lemma step_path(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int, e: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len
        requires self.anc(i, g, self.nodes[i].h) && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        ensures m1.child_step(i, e)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        self.child_at(i, e + 1);
        assert self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e) && self.child_range(i, e + 1) by {};
        assert self.child_next(i, e) by {};
        self.wf_at(g);
        self.leaf_of(g);
        let p = self.nodes[g].off + idx;
        ins_seq::<E>(self.gk, p, key);
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        self.ins_get(m1, g, idx, key, c);
        self.ins_get(m1, g, idx, key, d);
        let s = self.nodes[c].off + self.nodes[c].sz;
        self.pos_anc(m1, g, idx, i);
        self.below_child(i, g, self.nodes[i].h);
        let cs = self.chain_below(i, g, self.nodes[i].h);
        self.wf_at(cs);
        assert self.up_ok(cs) by {};
        let es = self.nodes[cs].pidx;
        assert 0 <= es && es <= self.nodes[i].len && self.nodes[i].ch[es] == cs && self.nodes[cs].h == self.nodes[i].h - 1 by {};
        assert self.anc(cs, g, self.nodes[cs].h) by {};
        self.anc_range(cs, g, self.nodes[cs].h);
        if e < es {
            self.child_order(i, e, es);
            self.pos_left(m1, g, idx, c);
            if e + 1 == es {
                self.pos_anc(m1, g, idx, d);
            } else {
                self.child_order(i, e + 1, es);
                self.pos_left(m1, g, idx, d);
            }
            assert s < p by {};
            ins_before::<E>(self.gk, p, key, s);
            self.step_after(m1, i, e, 0, 1, 0, 0);
        } else if e == es {
            self.pos_anc(m1, g, idx, c);
            self.child_order(i, es, e + 1);
            self.pos_right(m1, g, idx, d);
            assert s >= p by {};
            ins_after::<E>(self.gk, p, key, s + 1);
            self.step_after(m1, i, e, 0, 1, 0, 1);
        } else {
            self.child_order(i, es, e);
            self.child_order(i, es, e + 1);
            self.pos_right(m1, g, idx, c);
            self.pos_right(m1, g, idx, d);
            assert self.nodes[i].off <= self.nodes[c].off && 0 <= self.nodes[c].sz && self.nodes[g].sz == self.nodes[g].len by {};
            assert s > p by {};
            ins_after::<E>(self.gk, p, key, s + 1);
            self.step_after(m1, i, e, 0, 1, 1, 0);
        }
    }

    pub(module) lemma step_side(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int, e: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len
        requires !self.anc(i, g, self.nodes[i].h) && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        ensures m1.child_step(i, e)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        self.child_at(i, e + 1);
        assert self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e) && self.child_range(i, e + 1) by {};
        assert self.child_next(i, e) by {};
        self.wf_at(g);
        self.leaf_of(g);
        let p = self.nodes[g].off + idx;
        ins_seq::<E>(self.gk, p, key);
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        self.ins_get(m1, g, idx, key, c);
        self.ins_get(m1, g, idx, key, d);
        let s = self.nodes[c].off + self.nodes[c].sz;
        self.side(i, g);
        if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
            self.pos_left(m1, g, idx, i);
            self.pos_left(m1, g, idx, c);
            self.pos_left(m1, g, idx, d);
            assert s < p by {};
            ins_before::<E>(self.gk, p, key, s);
            self.step_after(m1, i, e, 0, 0, 0, 0);
        } else {
            assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
            self.pos_right(m1, g, idx, i);
            self.pos_right(m1, g, idx, c);
            self.pos_right(m1, g, idx, d);
            assert self.nodes[i].off <= self.nodes[c].off && 0 <= self.nodes[c].sz && self.nodes[g].sz == self.nodes[g].len by {};
            assert s > p by {};
            ins_after::<E>(self.gk, p, key, s + 1);
            self.step_after(m1, i, e, 1, 0, 1, 0);
        }
    }

    pub(module) lemma ins_wf(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= idx && idx <= self.nodes[g].len
        requires self.nodes[g].keys.len() == self.nodes[g].len && self.nodes[g].off >= 0 && self.nodes[g].off + self.nodes[g].sz <= self.gk.len() && self.nodes[g].sz == self.nodes[g].len
        requires self.nodes[g].len < CAPACITY as int && self.nodes[0].off == 0
        requires m1.nodes == self.nodes_ins(g, idx, key, self.nodes[g].off + idx, self.nodes.len())
        requires m1.gk == self.gk.take(self.nodes[g].off + idx).push(key).concat(self.gk.skip(self.nodes[g].off + idx))
        ensures self.ins_rel(m1, g, idx, key) && m1.model_wf() && m1.nodes[0].off == 0 && m1.nodes[0].sz == self.nodes[0].sz + 1 && m1.gk.len() == self.gk.len() + 1
    {
        self.ins_fold(m1, g, idx, key);
        self.ins_model(m1, g, idx, key);
    }

    pub(module) lemma ins_lens(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        ensures m1.gk.len() == self.gk.len() + 1
    {
        self.ins_unfold(m1, g, idx, key);
        self.wf_at(g);
        self.leaf_of(g);
        ins_seq::<E>(self.gk, self.nodes[g].off + idx, key);
    }

    pub(module) lemma ins_leaf(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0
        ensures m1.leaf_ok(i)
    {
        self.ins_unfold(m1, g, idx, key);
        if i == g {
            self.ins_leaf_g(m1, g, idx, key);
        } else {
            self.ins_leaf_other(m1, g, idx, key, i);
        }
    }

    pub(module) lemma ins_leaf_g(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        ensures m1.leaf_ok(g)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, g);
        let p = self.nodes[g].off + idx;
        self.wf_at(g);
        self.leaf_of(g);
        ins_seq::<E>(self.gk, p, key);
        self.pos_anc(m1, g, idx, g);
        let k0 = self.nodes[g].keys;
        ins_seq::<E>(k0, idx, key);
        ins_leaf_keys::<E>(
            self.gk,
            m1.gk,
            p,
            key,
            self.nodes[g].off,
            m1.nodes[g].off,
            idx,
            self.nodes[g].len,
            k0,
            m1.nodes[g].keys,
        );
        assert forall j in 0..m1.nodes[g].len { m1.gk[m1.nodes[g].off + j] == m1.nodes[g].keys[j] } by {};
        m1.leaf_intro(g);
    }

    pub(module) lemma ins_leaf_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && i != g
        ensures m1.leaf_ok(i)
    {
        self.ins_unfold(m1, g, idx, key);
        self.side(i, g);
        assert !self.anc(i, g, self.nodes[i].h) by {};
        if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
            self.ins_leaf_left(m1, g, idx, key, i);
        } else {
            assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
            self.ins_leaf_right(m1, g, idx, key, i);
        }
    }

    pub(module) lemma ins_leaf_left(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && i != g
        requires self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off
        ensures m1.leaf_ok(i)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        let p = self.nodes[g].off + idx;
        self.wf_at(i);
        self.leaf_of(i);
        self.wf_at(g);
        self.leaf_of(g);
        ins_seq::<E>(self.gk, p, key);
        self.pos_left(m1, g, idx, i);
        ins_kept::<E>(
            self.gk,
            m1.gk,
            p,
            key,
            self.nodes[i].off,
            m1.nodes[i].off,
            self.nodes[i].len,
            self.nodes[i].keys,
            m1.nodes[i].keys,
        );
        assert forall j in 0..m1.nodes[i].len { m1.gk[m1.nodes[i].off + j] == m1.nodes[i].keys[j] } by {};
        m1.leaf_intro(i);
    }

    pub(module) lemma ins_leaf_right(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && i != g
        requires self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz
        ensures m1.leaf_ok(i)
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        let p = self.nodes[g].off + idx;
        self.wf_at(i);
        self.leaf_of(i);
        self.wf_at(g);
        self.leaf_of(g);
        ins_seq::<E>(self.gk, p, key);
        self.pos_right(m1, g, idx, i);
        ins_shifted::<E>(
            self.gk,
            m1.gk,
            p,
            key,
            self.nodes[i].off,
            m1.nodes[i].off,
            self.nodes[i].len,
            self.nodes[i].keys,
            m1.nodes[i].keys,
        );
        assert forall j in 0..m1.nodes[i].len { m1.gk[m1.nodes[i].off + j] == m1.nodes[i].keys[j] } by {};
        m1.leaf_intro(i);
    }

    pub(module) lemma ins_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int, k: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= k && k <= self.nodes[i].len + 1
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures forall e in 0..k { m1.child_ok(i, e) }
        decreases k
    {
        self.ins_unfold(m1, g, idx, key);
        self.wf_at(i);
        self.ins_child_range(m1, g, idx, key, i, 0);
        if k > 0 {
            self.ins_edges(m1, g, idx, key, i, k - 1);
            let e = k - 1;
            self.ins_child_range(m1, g, idx, key, i, e);
            if e < self.nodes[i].len {
                self.ins_child_step(m1, g, idx, key, i, e);
            }
            assert m1.nodes[i].len == self.nodes[i].len by {};
            assert m1.child_step(i, e) by {};
            assert m1.child_ok(i, e) by {};
        }
    }

    pub(module) lemma ins_slots_g(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        ensures m1.nodes[g].len == self.nodes[g].len + 1 && m1.nodes[g].len <= CAPACITY as int + 1 && m1.nodes[g].keys.len() == m1.nodes[g].len
        ensures self.nodes[g].len < CAPACITY as int ==> m1.nodes[g].len <= CAPACITY as int
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, g);
        self.wf_at(g);
        self.leaf_of(g);
        ins_seq::<E>(self.nodes[g].keys, idx, key);
    }

    pub(module) lemma ins_slots_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len() && i != g
        ensures m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
    {
        self.ins_get(m1, g, idx, key, i);
    }

    pub(module) lemma ins_range(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len()
        ensures 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len()
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.wf_at(i);
        self.wf_at(g);
        self.leaf_of(g);
        self.ins_lens(m1, g, idx, key);
        if self.anc(i, g, self.nodes[i].h) {
            self.pos_anc(m1, g, idx, i);
            self.anc_range(i, g, self.nodes[i].h);
        } else {
            self.side(i, g);
            if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
                self.pos_left(m1, g, idx, i);
            } else {
                assert self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz by {};
                self.pos_right(m1, g, idx, i);
            }
        }
    }

    pub(module) lemma ins_bounds(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len()
        ensures 0 <= m1.nodes[i].len && m1.nodes[i].len <= CAPACITY as int + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures i != g || self.nodes[g].len < CAPACITY as int ==> m1.nodes[i].len <= CAPACITY as int
        ensures 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len()
        ensures i != g ==> m1.nodes[i].len == self.nodes[i].len
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_range(m1, g, idx, key, i);
        if i == g {
            self.ins_slots_g(m1, g, idx, key);
        } else {
            self.wf_at(i);
            self.ins_slots_other(m1, g, idx, key, i);
        }
    }

    pub(module) lemma ins_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, i: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= i && i < self.nodes.len()
        ensures m1.over_ok(i) && (i != g || self.nodes[g].len < CAPACITY as int ==> m1.model_ok(i))
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_get(m1, g, idx, key, i);
        self.ins_get(m1, g, idx, key, 0);
        self.wf_at(i);
        self.wf_at(0);
        self.ins_bounds(m1, g, idx, key, i);
        assert self.up_ok(i) by {};
        self.up_same(m1, i);
        if self.nodes[i].h == 0 {
            self.ins_leaf(m1, g, idx, key, i);
            m1.over_intro_leaf(i);
            if m1.nodes[i].len <= CAPACITY as int {
                m1.model_intro_leaf(i);
            }
        } else {
            assert i != g by {};
            self.ins_edges(m1, g, idx, key, i, self.nodes[i].len + 1);
            m1.inner_intro(i);
            m1.model_intro_inner(i);
            m1.model_over(i);
        }
    }

    pub(module) lemma ins_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E, k: int)
        requires self.ins_rel(m1, g, idx, key)
        requires 0 <= k && k <= self.nodes.len()
        ensures forall i in 0..k { i == g || m1.model_ok(i) }
        decreases k
    {
        self.ins_unfold(m1, g, idx, key);
        if k > 0 {
            self.ins_all(m1, g, idx, key, k - 1);
            self.ins_node(m1, g, idx, key, k - 1);
        }
    }

    pub(module) lemma ins_model(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, idx: int, key: E)
        requires self.ins_rel(m1, g, idx, key)
        requires self.nodes[0].off == 0
        ensures m1.wf_over(g) && (self.nodes[g].len < CAPACITY as int ==> m1.model_wf()) && m1.nodes[0].off == 0 && m1.nodes[0].sz == self.nodes[0].sz + 1 && m1.gk.len() == self.gk.len() + 1
    {
        self.ins_unfold(m1, g, idx, key);
        self.ins_all(m1, g, idx, key, self.nodes.len());
        self.ins_node(m1, g, idx, key, g);
        assert forall i in 0..m1.nodes.len() { i == g || trigger(m1.model_ok(i)) } by {};
        m1.wf_over_intro(g);
        if self.nodes[g].len < CAPACITY as int {
            m1.over_wf(g);
        }
        self.ins_lens(m1, g, idx, key);
        self.root_anc(g);
        self.ins_get(m1, g, idx, key, 0);
        self.pos_anc(m1, g, idx, 0);
    }

    pub(module) spec fn del_len(self: &Model<E, K, V>, g: int, i: int) int
        requires 0 <= g && g < self.nodes.len() && 0 <= i && i < self.nodes.len()
    {
        return if i == g {
            self.nodes[g].len - 1
        } else {
            self.nodes[i].len
        };
    }

    pub(module) spec fn del_keys(self: &Model<E, K, V>, g: int, j: int, i: int) Seq<E>
        requires 0 <= g && g < self.nodes.len() && 0 <= j && j < self.nodes[g].keys.len()
        requires 0 <= i && i < self.nodes.len()
    {
        return if i == g {
            del::<E>(self.nodes[g].keys, j)
        } else {
            self.nodes[i].keys
        };
    }

    pub(module) spec fn del_entry(self: &Model<E, K, V>, g: int, j: int, p: int, i: int) NodeModel<E, K, V>
        requires 0 <= g && g < self.nodes.len() && 0 <= j && j < self.nodes[g].keys.len()
        requires 0 <= i && i < self.nodes.len()
    {
        let mut n = NodeModel::<E, K, V> {};
        n.ptr = self.nodes[i].ptr;
        n.h = self.nodes[i].h;
        n.len = self.del_len(g, i);
        n.keys = self.del_keys(g, j, i);
        n.edge = self.nodes[i].edge;
        n.par = self.nodes[i].par;
        n.pidx = self.nodes[i].pidx;
        n.ch = self.nodes[i].ch;
        n.off = self.off_del(p, i);
        n.sz = self.size_del(g, i);
        return n;
    }

    @opaque
    pub(module) spec fn nodes_del(self: &Model<E, K, V>, g: int, j: int, p: int, k: int) Seq<NodeModel<E, K, V>>
        requires 0 <= g && g < self.nodes.len() && 0 <= j && j < self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len()
        decreases k
    {
        return if k == 0 {
            Seq::<NodeModel<E, K, V>>::empty()
        } else {
            self.nodes_del(g, j, p, k - 1).push(self.del_entry(g, j, p, k - 1))
        };
    }

    pub(module) lemma nodes_del_len(self: &Model<E, K, V>, g: int, j: int, p: int, k: int)
        requires 0 <= g && g < self.nodes.len() && 0 <= j && j < self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len()
        ensures self.nodes_del(g, j, p, k).len() == k
        decreases k
    {
        if k > 0 {
            self.nodes_del_len(g, j, p, k - 1);
        }
    }

    pub(module) lemma nodes_del_get(self: &Model<E, K, V>, g: int, j: int, p: int, k: int, i: int)
        requires 0 <= g && g < self.nodes.len() && 0 <= j && j < self.nodes[g].keys.len()
        requires 0 <= k && k <= self.nodes.len() && 0 <= i && i < k
        ensures self.nodes_del(g, j, p, k).len() == k
        ensures self.nodes_del(g, j, p, k)[i].ptr == self.nodes[i].ptr
        ensures self.nodes_del(g, j, p, k)[i].h == self.nodes[i].h
        ensures self.nodes_del(g, j, p, k)[i].edge == self.nodes[i].edge
        ensures self.nodes_del(g, j, p, k)[i].par == self.nodes[i].par
        ensures self.nodes_del(g, j, p, k)[i].pidx == self.nodes[i].pidx
        ensures self.nodes_del(g, j, p, k)[i].ch == self.nodes[i].ch
        ensures self.nodes_del(g, j, p, k)[i].off == self.off_del(p, i)
        ensures self.nodes_del(g, j, p, k)[i].sz == self.size_del(g, i)
        ensures self.nodes_del(g, j, p, k)[i].len == if i == g {
            self.nodes[g].len - 1
        } else {
            self.nodes[i].len
        }
        ensures self.nodes_del(g, j, p, k)[i].keys == if i == g {
            del::<E>(self.nodes[g].keys, j)
        } else {
            self.nodes[i].keys
        }
        decreases k
    {
        self.nodes_del_len(g, j, p, k - 1);
        if i < k - 1 {
            self.nodes_del_get(g, j, p, k - 1, i);
        } else {
            nm_eq::<E, K, V>(self.nodes_del(g, j, p, k)[k - 1], self.del_entry(g, j, p, k - 1));
        }
    }

    @opaque
    pub(module) spec fn del_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int) bool {
        let n = self.nodes.len();
        if g < 0 || g >= n || self.nodes[g].h != 0 || j < 0 || j >= self.nodes[g].len || m1.nodes.len() != n {
            return false;
        }
        if self.nodes[g].keys.len() != self.nodes[g].len || self.nodes[g].off < 0 || self.nodes[g].off + j >= self.gk.len() {
            return false;
        }
        let p = self.nodes[g].off + j;
        return self.model_wf() && self.same_shape(m1) && m1.gk == del::<E>(self.gk, p) && forall i in 0..n {
            m1.nodes[i].off == self.off_del(p, i) && m1.nodes[i].sz == self.size_del(g, i) && m1.nodes[i].len == if i == g {
                self.nodes[g].len - 1
            } else {
                self.nodes[i].len
            } && m1.nodes[i].keys == if i == g {
                del::<E>(self.nodes[g].keys, j)
            } else {
                self.nodes[i].keys
            }
        };
    }

    pub(module) lemma del_fold(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= j && j < self.nodes[g].len
        requires self.nodes[g].keys.len() == self.nodes[g].len && self.nodes[g].off >= 0 && self.nodes[g].off + j < self.gk.len()
        requires self.model_wf()
        requires m1.nodes == self.nodes_del(g, j, self.nodes[g].off + j, self.nodes.len())
        requires m1.gk == del::<E>(self.gk, self.nodes[g].off + j)
        ensures self.del_rel(m1, g, j)
    {
        let n = self.nodes.len();
        let p = self.nodes[g].off + j;
        self.nodes_del_len(g, j, p, n);
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n
            invariant forall q in 0..i {
                m1.nodes[q].ptr == self.nodes[q].ptr && m1.nodes[q].h == self.nodes[q].h && m1.nodes[q].edge == self.nodes[q].edge && m1.nodes[q].par == self.nodes[q].par && m1.nodes[q].pidx == self.nodes[q].pidx && m1.nodes[q].ch == self.nodes[q].ch
            }
            invariant forall q in 0..i {
                m1.nodes[q].off == self.off_del(p, q) && m1.nodes[q].sz == self.size_del(g, q) && m1.nodes[q].len == if q == g {
                    self.nodes[g].len - 1
                } else {
                    self.nodes[q].len
                } && m1.nodes[q].keys == if q == g {
                    del::<E>(self.nodes[g].keys, j)
                } else {
                    self.nodes[q].keys
                }
            }
            decreases n - i
        {
            self.nodes_del_get(g, j, p, n, i);
            i += 1;
        }
        self.same_shape_in(m1);
    }

    pub(module) lemma del_unfold(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        ensures self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= j && j < self.nodes[g].len
        ensures self.nodes[g].keys.len() == self.nodes[g].len && 0 <= self.nodes[g].off && self.nodes[g].off + j < self.gk.len()
        ensures self.same_shape(m1) && m1.nodes.len() == self.nodes.len() && m1.gk == del::<E>(
            self.gk,
            self.nodes[g].off + j,
        )
    {}

    pub(module) lemma del_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j) && 0 <= i && i < self.nodes.len()
        ensures m1.nodes.len() == self.nodes.len()
        ensures m1.nodes[i].ptr == self.nodes[i].ptr && m1.nodes[i].h == self.nodes[i].h
        ensures m1.nodes[i].edge == self.nodes[i].edge && m1.nodes[i].par == self.nodes[i].par
        ensures m1.nodes[i].pidx == self.nodes[i].pidx && m1.nodes[i].ch == self.nodes[i].ch
        ensures m1.nodes[i].off == self.off_del(self.nodes[g].off + j, i)
        ensures m1.nodes[i].sz == self.size_del(g, i)
        ensures m1.nodes[i].len == if i == g {
            self.nodes[g].len - 1
        } else {
            self.nodes[i].len
        }
        ensures m1.nodes[i].keys == if i == g {
            del::<E>(self.nodes[g].keys, j)
        } else {
            self.nodes[i].keys
        }
    {
        self.same_shape_at(m1, i);
    }

    pub(module) lemma del_shape(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        ensures self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= j && j < self.nodes[g].len
        ensures self.same_shape(m1) && self.same_ptrs_hs(m1) && m1.nodes.len() == self.nodes.len()
    {
        self.same_shape_ptrs_pars(m1);
    }

    pub(module) lemma del_filled(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, z1: int)
        requires self.del_rel(m1, g, j) && self.filled(-1) && (self.nodes[g].len - 1 >= 1 || z1 == g)
        ensures m1.filled(z1)
    {
        let n = self.nodes.len();
        let mut i: int = 0;
        while i < n
            invariant 0 <= i && i <= n && forall q in 0..i { q == z1 || m1.nodes[q].len >= 1 }
            decreases n - i
        {
            self.del_get(m1, g, j, i);
            if i != g {
                self.fill_at(-1, i);
            }
            i += 1;
        }
        m1.fill_of(z1);
    }

    pub(module) lemma range_moved(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        i: int,
        e: int,
        di: int,
        gi: int,
        dc: int,
        gc: int,
    )
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.child_range(i, e)
        requires m1.nodes.len() == self.nodes.len() && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len
        requires m1.nodes[i].off == self.nodes[i].off + di && m1.nodes[i].sz == self.nodes[i].sz + gi
        requires m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off + dc && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz + gc
        requires self.nodes[self.nodes[i].ch[e]].sz + gc >= 0 && self.nodes[i].off + di <= self.nodes[self.nodes[i].ch[e]].off + dc
        requires self.nodes[self.nodes[i].ch[e]].off + dc + self.nodes[self.nodes[i].ch[e]].sz + gc <= self.nodes[i].off + di + self.nodes[i].sz + gi
        requires (e > 0 || dc == di) && (e < self.nodes[i].len || dc + gc == di + gi)
        ensures m1.child_range(i, e)
    {}

    pub(module) lemma step_moved(
        self: &Model<E, K, V>,
        m1: &Model<E, K, V>,
        i: int,
        e: int,
        di: int,
        gi: int,
        dc: int,
        gc: int,
    )
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.child_next(
            i,
            e,
        )
        requires m1.nodes.len() == self.nodes.len() && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        requires m1.nodes[i].off == self.nodes[i].off + di && m1.nodes[i].sz == self.nodes[i].sz + gi
        requires m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off + dc && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz + gc
        requires m1.nodes[self.nodes[i].ch[e + 1]].off == self.nodes[self.nodes[i].ch[e + 1]].off + dc + gc
        requires 0 <= self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + dc + gc
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + dc + gc < self.nodes[i].off + self.nodes[i].sz + di + gi
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + dc + gc < m1.gk.len()
        requires m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz + dc + gc] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        ensures m1.child_step(i, e)
    {
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        assert 0 <= c && c < self.nodes.len() && 0 <= d && d < self.nodes.len() && self.nodes[d].off == self.nodes[c].off + self.nodes[c].sz + 1 by {};
        assert self.gk[self.nodes[c].off + self.nodes[c].sz] == self.nodes[i].keys[e] by {};
        m1.step_vals(i, e, c, d, m1.nodes[i].off + m1.nodes[i].sz, self.nodes[i].keys[e]);
    }

    pub(module) lemma del_lens(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        ensures m1.gk.len() == self.gk.len() - 1
    {
        self.del_unfold(m1, g, j);
        del_at::<E>(self.gk, self.nodes[g].off + j);
    }

    pub(module) lemma pos_left_d(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, x: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= x && x < self.nodes.len() && self.nodes[x].off + self.nodes[x].sz < self.nodes[g].off
        ensures m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz
    {
        self.del_unfold(m1, g, j);
        self.del_get(m1, g, j, x);
        self.wf_at(x);
        self.wf_at(g);
        if self.anc(x, g, self.nodes[x].h) {
            self.anc_range(x, g, self.nodes[x].h);
            assert false by {};
        }
    }

    pub(module) lemma pos_right_d(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, x: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= x && x < self.nodes.len() && self.nodes[x].off > self.nodes[g].off + self.nodes[g].sz
        ensures m1.nodes[x].off == self.nodes[x].off - 1 && m1.nodes[x].sz == self.nodes[x].sz
    {
        self.del_unfold(m1, g, j);
        self.del_get(m1, g, j, x);
        self.wf_at(x);
        self.wf_at(g);
        self.leaf_of(g);
        if self.anc(x, g, self.nodes[x].h) {
            self.anc_range(x, g, self.nodes[x].h);
            assert false by {};
        }
    }

    pub(module) lemma pos_anc_d(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, x: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= x && x < self.nodes.len() && self.anc(x, g, self.nodes[x].h)
        ensures m1.nodes[x].off == self.nodes[x].off && m1.nodes[x].sz == self.nodes[x].sz - 1
        ensures self.nodes[x].off <= self.nodes[g].off + j && self.nodes[g].off + j < self.nodes[x].off + self.nodes[x].sz
    {
        self.del_unfold(m1, g, j);
        self.del_get(m1, g, j, x);
        self.wf_at(x);
        self.wf_at(g);
        self.leaf_of(g);
        self.anc_range(x, g, self.nodes[x].h);
    }

    pub(module) lemma del_slots_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && i != g
        ensures m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
    {
        self.del_get(m1, g, j, i);
    }

    pub(module) lemma del_slots_g(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        ensures m1.nodes[g].len == self.nodes[g].len - 1 && 0 <= m1.nodes[g].len && m1.nodes[g].len <= CAPACITY as int && m1.nodes[g].keys == del::<
            E
        >(self.nodes[g].keys, j)
        ensures m1.nodes[g].keys.len() == m1.nodes[g].len
    {
        self.del_unfold(m1, g, j);
        self.del_get(m1, g, j, g);
        self.wf_at(g);
        del_at::<E>(self.nodes[g].keys, j);
    }

    pub(module) lemma del_range(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len()
        ensures 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len()
    {
        self.del_unfold(m1, g, j);
        self.wf_at(i);
        self.wf_at(g);
        self.leaf_of(g);
        self.del_lens(m1, g, j);
        if self.anc(i, g, self.nodes[i].h) {
            self.pos_anc_d(m1, g, j, i);
        } else {
            self.side(i, g);
            if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
                self.pos_left_d(m1, g, j, i);
            } else {
                self.pos_right_d(m1, g, j, i);
            }
        }
    }

    pub(module) lemma del_leaf_g(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        ensures m1.leaf_ok(g)
    {
        self.del_unfold(m1, g, j);
        self.wf_at(g);
        self.leaf_of(g);
        assert self.leaf_keys(g) by {};
        assert self.anc(g, g, self.nodes[g].h) by {};
        self.pos_anc_d(m1, g, j, g);
        self.del_slots_g(m1, g, j);
        self.del_lens(m1, g, j);
        del_leaf_keys::<E>(self.gk, self.nodes[g].off, j, self.nodes[g].len, self.nodes[g].keys);
        assert forall q in 0..m1.nodes[g].len { m1.gk[m1.nodes[g].off + q] == m1.nodes[g].keys[q] } by {};
        m1.leaf_intro(g);
    }

    pub(module) lemma del_leaf_other(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && i != g
        ensures m1.leaf_ok(i)
    {
        self.del_shape(m1, g, j);
        self.wf_at(g);
        self.side(i, g);
        if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
            self.del_leaf_side(m1, g, j, i, true);
        } else {
            assert !self.anc(i, g, self.nodes[i].h) by {};
            self.del_leaf_side(m1, g, j, i, false);
        }
    }

    pub(module) lemma del_leaf_side(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, left: bool)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h == 0 && i != g
        requires left ==> self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off
        requires !left ==> self.nodes[i].off > self.nodes[g].off + self.nodes[g].sz
        ensures m1.leaf_ok(i)
    {
        self.del_unfold(m1, g, j);
        let p = self.nodes[g].off + j;
        self.wf_at(i);
        self.leaf_of(i);
        assert self.leaf_keys(i) by {};
        self.wf_at(g);
        self.leaf_of(g);
        self.del_slots_other(m1, g, j, i);
        self.del_lens(m1, g, j);
        let ks = self.nodes[i].keys;
        let l = self.nodes[i].len;
        assert m1.nodes[i].len == l && m1.nodes[i].keys == ks && m1.gk == del::<E>(self.gk, p) && self.nodes[i].sz == l by {};
        if left {
            self.pos_left_d(m1, g, j, i);
            del_kept::<E>(self.gk, p, self.nodes[i].off, l, ks);
            let o = self.nodes[i].off;
            assert m1.nodes[i].off == o && m1.nodes[i].sz == l by {};
            run_at::<E>(m1.gk, m1.nodes[i].off, m1.nodes[i].keys, m1.nodes[i].len, del::<E>(self.gk, p), o, ks, l);
            m1.leaf_intro(i);
        } else {
            self.pos_right_d(m1, g, j, i);
            del_shifted::<E>(self.gk, p, self.nodes[i].off, l, ks);
            let o = self.nodes[i].off - 1;
            assert m1.nodes[i].off == o && m1.nodes[i].sz == l by {};
            run_at::<E>(m1.gk, m1.nodes[i].off, m1.nodes[i].keys, m1.nodes[i].len, del::<E>(self.gk, p), o, ks, l);
            m1.leaf_intro(i);
        }
    }

    pub(module) lemma del_child_range(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e <= self.nodes[i].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_link(i, e) && m1.child_range(i, e)
    {
        self.del_shape(m1, g, j);
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        assert self.child_link(i, e) && self.child_range(i, e) by {};
        assert i != g by {};
        self.del_slots_other(m1, g, j, i);
        self.del_get(m1, g, j, i);
        let c = self.nodes[i].ch[e];
        assert m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge && 0 <= c && c < self.nodes.len() by {};
        if self.anc(i, g, self.nodes[i].h) {
            self.cr_anc(m1, g, j, i, e);
        } else {
            self.wf_at(g);
            self.side(i, g);
            if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
                self.pos_left_d(m1, g, j, i);
                self.pos_left_d(m1, g, j, c);
                self.range_moved(m1, i, e, 0, 0, 0, 0);
            } else {
                self.pos_right_d(m1, g, j, i);
                self.pos_right_d(m1, g, j, c);
                self.range_moved(m1, i, e, -1, 0, -1, 0);
            }
        }
        self.link_same(m1, i, e);
    }

    pub(module) lemma cr_anc(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e <= self.nodes[i].len && self.anc(
            i,
            g,
            self.nodes[i].h,
        )
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.child_range(i, e) && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len
        ensures m1.child_range(i, e)
    {
        self.del_shape(m1, g, j);
        let c = self.nodes[i].ch[e];
        self.pos_anc_d(m1, g, j, i);
        assert i != g by {};
        self.below_child(i, g, self.nodes[i].h);
        let cs = self.chain_below(i, g, self.nodes[i].h);
        self.wf_at(cs);
        assert self.up_ok(cs) by {};
        let es = self.nodes[cs].pidx;
        assert 0 <= es && es <= self.nodes[i].len && self.nodes[i].ch[es] == cs && self.nodes[cs].h == self.nodes[i].h - 1 by {};
        assert self.anc(cs, g, self.nodes[cs].h) by {};
        self.pos_anc_d(m1, g, j, cs);
        self.anc_range(cs, g, self.nodes[cs].h);
        self.wf_at(i);
        self.inner_at(i);
        if e == es {
            self.range_moved(m1, i, e, 0, -1, 0, -1);
        } else if e < es {
            self.child_order(i, e, es);
            self.pos_left_d(m1, g, j, c);
            self.range_moved(m1, i, e, 0, -1, 0, 0);
        } else {
            self.child_order(i, es, e);
            self.pos_right_d(m1, g, j, c);
            self.range_moved(m1, i, e, 0, -1, -1, 0);
        }
    }

    pub(module) lemma del_child_step(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures m1.child_step(i, e)
    {
        self.del_shape(m1, g, j);
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        self.child_at(i, e + 1);
        assert self.child_range(i, e) && self.child_range(i, e + 1) && self.child_step(i, e) by {};
        assert self.child_next(i, e) by {};
        assert i != g by {};
        self.del_slots_other(m1, g, j, i);
        self.del_get(m1, g, j, i);
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        let s = self.nodes[c].off + self.nodes[c].sz;
        assert m1.nodes[i].ch == self.nodes[i].ch && 0 <= c && c < self.nodes.len() && 0 <= d && d < self.nodes.len() && 0 <= s && s < self.gk.len() by {};
        self.key_not_leaf(g, j, i, e);
        self.del_gk_at(m1, g, j, s);
        if self.anc(i, g, self.nodes[i].h) {
            self.cs_anc(m1, g, j, i, e);
        } else {
            self.cs_side(m1, g, j, i, e);
        }
    }

    pub(module) lemma cs_side(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len && !self.anc(
            i,
            g,
            self.nodes[i].h,
        )
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.child_range(
            i,
            e,
        ) && self.child_range(i, e + 1) && self.child_next(i, e)
        requires m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz != self.nodes[g].off + j
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz < self.nodes[g].off + j ==> m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz > self.nodes[g].off + j ==> m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz - 1] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        requires m1.gk.len() == self.gk.len() - 1
        ensures m1.child_step(i, e)
    {
        self.del_shape(m1, g, j);
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        let p = self.nodes[g].off + j;
        let sp = self.nodes[c].off + self.nodes[c].sz;
        assert 0 <= c && c < self.nodes.len() && 0 <= d && d < self.nodes.len() && self.nodes[d].off == sp + 1 && sp < self.nodes[i].off + self.nodes[i].sz by {};
        assert self.nodes[i].off <= self.nodes[c].off && 0 <= self.nodes[c].sz by {};
        self.wf_at(g);
        self.leaf_of(g);
        self.side(i, g);
        if self.nodes[i].off + self.nodes[i].sz < self.nodes[g].off {
            assert sp < p by {};
            self.pos_left_d(m1, g, j, i);
            self.pos_left_d(m1, g, j, c);
            self.pos_left_d(m1, g, j, d);
            self.step_moved(m1, i, e, 0, 0, 0, 0);
        } else {
            assert sp > p && self.nodes[c].off > self.nodes[g].off + self.nodes[g].sz && self.nodes[d].off > self.nodes[g].off + self.nodes[g].sz by {};
            self.pos_right_d(m1, g, j, i);
            self.pos_right_d(m1, g, j, c);
            self.pos_right_d(m1, g, j, d);
            self.step_moved(m1, i, e, -1, 0, -1, 0);
        }
    }

    pub(module) lemma del_gk_at(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, s: int)
        requires self.del_rel(m1, g, j) && 0 <= s && s < self.gk.len() && s != self.nodes[g].off + j
        ensures m1.gk.len() == self.gk.len() - 1
        ensures s < self.nodes[g].off + j ==> m1.gk[s] == self.gk[s]
        ensures s > self.nodes[g].off + j ==> m1.gk[s - 1] == self.gk[s]
    {
        self.del_unfold(m1, g, j);
        del_at::<E>(self.gk, self.nodes[g].off + j);
    }

    pub(module) lemma cs_anc(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len && self.anc(
            i,
            g,
            self.nodes[i].h,
        )
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.child_range(
            i,
            e,
        ) && self.child_next(i, e)
        requires m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz != self.nodes[g].off + j
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz < self.nodes[g].off + j ==> m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        requires self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz > self.nodes[g].off + j ==> m1.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz - 1] == self.gk[self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz]
        requires m1.gk.len() == self.gk.len() - 1
        ensures m1.child_step(i, e)
    {
        self.del_shape(m1, g, j);
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        self.pos_anc_d(m1, g, j, i);
        assert i != g by {};
        self.below_child(i, g, self.nodes[i].h);
        let cs = self.chain_below(i, g, self.nodes[i].h);
        self.wf_at(cs);
        assert self.up_ok(cs) by {};
        let es = self.nodes[cs].pidx;
        assert 0 <= es && es <= self.nodes[i].len && self.nodes[i].ch[es] == cs && self.nodes[cs].h == self.nodes[i].h - 1 by {};
        assert self.anc(cs, g, self.nodes[cs].h) by {};
        self.pos_anc_d(m1, g, j, cs);
        self.anc_range(cs, g, self.nodes[cs].h);
        self.wf_at(i);
        self.inner_at(i);
        if e < es {
            self.child_order(i, e, es);
            self.pos_left_d(m1, g, j, c);
            if e + 1 == es {
                self.pos_anc_d(m1, g, j, d);
            } else {
                self.child_order(i, e + 1, es);
                self.pos_left_d(m1, g, j, d);
            }
            self.step_moved(m1, i, e, 0, -1, 0, 0);
        } else if e == es {
            self.pos_anc_d(m1, g, j, c);
            self.child_order(i, es, e + 1);
            self.pos_right_d(m1, g, j, d);
            self.step_moved(m1, i, e, 0, -1, 0, -1);
        } else {
            self.child_order(i, es, e);
            self.child_order(i, es, e + 1);
            self.pos_right_d(m1, g, j, c);
            self.pos_right_d(m1, g, j, d);
            self.step_moved(m1, i, e, 0, -1, -1, 0);
        }
    }

    pub(module) lemma key_not_leaf(self: &Model<E, K, V>, g: int, j: int, i: int, e: int)
        requires self.model_wf() && 0 <= g && g < self.nodes.len() && self.nodes[g].h == 0 && 0 <= j && j < self.nodes[g].len
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= e && e < self.nodes[i].len
        ensures self.nodes[self.nodes[i].ch[e]].off + self.nodes[self.nodes[i].ch[e]].sz != self.nodes[g].off + j
    {
        self.wf_at(i);
        self.inner_at(i);
        self.child_at(i, e);
        self.child_at(i, e + 1);
        assert self.child_step(i, e) && self.child_next(i, e) by {};
        let c = self.nodes[i].ch[e];
        let d = self.nodes[i].ch[e + 1];
        let s = self.nodes[c].off + self.nodes[c].sz;
        self.wf_at(g);
        self.leaf_of(g);
        if s == self.nodes[g].off + j {
            self.side(c, g);
            self.side(d, g);
            if self.anc(c, g, self.nodes[c].h) {
                self.anc_range(c, g, self.nodes[c].h);
            } else if self.anc(d, g, self.nodes[d].h) {
                self.anc_range(d, g, self.nodes[d].h);
            }
            assert false by {};
        }
    }

    pub(module) lemma del_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int, k: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && 0 <= k && k <= self.nodes[i].len + 1
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures forall e in 0..k { m1.child_ok(i, e) }
        decreases k
    {
        self.del_unfold(m1, g, j);
        self.wf_at(i);
        self.del_child_range(m1, g, j, i, 0);
        if k > 0 {
            self.del_edges(m1, g, j, i, k - 1);
            let e = k - 1;
            self.del_child_range(m1, g, j, i, e);
            if e < self.nodes[i].len {
                self.del_child_step(m1, g, j, i, e);
            }
            assert m1.child_step(i, e) by {};
            assert m1.child_ok(i, e) by {};
        }
    }

    pub(module) lemma del_node(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len()
        ensures m1.model_ok(i)
    {
        self.del_shape(m1, g, j);
        self.wf_at(i);
        self.wf_at(0);
        self.del_range(m1, g, j, i);
        assert self.up_ok(i) by {};
        self.up_same(m1, i);
        self.del_get(m1, g, j, i);
        self.del_get(m1, g, j, 0);
        assert m1.nodes[i].h == self.nodes[i].h && m1.nodes[0].h == self.nodes[0].h && 0 <= self.nodes[0].h && self.nodes[i].h <= self.nodes[0].h by {};
        if i == g {
            self.del_slots_g(m1, g, j);
            self.del_leaf_g(m1, g, j);
            m1.model_intro_leaf(i);
        } else if self.nodes[i].h == 0 {
            self.del_node_leaf(m1, g, j, i);
        } else {
            self.del_node_inner(m1, g, j, i);
        }
    }

    pub(module) lemma del_node_leaf(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && i != g && self.nodes[i].h == 0 && self.model_ok(i) && m1.up_ok(i)
        requires m1.nodes[i].h == self.nodes[i].h && m1.nodes[0].h == self.nodes[0].h && 0 <= self.nodes[0].h
        requires 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len()
        ensures m1.model_ok(i)
    {
        self.del_shape(m1, g, j);
        self.del_slots_other(m1, g, j, i);
        self.del_leaf_other(m1, g, j, i);
        assert 0 <= m1.nodes[i].len && m1.nodes[i].len <= CAPACITY as int && m1.nodes[i].keys.len() == m1.nodes[i].len by {};
        m1.model_intro_leaf(i);
    }

    pub(module) lemma del_node_inner(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, i: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].h > 0 && self.model_ok(i) && m1.up_ok(i)
        requires m1.nodes[i].h == self.nodes[i].h && m1.nodes[0].h == self.nodes[0].h && self.nodes[i].h <= self.nodes[0].h
        requires 0 <= m1.nodes[i].off && 0 <= m1.nodes[i].sz && m1.nodes[i].off + m1.nodes[i].sz <= m1.gk.len()
        ensures m1.model_ok(i)
    {
        self.del_shape(m1, g, j);
        assert i != g by {};
        self.del_slots_other(m1, g, j, i);
        self.del_edges(m1, g, j, i, self.nodes[i].len + 1);
        assert 0 <= m1.nodes[i].len && m1.nodes[i].len <= CAPACITY as int && m1.nodes[i].keys.len() == m1.nodes[i].len by {};
        m1.inner_intro(i);
        m1.model_intro_inner(i);
    }

    pub(module) lemma del_all(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int, k: int)
        requires self.del_rel(m1, g, j)
        requires 0 <= k && k <= self.nodes.len()
        ensures forall i in 0..k { trigger(m1.model_ok(i)) }
        decreases k
    {
        self.del_unfold(m1, g, j);
        if k > 0 {
            self.del_all(m1, g, j, k - 1);
            self.del_node(m1, g, j, k - 1);
        }
    }

    pub(module) lemma del_model(self: &Model<E, K, V>, m1: &Model<E, K, V>, g: int, j: int)
        requires self.del_rel(m1, g, j)
        requires self.nodes[0].off == 0
        ensures m1.model_wf() && m1.nodes[0].off == 0 && m1.nodes[0].sz == self.nodes[0].sz - 1 && m1.gk.len() == self.gk.len() - 1
    {
        self.del_unfold(m1, g, j);
        self.del_all(m1, g, j, self.nodes.len());
        self.del_lens(m1, g, j);
        assert forall i in 0..m1.nodes.len() { trigger(m1.model_ok(i)) } by {};
        assert m1.model_wf() by {};
        self.root_anc(g);
        self.pos_anc_d(m1, g, j, 0);
    }

    pub(module) spec fn pk(self: &Model<E, K, V>, l: int, x: E, r: int) Seq<E>
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
    {
        return self.nodes[l].keys.push(x).concat(self.nodes[r].keys);
    }

    pub(module) lemma pair_leaves(self: &Model<E, K, V>, p: int, k: int, l: int, r: int, s: Seq<E>)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= k && k < self.nodes[p].len
        requires self.nodes[p].ch.len() == self.nodes[p].len + 1 && self.nodes[p].keys.len() == self.nodes[p].len && l == self.nodes[p].ch[k] && r == self.nodes[p].ch[k + 1]
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && self.nodes[l].h == 0 && self.nodes[p].h > 0
        requires s == self.pk(l, self.nodes[p].keys[k], r)
        ensures l != r && l != p && r != p && self.nodes[p].h == 1 && self.nodes[r].h == 0 && self.nodes[l].par == p && self.nodes[r].par == p
        ensures self.nodes[l].pidx == k && self.nodes[r].pidx == k + 1 && l != 0 && r != 0
        ensures self.nodes[l].sz == self.nodes[l].len && self.nodes[r].sz == self.nodes[r].len && s.len() == self.nodes[l].len + 1 + self.nodes[r].len
        ensures self.nodes[r].off == self.nodes[l].off + self.nodes[l].len + 1 && 0 <= self.nodes[l].off && self.nodes[r].off + self.nodes[r].len <= self.gk.len()
        ensures self.nodes[p].off <= self.nodes[l].off && self.nodes[r].off + self.nodes[r].sz <= self.nodes[p].off + self.nodes[p].sz
        ensures forall j in 0..s.len() { self.gk[self.nodes[l].off + j] == s[j] }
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
        self.leaf_run(l);
        self.leaf_run(r);
        self.root_par();
        self.pk_def(l, self.nodes[p].keys[k], r);
        run_cat::<E>(
            self.gk,
            self.nodes[l].off,
            self.nodes[l].keys,
            self.nodes[p].keys[k],
            self.nodes[r].keys,
            self.nodes[l].off + self.nodes[l].sz,
            self.nodes[r].off,
            self.nodes[l].len,
            self.nodes[r].len,
            s,
        );
    }

    pub(module) lemma pk_def(self: &Model<E, K, V>, l: int, x: E, r: int)
        requires 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        ensures self.pk(l, x, r) == self.nodes[l].keys.push(x).concat(self.nodes[r].keys)
    {}

    pub(module) lemma leaf_vals(self: &Model<E, K, V>, i: int, s: Seq<E>, o: int)
        requires 0 <= i && i < self.nodes.len() && self.nodes[i].len == s.len() && self.nodes[i].keys == s
        requires self.nodes[i].off == o && self.nodes[i].sz == s.len() && 0 <= o && o + s.len() <= self.gk.len()
        requires forall j in 0..s.len() { self.gk[o + j] == s[j] }
        ensures self.leaf_ok(i)
    {
        self.leaf_intro(i);
    }

    pub(module) lemma wf_but_intro(self: &Model<E, K, V>, x: int)
        requires forall i in 0..self.nodes.len() { i == x || trigger(self.model_ok(i)) }
        ensures self.wf_but(x)
    {}

    pub(module) lemma detached_intro(self: &Model<E, K, V>, x: int)
        requires 0 <= x && x < self.nodes.len() && self.nodes[x].par == -1
        requires forall i in 0..self.nodes.len() { i == x || self.nodes[i].par != x }
        ensures self.detached(x)
    {}

    pub(module) lemma ok_range(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i)
        ensures 0 <= self.nodes[i].h && self.nodes[i].h <= self.nodes[0].h && 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int
        ensures 0 <= self.nodes[i].off && 0 <= self.nodes[i].sz && self.nodes[i].off + self.nodes[i].sz <= self.gk.len()
    {}

    pub(module) lemma up_root(self: &Model<E, K, V>, i: int)
        requires i == 0 && 0 < self.nodes.len() && self.nodes[i].par == -1
        ensures self.up_ok(i)
    {}

    pub(module) lemma leaf_run(self: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i) && self.nodes[i].h == 0
        ensures self.nodes[i].sz == self.nodes[i].len && self.nodes[i].keys.len() == self.nodes[i].len && 0 <= self.nodes[i].off && self.nodes[i].off + self.nodes[i].sz <= self.gk.len()
        ensures self.nodes[i].len <= CAPACITY as int && forall j in 0..self.nodes[i].len {
            self.gk[self.nodes[i].off + j] == self.nodes[i].keys[j]
        }
    {
        self.leaf_of(i);
        assert self.leaf_keys(i) by {};
    }

    pub(module) lemma root_par(self: &Model<E, K, V>)
        requires self.model_wf() && self.nodes.len() > 0
        ensures self.nodes[0].par == -1 && 0 <= self.nodes[0].h
    {
        self.wf_at(0);
        assert self.up_ok(0) by {};
    }

    pub(module) lemma next_vals(self: &Model<E, K, V>, i: int, e: int, c: int, d: int, oc: int, sc: int, t: int, x: E)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e < self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len && self.nodes[i].ch[e] == c && self.nodes[i].ch[e + 1] == d
        requires 0 <= c && c < self.nodes.len() && 0 <= d && d < self.nodes.len() && self.nodes[c].off == oc && self.nodes[c].sz == sc && t == oc + sc
        requires self.nodes[d].off == t + 1 && 0 <= t && t < self.nodes[i].off + self.nodes[i].sz && t < self.gk.len()
        requires self.gk[t] == x && self.nodes[i].keys[e] == x
        ensures self.child_next(i, e) && self.child_step(i, e)
    {}

    pub(module) lemma wf_of_oks(self: &Model<E, K, V>)
        requires forall i in 0..self.nodes.len() { trigger(self.model_ok(i)) }
        ensures self.model_wf()
    {}

    pub(module) lemma kid_lens(self: &Model<E, K, V>, l: int, r: int)
        requires self.model_wf() && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len() && self.nodes[l].h > 0 && self.nodes[r].h > 0
        ensures self.nodes[l].ch.len() == self.nodes[l].len + 1 && self.nodes[l].edge.len() == self.nodes[l].len + 1
        ensures self.nodes[r].ch.len() == self.nodes[r].len + 1 && self.nodes[r].edge.len() == self.nodes[r].len + 1
    {
        assert self.model_ok(l) && self.model_ok(r) by {};
    }

    pub(module) lemma par_range(self: &Model<E, K, V>, i: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len()
        ensures i == 0 && self.nodes[i].par == -1 || i != 0 && 0 <= self.nodes[i].par && self.nodes[i].par < self.nodes.len() && 0 <= self.nodes[i].pidx && self.nodes[i].pidx < self.nodes[self.nodes[i].par].ch.len()
        ensures i != 0 ==> self.nodes[self.nodes[i].par].h == self.nodes[i].h + 1
    {
        assert self.model_ok(i) by {};
    }

    pub(module) lemma par_not_kid(self: &Model<E, K, V>, p: int, l: int, r: int)
        requires self.model_wf() && 0 <= p && p < self.nodes.len() && 0 <= l && l < self.nodes.len() && 0 <= r && r < self.nodes.len()
        requires self.nodes[l].h == self.nodes[p].h - 1 && self.nodes[r].h == self.nodes[p].h - 1
        ensures self.nodes[p].par != l && self.nodes[p].par != r
    {
        self.par_range(p);
    }

    pub(module) lemma keys_len(self: &Model<E, K, V>, i: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len()
        ensures self.nodes[i].keys.len() == self.nodes[i].len && 0 <= self.nodes[i].len && self.nodes[i].len <= CAPACITY as int && self.nodes[i].h >= 0
    {
        assert self.model_ok(i) by {};
    }

    pub(module) lemma ok_parts(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= e && e <= self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].edge.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        requires self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e)
        ensures self.child_ok(i, e)
    {}

    pub(module) lemma step_last(self: &Model<E, K, V>, i: int, e: int)
        requires 0 <= i && i < self.nodes.len() && 0 <= self.nodes[i].len && e == self.nodes[i].len
        requires self.nodes[i].ch.len() == self.nodes[i].len + 1 && self.nodes[i].keys.len() == self.nodes[i].len
        ensures self.child_step(i, e)
    {}

    pub(module) lemma leaf_same(self: &Model<E, K, V>, m1: &Model<E, K, V>, s: int, i: int)
        requires 0 <= s && s < self.nodes.len() && 0 <= i && i < m1.nodes.len()
        requires self.model_ok(s) && self.nodes[s].h == 0 && m1.gk == self.gk && m1.nodes[i].len == self.nodes[s].len && m1.nodes[i].keys == self.nodes[s].keys
        requires m1.nodes[i].off == self.nodes[s].off && m1.nodes[i].sz == self.nodes[s].sz
        ensures m1.leaf_ok(i)
    {
        self.leaf_run(s);
        assert forall j in 0..m1.nodes[i].len { m1.gk[m1.nodes[i].off + j] == m1.nodes[i].keys[j] } by {};
        m1.leaf_intro(i);
    }

    pub(module) lemma leaf_push(self: &Model<E, K, V>, m1: &Model<E, K, V>, s: int, i: int, x: E)
        requires 0 <= s && s < self.nodes.len() && 0 <= i && i < m1.nodes.len()
        requires self.model_ok(s) && self.nodes[s].h == 0 && m1.gk == self.gk.push(x) && m1.nodes[i].len == self.nodes[s].len && m1.nodes[i].keys == self.nodes[s].keys
        requires m1.nodes[i].off == self.nodes[s].off && m1.nodes[i].sz == self.nodes[s].sz
        ensures m1.leaf_ok(i)
    {
        self.leaf_run(s);
        assert forall j in 0..m1.nodes[i].len { m1.gk[m1.nodes[i].off + j] == m1.nodes[i].keys[j] } by {};
        m1.leaf_intro(i);
    }

    pub(module) lemma ok_up(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int)
        requires 0 <= i && i < self.nodes.len() && self.model_ok(i) && m1.up_ok(i)
        requires self.same_ptrs_hs(m1) && m1.gk == self.gk
        requires m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        requires self.nodes[i].h > 0 ==> forall e in 0..self.nodes[i].len + 1 {
            e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
        }
        ensures m1.model_ok(i)
    {
        self.same_ptrs_hs_at(m1, 0);
        self.same_ptrs_hs_at(m1, i);
        if self.nodes[i].h == 0 {
            self.leaf_same(m1, i, i);
            m1.model_intro_leaf(i);
        } else {
            self.inner_at(i);
            self.kept_edges(m1, i, self.nodes[i].len + 1);
            m1.inner_intro(i);
            m1.model_intro_inner(i);
        }
    }

    pub(module) lemma kept_edges(self: &Model<E, K, V>, m1: &Model<E, K, V>, i: int, q: int)
        requires 0 <= i && i < self.nodes.len() && self.inner_ok(i) && 0 <= q && q <= self.nodes[i].len + 1
        requires self.same_ptrs_hs(m1) && m1.gk == self.gk
        requires m1.nodes[i].len == self.nodes[i].len && m1.nodes[i].keys == self.nodes[i].keys && m1.nodes[i].ch == self.nodes[i].ch && m1.nodes[i].edge == self.nodes[i].edge
        requires m1.nodes[i].off == self.nodes[i].off && m1.nodes[i].sz == self.nodes[i].sz
        requires forall e in 0..self.nodes[i].len + 1 {
            e >= self.nodes[i].ch.len() || self.nodes[i].ch[e] < 0 || self.nodes[i].ch[e] >= self.nodes.len() || m1.nodes[self.nodes[i].ch[e]].off == self.nodes[self.nodes[i].ch[e]].off && m1.nodes[self.nodes[i].ch[e]].sz == self.nodes[self.nodes[i].ch[e]].sz && m1.nodes[self.nodes[i].ch[e]].par == self.nodes[self.nodes[i].ch[e]].par && m1.nodes[self.nodes[i].ch[e]].pidx == self.nodes[self.nodes[i].ch[e]].pidx
        }
        ensures m1.nodes[i].ch.len() == m1.nodes[i].len + 1 && m1.nodes[i].edge.len() == m1.nodes[i].len + 1 && m1.nodes[i].keys.len() == m1.nodes[i].len
        ensures forall e in 0..q { m1.child_ok(i, e) }
        decreases q
    {
        self.same_ptrs_hs_at(m1, i);
        self.child_at(i, 0);
        if q > 0 {
            self.kept_edges(m1, i, q - 1);
            let e = q - 1;
            self.child_at(i, e);
            assert self.child_link(i, e) && self.child_range(i, e) && self.child_step(i, e) by {};
            let c = self.nodes[i].ch[e];
            self.same_ptrs_hs_at(m1, c);
            assert m1.nodes[c].off == self.nodes[c].off && m1.nodes[c].sz == self.nodes[c].sz && m1.nodes[c].par == self.nodes[c].par && m1.nodes[c].pidx == self.nodes[c].pidx by {};
            assert m1.child_link(i, e) by {};
            assert m1.child_range(i, e) by {};
            if e < self.nodes[i].len {
                assert self.child_next(i, e) by {};
                self.child_at(i, e + 1);
                let d = self.nodes[i].ch[e + 1];
                assert m1.nodes[d].off == self.nodes[d].off by {};
                assert m1.child_next(i, e) by {};
            }
            assert m1.child_ok(i, e) by {};
        }
    }

    @opaque
    pub(module) spec fn drop_rel(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int) bool {
        let n = self.nodes.len();
        if x <= 0 || x >= n || m1.nodes.len() != n - 1 {
            return false;
        }
        return m1.gk == self.gk && forall i in 0..n - 1 {
            m1.nodes[i].ptr == self.nodes[src(i, x, n)].ptr && m1.nodes[i].h == self.nodes[src(i, x, n)].h && m1.nodes[i].len == self.nodes[src(
                i,
                x,
                n,
            )].len && m1.nodes[i].keys == self.nodes[src(i, x, n)].keys && m1.nodes[i].edge == self.nodes[src(i, x, n)].edge && m1.nodes[i].off == self.nodes[src(
                i,
                x,
                n,
            )].off && m1.nodes[i].sz == self.nodes[src(i, x, n)].sz && m1.nodes[i].pidx == self.nodes[src(i, x, n)].pidx && m1.nodes[i].par == ren(
                self.nodes[src(i, x, n)].par,
                x,
                n,
            ) && ren_all(m1.nodes[i].ch, self.nodes[src(i, x, n)].ch, x, n)
        };
    }

    pub(module) lemma drop_get(self: &Model<E, K, V>, m1: &Model<E, K, V>, x: int, i: int, s: int)
        requires self.drop_rel(m1, x) && 0 <= i && i < self.nodes.len() - 1 && s == src(i, x, self.nodes.len())
        ensures 0 < x && x < self.nodes.len() && m1.nodes.len() == self.nodes.len() - 1 && m1.gk == self.gk
        ensures 0 <= s && s < self.nodes.len() && s != x
        ensures m1.nodes[i].ptr == self.nodes[s].ptr && m1.nodes[i].h == self.nodes[s].h && m1.nodes[i].len == self.nodes[s].len && m1.nodes[i].keys == self.nodes[s].keys
        ensures m1.nodes[i].edge == self.nodes[s].edge && m1.nodes[i].off == self.nodes[s].off && m1.nodes[i].sz == self.nodes[s].sz && m1.nodes[i].pidx == self.nodes[s].pidx
        ensures m1.nodes[i].par == ren(self.nodes[s].par, x, self.nodes.len()) && ren_all(
            m1.nodes[i].ch,
            self.nodes[s].ch,
            x,
            self.nodes.len(),
        )
    {}

    pub(module) spec fn detached(self: &Model<E, K, V>, x: int) bool {
        return 0 <= x && x < self.nodes.len() && self.nodes[x].par == -1 && forall i in 0..self.nodes.len() {
            i == x || self.nodes[i].par != x
        };
    }

    pub(module) spec fn wf_but(self: &Model<E, K, V>, x: int) bool {
        return forall i in 0..self.nodes.len() { i == x || trigger(self.model_ok(i)) };
    }

    pub(module) spec fn split_mid(self: &Model<E, K, V>, c: int, s: int) int {
        if c < 0 || c >= self.nodes.len() {
            return 0;
        }
        if self.nodes[c].h == 0 {
            return self.nodes[c].off + s;
        }
        if s < 0 || s >= self.nodes[c].ch.len() {
            return 0;
        }
        let x = self.nodes[c].ch[s];
        if x < 0 || x >= self.nodes.len() {
            return 0;
        }
        return self.nodes[x].off + self.nodes[x].sz;
    }

    pub(module) lemma mid_inner(self: &Model<E, K, V>, c: int, s: int)
        requires 0 <= c && c < self.nodes.len() && self.nodes[c].h != 0 && 0 <= s && s < self.nodes[c].ch.len()
        requires 0 <= self.nodes[c].ch[s] && self.nodes[c].ch[s] < self.nodes.len()
        ensures self.split_mid(c, s) == self.nodes[self.nodes[c].ch[s]].off + self.nodes[self.nodes[c].ch[s]].sz
    {}

    pub(module) lemma anc_range(self: &Model<E, K, V>, i: int, g: int, d: int)
        requires self.model_wf() && 0 <= i && i < self.nodes.len() && 0 <= g && g < self.nodes.len()
        requires self.anc(i, g, d)
        ensures self.nodes[i].off <= self.nodes[g].off && self.nodes[g].off + self.nodes[g].sz <= self.nodes[i].off + self.nodes[i].sz
        decreases d
    {
        if i != g {
            let q = self.nodes[g].par;

            self.wf_at(g);
            assert d > 0 && self.anc(i, q, d - 1) by {};
            assert q == i || 0 <= q && q < self.nodes.len() by {};
            assert g != 0 by {
                self.wf_at(0);
            };

            assert self.up_ok(g) && self.nodes[g].h >= 0 by {};
            assert self.nodes[q].h == self.nodes[g].h + 1 by {};
            self.wf_at(q);
            assert self.nodes[q].ch.len() == self.nodes[q].len + 1 && self.nodes[q].edge.len() == self.nodes[q].len + 1 && self.nodes[q].keys.len() == self.nodes[q].len by {};
            let e = self.nodes[g].pidx;
            assert 0 <= e && e < self.nodes[q].ch.len() && self.nodes[q].ch[e] == g by {};
            self.inner_at(q);
            self.child_at(q, e);
            assert self.nodes[q].off <= self.nodes[g].off && self.nodes[g].off + self.nodes[g].sz <= self.nodes[q].off + self.nodes[q].sz by {};
            self.anc_range(i, q, d - 1);
        }
    }
}
