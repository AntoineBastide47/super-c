// BTreeMap public API, entries, iterators, ranges, and trait implementations.
import std::collections::btree::core as *;
import std::collections::btree::model_core as *;
import std::collections::btree::model_rebalance as *;
import std::collections::btree::model_split as *;
import std::collections::btree::insert as *;
import std::collections::btree::remove as *;
import std::collections::btree::rebalance as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

/// Ordered map from keys `K` to values `V` backed by an order-8 B-tree allocated through `A`.
///
/// Keys are unique under `K::cmp` and iterated in strictly ascending order.
///
/// ```superc
/// # import std::collections::btree as *;
/// # fn main() i32 {
/// let mut m = BTreeMap::<i32, i32>::new();
/// m.insert(20, 2);
/// m.insert(10, 1);
/// m.insert(30, 3);
/// assert(*m.get(&20).unwrap() == 2);
/// assert(m.pop_first() == Some((10, 1)));
/// assert(m.len() == 2);
/// # return 0;
/// # }
/// ```
pub struct BTreeMap<K: Ord, V, A: Allocator = Global>
    invariant sorted_kv::<K, V>(self.m.gk)
    invariant self.len == 0 == (self.root.bits == 0) && self.root.bits == 0 == (self.m.nodes.len() == 0)
    invariant self.m.gk.len() == self.len as int
    invariant self.m.nodes.len() == 0 || self.m.nodes[0].ptr == node_at::<K, V>(self.root.bits) && self.m.nodes[0].h == self.height as int && self.m.nodes[0].par == -1 && self.m.nodes[0].off == 0 && self.m.nodes[0].sz == self.len as int && (self.root.bits & 1) == 1 == (self.height == 0)
    invariant forall i in 0..self.m.nodes.len() { trigger(self.node_held(i)) }
    invariant self.m.model_wf()
    invariant self.m.filled(-1)
{
    root: Edge<K, V, A>,
    height: usize,
    len: usize,
    alloc: A,
    ghost m: Model<(K, V), K, V>,
}

extend<K: Ord, V, A: Allocator> BTreeMap<K, V, A> {
    /// Logical dictionary of key-value pairs for verification specs.
    pub spec fn view(self: &BTreeMap<K, V, A>) Dict<K, V> {
        return dict_of::<K, V>(self.m.gk);
    }

    /// Creates an empty map backed by `alloc` without allocating.
    pub const fn new_in(alloc: A) BTreeMap<K, V, A>
        ensures |r| r.m.gk.len() == 0 && r.view().len() == 0
        panics if false
    {
        let mut b = BTreeMap::<K, V, A> { root: Edge::<K, V, A> { bits: 0 }, height: 0, len: 0, alloc: alloc };
        ghost b.m = Model::<(K, V), K, V>::empty();
        wf_none::<K, V>(&b.m);
        dict_len::<K, V>(b.m.gk);
        return b;
    }

    /// Logical sequence of `(key, value)` entries in strictly ascending key order for verification specs.
    pub spec fn entries(self: &BTreeMap<K, V, A>) Seq<(K, V)> {
        return self.m.gk;
    }

    pub(module) spec fn raw_len(self: &BTreeMap<K, V, A>) usize {
        return self.len;
    }

    /// Returns the number of entries in the map.
    pub const fn len(self: &BTreeMap<K, V, A>) usize
        ensures |r| r as int == self.view().len()
        panics if false
    {
        dict_len::<K, V>(self.m.gk);
        return self.len;
    }

    /// Returns `true` when the map contains no entries.
    pub const fn is_empty(self: &BTreeMap<K, V, A>) bool
        ensures |r| r == (self.view().len() == 0)
        panics if false
    {
        dict_len::<K, V>(self.m.gk);
        return self.len == 0;
    }

    /// Returns a reference to the value for `key`, or `None` if absent.
    ///
    /// Complexity: O(log n).
    pub fn get(self: &BTreeMap<K, V, A>, key: &K) Option<&V>
        ensures |r| r.is_some() == self.view().has(*key)
        panics if false
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, *key);
            return None;
        }
        let (found, node, idx, _) = self.find(key);
        self.has_at(found, node, idx, key);
        if found {
            return Some(node.val_ref(idx));
        }
        return None;
    }

    /// Returns a mutable reference to the value for `key`, or `None` if absent.
    ///
    /// Complexity: O(log n).
    pub fn get_mut(self: &mut BTreeMap<K, V, A>, key: &K) Option<&mut V>
        ensures |r| r.is_some() == old(self.view()).has(*key)
        panics if false
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, *key);
            return None;
        }
        let (found, node, idx, _) = self.find(key);
        self.has_at(found, node, idx, key);
        if found {
            return Some(node.val_mut(idx));
        }
        return None;
    }

    /// Returns references to the stored key and value matching `key`, or `None` if absent.
    ///
    /// Complexity: O(log n).
    pub fn get_key_value(self: &BTreeMap<K, V, A>, key: &K) Option<(&K, &V)>
        ensures |r| r.is_some() == self.view().has(*key)
        panics if false
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, *key);
            return None;
        }
        let (found, node, idx, _) = self.find(key);
        self.has_at(found, node, idx, key);
        if found {
            return Some((node.key_ref(idx), node.val_ref(idx)));
        }
        return None;
    }

    /// Frees every entry and deallocates all tree nodes.
    ///
    /// Complexity: O(n).
    pub const fn clear(self: &mut BTreeMap<K, V, A>)
        ensures self.entries().len() == 0 && self.view().len() == 0
        panics if false
    {
        let _ = self.drain();
        dict_len::<K, V>(self.m.gk);
    }

    /// Returns references to the smallest key and its value, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub const fn first_key_value(self: &BTreeMap<K, V, A>) Option<(&K, &V)>
        ensures |r| r.is_some() == self.entries().len() > 0
        panics if false
    {
        if self.root.bits == 0 {
            return None;
        }
        let n = self.root_node().first_leaf(self.height);
        return Some((n.key_ref(0), n.val_ref(0)));
    }

    /// Returns references to the largest key and its value, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub const fn last_key_value(self: &BTreeMap<K, V, A>) Option<(&K, &V)>
        ensures |r| r.is_some() == self.entries().len() > 0
        panics if false
    {
        if self.root.bits == 0 {
            return None;
        }
        self.m.wf_at(0);
        self.links();
        last_ok::<K, V>(&self.m, 0);
        let n = self.root_node().last_leaf(self.height);
        ghost let q = raw_gi(n);
        self.m.fill_at(-1, q);
        link_at::<K, V>(&self.m, q);
        let i = n.len() - 1;
        return Some((n.key_ref(i), n.val_ref(i)));
    }

    /// Returns `true` if the map contains a key equivalent to `key`.
    ///
    /// Complexity: O(log n).
    pub fn contains_key(self: &BTreeMap<K, V, A>, key: &K) bool
        ensures |r| r == self.view().has(*key)
        panics if false
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, *key);
            return false;
        }
        let (found, node, idx, _) = self.find(key);
        self.has_at(found, node, idx, key);
        return found;
    }

    /// Inserts `key` and `value`, returning the previous value if an equivalent key was present.
    ///
    /// On replacement, the existing stored key is kept and the passed `key` is freed.
    /// Panics: if `len == usize::MAX` when inserting a new key.
    /// Complexity: O(log n).
    pub fn insert(self: &mut BTreeMap<K, V, A>, key: K, value: V) Option<V>
        ensures self.view() == old(self.view()).insert(key, value)
        ensures |r| r.is_some() == old(self.view()).has(key)
        ensures self.len as int <= old(self.len) as int + 1
        panics if self.len == usize::MAX
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, key);
            self.insert_root(key, value);
            return None;
        }
        let (found, node, idx, _) = self.find(&key);
        self.has_at(found, node, idx, &key);
        if found {
            insert_equiv::<K, V>(dict_of::<K, V>(self.m.gk), key, self.m.nodes[raw_gi(node)].keys[idx as int].0, value);
            let v = self.set_val(node, idx, value);
            return Some(v);
        }
        if self.len == usize::MAX {
            panic("BTreeMap: the length overflows");
        }
        let n1 = self.len + 1;
        if node.len() < CAPACITY {
            self.insert_room(node, idx, key, value, n1);
        } else {
            self.insert_full(node, idx, key, value, n1);
        }
        return None;
    }

    /// Removes the entry matching `key`, freeing the stored key and returning its value, or `None` if absent.
    ///
    /// Complexity: O(log n).
    pub fn remove(self: &mut BTreeMap<K, V, A>, key: &K) Option<V>
        ensures self.view() == old(self.view()).remove(*key)
        ensures |r| r.is_some() == old(self.view()).has(*key)
        ensures |r| old(self.view()).has(*key) ==> r == Some(old(self.view()).get(*key))
        panics if false
    {
        return switch self.remove_entry(key) {
            Some((_, v)) => Some(v),
            None => None,
        };
    }

    /// Removes and returns the stored `(key, value)` pair matching `key`, or `None` if absent.
    ///
    /// Complexity: O(log n).
    pub fn remove_entry(self: &mut BTreeMap<K, V, A>, key: &K) Option<(K, V)>
        ensures self.view() == old(self.view()).remove(*key)
        ensures |r| r.is_some() == old(self.view()).has(*key)
        ensures |r| old(self.view()).has(*key) ==> exists i in 0..old(self.entries()).len() {
            K::equiv(key, &old(self.entries())[i].0) && r == Some(old(self.entries())[i]) && old(self.view()).get(*key) == old(self.entries())[i].1
        }
        panics if false
    {
        if self.len == 0 {
            dict_none::<K, V>(self.m.gk, *key);
            assert old(self.view()).remove(*key) == old(self.view()) by {};
            return None;
        }
        let (found, node, idx, h) = self.find(key);
        self.has_at(found, node, idx, key);
        if !found {
            assert old(self.view()).remove(*key) == old(self.view()) by {};
            return None;
        }
        ghost let g = raw_gi(node);
        pos_ok::<K, V>(&self.m, g, idx as int);
        dict_rm::<K, V>(self.m.gk, key_pos::<K, V>(&self.m, g, idx as int), *key);
        let r = self.remove_kv(node, idx, h);
        return Some(r);
    }

    /// Removes and returns the entry with the smallest key, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub fn pop_first(self: &mut BTreeMap<K, V, A>) Option<(K, V)>
        ensures |r| old(self.entries()).len() > 0 ==> r == Some(old(self.entries())[0]) && self.entries() == old(self.entries()).skip(
            1,
        )
        ensures |r| old(self.entries()).len() == 0 ==> r.is_none() && self.entries() == old(self.entries())
        panics if false
    {
        if self.root.bits == 0 {
            return None;
        }
        self.m.wf_at(0);
        held_links::<K, V, A>(&self.m);
        first_ok::<K, V>(&self.m, 0);
        let n = self.root_node().first_leaf(self.height);
        ghost let q = raw_gi(n);
        self.m.fill_at(-1, q);
        pos_ok::<K, V>(&self.m, q, 0);
        ghost let gk0 = self.m.gk;
        assert self.rank_at(n, 0) == 0 by {};
        let r = self.remove_kv(n, 0, 0);
        del_at::<(K, V)>(gk0, 0);
        assert del::<(K, V)>(gk0, 0) == gk0.skip(1) by {};
        return Some(r);
    }

    /// Removes and returns the entry with the largest key, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub fn pop_last(self: &mut BTreeMap<K, V, A>) Option<(K, V)>
        ensures |r| old(self.entries()).len() > 0 ==> r == Some(old(self.entries())[old(self.entries()).len() - 1]) && self.entries() == old(self.entries()).take(
            old(self.entries()).len() - 1,
        )
        ensures |r| old(self.entries()).len() == 0 ==> r.is_none() && self.entries() == old(self.entries())
        panics if false
    {
        if self.root.bits == 0 {
            return None;
        }
        self.m.wf_at(0);
        held_links::<K, V, A>(&self.m);
        last_ok::<K, V>(&self.m, 0);
        let n = self.root_node().last_leaf(self.height);
        ghost let q = raw_gi(n);
        self.m.fill_at(-1, q);
        link_at::<K, V>(&self.m, q);
        self.m.leaf_facts(q);
        pos_ok::<K, V>(&self.m, q, self.m.nodes[q].len - 1);
        ghost let gk0 = self.m.gk;
        assert self.rank_at(n, n.len() - 1) == gk0.len() - 1 by {};
        let r = self.remove_kv(n, n.len() - 1, 0);
        del_at::<(K, V)>(gk0, gk0.len() - 1);
        assert del::<(K, V)>(gk0, gk0.len() - 1) == gk0.take(gk0.len() - 1) by {};
        return Some(r);
    }

    /// Moves all entries from `other` into `self`, leaving `other` empty.
    ///
    /// For keys present in both maps, `self`'s stored key is kept and `other`'s value replaces the old value.
    /// Complexity: O(n + m) merge, or O(m log(n + m)) when `other` is small relative to `self`.
    pub fn append(self: &mut BTreeMap<K, V, A>, other: &mut BTreeMap<K, V, A>) {
        if other.len == 0 {
            return;
        }
        let d = other.drain();
        self.take_all(d);
    }

    /// Inserts all `(key, value)` pairs yielded by `iter` using [`BTreeMap::insert`].
    ///
    /// Complexity: O(k log(n + k)) for `k` yielded pairs.
    pub fn extend_from<I: Iterator<(K, V)>>(self: &mut BTreeMap<K, V, A>, iter: I) {
        let mut it = iter;
        while let Some((k, v)) = it.next() {
            self.insert(k, v);
        }
    }

    /// Verifies all B-tree structural invariants and returns the tree height.
    ///
    /// Panics: if node occupancy, key ordering, parent links, leaf depth, or `len` is corrupted.
    /// Complexity: O(n).
    pub fn check_invariants(self: &BTreeMap<K, V, A>) usize {
        if self.root.bits == 0 {
            assert(self.len == 0, "BTreeMap: a map without nodes has elements");
            assert(self.height == 0, "BTreeMap: a map without nodes has a height");
            return 0;
        }
        assert(self.root_node().parent() == null, "BTreeMap: the root has a parent");
        let n = check_node::<K, V>(self.root_node(), self.height, Option::<&K>::None, Option::<&K>::None, true);
        assert(n == self.len, "BTreeMap: len differs from the element count");
        return self.height;
    }

    /// Returns a double-ended borrowing iterator over `(&K, &V)` pairs in ascending key order.
    pub const fn iter(self: &BTreeMap<K, V, A>) BTreeIter<K, V>
        ensures |r| r.len == self.len
    {
        return BTreeIter::<K, V> { gaps: self.gaps_all(), len: self.len };
    }

    /// Returns a double-ended iterator over `(&K, &mut V)` pairs in ascending key order.
    pub const fn iter_mut(self: &mut BTreeMap<K, V, A>) BTreeIterMut<K, V>
        ensures |r| r.len == self.len
    {
        return BTreeIterMut::<K, V> { gaps: self.gaps_all(), len: self.len };
    }

    /// Returns a double-ended borrowing iterator over keys in ascending order.
    pub const fn keys(self: &BTreeMap<K, V, A>) BTreeKeys<K, V>
        ensures |r| r.it.len == self.len
    {
        return BTreeKeys::<K, V> { it: self.iter() };
    }

    /// Returns a double-ended borrowing iterator over values in ascending key order.
    pub const fn values(self: &BTreeMap<K, V, A>) BTreeValues<K, V>
        ensures |r| r.it.len == self.len
    {
        return BTreeValues::<K, V> { it: self.iter() };
    }

    /// Returns a double-ended mutably borrowing iterator over values in ascending key order.
    pub const fn values_mut(self: &mut BTreeMap<K, V, A>) BTreeValuesMut<K, V>
        ensures |r| r.it.len == self.len
    {
        return BTreeValuesMut::<K, V> { it: self.iter_mut() };
    }

    /// Looks up `key` once and returns a [`BTreeEntry`] for in-place inspection, mutation, or insertion.
    ///
    /// Complexity: O(log n).
    pub fn entry(self: &mut BTreeMap<K, V, A>, key: K) BTreeEntry<K, V, A> {
        if self.len == 0 {
            let mut e = BTreeVacantEntry::<K, V, A> { map: self, key: key, leaf: null, idx: 0 };
            ghost e.g = 0;
            return Vacant(e);
        }
        let (found, node, idx, h) = self.find(&key);
        ghost let g = raw_gi(node);
        if found {
            let mut e = BTreeOccupiedEntry::<K, V, A> { map: self, node: node, idx: idx, height: h };
            ghost e.g = g;
            return Occupied(e);
        }
        let mut e = BTreeVacantEntry::<K, V, A> { map: self, key: key, leaf: node, idx: idx };
        ghost e.g = g;
        return Vacant(e);
    }

    /// Retains only entries for which `pred` returns `true` in ascending key order, freeing rejected entries.
    ///
    /// Complexity: O(n) predicate calls plus O(log n) per removal.
    pub fn retain<F: fn(&K, &mut V) bool>(self: &mut BTreeMap<K, V, A>, pred: F)
        ensures self.len <= old(self.len)
    {
        if self.len == 0 {
            return;
        }
        let total = self.len;
        let rule = KeepIf::<F> { f: pred };
        let mut g = self.walk();
        for t in 0..total
            invariant self.walk_at(&g) && 0 <= g.frank && g.frank <= t as int && g.frank + (total as int - t as int) == self.len as int
        {
            let (g1, n, i) = self.step(g);
            ghost let q = g1.kn;
            assert self.node_held(q) by {};
            assert raw_gi(n) == q by {};
            ghost let m_pre = self.m;
            pos_ok::<K, V>(&m_pre, q, i as int);
            sorted_one::<K, V>(m_pre.gk, key_pos::<K, V>(&m_pre, q, i as int), g.frank);
            let keep = self.pred_at(n, i, &rule);
            m_pre.same_layout_at(&self.m, q);
            m_pre.same_layout_at(&self.m, g1.fleaf);
            m_pre.same_layout_at(&self.m, g.fleaf);
            pos_same::<K, V>(&m_pre, &self.m, q, i as int);
            if keep {
                assert self.walk_at(&g1) && g1.frank + (total as int - t as int - 1) == self.len as int by {};
                g = g1;
            } else {
                assert self.node_held(q) by {};
                assert raw_gi(n) == q by {};
                let h = self.node_height(n);
                pos_ok::<K, V>(&self.m, q, i as int);
                let (_kv, r) = self.remove_kv_gap(n, i, h, g, true);
                g = r;
                if self.len == 0 {
                    return;
                }
            }
        }
    }

    /// Returns a double-ended iterator over entries whose keys fall between `lo` and `hi` in ascending order.
    ///
    /// Panics: if `lo` exceeds `hi`, or if both bounds are `Excluded` for equivalent keys.
    /// Complexity: O(log n) to construct; amortized O(1) per step.
    pub fn range<'s>(self: &'s BTreeMap<K, V, A>, lo: Bound<&K>, hi: Bound<&K>) BTreeRange<'s, K, V> {
        return BTreeRange::<K, V> { gaps: self.range_gaps(lo, hi) };
    }
}

extend<K: Ord, V, A: Allocator + Default> BTreeMap<K, V, A> {
    /// Creates an empty map on the default allocator without allocating.
    pub const fn new() BTreeMap<K, V, A>
        ensures |r| r.m.gk.len() == 0 && r.view().len() == 0
        panics if false
    {
        return BTreeMap::<K, V, A>::new_in(A::default());
    }
}

extend<K: Ord, V, A: Allocator> BTreeMap<K, V, A> as Free {
    /// Frees every entry and deallocates all tree nodes.
    pub fn free(self: &mut BTreeMap<K, V, A>) {
        self.clear();
    }
}

extend<K: Ord + Clone, V: Clone, A: Allocator> BTreeMap<K, V, A> as Clone {
    /// Deep-clones all entries into a new B-tree with full nodes using the same allocator handle.
    pub fn clone(self: &BTreeMap<K, V, A>) BTreeMap<K, V, A> {
        let mut out = Builder::<K, V, A>::new_in(self.alloc);
        if self.len == 0 {
            return out.finish();
        }
        let mut a = self.walk();
        for r in 0..self.len
            invariant self.walk_at(&a) && a.frank == r as int && out.m.gk.len() == r as int
            invariant forall j in 0..r as int { clone_keeps(&self.m.gk[j].0, &out.m.gk[j].0) }
            invariant forall j in 0..r as int { clone_keeps(&self.m.gk[j], &out.m.gk[j]) }
        {
            let (a1, na, ia) = self.step(a);
            a = a1;
            self.slot_rank(a.kn, ia as int);
            let k = (&unsafe na.keys()[ia]).clone();
            self.slot_rank(a.kn, ia as int);
            assert clone_keeps(&self.m.gk[r as int].0, &k) by {};
            let v = (&unsafe na.vals()[ia]).clone();
            self.slot_rank(a.kn, ia as int);
            assert clone_keeps(&self.m.gk[r as int].1, &v) by {};
            if r > 0 {
                assert sorted_kv::<K, V>(self.m.gk) by {};
                K::less_equiv(&out.m.gk[r as int - 1].0, &self.m.gk[r as int - 1].0, &self.m.gk[r as int].0);
                K::less_equiv(&k, &self.m.gk[r as int].0, &out.m.gk[r as int - 1].0);
            }
            out.push_last(k, v);
            assert clone_keeps(&self.m.gk[r as int].0, &out.m.gk[r as int].0) by {};
        }
        return out.finish();
    }
}

extend<K: Ord, V: Eq, A: Allocator> BTreeMap<K, V, A> as Eq {
    pub(module) spec fn equiv(self: &BTreeMap<K, V, A>, other: &BTreeMap<K, V, A>) bool {
        return seq_equiv(self.m.gk, other.m.gk);
    }

    pub(module) lemma equiv_refl(a: &BTreeMap<K, V, A>) {
        seq_equiv_refl(a.m.gk);
    }

    pub(module) lemma equiv_sym(a: &BTreeMap<K, V, A>, b: &BTreeMap<K, V, A>) {
        seq_equiv_sym(a.m.gk, b.m.gk);
    }

    pub(module) lemma equiv_trans(a: &BTreeMap<K, V, A>, b: &BTreeMap<K, V, A>, c: &BTreeMap<K, V, A>) {
        seq_equiv_trans(a.m.gk, b.m.gk, c.m.gk);
    }

    /// Returns `true` when both maps have the same length and equal `(key, value)` pairs in ascending order.
    pub fn eq(self: &BTreeMap<K, V, A>, other: &BTreeMap<K, V, A>) bool {
        if self.len != other.len {
            return false;
        }
        if self.len == 0 {
            return true;
        }
        let mut a = self.walk();
        let mut b = other.walk();
        pairs_equiv_nil::<K, V>(self.m.gk, other.m.gk);
        for r in 0..self.len
            invariant self.walk_at(&a) && other.walk_at(&b) && a.frank == r as int && b.frank == r as int
            invariant pairs_equiv::<K, V>(self.m.gk, other.m.gk, r as int)
        {
            let (a1, na, ia) = self.step(a);
            let (b1, nb, ib) = other.step(b);
            a = a1;
            b = b1;
            self.slot_rank(a.kn, ia as int);
            other.slot_rank(b.kn, ib as int);
            let ka = (&unsafe na.keys()[ia]).cmp(&unsafe nb.keys()[ib]) == 0;
            let va = &unsafe na.vals()[ia];
            let vb = &unsafe nb.vals()[ib];
            let same = ka && va.eq(vb);
            self.slot_rank(a.kn, ia as int);
            other.slot_rank(b.kn, ib as int);
            if !same {
                pairs_differ::<K, V>(self.m.gk, other.m.gk, r as int);
                return false;
            }
            pairs_equiv_push::<K, V>(self.m.gk, other.m.gk, r as int);
        }
        assert self.m.gk.len() == self.len as int && other.m.gk.len() == self.len as int by {};
        assert pairs_equiv::<K, V>(self.m.gk, other.m.gk, self.len as int) by {};
        pairs_equiv_all::<K, V>(self.m.gk, other.m.gk);
        return true;
    }
}

extend<K: Ord, V, A: Allocator + Default> BTreeMap<K, V, A> as Default {
    /// Creates an empty map on the default allocator.
    pub const fn default() BTreeMap<K, V, A> {
        return BTreeMap::<K, V, A>::new();
    }
}

extend<K: Ord + Clone, V: Clone, A: Allocator + Default> BTreeMap<K, V, A> as From<[](K, V)> {
    /// Builds a map by cloning pairs from `value`, using O(n) bulk loading if keys are strictly increasing.
    pub fn from(value: [](K, V)) BTreeMap<K, V, A> {
        let n = value.len();
        let mut sorted = true;
        for i in 1..n
            invariant sorted
            invariant forall j in 1..i as int { K::less(&value.view()[j - 1].0, &value.view()[j].0) }
        {
            if value.at(i - 1)._0.cmp(&value.at(i)._0) >= 0 {
                sorted = false;
                break;
            }
        }
        if sorted {
            let mut out = Builder::<K, V, A>::new_in(A::default());
            for i in 0..n
                invariant out.m.gk.len() == i as int
                invariant forall j in 1..n as int { K::less(&value.view()[j - 1].0, &value.view()[j].0) }
                invariant i == 0 || K::equiv(&out.m.gk[i as int - 1].0, &value.view()[i as int - 1].0)
            {
                let pair = value.at(i);
                let k = pair._0.clone();
                let v = pair._1.clone();
                assert clone_keeps(&value.view()[i as int].0, &k) by {};
                if i > 0 {
                    K::less_equiv(&out.m.gk[i as int - 1].0, &value.view()[i as int - 1].0, &value.view()[i as int].0);
                    K::less_equiv(&k, &value.view()[i as int].0, &out.m.gk[i as int - 1].0);
                }
                out.push_last(k, v);
            }
            return out.finish();
        }
        let mut out = BTreeMap::<K, V, A>::new();
        for i in 0..n
            invariant out.len as int <= i as int
        {
            let pair = value.at(i);
            out.insert(pair._0.clone(), pair._1.clone());
        }
        return out;
    }
}

extend<K: Ord + Format, V: Format, A: Allocator> BTreeMap<K, V, A> as Format {
    /// Formats entries in ascending key order as `{k0: v0, k1: v1, ...}`.
    pub fn fmt(self: &BTreeMap<K, V, A>) String {
        let mut s = String::from_str("{");
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                s.push_str(", ");
            }
            first = false;
            let ks = k.fmt();
            s.push_string(&ks);
            s.push_str(": ");
            let vs = v.fmt();
            s.push_string(&vs);
        }
        s.push_str("}");
        return s;
    }
}

extend<K: Ord + Hash, V: Hash, A: Allocator> BTreeMap<K, V, A> as Hash {
    pub(module) spec fn hash_chunks(self: &BTreeMap<K, V, A>) Seq<Seq<u8>> {
        return chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len as u64)), self.m.gk, self.m.gk.len());
    }

    pub(module) lemma hash_equiv(a: &BTreeMap<K, V, A>, b: &BTreeMap<K, V, A>) {
        chunks_of_equiv(Seq::<Seq<u8>>::empty().push(le_u64(a.len as u64)), a.m.gk, b.m.gk, a.m.gk.len());
    }

    /// Hashes the entry count followed by each key and value in ascending key order.
    pub fn hash_into<H: Hasher>(self: &BTreeMap<K, V, A>, h: &mut H) {
        ghost let h0 = &old(*h);
        ghost let hd = Seq::<Seq<u8>>::empty().push(le_u64(self.len as u64));
        after_one(h0, le_u64(self.len as u64));
        h.write_u64(self.len as u64);
        if self.len == 0 {
            return;
        }
        let mut g = self.walk();
        for r in 0..self.len
            invariant self.walk_at(&g) && g.frank == r as int
            invariant *h == after_all(h0, chunks_of(hd, self.m.gk, r as int))
        {
            let (g1, n, i) = self.step(g);
            g = g1;
            ghost let c0 = chunks_of(hd, self.m.gk, r as int);
            self.slot_rank(g.kn, i as int);
            let k = &unsafe n.keys()[i];
            after_all_concat(h0, &*h, c0, self.m.gk[r as int].0.hash_chunks());
            k.hash_into(h);
            self.slot_rank(g.kn, i as int);
            assert *k == self.m.gk[r as int].0 by {};
            let v = &unsafe n.vals()[i];
            after_all_concat(
                h0,
                &*h,
                c0.concat(self.m.gk[r as int].0.hash_chunks()),
                self.m.gk[r as int].1.hash_chunks(),
            );
            v.hash_into(h);
            self.slot_rank(g.kn, i as int);
            assert *v == self.m.gk[r as int].1 by {};
            chunks_kv::<K, V>(hd, self.m.gk, r as int);
        }
    }
}

fn search_node<K: Ord, V>(node: *mut Leaf<K, V>, key: &K) (bool, usize)
    requires raw_len(node) as int <= CAPACITY as int
    ensures |r| r.1 as int <= raw_len(node) as int
    ensures |r| forall j in 0..r.1 as int { K::less(&slot_keys::<K, V>(node)[j], key) }
    ensures |r| r.0 ==> K::equiv(key, &slot_keys::<K, V>(node)[r.1 as int]) && r.1 as int < raw_len(node) as int
    ensures |r| !r.0 && r.1 as int < raw_len(node) as int ==> K::less(key, &slot_keys::<K, V>(node)[r.1 as int])
    ensures |r| !r.0 ==> slots_at::<K, V>(node, r.1 as int, *key)
    panics if false
{
    let kp = node.keys();
    let n = node.len();
    for i in 0..n
        invariant forall j in 0..i as int { K::less(&slot_keys::<K, V>(node)[j], key) }
    {
        let c = key.cmp(&unsafe kp[i]);
        if c <= 0 {
            return (c == 0, i);
        }
    }
    return (false, n);
}

extend<K: Ord, V, A: Allocator> BTreeMap<K, V, A> {
    pub(module) fn find(self: &BTreeMap<K, V, A>, key: &K) (bool, *mut Leaf<K, V>, usize, usize)
        requires self.len != 0
        ensures |r| 0 <= raw_gi(r.1) && raw_gi(r.1) < self.m.nodes.len() && self.m.nodes[raw_gi(r.1)].ptr == r.1
        ensures |r| self.m.nodes[raw_gi(r.1)].h == r.3 as int
        ensures |r| r.0 ==> r.2 as int < self.m.nodes[raw_gi(r.1)].len && self.m.nodes[raw_gi(r.1)].keys.len() == self.m.nodes[raw_gi(
            r.1,
        )].len
        ensures |r| r.0 ==> K::equiv(key, &self.m.nodes[raw_gi(r.1)].keys[r.2 as int].0)
        ensures |r| !r.0 ==> self.leaf_at(r.1, r.2) && self.gap_at(r.1, r.2, key) && raw_len(r.1) as usize <= CAPACITY
        panics if false
    {
        let mut node = edge_node::<K, V>(self.root.bits);
        let mut h = self.height;
        ghost let mut i: int = 0;
        self.m.wf_at(0);
        assert in_range::<K, V>(&self.m, 0, *key) by {};
        loop
            invariant 0 <= i && i < self.m.nodes.len() && self.m.nodes[i].ptr == node && self.m.nodes[i].h == h as int && in_range::<
                K,
                V
            >(&self.m, i, *key)
            decreases h
        {
            assert self.node_held(i) && held_m::<K, V, A>(&self.m, i) by {};

            assert mem_held::<K, V, A>(&self.m, i) && node_matches::<K, V, A>(
                node,
                self.m.nodes[i].h,
                self.m.nodes[i].len,
                self.m.nodes[i].keys,
                self.m.mparent(self.m.nodes[i].par),
                self.m.nodes[i].pidx,
                self.m.nodes[i].edge,
            ) by {};
            fits_def::<K, V, A>(
                node,
                self.m.nodes[i].h,
                self.m.nodes[i].len,
                self.m.nodes[i].keys,
                raw_parent(node),
                raw_pidx(node) as int,
                self.m.nodes[i].edge,
            );
            assert mem_body::<K, V, A>(&self.m, i) && raw_gi(node) == i by {};
            let (found, idx) = search_node::<K, V>(node, key);
            if found {
                step_found::<K, V, A>(&self.m, i, idx as int, *key);
                return (true, node, idx, h);
            }
            if h == 0 {
                step_leaf::<K, V, A>(&self.m, i, idx as int, *key);
                assert self.leaf_at(node, idx) by {};
                return (false, node, idx, h);
            }
            step_child::<K, V, A>(&self.m, i, idx as int, *key);
            ghost let c = self.m.nodes[i].ch[idx as int];
            node = node.edge(idx);
            prefetch_node::<K, V>(node);
            h -= 1;
            ghost i = c;
        }
    }

    @always_inline
    pub(module) const fn root_node(self: &BTreeMap<K, V, A>) *mut Leaf<K, V>
        ensures |r| r == node_at::<K, V>(self.root.bits)
    {
        return edge_node::<K, V>(self.root.bits);
    }

    pub(module) lemma links(self: &BTreeMap<K, V, A>)
        ensures links_ok::<K, V>(&self.m)
    {
        let m = &self.m;
        let n = m.nodes.len();
        let mut q: int = 0;
        while q < n
            invariant 0 <= q && q <= n && forall r in 0..q { link_mem::<K, V>(m, r) }
            decreases n - q
        {
            assert self.node_held(q) by {};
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

    pub(module) spec fn node_held(self: &BTreeMap<K, V, A>, i: int) bool {
        return held_m::<K, V, A>(&self.m, i);
    }

    pub(module) spec fn leaf_at(self: &BTreeMap<K, V, A>, leaf: *mut Leaf<K, V>, idx: usize) bool {
        let g = raw_gi(leaf);
        return 0 <= g && g < self.m.nodes.len() && self.m.nodes[g].ptr == leaf && self.m.nodes[g].h == 0 && idx as int <= self.m.nodes[g].len;
    }

    pub(module) spec fn gap_at(self: &BTreeMap<K, V, A>, leaf: *mut Leaf<K, V>, idx: usize, key: &K) bool
        requires self.leaf_at(leaf, idx)
    {
        return gap_ok::<K, V>(self.m.gk, self.m.nodes[raw_gi(leaf)].off + idx as int, *key);
    }

    pub(module) spec fn rank_at(self: &BTreeMap<K, V, A>, node: *mut Leaf<K, V>, idx: usize) int
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && idx as int < self.m.nodes[raw_gi(node)].len
    {
        return key_pos::<K, V>(&self.m, raw_gi(node), idx as int);
    }

    pub(module) lemma has_at(self: &BTreeMap<K, V, A>, found: bool, node: *mut Leaf<K, V>, idx: usize, key: &K)
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && self.m.nodes[raw_gi(node)].ptr == node
        requires found ==> idx as int < self.m.nodes[raw_gi(node)].len && self.m.nodes[raw_gi(node)].keys.len() == self.m.nodes[raw_gi(
            node,
        )].len
        requires found ==> K::equiv(key, &self.m.nodes[raw_gi(node)].keys[idx as int].0)
        requires !found ==> self.leaf_at(node, idx) && self.gap_at(node, idx, key)
        ensures found == self.view().has(*key)
    {
        let g = raw_gi(node);
        if found {
            pos_ok::<K, V>(&self.m, g, idx as int);
            K::equiv_sym(key, &self.m.nodes[g].keys[idx as int].0);
            dict_at::<K, V>(self.m.gk, key_pos::<K, V>(&self.m, g, idx as int), *key);
        } else {
            gap_none::<K, V>(self.m.gk, self.m.nodes[g].off + idx as int, *key);
            dict_none::<K, V>(self.m.gk, *key);
        }
    }

    pub(module) const fn set_val(self: &mut BTreeMap<K, V, A>, node: *mut Leaf<K, V>, idx: usize, value: V) V
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && self.m.nodes[raw_gi(node)].ptr == node
        requires idx as int < self.m.nodes[raw_gi(node)].len && self.m.nodes[raw_gi(node)].keys.len() == self.m.nodes[raw_gi(
            node,
        )].len
        ensures self.m.gk.len() == old(self.m.gk.len()) && self.len == old(self.len)
        ensures dict_of::<K, V>(self.m.gk) == old(dict_of::<K, V>(self.m.gk)).insert(
            old(self.m.nodes[raw_gi(node)].keys[idx as int].0),
            value,
        )
        panics if false
    {
        ghost let g = raw_gi(node);
        ghost let j = idx as int;
        ghost let m0 = self.m;
        assert forall i in 0..m0.nodes.len() { held_m::<K, V, A>(&m0, i) } by {};
        held_works::<K, V, A>(&m0);
        assert forall i in 0..m0.nodes.len() { i == g || m0.nodes[i].ptr != node } by {};
        pos_ok::<K, V>(&m0, g, j);
        ghost let mut m1 = m0;
        ghost m1.nodes = m0.nodes.update(
            g,
            m0.nodes[g].with_keys(m0.nodes[g].keys.update(j, (m0.nodes[g].keys[j].0, value))),
        );
        ghost m1.gk = m0.gk.update(key_pos::<K, V>(&m0, g, j), (m0.nodes[g].keys[j].0, value));
        set_keys::<K, V>(&m0, &m1, g, j, value);
        set_open::<K, V>(&m0, &m1, g, j, (m0.nodes[g].keys[j].0, value));
        m0.same_layout_at(&m1, 0);
        m0.same_layout_filled(&m1, -1);
        val_pre::<K, V, A>(&m0, g, j, value);
        let v0 = node.put_val(idx, value);
        assert node_kvs::<K, V>(node) == m1.nodes[g].keys by {};
        set_held::<K, V, A>(&m0, &m1, g, j, (m0.nodes[g].keys[j].0, value));
        ghost self.m = m1;
        return v0;
    }

    pub(module) fn insert_gap(self: &mut BTreeMap<K, V, A>, leaf: *mut Leaf<K, V>, idx: usize, key: K, value: V) (
        *mut Leaf<K, V>,
        usize
    )
        requires self.len != 0 && self.leaf_at(leaf, idx) && self.gap_at(leaf, idx, &key)
        ensures self.view() == old(self.view()).insert(key, value)
        panics if self.len == usize::MAX
    {
        if self.len == usize::MAX {
            panic("BTreeMap: the length overflows");
        }
        ghost let g = raw_gi(leaf);
        gap_none::<K, V>(self.m.gk, self.m.nodes[g].off + idx as int, key);
        dict_none::<K, V>(self.m.gk, key);
        let n1 = self.len + 1;
        assert self.node_held(g) && raw_len(leaf) as usize <= CAPACITY by {};
        if leaf.len() < CAPACITY {
            self.insert_room(leaf, idx, key, value, n1);
            return (leaf, idx);
        }
        ghost let p = self.m.nodes[g].off + idx as int;
        ghost let o = self.m.nodes[g].off;
        ghost let x = kept_ix(g, self.m.nodes.len());
        self.insert_full(leaf, idx, key, value, n1);
        assert self.m.nodes[x].ptr == leaf && self.m.nodes[x].h == 0 && self.m.nodes[x].off == o by {};
        assert self.node_held(x) && raw_len(leaf) as int == self.m.nodes[x].len by {};
        let l = leaf.len();
        if idx < l {
            return (leaf, idx);
        }
        let mut w = Gaps::<K, V> { front: leaf, front_idx: l, back: null, back_idx: 0 };
        ghost w.fleaf = x;
        ghost w.frank = o + l as int;
        let mut n = leaf;
        let mut i = l;
        ghost let gk1 = self.m.gk;
        assert p < self.len as int by {};
        for s in l..idx + 1
            invariant self.walk_at(&w) && w.frank == o + s as int && self.m.gk == gk1
        {
            let (w2, n2, i2) = self.step(w);
            w = w2;
            n = n2;
            i = i2;
        }
        return (n, i);
    }

    pub(module) fn insert_root(self: &mut BTreeMap<K, V, A>, key: K, value: V)
        requires self.m.nodes.len() == 0
        ensures dict_of::<K, V>(self.m.gk) == old(dict_of::<K, V>(self.m.gk)).insert(key, value) && self.len == 1
        panics if false
    {
        assert self.m.gk.len() == 0 by {};
        dict_def::<K, V>(self.m.gk);
        dict_one::<K, V>((key, value));
        let e = root_leaf::<K, V, A>(&mut self.alloc, key, value);
        let root = edge_node::<K, V>(e.bits);
        self.root = e;
        self.height = 0;
        self.len = 1;
        ghost self.m = Model::<(K, V), K, V>::singleton(root, (key, value));
        self.m.fill_singleton();
        self.m.one_leaf((key, value));
        assert self.m.mparent(self.m.nodes[0].par) == null && self.m.nodes[0].pidx == 0 && self.m.nodes[0].len == 1 by {};
        assert node_kvs::<K, V>(root) == self.m.nodes[0].keys by {};
        assert node_matches::<K, V, A>(root, 0, 1, self.m.nodes[0].keys, null, 0, self.m.nodes[0].edge) by {};
        assert self.node_held(0) by {};
    }

    pub(module) fn insert_room(
        self: &mut BTreeMap<K, V, A>,
        leaf: *mut Leaf<K, V>,
        idx: usize,
        key: K,
        value: V,
        n1: usize,
    )
        requires n1 as int == self.len as int + 1 && self.leaf_at(leaf, idx) && raw_len(leaf) as usize < CAPACITY
        requires self.gap_at(leaf, idx, &key)
        ensures dict_of::<K, V>(self.m.gk) == old(dict_of::<K, V>(self.m.gk)).insert(key, value) && self.len == n1
    {
        ghost let g = raw_gi(leaf);
        assert 0 <= g && g < self.m.nodes.len() && self.m.nodes[g].ptr == leaf && self.m.nodes[g].h == 0 by {};
        assert self.node_held(g) by {};
        assert raw_len(leaf) as int == self.m.nodes[g].len by {};
        let mut w0 = Work::<K, V> {};
        ghost w0.m = self.m;
        ghost w0.ex = -1;
        ghost w0.exat = 0;
        ghost w0.ex2 = -1;
        ghost w0.exat2 = 0;
        ghost w0.ci = g;
        ghost w0.slo = 0;
        ghost w0.kv = Seq::<(K, V)>::empty().push((key, value));
        ghost let gk0 = self.m.gk;
        ghost let p = self.m.nodes[g].off + idx as int;
        ghost let kv0 = w0.kv;
        let wr = room_work::<K, V, A>(w0, leaf, idx, key, value);
        self.m.same_shape_at(&wr.m, 0);
        self.m.ins_filled(&wr.m, g, idx as int, kv0[0], -1);
        gk_ins_elim::<K, V>(wr.m.gk, gk0, p, kv0[0]);
        sorted_ins_kv::<K, V>(gk0, p, kv0[0]);
        dict_ins_kv::<K, V>(gk0, p, kv0[0]);
        self.len = n1;
        ghost self.m = wr.m;
    }

    pub(module) fn insert_full(
        self: &mut BTreeMap<K, V, A>,
        leaf: *mut Leaf<K, V>,
        idx: usize,
        key: K,
        value: V,
        n1: usize,
    )
        requires n1 as int == self.len as int + 1 && self.leaf_at(leaf, idx)
        requires raw_len(leaf) as usize == CAPACITY
        requires self.gap_at(leaf, idx, &key)
        ensures dict_of::<K, V>(self.m.gk) == old(dict_of::<K, V>(self.m.gk)).insert(key, value) && self.len == n1
        ensures leaf_kept::<K, V>(&old(self.m), &self.m, old(raw_gi(leaf)))
        panics if false
    {
        ghost let m0 = self.m;
        assert m0.nodes.len() > 0 && m0.nodes[0].h == self.height as int && m0.nodes[0].sz == self.len as int by {};
        two_size::<K, V>(&m0);
        two_bound(self.height as int, self.len as int);
        if self.height >= SPARES - 1 {
            panic("BTreeMap: the tree is too high to split its full nodes");
        }
        ghost let g = raw_gi(leaf);
        assert 0 <= g && g < self.m.nodes.len() && self.m.nodes[g].ptr == leaf && self.m.nodes[g].h == 0 by {};
        assert self.node_held(g) by {};
        assert raw_len(leaf) as int == self.m.nodes[g].len && self.m.nodes[g].len == CAPACITY as int by {};
        let mut w0 = Work::<K, V> {};
        ghost w0.m = self.m;
        ghost w0.ex = -1;
        ghost w0.exat = 0;
        ghost w0.ex2 = -1;
        ghost w0.exat2 = 0;
        ghost w0.ci = g;
        ghost w0.slo = 0;
        ghost w0.kv = Seq::<(K, V)>::empty().push((key, value));
        ghost let gk0 = self.m.gk;
        ghost let p = self.m.nodes[g].off + idx as int;
        ghost let kv0 = w0.kv;
        let (wr, rr, hr) = insert_work::<K, V, A>(
            w0,
            &mut self.alloc,
            leaf,
            idx,
            key,
            value,
            self.height,
            self.root.bits,
        );
        gk_ins_elim::<K, V>(wr.m.gk, gk0, p, kv0[0]);
        sorted_ins_kv::<K, V>(gk0, p, kv0[0]);
        dict_ins_kv::<K, V>(gk0, p, kv0[0]);
        ghost let m1 = wr.m;
        done_out::<K, V, A>(&m1);
        held_works::<K, V, A>(&m1);
        self.len = n1;
        self.root = Edge::<K, V, A> { bits: rr };
        self.height = hr;
        work_map::<K, V, A>(&m1);
        ghost self.m = m1;
    }

    pub(module) fn remove_kv_gap(
        self: &mut BTreeMap<K, V, A>,
        node: *mut Leaf<K, V>,
        idx: usize,
        h: usize,
        g: Gaps<K, V>,
        track: bool,
    ) ((K, V), Gaps<K, V>)
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && self.m.nodes[raw_gi(node)].ptr == node
        requires self.m.nodes[raw_gi(node)].h == h as int && idx as int < self.m.nodes[raw_gi(node)].len
        requires 0 <= self.rank_at(node, idx) && self.rank_at(node, idx) < self.m.gk.len()
        requires track ==> self.walk_at(&g) && g.frank == self.rank_at(node, idx) && (h == 0 ==> g.fleaf == raw_gi(node) && g.front_idx == idx)
        ensures |r| r.0 == old(self.m.gk[self.rank_at(node, idx)])
        ensures self.m.gk == del::<(K, V)>(old(self.m.gk), old(self.rank_at(node, idx)))
        ensures self.len as int == old(self.len) as int - 1
        ensures |r| track && self.len > 0 ==> self.walk_at(&r.1) && r.1.frank == old(self.rank_at(node, idx))
        panics if false
    {
        ghost let q = raw_gi(node);
        ghost let m0 = self.m;
        assert m0.gk.len() == self.len as int && m0.nodes[0].off == 0 && m0.nodes[0].sz == self.len as int by {};
        assert self.root.bits != 0 && m0.nodes[0].ptr == node_at::<K, V>(self.root.bits) && m0.nodes[0].h == self.height as int by {};
        ghost let p = key_pos::<K, V>(&m0, q, idx as int);
        let mut w = Rem::<K, V> {};
        ghost w.m = m0;
        ghost w.z = -1;
        ghost w.ci = q;
        ghost w.cx = -1;
        ghost w.cy = -1;
        ghost w.gf = g.fleaf;
        ghost w.gp = p;
        rm_in::<K, V, A>(&w);
        let root = Edge::<K, V, A> { bits: self.root.bits };
        let (k, v, wr, e, hr, gl1, gi1) = remove_work::<K, V, A>(
            w,
            &mut self.alloc,
            node,
            idx,
            h,
            root,
            self.height,
            g.front,
            g.front_idx,
            track,
        );
        ghost let m1 = wr.m;
        rm_out::<K, V, A>(&wr);
        sorted_del::<K, V>(m0.gk, p);
        del_at::<(K, V)>(m0.gk, p);
        gk_some::<K, V>(&m1);
        held_works::<K, V, A>(&m1);
        self.len -= 1;
        self.root = e;
        self.height = hr;
        work_map::<K, V, A>(&m1);
        ghost self.m = m1;
        let mut rg = Gaps::<K, V> { front: gl1, front_idx: gi1, back: null, back_idx: 0 };
        ghost rg.fleaf = wr.gf;
        ghost rg.frank = p;
        return ((k, v), rg);
    }

    pub(module) fn remove_kv(self: &mut BTreeMap<K, V, A>, node: *mut Leaf<K, V>, idx: usize, h: usize) (K, V)
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && self.m.nodes[raw_gi(node)].ptr == node
        requires self.m.nodes[raw_gi(node)].h == h as int && idx as int < self.m.nodes[raw_gi(node)].len
        requires 0 <= self.rank_at(node, idx) && self.rank_at(node, idx) < self.m.gk.len()
        ensures |r| r == old(self.m.gk[self.rank_at(node, idx)])
        ensures self.m.gk == del::<(K, V)>(old(self.m.gk), old(self.rank_at(node, idx)))
        panics if false
    {
        let g0 = Gaps::<K, V> { front: null, front_idx: 0, back: null, back_idx: 0 };
        let (kv, _) = self.remove_kv_gap(node, idx, h, g0, false);
        return kv;
    }

    const fn drain(self: &mut BTreeMap<K, V, A>) Drain<K, V, A>
        ensures |r| r.m.gk == old(self.m.gk) && r.len == old(self.len) && self.m.gk.len() == 0
        panics if false
    {
        let n = self.len;
        let rb = self.root.bits;
        let h = self.height;
        ghost let m = self.m;
        if n != 0 {
            two_size::<K, V>(&m);
            two_bound(h as int, n as int);
        }
        let mut w = Rem::<K, V> {};
        ghost w.m = m;
        ghost w.z = -1;
        ghost w.ci = -1;
        ghost w.cx = -1;
        ghost w.cy = -1;
        rm_in::<K, V, A>(&w);
        self.len = 0;
        self.root = Edge::<K, V, A> { bits: 0 };
        self.height = 0;
        ghost self.m = Model::<(K, V), K, V>::empty();
        wf_none::<K, V>(&self.m);
        self.m.fill_of(-1);
        rm_out::<K, V, A>(&w);
        let mut front: *mut Leaf<K, V> = null;
        ghost let mut fq: int = 0;
        if n != 0 {
            held_links::<K, V, A>(&m);
            first_ok::<K, V>(&m, 0);
            front = edge_node::<K, V>(rb).first_leaf(h);
            ghost fq = raw_gi(front);
            assert drain_root::<K, V>(&m, rb) && drain_front::<K, V>(&m, fq, front, 0, 0) by {};
            assert drain_keeps::<K, V, A>(&m, 0) by {};
        }
        let mut d = Drain::<K, V, A> {
            front: front,
            idx: 0,
            len: n,
            root: Edge::<K, V, A> { bits: rb },
            alloc: self.alloc,
        };
        ghost d.m = m;
        ghost d.fq = fq;
        return d;
    }

    fn take_all(self: &mut BTreeMap<K, V, A>, b: Drain<K, V, A>) {
        let mut d = b;
        if d.len < self.len / APPEND_INSERT_RATIO {
            while let Some((k, v)) = d.next() {
                self.insert(k, v);
            }
            return;
        }
        let a = self.drain();
        self.merge_from(a, d);
    }

    fn merge_from(self: &mut BTreeMap<K, V, A>, a: Drain<K, V, A>, b: Drain<K, V, A>)
        requires self.len == 0
        panics if a.len as int + b.len as int > usize::MAX as int
    {
        ghost let n0 = a.len as int + b.len as int;
        let mut da = a;
        let mut db = b;
        let mut pa = da.next();
        let mut pb = db.next();
        let mut out = Builder::<K, V, A>::new_in(self.alloc);
        while pa.is_some() || pb.is_some()
            invariant pa.is_none() && da.len == 0 || 0 < da.m.gk.len() - da.len as int && pa == Some(
                da.m.gk[da.m.gk.len() - da.len as int - 1],
            )
            invariant pb.is_none() && db.len == 0 || 0 < db.m.gk.len() - db.len as int && pb == Some(
                db.m.gk[db.m.gk.len() - db.len as int - 1],
            )
            invariant out.m.gk.len() == 0 || pa.is_none() || K::less(
                &out.m.gk[out.m.gk.len() - 1].0,
                &da.m.gk[da.m.gk.len() - da.len as int - 1].0,
            )
            invariant out.m.gk.len() == 0 || pb.is_none() || K::less(
                &out.m.gk[out.m.gk.len() - 1].0,
                &db.m.gk[db.m.gk.len() - db.len as int - 1].0,
            )
            invariant out.m.gk.len() + da.len as int + db.len as int + if pa.is_none() {
                0
            } else {
                1
            } + if pb.is_none() {
                0
            } else {
                1
            } <= n0
        {
            ghost let ia = da.m.gk.len() - da.len as int;
            ghost let ib = db.m.gk.len() - db.len as int;
            if pa.is_none() {
                if let Some((k, v)) = pb {
                    out.push_last(k, v);
                }
                pb = db.next();
                sorted_step::<K, V>(db.m.gk, ib);
            } else if pb.is_none() {
                if let Some((k, v)) = pa {
                    out.push_last(k, v);
                }
                pa = da.next();
                sorted_step::<K, V>(da.m.gk, ia);
            } else {
                let c = key_of::<K, V>(&pa).cmp(key_of::<K, V>(&pb));
                if c < 0 {
                    if let Some((k, v)) = pa {
                        out.push_last(k, v);
                    }
                    pa = da.next();
                    sorted_step::<K, V>(da.m.gk, ia);
                } else if c > 0 {
                    if let Some((k, v)) = pb {
                        out.push_last(k, v);
                    }
                    pb = db.next();
                    sorted_step::<K, V>(db.m.gk, ib);
                } else {
                    if let Some((k, _)) = pa {
                        if let Some((_, v)) = pb {
                            out.push_last(k, v);
                        }
                    }
                    assert ib < db.m.gk.len() ==> K::less(&da.m.gk[ia - 1].0, &db.m.gk[ib].0) by {
                        if ib < db.m.gk.len() {
                            K::less_equiv(&da.m.gk[ia - 1].0, &db.m.gk[ib - 1].0, &db.m.gk[ib].0);
                            sorted_step::<K, V>(db.m.gk, ib);
                        }
                    };
                    pa = da.next();
                    pb = db.next();
                    sorted_step::<K, V>(da.m.gk, ia);
                    sorted_step::<K, V>(db.m.gk, ib);
                }
            }
        }
        *self = out.finish();
    }

    pub(module) spec fn walk_at(self: &BTreeMap<K, V, A>, g: &Gaps<K, V>) bool {
        let q = g.fleaf;
        return 0 <= q && q < self.m.nodes.len() && self.m.nodes[q].ptr == g.front && self.m.nodes[q].h == 0 && g.front_idx as int <= self.m.nodes[q].len && self.m.nodes[q].off + g.front_idx as int == g.frank;
    }

    pub(module) const fn walk(self: &BTreeMap<K, V, A>) Gaps<K, V>
        requires self.len != 0
        ensures |r| self.walk_at(&r) && r.frank == 0
        panics if false
    {
        let mut g = Gaps::<K, V> {
            front: self.root_node().first_leaf(self.height),
            front_idx: 0,
            back: null,
            back_idx: 0,
        };
        self.links();
        first_ok::<K, V>(&self.m, 0);
        ghost g.fleaf = raw_gi(g.front);
        ghost g.frank = 0;
        return g;
    }

    pub(module) const fn step(self: &BTreeMap<K, V, A>, g: Gaps<K, V>) (Gaps<K, V>, *mut Leaf<K, V>, usize)
        requires self.walk_at(&g) && g.frank < self.len as int
        ensures |r| self.walk_at(&r.0) && r.0.frank == g.frank + 1
        ensures |r| 0 <= r.0.kn && r.0.kn < self.m.nodes.len() && self.m.nodes[r.0.kn].ptr == r.1 && r.2 as int < self.m.nodes[r.0.kn].len
        ensures |r| self.m.nodes[r.0.kn].keys.len() == self.m.nodes[r.0.kn].len && self.m.nodes[r.0.kn].keys[r.2 as int] == self.m.gk[g.frank]
        ensures |r| self.m.nodes[r.0.kn].h == 0 ==> r.0.kn == g.fleaf && r.2 == g.front_idx
        panics if false
    {
        self.links();
        step_at::<K, V>(&self.m, g.fleaf, g.front_idx as int);
        let n0 = g.front;
        let j0 = g.front_idx;
        ghost let kn = raw_gi(climb_node::<K, V>(n0, j0 as int, CLIMB as int));
        ghost let nl = raw_gi(next_front::<K, V>(n0, j0 as int));
        ghost let f1 = next_front::<K, V>(n0, j0 as int);
        ghost let i1 = next_idx::<K, V>(n0, j0 as int);
        assert 0 <= nl && nl < self.m.nodes.len() && self.m.nodes[nl].ptr == f1 && self.m.nodes[nl].h == 0 && 0 <= i1 && i1 <= self.m.nodes[nl].len && self.m.nodes[nl].off + i1 == g.frank + 1 by {};
        let mut h = g;
        let (n, i) = h.next_kv();
        assert h.front == f1 && h.front_idx as int == i1 by {};
        ghost h.kn = kn;
        ghost h.fleaf = nl;
        ghost h.frank = g.frank + 1;
        return (h, n, i);
    }

    pub(module) lemma slot_rank(self: &BTreeMap<K, V, A>, q: int, j: int)
        requires 0 <= q && q < self.m.nodes.len() && 0 <= j && j < self.m.nodes[q].len
        ensures j < CAPACITY as int && slot_keys::<K, V>(self.m.nodes[q].ptr)[j] == self.m.nodes[q].keys[j].0 && slot_vals::<
            K,
            V
        >(self.m.nodes[q].ptr)[j] == self.m.nodes[q].keys[j].1
    {
        self.links();
        slot_at::<K, V>(&self.m, q, j);
    }

    pub(module) const fn gaps_all(self: &BTreeMap<K, V, A>) Gaps<K, V> {
        if self.root.bits == 0 {
            return Gaps::<K, V> { front: null, front_idx: 0, back: null, back_idx: 0 };
        }
        self.m.wf_at(0);
        self.links();
        first_ok::<K, V>(&self.m, 0);
        last_ok::<K, V>(&self.m, 0);
        let last = self.root_node().last_leaf(self.height);
        return Gaps::<K, V> {
            front: self.root_node().first_leaf(self.height),
            front_idx: 0,
            back: last,
            back_idx: last.len(),
        };
    }

    pub(module) const fn node_height(self: &BTreeMap<K, V, A>, node: *mut Leaf<K, V>) usize
        requires 0 <= raw_gi(node) && raw_gi(node) < self.m.nodes.len() && self.m.nodes[raw_gi(node)].ptr == node
        ensures |r| r as int == self.m.nodes[raw_gi(node)].h
        panics if false
    {
        ghost let g0 = raw_gi(node);
        self.links();
        self.m.wf_at(0);
        self.m.wf_at(g0);
        link_at::<K, V>(&self.m, 0);
        let root = self.root_node();
        let mut h = self.height;
        let mut n = node;
        ghost let mut q = g0;
        while n != root
            invariant 0 <= q && q < self.m.nodes.len() && n == self.m.nodes[q].ptr && 0 <= self.m.nodes[g0].h && h as int == self.m.nodes[0].h - self.m.nodes[q].h + self.m.nodes[g0].h
            decreases self.m.nodes[0].h - self.m.nodes[q].h
        {
            self.m.wf_at(q);
            link_at::<K, V>(&self.m, q);
            ghost let p = self.m.nodes[q].par;
            assert q != 0 && 0 <= p && p < self.m.nodes.len() && self.m.nodes[p].h == self.m.nodes[q].h + 1 by {};
            self.m.wf_at(p);
            assert self.m.nodes[p].h <= self.m.nodes[0].h && self.m.mparent(p) == self.m.nodes[p].ptr by {};
            n = n.parent();
            assert n == self.m.nodes[p].ptr by {};
            h -= 1;
            ghost q = p;
        }
        link_at::<K, V>(&self.m, q);
        assert q == 0 by {};
        return h;
    }

    fn pred_at<R: SlotRule<K, V>>(self: &mut BTreeMap<K, V, A>, n: *mut Leaf<K, V>, i: usize, rule: &R) bool
        requires 0 <= raw_gi(n) && raw_gi(n) < self.m.nodes.len() && self.m.nodes[raw_gi(n)].ptr == n
        requires i as int < self.m.nodes[raw_gi(n)].len
        ensures old(self.m).same_layout(&self.m)
        ensures self.len == old(self.len) && self.m.gk.len() == old(self.m.gk.len())
        ensures forall x in 0..self.m.gk.len() { self.m.gk[x].0 == old(self.m.gk)[x].0 }
    {
        ghost let q = raw_gi(n);
        ghost let j = i as int;
        ghost let m0 = self.m;
        assert held_m::<K, V, A>(&m0, q) && mem_held::<K, V, A>(&m0, q) && raw_gi(n) == q by {};
        assert forall x in 0..m0.nodes.len() { x == q || m0.nodes[x].ptr != n } by {};
        pos_ok::<K, V>(&m0, q, j);
        self.slot_rank(q, j);
        ghost let ks0 = slot_keys::<K, V>(n);
        ghost let vs0 = slot_vals::<K, V>(n);
        ghost let l = m0.nodes[q].len;
        assert j < vs0.len() && pairs::<K, V>(ks0.take(l), vs0.take(l)) == m0.nodes[q].keys by {};
        ghost let es0 = slot_edges::<K, V>(n);
        assert raw_len(n) as int == l && raw_parent(n) == m0.mparent(m0.nodes[q].par) && raw_pidx(n) as int == m0.nodes[q].pidx by {};

        assert m0.nodes[q].h == 0 || m0.nodes[q].edge.len() <= CAPACITY as int + 1 && bits_of::<K, V>(
            es0,
            m0.nodes[q].edge.len(),
        ) == m0.nodes[q].edge by {};
        let keep = rule.apply(&unsafe (*n).keys[i], &mut unsafe (*n).vals[i]);
        ghost let vs1 = slot_vals::<K, V>(n);
        ghost let mut m1 = m0;
        ghost m1.nodes = m0.nodes.update(
            q,
            m0.nodes[q].with_keys(m0.nodes[q].keys.update(j, (m0.nodes[q].keys[j].0, vs1[j]))),
        );
        ghost m1.gk = m0.gk.update(key_pos::<K, V>(&m0, q, j), (m0.nodes[q].keys[j].0, vs1[j]));
        set_keys::<K, V>(&m0, &m1, q, j, vs1[j]);
        set_open::<K, V>(&m0, &m1, q, j, (m0.nodes[q].keys[j].0, vs1[j]));
        m0.same_layout_filled(&m1, -1);
        m0.mparent_same(&m1, m0.nodes[q].par);
        assert slot_keys::<K, V>(n) == ks0 && slot_vals::<K, V>(n) == vs0.update(j, vs1[j]) by {};
        assert slot_edges::<K, V>(n) == es0 && raw_gi(n) == q by {};
        assert raw_len(n) as int == l && raw_parent(n) == m0.mparent(m0.nodes[q].par) && raw_pidx(n) as int == m0.nodes[q].pidx by {};
        pairs_set::<K, V>(ks0.take(l), vs0.take(l), j, vs1[j]);
        assert vs0.update(j, vs1[j]).take(l) == vs0.take(l).update(j, vs1[j]) && ks0.take(l)[j] == m0.nodes[q].keys[j].0 by {};
        assert pairs::<K, V>(slot_keys::<K, V>(n).take(l), slot_vals::<K, V>(n).take(l)) == m1.nodes[q].keys by {};
        assert mem_held::<K, V, A>(&m1, q) by {};
        assert m1.nodes[q].h == 0 || edges_match::<K, V, A>(n, m1.nodes[q].h, m1.nodes[q].edge) by {};

        assert node_matches::<K, V, A>(
            n,
            m1.nodes[q].h,
            m1.nodes[q].len,
            m1.nodes[q].keys,
            m1.mparent(m1.nodes[q].par),
            m1.nodes[q].pidx,
            m1.nodes[q].edge,
        ) by {};
        assert held_m::<K, V, A>(&m1, q) by {};
        assert forall x in 0..m0.nodes.len() { x == q || held_m::<K, V, A>(&m0, x) } by {};
        held_one::<K, V, A>(&m0, &m1, q);
        assert forall x in 0..m1.gk.len() { m1.gk[x].0 == m0.gk[x].0 } by {};
        ghost self.m = m1;
        return keep;
    }

    pub(module) fn gap_of(self: &BTreeMap<K, V, A>, b: &Bound<&K>, lower: bool) (*mut Leaf<K, V>, usize) {
        if self.root.bits == 0 {
            return (null, 0);
        }
        let (key, strict): (&K, bool) = switch *b {
            Included(k) => (k, lower),
            Excluded(k) => (k, !lower),
            Unbounded => {
                if lower {
                    return (self.root_node().first_leaf(self.height), 0);
                }
                self.m.wf_at(0);
                self.links();
                last_ok::<K, V>(&self.m, 0);
                let last = self.root_node().last_leaf(self.height);
                return (last, last.len());
            },
        };
        let mut node = self.root_node();
        for _ in 0..self.height {
            node = node.edge(count_below(node, key, strict));
        }
        return (node, count_below(node, key, strict));
    }

    pub(module) fn range_gaps(self: &BTreeMap<K, V, A>, lo: Bound<&K>, hi: Bound<&K>) Gaps<K, V> {
        let mut lk: Option<&K> = None;
        let mut hk: Option<&K> = None;
        let mut both_excluded = true;
        switch lo {
            Included(k) => {
                lk = Some(k);
                both_excluded = false;
            },
            Excluded(k) => {
                lk = Some(k);
            },
            Unbounded => {},
        }
        switch hi {
            Included(k) => {
                hk = Some(k);
                both_excluded = false;
            },
            Excluded(k) => {
                hk = Some(k);
            },
            Unbounded => {},
        }
        if let Some(a) = lk {
            if let Some(b) = hk {
                let c = a.cmp(b);
                if c > 0 {
                    panic("BTreeMap::range: start is above end");
                }
                if c == 0 && both_excluded {
                    panic("BTreeMap::range: start and end are equal and excluded");
                }
            }
        }
        let (f, fi) = self.gap_of(&lo, true);
        let (b, bi) = self.gap_of(&hi, false);
        return Gaps::<K, V> { front: f, front_idx: fi, back: b, back_idx: bi };
    }
}

@opaque
spec fn pairs_equiv<K: Eq, V: Eq>(a: Seq<(K, V)>, b: Seq<(K, V)>, n: int) bool {
    return forall q in 0..n { K::equiv(&a[q].0, &b[q].0) && V::equiv(&a[q].1, &b[q].1) };
}

lemma pairs_equiv_nil<K: Eq, V: Eq>(a: Seq<(K, V)>, b: Seq<(K, V)>)
    ensures pairs_equiv::<K, V>(a, b, 0)
{}

lemma pairs_equiv_push<K: Eq, V: Eq>(a: Seq<(K, V)>, b: Seq<(K, V)>, n: int)
    requires pairs_equiv::<K, V>(a, b, n) && K::equiv(&a[n].0, &b[n].0) && V::equiv(&a[n].1, &b[n].1)
    ensures pairs_equiv::<K, V>(a, b, n + 1)
{}

lemma pairs_equiv_all<K: Eq, V: Eq>(a: Seq<(K, V)>, b: Seq<(K, V)>)
    requires a.len() == b.len() && pairs_equiv::<K, V>(a, b, a.len())
    ensures seq_equiv(a, b)
{}

lemma pairs_differ<K: Eq, V: Eq>(a: Seq<(K, V)>, b: Seq<(K, V)>, n: int)
    requires 0 <= n && n < a.len() && n < b.len() && !(K::equiv(&a[n].0, &b[n].0) && V::equiv(&a[n].1, &b[n].1))
    ensures !seq_equiv(a, b)
{}

// O(n) sorted bulk-loader for `BTreeMap` appending strictly ascending `(K, V)` pairs along the
// right spine (`tail`), then rebalancing the right border on finish.
struct Builder<K: Ord, V, A: Allocator>
    invariant sorted_kv::<K, V>(self.m.gk)
    invariant self.len == 0 == (self.root.bits == 0) && self.root.bits == 0 == (self.m.nodes.len() == 0)
    invariant self.m.gk.len() == self.len as int && self.m.model_wf()
    invariant self.m.nodes.len() == 0 || self.m.nodes[0].ptr == node_at::<K, V>(self.root.bits) && self.m.nodes[0].h == self.height as int && self.m.nodes[0].par == -1 && self.m.nodes[0].off == 0 && self.m.nodes[0].sz == self.len as int && (self.root.bits & 1) == 1 == (self.height == 0)
    invariant forall i in 0..self.m.nodes.len() { trigger(held_m::<K, V, A>(&self.m, i)) }
    invariant self.m.nodes.len() == 0 || border_ok::<K, V>(&self.m, self.rbn) && 0 <= self.m.nodes[0].h && self.m.nodes[0].h < self.rbn.len() && 0 <= self.rbn[self.m.nodes[0].h] && self.rbn[self.m.nodes[0].h] < self.m.nodes.len() && self.tail == self.m.nodes[self.rbn[self.m.nodes[0].h]].ptr && (self.m.nodes[0].h == 0 || self.m.nodes[0].len >= 1)
    invariant fan_ok(self.height as int, self.len as int)
{
    root: Edge<K, V, A>,
    height: usize,
    len: usize,
    alloc: A,
    tail: *mut Leaf<K, V>,
    ghost m: Model<(K, V), K, V>,
    ghost rbn: Seq<int>,
}

extend<K: Ord, V, A: Allocator> Builder<K, V, A> {
    pub(module) const fn new_in(alloc: A) Builder<K, V, A>
        ensures |r| r.m.gk.len() == 0 && r.m.nodes.len() == 0
        panics if false
    {
        let mut b = Builder::<K, V, A> {
            root: Edge::<K, V, A> { bits: 0 },
            height: 0,
            len: 0,
            alloc: alloc,
            tail: null,
        };
        ghost b.m = Model::<(K, V), K, V>::empty();
        wf_none::<K, V>(&b.m);
        assert fan_pow(0) == 1 by {};
        fan_ok_in(0, 0);
        return b;
    }

    pub(module) fn finish(self: Builder<K, V, A>) BTreeMap<K, V, A>
        ensures |r| r.m.gk == self.m.gk
        panics if false
    {
        let mut w = Rem::<K, V> {};
        ghost w.m = self.m;
        ghost w.z = -1;
        if self.len != 0 {
            let mut b = Bd {};
            ghost b.rbn = self.rbn;
            self.m.wf_at(0);
            border_out::<K, V>(&self.m, self.rbn);
            fin_start::<K, V>(&w.m, self.rbn);
            w = fix_border::<K, V, A>(w, edge_node::<K, V>(self.root.bits), self.height, b);
            self.m.same_ptrs_hs_at(&w.m, 0);
            w.m.root_par();
        } else {
            w.m.fill_of_n(-1, 0);
        }
        let mut map = BTreeMap::<K, V, A> { root: self.root, height: self.height, len: self.len, alloc: self.alloc };
        ghost map.m = w.m;
        return map;
    }

    pub(module) fn push_last(self: &mut Builder<K, V, A>, key: K, value: V)
        requires self.m.gk.len() == 0 || K::less(&self.m.gk[self.m.gk.len() - 1].0, &key)
        ensures self.m.gk == old(self.m.gk).push((key, value)) && self.m.gk[old(self.m.gk).len()] == (key, value)
        panics if self.len == usize::MAX
    {
        sorted_push::<K, V>(self.m.gk, (key, value));
        if self.len == usize::MAX {
            panic("BTreeMap: the length overflows");
        }
        if self.root.bits == 0 {
            let e = root_leaf::<K, V, A>(&mut self.alloc, key, value);
            let root = edge_node::<K, V>(e.bits);
            self.root = e;
            self.height = 0;
            self.len = 1;
            assert fan_pow(0) == 1 by {};
            fan_ok_in(0, 1);
            self.tail = root;
            ghost self.m = Model::<(K, V), K, V>::singleton(root, (key, value));
            ghost self.rbn = Seq::<int>::empty().push(0);
            self.m.one_leaf((key, value));
            assert self.m.mparent(self.m.nodes[0].par) == null && self.m.nodes[0].pidx == 0 && self.m.nodes[0].len == 1 by {};
            assert node_kvs::<K, V>(root) == self.m.nodes[0].keys by {};
            assert node_matches::<K, V, A>(root, 0, 1, self.m.nodes[0].keys, null, 0, self.m.nodes[0].edge) by {};
            assert held_m::<K, V, A>(&self.m, 0) by {};
            assert bd_at::<K, V>(&self.m, self.rbn, 0) by {};
            border_in::<K, V>(&self.m, self.rbn);
            return;
        }
        let t = self.tail;
        let n = t.len();
        if n < CAPACITY {
            self.push_room(key, value);
            return;
        }
        self.push_full(key, value);
    }

    pub(module) fn push_full(self: &mut Builder<K, V, A>, key: K, value: V)
        requires self.root.bits != 0 && raw_len(self.tail) as usize >= CAPACITY && sorted_kv::<K, V>(
            self.m.gk.push((key, value)),
        )
        requires self.len < usize::MAX
        ensures self.m.gk == old(self.m.gk).push((key, value))
        panics if false
    {
        fan_ok_out(self.height as int, self.len as int);
        fan_bound(self.height as int, self.len as int);
        let mut s = Bs::<K, V> {};
        ghost s.m = self.m;
        ghost s.rbn = self.rbn;
        border_out::<K, V>(&s.m, s.rbn);
        let (p, k) = climb::<K, V, A>(s, self.tail, self.height);
        held_read::<K, V, A>(&s.m, s.rbn[k as int]);
        if p.len() < CAPACITY {
            assert k < self.height by {};
            self.push_open(p, k, key, value);
        } else {
            assert k == 0 && s.rbn[0] == 0 && self.m.nodes[0].len == CAPACITY as int by {};
            self.push_grow(key, value);
        }
    }

    pub(module) fn push_open(self: &mut Builder<K, V, A>, p: *mut Leaf<K, V>, k: usize, key: K, value: V)
        requires self.root.bits != 0 && sorted_kv::<K, V>(self.m.gk.push((key, value))) && self.len < usize::MAX && self.height < SPARES - 2
        requires k < self.height && p == self.m.nodes[self.rbn[k as int]].ptr && self.m.nodes[self.rbn[k as int]].len < CAPACITY as int
        requires full_below::<K, V>(&self.m, self.rbn, k as int)
        ensures self.m.gk == old(self.m.gk).push((key, value))
        panics if false
    {
        let mut s = Bs::<K, V> {};
        ghost s.m = self.m;
        ghost s.rbn = self.rbn;
        let mut w = Work::<K, V> {};
        ghost w.m = s.m;
        ghost w.ex = -1;
        ghost w.ex2 = -1;
        ghost w.ci = 0;
        work_at::<K, V, A>(&s, &w);
        let h = self.height - k;
        fan_ok_more(self.height as int, self.len as int);
        let len = self.len + 1;
        let z: *mut Leaf<K, V> = null;
        let mut a = [z; SPARES];
        let sp = spare_arr::<K, V, A>(&mut self.alloc, &mut a, h - 1, w);
        let (r, tail) = chain_w::<K, V, A>(s, &mut a, sp, p, k, h, key, value);
        self.tail = tail;
        self.len = len;
        ghost self.m = r.m;
        ghost self.rbn = r.rbn;
        border_out::<K, V>(&self.m, self.rbn);
    }

    pub(module) fn push_grow(self: &mut Builder<K, V, A>, key: K, value: V)
        requires self.root.bits != 0 && sorted_kv::<K, V>(self.m.gk.push((key, value))) && self.len < usize::MAX && self.height < SPARES - 2
        requires self.m.nodes[0].len == CAPACITY as int && full_below::<K, V>(&self.m, self.rbn, 0)
        ensures self.m.gk == old(self.m.gk).push((key, value))
        panics if false
    {
        let mut s = Bs::<K, V> {};
        ghost s.m = self.m;
        ghost s.rbn = self.rbn;
        grow_bound::<K, V>(&s.m, s.rbn);
        let mut w = Work::<K, V> {};
        ghost w.m = s.m;
        ghost w.ex = -1;
        ghost w.ex2 = -1;
        ghost w.ci = 0;
        work_at::<K, V, A>(&s, &w);
        let h = self.height + 1;
        let len = self.len + 1;
        let z: *mut Leaf<K, V> = null;
        let mut a = [z; SPARES];
        let sp = spare_arr::<K, V, A>(&mut self.alloc, &mut a, h, w);
        let root = edge_node::<K, V>(self.root.bits);
        let (r, tail, rp) = grow_w::<K, V, A>(s, &mut a, sp, root, self.root.bits, h, key, value);
        ebits_of::<K, V>(rp, false);
        self.root = Edge::<K, V, A> { bits: rp as usize };
        self.height = h;
        self.tail = tail;
        self.len = len;
        ghost self.m = r.m;
        ghost self.rbn = r.rbn;
        border_out::<K, V>(&self.m, self.rbn);
    }

    pub(module) fn push_room(self: &mut Builder<K, V, A>, key: K, value: V)
        requires self.root.bits != 0 && raw_len(self.tail) as usize < CAPACITY && sorted_kv::<K, V>(
            self.m.gk.push((key, value)),
        )
        requires self.len < usize::MAX
        ensures self.m.gk == old(self.m.gk).push((key, value))
        panics if false
    {
        let mut s = Bs::<K, V> {};
        ghost s.m = self.m;
        ghost s.rbn = self.rbn;
        let r = push_room_w::<K, V, A>(s, self.tail, key, value);
        s.m.same_shape_at(&r.m, 0);
        s.m.same_shape_at(&r.m, self.rbn[self.height as int]);
        border_out::<K, V>(&r.m, r.rbn);
        fan_ok_more(self.height as int, self.len as int);
        self.len += 1;
        ghost self.m = r.m;
    }
}

spec fn drain_live<K, V>(m: &Model<(K, V), K, V>, x: int, p: int) bool {
    return 0 <= x && x < m.nodes.len() && m.nodes[x].off + m.nodes[x].sz > p;
}

spec fn drain_end<K, V>(m: &Model<(K, V), K, V>, x: int, p: int, h: int) bool {
    return 0 <= x && x < m.nodes.len() && m.nodes[x].off + m.nodes[x].sz == p && m.nodes[x].h >= h;
}

spec fn drain_kept<K, V>(m: &Model<(K, V), K, V>, x: int, p: int) bool {
    return 0 <= x && x < m.nodes.len() && m.nodes[x].off + m.nodes[x].sz >= p;
}

spec fn drain_keeps<K, V, A: Allocator>(m: &Model<(K, V), K, V>, p: int) bool {
    return forall x in 0..m.nodes.len() { trigger(drain_kept::<K, V>(m, x, p)) ==> held_m::<K, V, A>(m, x) };
}

spec fn drain_holds<K, V, A: Allocator>(m: &Model<(K, V), K, V>, p: int) bool {
    return forall x in 0..m.nodes.len() { trigger(drain_live::<K, V>(m, x, p)) ==> held_m::<K, V, A>(m, x) };
}

spec fn climb_holds<K, V, A: Allocator>(m: &Model<(K, V), K, V>, p: int, h: int) bool {
    return forall x in 0..m.nodes.len() { trigger(drain_end::<K, V>(m, x, p, h)) ==> held_m::<K, V, A>(m, x) };
}

spec fn drain_root<K, V>(m: &Model<(K, V), K, V>, bits: usize) bool {
    return m.nodes.len() > 0 && bits != 0 && m.nodes[0].ptr == node_at::<K, V>(bits) && m.nodes[0].par == -1 && m.nodes[0].off == 0 && m.nodes[0].sz == m.gk.len() && (bits & 1) == 1 == (m.nodes[0].h == 0) && m.nodes[0].h < 64;
}

spec fn drain_at<K, V>(m: &Model<(K, V), K, V>, q: int, n: *mut Leaf<K, V>, i: int, h: int, p: int) bool {
    return 0 <= q && q < m.nodes.len() && m.nodes[q].ptr == n && m.nodes[q].h == h && 0 <= i && i < m.nodes[q].len && key_pos::<
        K,
        V
    >(m, q, i) == p;
}

lemma key_inside<K, V>(m: &Model<(K, V), K, V>, q: int, i: int)
    requires m.model_wf() && 0 <= q && q < m.nodes.len() && 0 <= i && i < m.nodes[q].len
    ensures m.nodes[q].off <= key_pos::<K, V>(m, q, i) && key_pos::<K, V>(m, q, i) < m.nodes[q].off + m.nodes[q].sz
{
    m.wf_at(q);
    if m.nodes[q].h != 0 {
        edge_kid::<K, V>(m, q, i);
        m.inner_at(q);
        m.range_of(q, i + 1);
    }
}

lemma link_slot<K, V>(m: &Model<(K, V), K, V>, q: int, j: int)
    requires link_mem::<K, V>(m, q) && 0 <= j && j < m.nodes[q].len
    ensures j < CAPACITY as int && slot_keys::<K, V>(m.nodes[q].ptr)[j] == m.nodes[q].keys[j].0 && slot_vals::<K, V>(
        m.nodes[q].ptr,
    )[j] == m.nodes[q].keys[j].1
{
    let n = m.nodes[q].ptr;
    let l = m.nodes[q].len;
    pairs_at::<K, V>(slot_keys::<K, V>(n).take(l), slot_vals::<K, V>(n).take(l));

    assert slot_keys::<K, V>(n).take(l)[j] == slot_keys::<K, V>(n)[j] && slot_vals::<K, V>(n).take(l)[j] == slot_vals::<
        K,
        V
    >(n)[j] by {};
}

lemma link_edge<K, V>(m: &Model<(K, V), K, V>, q: int, e: int)
    requires m.model_wf() && link_mem::<K, V>(m, q) && m.nodes[q].h > 0 && 0 <= e && e <= m.nodes[q].len
    ensures slot_edges::<K, V>(m.nodes[q].ptr)[e].bits == m.nodes[q].edge[e] && m.nodes[q].edge[e] != 0 && (m.nodes[q].edge[e] & 1) == 1 == (m.nodes[q].h == 1)
    ensures 0 <= m.nodes[q].ch[e] && m.nodes[q].ch[e] < m.nodes.len() && m.nodes[m.nodes[q].ch[e]].h == m.nodes[q].h - 1 && node_at::<
        K,
        V
    >(m.nodes[q].edge[e]) == m.nodes[m.nodes[q].ch[e]].ptr
    ensures m.nodes[m.nodes[q].ch[e]].par == q && m.nodes[m.nodes[q].ch[e]].pidx == e
{
    edge_kid::<K, V>(m, q, e);
    m.wf_at(q);
    m.inner_at(q);
    m.link_of(q, e);
    assert m.child_link(q, e) by {};
    bits_at::<K, V>(slot_edges::<K, V>(m.nodes[q].ptr), m.nodes[q].edge.len());
}

lemma node_range<K, V>(m: &Model<(K, V), K, V>, x: int)
    requires m.model_wf() && 0 <= x && x < m.nodes.len()
    ensures 0 <= m.nodes[x].h && m.nodes[x].h <= m.nodes[0].h && 0 <= m.nodes[x].len && m.nodes[x].len <= CAPACITY as int
    ensures 0 <= m.nodes[x].off && 0 <= m.nodes[x].sz && m.nodes[x].off + m.nodes[x].sz <= m.gk.len()
    ensures m.nodes[x].h == 0 ==> m.nodes[x].sz == m.nodes[x].len
{
    m.wf_at(x);
}

lemma up_gap<K, V>(m: &Model<(K, V), K, V>, q: int)
    requires m.model_wf() && 0 < q && q < m.nodes.len()
    ensures 0 <= m.nodes[q].par && m.nodes[q].par < m.nodes.len() && m.nodes[m.nodes[q].par].h == m.nodes[q].h + 1 && m.nodes[m.nodes[q].par].h <= m.nodes[0].h
    ensures 0 <= m.nodes[q].pidx && m.nodes[q].pidx <= m.nodes[m.nodes[q].par].len && m.nodes[m.nodes[q].par].ch[m.nodes[q].pidx] == q
    ensures m.nodes[q].off + m.nodes[q].sz <= m.nodes[m.nodes[q].par].off + m.nodes[m.nodes[q].par].sz
    ensures m.nodes[q].pidx < m.nodes[m.nodes[q].par].len ==> key_pos::<K, V>(m, m.nodes[q].par, m.nodes[q].pidx) == m.nodes[q].off + m.nodes[q].sz
    ensures m.nodes[q].pidx == m.nodes[m.nodes[q].par].len ==> m.nodes[m.nodes[q].par].off + m.nodes[m.nodes[q].par].sz == m.nodes[q].off + m.nodes[q].sz
{
    m.wf_at(q);
    let pq = m.nodes[q].par;
    m.wf_at(pq);
    m.inner_at(pq);
    assert m.child_ok(pq, m.nodes[q].pidx) by {};
}

const fn edge_bits<K, V, A: Allocator>(n: *mut Leaf<K, V>, i: usize) usize
    requires i <= CAPACITY
    ensures |r| r == slot_edges::<K, V>(n)[i as int].bits
{
    return unsafe (*(n as *mut Internal<K, V, A>)).edges[i].bits;
}

// Ghost cursor `(model, node_index, consumed_prefix)` threaded while freeing drained B-tree subtrees.
struct Up<K, V> {
    pub(module) ghost m: Model<(K, V), K, V>,
    pub(module) ghost q: int,
    pub(module) ghost p: int,
}

fn drain_free<K, V, A: Allocator>(w: Up<K, V>, alloc: &mut A, e: Edge<K, V, A>, n: *mut Leaf<K, V>, h: usize)
    requires 0 <= w.q && w.q < w.m.nodes.len() && w.m.nodes[w.q].ptr == n && w.m.nodes[w.q].h == h as int && w.m.nodes[w.q].off + w.m.nodes[w.q].sz == w.p
    requires e.bits != 0 && node_at::<K, V>(e.bits) == n && (e.bits & 1) == 1 == (h == 0)
    requires drain_holds::<K, V, A>(&w.m, w.p)
    requires climb_holds::<K, V, A>(&w.m, w.p, h as int)
    ensures drain_holds::<K, V, A>(&w.m, w.p)
    ensures climb_holds::<K, V, A>(&w.m, w.p, h as int + 1)
    panics if false
{
    ghost let m = w.m;
    ghost let p = w.p;
    ghost let q = w.q;
    assert held_m::<K, V, A>(&m, q) by {
        assert drain_end::<K, V>(&m, q, p, h as int) by {};
    };
    assert forall x in 0..m.nodes.len() { drain_live::<K, V>(&m, x, p) ==> m.nodes[x].ptr != n } by {};
    assert forall x in 0..m.nodes.len() { drain_end::<K, V>(&m, x, p, h as int + 1) ==> m.nodes[x].ptr != n } by {};
    free_node::<K, V, A>(alloc, e, n, h);

    assert forall x in 0..m.nodes.len() {
        drain_end::<K, V>(&m, x, p, h as int + 1) ==> drain_end::<K, V>(&m, x, p, h as int)
    } by {};
}

fn drain_up<K, V, A: Allocator>(w: Up<K, V>, alloc: &mut A, root: &mut Edge<K, V, A>, n: *mut Leaf<K, V>, h: usize) (
    Up<K, V>,
    *mut Leaf<K, V>,
    usize,
    usize
)
    requires w.m.model_wf() && drain_root::<K, V>(&w.m, root.bits) && 0 < w.p && w.p <= w.m.gk.len()
    requires 0 <= w.q && w.q < w.m.nodes.len() && w.m.nodes[w.q].ptr == n && w.m.nodes[w.q].h == h as int && w.m.nodes[w.q].off + w.m.nodes[w.q].sz == w.p
    requires drain_holds::<K, V, A>(&w.m, w.p)
    requires climb_holds::<K, V, A>(&w.m, w.p, h as int)
    ensures |r| r.0.m == w.m && r.0.p == w.p
    ensures |r| w.p < w.m.gk.len() ==> drain_holds::<K, V, A>(&w.m, w.p)
    ensures |r| w.p == w.m.gk.len() ==> root.bits == 0
    ensures |r| w.p < w.m.gk.len() ==> root.bits == old(root.bits) && drain_at::<K, V>(
        &w.m,
        r.0.q,
        r.1,
        r.2 as int,
        r.3 as int,
        w.p,
    )
    decreases w.m.nodes[0].h - h as int
    panics if false
{
    ghost let m = w.m;
    ghost let p = w.p;
    ghost let q = w.q;
    node_range::<K, V>(&m, q);
    assert held_m::<K, V, A>(&m, q) by {
        assert drain_end::<K, V>(&m, q, p, h as int) by {};
    };
    assert held_m::<K, V, A>(&m, 0) by {
        if !drain_live::<K, V>(&m, 0, p) {
            assert drain_end::<K, V>(&m, 0, p, h as int) by {};
        }
    };
    assert link_mem::<K, V>(&m, q) && link_mem::<K, V>(&m, 0) by {};
    if n == edge_node::<K, V>(root.bits) {
        assert q == 0 by {};
        assert nheld::<K, V, A>(n, h as int) by {};
        let e = Edge::<K, V, A> { bits: root.bits };
        root.bits = 0;
        free_node::<K, V, A>(alloc, e, n, h);
        assert p == m.gk.len() by {};
        return (w, null, 0, 0);
    }
    assert q != 0 by {};
    ghost let pq = m.nodes[q].par;
    ghost let pj = m.nodes[q].pidx;
    up_gap::<K, V>(&m, q);
    assert held_m::<K, V, A>(&m, pq) by {
        if !drain_live::<K, V>(&m, pq, p) {
            assert drain_end::<K, V>(&m, pq, p, h as int) by {};
        }
    };
    assert link_mem::<K, V>(&m, pq) by {};
    let up = n.parent();
    let pi = n.parent_idx();
    let pl = up.len();
    assert pi as int == pj && up == m.nodes[pq].ptr && pl as int == m.nodes[pq].len by {};
    link_edge::<K, V>(&m, pq, pj);
    let b = edge_bits::<K, V, A>(up, pi);
    drain_free::<K, V, A>(w, alloc, Edge::<K, V, A> { bits: b }, n, h);
    let mut r = w;
    ghost r.q = pq;
    assert h as int + 1 == m.nodes[pq].h && m.nodes[pq].h <= m.nodes[0].h && m.nodes[0].h < 64 by {};
    if pi < pl {
        pos_ok::<K, V>(&m, pq, pj);
        return (r, up, pi, h + 1);
    }
    return drain_up::<K, V, A>(r, alloc, root, up, h + 1);
}

fn drain_down<K, V, A: Allocator>(w: Up<K, V>, n: *mut Leaf<K, V>, i: usize, h: usize) (Up<K, V>, *mut Leaf<K, V>)
    requires w.m.model_wf() && 0 <= w.q && w.q < w.m.nodes.len() && w.m.nodes[w.q].ptr == n && w.m.nodes[w.q].h == h as int && h > 0
    requires i as int < w.m.nodes[w.q].len && key_pos::<K, V>(&w.m, w.q, i as int) + 1 == w.p
    requires drain_holds::<K, V, A>(&w.m, w.p - 1)
    ensures drain_holds::<K, V, A>(&w.m, w.p - 1)
    ensures |r| r.0.m == w.m && r.0.p == w.p && 0 <= r.0.q && r.0.q < w.m.nodes.len() && w.m.nodes[r.0.q].ptr == r.1 && w.m.nodes[r.0.q].h == 0 && w.m.nodes[r.0.q].off == w.p
    panics if false
{
    ghost let m = w.m;
    ghost let p = w.p;
    ghost let q = w.q;
    key_inside::<K, V>(&m, q, i as int);
    assert drain_live::<K, V>(&m, q, p - 1) by {};
    assert link_mem::<K, V>(&m, q) by {};
    link_edge::<K, V>(&m, q, i as int + 1);
    edge_kid::<K, V>(&m, q, i as int);
    let mut c = edge_node::<K, V>(edge_bits::<K, V, A>(n, i + 1));
    ghost let mut y = m.nodes[q].ch[i as int + 1];
    let mut hc = h - 1;
    while hc != 0
        invariant 0 <= y && y < m.nodes.len() && m.nodes[y].ptr == c && m.nodes[y].h == hc as int && m.nodes[y].off == p
        decreases hc
    {
        m.wf_at(y);
        assert drain_live::<K, V>(&m, y, p - 1) by {};
        assert link_mem::<K, V>(&m, y) by {};
        link_edge::<K, V>(&m, y, 0);
        edge_kid::<K, V>(&m, y, 0);
        c = edge_node::<K, V>(edge_bits::<K, V, A>(c, 0));
        ghost y = m.nodes[y].ch[0];
        hc -= 1;
    }
    let mut r = w;
    ghost r.q = y;
    return (r, c);
}

spec fn drain_front<K, V>(m: &Model<(K, V), K, V>, q: int, n: *mut Leaf<K, V>, i: int, p: int) bool {
    return 0 <= q && q < m.nodes.len() && m.nodes[q].ptr == n && m.nodes[q].h == 0 && 0 <= i && i <= m.nodes[q].len && m.nodes[q].off + i == p;
}

// Owning forward drain cursor consuming a `BTreeMap` in ascending order and freeing emptied nodes
// incrementally as the frontier climbs past each subtree.
struct Drain<K: Ord, V, A: Allocator>
    invariant self.m.model_wf() && self.m.filled(-1) && sorted_kv::<K, V>(self.m.gk)
    invariant self.len as int <= self.m.gk.len() && (self.root.bits == 0 ==> self.len == 0)
    invariant self.root.bits == 0 || drain_root::<K, V>(&self.m, self.root.bits) && drain_front::<K, V>(
        &self.m,
        self.fq,
        self.front,
        self.idx as int,
        self.m.gk.len() - self.len as int,
    )
    invariant self.root.bits == 0 || drain_keeps::<K, V, A>(&self.m, self.m.gk.len() - self.len as int)
{
    front: *mut Leaf<K, V>,
    idx: usize,
    len: usize,
    root: Edge<K, V, A>,
    alloc: A,
    ghost m: Model<(K, V), K, V>,
    ghost fq: int,
}

extend<K: Ord, V, A: Allocator> Drain<K, V, A> {
    pub(module) fn next(self: &mut Drain<K, V, A>) Option<(K, V)>
        ensures self.m.gk == old(self.m.gk)
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) != 0 ==> self.len == old(self.len) - 1 && r == Some(
            self.m.gk[self.m.gk.len() - old(self.len) as int],
        )
        ensures |r| r.is_none() && self.len == 0 || 0 < self.m.gk.len() - self.len as int && r == Some(
            self.m.gk[self.m.gk.len() - self.len as int - 1],
        )
        panics if false
    {
        if self.root.bits == 0 {
            return None;
        }
        ghost let m = self.m;
        ghost let p = m.gk.len() - self.len as int;
        ghost let q = self.fq;
        let mut n = self.front;
        let mut i = self.idx;
        let mut h: usize = 0;
        ghost let mut y = q;
        node_range::<K, V>(&m, q);
        assert drain_kept::<K, V>(&m, q, p) by {};
        assert link_mem::<K, V>(&m, q) by {};
        assert drain_holds::<K, V, A>(&m, p) by {
            assert forall x in 0..m.nodes.len() { drain_live::<K, V>(&m, x, p) ==> drain_kept::<K, V>(&m, x, p) } by {};
        };
        if i == n.len() {
            let mut w = Up::<K, V> {};
            ghost w.m = m;
            ghost w.q = q;
            ghost w.p = p;
            m.fill_at(-1, q);
            assert climb_holds::<K, V, A>(&m, p, 0) by {
                assert forall x in 0..m.nodes.len() { drain_end::<K, V>(&m, x, p, 0) ==> drain_kept::<K, V>(&m, x, p) } by {};
            };
            let (w1, c, ci, ch) = drain_up::<K, V, A>(w, &mut self.alloc, &mut self.root, n, 0);
            if self.len == 0 {
                return None;
            }
            assert drain_holds::<K, V, A>(&m, p) by {};
            n = c;
            i = ci;
            h = ch;
            ghost y = w1.q;
        } else {
            pos_ok::<K, V>(&m, q, i as int);
        }
        assert drain_at::<K, V>(&m, y, n, i as int, h as int, p) && p < m.gk.len() by {};
        key_inside::<K, V>(&m, y, i as int);
        pos_ok::<K, V>(&m, y, i as int);
        assert drain_live::<K, V>(&m, y, p) by {};
        assert link_mem::<K, V>(&m, y) by {};
        link_slot::<K, V>(&m, y, i as int);
        assert drain_keeps::<K, V, A>(&m, p + 1) by {
            assert forall x in 0..m.nodes.len() { drain_kept::<K, V>(&m, x, p + 1) ==> drain_live::<K, V>(&m, x, p) } by {};
        };
        if h != 0 {
            let mut w = Up::<K, V> {};
            ghost w.m = m;
            ghost w.q = y;
            ghost w.p = p + 1;
            let (w2, c) = drain_down::<K, V, A>(w, n, i, h);
            assert drain_holds::<K, V, A>(&m, p) by {};
            assert drain_keeps::<K, V, A>(&m, p + 1) by {
                assert forall x in 0..m.nodes.len() {
                    drain_kept::<K, V>(&m, x, p + 1) ==> drain_live::<K, V>(&m, x, p)
                } by {};
            };
            let k = unsafe n.keys()[i];
            let v = unsafe n.vals()[i];
            node_range::<K, V>(&m, w2.q);
            self.len -= 1;
            self.front = c;
            self.idx = 0;
            ghost self.fq = w2.q;
            return Some((k, v));
        }
        let k = unsafe n.keys()[i];
        let v = unsafe n.vals()[i];
        self.len -= 1;
        self.front = n;
        self.idx = i + 1;
        ghost self.fq = y;
        return Some((k, v));
    }
}

extend<K: Ord, V, A: Allocator> Drain<K, V, A> as Free {
    pub(module) fn free(self: &mut Drain<K, V, A>) {
        while let Some(_) = self.next() {}
    }
}

lemma sorted_step<K: Ord, V>(s: Seq<(K, V)>, i: int)
    requires sorted_kv::<K, V>(s) && 0 < i
    ensures i < s.len() ==> K::less(&s[i - 1].0, &s[i].0)
{
    if i < s.len() {
        sorted_at::<K, V>(s, i - 1, i);
    }
}

const fn key_of<K, V>(o: &Option<(K, V)>) &K
    requires o.is_some()
    panics if false
{
    if let Some(t) = o {
        return &t._0;
    }
    panic("BTreeMap: key of an absent pair");
}

lemma chunks_kv<K: Hash, V: Hash>(hd: Seq<Seq<u8>>, s: Seq<(K, V)>, r: int)
    requires 0 <= r && r < s.len()
    ensures chunks_of(hd, s, r + 1) == chunks_of(hd, s, r).concat(s[r].0.hash_chunks()).concat(s[r].1.hash_chunks())
{
    let c = chunks_of(hd, s, r);
    let a = s[r].0.hash_chunks();
    let b = s[r].1.hash_chunks();
    assert s[r].hash_chunks() == a.concat(b) by {};
    assert chunks_of(hd, s, r + 1) == c.concat(a.concat(b)) by {};
    assert c.concat(a.concat(b)) == c.concat(a).concat(b) by {};
}

extend<'a, K: Ord, V, A: Allocator> BTreeEntry<'a, K, V, A> {
    /// Ensures a value is in the entry by inserting `default` if vacant, then returns a mutable reference to it.
    pub fn or_insert(self: BTreeEntry<'a, K, V, A>, default: V) &'a mut V {
        return switch self {
            Occupied(e) => e.into_mut(),
            Vacant(e) => e.insert(default),
        };
    }

    /// Ensures a value is in the entry by inserting `f()` if vacant, then returns a mutable reference to it.
    pub fn or_insert_with<F: fn() V>(self: BTreeEntry<'a, K, V, A>, f: F) &'a mut V {
        return switch self {
            Occupied(e) => e.into_mut(),
            Vacant(e) => e.insert(f()),
        };
    }

    /// Applies `f` to the value if occupied, then returns the entry unchanged.
    pub fn and_modify<F: fn(&mut V)>(self: BTreeEntry<'a, K, V, A>, f: F) BTreeEntry<'a, K, V, A> {
        switch self {
            Occupied(e) => {
                let mut o = e;
                o.modify(f);
                return Occupied(o);
            },
            Vacant(e) => {
                return Vacant(e);
            },
        }
    }

    /// Returns a reference to this entry's key.
    pub const fn key(self: &BTreeEntry<'a, K, V, A>) &K {
        return switch self {
            Occupied(e) => e.key(),
            Vacant(e) => e.key(),
        };
    }
}

extend<'a, K: Ord, V: Default, A: Allocator> BTreeEntry<'a, K, V, A> {
    /// Ensures a value is in the entry by inserting `V::default()` if vacant, then returns a mutable reference to it.
    pub fn or_default(self: BTreeEntry<'a, K, V, A>) &'a mut V {
        return switch self {
            Occupied(e) => e.into_mut(),
            Vacant(e) => e.insert(V::default()),
        };
    }
}

extend<'a, K: Ord, V, A: Allocator> BTreeOccupiedEntry<'a, K, V, A> {
    /// Returns a reference to the stored key.
    pub const fn key(self: &BTreeOccupiedEntry<'a, K, V, A>) &K {
        return self.node.key_ref(self.idx);
    }

    /// Returns a reference to the stored value.
    pub const fn get(self: &BTreeOccupiedEntry<'a, K, V, A>) &V {
        return self.node.val_ref(self.idx);
    }

    /// Returns a mutable reference to the stored value tied to this entry's borrow.
    pub const fn get_mut(self: &mut BTreeOccupiedEntry<'a, K, V, A>) &mut V {
        return self.node.val_mut(self.idx);
    }

    /// Consumes the entry and returns a mutable reference to the value with the map borrow's lifetime `'a`.
    pub const fn into_mut(self: BTreeOccupiedEntry<'a, K, V, A>) &'a mut V {
        return switch self {
            BTreeOccupiedEntry { map: _map, node: node, idx: idx, height: _h } => node.val_mut(idx),
        };
    }

    pub(module) fn modify<F: fn(&mut V)>(self: &mut BTreeOccupiedEntry<'a, K, V, A>, f: F) {
        assert self.map.node_held(self.g) by {};
        let rule = ModifyAll::<F> { f: f };
        let _ = self.map.pred_at(self.node, self.idx, &rule);
    }

    /// Replaces the stored value with `value` and returns the previous value.
    pub const fn insert(self: &mut BTreeOccupiedEntry<'a, K, V, A>, value: V) V {
        assert self.map.node_held(self.g) by {};
        self.map.m.wf_at(self.g);
        return self.map.set_val(self.node, self.idx, value);
    }

    /// Removes the entry from the map, freeing the stored key and returning its value.
    pub fn remove(self: BTreeOccupiedEntry<'a, K, V, A>) V {
        ghost let g = self.g;
        assert self.map.node_held(g) && raw_gi(self.node) == g by {};
        switch self {
            BTreeOccupiedEntry { map: map, node: node, idx: idx, height: height } => {
                pos_ok::<K, V>(&map.m, g, idx as int);
                let (_k, v) = map.remove_kv(node, idx, height);
                return v;
            },
        }
    }
}

extend<'a, K: Ord, V, A: Allocator> BTreeVacantEntry<'a, K, V, A> {
    /// Returns a reference to the key that would be inserted.
    pub const fn key(self: &BTreeVacantEntry<'a, K, V, A>) &K {
        return &self.key;
    }

    /// Inserts `value` under this entry's key and returns a mutable reference to the inserted value.
    ///
    /// Panics: if `map.len == usize::MAX`.
    pub fn insert(self: BTreeVacantEntry<'a, K, V, A>, value: V) &'a mut V
        panics if self.map.len == usize::MAX
    {
        ghost let g = self.g;
        assert self.map.len == 0 || self.map.node_held(g) && raw_gi(self.leaf) == g by {};
        switch self {
            BTreeVacantEntry { map: map, key: key, leaf: leaf, idx: idx } => {
                if map.len == 0 {
                    dict_none::<K, V>(map.m.gk, key);
                    map.insert_root(key, value);
                    return map.root_node().val_mut(0);
                }
                let (n, i) = map.insert_gap(leaf, idx, key, value);
                return n.val_mut(i);
            },
        }
    }
}

fn check_node<K: Ord, V>(node: *mut Leaf<K, V>, h: usize, lo: Option<&K>, hi: Option<&K>, root: bool) usize {
    let n = node.len();
    assert(n <= CAPACITY, "BTreeMap: a node holds more than CAPACITY keys");
    if root {
        assert(n >= 1, "BTreeMap: an empty root");
    } else {
        assert(n >= MIN_LEN, "BTreeMap: a node below MIN_LEN keys");
    }
    for i in 0..n {
        if i > 0 {
            assert(node.key_ref(i - 1).cmp(node.key_ref(i)) < 0, "BTreeMap: keys out of order in a node");
        }
        if let Some(l) = lo {
            assert(l.cmp(node.key_ref(i)) < 0, "BTreeMap: a key below its subtree's bound");
        }
        if let Some(u) = hi {
            assert(node.key_ref(i).cmp(u) < 0, "BTreeMap: a key above its subtree's bound");
        }
    }
    if h == 0 {
        return n;
    }
    let mut count = n;
    for i in 0..n + 1 {
        let child = node.edge(i);
        assert(child.parent() == node, "BTreeMap: a child does not link to its parent");
        assert(child.parent_idx() == i, "BTreeMap: a child links to the wrong parent edge");
        let clo: Option<&K> = if i == 0 {
            lo
        } else {
            Some(node.key_ref(i - 1))
        };
        let chi: Option<&K> = if i == n {
            hi
        } else {
            Some(node.key_ref(i))
        };
        count += check_node(child, h - 1, clo, chi, false);
    }
    return count;
}

// Safety: `BTreeMap` exclusively owns all allocated nodes and entries through `alloc`, so moving
// it across threads is sound when `K`, `V`, and `A` are `Send`.
unsafe extend<K: Ord + Send, V: Send, A: Allocator + Send> BTreeMap<K, V, A> as Send {}

// Safety: shared `&BTreeMap<K, V, A>` performs only shared reads of `K`, `V`, and `A` with no interior mutation.
unsafe extend<K: Ord + Sync, V: Sync, A: Allocator + Sync> BTreeMap<K, V, A> as Sync {}

// Double-ended raw leaf cursor pair (`front`/`back`) shared by `BTreeIter`, `BTreeIterMut`, and range iterators.
pub(module) struct Gaps<K, V> {
    pub(module) front: *mut Leaf<K, V>,
    pub(module) front_idx: usize,
    pub(module) back: *mut Leaf<K, V>,
    pub(module) back_idx: usize,
    pub(module) ghost fleaf: int,
    pub(module) ghost frank: int,
    pub(module) ghost kn: int,
}

extend<K, V> Gaps<K, V> {
    pub(module) const fn next_kv(self: &mut Gaps<K, V>) (*mut Leaf<K, V>, usize)
        requires climb_ends::<K, V>(self.front, self.front_idx as int, CLIMB as int)
        ensures |r| r.0 == old(climb_node::<K, V>(self.front, self.front_idx as int, CLIMB as int))
        ensures |r| r.1 as int == old(climb_idx::<K, V>(self.front, self.front_idx as int, CLIMB as int))
        ensures self.front == old(next_front::<K, V>(self.front, self.front_idx as int)) && self.front_idx as int == old(next_idx::<
            K,
            V
        >(self.front, self.front_idx as int))
        ensures self.back == old(self.back) && self.back_idx == old(self.back_idx)
        panics if false
    {
        let mut n = self.front;
        let mut i = self.front_idx;
        let mut h: usize = 0;
        ghost let n0 = self.front;
        ghost let i0 = self.front_idx as int;
        while i >= n.len()
            invariant climb_node::<K, V>(n, i as int, CLIMB as int - h as int) == climb_node::<K, V>(
                n0,
                i0,
                CLIMB as int,
            )
            invariant climb_idx::<K, V>(n, i as int, CLIMB as int - h as int) == climb_idx::<K, V>(n0, i0, CLIMB as int)
            invariant climb_up::<K, V>(n0, i0, CLIMB as int) == h as int + climb_up::<K, V>(
                n,
                i as int,
                CLIMB as int - h as int,
            )
            decreases CLIMB as int - h as int
        {
            i = n.parent_idx();
            n = n.parent();
            h += 1;
        }
        if h == 0 {
            self.front = n;
            self.front_idx = i + 1;
        } else {
            self.front = n.edge(i + 1).first_leaf(h - 1);
            self.front_idx = 0;
        }
        return (n, i);
    }
}

extend<K, V> Gaps<K, V> {
    pub(module) const fn iter_next_kv(self: &mut Gaps<K, V>) (*mut Leaf<K, V>, usize)
        ensures true
    {
        let mut n = self.front;
        let mut i = self.front_idx;
        let mut h: usize = 0;
        while i >= n.len() {
            i = n.parent_idx();
            n = n.parent();
            h = h.wrapping_add(1);
        }
        if h == 0 {
            self.front = n;
            self.front_idx = i.wrapping_add(1);
        } else {
            let e = if i < CAPACITY {
                i + 1
            } else {
                CAPACITY
            };
            self.front = n.edge(e).first_leaf(h - 1);
            self.front_idx = 0;
        }
        return (n, i);
    }

    pub(module) const fn iter_next_back_kv(self: &mut Gaps<K, V>) (*mut Leaf<K, V>, usize)
        ensures true
    {
        let mut n = self.back;
        let mut i = self.back_idx;
        let mut h: usize = 0;
        while i == 0 {
            i = n.parent_idx();
            n = n.parent();
            h = h.wrapping_add(1);
        }
        i -= 1;
        if h == 0 {
            self.back = n;
            self.back_idx = i;
        } else {
            let e = if i <= CAPACITY {
                i
            } else {
                CAPACITY
            };
            let mut leaf = n.edge(e);
            for _l in 1..h {
                let k = leaf.len();
                leaf = leaf.edge(
                    if k <= CAPACITY {
                        k
                    } else {
                        CAPACITY
                    },
                );
            }
            self.back = leaf;
            self.back_idx = leaf.len();
        }
        return (n, i);
    }

    pub(module) const fn is_empty(self: &Gaps<K, V>) bool
        ensures |r| r == (self.front == self.back && self.front_idx == self.back_idx)
    {
        return self.front == self.back && self.front_idx == self.back_idx;
    }
}

fn count_below<K: Ord, V>(node: *mut Leaf<K, V>, key: &K, strict: bool) usize {
    let n = node.len();
    for i in 0..n {
        let c = key.cmp(node.key_ref(i));
        if c < 0 || c == 0 && strict {
            return i;
        }
    }
    return n;
}

interface SlotRule<K, V> {
    fn apply(self: &Self, key: &K, value: &mut V) bool;
}

// `SlotRule` adapter invoking a `fn(&K, &mut V) bool` predicate for `BTreeMap::retain`.
struct KeepIf<F> {
    pub(module) f: F,
}

extend<K, V, F: fn(&K, &mut V) bool> KeepIf<F> as SlotRule<K, V> {
    @always_inline
    pub(module) fn apply(self: &KeepIf<F>, key: &K, value: &mut V) bool {
        return self.f(key, value);
    }
}

// `SlotRule` adapter mutating every value in place and always returning `true` (retaining all entries).
struct ModifyAll<F> {
    pub(module) f: F,
}

extend<K, V, F: fn(&mut V)> ModifyAll<F> as SlotRule<K, V> {
    @always_inline
    pub(module) fn apply(self: &ModifyAll<F>, key: &K, value: &mut V) bool {
        self.f(value);
        return true;
    }
}

/// View into a single key slot in a [`BTreeMap`], returned by [`BTreeMap::entry`].
pub enum BTreeEntry<'a, K: Ord, V, A: Allocator> {
    /// Entry whose key is already present in the map.
    Occupied(BTreeOccupiedEntry<'a, K, V, A>),
    /// Entry whose key is absent from the map.
    Vacant(BTreeVacantEntry<'a, K, V, A>),
}

/// Handle to an existing entry in a [`BTreeMap`], mutably borrowing the map.
pub struct BTreeOccupiedEntry<'a, K: Ord, V, A: Allocator>
    invariant 0 <= self.g && self.g < self.map.m.nodes.len() && self.map.m.nodes[self.g].ptr == self.node
    invariant self.map.m.nodes[self.g].h == self.height as int && self.idx as int < self.map.m.nodes[self.g].len
{
    map: &'a mut BTreeMap<K, V, A>,
    node: *mut Leaf<K, V>,
    idx: usize,
    height: usize,
    ghost g: int,
}

/// Handle to an absent key slot in a [`BTreeMap`], owning the candidate key until [`BTreeVacantEntry::insert`].
pub struct BTreeVacantEntry<'a, K: Ord, V, A: Allocator>
    invariant self.map.len == 0 || 0 <= self.g && self.g < self.map.m.nodes.len() && self.map.m.nodes[self.g].ptr == self.leaf && self.map.m.nodes[self.g].h == 0
    invariant self.map.len == 0 || self.idx as int <= self.map.m.nodes[self.g].len && gap_ok::<K, V>(
        self.map.m.gk,
        self.map.m.nodes[self.g].off + self.idx as int,
        self.key,
    )
{
    map: &'a mut BTreeMap<K, V, A>,
    key: K,
    leaf: *mut Leaf<K, V>,
    idx: usize,
    ghost g: int,
}

/// Double-ended borrowing iterator over `(&K, &V)` pairs of a [`BTreeMap`] in ascending key order.
pub struct BTreeIter<'a, K, V> {
    pub(module) gaps: Gaps<K, V>,
    pub(module) len: usize,
}

/// Double-ended mutably borrowing iterator over `(&K, &mut V)` pairs of a [`BTreeMap`] in ascending key order.
pub struct BTreeIterMut<'a, K, V> {
    pub(module) gaps: Gaps<K, V>,
    pub(module) len: usize,
}

/// Double-ended borrowing iterator over the keys of a [`BTreeMap`] in ascending order.
pub struct BTreeKeys<'a, K, V> {
    pub(module) it: BTreeIter<'a, K, V>,
}

/// Double-ended borrowing iterator over the values of a [`BTreeMap`] in ascending key order.
pub struct BTreeValues<'a, K, V> {
    pub(module) it: BTreeIter<'a, K, V>,
}

/// Double-ended mutably borrowing iterator over the values of a [`BTreeMap`] in ascending key order.
pub struct BTreeValuesMut<'a, K, V> {
    pub(module) it: BTreeIterMut<'a, K, V>,
}

/// Double-ended borrowing iterator over a bounded key range of a [`BTreeMap`] in ascending order.
pub struct BTreeRange<'a, K, V> {
    pub(module) gaps: Gaps<K, V>,
}

extend<'a, K, V> BTreeIter<'a, K, V> as Iterator<(&K, &V)> {
    /// Returns the next `(&K, &V)` pair in ascending key order, or `None` when exhausted.
    pub fn next(self: &mut BTreeIter<'a, K, V>) Option<(&K, &V)>
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) > 0 ==> r.is_some() && self.len == old(self.len) - 1
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let (n, i) = self.gaps.iter_next_kv();
        return Some((n.key_ref(i), n.val_ref(i)));
    }

    /// Returns the exact remaining pair count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeIter<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.len && r.1 == Option::<usize>::Some(self.len)
    {
        return (self.len, Option::<usize>::Some(self.len));
    }
}

extend<'a, K, V> BTreeIter<'a, K, V> as DoubleEndedIterator<(&K, &V)> {
    /// Returns the next `(&K, &V)` pair from the back in descending key order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeIter<'a, K, V>) Option<(&K, &V)>
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) > 0 ==> r.is_some() && self.len == old(self.len) - 1
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let (n, i) = self.gaps.iter_next_back_kv();
        return Some((n.key_ref(i), n.val_ref(i)));
    }
}

extend<'a, K, V> BTreeIterMut<'a, K, V> as Iterator<(&K, &mut V)> {
    /// Returns the next `(&K, &mut V)` pair in ascending key order, or `None` when exhausted.
    pub fn next(self: &mut BTreeIterMut<'a, K, V>) Option<(&K, &mut V)>
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) > 0 ==> r.is_some() && self.len == old(self.len) - 1
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let (n, i) = self.gaps.iter_next_kv();
        return Some((n.key_ref(i), n.val_mut(i)));
    }

    /// Returns the exact remaining pair count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeIterMut<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.len && r.1 == Option::<usize>::Some(self.len)
    {
        return (self.len, Option::<usize>::Some(self.len));
    }
}

extend<'a, K, V> BTreeIterMut<'a, K, V> as DoubleEndedIterator<(&K, &mut V)> {
    /// Returns the next `(&K, &mut V)` pair from the back in descending key order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeIterMut<'a, K, V>) Option<(&K, &mut V)>
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) > 0 ==> r.is_some() && self.len == old(self.len) - 1
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let (n, i) = self.gaps.iter_next_back_kv();
        return Some((n.key_ref(i), n.val_mut(i)));
    }
}

extend<'a, K, V> BTreeKeys<'a, K, V> as Iterator<&K> {
    /// Returns the next key in ascending order, or `None` when exhausted.
    pub fn next(self: &mut BTreeKeys<'a, K, V>) Option<&K>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_kv();
        return Some(n.key_ref(i));
    }

    /// Returns the exact remaining key count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeKeys<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.it.len && r.1 == Option::<usize>::Some(self.it.len)
    {
        return (self.it.len, Option::<usize>::Some(self.it.len));
    }
}

extend<'a, K, V> BTreeKeys<'a, K, V> as DoubleEndedIterator<&K> {
    /// Returns the next key from the back in descending order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeKeys<'a, K, V>) Option<&K>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_back_kv();
        return Some(n.key_ref(i));
    }
}

extend<'a, K, V> BTreeValues<'a, K, V> as Iterator<&V> {
    /// Returns the next value in ascending key order, or `None` when exhausted.
    pub fn next(self: &mut BTreeValues<'a, K, V>) Option<&V>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_kv();
        return Some(n.val_ref(i));
    }

    /// Returns the exact remaining value count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeValues<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.it.len && r.1 == Option::<usize>::Some(self.it.len)
    {
        return (self.it.len, Option::<usize>::Some(self.it.len));
    }
}

extend<'a, K, V> BTreeValues<'a, K, V> as DoubleEndedIterator<&V> {
    /// Returns the next value from the back in descending key order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeValues<'a, K, V>) Option<&V>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_back_kv();
        return Some(n.val_ref(i));
    }
}

extend<'a, K, V> BTreeValuesMut<'a, K, V> as Iterator<&mut V> {
    /// Returns the next mutable value reference in ascending key order, or `None` when exhausted.
    pub fn next(self: &mut BTreeValuesMut<'a, K, V>) Option<&mut V>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_kv();
        return Some(n.val_mut(i));
    }

    /// Returns the exact remaining value count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeValuesMut<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.it.len && r.1 == Option::<usize>::Some(self.it.len)
    {
        return (self.it.len, Option::<usize>::Some(self.it.len));
    }
}

extend<'a, K, V> BTreeValuesMut<'a, K, V> as DoubleEndedIterator<&mut V> {
    /// Returns the next mutable value reference from the back in descending key order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeValuesMut<'a, K, V>) Option<&mut V>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_back_kv();
        return Some(n.val_mut(i));
    }
}

extend<'a, K, V> BTreeRange<'a, K, V> as Iterator<(&K, &V)> {
    /// Returns the next `(&K, &V)` pair in the range in ascending key order, or `None` when exhausted.
    pub fn next(self: &mut BTreeRange<'a, K, V>) Option<(&K, &V)>
        ensures |r| old(self.gaps.is_empty()) ==> r.is_none()
        ensures |r| !old(self.gaps.is_empty()) ==> r.is_some()
    {
        if self.gaps.is_empty() {
            return None;
        }
        let (n, i) = self.gaps.iter_next_kv();
        return Some((n.key_ref(i), n.val_ref(i)));
    }
}

extend<'a, K, V> BTreeRange<'a, K, V> as DoubleEndedIterator<(&K, &V)> {
    /// Returns the next `(&K, &V)` pair from the back of the range in descending key order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeRange<'a, K, V>) Option<(&K, &V)>
        ensures |r| old(self.gaps.is_empty()) ==> r.is_none()
        ensures |r| !old(self.gaps.is_empty()) ==> r.is_some()
    {
        if self.gaps.is_empty() {
            return None;
        }
        let (n, i) = self.gaps.iter_next_back_kv();
        return Some((n.key_ref(i), n.val_ref(i)));
    }
}
