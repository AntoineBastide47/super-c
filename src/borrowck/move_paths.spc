// Place canonicalization and move-path forest for one verified `CoreBody`: one dense path id per
// local root and per field/downcast projection chain. Dereference and index projections cut
// tracking because storage behind them is not owned by the local binding. Sibling order follows
// Core IR order so serial runs produce identical path ids.
import ast::ast as *;
import ir::core as ir;
import utils::bits as bits;

/// Sentinel for an absent or cut move path.
pub(package) const MP_NONE: u32 = 0xFFFFFFFF;

/// Node in a body's move-path forest representing one local root or field/downcast projection.
/// Sibling chains (`first_child`, `next_sibling`) preserve Core IR discovery order.
pub(package) struct MovePath {
    pub(package) base: ir::LocalId, // owning root local
    pub(package) parent: u32, // MP_NONE for a local root
    pub(package) first_child: u32, // head of child chain, or MP_NONE
    pub(package) next_sibling: u32, // next sibling under `parent`, or MP_NONE
    pub(package) elem: u64, // packed (kind, data, sub) projection key
    pub(package) ty: TypeId,
}

/// Move-path forest indexed by `LocalId` (`local_root`) and `PlaceId` (`place_path`, `place_cut`).
pub(package) struct MoveForest {
    pub(package) paths: Vector<MovePath>,
    pub(package) local_root: Vector<u32>,
    pub(package) place_path: Vector<u32>, // tracked path id, or MP_NONE when cut by deref/index
    pub(package) place_cut: Vector<u32>, // nearest tracked ancestor before a cut, or MP_NONE
    // Dense replay-hot mirrors of `MovePath` avoiding 32-byte record loads per event.
    pub(package) leaf: Vector<u64>,
    pub(package) parent: Vector<u32>,
    // Zero after `build_into`; `Owner::mark_covered` sets bits for aggregates whose members are all tracked.
    pub(package) covered: Vector<u64>,
}

// Named field identity lives in `sub` (`ir::field_data` strips the index); positional/variant identity lives in `data`.
const fn elem_key(kind: u8, data: u32, sub: u32) u64 {
    return kind as u64 << 56 | (data as u64 & 0xFFFFFF) << 32 | sub as u64;
}

extend MoveForest {
    pub(package) const fn empty() MoveForest {
        return MoveForest {};
    }

    pub(package) fn build(b: &ir::CoreBody) MoveForest {
        let mut f = MoveForest::empty();
        f.build_into(b);
        return f;
    }

    /// Rebuild the forest in place for `b`, retaining heap capacity across bodies.
    /// Panics: more than 2^24 move paths (path ids pack into 24 bits of `Event`).
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody) {
        let f = self;
        f.paths.truncate(0);
        f.local_root.truncate(0);
        f.place_path.truncate(0);
        f.place_cut.truncate(0);
        for l in 0..b.locals_len() {
            f.paths.push(
                MovePath {
                    base: l as ir::LocalId,
                    parent: MP_NONE,
                    first_child: MP_NONE,
                    next_sibling: MP_NONE,
                    elem: 0,
                    ty: b.local(l as u32).ty,
                },
            );
            f.local_root.push(f.paths.len() as u32 - 1);
        }
        if f.paths.len() > 0xFFFFFF {
            panic("move-path id overflows the 24-bit Event encoding");
        }
        for p in 0..b.places_len() {
            let pl = b.place(p as u32);
            let mut cur = f.local_root[pl.base as usize];
            let mut cut = MP_NONE;
            for i in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + i);
                if pj.kind == ir::PJ_FIELD {
                    cur = f.child(cur, elem_key(pj.kind, ir::field_data(&pj), pj.sub), pj.ty, pl.base);
                } else if pj.kind == ir::PJ_DOWNCAST {
                    cur = f.child(cur, elem_key(pj.kind, pj.data, pj.sub), pj.ty, pl.base);
                } else {
                    cut = cur;
                    cur = MP_NONE;
                    break;
                }
            }
            f.place_path.push(cur);
            f.place_cut.push(cut);
        }
        f.leaf.truncate(0);
        f.parent.truncate(0);
        f.covered.truncate(0);
        f.leaf.resize_default((f.paths.len() + 63) / 64);
        f.covered.resize_default((f.paths.len() + 63) / 64);
        for p in 0..f.paths.len() {
            let mp = f.paths.at(p);
            f.parent.push(mp.parent);
            if mp.first_child == MP_NONE {
                bits::bit_set(&mut f.leaf, p as u32);
            }
        }
    }

    fn child(self: &mut Self, parent: u32, elem: u64, ty: TypeId, base: ir::LocalId) u32 {
        let mut c = self.paths.at(parent as usize).first_child;
        let mut last = MP_NONE;
        while c != MP_NONE {
            if self.paths.at(c as usize).elem == elem {
                return c;
            }
            last = c;
            c = self.paths.at(c as usize).next_sibling;
        }
        self.paths.push(
            MovePath { base: base, parent: parent, first_child: MP_NONE, next_sibling: MP_NONE, elem: elem, ty: ty },
        );
        if self.paths.len() > 0xFFFFFF {
            panic("move-path id overflows the 24-bit Event encoding");
        }
        let id = self.paths.len() as u32 - 1;
        if last == MP_NONE {
            self.paths[parent as usize].first_child = id;
        } else {
            self.paths[last as usize].next_sibling = id;
        }
        return id;
    }

    /// Return the tracked child path for named field `fdecl`, or `MP_NONE`.
    pub(package) const fn field_child(self: &Self, parent: u32, fdecl: NodeId) u32 {
        return self.find_child(parent, elem_key(ir::PJ_FIELD, ir::IR_NONE, fdecl));
    }

    /// Return the tracked child path for positional tuple member `idx`, or `MP_NONE`.
    pub(package) const fn tuple_child(self: &Self, parent: u32, idx: u32) u32 {
        return self.find_child(parent, elem_key(ir::PJ_FIELD, idx, NODE_NONE));
    }

    const fn find_child(self: &Self, parent: u32, elem: u64) u32 {
        let mut c = self.paths.at(parent as usize).first_child;
        while c != MP_NONE {
            if self.paths.at(c as usize).elem == elem {
                return c;
            }
            c = self.paths.at(c as usize).next_sibling;
        }
        return MP_NONE;
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.paths.capacity() * sizeof(MovePath) + (self.local_root.capacity() + self.place_path.capacity() + self.place_cut.capacity() + self.parent.capacity()) * 4 + (self.leaf.capacity() + self.covered.capacity()) * 8) as u64;
    }

    pub(package) const fn is_leaf(self: &Self, p: u32) bool {
        return bits::bit_get(&self.leaf, p);
    }

    pub(package) fn subtree(self: &Self, p: u32, scratch: &mut Vector<u32>, out: &mut Vector<u32>) {
        out.clear();
        if self.paths.at(p as usize).first_child == MP_NONE {
            out.push(p);
            return;
        }
        scratch.clear();
        scratch.push(p);
        while scratch.len() != 0 {
            let cur = scratch[scratch.len() - 1];
            let _ = scratch.pop();
            out.push(cur);
            let mut c = self.paths.at(cur as usize).first_child;
            while c != MP_NONE {
                scratch.push(c);
                c = self.paths.at(c as usize).next_sibling;
            }
        }
    }
}

spec fn wf_parents(parents: Seq<u32>) bool {
    return parents.len() <= 0xFFFFFF && forall i in 0..parents.len() { parents[i] == MP_NONE || parents[i] as int < i };
}

spec fn depth_of(parents: Seq<u32>, p: nat) nat
    requires wf_parents(parents) && p < parents.len()
    decreases p
{
    return if parents[p] == MP_NONE {
        0
    } else {
        1 + depth_of(parents, parents[p] as nat)
    };
}

spec fn root_of(parents: Seq<u32>, p: nat) nat
    requires wf_parents(parents) && p < parents.len()
    decreases p
{
    return if parents[p] == MP_NONE {
        p
    } else {
        root_of(parents, parents[p] as nat)
    };
}

spec fn is_ancestor(parents: Seq<u32>, anc: nat, node: nat) bool
    requires wf_parents(parents) && node < parents.len()
    decreases node
{
    return anc == node || parents[node] != MP_NONE && is_ancestor(parents, anc, parents[node] as nat);
}

lemma mp_elem_key_roundtrip(kind: u8, data: u32, sub: u32)
    ensures (elem_key(kind, data, sub) >> 56) as u8 == kind
    ensures (elem_key(kind, data, sub) >> 32 & 0xFFFFFFu64) as u32 == (data & 0xFFFFFFu32)
    ensures (elem_key(kind, data, sub) & 0xFFFFFFFFu64) as u32 == sub
{}

lemma mp_elem_key_injective(k1: u8, d1: u32, s1: u32, k2: u8, d2: u32, s2: u32)
    requires elem_key(k1, d1, s1) == elem_key(k2, d2, s2)
    ensures k1 == k2 && (d1 & 0xFFFFFFu32) == (d2 & 0xFFFFFFu32) && s1 == s2
{}

lemma mp_push_root_wf(parents: Seq<u32>)
    requires wf_parents(parents) && parents.len() < 0xFFFFFF
    ensures wf_parents(parents.push(MP_NONE))
{}

lemma mp_push_child_wf(parents: Seq<u32>, parent: u32)
    requires wf_parents(parents) && parents.len() < 0xFFFFFF && parent as int < parents.len()
    ensures wf_parents(parents.push(parent))
    ensures parents.push(parent)[parents.len()] as int < parents.len()
{}

lemma mp_parent_bounds(parents: Seq<u32>, p: nat)
    requires wf_parents(parents) && p < parents.len()
    ensures parents[p] != p as u32
    ensures parents[p] != MP_NONE ==> parents[p] as nat < p && parents[p] as int < parents.len()
{}

lemma mp_depth_bounds(parents: Seq<u32>, p: nat)
    requires wf_parents(parents) && p < parents.len()
    ensures depth_of(parents, p) <= p
    ensures parents[p] != MP_NONE ==> depth_of(parents, p) == depth_of(parents, parents[p] as nat) + 1
    decreases p
{
    if parents[p] != MP_NONE {
        mp_depth_bounds(parents, parents[p] as nat);
    }
}

lemma mp_root_consistent(parents: Seq<u32>, p: nat)
    requires wf_parents(parents) && p < parents.len()
    ensures root_of(parents, p) <= p && root_of(parents, p) < parents.len()
    ensures parents[root_of(parents, p)] == MP_NONE
    ensures parents[p] != MP_NONE ==> root_of(parents, p) == root_of(parents, parents[p] as nat)
    decreases p
{
    if parents[p] != MP_NONE {
        mp_root_consistent(parents, parents[p] as nat);
    }
}

lemma mp_ancestor_le(parents: Seq<u32>, anc: nat, node: nat)
    requires wf_parents(parents) && node < parents.len() && is_ancestor(parents, anc, node)
    ensures anc <= node
    ensures anc != node ==> anc < node && depth_of(parents, anc) < depth_of(parents, node)
    decreases node
{
    if anc != node {
        let par = parents[node] as nat;
        mp_ancestor_le(parents, anc, par);
    }
}

lemma mp_ancestor_acyclic(parents: Seq<u32>, a: nat, b: nat)
    requires wf_parents(parents) && a < parents.len() && b < parents.len()
    requires is_ancestor(parents, a, b) && is_ancestor(parents, b, a)
    ensures a == b
{
    mp_ancestor_le(parents, a, b);
    mp_ancestor_le(parents, b, a);
}

lemma mp_ancestor_trans(parents: Seq<u32>, a: nat, b: nat, c: nat)
    requires wf_parents(parents) && b < parents.len() && c < parents.len()
    requires is_ancestor(parents, a, b) && is_ancestor(parents, b, c)
    ensures is_ancestor(parents, a, c)
    decreases c
{
    if b != c {
        mp_ancestor_trans(parents, a, b, parents[c] as nat);
    }
}

lemma mp_root_is_ancestor(parents: Seq<u32>, p: nat)
    requires wf_parents(parents) && p < parents.len()
    ensures is_ancestor(parents, root_of(parents, p), p)
    decreases p
{
    if parents[p] != MP_NONE {
        mp_root_is_ancestor(parents, parents[p] as nat);
    }
}

lemma mp_leaf_singleton_subtree(parents: Seq<u32>, p: nat, node: nat)
    requires wf_parents(parents) && p < parents.len() && node < parents.len()
    requires forall c in 0..parents.len() { parents[c] != p as u32 }
    requires is_ancestor(parents, p, node)
    ensures node == p
    decreases node
{
    if node != p {
        let par = parents[node] as nat;
        if par == p {
            assert(parents[node] == p as u32);
        } else {
            mp_leaf_singleton_subtree(parents, p, par);
        }
    }
}

lemma mp_id_and_bitset_bounds(npaths: nat, p: nat)
    requires npaths <= 0xFFFFFF && p < npaths
    ensures (p as u32 & 0xFFFFFFu32) == p as u32
    ensures p as u32 != MP_NONE
    ensures p / 64 < (npaths + 63) / 64
{}
