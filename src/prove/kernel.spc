// The certificate checker of the contract prover: the solvers (`solver.spc`, `sat.spc`) are not
// trusted, so a refutation counts only when this checker accepts the proofs the solvers wrote for it.
// It shares no code with them but the meaning of terms (`terms.spc`: `bounds`, `lin_form`; `blast.spc`:
// the clauses; `state_lit` here: the rows of a literal), and does its own arithmetic, every step checked
// for overflow. A solver defect can make a proof fail here, never make a false one pass.
//
// A refutation of hypotheses and a negated goal (`begin`) is:
//
// - lemmas: each one a set of theory literals (`blast::tlit`) that cannot all hold, by a proof of the
//   theories below (`lemma`) or by an LRAT proof over their bits (`blast`, `blast_lemma`); its negation
//   is a clause;
// - an LRAT proof that the skeleton of the formulas and the lemmas' clauses (`seal`) have no model
//   (`covered`): the case split covers every case.
//
// An LRAT proof adds clauses one at a time; each one names its hints, clauses that become unit in turn,
// then empty, under the negation of the new clause (reverse unit propagation, `Lrat::check`). It ends
// with the empty clause.
//
// A branch states integer rows (`sum(c * atom) + k <= 0`), equalities and disequalities of terms,
// and boolean literals. A proof is:
//
// - a log of equalities (`Fact`), each from earlier ones: stated by the branch, transitive, congruent
//   (one operation over equal operands), or implied by the rows (two trees, one per direction);
// - trees of branch and bound: a split node divides an atom's values at `v` (`atom <= v` on the left,
//   `atom >= v + 1` on the right); a leaf holds nonnegative integer multipliers of rows whose sum has
//   no atom and a constant above 0 (a Farkas combination: no integer point satisfies the rows);
// - its end: a tree over the branch's rows, or an equality the branch states false (a disequality,
//   a positive and a negative literal, two different constants).
//
// Each row a leaf names is rebuilt here and divided by the gcd of its coefficients with its constant
// rounded up, which keeps every integer solution. A product of two terms is an atom of the rows, but a
// leaf below splits that fix one operand at a value `c` may use the product as `c` times the other. A cut is such a row of its own: a nonnegative
// combination of rows, divided by the gcd (a Chvatal-Gomory cut); it holds at every integer point of
// the branch, so any leaf may use it.
import prove::terms as *;
import prove::blast as *;
import std::simd;
import atomic;
import stdio;
import stdlib;

// The rows a leaf may name (`RowRef.kind`).
pub(package) const RW_IN: u8 = 0; // `i`: the branch's row
pub(package) const RW_LO: u8 = 1; // `i`: an atom, `lo - atom <= 0` for its lower bound
pub(package) const RW_HI: u8 = 2; // `i`: an atom, `atom - hi <= 0`
pub(package) const RW_SPLIT_LO: u8 = 3; // `i`: a split node above the leaf, its left side `atom - v <= 0`
pub(package) const RW_SPLIT_HI: u8 = 4; // its right side `v + 1 - atom <= 0`
pub(package) const RW_EQ_LE: u8 = 5; // `i`: a fact `a == b` of the tree's prefix, `a - b <= 0`
pub(package) const RW_EQ_GE: u8 = 6; // `b - a <= 0`
pub(package) const RW_HYP: u8 = 7; // the tree's hypothesis `a < b`: `a - b + 1 <= 0`
pub(package) const RW_CUT: u8 = 8; // `i`: a cut of `Proof.cuts`
// `i`: `p << 1 | o`, product `p == x * y` whose operand `y` (`b` when `o` is 1, `a` when 0) the bounds
// and the splits above the leaf fix at `c`: `p - c * x <= 0` (LE) and `c * x - p <= 0` (GE).
pub(package) const RW_FIX_LE: u8 = 9;
pub(package) const RW_FIX_GE: u8 = 10;
// `i`: product `Proof.prods[i]` of two rows `L1 <= 0` and `L2 <= 0` (`prod_base`): `-(L1 * L2) <= 0`,
// each product of two atoms a product atom of its pool (`product_row`).
pub(package) const RW_PROD: u8 = 11;

// A product row (`RW_PROD`): its two rows, and the product atoms [ms, ms + mn) of `Proof.monos` its
// terms of degree 2 name.
pub(package) struct Prod {
    pub(package) a: RowRef,
    pub(package) b: RowRef,
    pub(package) ms: u32,
    pub(package) mn: u32,
}

pub(package) struct RowRef {
    pub(package) i: u32,
    pub(package) kind: u8,
}

pub(package) struct Mult {
    pub(package) m: Num,
    pub(package) r: RowRef,
}

// A node of a tree: a split, or a leaf whose multipliers are [ms, ms + mn) of `Proof.mults`.
pub(package) const N_LEAF: u8 = 0;
pub(package) const N_SPLIT: u8 = 1;

pub(package) struct TreeNode {
    pub(package) v: Num,
    pub(package) atom: u32,
    pub(package) left: u32,
    pub(package) right: u32,
    pub(package) ms: u32,
    pub(package) mn: u32,
    pub(package) kind: u8,
}

// A refutation of the rows: its root node, its hypothesis `ha < hb` (NONE: none), and the facts
// [0, upto) whose equalities it may use as rows.
pub(package) struct Tree {
    pub(package) root: u32,
    pub(package) ha: u32,
    pub(package) hb: u32,
    pub(package) upto: u32,
}

// A cut: the multipliers [ms, ms + mn) of `Proof.mults` over rows that are not a tree's own (no split,
// no hypothesis; facts [0, upto); earlier cuts).
pub(package) struct Cut {
    pub(package) ms: u32,
    pub(package) mn: u32,
    pub(package) upto: u32,
}

// How a fact `a == b` follows (`Fact.kind`).
pub(package) const F_IN: u8 = 0; // `p`: the branch's equality
pub(package) const F_TRANS: u8 = 1; // facts `p` and `q`, which share a term
pub(package) const F_CONG: u8 = 2; // one operation of `a` and `b`; per operand j, `cargs[p + j]` is NONE
// (the same term) or a fact; `q` operands
pub(package) const F_ARITH: u8 = 3; // trees `p` (hypothesis `a < b`) and `q` (`b < a`)
pub(package) const F_LIT: u8 = 4; // `p`: the branch's literal `a` (or its negation), `b` the constant of its polarity
// `a` is member `k` of `t` (`T_SEL`) and fact `p` (NONE: the same term) joins `t` with the aggregate or
// update `q`, whose member `k` is `b` (`sel_fold`); or `t` is downcast `down(y, v)` and `p` joins `y` with
// `q`, a literal of variant `v`.
pub(package) const F_SEL: u8 = 5;
// `a` is element `i` of sequence `t` (a sequence read: `seq_term`), and fact `p` (NONE: the same term) joins
// `t` with the view `q` of array `x`; `b` is member `i` of `x` (`seq_fold`), the one term the prover makes
// for that element.
pub(package) const F_SEQ: u8 = 6;

pub(package) struct Fact {
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) p: u32,
    pub(package) q: u32,
    pub(package) kind: u8,
}

// How the branch ends (`Proof.end`).
pub(package) const X_LA: u8 = 0; // `p`: a tree without a hypothesis over all the facts
pub(package) const X_NEQ: u8 = 1; // fact `p` is the branch's disequality `q`
pub(package) const X_LITS: u8 = 2; // fact `p` joins a positive and a negative literal of the branch
pub(package) const X_CONST: u8 = 3; // fact `p` joins two different constants

pub(package) struct Proof {
    pub(package) facts: Vector<Fact>,
    pub(package) cargs: Vector<u32>,
    pub(package) nodes: Vector<TreeNode>,
    pub(package) mults: Vector<Mult>,
    pub(package) trees: Vector<Tree>,
    pub(package) cuts: Vector<Cut>,
    pub(package) prods: Vector<Prod>,
    pub(package) monos: Vector<u32>,
    pub(package) end: u8,
    pub(package) p: u32,
    pub(package) q: u32,
}

extend Proof {
    pub(package) fn new() Proof {
        return Proof {
            facts: Vector::<Fact>::new(),
            cargs: Vector::<u32>::new(),
            nodes: Vector::<TreeNode>::new(),
            mults: Vector::<Mult>::new(),
            trees: Vector::<Tree>::new(),
            cuts: Vector::<Cut>::new(),
            prods: Vector::<Prod>::new(),
            monos: Vector::<u32>::new(),
            end: X_LA,
            p: NONE,
            q: NONE,
        };
    }

    pub(package) const fn clear(self: &mut Self) {
        self.facts.clear_copy();
        self.cargs.clear_copy();
        self.nodes.clear_copy();
        self.mults.clear_copy();
        self.trees.clear_copy();
        self.cuts.clear_copy();
        self.prods.clear_copy();
        self.monos.clear_copy();
        self.end = X_LA;
        self.p = NONE;
        self.q = NONE;
    }

    pub(package) fn shrink(self: &mut Self) {
        const KEEP: usize = 65536;
        const VA_CAP: usize = 8 * 1024 * 1024;
        vec_decommit_keep(&mut self.facts, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cargs, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.nodes, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.mults, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.trees, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cuts, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.prods, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.monos, KEEP, VA_CAP);
        self.end = X_LA;
        self.p = NONE;
        self.q = NONE;
    }
}

// What a branch states: its rows (terms in `pool`), its equalities and disequalities (`a << 32 | b`),
// and its literals (`term << 1 | polarity`); per theory literal, the counts of rows, equalities,
// disequalities and literals after it (`ends`).
pub(package) struct Stated {
    pub(package) rows: Vector<Row>,
    pub(package) pool: Vector<LinTerm>,
    pub(package) eqs: Vector<u64>,
    pub(package) neqs: Vector<u64>,
    pub(package) lits: Vector<u64>,
    pub(package) ends: Vector<u32>,
    pub(package) src_lits: Vector<u64>,
    pub(package) tm_ptr: usize,
    pub(package) tm_gen: u64,
    pub(package) has_mul_at: u32,
    pub(package) has_app_at: u32,
    pub(package) has_mul: bool,
    pub(package) has_app: bool,
}

extend Stated {
    pub(package) fn new() Stated {
        return Stated {
            rows: Vector::<Row>::new(),
            pool: Vector::<LinTerm>::new(),
            eqs: Vector::<u64>::new(),
            neqs: Vector::<u64>::new(),
            lits: Vector::<u64>::new(),
            ends: Vector::<u32>::new(),
            src_lits: Vector::<u64>::new(),
            tm_ptr: 0,
            tm_gen: 0,
            has_mul_at: NONE,
            has_app_at: NONE,
            has_mul: false,
            has_app: false,
        };
    }

    pub(package) const fn clear(self: &mut Self) {
        self.rows.clear_copy();
        self.pool.clear_copy();
        self.eqs.clear_copy();
        self.neqs.clear_copy();
        self.lits.clear_copy();
        self.ends.clear_copy();
        self.src_lits.clear_copy();
        self.tm_ptr = 0;
        self.tm_gen = 0;
        self.has_mul_at = NONE;
        self.has_app_at = NONE;
        self.has_mul = false;
        self.has_app = false;
        self.has_mul_at = NONE;
        self.has_app_at = NONE;
    }

    pub(package) fn shrink(self: &mut Self) {
        const KEEP: usize = 65536;
        const VA_CAP: usize = 8 * 1024 * 1024;
        vec_decommit_keep(&mut self.rows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.pool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.eqs, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.neqs, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lits, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ends, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.src_lits, KEEP, VA_CAP);
        self.tm_ptr = 0;
        self.tm_gen = 0;
        self.has_mul_at = NONE;
        self.has_app_at = NONE;
        self.has_mul = false;
        self.has_app = false;
    }
}

const ST_NO_OPND_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
const ST_LIN_OP_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_NEG as u64 | 1u64 << T_MUL as u64;

@always_inline
const fn mark_atom_flags(tm: &Terms, st: &mut Stated, atom: u32) {
    let x = tm.ref_at(atom);
    if (ST_NO_OPND_MASK >> (x.op & 63) as u64 & 1u64) == 0 {
        st.has_app = true;
        if x.op == T_MUL && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
            st.has_mul = true;
        }
    }
}

// The row `a - b + off <= 0` into `st`. False when the form does not fit.
fn add_le(tm: &Terms, st: &mut Stated, a: u32, b: u32, off: i64, lin: &mut Vector<LinTerm>, stack: &mut Vector<LinTerm>) bool {
    let xa = tm.ref_at(a);
    let xb = tm.ref_at(b);
    let opa = xa.op;
    let opb = xb.op;
    // Fast path for non-linear atoms and integer constants (no `lin_form`, no `merge_terms`).
    let lin_a = (ST_LIN_OP_MASK >> (opa & 63) as u64 & 1u64) != 0;
    let lin_b = (ST_LIN_OP_MASK >> (opb & 63) as u64 & 1u64) != 0;
    if !lin_a && !lin_b {
        let mut k = Num { raw: off as u64 << 1 };
        if opa == T_INT {
            let va = tm.num(xa);
            if likely((va.raw & 1) == 0) {
                if let Some(s) = (k.raw as i64).checked_add(va.raw as i64) {
                    k = Num { raw: s as u64 };
                } else if let Some(s2) = ck(k.checked_add(&va)) {
                    k = s2;
                } else {
                    return false;
                }
            } else if let Some(s2) = ck(k.checked_add(&va)) {
                k = s2;
            } else {
                return false;
            }
        }
        if opb == T_INT {
            let vb = tm.num(xb);
            if likely((k.raw & 1) == 0 && (vb.raw & 1) == 0) {
                if let Some(s) = (k.raw as i64).checked_sub(vb.raw as i64) {
                    k = Num { raw: s as u64 };
                } else if let Some(s2) = ck(k.checked_sub(&vb)) {
                    k = s2;
                } else {
                    return false;
                }
            } else if let Some(s2) = ck(k.checked_sub(&vb)) {
                k = s2;
            } else {
                return false;
            }
        }
        let start = st.pool.len() as u32;
        if opa != T_INT && opb != T_INT {
            if a == b {
                st.rows.push(Row { k: k, start: start, len: 0 });
                return true;
            }
            let one = Num { raw: 2u64 };
            let neg1 = Num { raw: 0xFFFFFFFFFFFFFFFEu64 };
            if a < b {
                st.pool.push(LinTerm { c: one, atom: a });
                st.pool.push(LinTerm { c: neg1, atom: b });
            } else {
                st.pool.push(LinTerm { c: neg1, atom: b });
                st.pool.push(LinTerm { c: one, atom: a });
            }
            mark_atom_flags(tm, st, a);
            mark_atom_flags(tm, st, b);
            st.rows.push(Row { k: k, start: start, len: 2 });
            return true;
        }
        if opa != T_INT {
            st.pool.push(LinTerm { c: Num { raw: 2u64 }, atom: a });
            mark_atom_flags(tm, st, a);
            st.rows.push(Row { k: k, start: start, len: 1 });
            return true;
        }
        if opb != T_INT {
            st.pool.push(LinTerm { c: Num { raw: 0xFFFFFFFFFFFFFFFEu64 }, atom: b });
            mark_atom_flags(tm, st, b);
            st.rows.push(Row { k: k, start: start, len: 1 });
            return true;
        }
        st.rows.push(Row { k: k, start: start, len: 0 });
        return true;
    }
    lin.clear_copy();
    let mut k = wide(off);
    if !lin_form(tm, a, Num::one(), &mut k, lin, stack) || !lin_form(tm, b, wide(-1), &mut k, lin, stack) {
        return false;
    }
    let n = lin.len();
    let e = switch merge_terms(lin, 0, n) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    let start = st.pool.len() as u32;
    let ls = lin.as_slice();
    for j in 0..e {
        let lt = ls[j];
        st.pool.push(lt);
        mark_atom_flags(tm, st, lt.atom);
    }
    st.rows.push(Row { k: k, start: start, len: e as u32 });
    return true;
}

// Emit both `a - b <= 0` and `b - a <= 0` for integer equality `a == b` by negating the first row directly.
fn add_eq_rows(tm: &Terms, st: &mut Stated, a: u32, b: u32, lin: &mut Vector<LinTerm>, stack: &mut Vector<LinTerm>) bool {
    if !add_le(tm, st, a, b, 0, lin, stack) {
        return false;
    }
    let r0 = st.rows[st.rows.len() - 1];
    let nk = if likely((r0.k.raw & 1) == 0 && r0.k.raw != 1u64 << 63) {
        Num { raw: 0u64.wrapping_sub(r0.k.raw) }
    } else if let Some(v) = ck(Num::zero().checked_sub(&r0.k)) {
        v
    } else {
        return false;
    };
    let len = r0.len as usize;
    let start2 = st.pool.len() as u32;
    st.pool.reserve(len);
    for j in 0..len {
        let lt = st.pool[r0.start as usize + j];
        let nc = if likely((lt.c.raw & 1) == 0 && lt.c.raw != 1u64 << 63) {
            Num { raw: 0u64.wrapping_sub(lt.c.raw) }
        } else if let Some(v) = ck(Num::zero().checked_sub(&lt.c)) {
            v
        } else {
            return false;
        };
        st.pool.push(LinTerm { c: nc, atom: lt.atom });
    }
    st.rows.push(Row { k: nk, start: start2, len: r0.len });
    return true;
}

// What theory literal `l` (`blast::tlit`) states, into `st`: an order of integers is a row, an
// equality of integers two rows and an equality, its orders (SEL_LT, SEL_GT) a row each; an equality
// of other values an equality or a disequality; every other atom a literal. False when a row does not
// fit. `lin` and `stack` are scratch.
pub(package) fn state_lit(tm: &Terms, st: &mut Stated, l: u64, lin: &mut Vector<LinTerm>, stack: &mut Vector<LinTerm>) bool {
    let t = (l >> 3) as u32;
    let sel = l >> 1 & 3;
    let pos = (l & 1) != 0;
    let x = tm.at(t);
    // Only a comparison's operands are terms (an unknown's `a` is its number).
    let ints = (x.op == T_LT || x.op == T_LE || x.op == T_EQ || x.op == T_NE) && tm.is_int(x.a) && tm.is_int(x.b);
    if sel != SEL_ATOM {
        if !(x.op == T_EQ || x.op == T_NE) || !ints || sel > SEL_GT {
            return false;
        }
        // `a < b` (SEL_LT) or `b < a`, or (negative) `b <= a` or `a <= b`.
        let (p, q) = pick(sel == SEL_LT, (x.a, x.b), (x.b, x.a));
        return if pos {
            add_le(tm, st, p, q, 1, lin, stack)
        } else {
            add_le(tm, st, q, p, 0, lin, stack)
        };
    }
    if (x.op == T_LT || x.op == T_LE) && ints {
        // pos: a - b + (1 or 0) <= 0; else b - a + (0 or 1) <= 0
        return if pos {
            add_le(tm, st, x.a, x.b, pick(x.op == T_LT, 1i64, 0), lin, stack)
        } else {
            add_le(tm, st, x.b, x.a, pick(x.op == T_LT, 0i64, 1), lin, stack)
        };
    }
    if (x.op == T_EQ || x.op == T_NE) && ints {
        if x.op == T_EQ == pos {
            if !add_eq_rows(tm, st, x.a, x.b, lin, stack) {
                return false;
            }
            st.eqs.push(pair(x.a, x.b));
        }
        return true;
    }
    if x.op == T_EQ || x.op == T_NE {
        if x.op == T_EQ == pos {
            st.eqs.push(pair(x.a, x.b));
        } else {
            st.neqs.push(pair(x.a, x.b));
        }
    }
    st.lits.push(t as u64 << 1 | pos as u64);
    return true;
}

// What theory literals state, built by the kernel only (`Kernel::state`): the solvers read it (`get`)
// and hand it back with their proof (`Kernel::lemma`), so the rows the kernel checks are the literals'.
pub(package) struct Built {
    st: Stated,
}

extend Built {
    fn new() Built {
        return Built { st: Stated::new() };
    }

    const fn clear(self: &mut Self) {
        self.st.clear();
    }

    pub(package) const fn get(self: &Self) &Stated {
        return &self.st;
    }
}

const HINT_SAT: u32 = NONE - 1;

// Scan hint clause `cl` under 3-state `vp` (0 unset, 1 true, 2 false):
// returns HINT_SAT if satisfied or >= 2 unset literals, NONE if all false (conflict), else the sole unset lit.
@always_inline
const fn scan_hint(cl: []u32, vp: []u8) u32 {
    let nl = vp.len();
    let clen = cl.len();
    if clen == 2 {
        let l0 = cl[0];
        let l1 = cl[1];
        let i0 = l0 as usize;
        let i1 = l1 as usize;
        if unlikely(i0 >= nl || i1 >= nl) {
            return HINT_SAT;
        }
        let v0 = vp[i0];
        let v1 = vp[i1];
        if unlikely(v0 == 1 || v1 == 1) {
            return HINT_SAT;
        }
        let u0 = v0 == 0;
        let u1 = v1 == 0 && l1 != l0;
        if unlikely(u0 && u1) {
            return HINT_SAT;
        }
        return pick(u0, l0, pick(u1, l1, NONE));
    }
    if clen == 3 {
        let l0 = cl[0];
        let l1 = cl[1];
        let l2 = cl[2];
        let i0 = l0 as usize;
        let i1 = l1 as usize;
        let i2 = l2 as usize;
        if unlikely(i0 >= nl || i1 >= nl || i2 >= nl) {
            return HINT_SAT;
        }
        let v0 = vp[i0];
        let v1 = vp[i1];
        let v2 = vp[i2];
        if unlikely(v0 == 1 || v1 == 1 || v2 == 1) {
            return HINT_SAT;
        }
        let mut free = pick(v0 == 0, l0, NONE);
        let mut nfree: u32 = (v0 == 0) as u32;
        let u1 = v1 == 0 && l1 != free;
        free = pick(u1, l1, free);
        nfree += u1 as u32;
        let u2 = v2 == 0 && l2 != free;
        free = pick(u2, l2, free);
        nfree += u2 as u32;
        return pick(nfree > 1, HINT_SAT, free);
    }
    let mut free = NONE;
    let mut nfree: u32 = 0;
    for q in 0..clen {
        let l = cl[q];
        let li = l as usize;
        if unlikely(li >= nl) {
            return HINT_SAT;
        }
        let v = vp[li];
        if unlikely(v == 1) {
            return HINT_SAT;
        }
        let is_u = v == 0 && l != free;
        free = pick(is_u, l, free);
        nfree += is_u as u32;
        if unlikely(nfree > 1) {
            return HINT_SAT;
        }
    }
    return pick(nfree > 1, HINT_SAT, free);
}

// The LRAT checker's clauses (batch: spans into `proof`; online: unified spans over `cnf` and
// `cl_lits`, storing only derived clause literals and zero hints) and grow-only 3-state assignment.
pub(package) struct Lrat {
    spans: Vector<u64>, // batch: ls << 32 | (ls + n); online: bit63=0 -> orig idx, bit63=1 -> derived (start<<31|len)
    cl_lits: Vector<u32>,
    val: Vector<u8>, // 0 unset, 1 true, 2 false (always all-0 between steps)
    touched: Vector<u32>,
    touched_len: usize,
    step_hints: Vector<u64>, // batch: hs << 32 | used_nh per derived step (for backward core extraction)
    step_used: Vector<u16>,
    orig_used: Vector<u16>,
    core_stamp: u16,
    pub(package) core_valid: bool,
    pub(package) cnf: *const Cnf,
    orig_n: u32,
    ok: bool,
    derived_empty: bool,
    step_holds: bool,
    dump_pf: Vector<u32>,
    dump_nh_pos: usize,
}

extend Lrat {
    pub(package) fn new() Lrat {
        return Lrat {
            spans: Vector::<u64>::new(),
            cl_lits: Vector::<u32>::new(),
            val: Vector::<u8>::new(),
            touched: Vector::<u32>::new(),
            touched_len: 0,
            step_hints: Vector::<u64>::new(),
            step_used: Vector::<u16>::new(),
            orig_used: Vector::<u16>::new(),
            core_stamp: 0,
            core_valid: false,
            cnf: null,
            orig_n: 0,
            ok: false,
            derived_empty: false,
            step_holds: false,
            dump_pf: Vector::<u32>::new(),
            dump_nh_pos: 0,
        };
    }

    fn bump_core_stamp(self: &mut Self, orig_n: usize, nsteps: usize) u16 {
        self.core_stamp = self.core_stamp.wrapping_add(1);
        if unlikely(self.core_stamp == 0) {
            zero_vec(&mut self.orig_used);
            zero_vec(&mut self.step_used);
            self.core_stamp = 1;
        }
        if self.orig_used.len() <= orig_n {
            vec_grow_zero_u16(&mut self.orig_used, orig_n + 1);
        }
        if self.step_used.len() < nsteps {
            vec_grow_zero_u16(&mut self.step_used, nsteps);
        }
        return self.core_stamp;
    }

    pub(package) const fn orig_used_in(self: &Self, c0: u32, c1: u32) bool {
        if !self.core_valid || c0 >= c1 {
            return false;
        }
        let s = self.orig_used.as_slice();
        let hi = (c1 as usize).min(s.len());
        let st = self.core_stamp;
        let mut i = c0 as usize;
        while i < hi {
            if s[i] == st {
                return true;
            }
            i += 1;
        }
        return false;
    }

    // Whether any buffer dirtied enough physical pages to warrant tail decommit on pool return.
    pub(package) const fn needs_shrink(self: &Self) bool {
        return self.cl_lits.len() > 131072 || self.spans.len() > 65536 || self.val.len() > 131072 || self.step_hints.len() > 65536;
    }

    // Tighter threshold for light-tier pool slots so wide light pools stay low-RSS between blasts.
    pub(package) const fn needs_shrink_light(self: &Self) bool {
        return self.cl_lits.len() > 65536 || self.spans.len() > 32768 || self.val.len() > 65536 || self.step_hints.len() > 32768;
    }

    pub(package) fn shrink(self: &mut Self, tight: bool) {
        let keep: usize = pick(tight, 16384, 65536);
        let va_cap: usize = pick(tight, 32 * 1024 * 1024, 32 * 1024 * 1024);
        let va_lits: usize = pick(tight, 64 * 1024 * 1024, 64 * 1024 * 1024);
        vec_decommit_keep(&mut self.spans, keep, va_cap);
        vec_decommit_keep(&mut self.cl_lits, keep, va_lits);
        vec_decommit_keep(&mut self.val, keep, va_cap);
        vec_decommit_keep(&mut self.touched, keep, 8 * 1024 * 1024);
        vec_decommit_keep(&mut self.step_hints, keep, va_cap);
        vec_decommit_keep(&mut self.step_used, keep, va_cap);
        vec_decommit_keep(&mut self.orig_used, keep, va_cap);
        self.touched_len = 0;
        self.core_valid = false;
        self.cnf = null;
        self.orig_n = 0;
        self.ok = false;
        self.derived_empty = false;
        self.step_holds = false;
    }

    // Bind `cnf` lazily for hybrid LRAT verification: allocates nothing until a proof spills or refutes.
    pub(package) const fn begin(self: &mut Self, cnf: &Cnf) {
        self.cnf = cnf;
        self.orig_n = cnf.ends_len as u32;
        self.core_valid = false;
        self.ok = false;
        self.derived_empty = false;
        self.step_holds = false;
    }

    // Begin verifying derived clause `id` with literals `lits[0..nlits]` in online mode: negates them into `val`.
    pub(package) fn step_begin(self: &mut Self, id: u32, lits: []u32) bool {
        let nlits = lits.len();
        if unlikely(!self.ok || self.cnf == null || id != self.orig_n + self.spans.len() as u32 + 1) {
            self.ok = false;
            return false;
        }
        let nl = 2 * (unsafe (*self.cnf).nv) as usize;
        let nl32 = nl as u32;
        if unlikely(self.val.len() < nl) {
            self.val.resize_default(nl);
        }
        if unlikely(nlits > self.touched.len()) {
            vec_grow_zero_u32(&mut self.touched, nlits.max(self.touched.len() * 2).max(64));
        }
        let vp = self.val.as_mut_slice();
        let tp = self.touched.as_mut_slice();
        self.touched_len = 0;
        let mut holds = false;
        for j in 0..nlits {
            let l = lits[j];
            if unlikely(l >= nl32) {
                self.undo();
                self.ok = false;
                return false;
            }
            if vp[l as usize] == 1 {
                holds = true;
            }
            let nl_l = (l ^ 1) as usize;
            if vp[nl_l] == 0 {
                vp[nl_l] = 1;
                vp[l as usize] = 2;
                tp[self.touched_len] = l ^ 1;
                self.touched_len += 1;
            }
        }
        self.step_holds = holds;
        if unlikely(dump_enabled()) {
            self.dump_pf.push(id);
            self.dump_pf.push(nlits as u32);
            for j in 0..nlits {
                self.dump_pf.push(lits[j]);
            }
            self.dump_nh_pos = self.dump_pf.len();
            self.dump_pf.push(0);
        }
        return true;
    }

    // Apply one LRAT hint `h` to the active online step `id`.
    @always_inline
    pub(package) fn step_hint(self: &mut Self, h: u32, id: u32) {
        if !self.ok || self.step_holds {
            return;
        }
        if unlikely(dump_enabled()) {
            self.dump_pf.push(h);
            self.dump_pf[self.dump_nh_pos] += 1;
        }
        if unlikely(h == 0 || h >= id) {
            self.ok = false;
            return;
        }
        let cnf = unsafe &*self.cnf;
        let nl = cnf.nv as usize * 2;
        if unlikely(nl > self.val.len()) {
            self.ok = false;
            return;
        }
        let vp_ro = self.val.index_range(0..nl);
        let m = self.orig_n;
        let res = if h <= m {
            let ep = cnf.ends_slice();
            let cs = if h == 1 {
                0usize
            } else {
                ep[(h - 2) as usize] as usize
            };
            let ce = ep[(h - 1) as usize] as usize;
            let clp = cnf.lits_slice();
            if unlikely(cs > ce || ce > cnf.lits_len || ce > clp.len()) {
                HINT_SAT
            } else {
                scan_hint(clp[cs..ce], vp_ro)
            }
        } else {
            let sp = self.spans[(h - m - 1) as usize];
            let cs = (sp >> 32) as usize;
            let clen = (sp & 0xFFFFFFFFu64) as usize;
            if unlikely(cs + clen > self.cl_lits.len()) {
                HINT_SAT
            } else {
                scan_hint(self.cl_lits.index_range(cs..cs + clen), vp_ro)
            }
        };
        if unlikely(res == HINT_SAT) {
            self.ok = false;
            return;
        }
        if self.core_valid && h <= m && h as usize < self.orig_used.len() {
            self.orig_used[h as usize] = self.core_stamp;
        }
        if unlikely(res == NONE) {
            self.step_holds = true;
            return;
        }
        let rl = res as usize;
        if self.val[rl] == 0 {
            if unlikely(self.touched_len >= self.touched.len()) {
                vec_grow_zero_u32(&mut self.touched, (self.touched.len() * 2).max(64));
            }
            self.val[rl] = 1;
            self.val[rl ^ 1] = 2;
            self.touched[self.touched_len] = res;
            self.touched_len += 1;
        }
    }

    // Finish the active online step: restore `val`, verify RUP, and record derived clause literals (zero hints).
    pub(package) fn step_end(self: &mut Self, lits: []u32) bool {
        let nlits = lits.len();
        self.undo();
        if unlikely(!self.ok || !self.step_holds) {
            self.ok = false;
            return false;
        }
        if nlits == 0 {
            self.derived_empty = true;
            self.spans.push(0);
            if unlikely(dump_enabled()) {
                dump_lrat(unsafe &*self.cnf, &self.dump_pf, self.dump_pf.len());
            }
            return true;
        }
        let start = self.cl_lits.len();
        if unlikely(start > 0xFFFFFFFFusize || nlits > 0xFFFFFFFFusize) {
            self.ok = false;
            return false;
        }
        self.cl_lits.extend_from_slice(lits);
        self.spans.push(start as u64 << 32 | nlits as u64);
        return true;
    }

    // Initialize online mode on proof spill and replay the buffered prefix `buf`.
    pub(package) fn replay_buf(self: &mut Self, buf: []u32) bool {
        let len = buf.len();
        if unlikely(self.cnf == null) {
            self.ok = false;
            return false;
        }
        self.spans.clear_copy();
        self.cl_lits.clear_copy();
        if unlikely(dump_enabled()) {
            self.dump_pf.clear_copy();
        }
        let _ = self.bump_core_stamp(self.orig_n as usize, 0);
        self.core_valid = true;
        self.ok = true;
        self.derived_empty = false;
        self.step_holds = false;
        let nl = 2 * (unsafe (*self.cnf).nv) as usize;
        if self.val.len() < nl {
            self.val.resize_default(nl);
        }
        let mut p: usize = 0;
        for _s in 0..len {
            if p >= len {
                break;
            }
            if unlikely(p + 2 > len) {
                self.ok = false;
                return false;
            }
            let id = buf[p];
            let n = buf[p + 1] as usize;
            let ls = p + 2;
            if unlikely(ls + n + 1 > len) {
                self.ok = false;
                return false;
            }
            let nh = buf[ls + n] as usize;
            let hs = ls + n + 1;
            if unlikely(hs + nh > len) {
                self.ok = false;
                return false;
            }
            p = hs + nh;
            let slice = buf[ls..ls + n];
            if !self.step_begin(id, slice) {
                return false;
            }
            for j in hs..hs + nh {
                self.step_hint(buf[j], id);
            }
            if !self.step_end(slice) {
                return false;
            }
        }
        return self.ok;
    }

    // Fast verification for a complete non-spilled buffered proof (zero `cl_lits` copy).
    pub(package) fn check_buf(self: &mut Self, buf: []u32) bool {
        if unlikely(self.cnf == null) {
            self.ok = false;
            self.derived_empty = false;
            return false;
        }
        let ok = self.check_raw(unsafe &*self.cnf, buf);
        self.ok = ok;
        self.derived_empty = ok;
        return ok;
    }

    // Whether hybrid verification succeeded and derived the empty clause.
    pub(package) const fn proved(self: &Self) bool {
        return self.ok && self.derived_empty;
    }

    // Whether `proof` (steps `id, n, n literals, m, m hints`) derives the empty clause from `cnf`. The
    // clauses of `cnf` have ids 1 to its count; each step adds the next id. A step holds when its hints,
    // each an earlier clause, become unit in turn and then empty under the negation of its literals.
    pub(package) fn check(self: &mut Self, cnf: &Cnf, proof: &Vector<u32>) bool {
        return self.check_raw(cnf, proof.as_slice());
    }

    fn check_raw(self: &mut Self, cnf: &Cnf, pf: []u32) bool {
        let pf_len = pf.len();
        let m = cnf.ends_len as u32;
        self.spans.clear_copy();
        self.step_hints.clear_copy();
        self.core_valid = false;
        let nv = cnf.nv as usize;
        let nl = 2 * nv;
        if self.val.len() < nl {
            self.val.resize_default(nl);
        }
        let cnf_lp_all = cnf.lits_slice();
        let cnf_ep_all = cnf.ends_slice();
        let cnf_lits_len = cnf.lits_len.min(cnf_lp_all.len());
        let m_len = (m as usize).min(cnf_ep_all.len());
        let cnf_lp = cnf_lp_all[0..cnf_lits_len];
        let cnf_ep = cnf_ep_all[0..m_len];
        let mut p: usize = 0;
        for _s in 0..pf_len {
            if p + 2 > pf_len {
                return false;
            }
            let id = pf[p];
            let n = pf[p + 1] as usize;
            if id != m + self.spans.len() as u32 + 1 || p + 3 + n > pf_len {
                return false;
            }
            let ls = p + 2;
            let nh = pf[ls + n] as usize;
            let hs = ls + n + 1;
            if hs + nh > pf_len {
                return false;
            }
            p = hs + nh;
            let step_need = n + nh;
            if unlikely(step_need > self.touched.len()) {
                self.touched.resize_default(step_need.max(self.touched.len() * 2).max(64));
            }
            let mut tlen: usize = 0;
            let mut holds = false;
            let mut used_nh: usize = 0;
            let mut ok_step = true;
            {
                let vp = self.val.index_range_mut(0..nl);
                let tp = self.touched.index_range_mut(0..step_need);
                let lits_sl = pf[ls..ls + n];
                for j in 0..n {
                    let l = lits_sl[j];
                    let li = l as usize;
                    if unlikely(li >= nl) {
                        ok_step = false;
                        break;
                    }
                    // A literal and its negation: the clause holds by itself.
                    if vp[li] == 1 {
                        holds = true;
                    }
                    let nl_l = li ^ 1;
                    if unlikely(nl_l >= nl) {
                        ok_step = false;
                        break;
                    }
                    if vp[nl_l] == 0 {
                        vp[nl_l] = 1;
                        vp[li] = 2;
                        if likely(tlen < step_need) {
                            tp[tlen] = l ^ 1;
                            tlen += 1;
                        }
                    }
                }
                if ok_step && !holds {
                    let hints_sl = pf[hs..hs + nh];
                    let spans_sl = self.spans.as_slice();
                    let spans_len = spans_sl.len();
                    for j in 0..nh {
                        used_nh = j + 1;
                        let h = hints_sl[j];
                        if unlikely(h == 0 || h >= id) {
                            ok_step = false;
                            break;
                        }
                        let res = if h <= m {
                            let h1 = (h - 1) as usize;
                            if unlikely(h1 >= m_len) {
                                HINT_SAT
                            } else {
                                let cs = if h == 1 {
                                    0usize
                                } else {
                                    cnf_ep[h1 - 1] as usize
                                };
                                let ce = cnf_ep[h1] as usize;
                                if unlikely(cs > ce || ce > cnf_lits_len) {
                                    HINT_SAT
                                } else {
                                    scan_hint(cnf_lp[cs..ce], vp)
                                }
                            }
                        } else {
                            let si = (h - m - 1) as usize;
                            if unlikely(si >= spans_len) {
                                HINT_SAT
                            } else {
                                let sp = spans_sl[si];
                                let s_lo = (sp >> 32) as usize;
                                let s_hi = (sp & 0xFFFFFFFFu64) as usize;
                                if unlikely(s_lo > s_hi || s_hi > pf_len) {
                                    HINT_SAT
                                } else {
                                    scan_hint(pf[s_lo..s_hi], vp)
                                }
                            }
                        };
                        if unlikely(res == HINT_SAT) {
                            ok_step = false;
                            break;
                        }
                        if unlikely(res == NONE) {
                            holds = true;
                            break;
                        }
                        let rl = res as usize;
                        let rlo = rl ^ 1;
                        if likely(rl < nl && rlo < nl) && vp[rl] == 0 {
                            vp[rl] = 1;
                            vp[rlo] = 2;
                            if likely(tlen < step_need) {
                                tp[tlen] = res;
                                tlen += 1;
                            }
                        }
                    }
                }
                for ti in 0..tlen {
                    let tl = tp[ti] as usize;
                    let tlo = tl ^ 1;
                    if likely(tl < nl && tlo < nl) {
                        vp[tl] = 0;
                        vp[tlo] = 0;
                    }
                }
            }
            self.touched_len = 0;
            if unlikely(!ok_step || !holds) {
                return false;
            }
            if n == 0 {
                // Backward reachability from the empty clause over verified LRAT hints -> exact UNSAT core.
                let nsteps = self.spans.len();
                let now = self.bump_core_stamp(m as usize, nsteps);
                let oup = self.orig_used.as_mut_slice();
                let sup = self.step_used.as_mut_slice();
                for j in hs..hs + used_nh {
                    let h = pf[j];
                    if h <= m {
                        oup[h as usize] = now;
                    } else {
                        sup[(h - m - 1) as usize] = now;
                    }
                }
                let shp = self.step_hints.as_slice();
                let mut si = nsteps;
                while si > 0 {
                    si -= 1;
                    if sup[si] != now {
                        continue;
                    }
                    let sh = shp[si];
                    let sh_hs = (sh >> 32) as usize;
                    let sh_nh = (sh & 0xFFFFFFFFu64) as usize;
                    for j in sh_hs..sh_hs + sh_nh {
                        let h = pf[j];
                        if h <= m {
                            oup[h as usize] = now;
                        } else {
                            sup[(h - m - 1) as usize] = now;
                        }
                    }
                }
                self.core_valid = true;
                if unlikely(dump_enabled()) {
                    dump_lrat(cnf, pf, p);
                }
                return true;
            }
            self.spans.push(ls as u64 << 32 | (ls + n) as u64);
            self.step_hints.push(hs as u64 << 32 | used_nh as u64);
        }
        return false;
    }

    // Verify an incremental LRAT proof containing interleaved original-clause markers
    // `(id, LRAT_ORIG_TAG, cnf_idx)` and derived RUP steps against `cnf`.
    // Succeeds when either the empty clause `[]` or the unit clause `[assump ^ 1]` is derived.
    pub(package) fn check_inc(self: &mut Self, cnf: &Cnf, assump: u32, pf: []u32) bool {
        let pf_len = pf.len();
        self.spans.clear_copy();
        let nv = cnf.nv as usize;
        let nl = 2 * nv;
        let nl32 = nl as u32;
        if self.val.len() < nl {
            self.val.resize_default(nl);
        }
        let cnf_lp = cnf.lits_slice();
        let cnf_ep = cnf.ends_slice();
        let cnf_nc = cnf.ends_len as u32;
        let cnf_lits_len = cnf.lits_len;
        let want_unit = if assump != NONE {
            assump ^ 1
        } else {
            NONE
        };
        let mut p: usize = 0;
        for _s in 0..pf_len {
            if p >= pf_len {
                break;
            }
            if p + 2 > pf_len {
                return false;
            }
            let id = pf[p];
            let n_raw = pf[p + 1];
            if id != self.spans.len() as u32 + 1 {
                return false;
            }
            if n_raw == LRAT_ORIG_TAG {
                if p + 3 > pf_len {
                    return false;
                }
                let ci = pf[p + 2];
                if ci >= cnf_nc {
                    return false;
                }
                if want_unit != NONE {
                    let cs = if ci == 0 {
                        0usize
                    } else {
                        cnf_ep[ci as usize - 1] as usize
                    };
                    let ce = cnf_ep[ci as usize] as usize;
                    if cs <= ce && ce <= cnf_lits_len {
                        let mut only_want = true;
                        for q in cs..ce {
                            if cnf_lp[q] != want_unit {
                                only_want = false;
                                break;
                            }
                        }
                        if only_want {
                            if unlikely(dump_enabled()) {
                                dump_lrat_inc(cnf, pf, p + 3, want_unit);
                            }
                            return true;
                        }
                    }
                }
                self.spans.push(ci);
                p += 3;
                continue;
            }
            let n = n_raw as usize;
            if n >= 0x7FFFFFFF || p + 3 + n > pf_len {
                return false;
            }
            let ls = p + 2;
            let nh = pf[ls + n] as usize;
            let hs = ls + n + 1;
            if hs + nh > pf_len {
                return false;
            }
            p = hs + nh;
            let step_need = n + nh;
            if unlikely(step_need > self.touched.len()) {
                self.touched.resize_default(step_need.max(self.touched.len() * 2).max(64));
            }
            self.touched_len = 0;
            let mut holds = false;
            for j in ls..ls + n {
                let l = pf[j];
                if l >= nl32 {
                    self.undo();
                    return false;
                }
                if self.val[l as usize] == 1 {
                    holds = true;
                }
                let nl_l = (l ^ 1) as usize;
                if self.val[nl_l] == 0 {
                    self.val[nl_l] = 1;
                    self.val[l as usize] = 2;
                    self.touched[self.touched_len] = l ^ 1;
                    self.touched_len += 1;
                }
            }
            if !holds {
                for j in hs..hs + nh {
                    let h = pf[j];
                    if unlikely(h == 0 || h >= id) {
                        self.undo();
                        return false;
                    }
                    let sp = self.spans[(h - 1) as usize];
                    let res = if sp >> 63 == 0 {
                        let ci = sp as usize;
                        let cs = if ci == 0 {
                            0usize
                        } else {
                            cnf_ep[ci - 1] as usize
                        };
                        let ce = cnf_ep[ci] as usize;
                        if unlikely(cs > ce || ce > cnf_lits_len || ce > cnf_lp.len()) {
                            HINT_SAT
                        } else {
                            scan_hint(cnf_lp[cs..ce], self.val.index_range(0..nl))
                        }
                    } else {
                        let d_ls = (sp & 0xFFFFFFFFu64) as usize;
                        let d_n = (sp >> 32 & 0x7FFFFFFFu64) as usize;
                        if unlikely(d_ls + d_n > pf_len) {
                            HINT_SAT
                        } else {
                            scan_hint(pf[d_ls..d_ls + d_n], self.val.index_range(0..nl))
                        }
                    };
                    if unlikely(res == HINT_SAT) {
                        self.undo();
                        return false;
                    }
                    if unlikely(res == NONE) {
                        holds = true;
                        break;
                    }
                    let rl = res as usize;
                    if self.val[rl] == 0 {
                        self.val[rl] = 1;
                        self.val[rl ^ 1] = 2;
                        self.touched[self.touched_len] = res;
                        self.touched_len += 1;
                    }
                }
            }
            self.undo();
            if !holds {
                return false;
            }
            if n == 0 || want_unit != NONE && n == 1 && pf[ls] == want_unit {
                if unlikely(dump_enabled()) {
                    dump_lrat_inc(cnf, pf, p, want_unit);
                }
                return true;
            }
            self.spans.push(1u64 << 63 | n as u64 << 32 | ls as u64);
        }
        return false;
    }

    const fn undo(self: &mut Self) {
        let n = self.touched_len;
        let tp = self.touched.as_slice();
        let vp = self.val.as_mut_slice();
        for j in 0..n {
            let l = tp[j] as usize;
            vp[l] = 0;
            vp[l ^ 1] = 0;
        }
        self.touched_len = 0;
    }
}

// Marker word in incremental LRAT proofs indicating `(id, LRAT_ORIG_TAG, cnf_idx)`.
pub(package) const LRAT_ORIG_TAG: u32 = 0xFFFFFFFFu32;

// The checker's scratch.
pub(package) struct Kernel {
    acc: Vector<LinTerm>,
    row: Vector<LinTerm>,
    stack: Vector<LinTerm>,
    ops_a: Vector<u32>,
    ops_b: Vector<u32>,
    path: Vector<u64>, // the split sides above a node: node << 1 | right
    todo: Vector<Visit>,
    // The cuts built so far, in order: [0, ncut) of `Proof.cuts`, each one's row or its failure.
    ncut: u32,
    cut_ok: Vector<bool>,
    cut_rows: Vector<Row>,
    cut_pool: Vector<LinTerm>,
    cacc: Vector<LinTerm>,
    // The lemmas accepted (`lems`, each one's literals sorted, indexed by `lwatch`), the skeleton
    // with their clauses (`seal`), the bits of the last literals blasted (`blits`), the LRAT scratch.
    lems: Vector<u64>,
    lwatch: Vector<LemmaWatch>,
    have: Vector<u64>,
    sub_slot: Vector<u32>, // packed `(stamp << 8) | bits`
    sub_now: u32,
    // The lemmas by their greatest literal (`subsumed`, intrusive list in `lwatch`); the first lemma
    // of the current refutation, and the earlier ones it used (`seal`).
    lwatch_h: Vector<u64>, // packed `(stamp << 32) | val`
    lwatch_h_now: u32,
    lwatch_head: HashU64U32, // overflow only for literals `k0 >= LWATCH_FAST_CAP`
    lwatch_has_ovf: bool,
    sub_heads: Vector<u32>,
    lwatch_bm0: u64,
    lwatch_bm1: u64,
    lwatch_bm2: u64,
    lwatch_bm3: u64,
    lwatch_min_len: usize,
    call0: u32,
    lused: Vector<u32>,
    lused_stamp: Vector<u16>,
    lused_now: u16,
    // What the skeleton holds of the current refutation (`seal`): its formulas, the lemmas before
    // `sk_lems`, and the earlier refutations' lemmas `lused` names before `sk_used`.
    pub(package) last_blast_exact: bool,
    pub(package) last_blast_fixed: Vector<u64>,
    sk_on: bool,
    sk_inc_on: bool,
    pub(package) sk_inc_gen: u32,
    pub(package) sk_assump: u32,
    sk_goal_acts: HashU32U32,
    sk_lems: u32,
    sk_used: u32,
    // The formulas the first call of the refutation encoded: a later call with others is refused.
    sk_hyps: Vector<u32>,
    sk_goal: u32,
    sk: Blaster,
    pub(package) bl: Blaster,
    blits: Vector<u64>,
    pub(package) lr: Lrat,
    // The stated entries the last `check` read (`U_ROW`, `U_EQ`, `U_NEQ`, `U_LIT` << 32 | index): the
    // literals that made them are the lemma (`core`).
    used: Vector<u64>,
    // Reusable scratch for `state`/`lemma`, `core`, and `seal`.
    st_scratch: Built,
    st_tm_len: usize,
    core_mark: Vector<bool>,
    seal_c: Vector<u64>,
}

// Packed 32-byte lemma watch header: intrusive next, `[start, end)` span in `lems`, and a 128-bit
// `u64x2` bloom mask fetched in one cache line during `Kernel::subsumed`.
@derive(Copy)
struct LemmaWatch {
    next: u32,
    start: u32,
    end: u32,
    _pad: u32,
    mask: u64x2,
}

// A node of a tree to check: the length of the path above its parent, and its parent's side
// (NO_MARK for the root).
struct Visit {
    node: u32,
    depth: u32,
    mark: u64,
}

const NO_MARK: u64 = 0xFFFFFFFFFFFFFFFFu64;

// The lemmas kept across refutations until the terms are cleared (`Kernel::forget`), and their literals.
const LEMMAS_KEPT: usize = 4096;
const LEMMA_LITS_KEPT: usize = 131072;

// The kinds of stated entries a check reads (`Kernel.used`).
const U_ROW: u64 = 0;
const U_EQ: u64 = 1;
const U_NEQ: u64 = 2;
const U_LIT: u64 = 3;

// Walk past `T_UPD` entries at constant keys different from `k`. Returns `(hit, base)`: `(v, NONE)` on
// a matching `T_UPD` key or in-bounds `T_AGG` element, `(NONE, base)` on reaching a non-`T_UPD`,
// non-`T_AGG` term, or `(NONE, NONE)` when blocked on a non-constant key or step bound.
const fn sel_walk(tm: &Terms, u0: u32, k: u32) (u32, u32) {
    let kx = tm.ref_at(k);
    let mut u = u0;
    for _s in 0..LIN_MAX {
        let x = tm.ref_at(u);
        if x.op == T_AGG {
            let v = if kx.op == T_INT && !tm.num_ref(kx).is_negative() && *tm.num_ref(kx) < wide(x.b) {
                tm.args[(x.a + tm.num_ref(kx).to_i64() as u32) as usize]
            } else {
                NONE
            };
            return v, NONE;
        }
        if x.op != T_UPD {
            return NONE, u;
        }
        let k2 = tm.args[(x.a + 1) as usize];
        let k2x = tm.ref_at(k2);
        if k2 == k || kx.op == T_INT && k2x.op == T_INT && (k2x.k_ix == kx.k_ix || *tm.num_ref(k2x) == *tm.num_ref(kx)) {
            return tm.args[(x.a + 2) as usize], NONE;
        }
        if kx.op != T_INT || k2x.op != T_INT {
            return NONE, NONE;
        }
        u = tm.args[x.a as usize];
    }
    return NONE, NONE;
}

// Member `k` of aggregate or update `u`: an aggregate's member at a constant index, an update's value at
// its own key, past the updates at other constant keys; NONE for another term.
pub(package) const fn sel_fold(tm: &Terms, u0: u32, k: u32) u32 {
    let (v, _) = sel_walk(tm, u0, k);
    return v;
}

// `sel_fold` for member read `s` (`sel(t, k)`, `k` a constant) of update `u0`: past the updates at other
// constant keys to an operand neither an aggregate nor an update, that operand's member `k` where the
// table holds it (`Terms::find_sel`), else NONE.
pub(package) const fn sel_fold_read(tm: &Terms, u0: u32, s: u32) u32 {
    let x = tm.ref_at(s);
    let (v, base) = sel_walk(tm, u0, x.b);
    if v != NONE || base == NONE || base == u0 || tm.ref_at(x.b).op != T_INT {
        return v;
    }
    return tm.find_sel(base, x.b, x.w, x.sg);
}

// The sequence functions a solver round folds or asks the prover for (`Prover::sqk`, `Solver::want`): a
// length, an element read and an array's view.
pub(package) const SEQ_LEN: u64 = 2;
pub(package) const SEQ_AT: u64 = 3;
pub(package) const SEQ_VIEWA: u64 = 10;

// Whether term `t` applies sequence function `op` (`Prover::sq_of`).
@inline
pub(package) const fn seq_term(tm: &Terms, t: u32, op: u64) bool {
    let x = tm.ref_at(t);
    if x.op != T_CALL {
        return false;
    }
    let xk = tm.num_ref(x);
    return xk.is_seq_tag() && xk.limb(0) == op;
}

// Whether `b` is the member that element read `a` (`SEQ_AT` of index `i`) names in view `v` of array `x`
// (`SEQ_VIEWA`): `sel(x, k)` with `k` the index itself or a constant of its value, or for an aggregate or
// an update `x` its member at `i` (`sel_fold`).
pub(package) const fn seq_fold(tm: &Terms, a: u32, v: u32, b: u32) bool {
    if !seq_term(tm, v, SEQ_VIEWA) {
        return false;
    }
    let i = tm.args[(tm.ref_at(a).a + 1) as usize];
    let x = tm.args[tm.ref_at(v).a as usize];
    let xx = tm.ref_at(x);
    if xx.op == T_AGG || xx.op == T_UPD {
        return sel_fold(tm, x, i) == b;
    }
    let bx = tm.ref_at(b);
    if bx.op != T_SEL || bx.a != x {
        return false;
    }
    let (ix, kx) = (tm.ref_at(i), tm.ref_at(bx.b));
    return bx.b == i || ix.op == T_INT && kx.op == T_INT && (ix.k_ix == kx.k_ix || *tm.num_ref(ix) == *tm.num_ref(kx));
}

const fn pair(a: u32, b: u32) u64 {
    return a as u64 << 32 | b as u64;
}

const fn same_pair(x: u64, a: u32, b: u32) bool {
    return x == pair(a, b) || x == pair(b, a);
}

extend Kernel {
    pub(package) fn new() Kernel {
        return Kernel {
            acc: Vector::<LinTerm>::new(),
            row: Vector::<LinTerm>::new(),
            stack: Vector::<LinTerm>::new(),
            ops_a: Vector::<u32>::new(),
            ops_b: Vector::<u32>::new(),
            path: Vector::<u64>::new(),
            todo: Vector::<Visit>::new(),
            ncut: 0,
            cut_ok: Vector::<bool>::new(),
            cut_rows: Vector::<Row>::new(),
            cut_pool: Vector::<LinTerm>::new(),
            cacc: Vector::<LinTerm>::new(),
            lems: Vector::<u64>::new(),
            lwatch: Vector::<LemmaWatch>::new(),
            lwatch_head: HashU64U32::new(),
            lwatch_bm0: 0,
            lwatch_bm1: 0,
            lwatch_bm2: 0,
            lwatch_bm3: 0,
            lwatch_min_len: usize::MAX,
            call0: 0,
            lused: Vector::<u32>::new(),
            sk_on: false,
            sk_inc_on: false,
            sk_inc_gen: 1,
            sk_assump: NONE,
            sk_goal_acts: HashU32U32::new(),
            sk_lems: 0,
            sk_used: 0,
            sk_hyps: Vector::<u32>::new(),
            sk_goal: NONE,
            sk: Blaster::new(),
            bl: Blaster::new(),
            blits: Vector::<u64>::new(),
            lr: Lrat::new(),
            used: Vector::<u64>::new(),
            st_scratch: Built::new(),
            st_tm_len: 0,
            core_mark: Vector::<bool>::new(),
            seal_c: Vector::<u64>::new(),
        };
    }

    // Start a refutation. The lemmas of the earlier ones stay (`subsumed`), but past LEMMAS_KEPT.
    pub(package) const fn begin(self: &mut Self) {
        if self.lwatch.len() > LEMMAS_KEPT || self.lems.len() > LEMMA_LITS_KEPT {
            self.forget();
        }
        self.call0 = self.lwatch.len() as u32;
        self.lused.clear_copy();
        self.lused_now = self.lused_now.wrapping_add(1);
        if self.lused_now == 0 {
            zero_vec(&mut self.lused_stamp);
            self.lused_now = 1;
        }
        self.sk_on = false;
        self.sk_lems = self.call0;
        self.sk_used = 0;
    }

    // Invalidate any active incremental skeleton session.
    pub(package) const fn reset_inc(self: &mut Self) {
        self.sk_inc_on = false;
        self.sk_assump = NONE;
        self.sk_inc_gen = self.sk_inc_gen.wrapping_add(1);
        if self.sk_inc_gen == 0 {
            self.sk_inc_gen = 1;
        }
    }

    // The lemmas accepted so far.
    pub(package) const fn lemma_count(self: &Self) usize {
        return self.lwatch.len();
    }

    // The literals of the last lemma accepted, into `out`.
    pub(package) fn last_lemma(self: &Self, out: &mut Vector<u64>) {
        out.clear_copy();
        let lw = self.lwatch[self.lwatch.len() - 1];
        for q in lw.start as usize..lw.end as usize {
            out.push(self.lems[q]);
        }
    }

    /// Drop every lemma: their terms are gone (or the lemma table hit its cap mid-body).
    pub(package) const fn forget(self: &mut Self) {
        self.sk_on = false;
        self.reset_inc();
        self.sk_lems = 0;
        self.sk_used = 0;
        self.call0 = 0;
        self.lems.clear_copy();
        self.lwatch.clear_copy();
        self.have.clear_copy();
        self.lused.clear_copy();
        self.sk_hyps.clear_copy();
        self.blits.clear_copy();
        self.last_blast_exact = false;
        self.last_blast_fixed.clear_copy();
        self.used.clear_copy();
        self.core_mark.clear_copy();
        self.seal_c.clear_copy();
        self.lwatch_h_now = self.lwatch_h_now.wrapping_add(1);
        if unlikely(self.lwatch_h_now == 0) {
            zero_vec(&mut self.lwatch_h);
            self.lwatch_h_now = 1;
        }
        if self.lwatch_has_ovf {
            self.lwatch_head.clear();
            self.lwatch_has_ovf = false;
        }
        self.lwatch_bm0 = 0;
        self.lwatch_bm1 = 0;
        self.lwatch_bm2 = 0;
        self.lwatch_bm3 = 0;
        self.lwatch_min_len = usize::MAX;
        self.st_scratch.clear();
        self.st_tm_len = 0;
    }

    /// Drop every lemma and release genuinely oversized buffers between bodies.
    pub(package) fn shrink(self: &mut Self) {
        const KEEP: usize = 65536;
        const VA_CAP: usize = 8 * 1024 * 1024;
        let tight = true;
        self.forget();
        self.lwatch_head.clear_keeping(16384);
        if self.lwatch_h.len() > 32768 {
            vec_decommit_keep(&mut self.lwatch_h, KEEP, VA_CAP);
            self.lwatch_h_now = 0;
        }
        vec_decommit_keep(&mut self.sub_heads, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lwatch, KEEP, VA_CAP);
        self.sk.shrink(tight);
        self.bl.shrink(tight);
        self.lr.shrink(tight);
        self.st_scratch.st.shrink();
        vec_decommit_keep(&mut self.lems, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.have, KEEP, VA_CAP);
        if self.sub_slot.len() > 16384 {
            vec_decommit_keep(&mut self.sub_slot, KEEP, VA_CAP);
            self.sub_now = 0;
        }
        vec_decommit_keep(&mut self.lused, KEEP, VA_CAP);
        if self.lused_stamp.len() > 16384 {
            vec_decommit_keep(&mut self.lused_stamp, KEEP, VA_CAP);
            self.lused_now = 0;
        }
        vec_decommit_keep(&mut self.sk_hyps, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.blits, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.used, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.core_mark, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.seal_c, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cut_ok, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cut_rows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cut_pool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cacc, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.acc, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.row, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.stack, KEEP, VA_CAP);
    }

    // The literals of `b` that made an entry the last `check` read, into `self.have`: the proof
    // refutes them alone. All of them when it read none.
    fn core_into_have(self: &mut Self, b: &Built) {
        let n = [b.st.rows.len(), b.st.eqs.len(), b.st.neqs.len(), b.st.lits.len()];
        let total = n[0] + n[1] + n[2] + n[3];
        vec_simd_fill_bool(&mut self.core_mark, total, false);
        for j in 0..self.used.len() {
            let (kind, i) = ((self.used[j] >> 32) as usize, (self.used[j] & 0xFFFFFFFFu64) as usize);
            let mut at = i;
            for q in 0..kind {
                at += n[q];
            }
            self.core_mark.set(at, true);
        }
        self.have.clear_copy();
        let mut from = [0usize, 0, 0, 0];
        for j in 0..b.st.src_lits.len() {
            let mut hit = false;
            let mut base: usize = 0;
            for q in 0..4usize {
                let e = b.st.ends[4 * j + q] as usize;
                for i in from[q]..e {
                    hit = hit || self.core_mark[base + i];
                }
                from[q] = e;
                base += n[q];
            }
            if hit {
                self.have.push(b.st.src_lits[j]);
            }
        }
        if self.have.len() == 0 {
            self.have.extend_copy(&b.st.src_lits);
        }
    }

    fn accept_have(self: &mut Self) {
        sort_u64(&mut self.have);
        let id = self.lwatch.len() as u32;
        let start = self.lems.len() as u32;
        let mut m0: u64 = 0;
        let mut m1: u64 = 0;
        let hp = self.have.as_slice();
        let hlen = self.have.len();
        let mut q: usize = 0;
        while q < hlen {
            let h = hp[q].wrapping_mul(0x9e3779b97f4a7c15u64);
            let bit = 1u64 << (h >> 58);
            let hi = h >> 57 & 1;
            m0 |= bit & hi.wrapping_sub(1);
            m1 |= bit & 0u64.wrapping_sub(hi);
            q += 1;
        }
        self.lems.extend_copy(&self.have);
        let end = self.lems.len() as u32;
        let mut prev = NONE;
        if hlen != 0 {
            let k0 = hp[hlen - 1];
            let kh = k0.wrapping_mul(0x9e3779b97f4a7c15u64);
            let kbit = 1u64 << (kh >> 58);
            let khi = kh >> 57 & 1;
            self.lwatch_bm0 |= kbit & khi.wrapping_sub(1);
            self.lwatch_bm1 |= kbit & 0u64.wrapping_sub(khi);
            let kbit2 = 1u64 << (kh >> 51 & 63);
            let khi2 = kh >> 50 & 1;
            self.lwatch_bm2 |= kbit2 & khi2.wrapping_sub(1);
            self.lwatch_bm3 |= kbit2 & 0u64.wrapping_sub(khi2);
            if hlen < self.lwatch_min_len {
                self.lwatch_min_len = hlen;
            }
            if k0 < 131072u64 {
                let ki = k0 as usize;
                if unlikely(self.lwatch_h.len() <= ki) {
                    let ns = (ki + 1).max(self.lwatch_h.len() * 2).min(131072usize);
                    self.lwatch_h.resize_default(ns);
                }
                if self.lwatch_h_now == 0 {
                    self.lwatch_h_now = 1;
                }
                let hs = self.lwatch_h.as_mut_slice();
                let cur_h = hs[ki];
                if (cur_h >> 32) as u32 == self.lwatch_h_now {
                    prev = cur_h as u32;
                }
                hs[ki] = self.lwatch_h_now as u64 << 32 | id as u64;
            } else {
                prev = (switch self.lwatch_head.get(&k0) {
                    Some(v) => *v,
                    None => NONE,
                });
                self.lwatch_head.insert(k0, id);
                self.lwatch_has_ovf = true;
            }
        }
        self.lwatch.push(LemmaWatch { next: prev, start: start, end: end, _pad: 0, mask: u64x2::from_array([m0, m1]) });
    }

    /// Whether literals `lits` hold every literal of a lemma: they cannot all hold. Every lemma of an
    /// earlier refutation they hold joins this one's (`seal`), at once.
    pub(package) fn subsumed(self: &mut Self, lits: &Vector<u64>) bool {
        let nlem = self.lwatch.len();
        let n = lits.len();
        if nlem == 0 || n == 0 || n < self.lwatch_min_len {
            return false;
        }
        if nlem > 24 {
            return self.subsumed_watch(lits, nlem, n);
        }
        return self.subsumed_small(lits, nlem, n);
    }

    @noinline
    fn index_sub_lits(sub_slot: &mut Vector<u32>, sub_now: &mut u32, lits: &Vector<u64>, max_x: u64) u32 {
        let max_ti = (max_x >> 3) as usize;
        *sub_now = sub_now.wrapping_add(1) & 0x00FFFFFFu32;
        if unlikely(*sub_now == 0) {
            zero_vec(sub_slot);
            *sub_now = 1;
        }
        let now_sh = *sub_now << 8;
        if unlikely(sub_slot.len() <= max_ti) {
            vec_grow_zero_u32(sub_slot, max_ti + 1);
        }
        let lp = lits.as_slice();
        let n = lits.len();
        let ssp = sub_slot.as_mut_slice();
        for j in 0..n {
            let l = lp[j];
            let ti = (l >> 3) as usize;
            let bit = 1u32 << (l & 7) as u32;
            let cur = ssp[ti];
            let prev_bits = pick((cur & 0xFFFFFF00u32) == now_sh, cur & 0xFFu32, 0u32);
            ssp[ti] = now_sh | prev_bits | bit;
        }
        return now_sh;
    }

    @noinline
    fn subsumed_small(self: &mut Self, lits: &Vector<u64>, nlem: usize, n: usize) bool {
        let lp = lits.as_slice();
        let mut hm0: u64 = 0;
        let mut hm1: u64 = 0;
        let mut max_x: u64 = 0;
        for i in 0..n {
            let x = lp[i];
            max_x = pick(x > max_x, x, max_x);
            let h = x.wrapping_mul(0x9e3779b97f4a7c15u64);
            let bit = 1u64 << (h >> 58);
            let hi = h >> 57 & 1;
            hm0 |= bit & hi.wrapping_sub(1);
            hm1 |= bit & 0u64.wrapping_sub(hi);
        }
        if (hm0 & self.lwatch_bm0) == 0 && (hm1 & self.lwatch_bm1) == 0 {
            return false;
        }
        let not_hmask = u64x2::from_array([~hm0, ~hm1]);
        let lwp = self.lwatch.as_slice();
        let lemp = self.lems.as_slice();
        let mut indexed = false;
        let mut now_sh: u32 = 0;
        let mut found = false;
        for id in 0..nlem {
            let lw = lwp[id];
            let s = lw.start as usize;
            let e = lw.end as usize;
            if e.wrapping_sub(s) > n || simd::reduce_or(lw.mask & not_hmask) != 0 {
                continue;
            }
            if !indexed {
                now_sh = Kernel::index_sub_lits(&mut self.sub_slot, &mut self.sub_now, lits, max_x);
                indexed = true;
            }
            let slen = self.sub_slot.len();
            let ssp = self.sub_slot.as_slice();
            let mut all = true;
            for q in s..e {
                let target = lemp[q];
                let ti = (target >> 3) as usize;
                if ti >= slen {
                    all = false;
                    break;
                }
                let slot = ssp[ti];
                if (slot & 0xFFFFFF00u32) != now_sh || (slot & 1u32 << (target & 7) as u32) == 0 {
                    all = false;
                    break;
                }
            }
            if all {
                let idu = id as u32;
                if idu >= self.call0 {
                    return true;
                }
                if self.lused_stamp.len() <= id {
                    vec_grow_zero_u16(&mut self.lused_stamp, nlem);
                }
                if self.lused_stamp[id] != self.lused_now {
                    self.lused_stamp[id] = self.lused_now;
                    self.lused.push(idu);
                }
                found = true;
            }
        }
        return found;
    }

    @noinline
    fn subsumed_watch(self: &mut Self, lits: &Vector<u64>, nlem: usize, n: usize) bool {
        let lp = lits.as_slice();
        let mut hm0: u64 = 0;
        let mut hm1: u64 = 0;
        let mut max_x: u64 = 0;
        let wbm0 = self.lwatch_bm0;
        let wbm1 = self.lwatch_bm1;
        let wbm2 = self.lwatch_bm2;
        let wbm3 = self.lwatch_bm3;
        let lh_len = self.lwatch_h.len() as u64;
        let lh_p = self.lwatch_h.as_slice();
        let lh_now = self.lwatch_h_now;
        self.sub_heads.clear_copy();
        for i in 0..n {
            let x = lp[i];
            max_x = pick(x > max_x, x, max_x);
            let h = x.wrapping_mul(0x9e3779b97f4a7c15u64);
            let bit = 1u64 << (h >> 58);
            let hi = h >> 57 & 1;
            if hi == 0 {
                hm0 |= bit;
            } else {
                hm1 |= bit;
            }
            if (pick(hi == 0, wbm0, wbm1) & bit) != 0 {
                let bit2 = 1u64 << (h >> 51 & 63);
                if (pick((h >> 50 & 1) == 0, wbm2, wbm3) & bit2) != 0 {
                    if likely(x < lh_len) {
                        let slot = lh_p[x as usize];
                        if (slot >> 32) as u32 == lh_now {
                            self.sub_heads.push(slot as u32);
                        }
                    } else if unlikely(self.lwatch_has_ovf) {
                        if let Some(v) = self.lwatch_head.get(&x) {
                            self.sub_heads.push(*v);
                        }
                    }
                }
            }
        }
        let nheads = self.sub_heads.len();
        if nheads == 0 {
            return false;
        }
        let not_hmask = u64x2::from_array([~hm0, ~hm1]);
        let lwp = self.lwatch.as_slice();
        let lemp = self.lems.as_slice();
        let shp = self.sub_heads.as_slice();
        let mut indexed = false;
        let mut now_sh: u32 = 0;
        let mut found = false;
        for hi in 0..nheads {
            let mut cur = shp[hi];
            for _w in 0..nlem {
                if cur == NONE {
                    break;
                }
                let id = cur as usize;
                if unlikely(id >= lwp.len()) {
                    break;
                }
                let lw = lwp[id];
                cur = lw.next;
                let s = lw.start as usize;
                let e = lw.end as usize;
                if e.wrapping_sub(s) > n || simd::reduce_or(lw.mask & not_hmask) != 0 {
                    continue;
                }
                let mut all = true;
                if e.wrapping_sub(s) != 1 {
                    if !indexed {
                        now_sh = Kernel::index_sub_lits(&mut self.sub_slot, &mut self.sub_now, lits, max_x);
                        indexed = true;
                    }
                    let slen = self.sub_slot.len();
                    let ssp = self.sub_slot.as_slice();
                    let ec = e.min(lemp.len());
                    for q in s..ec {
                        let target = lemp[q];
                        let ti = (target >> 3) as usize;
                        if ti >= slen {
                            all = false;
                            break;
                        }
                        let slot = ssp[ti];
                        if (slot & 0xFFFFFF00u32) != now_sh || (slot & 1u32 << (target & 7) as u32) == 0 {
                            all = false;
                            break;
                        }
                    }
                }
                if all {
                    let idu = id as u32;
                    if idu >= self.call0 {
                        return true;
                    }
                    if self.lused_stamp.len() <= id {
                        vec_grow_zero_u16(&mut self.lused_stamp, nlem);
                    }
                    if self.lused_stamp[id] != self.lused_now {
                        self.lused_stamp[id] = self.lused_now;
                        self.lused.push(idu);
                    }
                    found = true;
                }
            }
        }
        return found;
    }

    // What the theory literals `lits` state (`state_lit`), None when a row does not fit.
    // Reuses the longest matching literal prefix of `st_scratch` for the same `Terms` generation.
    pub(package) fn state(self: &mut Self, tm: &Terms, lits: &Vector<u64>) Option<Built> {
        let mut b = replace(&mut self.st_scratch, Built::new());
        let n = lits.len();
        let tptr = (tm as *const Terms) as usize;
        let tgen = tm.gen;
        let lp = lits.as_slice();
        let prev_n = b.st.src_lits.len();
        let mut match_k: usize = 0;
        if b.st.tm_ptr == tptr && b.st.tm_gen == tgen && prev_n != 0 && b.st.ends.len() == prev_n << 2 {
            let max_k = n.min(prev_n);
            let sp = b.st.src_lits.as_slice();
            while match_k <= max_k && max_k - match_k >= 2 {
                let vl = simd::load::<u64, 2>(lp, match_k);
                let vs = simd::load::<u64, 2>(sp, match_k);
                if simd::reduce_or(vl ^ vs) != 0 {
                    break;
                }
                match_k += 2;
            }
            while match_k < max_k && lp[match_k] == sp[match_k] {
                match_k += 1;
            }
            if match_k == 0 {
                b.clear();
            } else if match_k < prev_n {
                let eb = match_k - 1 << 2;
                let rk = b.st.ends[eb] as usize;
                let ek = b.st.ends[eb + 1] as usize;
                let dk = b.st.ends[eb + 2] as usize;
                let lk = b.st.ends[eb + 3] as usize;
                let pk = if rk == 0 {
                    0usize
                } else {
                    let rr = b.st.rows[rk - 1];
                    (rr.start + rr.len) as usize
                };
                b.st.rows.truncate_copy(rk);
                b.st.pool.truncate_copy(pk);
                b.st.eqs.truncate_copy(ek);
                b.st.neqs.truncate_copy(dk);
                b.st.lits.truncate_copy(lk);
                b.st.ends.truncate_copy(match_k << 2);
                b.st.src_lits.truncate_copy(match_k);
                let mk32 = match_k as u32;
                if b.st.has_mul_at != NONE && b.st.has_mul_at >= mk32 {
                    b.st.has_mul = false;
                    b.st.has_mul_at = NONE;
                }
                if b.st.has_app_at != NONE && b.st.has_app_at >= mk32 {
                    b.st.has_app = false;
                    b.st.has_app_at = NONE;
                }
            }
        } else {
            b.clear();
        }
        b.st.tm_ptr = tptr;
        b.st.tm_gen = tgen;
        if match_k < n {
            b.st.ends.reserve(n - match_k << 2);
            for j in match_k..n {
                if !state_lit(tm, &mut b.st, lp[j], &mut self.row, &mut self.stack) {
                    b.clear();
                    self.st_scratch = b;
                    return None;
                }
                if b.st.has_mul && b.st.has_mul_at == NONE {
                    b.st.has_mul_at = j as u32;
                }
                if b.st.has_app && b.st.has_app_at == NONE {
                    b.st.has_app_at = j as u32;
                }
                b.st.ends.push(b.st.rows.len() as u32);
                b.st.ends.push(b.st.eqs.len() as u32);
                b.st.ends.push(b.st.neqs.len() as u32);
                b.st.ends.push(b.st.lits.len() as u32);
            }
            b.st.src_lits.extend_from_slice(lp[match_k..n]);
        }
        return Some(b);
    }

    // Return an unaccepted `Built`'s buffers to the scratch slot for reuse.
    pub(package) const fn recycle(self: &mut Self, b: Built) {
        self.st_scratch = b;
    }

    // Whether `pf` refutes what `b` states; then its literals are a lemma.
    pub(package) fn lemma(self: &mut Self, tm: &Terms, b: Built, pf: &Proof) bool {
        let ok = self.check(tm, &b.st, pf);
        if ok {
            self.core_into_have(&b);
            self.accept_have();
        }
        self.st_scratch = b;
        return ok;
    }

    // The skeleton of `hyps` and the negation of `goal`, and the negation of each lemma, as clauses
    // (`skeleton`) for `covered`. The refutation's first call encodes the formulas; each call adds the
    // lemmas found and used since the one before, and must name the same formulas. False past a bound
    // and for other formulas.
    pub(package) fn seal(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32) bool {
        if self.sk_on && (goal != self.sk_goal || hyps.as_slice() != self.sk_hyps.as_slice()) {
            return false;
        }
        if !self.sk_on {
            self.sk_hyps.clear_copy();
            self.sk_hyps.extend_copy(hyps);
            self.sk_goal = goal;
            self.sk.reset(false);
            for j in 0..hyps.len() {
                if !self.sk.assert(tm, hyps[j], true) {
                    return false;
                }
            }
            if !self.sk.assert(tm, goal, false) {
                return false;
            }
            self.sk_on = true;
            self.sk_lems = self.call0;
            self.sk_used = 0;
        }
        let n = self.lwatch.len() as u32 - self.sk_lems;
        for j in 0..n + self.lused.len() as u32 - self.sk_used {
            let id = if j < n {
                (self.sk_lems + j) as usize
            } else {
                self.lused[(self.sk_used + j - n) as usize] as usize
            };
            self.seal_c.clear_copy();
            let lw = self.lwatch[id];
            for q in lw.start as usize..lw.end as usize {
                self.seal_c.push(self.lems[q]);
            }
            if !self.sk.negation(tm, &self.seal_c) {
                self.sk_on = false;
                return false;
            }
        }
        self.sk_lems = self.lwatch.len() as u32;
        self.sk_used = self.lused.len() as u32;
        return true;
    }

    // Incremental assumption-guarded skeleton encoder: appends only delta hypotheses when `hyps`
    // monotonically extends `self.sk_hyps`, reuses cached goal activation literals `goal -> act_g`,
    // and appends only newly derived/used theory lemmas.
    pub(package) fn seal_inc(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32) bool {
        self.sk_on = false;
        let old_nh = self.sk_hyps.len();
        let can_extend = self.sk_inc_on && (goal == self.sk_goal || self.sk_goal_acts.len() < 12 && self.sk.cnf.ends_len < 16384) && hyps.len() >= old_nh && self.sk.cnf.ends_len < 65536 && hyps.as_slice()[0..old_nh] == self.sk_hyps.as_slice();
        if can_extend {
            for j in old_nh..hyps.len() {
                if !self.sk.assert(tm, hyps[j], true) {
                    self.reset_inc();
                    return false;
                }
            }
            for j in old_nh..hyps.len() {
                self.sk_hyps.push(hyps[j]);
            }
            if let Some(a) = self.sk_goal_acts.get(&goal) {
                self.sk_assump = *a;
            } else {
                let act = self.sk.assert_guarded(tm, goal, false);
                if act == NONE {
                    self.reset_inc();
                    return false;
                }
                self.sk_goal_acts.insert(goal, act);
                self.sk_assump = act;
            }
            self.sk_goal = goal;
        } else {
            self.reset_inc();
            self.sk_hyps.clear_copy();
            self.sk_hyps.extend_copy(hyps);
            self.sk_goal = goal;
            if self.sk_goal_acts.len() != 0 {
                self.sk_goal_acts.clear_keeping(1024);
            }
            self.sk.reset(false);
            for j in 0..hyps.len() {
                if !self.sk.assert(tm, hyps[j], true) {
                    return false;
                }
            }
            let act = self.sk.assert_guarded(tm, goal, false);
            if act == NONE {
                return false;
            }
            self.sk_goal_acts.insert(goal, act);
            self.sk_assump = act;
            self.sk_inc_on = true;
            self.sk_lems = self.call0;
            self.sk_used = 0;
        }
        let n = self.lwatch.len() as u32 - self.sk_lems;
        for j in 0..n + self.lused.len() as u32 - self.sk_used {
            let id = if j < n {
                (self.sk_lems + j) as usize
            } else {
                self.lused[(self.sk_used + j - n) as usize] as usize
            };
            self.seal_c.clear_copy();
            let lw = self.lwatch[id];
            for q in lw.start as usize..lw.end as usize {
                self.seal_c.push(self.lems[q]);
            }
            if !self.sk.negation(tm, &self.seal_c) {
                self.reset_inc();
                return false;
            }
        }
        self.sk_lems = self.lwatch.len() as u32;
        self.sk_used = self.lused.len() as u32;
        return true;
    }

    // Whether incremental LRAT proof `pf` refutes `self.sk.cnf` under `self.sk_assump`.
    pub(package) fn covered_inc(self: &mut Self, pf: []u32) bool {
        if !self.sk_inc_on || self.sk_assump == NONE {
            return false;
        }
        return self.lr.check_inc(&self.sk.cnf, self.sk_assump, pf);
    }

    // The bits of the theory literals `lits`, as clauses (`bits`), for a SAT refutation.
    pub(package) fn blast(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        self.bl.reset(true);
        self.blits.clear_copy();
        self.last_blast_exact = false;
        self.last_blast_fixed.clear_copy();
        self.blits.extend_copy(lits);
        return self.bl.assert_tlits(tm, lits);
    }

    // Like `blast`, enabling in-place CEGAR abstraction for heavy nonlinear ops (`div`/`rem`).
    pub(package) fn blast_cegar(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        self.bl.reset(true);
        self.bl.abst_on = true;
        self.blits.clear_copy();
        self.last_blast_exact = false;
        self.last_blast_fixed.clear_copy();
        self.blits.extend_copy(lits);
        return self.bl.assert_tlits(tm, lits);
    }

    // Encode all hypotheses `hyps` and negated `goal` into one bit-blasted CNF with in-place CEGAR
    // abstraction for heavy nonlinear ops (`div`/`rem`).
    pub(package) fn blast_all_cegar(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32) bool {
        self.bl.reset(true);
        self.bl.abst_on = true;
        for j in 0..hyps.len() {
            if !self.bl.assert(tm, hyps[j], true) {
                return false;
            }
        }
        return self.bl.assert(tm, goal, false);
    }

    // Push a unit assumption literal `lit` onto the `blast_all` CNF (paired with `blast_pop`).
    pub(package) fn blast_push(self: &mut Self, lit: u32) {
        self.bl.cnf.push_unit(lit);
    }

    // Pop the last unit assumption pushed by `blast_push`.
    pub(package) const fn blast_pop(self: &mut Self) {
        self.bl.cnf.pop_unit();
    }

    // Begin online LRAT verification on `bits().cnf`.
    pub(package) const fn blast_begin_lr(self: &mut Self) &mut Lrat {
        self.lr.begin(&self.bl.cnf);
        return &mut self.lr;
    }

    // Whether online LRAT refuted `blast_all`.
    pub(package) const fn blast_covered_lr(self: &Self) bool {
        return self.lr.proved() && self.lr.cnf == (&self.bl.cnf) as *const Cnf;
    }

    // Extract the subset of `self.blits` whose assertion clauses (or leaf-fixing aliases) were used
    // in the verified LRAT refutation into `self.have`. Falls back to all of `self.blits` if empty.
    fn extract_blast_core(self: &mut Self) {
        self.have.clear_copy();
        self.last_blast_fixed.clear_copy();
        let nb = self.blits.len();
        let exact = self.lr.core_valid && self.bl.blit_span.len() == nb;
        if exact {
            for j in 0..nb {
                let sp = self.bl.blit_span[j];
                if sp == BLIT_FIXED {
                    self.have.push(self.blits[j]);
                    self.last_blast_fixed.push(self.blits[j]);
                } else if self.lr.orig_used_in((sp >> 32) as u32, (sp & 0xFFFFFFFFu64) as u32) {
                    self.have.push(self.blits[j]);
                }
            }
        }
        self.last_blast_exact = exact && self.have.len() != 0;
        if self.have.len() == 0 {
            self.have.extend_copy(&self.blits);
        }
    }

    // Whether online LRAT refuted `blast`; then its UNSAT-core literals are a lemma.
    pub(package) fn blast_lemma_lr(self: &mut Self) bool {
        if !self.lr.proved() || self.lr.cnf != (&self.bl.cnf) as *const Cnf {
            return false;
        }
        self.extract_blast_core();
        self.accept_have();
        return true;
    }

    // Begin online LRAT verification on `skeleton()`.
    pub(package) const fn sk_lr_begin(self: &mut Self) &mut Lrat {
        self.lr.begin(&self.sk.cnf);
        return &mut self.lr;
    }

    // Whether online LRAT refuted `seal`: then the hypotheses imply the goal.
    pub(package) const fn covered_lr(self: &Self) bool {
        return self.lr.proved() && self.lr.cnf == (&self.sk.cnf) as *const Cnf;
    }

    // Whether `proof` refutes the clauses of `blast`; then its UNSAT-core literals are a lemma.
    pub(package) fn blast_lemma(self: &mut Self, proof: &Vector<u32>) bool {
        if !self.lr.check(&self.bl.cnf, proof) {
            return false;
        }
        self.extract_blast_core();
        self.accept_have();
        return true;
    }

    // Whether `proof` refutes the clauses of `seal`: then the hypotheses imply the goal.
    pub(package) fn covered(self: &mut Self, proof: &Vector<u32>) bool {
        return self.lr.check(&self.sk.cnf, proof);
    }

    pub(package) const fn skeleton(self: &Self) &Cnf {
        return &self.sk.cnf;
    }

    // The encoder of the skeleton (`seal`): its atoms' variables.
    pub(package) const fn skel(self: &Self) &Blaster {
        return &self.sk;
    }

    pub(package) const fn bits(self: &Self) &Blaster {
        return &self.bl;
    }

    pub(package) const fn bits_mut(self: &mut Self) &mut Blaster {
        return &mut self.bl;
    }

    // Whether proof `pf` refutes the branch `st`: every fact and every tree it uses is valid.
    pub(package) fn check(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof) bool {
        let ok = self.check_inner(tm, st, pf);
        if unlikely(ok && dump_enabled()) {
            dump_theory(tm, st, pf);
        }
        return ok;
    }

    fn check_inner(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof) bool {
        self.used.clear_copy();
        self.ncut = 0;
        self.cut_ok.clear_copy();
        self.cut_rows.clear_copy();
        self.cut_pool.clear_copy();
        for i in 0..pf.facts.len() {
            if !self.fact(tm, st, pf, i as u32) {
                return false;
            }
        }
        let nf = pf.facts.len() as u32;
        if pf.end == X_LA {
            if pf.p as usize >= pf.trees.len() {
                return false;
            }
            let t = pf.trees[pf.p as usize];
            return t.ha == NONE && t.upto <= nf && self.tree(tm, st, pf, pf.p);
        }
        if pf.p >= nf {
            return false;
        }
        let f = pf.facts[pf.p as usize];
        if pf.end == X_NEQ {
            self.used.push(U_NEQ << 32 | pf.q as u64);
            return pf.q as usize < st.neqs.len() && same_pair(st.neqs[pf.q as usize], f.a, f.b);
        }
        if pf.end == X_LITS {
            let mut ap = false;
            let mut an = false;
            let mut bp = false;
            let mut bn = false;
            for j in 0..st.lits.len() {
                let l = st.lits[j];
                if l >> 1 == f.a as u64 || l >> 1 == f.b as u64 {
                    self.used.push(U_LIT << 32 | j as u64);
                }
                ap = ap || l == (f.a as u64 << 1 | 1);
                an = an || l == f.a as u64 << 1;
                bp = bp || l == (f.b as u64 << 1 | 1);
                bn = bn || l == f.b as u64 << 1;
            }
            return ap && bn || an && bp;
        }
        if pf.end == X_CONST {
            let x = tm.at(f.a);
            let y = tm.at(f.b);
            return (x.op == T_INT && y.op == T_INT || x.op == T_BOOL && y.op == T_BOOL) && x.k_ix != y.k_ix && *tm.num_ref(
                &x,
            ) != *tm.num_ref(&y);
        }
        return false;
    }

    // Whether fact `i` follows from the branch and the facts before it.
    fn fact(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof, i: u32) bool {
        let f = pf.facts[i as usize];
        let n = tm.ts.len() as u32;
        if f.a >= n || f.b >= n {
            return false;
        }
        if f.kind == F_IN {
            self.used.push(U_EQ << 32 | f.p as u64);
            return f.p as usize < st.eqs.len() && same_pair(st.eqs[f.p as usize], f.a, f.b);
        }
        if f.kind == F_LIT {
            if f.p as usize >= st.lits.len() {
                return false;
            }
            self.used.push(U_LIT << 32 | f.p as u64);
            let l = st.lits[f.p as usize];
            let c = tm.at(f.b);
            return l >> 1 == f.a as u64 && tm.is_bool(f.a) && c.op == T_BOOL && c.k_ix == (l & 1) as u32;
        }
        if f.kind == F_TRANS {
            if f.p >= i || f.q >= i {
                return false;
            }
            let x = pf.facts[f.p as usize];
            let y = pf.facts[f.q as usize];
            // x joins a with s, y joins s with b.
            let s = if x.a == f.a {
                x.b
            } else if x.b == f.a {
                x.a
            } else {
                return false;
            };
            return same_pair(pair(y.a, y.b), s, f.b);
        }
        if f.kind == F_CONG {
            let x = tm.at(f.a);
            let y = tm.at(f.b);
            if !same_op(tm, &x, &y) || pooled(x.op) && x.b != y.b {
                return false;
            }
            // Two constants of one value at two types are one value.
            if x.op == T_INT {
                return f.q == 0;
            }
            tm.operands(f.a, &mut self.ops_a);
            tm.operands(f.b, &mut self.ops_b);
            if self.ops_a.len() == 0 || self.ops_a.len() != self.ops_b.len() || f.q as usize != self.ops_a.len() {
                return false;
            }
            // An operation without term operands (a variable, a local's reference) has none to join.
            if f.p as usize + f.q as usize > pf.cargs.len() {
                return false;
            }
            // Each operand joins the other's at its place, or for two operands of an operation that
            // commutes, at the other place.
            let n = self.ops_a.len();
            for swap in 0..2u32 {
                if swap == 1 && (n != 2 || !commutes(x.op)) {
                    return false;
                }
                let mut ok = true;
                for j in 0..n {
                    let oa = self.ops_a[j];
                    let ob = self.ops_b[pick(swap == 1, n - 1 - j, j)];
                    let g = pf.cargs[f.p as usize + j];
                    if g == NONE {
                        ok = ok && oa == ob;
                    } else {
                        ok = ok && g < i && same_pair(pair(pf.facts[g as usize].a, pf.facts[g as usize].b), oa, ob);
                    }
                }
                if ok {
                    return true;
                }
            }
            return false;
        }
        if f.kind == F_SEL {
            let x = tm.at(f.a);
            if x.op != T_SEL || f.q >= n {
                return false;
            }
            // Of a downcast `down(y, v)`, the literal of variant `v` joined with `y`.
            let bx = tm.at(x.a);
            let qx = tm.at(f.q);
            let base = if bx.op == T_DOWN && qx.op == T_AGG && *tm.num_ref(&qx) == tm.num(&bx) + Num::one() {
                bx.a
            } else {
                x.a
            };
            let joined = if f.p == NONE {
                base == f.q
            } else {
                f.p < i && same_pair(pair(pf.facts[f.p as usize].a, pf.facts[f.p as usize].b), base, f.q)
            };
            return joined && sel_fold_read(tm, f.q, f.a) == f.b;
        }
        if f.kind == F_SEQ {
            if f.q >= n || !seq_term(tm, f.a, SEQ_AT) {
                return false;
            }
            let s = tm.args[tm.at(f.a).a as usize];
            let joined = if f.p == NONE {
                s == f.q
            } else {
                f.p < i && same_pair(pair(pf.facts[f.p as usize].a, pf.facts[f.p as usize].b), s, f.q)
            };
            return joined && seq_fold(tm, f.a, f.q, f.b);
        }
        if f.kind == F_ARITH {
            if f.p as usize >= pf.trees.len() || f.q as usize >= pf.trees.len() {
                return false;
            }
            let t1 = pf.trees[f.p as usize];
            let t2 = pf.trees[f.q as usize];
            if !tm.is_int(f.a) || !tm.is_int(f.b) || t1.ha != f.a || t1.hb != f.b || t2.ha != f.b || t2.hb != f.a {
                return false;
            }
            return t1.upto <= i && t2.upto <= i && self.tree(tm, st, pf, f.p) && self.tree(tm, st, pf, f.q);
        }
        return false;
    }

    // Whether tree `ti` refutes the rows: every leaf's combination is a constant above 0.
    fn tree(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof, ti: u32) bool {
        let t = pf.trees[ti as usize];
        if t.root as usize >= pf.nodes.len() {
            return false;
        }
        self.path.clear_copy();
        self.todo.clear_copy();
        self.todo.push(Visit { node: t.root, depth: 0, mark: NO_MARK });
        for _s in 0..pf.nodes.len() + 1 {
            if self.todo.len() == 0 {
                return true;
            }
            let e = self.todo.pop().unwrap();
            self.path.truncate_copy(e.depth as usize);
            if e.mark != NO_MARK {
                self.path.push(e.mark);
            }
            let depth = self.path.len() as u32;
            let nd = pf.nodes[e.node as usize];
            if nd.kind == N_SPLIT {
                // Children come after their parent, so the walk ends.
                if nd.left <= e.node || nd.right <= e.node || nd.left as usize >= pf.nodes.len() || nd.right as usize >= pf.nodes.len() || !tm.is_int(
                    nd.atom,
                ) {
                    return false;
                }
                self.todo.push(Visit { node: nd.right, depth: depth, mark: e.node as u64 << 1 | 1 });
                self.todo.push(Visit { node: nd.left, depth: depth, mark: e.node as u64 << 1 });
                continue;
            }
            if nd.kind != N_LEAF || !self.leaf(tm, st, pf, &t, &nd, depth as usize) {
                return false;
            }
        }
        return false;
    }

    // Whether leaf `nd`, below the splits [0, depth) of the path, sums to a constant above 0.
    fn leaf(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof, t: &Tree, nd: &TreeNode, depth: usize) bool {
        if nd.ms as usize + nd.mn as usize > pf.mults.len() || nd.mn == 0 {
            return false;
        }
        self.acc.clear_copy();
        let mut total = Num::zero();
        for j in nd.ms..nd.ms + nd.mn {
            let m = pf.mults[j as usize];
            if !(Num::zero() < m.m) {
                return false;
            }
            let mut k = Num::zero();
            if !self.row_of(tm, st, pf, t, m.r, depth, &mut k) || !tighten(&mut self.row, &mut k) {
                return false;
            }
            for q in 0..self.row.len() {
                let x = self.row[q];
                switch ck(x.c.checked_mul(&m.m)) {
                    Some(v) => self.acc.push(LinTerm { c: v, atom: x.atom }),
                    None => {
                        return false;
                    },
                }
            }
            switch ck(k.checked_mul(&m.m)) {
                Some(v) => {
                    switch ck(total.checked_add(&v)) {
                        Some(s) => total = s,
                        None => {
                            return false;
                        },
                    }
                },
                None => {
                    return false;
                },
            }
        }
        if !sum_up(&mut self.acc) {
            return false;
        }
        return self.acc.len() == 0 && Num::zero() < total;
    }

    // Row `r` into `row` and `k`, as a leaf below the splits [0, depth) of the path sees it.
    fn row_of(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof, t: &Tree, r: RowRef, depth: usize, k: &mut Num) bool {
        self.row.clear_copy();
        if r.kind == RW_IN {
            if r.i as usize >= st.rows.len() {
                return false;
            }
            let x = st.rows[r.i as usize];
            self.used.push(U_ROW << 32 | r.i as u64);
            for j in x.start..x.start + x.len {
                self.row.push(st.pool[j as usize]);
            }
            *k = x.k;
            return true;
        }
        if r.kind == RW_LO || r.kind == RW_HI {
            if r.i as usize >= tm.ts.len() || !tm.is_int(r.i) {
                return false;
            }
            let b = if r.kind == RW_LO {
                tm.low(r.i)
            } else {
                tm.high(r.i)
            };
            switch b {
                Some(v) => {
                    if r.kind == RW_LO {
                        self.row.push(LinTerm { c: wide(-1), atom: r.i });
                        *k = v;
                    } else {
                        self.row.push(LinTerm { c: Num::one(), atom: r.i });
                        *k = Num::zero() - v;
                    }
                    return true;
                },
                None => {
                    return false;
                },
            }
        }
        if r.kind == RW_PROD {
            if r.i as usize >= pf.prods.len() {
                return false;
            }
            let x = pf.prods[r.i as usize];
            if !prod_base(x.a.kind) || !prod_base(x.b.kind) || x.ms as usize + x.mn as usize > pf.monos.len() {
                return false;
            }
            let mut ka = Num::zero();
            if !self.row_of(tm, st, pf, t, x.a, depth, &mut ka) {
                return false;
            }
            let mut ra = Vector::<LinTerm>::with_capacity(self.row.len());
            ra.extend_copy(&self.row);
            let mut kb = Num::zero();
            if !self.row_of(tm, st, pf, t, x.b, depth, &mut kb) {
                return false;
            }
            let mut rb = Vector::<LinTerm>::with_capacity(self.row.len());
            rb.extend_copy(&self.row);
            self.row.clear_copy();
            return product_row(tm, &ra, ka, &rb, kb, &pf.monos, x.ms, x.mn, &mut self.row, k);
        }
        if r.kind == RW_CUT {
            if r.i as usize >= pf.cuts.len() || pf.cuts[r.i as usize].upto > t.upto || !self.cuts_to(tm, st, pf, r.i) {
                return false;
            }
            let x = self.cut_rows[r.i as usize];
            self.row.clear_copy();
            for j in x.start..x.start + x.len {
                self.row.push(self.cut_pool[j as usize]);
            }
            *k = x.k;
            return true;
        }
        if r.kind == RW_SPLIT_LO || r.kind == RW_SPLIT_HI {
            let want = r.i as u64 << 1 | (r.kind == RW_SPLIT_HI) as u64;
            let mut on = false;
            for j in 0..depth {
                on = on || self.path[j] == want;
            }
            if !on {
                return false;
            }
            let nd = pf.nodes[r.i as usize];
            if r.kind == RW_SPLIT_LO {
                self.row.push(LinTerm { c: Num::one(), atom: nd.atom });
                switch ck(Num::zero().checked_sub(&nd.v)) {
                    Some(v) => *k = v,
                    None => {
                        return false;
                    },
                }
                return true;
            }
            self.row.push(LinTerm { c: wide(-1), atom: nd.atom });
            let one = Num::one();
            switch ck(nd.v.checked_add(&one)) {
                Some(v) => *k = v,
                None => {
                    return false;
                },
            }
            return true;
        }
        if r.kind == RW_FIX_LE || r.kind == RW_FIX_GE {
            let p = r.i >> 1;
            if p as usize >= tm.ts.len() || !tm.is_int(p) || tm.at(p).op != T_MUL {
                return false;
            }
            let x = tm.at(p);
            let (y, o) = if (r.i & 1) == 1 {
                (x.b, x.a)
            } else {
                (x.a, x.b)
            };
            if !tm.is_int(y) || !tm.is_int(o) {
                return false;
            }
            let c = switch self.fixed(tm, pf, y, depth) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            let le = r.kind == RW_FIX_LE;
            *k = Num::zero();
            return lin_form(tm, p, pick(le, Num::one(), wide(-1)), k, &mut self.row, &mut self.stack) && lin_form(
                tm,
                o,
                pick(le, Num::zero() - c, c),
                k,
                &mut self.row,
                &mut self.stack,
            ) && sum_up(&mut self.row);
        }
        let (a, b, off) = if r.kind == RW_EQ_LE || r.kind == RW_EQ_GE {
            if r.i >= t.upto || r.i as usize >= pf.facts.len() {
                return false;
            }
            let f = pf.facts[r.i as usize];
            if r.kind == RW_EQ_LE {
                (f.a, f.b, 0i64)
            } else {
                (f.b, f.a, 0i64)
            }
        } else if r.kind == RW_HYP && t.ha != NONE {
            (t.ha, t.hb, 1i64)
        } else {
            return false;
        };
        if !tm.is_int(a) || !tm.is_int(b) {
            return false;
        }
        *k = wide(off);
        if !lin_form(tm, a, Num::one(), k, &mut self.row, &mut self.stack) || !lin_form(
            tm,
            b,
            wide(-1),
            k,
            &mut self.row,
            &mut self.stack,
        ) {
            return false;
        }
        return sum_up(&mut self.row);
    }
}

extend Kernel {
    // The value of integer `y` when its bounds and the splits [0, depth) of the path leave it one;
    // None else.
    fn fixed(self: &Self, tm: &Terms, pf: &Proof, y: u32, depth: usize) Option<Num> {
        let mut lo = Num::zero();
        let mut hi = Num::zero();
        let mut hl = false;
        let mut hh = false;
        if let Some(l) = tm.low(y) {
            lo = l;
            hl = true;
        }
        if let Some(h) = tm.high(y) {
            hi = h;
            hh = true;
        }
        for j in 0..depth {
            let m = self.path[j];
            let nd = pf.nodes[(m >> 1) as usize];
            if nd.atom != y {
                continue;
            }
            if (m & 1) == 0 {
                if !hh || nd.v < hi {
                    hi = nd.v;
                    hh = true;
                }
                continue;
            }
            let one = Num::one();
            let v1 = switch ck(nd.v.checked_add(&one)) {
                Some(v) => v,
                None => {
                    return None;
                },
            };
            if !hl || lo < v1 {
                lo = v1;
                hl = true;
            }
        }
        if hl && hh && lo == hi {
            return Some(lo);
        }
        return None;
    }

    // Build the cuts up to `c`, in order; whether cut `c` is valid.
    fn cuts_to(self: &mut Self, tm: &Terms, st: &Stated, pf: &Proof, c: u32) bool {
        for x in self.ncut..c + 1 {
            let cut = pf.cuts[x as usize];
            // Its own rows see no split and no hypothesis: a tree of no node, over the facts it may use.
            let t = Tree { root: NONE, ha: NONE, hb: NONE, upto: cut.upto };
            let mut ok = cut.mn != 0 && cut.ms as usize + cut.mn as usize <= pf.mults.len();
            self.cacc.clear_copy();
            let mut total = Num::zero();
            if ok {
                for j in cut.ms..cut.ms + cut.mn {
                    let m = pf.mults[j as usize];
                    let mut k = Num::zero();
                    // A cut names only earlier cuts.
                    if !(Num::zero() < m.m) || m.r.kind == RW_CUT && m.r.i >= x || !self.row_of(
                        tm,
                        st,
                        pf,
                        &t,
                        m.r,
                        0,
                        &mut k,
                    ) || !tighten(&mut self.row, &mut k) {
                        ok = false;
                        break;
                    }
                    for q in 0..self.row.len() {
                        let e = self.row[q];
                        switch ck(e.c.checked_mul(&m.m)) {
                            Some(v) => self.cacc.push(LinTerm { c: v, atom: e.atom }),
                            None => {
                                ok = false;
                            },
                        }
                    }
                    switch ck(k.checked_mul(&m.m)) {
                        Some(v) => {
                            switch ck(total.checked_add(&v)) {
                                Some(s) => total = s,
                                None => {
                                    ok = false;
                                },
                            }
                        },
                        None => {
                            ok = false;
                        },
                    }
                    if !ok {
                        break;
                    }
                }
            }
            ok = ok && tighten(&mut self.cacc, &mut total);
            let start = self.cut_pool.len() as u32;
            if ok {
                self.cut_pool.extend_copy(&self.cacc);
            }
            self.cut_rows.push(Row { k: total, start: start, len: self.cut_pool.len() as u32 - start });
            self.cut_ok.push(ok);
            self.ncut = x + 1;
        }
        return self.cut_ok[c as usize];
    }
}

// Whether a row of kind `k` may be a factor of a product row: a branch row, a type's bound, a fact, or a
// split above the leaf (`row_of` checks it is).
const fn prod_base(k: u8) bool {
    return k == RW_IN || k == RW_LO || k == RW_HI || k == RW_EQ_LE || k == RW_EQ_GE || k == RW_SPLIT_LO || k == RW_SPLIT_HI;
}

// The product row of `a + ka <= 0` and `b + kb <= 0`: `-(a + ka) * (b + kb) <= 0` (the product of two
// values at most 0 is at least 0), into `out` and `k`. Each product of two atoms is a product atom of
// `monos[ms, ms + mn)` (`x * y` or `y * x`); false when one is not, or a value leaves B bits.
pub(package) fn product_row(
    tm: &Terms,
    a: &Vector<LinTerm>,
    ka: Num,
    b: &Vector<LinTerm>,
    kb: Num,
    monos: &Vector<u32>,
    ms: u32,
    mn: u32,
    out: &mut Vector<LinTerm>,
    k: &mut Num,
) bool {
    out.clear_copy();
    for i in 0..a.len() {
        for j in 0..b.len() {
            let (x, y) = (a[i].atom, b[j].atom);
            let mut p = NONE;
            for q in ms..ms + mn {
                let m = tm.at(monos[q as usize]);
                if m.op == T_MUL && (m.a == x && m.b == y || m.a == y && m.b == x) {
                    p = monos[q as usize];
                    break;
                }
            }
            if p == NONE {
                return false;
            }
            switch ck(a[i].c.checked_mul(&b[j].c)) {
                Some(v) => out.push(LinTerm { c: Num::zero() - v, atom: p }),
                None => {
                    return false;
                },
            }
        }
    }
    for i in 0..a.len() {
        switch ck(a[i].c.checked_mul(&kb)) {
            Some(v) => out.push(LinTerm { c: Num::zero() - v, atom: a[i].atom }),
            None => {
                return false;
            },
        }
    }
    for j in 0..b.len() {
        switch ck(b[j].c.checked_mul(&ka)) {
            Some(v) => out.push(LinTerm { c: Num::zero() - v, atom: b[j].atom }),
            None => {
                return false;
            },
        }
    }
    switch ck(ka.checked_mul(&kb)) {
        Some(v) => *k = Num::zero() - v,
        None => {
            return false;
        },
    }
    return sum_up(out);
}

// Order `v` by atom, add the terms of one atom and drop zeros; false when a value leaves B bits.
pub(package) fn sum_up(v: &mut Vector<LinTerm>) bool {
    let n = v.len();
    for j in 1..n {
        let x = v[j];
        let mut q = j;
        while q > 0 && v[q - 1].atom > x.atom {
            v.set(q, v[q - 1]);
            q -= 1;
        }
        v.set(q, x);
    }
    let mut o: usize = 0;
    let mut j: usize = 0;
    while j < n {
        let mut x = v[j];
        j += 1;
        while j < n && v[j].atom == x.atom {
            switch ck(x.c.checked_add(&v[j].c)) {
                Some(s) => x.c = s,
                None => {
                    return false;
                },
            }
            j += 1;
        }
        if !x.c.is_zero() {
            v.set(o, x);
            o += 1;
        }
    }
    v.truncate(o);
    return true;
}

// Divide row `v + k <= 0` by the gcd of its coefficients, its constant rounded up: an integer point
// satisfies the row exactly when it satisfies the result. False when a value leaves B bits.
fn tighten(v: &mut Vector<LinTerm>, k: &mut Num) bool {
    if !sum_up(v) {
        return false;
    }
    let g = switch coef_gcd(v, 0, v.len()) {
        Some(x) => x,
        None => {
            return false;
        },
    };
    if g.is_zero() || g == Num::one() {
        return true;
    }
    for j in 0..v.len() {
        let x = v[j];
        v.set(j, LinTerm { c: x.c.div_euclid(&g), atom: x.atom });
    }
    // ceil(k / g) = -floor(-k / g)
    *k = Num::zero() - (Num::zero() - *k).div_euclid(&g);
    return true;
}

// ---- External certificate dump (`SC_PROVE_DUMP`) -----------------------------------------------

// 0 = unchecked, 1 = disabled, 2 = enabled.
static mut G_DUMP_STATE: i32 = 0;
static mut G_DUMP_LOCK: i32 = 0;

@always_inline
fn dump_enabled() bool {
    let s = unsafe atomic::load_i32(&G_DUMP_STATE, 0);
    if likely(s == 1) {
        return false;
    }
    if s == 2 {
        return true;
    }
    let on = stdlib::getenv("SC_PROVE_DUMP") != null;
    unsafe atomic::store_i32(&mut G_DUMP_STATE, pick(on, 2i32, 1i32), 0);
    return on;
}

fn dump_write(buf: &String) {
    let path = switch stdlib::get_env("SC_PROVE_DUMP") {
        Some(p) => p,
        None => {
            return;
        },
    };
    if path.len() == 0 {
        return;
    }
    while !unsafe atomic::cas_i32(&mut G_DUMP_LOCK, 0, 1, false, 1, 0) {}
    let f = stdio::fopen(&path, "ab");
    if f != null {
        let _ = unsafe stdio::fwrite(buf.as_ptr(), 1, buf.len(), f);
        let _ = unsafe stdio::fclose(f);
    }
    unsafe atomic::store_i32(&mut G_DUMP_LOCK, 0, 2);
}

fn push_u32(out: &mut String, v: u32) {
    out.push_str(format("{}", v).as_str());
}

fn push_num(out: &mut String, v: &Num) {
    let s = v.to_string();
    out.push_str(&s);
}

fn dump_cnf_clauses(out: &mut String, cnf: &Cnf) {
    let m = cnf.ends_len;
    let cnf_ep = cnf.ends_slice();
    let cnf_lp = cnf.lits_slice();
    let mut s: usize = 0;
    for ci in 0..m {
        let e = cnf_ep[ci] as usize;
        out.push_str("C ");
        push_u32(out, (e - s) as u32);
        for j in s..e {
            out.push_byte(b' ');
            push_u32(out, cnf_lp[j]);
        }
        out.push_byte(b'\n');
        s = e;
    }
}

fn dump_lrat(cnf: &Cnf, pf: []u32, pf_len: usize) {
    let mut out = String::new();
    out.push_str(format("LRAT {} {}\n", cnf.nv, cnf.ends_len).as_str());
    dump_cnf_clauses(&mut out, cnf);
    let mut p: usize = 0;
    while p + 2 <= pf_len {
        let id = pf[p];
        let n = pf[p + 1] as usize;
        let ls = p + 2;
        if ls + n + 1 > pf_len {
            break;
        }
        let nh = pf[ls + n] as usize;
        let hs = ls + n + 1;
        if hs + nh > pf_len {
            break;
        }
        out.push_str("S ");
        push_u32(&mut out, id);
        out.push_byte(b' ');
        push_u32(&mut out, n as u32);
        for j in ls..ls + n {
            out.push_byte(b' ');
            push_u32(&mut out, pf[j]);
        }
        out.push_str(" | ");
        push_u32(&mut out, nh as u32);
        for j in hs..hs + nh {
            out.push_byte(b' ');
            push_u32(&mut out, pf[j]);
        }
        out.push_byte(b'\n');
        p = hs + nh;
    }
    out.push_str("END\n");
    dump_write(&out);
}

fn dump_lrat_inc(cnf: &Cnf, pf: []u32, pf_len: usize, want_unit: u32) {
    let mut out = String::new();
    out.push_str(format("LRAT_INC {} {} {}\n", cnf.nv, cnf.ends_len, want_unit).as_str());
    dump_cnf_clauses(&mut out, cnf);
    let mut p: usize = 0;
    while p + 2 <= pf_len {
        let id = pf[p];
        let n_raw = pf[p + 1];
        if n_raw == LRAT_ORIG_TAG {
            if p + 3 > pf_len {
                break;
            }
            let ci = pf[p + 2];
            out.push_str(format("O {} {}\n", id, ci).as_str());
            p += 3;
            continue;
        }
        let n = n_raw as usize;
        let ls = p + 2;
        if ls + n + 1 > pf_len {
            break;
        }
        let nh = pf[ls + n] as usize;
        let hs = ls + n + 1;
        if hs + nh > pf_len {
            break;
        }
        out.push_str("S ");
        push_u32(&mut out, id);
        out.push_byte(b' ');
        push_u32(&mut out, n as u32);
        for j in ls..ls + n {
            out.push_byte(b' ');
            push_u32(&mut out, pf[j]);
        }
        out.push_str(" | ");
        push_u32(&mut out, nh as u32);
        for j in hs..hs + nh {
            out.push_byte(b' ');
            push_u32(&mut out, pf[j]);
        }
        out.push_byte(b'\n');
        p = hs + nh;
    }
    out.push_str("END\n");
    dump_write(&out);
}

fn dump_mark_term(tid: u32, nt: usize, mark: &mut Vector<u8>, work: &mut Vector<u32>) {
    if tid as usize < nt && mark[tid as usize] == 0 {
        mark[tid as usize] = 1;
        work.push(tid);
    }
}

fn dump_mark_row_ref(r: RowRef, nt: usize, mark: &mut Vector<u8>, work: &mut Vector<u32>) {
    if r.kind == RW_LO || r.kind == RW_HI {
        dump_mark_term(r.i, nt, mark, work);
    } else if r.kind == RW_FIX_LE || r.kind == RW_FIX_GE {
        dump_mark_term(r.i >> 1, nt, mark, work);
    }
}

fn dump_theory(tm: &Terms, st: &Stated, pf: &Proof) {
    let nt = tm.ts.len();
    let mut mark = Vector::<u8>::new();
    mark.resize_default(nt);
    let mut work = Vector::<u32>::new();
    for i in 0..st.rows.len() {
        let r = st.rows[i];
        for j in r.start..r.start + r.len {
            dump_mark_term(st.pool[j as usize].atom, nt, &mut mark, &mut work);
        }
    }
    for i in 0..st.eqs.len() {
        let q = st.eqs[i];
        dump_mark_term((q >> 32) as u32, nt, &mut mark, &mut work);
        dump_mark_term(q as u32, nt, &mut mark, &mut work);
    }
    for i in 0..st.neqs.len() {
        let q = st.neqs[i];
        dump_mark_term((q >> 32) as u32, nt, &mut mark, &mut work);
        dump_mark_term(q as u32, nt, &mut mark, &mut work);
    }
    for i in 0..st.lits.len() {
        dump_mark_term((st.lits[i] >> 1) as u32, nt, &mut mark, &mut work);
    }
    for i in 0..pf.facts.len() {
        let f = pf.facts[i];
        dump_mark_term(f.a, nt, &mut mark, &mut work);
        dump_mark_term(f.b, nt, &mut mark, &mut work);
        if f.kind == F_SEL || f.kind == F_SEQ {
            dump_mark_term(f.q, nt, &mut mark, &mut work);
        }
    }
    for i in 0..pf.nodes.len() {
        let nd = pf.nodes[i];
        if nd.kind == N_SPLIT {
            dump_mark_term(nd.atom, nt, &mut mark, &mut work);
        }
    }
    for i in 0..pf.mults.len() {
        dump_mark_row_ref(pf.mults[i].r, nt, &mut mark, &mut work);
    }
    for i in 0..pf.trees.len() {
        let t = pf.trees[i];
        if t.ha != NONE {
            dump_mark_term(t.ha, nt, &mut mark, &mut work);
            dump_mark_term(t.hb, nt, &mut mark, &mut work);
        }
    }
    for i in 0..pf.prods.len() {
        let pr = pf.prods[i];
        dump_mark_row_ref(pr.a, nt, &mut mark, &mut work);
        dump_mark_row_ref(pr.b, nt, &mut mark, &mut work);
    }
    for i in 0..pf.monos.len() {
        dump_mark_term(pf.monos[i], nt, &mut mark, &mut work);
    }
    let mut ops = Vector::<u32>::new();
    let mut wi: usize = 0;
    while wi < work.len() {
        let tid = work[wi];
        wi += 1;
        ops.clear_copy();
        tm.operands(tid, &mut ops);
        for j in 0..ops.len() {
            dump_mark_term(ops[j], nt, &mut mark, &mut work);
        }
    }
    let mut out = String::new();
    out.push_str(format("THEORY {} {}\n", nt, work.len()).as_str());
    for i in 0..nt {
        if mark[i] == 0 {
            continue;
        }
        let x = tm.at(i as u32);
        let xv = tm.num(&x);
        out.push_str(format("T {} {} {} {} {} {} ", i, x.op, x.w, x.sg as u32, x.a, x.b).as_str());
        push_num(&mut out, &xv);
        switch tm.low(i as u32) {
            Some(lo) => {
                out.push_str(" 1 ");
                push_num(&mut out, &lo);
            },
            None => out.push_str(" 0 0"),
        }
        switch tm.high(i as u32) {
            Some(hi) => {
                out.push_str(" 1 ");
                push_num(&mut out, &hi);
            },
            None => out.push_str(" 0 0"),
        }
        ops.clear_copy();
        tm.operands(i as u32, &mut ops);
        out.push_str(format(" {}", ops.len()).as_str());
        for j in 0..ops.len() {
            out.push_byte(b' ');
            push_u32(&mut out, ops[j]);
        }
        out.push_byte(b'\n');
    }
    out.push_str(format("ROWS {}\n", st.rows.len()).as_str());
    for i in 0..st.rows.len() {
        let r = st.rows[i];
        out.push_str("R ");
        push_num(&mut out, &r.k);
        out.push_str(format(" {}", r.len).as_str());
        for j in r.start..r.start + r.len {
            let e = st.pool[j as usize];
            out.push_byte(b' ');
            push_num(&mut out, &e.c);
            out.push_byte(b':');
            push_u32(&mut out, e.atom);
        }
        out.push_byte(b'\n');
    }
    out.push_str(format("EQS {}\n", st.eqs.len()).as_str());
    for i in 0..st.eqs.len() {
        let q = st.eqs[i];
        out.push_str(format("E {} {}\n", (q >> 32) as u32, q as u32).as_str());
    }
    out.push_str(format("NEQS {}\n", st.neqs.len()).as_str());
    for i in 0..st.neqs.len() {
        let q = st.neqs[i];
        out.push_str(format("N {} {}\n", (q >> 32) as u32, q as u32).as_str());
    }
    out.push_str(format("LITS {}\n", st.lits.len()).as_str());
    for i in 0..st.lits.len() {
        let l = st.lits[i];
        out.push_str(format("L {} {}\n", (l >> 1) as u32, (l & 1) as u32).as_str());
    }
    out.push_str(format("FACTS {}\n", pf.facts.len()).as_str());
    for i in 0..pf.facts.len() {
        let f = pf.facts[i];
        out.push_str(format("F {} {} {} {} {}\n", f.kind, f.a, f.b, f.p, f.q).as_str());
    }
    out.push_str(format("CARGS {}\n", pf.cargs.len()).as_str());
    if pf.cargs.len() != 0 {
        out.push_str("CA");
        for i in 0..pf.cargs.len() {
            out.push_byte(b' ');
            push_u32(&mut out, pf.cargs[i]);
        }
        out.push_byte(b'\n');
    }
    out.push_str(format("NODES {}\n", pf.nodes.len()).as_str());
    for i in 0..pf.nodes.len() {
        let nd = pf.nodes[i];
        out.push_str(format("ND {} {} ", nd.kind, nd.atom).as_str());
        push_num(&mut out, &nd.v);
        out.push_str(format(" {} {} {} {}\n", nd.left, nd.right, nd.ms, nd.mn).as_str());
    }
    out.push_str(format("MULTS {}\n", pf.mults.len()).as_str());
    for i in 0..pf.mults.len() {
        let m = pf.mults[i];
        out.push_str("M ");
        push_num(&mut out, &m.m);
        out.push_str(format(" {} {}\n", m.r.kind, m.r.i).as_str());
    }
    out.push_str(format("TREES {}\n", pf.trees.len()).as_str());
    for i in 0..pf.trees.len() {
        let t = pf.trees[i];
        out.push_str(format("TR {} {} {} {}\n", t.root, t.ha, t.hb, t.upto).as_str());
    }
    out.push_str(format("CUTS {}\n", pf.cuts.len()).as_str());
    for i in 0..pf.cuts.len() {
        let c = pf.cuts[i];
        out.push_str(format("CU {} {} {}\n", c.ms, c.mn, c.upto).as_str());
    }
    out.push_str(format("PRODS {}\n", pf.prods.len()).as_str());
    for i in 0..pf.prods.len() {
        let pr = pf.prods[i];
        out.push_str(format("PR {} {} {} {} {} {}\n", pr.a.kind, pr.a.i, pr.b.kind, pr.b.i, pr.ms, pr.mn).as_str());
    }
    out.push_str(format("MONOS {}\n", pf.monos.len()).as_str());
    if pf.monos.len() != 0 {
        out.push_str("MO");
        for i in 0..pf.monos.len() {
            out.push_byte(b' ');
            push_u32(&mut out, pf.monos[i]);
        }
        out.push_byte(b'\n');
    }
    out.push_str(format("END {} {} {}\n", pf.end, pf.p, pf.q).as_str());
    dump_write(&out);
}

// ---- TCB soundness proofs ----------------------------------------------------------------------

lemma kernel_lit_polarity_involution(l: u32)
    ensures (l ^ 1 ^ 1) == l
    ensures (l ^ 1) != l
    ensures (l ^ 1) >> 1 == l >> 1
    ensures ((l ^ 1) & 1) != (l & 1)
{}

lemma kernel_lit_pair_in_bounds(l: u32, nv: u32)
    requires nv <= 0x7FFFFFFFu32
    requires l < 2 * nv
    ensures (l ^ 1) < 2 * nv
{}

lemma lrat_hint_sentinel_distinct(l: u32, nl: u32)
    requires nl < HINT_SAT
    requires l < nl
    ensures l != NONE && l != HINT_SAT
{}

lemma lrat_hint_id_bounds(m: u32, spans_len: u32, h: u32)
    requires m as u64 + spans_len as u64 + 1 <= u32::MAX as u64
    requires h != 0 && h < m + spans_len + 1
    ensures h <= m ==> h - 1 < m
    ensures h <= m && h > 1 ==> h - 2 < h - 1 && h - 2 < m
    ensures h > m ==> h - m - 1 < spans_len
{}

lemma lrat_step_monotonicity(m: u32, spans_len: u32, h: u32)
    requires m as u64 + spans_len as u64 + 2 <= u32::MAX as u64
    requires h != 0 && h < m + spans_len + 1
    ensures h < m + (spans_len + 1) + 1
    ensures m + spans_len + 1 != h
    ensures m + spans_len + 1 - m - 1 == spans_len
{}

lemma lrat_span_pack_roundtrip(ls: u32, n: u32)
    requires ls as u64 + n as u64 <= u32::MAX as u64
    ensures ((ls as u64 << 32 | (ls + n) as u64) >> 32) as u32 == ls
    ensures ((ls as u64 << 32 | (ls + n) as u64) & 0xFFFFFFFFu64) as u32 == ls + n
    ensures ls <= ls + n
{}

spec fn lrat_val_consistent(v_l: u8, v_neg: u8) bool {
    return v_l == 0 && v_neg == 0 || v_l == 1 && v_neg == 2 || v_l == 2 && v_neg == 1;
}

lemma lrat_assign_and_undo_consistent()
    ensures lrat_val_consistent(0, 0)
    ensures lrat_val_consistent(1, 2)
    ensures lrat_val_consistent(2, 1)
{}

lemma lrat_rup_conflict_sound(c: Seq<u32>, v: Seq<u8>, m: Seq<bool>)
    requires v.len() == m.len()
    requires forall l in 0..v.len() { v[l] == 2 ==> !m[l] }
    requires forall q in 0..c.len() { c[q] as int < v.len() && v[c[q] as int] == 2 }
    ensures forall q in 0..c.len() { !m[c[q] as int] }
{}

lemma lrat_rup_unit_sound(c: Seq<u32>, u: u32, v: Seq<u8>, m: Seq<bool>, sat_idx: int)
    requires v.len() == m.len()
    requires u as int < v.len()
    requires forall l in 0..v.len() { v[l] == 2 ==> !m[l] }
    requires forall q in 0..c.len() { c[q] as int < v.len() && (c[q] == u || v[c[q] as int] == 2) }
    requires 0 <= sat_idx && sat_idx < c.len() && m[c[sat_idx] as int]
    ensures m[u as int]
{}

lemma lrat_rup_tautology_sound(c: Seq<u32>, i: int, j: int, m: Seq<bool>)
    requires 0 <= i && i < c.len() && 0 <= j && j < c.len()
    requires c[i] as int < m.len() && (c[i] ^ 1) as int < m.len()
    requires c[j] == (c[i] ^ 1)
    requires m[(c[i] ^ 1) as int] == !m[c[i] as int]
    ensures m[c[i] as int] || m[c[j] as int]
{}

lemma lrat_empty_clause_unsat(c: Seq<u32>, m: Seq<bool>)
    requires c.len() == 0
    ensures !exists q in 0..c.len() { c[q] as int < m.len() && m[c[q] as int] }
{}

lemma pair_roundtrip(a: u32, b: u32)
    ensures (pair(a, b) >> 32) as u32 == a
    ensures (pair(a, b) & 0xFFFFFFFFu64) as u32 == b
{}

lemma pair_injective(a1: u32, b1: u32, a2: u32, b2: u32)
    requires pair(a1, b1) == pair(a2, b2)
    ensures a1 == a2 && b1 == b2
{
    pair_roundtrip(a1, b1);
    pair_roundtrip(a2, b2);
}

lemma same_pair_properties(x: u64, a: u32, b: u32)
    ensures same_pair(x, a, b) == same_pair(x, b, a)
    ensures same_pair(pair(a, b), a, b)
    ensures same_pair(pair(a, b), b, a)
{}

lemma prod_base_acyclic()
    ensures !prod_base(RW_PROD)
    ensures !prod_base(RW_CUT)
    ensures !prod_base(RW_HYP)
    ensures !prod_base(RW_FIX_LE)
    ensures !prod_base(RW_FIX_GE)
{}

lemma tree_child_progress(node: u32, left: u32, right: u32, n: u32)
    requires left > node && right > node && left < n && right < n
    ensures n - left < n - node
    ensures n - right < n - node
{}

lemma kernel_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        kernel_mul_nonneg(a - 1, b);
    }
}

lemma farkas_combination_sound(a: int, b: int, ma: int, mb: int)
    requires ma > 0 && mb > 0 && a <= 0 && b <= 0
    ensures ma * a + mb * b <= 0
{
    kernel_mul_nonneg(ma, -a);
    kernel_mul_nonneg(mb, -b);
}

lemma product_row_sound(a: int, b: int)
    requires a <= 0 && b <= 0
    ensures -(a * b) <= 0
{
    kernel_mul_nonneg(-a, -b);
}

lemma cg_tighten_sound(sum: int, q: int, k: int, g: int)
    requires g > 0
    requires sum == g * q
    requires sum + k <= 0
    ensures q + if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    } <= 0
{
    let r = if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    };
    assert r * g <= k + g - 1 by {};
    if q + r >= 1 {
        kernel_mul_nonneg(q + r - 1, g);
        assert (q + r) * g >= g by {};
    }
}

lemma split_dichotomy_sound(atom: int, v: int)
    ensures atom - v <= 0 || v + 1 - atom <= 0
{}

lemma fixed_bounds_unique(lo: int, hi: int, y: int)
    requires lo <= y && y <= hi && lo == hi
    ensures y == lo
{}
