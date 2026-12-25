// CFG structural analysis for structured-control-flow backends (Ramsey, "Beyond Relooper", ICFP 2022).
// Consumes a LIR `Body` and its `Live` RPO/predecessor tables to compute immediate dominators,
// forward in-edge counts, loop headers, and RPO-ordered dominator-tree children. Assumes a
// reducible CFG (enforced by `lir::verify`), where `rpo[t] <= rpo[s]` characterizes back edges.

import lir::ir as *;
import codegen::live as lv;

/// Reusable dominator-tree and loop-header table for structured-control-flow lowering (Wasm).
/// Populated by `run` from a reducible CFG; unreachable blocks keep `rpo[k] == NONE`.
pub(package) struct Shape {
    pub(package) rpo: Vector<u32>, /// per-block RPO rank (`NONE` if unreachable)
    pub(package) order: Vector<u32>, /// reachable block IDs in RPO order
    pub(package) idom: Vector<u32>, /// immediate dominator per block (entry's is itself)
    pub(package) fwd: Vector<u32>, /// non-back-edge predecessor count per block
    pub(package) header: Vector<bool>, /// true for back-edge targets
    pub(package) kids_at: Vector<u32>, /// CSR offsets into `kids` (len `nb + 1`)
    pub(package) kids: Vector<u32>, /// dominator-tree children per block in RPO order
    succ: Vector<u32>, // scratch successor-edge buffer
}

extend Shape {
    pub(package) const fn new() Shape {
        return Shape {};
    }

    pub(package) const fn merge(self: &Self, k: u32) bool {
        return self.fwd[k as usize] >= 2;
    }

    pub(package) const fn back(self: &Self, s: u32, t: u32) bool {
        return is_back_edge(self.rpo[s as usize], self.rpo[t as usize]);
    }

    /// Compute dominators, loop headers, and dominator children for `b` from `l`'s RPO and predecessors.
    pub(package) fn run(self: &mut Self, b: &Body, l: &lv::Live) {
        let nb = b.blocks.len();
        self.rpo.truncate(0);
        self.rpo.extend_copy(&l.rpo);
        fill(&mut self.idom, nb, NONE);
        fill(&mut self.fwd, nb, 0);
        self.header.truncate(0);
        self.header.resize_default(nb);
        self.order.truncate(0);
        for k in 0..nb {
            if self.rpo[k] != NONE {
                self.order.push(0);
            }
        }
        for k in 0..nb {
            if self.rpo[k] != NONE {
                self.order[self.rpo[k] as usize] = k as u32;
            }
        }
        for q in 0..self.order.len() {
            let k = self.order[q];
            let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                if self.back(k, s) {
                    self.header[s as usize] = true;
                } else {
                    self.fwd[s as usize] += 1;
                }
            }
        }
        self.dominators(b, l);
        fill(&mut self.kids_at, nb + 1, 0);
        for q in 1..self.order.len() {
            let k = self.order[q];
            self.kids_at[self.idom[k as usize] as usize + 1] += 1;
        }
        for k in 0..nb {
            self.kids_at[k + 1] += self.kids_at[k];
        }
        fill(&mut self.kids, self.kids_at[nb] as usize, 0);
        let mut fillp = Vector::<u32>::with_capacity(nb + 1);
        fillp.extend_copy(&self.kids_at);
        for q in 1..self.order.len() {
            let k = self.order[q];
            let d = self.idom[k as usize] as usize;
            self.kids[fillp[d] as usize] = k;
            fillp[d] += 1;
        }
    }

    // Cooper-Harvey-Kennedy iterative dominators; reducible CFGs converge in two RPO passes.
    const fn dominators(self: &mut Self, b: &Body, l: &lv::Live) {
        let nb = b.blocks.len();
        if self.order.len() == 0 {
            return;
        }
        self.idom[self.order[0] as usize] = self.order[0];
        for _ in 0..nb + 1 {
            let mut changed = false;
            for q in 1..self.order.len() {
                let k = self.order[q] as usize;
                let mut d = NONE;
                for j in l.pat[k]..l.pat[k + 1] {
                    let p = l.preds[j as usize];
                    if self.idom[p as usize] == NONE {
                        continue;
                    }
                    d = if d == NONE {
                        p
                    } else {
                        dom_meet(&self.idom, &self.rpo, d, p)
                    };
                }
                if d != self.idom[k] {
                    self.idom[k] = d;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
    }

    const fn dominates(self: &Self, d: u32, x: u32) bool {
        let mut k = x;
        for _ in 0..self.idom.len() + 1 {
            if k == d {
                return true;
            }
            if k == self.order[0] || k as usize >= self.idom.len() || self.idom[k as usize] == NONE {
                return false;
            }
            k = self.idom[k as usize];
        }
        return false;
    }

    /// Validate RPO bijection, dominator soundness over predecessors, and `kids_at`/`kids` CSR order.
    /// Returns `""` on success or a static tag naming the first violated invariant.
    pub(package) const fn verify_shape(self: &Self, b: &Body, l: &lv::Live) str<'static> {
        let nb = b.blocks.len();
        if self.rpo.len() != nb || self.idom.len() != nb || self.fwd.len() != nb || self.header.len() != nb || self.kids_at.len() != nb + 1 {
            return "shape-table-len";
        }
        if self.order.len() == 0 {
            return "";
        }
        let root = self.order[0];
        if root as usize >= nb || self.rpo[root as usize] != 0 || self.idom[root as usize] != root {
            return "shape-root";
        }
        for q in 0..self.order.len() {
            let k = self.order[q];
            if k as usize >= nb || self.rpo[k as usize] != q as u32 {
                return "shape-rpo-mismatch";
            }
            if q > 0 {
                let d = self.idom[k as usize];
                if d as usize >= nb || self.rpo[d as usize] == NONE || self.rpo[d as usize] >= self.rpo[k as usize] {
                    return "shape-idom-order";
                }
                for j in l.pat[k as usize]..l.pat[k as usize + 1] {
                    let p = l.preds[j as usize];
                    if p as usize < nb && self.rpo[p as usize] != NONE && !self.dominates(d, p) {
                        return "shape-idom-pred";
                    }
                }
            }
        }
        if self.kids_at[0] != 0 || self.kids_at[nb] as usize != self.kids.len() {
            return "shape-kids-bounds";
        }
        for d in 0..nb {
            if self.kids_at[d] > self.kids_at[d + 1] {
                return "shape-kids-order";
            }
            let mut prev_rpo: u32 = 0;
            for j in self.kids_at[d]..self.kids_at[d + 1] {
                let c = self.kids[j as usize];
                if c as usize >= nb || c == root || self.idom[c as usize] != d as u32 {
                    return "shape-kid-parent";
                }
                if j > self.kids_at[d] && self.rpo[c as usize] <= prev_rpo {
                    return "shape-kids-rpo-order";
                }
                prev_rpo = self.rpo[c as usize];
            }
        }
        return "";
    }
}

pub(package) const fn is_back_edge(rpo_s: u32, rpo_t: u32) bool
    ensures |r| r == rpo_t <= rpo_s
{
    return rpo_t <= rpo_s;
}

lemma reducible_forward_dag(rpo_s: u32, rpo_t: u32)
    requires !is_back_edge(rpo_s, rpo_t)
    ensures rpo_s < rpo_t
{}
