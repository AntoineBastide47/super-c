// Hotspot complexity polynomial, CFG/loop/recursion analysis, and data structures.
import ast::ast as ast;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import emit::mangle as mangle;
import module::loader as loader;
import utils::errors as diag;

const PKG_PROJECT: u8 = 0;
const PKG_VENDOR: u8 = 1;
pub(module) const PKG_STD: u8 = 2;
const PKG_FFI: u8 = 3;

pub(module) const REC_NONE: u8 = 0;
pub(module) const REC_TAIL: u8 = 1;
pub(module) const REC_LINEAR: u8 = 2;
pub(module) const REC_LOG: u8 = 3;
pub(module) const REC_DIV_CONQ: u8 = 4;
pub(module) const REC_BRANCH: u8 = 5;
pub(module) const REC_MUTUAL: u8 = 6;
pub(module) const REC_TREE: u8 = 7;
pub(module) const REC_IN_LOOP_CONST: u8 = 8;
pub(module) const REC_FACTORIAL: u8 = 9;
pub(module) const REC_SUPER_EXP: u8 = 10;
pub(module) const REC_BOUNDED: u8 = 11;

pub(module) const LOOP_LINEAR: u8 = 0;
pub(module) const LOOP_CONST: u8 = 1;
const LOOP_LOG: u8 = 2;
pub(module) const LOOP_EXP2: u8 = 3;
pub(module) const LOOP_SUBMASK: u8 = 4;

const MAX_COEF: u64 = 1000000000000;
const MAX_DEG: u8 = 16;
const MAX_LOG: u8 = 8;
const MAX_EXP_BASE: u16 = 256;
const MAX_FACT_DEG: u8 = 4;
const MAX_NN_DEG: u8 = 4;
const MAX_POLY_TERMS: usize = 8;

/// One symbolic complexity term: `coef * (n^n)^nn_deg * (n!)^fact_deg * exp_base^n * n^deg * log(n)^log_deg`.
/// `exp_base == 0` denotes non-exponential; exponential terms normalize to `exp_base >= 2`.
@derive(Copy)
pub(package) struct Term {
    pub(package) coef: u64,
    pub(package) nn_deg: u8,
    pub(package) fact_deg: u8,
    pub(package) exp_base: u16,
    pub(package) deg: u8,
    pub(package) log_deg: u8,
}

/// Symbolic cost polynomial represented as a normalized sum of `Term`s (Big-O degree and coefficients).
pub(package) struct Poly {
    pub(package) terms: Vector<Term>,
}

const fn clamp_coef(v: u64) u64 {
    return if v > MAX_COEF {
        MAX_COEF
    } else {
        v
    };
}

const fn sat_add_coef(a: u64, b: u64) u64 {
    return clamp_coef(a.saturating_add(b));
}

const fn sat_mul_coef(a: u64, b: u64) u64 {
    return clamp_coef(a.saturating_mul(b));
}

pub(module) const fn clamp_u8(v: u32, hi: u8) u8 {
    return if v > hi as u32 {
        hi
    } else {
        v as u8
    };
}

const fn term_order_cmp(a: Term, b: Term) i32 {
    if a.nn_deg != b.nn_deg {
        return if a.nn_deg > b.nn_deg {
            1
        } else {
            -1
        };
    }
    if a.fact_deg != b.fact_deg {
        return if a.fact_deg > b.fact_deg {
            1
        } else {
            -1
        };
    }
    if a.exp_base != b.exp_base {
        return if a.exp_base > b.exp_base {
            1
        } else {
            -1
        };
    }
    if a.deg != b.deg {
        return if a.deg > b.deg {
            1
        } else {
            -1
        };
    }
    if a.log_deg != b.log_deg {
        return if a.log_deg > b.log_deg {
            1
        } else {
            -1
        };
    }
    return 0;
}

pub(module) const fn term_same_key(a: Term, b: Term) bool {
    return a.nn_deg == b.nn_deg && a.fact_deg == b.fact_deg && a.exp_base == b.exp_base && a.deg == b.deg && a.log_deg == b.log_deg;
}

const fn term_is_const(t: Term) bool {
    return t.nn_deg == 0 && t.fact_deg == 0 && t.exp_base < 2 && t.deg == 0 && t.log_deg == 0;
}

const fn term_mul(a: Term, b: Term) Term {
    let mut eb: u16 = 0;
    if a.exp_base >= 2 && b.exp_base >= 2 {
        let p = a.exp_base as u32 * b.exp_base as u32;
        eb = if p > MAX_EXP_BASE as u32 {
            MAX_EXP_BASE
        } else {
            p as u16
        };
    } else if a.exp_base >= 2 {
        eb = a.exp_base;
    } else if b.exp_base >= 2 {
        eb = b.exp_base;
    }
    return Term {
        coef: sat_mul_coef(a.coef, b.coef),
        nn_deg: clamp_u8(a.nn_deg as u32 + b.nn_deg as u32, MAX_NN_DEG),
        fact_deg: clamp_u8(a.fact_deg as u32 + b.fact_deg as u32, MAX_FACT_DEG),
        exp_base: eb,
        deg: clamp_u8(a.deg as u32 + b.deg as u32, MAX_DEG),
        log_deg: clamp_u8(a.log_deg as u32 + b.log_deg as u32, MAX_LOG),
    };
}

extend Poly {
    pub(package) fn constant(c: u64) Poly {
        let mut terms = Vector::<Term>::new();
        let cc = if c == 0 {
            1u64
        } else {
            clamp_coef(c)
        };
        terms.push(Term { coef: cc, nn_deg: 0, fact_deg: 0, exp_base: 0, deg: 0, log_deg: 0 });
        return Poly { terms: terms };
    }

    pub(package) fn zero() Poly {
        return Poly { terms: Vector::<Term>::new() };
    }

    pub(package) fn var_n() Poly {
        let mut terms = Vector::<Term>::new();
        terms.push(Term { coef: 1, nn_deg: 0, fact_deg: 0, exp_base: 0, deg: 1, log_deg: 0 });
        return Poly { terms: terms };
    }

    pub(package) fn log_n() Poly {
        let mut terms = Vector::<Term>::new();
        terms.push(Term { coef: 1, nn_deg: 0, fact_deg: 0, exp_base: 0, deg: 0, log_deg: 1 });
        return Poly { terms: terms };
    }

    pub(package) fn exp_n(base: u8) Poly {
        let b: u16 = if base < 2 {
            2u16
        } else {
            base
        };
        let mut terms = Vector::<Term>::new();
        terms.push(Term { coef: 1, nn_deg: 0, fact_deg: 0, exp_base: b, deg: 0, log_deg: 0 });
        return Poly { terms: terms };
    }

    pub(package) fn fact_n() Poly {
        let mut terms = Vector::<Term>::new();
        terms.push(Term { coef: 1, nn_deg: 0, fact_deg: 1, exp_base: 0, deg: 0, log_deg: 0 });
        return Poly { terms: terms };
    }

    pub(package) fn n_pow_n() Poly {
        let mut terms = Vector::<Term>::new();
        terms.push(Term { coef: 1, nn_deg: 1, fact_deg: 0, exp_base: 0, deg: 0, log_deg: 0 });
        return Poly { terms: terms };
    }

    pub(package) fn clone_poly(self: &Self) Poly {
        let mut out = Vector::<Term>::with_capacity(self.terms.len());
        for i in 0..self.terms.len() {
            out.push(self.terms[i]);
        }
        return Poly { terms: out };
    }

    pub(module) fn normalize(self: &mut Self) {
        let n = self.terms.len();
        for i in 1..n {
            let key = self.terms[i];
            let mut j = i;
            while j > 0 && term_order_cmp(key, self.terms[j - 1]) > 0 {
                self.terms.set(j, self.terms[j - 1]);
                j -= 1;
            }
            self.terms.set(j, key);
        }
        let mut out = Vector::<Term>::with_capacity(
            if n < MAX_POLY_TERMS {
                n
            } else {
                MAX_POLY_TERMS
            },
        );
        for i in 0..n {
            let t = self.terms[i];
            if t.coef == 0 {
                continue;
            }
            if out.len() != 0 && term_same_key(out[out.len() - 1], t) {
                let last = out.len() - 1;
                let mut cur = out[last];
                cur.coef = sat_add_coef(cur.coef, t.coef);
                out.set(last, cur);
            } else if out.len() < MAX_POLY_TERMS {
                out.push(t);
            }
        }
        self.terms = out;
    }

    pub(package) fn add(self: &Self, other: &Poly) Poly {
        let na = self.terms.len();
        let nb = other.terms.len();
        let mut out = Vector::<Term>::with_capacity(MAX_POLY_TERMS);
        let mut ia: usize = 0;
        let mut ib: usize = 0;
        while (ia < na || ib < nb) && out.len() < MAX_POLY_TERMS {
            if ia < na && ib < nb {
                let ta = self.terms[ia];
                let tb = other.terms[ib];
                let c = term_order_cmp(ta, tb);
                if c > 0 {
                    if ta.coef != 0 {
                        out.push(ta);
                    }
                    ia += 1;
                } else if c < 0 {
                    if tb.coef != 0 {
                        out.push(tb);
                    }
                    ib += 1;
                } else {
                    let mut m = ta;
                    m.coef = sat_add_coef(ta.coef, tb.coef);
                    if m.coef != 0 {
                        out.push(m);
                    }
                    ia += 1;
                    ib += 1;
                }
            } else if ia < na {
                let ta = self.terms[ia];
                if ta.coef != 0 {
                    out.push(ta);
                }
                ia += 1;
            } else {
                let tb = other.terms[ib];
                if tb.coef != 0 {
                    out.push(tb);
                }
                ib += 1;
            }
        }
        return Poly { terms: out };
    }

    pub(package) fn mul(self: &Self, other: &Poly) Poly {
        if self.terms.len() == 0 || other.terms.len() == 0 {
            return Poly::constant(1);
        }
        let mut out = Vector::<Term>::with_capacity(self.terms.len() * other.terms.len());
        for i in 0..self.terms.len() {
            for j in 0..other.terms.len() {
                out.push(term_mul(self.terms[i], other.terms[j]));
            }
        }
        let mut p = Poly { terms: out };
        p.normalize();
        return p;
    }

    /// Interprocedural multiplication across a call/SCC boundary: keeps only the dominant
    /// super-polynomial factor (preventing runaway `2^n -> 4^n -> 256^n` compounding) and caps
    /// newly compounded polynomial degree at `max(4, max(a.deg, b.deg))`.
    pub(package) fn mul_interproc(self: &Self, other: &Poly) Poly {
        if self.terms.len() == 0 || other.terms.len() == 0 {
            return Poly::constant(1);
        }
        let mut out = Vector::<Term>::with_capacity(self.terms.len() * other.terms.len());
        for i in 0..self.terms.len() {
            let ta = self.terms[i];
            for j in 0..other.terms.len() {
                let tb = other.terms[j];
                let a_super = ta.nn_deg > 0 || ta.fact_deg > 0 || ta.exp_base >= 2;
                let b_super = tb.nn_deg > 0 || tb.fact_deg > 0 || tb.exp_base >= 2;
                let mut m = term_mul(ta, tb);
                if a_super && b_super {
                    if term_order_cmp(ta, tb) >= 0 {
                        m.nn_deg = ta.nn_deg;
                        m.fact_deg = ta.fact_deg;
                        m.exp_base = ta.exp_base;
                    } else {
                        m.nn_deg = tb.nn_deg;
                        m.fact_deg = tb.fact_deg;
                        m.exp_base = tb.exp_base;
                    }
                }
                let max_d = if ta.deg > tb.deg {
                    ta.deg
                } else {
                    tb.deg
                };
                let deg_cap: u8 = if max_d > 4 {
                    max_d
                } else {
                    4u8
                };
                if m.deg > deg_cap {
                    m.deg = deg_cap;
                }
                if m.log_deg > 2 {
                    m.log_deg = 2;
                }
                out.push(m);
            }
        }
        let mut p = Poly { terms: out };
        p.normalize();
        return p;
    }

    pub(package) fn scale(self: &Self, k: u64) Poly {
        if k == 0 {
            return Poly::zero();
        }
        let mut out = Vector::<Term>::with_capacity(self.terms.len());
        for i in 0..self.terms.len() {
            let mut t = self.terms[i];
            t.coef = sat_mul_coef(t.coef, k);
            out.push(t);
        }
        return Poly { terms: out };
    }

    pub(package) const fn dominant(self: &Self) Term {
        if self.terms.len() == 0 {
            return Term { coef: 1, nn_deg: 0, fact_deg: 0, exp_base: 0, deg: 0, log_deg: 0 };
        }
        return self.terms[0];
    }

    pub(package) const fn is_const_order(self: &Self) bool {
        return term_is_const(self.dominant());
    }

    /// Pack dominant order and leading coefficient into a total-order key:
    /// `nn_deg[63:60] | fact_deg[59:56] | exp_base[55:47] | deg[46:40] | log_deg[39:32] | coef[31:0]`.
    pub(package) const fn asymptotic_rank(self: &Self) u64 {
        let t = self.dominant();
        let nn_r: u64 = if t.nn_deg > 15 {
            15
        } else {
            t.nn_deg
        };
        let fact_r: u64 = if t.fact_deg > 15 {
            15
        } else {
            t.fact_deg
        };
        let exp_r: u64 = if t.exp_base >= 2 {
            if t.exp_base > 256 {
                256
            } else {
                t.exp_base
            }
        } else {
            0
        };
        let deg_r: u64 = if t.deg > 127 {
            127
        } else {
            t.deg
        };
        let c_r: u64 = if t.coef > 0xFFFFFFFF {
            0xFFFFFFFF
        } else {
            t.coef
        };
        return nn_r << 60 | fact_r << 56 | exp_r << 47 | deg_r << 40 | t.log_deg as u64 << 32 | c_r;
    }

    pub(package) fn format_big_o(self: &Self) String {
        let t = self.dominant();
        if term_is_const(t) {
            return String::from_str("O(1)");
        }
        let mut s = String::from_str("O(");
        let mut need_mul = false;
        if t.deg == 1 {
            s.push_byte(b'n');
            need_mul = true;
        } else if t.deg > 1 {
            s.format_into("n^{}", t.deg);
            need_mul = true;
        }
        if t.log_deg == 1 {
            if need_mul {
                s.push_byte(b' ');
            }
            s.push_str("log n");
            need_mul = true;
        } else if t.log_deg > 1 {
            if need_mul {
                s.push_byte(b' ');
            }
            s.format_into("log^{} n", t.log_deg);
            need_mul = true;
        }
        if t.exp_base >= 2 {
            if need_mul {
                s.push_str(" * ");
            }
            s.format_into("{}^n", t.exp_base);
            need_mul = true;
        }
        if t.fact_deg == 1 {
            if need_mul {
                s.push_str(" * ");
            }
            s.push_str("n!");
            need_mul = true;
        } else if t.fact_deg > 1 {
            if need_mul {
                s.push_str(" * ");
            }
            s.format_into("(n!)^{}", t.fact_deg);
            need_mul = true;
        }
        if t.nn_deg == 1 {
            if need_mul {
                s.push_str(" * ");
            }
            s.push_str("n^n");
        } else if t.nn_deg > 1 {
            if need_mul {
                s.push_str(" * ");
            }
            s.format_into("(n^n)^{}", t.nn_deg);
        }
        s.push_byte(b')');
        return s;
    }

    pub(package) fn format_full(self: &Self) String {
        if self.terms.len() == 0 {
            return String::from_str("1");
        }
        let mut s = String::new();
        for i in 0..self.terms.len() {
            if i != 0 {
                s.push_str(" + ");
            }
            let t = self.terms[i];
            if term_is_const(t) {
                s.push_u64(t.coef);
                continue;
            }
            let mut started = false;
            if t.coef != 1 {
                s.push_u64(t.coef);
                started = true;
            }
            if t.nn_deg == 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.push_str("n^n");
                started = true;
            } else if t.nn_deg > 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.format_into("(n^n)^{}", t.nn_deg);
                started = true;
            }
            if t.fact_deg == 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.push_str("n!");
                started = true;
            } else if t.fact_deg > 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.format_into("(n!)^{}", t.fact_deg);
                started = true;
            }
            if t.exp_base >= 2 {
                if started {
                    s.push_byte(b'*');
                }
                s.format_into("{}^n", t.exp_base);
                started = true;
            }
            if t.deg == 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.push_byte(b'n');
                started = true;
            } else if t.deg > 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.format_into("n^{}", t.deg);
                started = true;
            }
            if t.log_deg == 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.push_str("log(n)");
            } else if t.log_deg > 1 {
                if started {
                    s.push_byte(b'*');
                }
                s.format_into("log^{}(n)", t.log_deg);
            }
        }
        return s;
    }
}

// Natural loop discovered from CFG back-edges, classified by trip-count shape (`LOOP_*`).
pub(module) struct LoopInfo {
    pub(module) header: u32,
    pub(module) kind: u8,
    pub(module) const_trips: u64,
    pub(module) ind_local: ir::LocalId, // induction variable local, or `IR_NONE`
    pub(module) bound_local: ir::LocalId,
    pub(module) submask_of: ir::LocalId, // outer mask local when loop iterates submasks
    pub(module) is_range: bool,
    pub(module) members: Vector<bool>, // block membership bitset indexed by block id
}

// Per-function intraprocedural CFG, loop-nesting, and symbolic cost summary over Core IR blocks.
pub(module) struct BodyAnalysis {
    pub(module) nb: usize,
    pub(module) blk_ops: Vector<u64>, // static operation weight per basic block
    pub(module) blk_depth: Vector<u32>,
    pub(module) blk_mult: Vector<Poly>, // symbolic execution multiplier per basic block
    pub(module) blk_line: Vector<u32>,
    pub(module) cold: Vector<bool>, // blocks reachable only through panic/error paths
    pub(module) preds_off: Vector<u32>, // CSR offsets into `preds`
    pub(module) preds: Vector<u32>,
    pub(module) loops: Vector<LoopInfo>,
    pub(module) max_depth: u32,
    pub(module) self_poly: Poly,
}

// Direct call-graph edge from `caller` to `callee` weighted by enclosing loop multiplicity and runtime hits.
pub(module) struct CallEdge {
    pub(module) caller: usize,
    pub(module) callee: usize,
    pub(module) block: u32,
    pub(module) line: u32,
    pub(module) loop_depth: u32,
    pub(module) site_mult: Poly,
    pub(module) runtime_calls: u64,
    pub(module) is_tail_jump: bool,
}

// Static, post-opt, and runtime hotspot metrics accumulated for a single kept function in the report.
pub(module) struct FnRecord {
    pub(module) kept_idx: usize,
    pub(module) name: String,
    pub(module) symbol: String,
    pub(module) bare_symbol: String,
    pub(module) file: String,
    pub(module) line: u32,
    pub(module) pkg_name: String,
    pub(module) pkg_kind: u8,
    pub(module) nb: usize,
    pub(module) max_loop_depth: u32,
    pub(module) recursion: u8,
    pub(module) rec_branch_factor: u8,
    pub(module) rec_has_bitmask: bool,
    pub(module) is_pure: bool,
    pub(module) is_const_fn: bool,
    pub(module) is_iface_default: bool,
    pub(module) allocs_in_loops: u32,
    pub(module) indirect_in_loops: u32,
    pub(module) self_poly: Poly,
    pub(module) incl_poly: Poly,
    pub(module) post_opt_seen: bool,
    pub(module) post_opt_insts: u32,
    pub(module) post_opt_loop_depth: u32,
    pub(module) blk_ops: Vector<u64>,
    pub(module) blk_line: Vector<u32>,
    pub(module) preds_off: Vector<u32>,
    pub(module) preds: Vector<u32>,
    pub(module) loop_headers: Vector<u32>,
    pub(module) loop_members: Vector<Vector<bool>>,
    pub(module) rt_matched: bool,
    pub(module) rt_exact_blocks: bool,
    pub(module) rt_calls: u64,
    pub(module) rt_blocks: u64,
    pub(module) rt_self_ops: u64,
    pub(module) rt_incl_ops: u64,
    pub(module) rt_hottest_line: u32,
    pub(module) rt_hottest_execs: u64,
    pub(module) rt_hot_pc_off: u64,
    pub(module) rt_obs_max_trips: u64,
    pub(module) rt_block_counts: Vector<u64>,
    pub(module) out_edges: Vector<usize>,
    pub(module) in_edges: Vector<usize>,
}

// Non-rewrite performance warning (allocation, indirect call, or panic inside a hot loop).
pub(module) struct AlertRecord {
    pub(module) kind: str<'static>,
    pub(module) file: String,
    pub(module) line: u32,
    pub(module) detail: String,
    pub(module) runtime_calls: u64,
    pub(module) severity_rank: u64,
}

// Actionable algorithmic or micro-architectural rewrite candidate with before/after complexity and diff snippet.
pub(module) struct RewriteSuggestion {
    pub(module) kind: str<'static>,
    pub(module) reduction: str<'static>, // `"order"` for asymptotic improvements, `"constant"` otherwise
    pub(module) confidence: str<'static>,
    pub(module) fn_idx: usize,
    pub(module) file: String,
    pub(module) line: u32,
    pub(module) col: u32,
    pub(module) span_len: u32,
    pub(module) loop_line: u32,
    pub(module) callee_symbol: String,
    pub(module) before_big_o: String,
    pub(module) after_big_o: String,
    pub(module) before_full: String,
    pub(module) after_full: String,
    pub(module) runtime_execs: u64,
    pub(module) summary: String,
    pub(module) rewrite: String,
    pub(module) src_line: String,
    pub(module) loop_src_line: String,
    pub(module) primary_label: String,
    pub(module) loop_label: String,
    pub(module) diff_lines: Vector<String>,
    pub(module) rank_score: u64,
}

pub(module) fn clone_suggestion(sg: &RewriteSuggestion) RewriteSuggestion {
    let mut dl = Vector::<String>::with_capacity(sg.diff_lines.len());
    for i in 0..sg.diff_lines.len() {
        dl.push(sg.diff_lines.at(i).clone());
    }
    return RewriteSuggestion {
        kind: sg.kind,
        reduction: sg.reduction,
        confidence: sg.confidence,
        fn_idx: sg.fn_idx,
        file: sg.file.clone(),
        line: sg.line,
        col: sg.col,
        span_len: sg.span_len,
        loop_line: sg.loop_line,
        callee_symbol: sg.callee_symbol.clone(),
        before_big_o: sg.before_big_o.clone(),
        after_big_o: sg.after_big_o.clone(),
        before_full: sg.before_full.clone(),
        after_full: sg.after_full.clone(),
        runtime_execs: sg.runtime_execs,
        summary: sg.summary.clone(),
        rewrite: sg.rewrite.clone(),
        src_line: sg.src_line.clone(),
        loop_src_line: sg.loop_src_line.clone(),
        primary_label: sg.primary_label.clone(),
        loop_label: sg.loop_label.clone(),
        diff_lines: dl,
        rank_score: sg.rank_score,
    };
}

/// Post-optimization LIR summary for a single function used to suppress alerts eliminated by optimizer passes.
pub(package) struct PostOptFn {
    pub(package) insts: u32,
    pub(package) blocks: u32,
    pub(package) max_loop_depth: u32,
    pub(package) has_div_rem_in_loop: bool,
    pub(package) has_panic_in_loop: bool,
    pub(package) has_indirect_in_loop: bool,
    pub(package) loop_callees: Set<String>,
    pub(package) loop_div_lines: Set<u32>,
    pub(package) loop_panic_lines: Set<u32>,
    pub(package) loop_call_lines: Set<u32>,
}

/// Package-wide post-optimization LIR facts collected before native emission to refine hotspot findings.
pub(package) struct PostOptSummary {
    pub(package) active: bool,
    pub(package) opt_level: i32,
    pub(package) fns: Map<String, PostOptFn>,
    pub(package) live_loop_callees: Set<String>,
    pub(package) live_loop_div_sites: Set<String>,
    pub(package) live_loop_panic_sites: Set<String>,
}

pub(package) const SORT_SELF: u8 = 0;
pub(package) const SORT_INCL: u8 = 1;
pub(package) const SORT_CALLS: u8 = 2;

/// Display, filtering, sorting, and profile metadata options controlling hotspot report rendering.
pub(package) struct HotspotOpts {
    pub(package) static_only: bool,
    pub(package) include_std: bool,
    pub(package) include_cold: bool,
    pub(package) json: bool,
    pub(package) suggest_only: bool,
    pub(package) verbose: bool,
    pub(package) sort_by: u8,
    pub(package) top: usize,
    pub(package) top_explicit: bool,
    pub(package) profile_source: str<'static>,
    pub(package) profile_name: String,
    pub(package) opt_level: i32,
    pub(package) child_exit_code: i32,
}

// Single sorted code-address symbol read from the profiled binary via `nm`/symbol inspection.
pub(module) struct BinSym {
    pub(module) addr: u64,
    pub(module) name: String,
}

/// Address-sorted binary symbol table used to map PC samples back to compiled Super-C and C symbols.
pub(package) struct BinSymTable {
    pub(module) syms: Vector<BinSym>,
}

extend BinSymTable {
    pub(package) fn empty() BinSymTable {
        return BinSymTable { syms: Vector::<BinSym>::new() };
    }

    pub(module) const fn resolve(self: &Self, vm_addr: u64) Option<(str, u64)> {
        let n = self.syms.len();
        if n == 0 || vm_addr < self.syms.at(0).addr {
            return None;
        }
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            if self.syms.at(mid).addr <= vm_addr {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let s = self.syms.at(lo);
        let off = vm_addr - s.addr;
        // 4 MiB single-function cap prevents distant shared-library PCs from aliasing the last text symbol.
        if off >= 4194304 {
            return None;
        }
        return Some((s.name.as_str(), off));
    }
}

// Sample counts attributed to an external/libc symbol not present in the Super-C `FnRecord` table.
pub(module) struct ExtSample {
    pub(module) name: String,
    pub(module) self_samples: u64,
    pub(module) incl_samples: u64,
}

/// Complete hotspot analysis output combining ranked functions, call-graph edges, alerts, and rewrite suggestions.
pub(package) struct HotspotReport {
    pub(module) fns: Vector<FnRecord>,
    pub(module) edges: Vector<CallEdge>,
    pub(module) alerts: Vector<AlertRecord>,
    pub(module) suggestions: Vector<RewriteSuggestion>,
    pub(module) ranked: Vector<usize>,
    pub(module) has_runtime: bool,
    pub(module) is_sample: bool,
    pub(module) sample_hz: u64,
    pub(module) total_samples: u64,
    pub(module) ext_samples: Vector<ExtSample>,
    pub(module) post_opt: bool,
    pub(module) opt_level: i32,
    pub(module) total_rt_ops: u64,
    pub(module) total_rt_blocks: u64,
    pub(module) matched_profile_entries: usize,
    pub(module) total_profile_entries: usize,
}

extend HotspotReport {
    pub(package) fn empty() HotspotReport {
        return HotspotReport {
            fns: Vector::<FnRecord>::new(),
            edges: Vector::<CallEdge>::new(),
            alerts: Vector::<AlertRecord>::new(),
            suggestions: Vector::<RewriteSuggestion>::new(),
            ranked: Vector::<usize>::new(),
            has_runtime: false,
            is_sample: false,
            sample_hz: 0,
            total_samples: 0,
            ext_samples: Vector::<ExtSample>::new(),
            post_opt: false,
            opt_level: 0,
            total_rt_ops: 0,
            total_rt_blocks: 0,
            matched_profile_entries: 0,
            total_profile_entries: 0,
        };
    }
}

pub(module) const fn pkg_info(p: &loader::Package, pkg: u16) (String, u8) {
    if pkg == loader::PKG_STD {
        return (String::from_str("std"), PKG_STD);
    }
    if pkg == loader::PKG_FFI {
        return (String::from_str("ffi"), PKG_FFI);
    }
    if pkg >= loader::PKG_VENDOR {
        let vi = (pkg - loader::PKG_VENDOR) as usize;
        if vi < p.vendors.len() {
            return (p.vendors.at(vi).clone(), PKG_VENDOR);
        }
        return (String::from_str("vendor"), PKG_VENDOR);
    }
    return (String::from_str("project"), PKG_PROJECT);
}

pub(module) const fn rec_kind_name(k: u8) str<'static> {
    if k == REC_TAIL {
        return "tail";
    }
    if k == REC_LINEAR {
        return "linear";
    }
    if k == REC_LOG {
        return "log";
    }
    if k == REC_DIV_CONQ {
        return "divide-and-conquer";
    }
    if k == REC_BRANCH {
        return "branching";
    }
    if k == REC_MUTUAL {
        return "mutual";
    }
    if k == REC_TREE {
        return "tree";
    }
    if k == REC_IN_LOOP_CONST {
        return "branching-in-const-loop";
    }
    if k == REC_FACTORIAL {
        return "factorial";
    }
    if k == REC_SUPER_EXP {
        return "super-exponential";
    }
    if k == REC_BOUNDED {
        return "bounded";
    }
    return "none";
}

pub(module) const fn span_line(line_starts: &Vector<u32>, src_len: usize, sp: tok::Span) u32 {
    if line_starts.len() == 0 {
        return 1;
    }
    let off = if sp.start as usize <= src_len {
        sp.start
    } else {
        src_len as u32
    };
    return diag::line_in(line_starts, off);
}

pub(module) fn source_line_text(line_starts: &Vector<u32>, src: str, line_no: u32) String {
    if line_no == 0 || line_no as usize > line_starts.len() || src.len() == 0 {
        return String::new();
    }
    let ls = line_starts[(line_no - 1) as usize] as usize;
    if ls >= src.len() {
        return String::new();
    }
    let mut le = if line_no as usize < line_starts.len() {
        line_starts[line_no as usize] as usize
    } else {
        src.len()
    };
    if le > src.len() {
        le = src.len();
    }
    while le > ls && (src.byte_at(le - 1) == b'\n' || src.byte_at(le - 1) == b'\r') {
        le -= 1;
    }
    return String::from_str(src.slice(ls, le));
}

pub(module) const fn line_leading_ws(line: str) str {
    let mut i: usize = 0;
    while i < line.len() && (line.byte_at(i) == b' ' || line.byte_at(i) == b'\t') {
        i += 1;
    }
    return line.slice(0, i);
}

pub(module) const fn span_col_and_len(line_starts: &Vector<u32>, src: str, line_no: u32, sp: tok::Span) (u32, u32) {
    if line_no == 0 || line_no as usize > line_starts.len() || src.len() == 0 {
        return (1u32, 1u32);
    }
    let ls = line_starts[(line_no - 1) as usize] as usize;
    let mut le = if line_no as usize < line_starts.len() {
        line_starts[line_no as usize] as usize
    } else {
        src.len()
    };
    if le > src.len() {
        le = src.len();
    }
    while le > ls && (src.byte_at(le - 1) == b'\n' || src.byte_at(le - 1) == b'\r') {
        le -= 1;
    }
    if sp.end > sp.start && sp.start as usize >= ls && sp.start as usize < le {
        let col = (sp.start as usize - ls + 1) as u32;
        let end_c = if sp.end as usize <= le {
            sp.end as usize
        } else {
            le
        };
        let slen = if end_c > sp.start as usize {
            (end_c - sp.start as usize) as u32
        } else {
            1u32
        };
        return (col, slen);
    }
    let mut s = ls;
    while s < le && (src.byte_at(s) == b' ' || src.byte_at(s) == b'\t') {
        s += 1;
    }
    let mut e = le;
    while e > s && (src.byte_at(e - 1) == b' ' || src.byte_at(e - 1) == b'\t') {
        e -= 1;
    }
    let col = (s - ls + 1) as u32;
    let slen = if e > s {
        (e - s) as u32
    } else {
        1u32
    };
    return (col, slen);
}

pub(module) fn replace_span_in_line(src_line: str, col: u32, span_len: u32, repl: str) String {
    if col == 0 || span_len == 0 {
        return String::new();
    }
    let s = (col - 1) as usize;
    let e = s + span_len as usize;
    if s >= src_line.len() || e > src_line.len() {
        return String::new();
    }
    let mut out = String::with_capacity(src_line.len() + repl.len());
    out.push_str(src_line.slice(0, s));
    out.push_str(repl);
    out.push_str(src_line.slice(e, src_line.len()));
    return out;
}

pub(module) fn extract_range_bound_from_line(line: str) String {
    let idx = line.find(" in 0..");
    if idx < 0 {
        return String::new();
    }
    let mut s = idx as usize + 7;
    if s < line.len() && line.byte_at(s) == b'=' {
        s += 1;
    }
    while s < line.len() && line.byte_at(s) == b' ' {
        s += 1;
    }
    let mut e = s;
    let mut depth: i32 = 0;
    while e < line.len() {
        let ch = line.byte_at(e);
        if ch == b'(' || ch == b'[' {
            depth += 1;
        } else if ch == b')' || ch == b']' {
            depth -= 1;
            if depth < 0 {
                break;
            }
        } else if depth == 0 && (ch == b'{' || ch == b';') {
            break;
        }
        e += 1;
    }
    while e > s && (line.byte_at(e - 1) == b' ' || line.byte_at(e - 1) == b'\t') {
        e -= 1;
    }
    if e <= s || e - s > 40 {
        return String::new();
    }
    let raw = line.slice(s, e);
    if raw.contains("..") || raw.contains("//") || raw.contains("&&") || raw.contains("||") {
        return String::new();
    }
    return String::from_str(raw);
}

fn node_ident_str<'a>(a: &ast::Ast, src: str<'a>, id: ast::NodeId) str<'a> {
    if id == ast::NODE_NONE {
        return "";
    }
    let n = a.at_const(id);
    if n.kind == ast::NodeKind::NODE_IDENTIFIER {
        let sp = n.span;
        if sp.start as usize <= sp.end as usize && sp.end as usize <= src.len() {
            return src.slice(sp.start as usize, sp.end as usize);
        }
    }
    return "";
}

pub(module) fn fn_display_name(
    p: &loader::Package,
    mg: &mut mangle::Mangler,
    m: ast::ModuleId,
    node: ast::NodeId,
    line: u32,
) String {
    let md = p.modules.at(m as usize);
    let a = p.module_ast_const(m);
    let src = md.source.as_str();
    let n = a.at_const(node);
    let mut out = String::new();
    if md.path.len() != 0 && md.pkg != loader::PKG_PROJECT {
        out.push_string(&md.path);
        out.push_str("::");
    } else if md.path.len() != 0 && p.modules.len() > 1 && !p.is_root_module(m) {
        out.push_string(&md.path);
        out.push_str("::");
    }
    if n.kind == ast::NodeKind::NODE_FUNCTION {
        let tgt = mg.method_target(m, node);
        if tgt.node != ast::NODE_NONE {
            let ta = p.module_ast_const(tgt.module);
            let tsrc = p.modules.at(tgt.module as usize).source.as_str();
            let tn = ta.at_const(tgt.node);
            let nm_id = if tn.kind == ast::NodeKind::NODE_TYPE_ALIAS {
                tn.as_data.type_alias.name
            } else {
                ta.ext_name(tgt.node)
            };
            let tname = node_ident_str(ta, tsrc, nm_id);
            if tname.len() != 0 {
                out.push_str(tname);
                out.push_str("::");
            }
        }
        let fnm_id = a.ext_name(node);
        let fname = node_ident_str(a, src, fnm_id);
        if fname.len() != 0 {
            out.push_str(fname);
            return out;
        }
    }
    out.format_into("closure@L{}", line);
    return out;
}

pub(module) fn def_callee_short_name(p: &loader::Package, d: ast::DefId) String {
    if d.node == ast::NODE_NONE || d.module as usize >= p.modules.len() {
        return String::new();
    }
    let md = p.modules.at(d.module as usize);
    if !md.has_ast {
        return String::new();
    }
    let a = p.module_ast_const(d.module);
    let n = a.at_const(d.node);
    if n.kind != ast::NodeKind::NODE_FUNCTION {
        return String::new();
    }
    let fnm_id = a.ext_name(d.node);
    let fname = node_ident_str(a, &md.source, fnm_id);
    return String::from_str(fname);
}

pub(module) const fn is_alloc_or_grow_name(name: str) bool {
    return name == "alloc" || name == "realloc" || name == "malloc" || name == "calloc" || name == "allocate" || name == "dealloc" || name == "push" || name == "push_str" || name == "push_string" || name == "reserve" || name == "reserve_exact" || name == "resize" || name == "clone" || name == "format" || name == "from_str" || name == "insert" || name == "extend" || name == "with_capacity";
}

pub(module) fn push_json_escaped(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s.byte_at(i);
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.format_into("\\u{:04x}", b);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

pub(module) fn format_pct_tenths(num: u64, den: u64) String {
    if den == 0 {
        return String::from_str("0.0");
    }
    let tenths = num.saturating_mul(1000) / den;
    let whole = tenths / 10;
    let frac = tenths % 10;
    return format("{}.{}", whole, frac);
}

pub(module) fn push_padded_right(out: &mut String, s: str, width: usize) {
    out.push_str(s);
    if s.len() < width {
        for _i in 0..width - s.len() {
            out.push_byte(b' ');
        }
    }
}

pub(module) fn push_padded_left(out: &mut String, s: str, width: usize) {
    if s.len() < width {
        for _i in 0..width - s.len() {
            out.push_byte(b' ');
        }
    }
    out.push_str(s);
}

pub(module) fn collect_succs(b: &ir::CoreBody, u: u32, out: &mut Vector<u32>) {
    out.clear();
    let nb = b.blocks_len() as u32;
    let t = b.block(u).term;
    if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
        if t.t0 != ir::IR_NONE && t.t0 < nb {
            out.push(t.t0);
        }
    } else if t.kind == ir::TM_SWITCH {
        let live = ir::const_switch_edge(b, u);
        if live != ir::IR_NONE {
            let dst = if live < t.sw_len {
                (b.switch_pair(t.sw_start as usize + live as usize) & 0xFFFFFFFFu64) as u32
            } else {
                t.t0
            };
            if dst != ir::IR_NONE && dst < nb {
                out.push(dst);
            }
            return;
        }
        if t.t0 != ir::IR_NONE && t.t0 < nb {
            out.push(t.t0);
        }
        for k in 0..t.sw_len {
            let dst = (b.switch_pair(t.sw_start as usize + k as usize) & 0xFFFFFFFFu64) as u32;
            if dst != ir::IR_NONE && dst < nb {
                let mut dup = false;
                for j in 0..out.len() {
                    if out[j] == dst {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    out.push(dst);
                }
            }
        }
    }
}

fn rpo_dfs(u: u32, succ_off: &Vector<u32>, succs: &Vector<u32>, vis: &mut Vector<bool>, post: &mut Vector<u32>) {
    let mut stack_node = Vector::<u32>::new();
    let mut stack_edge = Vector::<u32>::new();
    vis.set(u as usize, true);
    stack_node.push(u);
    stack_edge.push(succ_off[u as usize]);
    while stack_node.len() != 0 {
        let top = stack_node.len() - 1;
        let cur = stack_node[top];
        let e = stack_edge[top];
        let end = succ_off[cur as usize + 1];
        if e < end {
            stack_edge.set(top, e + 1);
            let nx = succs[e as usize];
            if !vis[nx as usize] {
                vis.set(nx as usize, true);
                stack_node.push(nx);
                stack_edge.push(succ_off[nx as usize]);
            }
        } else {
            let _ = stack_node.pop();
            let _ = stack_edge.pop();
            post.push(cur);
        }
    }
}

const fn dom_intersect(mut b1: u32, mut b2: u32, idom: &Vector<u32>, rpo_pos: &Vector<u32>, limit: usize) u32 {
    let mut steps: usize = 0;
    while b1 != b2 && steps < limit {
        steps += 1;
        while rpo_pos[b1 as usize] > rpo_pos[b2 as usize] && steps < limit {
            b1 = idom[b1 as usize];
            steps += 1;
        }
        while rpo_pos[b2 as usize] > rpo_pos[b1 as usize] && steps < limit {
            b2 = idom[b2 as usize];
            steps += 1;
        }
    }
    return b1;
}

const fn dominates(h: u32, mut u: u32, idom: &Vector<u32>, nb: usize) bool {
    let mut steps: usize = 0;
    while u != h && u != 0 && u != ir::IR_NONE && steps <= nb {
        u = idom[u as usize];
        steps += 1;
    }
    return u == h;
}

pub(module) const fn operand_const_int(b: &ir::CoreBody, src: str, op_id: ir::OperandId, blk: u32, out: &mut i64) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        let c = b.constant(op.data);
        if c.kind == ir::CK_INT {
            return c.int_value(src, out);
        }
        return false;
    }
    if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return false;
        }
        let loc = pl.base;
        let bk = b.block(blk);
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len == 0 && dpl.base == loc {
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let inner = b.operand(rv.a);
                        if inner.kind == ir::OP_CONST {
                            let c = b.constant(inner.data);
                            if c.kind == ir::CK_INT {
                                return c.int_value(src, out);
                            }
                        }
                    }
                    return false;
                }
            }
        }
    }
    return false;
}

const fn def_is_immutable_const(p: &loader::Package, d: ast::DefId) bool {
    if d.node == ast::NODE_NONE || d.module as usize >= p.modules.len() {
        return false;
    }
    let dn = p.module_ast_const(d.module).at_const(d.node);
    return dn.kind == ast::NodeKind::NODE_CONST && !dn.as_const_def().is_static_mut && !dn.as_const_def().is_extern;
}

const fn operand_is_const_item(p: &loader::Package, b: &ir::CoreBody, op_id: ir::OperandId, blk: u32) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return b.constant(op.data).kind == ir::CK_ITEM;
    }
    if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return false;
        }
        let loc = pl.base;
        let ld = b.local(loc);
        if ld.storage == ir::LS_STATIC_REF && def_is_immutable_const(p, ld.item) {
            return true;
        }
        let bk = b.block(blk);
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len == 0 && dpl.base == loc {
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let inner = b.operand(rv.a);
                        if inner.kind == ir::OP_CONST {
                            return b.constant(inner.data).kind == ir::CK_ITEM;
                        }
                        if inner.kind == ir::OP_COPY || inner.kind == ir::OP_MOVE {
                            let ipl = b.place(inner.data);
                            if ipl.proj_len == 0 {
                                let ild = b.local(ipl.base);
                                return ild.storage == ir::LS_STATIC_REF && def_is_immutable_const(p, ild.item);
                            }
                        }
                    }
                    return false;
                }
            }
        }
    }
    return false;
}

const fn find_const_init_before_loop(
    b: &ir::CoreBody,
    src: str,
    header: u32,
    local: ir::LocalId,
    members: &Vector<bool>,
    preds_off: &Vector<u32>,
    preds: &Vector<u32>,
    out: &mut i64,
) bool {
    let p0 = preds_off[header as usize];
    let p1 = preds_off[header as usize + 1];
    let mut found = false;
    let mut val: i64 = 0;
    for pi in p0..p1 {
        let pr = preds[pi as usize];
        if members[pr as usize] {
            continue;
        }
        let mut cur = pr;
        let mut hit = false;
        for _step in 0..4 {
            let bk = b.block(cur);
            let mut k = bk.stmt_len;
            while k > 0 {
                k -= 1;
                let st = b.stmt(bk.stmt_start + k);
                if st.kind == ir::ST_ASSIGN {
                    let dpl = b.place(st.place);
                    if dpl.proj_len == 0 && dpl.base == local {
                        let rv = b.rvalue(st.rvalue);
                        if rv.kind == ir::RV_USE {
                            let mut v: i64 = 0;
                            if operand_const_int(b, src, rv.a, cur, &mut v) {
                                if found && val != v {
                                    return false;
                                }
                                val = v;
                                found = true;
                                hit = true;
                                break;
                            }
                        }
                        return false;
                    }
                }
            }
            if hit {
                break;
            }
            let cp0 = preds_off[cur as usize];
            let cp1 = preds_off[cur as usize + 1];
            if cp1 - cp0 == 1 && !members[preds[cp0 as usize] as usize] {
                cur = preds[cp0 as usize];
            } else {
                break;
            }
        }
    }
    if found {
        *out = val;
    }
    return found;
}

const fn is_cmp_op(op: u8) bool {
    return op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8 || op == tt::TokenType::BangEqual as u8;
}

pub(module) fn unwrap_local_in_block(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32, depth: u32) ir::LocalId {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return ir::IR_NONE;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return ir::IR_NONE;
    }
    let pl = b.place(op.data);
    if pl.proj_len != 0 {
        return ir::IR_NONE;
    }
    let loc = pl.base;
    if depth >= 3 || b.local(loc).name_len != 0 {
        return loc;
    }
    let bk = b.block(blk);
    let mut k = bk.stmt_len;
    while k > 0 {
        k -= 1;
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == loc {
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                    let inner = unwrap_local_in_block(b, rv.a, blk, depth + 1);
                    if inner != ir::IR_NONE {
                        return inner;
                    }
                }
                break;
            }
        }
    }
    return loc;
}

fn trace_local_source_outside(b: &ir::CoreBody, loc: ir::LocalId, members: &Vector<bool>, depth: u32) ir::LocalId {
    if loc == ir::IR_NONE || depth >= 4 || loc as usize >= b.locals_len() {
        return loc;
    }
    if loc >= 1 && loc <= b.args {
        return loc;
    }
    let nb = b.blocks_len();
    let mut found_src = ir::IR_NONE;
    let mut defs: u32 = 0;
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == loc {
                defs += 1;
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST {
                        let rpl = b.place(op.data);
                        if rpl.proj_len == 0 {
                            found_src = rpl.base;
                        }
                    }
                }
            }
        }
    }
    if defs == 1 && found_src != ir::IR_NONE && found_src != loc {
        return trace_local_source_outside(b, found_src, members, depth + 1);
    }
    return loc;
}

fn local_has_const_upper_bound(b: &ir::CoreBody, src: str, loc: ir::LocalId, members: &Vector<bool>, out_max: &mut u64) bool {
    if loc == ir::IR_NONE || loc as usize >= b.locals_len() {
        return false;
    }
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_BINARY {
                continue;
            }
            let is_gt = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
            let is_lt = rv.c == tt::TokenType::LessThan as u8 || rv.c == tt::TokenType::LessThanEqual as u8;
            if !is_gt && !is_lt {
                continue;
            }
            let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
            let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
            let mut c: i64 = 0;
            if la == loc && operand_const_int(b, src, rv.b, blk as u32, &mut c) && c >= 1 && c <= 16 {
                *out_max = c as u64;
                return true;
            }
            if lb == loc && operand_const_int(b, src, rv.a, blk as u32, &mut c) && c >= 1 && c <= 16 {
                *out_max = c as u64;
                return true;
            }
        }
    }
    return false;
}

fn local_is_pow2_shift(
    b: &ir::CoreBody,
    src: str,
    loc: ir::LocalId,
    header: u32,
    members: &Vector<bool>,
    written: &Vector<bool>,
    depth: u32,
    out_const: &mut u64,
) u8 {
    if loc == ir::IR_NONE || depth >= 4 || loc as usize >= b.locals_len() {
        return 0;
    }
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] && blk as u32 != header {
            continue;
        }
        let bk = b.block(blk as u32);
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 || dpl.base != loc {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                let inner = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                if inner != ir::IR_NONE && inner != loc {
                    let r = local_is_pow2_shift(b, src, inner, header, members, written, depth + 1, out_const);
                    if r != 0 {
                        return r;
                    }
                }
                break;
            }
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::LeftShift as u8 {
                let mut lhs_c: i64 = 0;
                if operand_const_int(b, src, rv.a, blk as u32, &mut lhs_c) && lhs_c >= 1 && lhs_c <= 64 {
                    let mut rhs_c: i64 = 0;
                    if operand_const_int(b, src, rv.b, blk as u32, &mut rhs_c) {
                        if rhs_c >= 0 && rhs_c <= 20 {
                            let trips = lhs_c as u64 << rhs_c as u64;
                            *out_const = if trips == 0 {
                                1u64
                            } else {
                                trips
                            };
                            return 1;
                        }
                        return 0;
                    }
                    let exp_loc = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                    if exp_loc != ir::IR_NONE {
                        let root_exp = trace_local_source_outside(b, exp_loc, members, 0);
                        if !written[root_exp as usize] || blk as u32 == header && !written[exp_loc as usize] {
                            let mut max_k: u64 = 0;
                            if local_has_const_upper_bound(b, src, root_exp, members, &mut max_k) || exp_loc != root_exp && local_has_const_upper_bound(
                                b,
                                src,
                                exp_loc,
                                members,
                                &mut max_k,
                            ) {
                                *out_const = lhs_c as u64 << max_k;
                                return 1;
                            }
                            return 2;
                        }
                    }
                }
            }
            break;
        }
    }
    return 0;
}

fn detect_submask_loop(
    b: &ir::CoreBody,
    src: str,
    members: &Vector<bool>,
    written: &Vector<bool>,
    out_sub: &mut ir::LocalId,
    out_mask: &mut ir::LocalId,
) bool {
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_BINARY || rv.c != tt::TokenType::Ampersand as u8 {
                continue;
            }
            let dst = dpl.base;
            let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
            let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
            if la == ir::IR_NONE || lb == ir::IR_NONE {
                continue;
            }
            let mut sub_cand = ir::IR_NONE;
            let mut mask_cand = ir::IR_NONE;
            for side in 0..2 {
                let dec_loc = if side == 0 {
                    la
                } else {
                    lb
                };
                let m_loc = if side == 0 {
                    lb
                } else {
                    la
                };
                if written[m_loc as usize] {
                    continue;
                }
                let mut j = k;
                while j > 0 {
                    j -= 1;
                    let st2 = b.stmt(bk.stmt_start + j);
                    if st2.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let dp2 = b.place(st2.place);
                    if dp2.proj_len == 0 && dp2.base == dec_loc {
                        let rv2 = b.rvalue(st2.rvalue);
                        if rv2.kind == ir::RV_BINARY && rv2.c == tt::TokenType::Minus as u8 {
                            let mut one_c: i64 = 0;
                            if operand_const_int(b, src, rv2.b, blk as u32, &mut one_c) && one_c == 1 {
                                let base_s = unwrap_local_in_block(b, rv2.a, blk as u32, 0);
                                if base_s != ir::IR_NONE && base_s != m_loc {
                                    sub_cand = base_s;
                                    mask_cand = m_loc;
                                }
                            }
                        }
                        break;
                    }
                }
                if sub_cand != ir::IR_NONE {
                    break;
                }
            }
            if sub_cand == ir::IR_NONE {
                continue;
            }
            let mut writes_sub = dst == sub_cand;
            if !writes_sub {
                for j in k + 1..bk.stmt_len {
                    let st3 = b.stmt(bk.stmt_start + j);
                    if st3.kind == ir::ST_ASSIGN {
                        let dp3 = b.place(st3.place);
                        if dp3.proj_len == 0 && dp3.base == sub_cand {
                            let rv3 = b.rvalue(st3.rvalue);
                            if rv3.kind == ir::RV_USE || rv3.kind == ir::RV_CAST {
                                let uloc = unwrap_local_in_block(b, rv3.a, blk as u32, 0);
                                if uloc == dst {
                                    writes_sub = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if writes_sub {
                *out_sub = sub_cand;
                *out_mask = trace_local_source_outside(b, mask_cand, members, 0);
                return true;
            }
        }
    }
    return false;
}

// Classify natural loop `lp` (constant-trip, linear range, logarithmic halving, bitmask/submask,
// or unknown) by inspecting Core IR range hints, header conditions, and induction-variable updates.
fn classify_loop(b: &ir::CoreBody, src: str, lp: &mut LoopInfo, preds_off: &Vector<u32>, preds: &Vector<u32>) {
    let nb = b.blocks_len();
    let header = lp.header;
    let written = compute_loop_written_basic(b, &lp.members);

    for ri in 0..b.ranges.len() {
        let rl = b.ranges.at(ri);
        if rl.head == header {
            lp.is_range = true;
            lp.ind_local = rl.ind;
            if rl.end_k != ir::IR_NONE {
                let c = b.constant(rl.end_k);
                if c.kind == ir::CK_INT {
                    let mut end_v: i64 = 0;
                    if c.int_value(src, &mut end_v) && end_v >= 0 && end_v <= 1000000 {
                        let mut start_v: i64 = 0;
                        let _ = find_const_init_before_loop(
                            b,
                            src,
                            header,
                            rl.ind,
                            &lp.members,
                            preds_off,
                            preds,
                            &mut start_v,
                        );
                        if end_v >= start_v {
                            let trips = (end_v - start_v) as u64;
                            lp.kind = LOOP_CONST;
                            lp.const_trips = if trips == 0 {
                                1u64
                            } else {
                                trips
                            };
                            return;
                        }
                    }
                }
            } else if rl.end_pl != ir::IR_NONE {
                let epl = b.place(rl.end_pl);
                if epl.proj_len == 0 {
                    lp.bound_local = trace_local_source_outside(b, epl.base, &lp.members, 0);
                    let mut c_trips: u64 = 0;
                    let p2 = local_is_pow2_shift(b, src, epl.base, header, &lp.members, &written, 0, &mut c_trips);
                    if p2 == 2 {
                        lp.kind = LOOP_EXP2;
                        lp.const_trips = 0;
                        return;
                    }
                    if p2 == 1 {
                        lp.kind = LOOP_CONST;
                        lp.const_trips = c_trips;
                        return;
                    }
                }
            }
            lp.kind = LOOP_LINEAR;
            lp.const_trips = 0;
            return;
        }
    }

    let mut sub_loc = ir::IR_NONE;
    let mut mask_loc = ir::IR_NONE;
    if detect_submask_loop(b, src, &lp.members, &written, &mut sub_loc, &mut mask_loc) {
        lp.kind = LOOP_SUBMASK;
        lp.const_trips = 0;
        lp.ind_local = sub_loc;
        lp.submask_of = mask_loc;
        return;
    }

    let mut cmp_locals = Vector::<ir::LocalId>::new();
    let mut has_const_bound = false;
    let mut bound_local: ir::LocalId = ir::IR_NONE;
    let mut bound_val: i64 = 0;
    let mut bound_op: u8 = 0;
    let mut exp2_ind: ir::LocalId = ir::IR_NONE;
    let mut exp2_bound: ir::LocalId = ir::IR_NONE;

    let hbk = b.block(header);
    for k in 0..hbk.stmt_len {
        let st = b.stmt(hbk.stmt_start + k);
        if st.kind != ir::ST_ASSIGN {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == ir::RV_BINARY && is_cmp_op(rv.c) {
            let opa = b.operand(rv.a);
            let opb = b.operand(rv.b);
            let mut la = ir::IR_NONE;
            let mut lb = ir::IR_NONE;
            if opa.kind != ir::OP_CONST {
                let pa = b.place(opa.data);
                if pa.proj_len == 0 {
                    la = pa.base;
                    cmp_locals.push(la);
                }
            }
            if opb.kind != ir::OP_CONST {
                let pb = b.place(opb.data);
                if pb.proj_len == 0 {
                    lb = pb.base;
                    cmp_locals.push(lb);
                }
            }
            let mut cv: i64 = 0;
            if la != ir::IR_NONE && operand_const_int(b, src, rv.b, header, &mut cv) {
                has_const_bound = true;
                bound_local = la;
                bound_val = cv;
                bound_op = rv.c;
            } else if lb != ir::IR_NONE && operand_const_int(b, src, rv.a, header, &mut cv) {
                has_const_bound = true;
                bound_local = lb;
                bound_val = cv;
                bound_op = if rv.c == tt::TokenType::LessThan as u8 {
                    tt::TokenType::GreaterThan as u8
                } else if rv.c == tt::TokenType::LessThanEqual as u8 {
                    tt::TokenType::GreaterThanEqual as u8
                } else if rv.c == tt::TokenType::GreaterThan as u8 {
                    tt::TokenType::LessThan as u8
                } else if rv.c == tt::TokenType::GreaterThanEqual as u8 {
                    tt::TokenType::LessThanEqual as u8
                } else {
                    rv.c
                };
            } else if la != ir::IR_NONE && lb != ir::IR_NONE {
                let mut c_trips: u64 = 0;
                if local_is_pow2_shift(b, src, lb, header, &lp.members, &written, 0, &mut c_trips) == 2 && written[la as usize] {
                    exp2_ind = la;
                    exp2_bound = lb;
                } else if local_is_pow2_shift(b, src, la, header, &lp.members, &written, 0, &mut c_trips) == 2 && written[lb as usize] {
                    exp2_ind = lb;
                    exp2_bound = la;
                } else if written[la as usize] && !written[lb as usize] {
                    lp.ind_local = la;
                    lp.bound_local = trace_local_source_outside(b, lb, &lp.members, 0);
                } else if written[lb as usize] && !written[la as usize] {
                    lp.ind_local = lb;
                    lp.bound_local = trace_local_source_outside(b, la, &lp.members, 0);
                }
            }
        }
    }

    let mut has_log_update = false;
    let mut has_midpoint = false;
    let mut has_const_step = false;
    let mut step_val: i64 = 0;
    let mut step_is_add = false;
    let mut step_is_sub = false;
    let mut bound_local_writes: u32 = 0;
    let mut exp2_ind_stepped = false;
    let mut scaled_tmps = Vector::<ir::LocalId>::new();
    let mut scaled_srcs = Vector::<ir::LocalId>::new();

    for blk in 0..nb {
        if !lp.members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 {
                continue;
            }
            let dst = dpl.base;
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_BINARY {
                let op = rv.c;
                let is_shift = op == tt::TokenType::RightShift as u8 || op == tt::TokenType::LeftShift as u8;
                let is_scale = op == tt::TokenType::Slash as u8 || op == tt::TokenType::Star as u8;
                if is_shift || is_scale {
                    let mut rhs_c: i64 = 0;
                    if operand_const_int(b, src, rv.b, blk as u32, &mut rhs_c) {
                        let valid_k = if is_shift {
                            rhs_c >= 1
                        } else {
                            rhs_c >= 2
                        };
                        if valid_k {
                            let opa = b.operand(rv.a);
                            let mut src_loc = ir::IR_NONE;
                            if opa.kind != ir::OP_CONST {
                                let pa = b.place(opa.data);
                                if pa.proj_len == 0 {
                                    src_loc = pa.base;
                                }
                            }
                            let mut src_in_cmp = false;
                            for ci in 0..cmp_locals.len() {
                                if cmp_locals[ci] == src_loc {
                                    src_in_cmp = true;
                                    break;
                                }
                            }
                            if src_in_cmp && dst == src_loc {
                                has_log_update = true;
                            } else if src_in_cmp && src_loc != ir::IR_NONE {
                                scaled_tmps.push(dst);
                                scaled_srcs.push(src_loc);
                            } else if (op == tt::TokenType::RightShift as u8 && rhs_c == 1 || op == tt::TokenType::Slash as u8 && rhs_c == 2) && cmp_locals.len() >= 2 {
                                has_midpoint = true;
                            }
                        }
                    }
                }
                if exp2_ind != ir::IR_NONE && (op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8) {
                    let opa = b.operand(rv.a);
                    let mut sc: i64 = 0;
                    if opa.kind != ir::OP_CONST && operand_const_int(b, src, rv.b, blk as u32, &mut sc) && sc > 0 {
                        let pa = b.place(opa.data);
                        if pa.proj_len == 0 && pa.base == exp2_ind {
                            exp2_ind_stepped = true;
                        }
                    }
                }
                if has_const_bound && (op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8) {
                    let opa = b.operand(rv.a);
                    let mut sc: i64 = 0;
                    if opa.kind != ir::OP_CONST && operand_const_int(b, src, rv.b, blk as u32, &mut sc) && sc > 0 {
                        let pa = b.place(opa.data);
                        if pa.proj_len == 0 && pa.base == bound_local {
                            has_const_step = true;
                            step_val = sc;
                            if op == tt::TokenType::Plus as u8 {
                                step_is_add = true;
                            } else {
                                step_is_sub = true;
                            }
                        }
                    }
                }
            } else if rv.kind == ir::RV_USE && scaled_tmps.len() != 0 {
                let uo = b.operand(rv.a);
                if uo.kind != ir::OP_CONST {
                    let up = b.place(uo.data);
                    if up.proj_len == 0 {
                        for ti in 0..scaled_tmps.len() {
                            if scaled_tmps[ti] == up.base && scaled_srcs[ti] == dst {
                                has_log_update = true;
                                break;
                            }
                        }
                    }
                }
            }
            if has_const_bound && dst == bound_local {
                bound_local_writes += 1;
            }
        }
    }

    if exp2_ind != ir::IR_NONE && exp2_ind_stepped && !has_log_update {
        lp.kind = LOOP_EXP2;
        lp.const_trips = 0;
        lp.ind_local = exp2_ind;
        lp.bound_local = exp2_bound;
        return;
    }

    if has_const_bound && has_const_step && !has_log_update && bound_local_writes <= 2 && step_val > 0 {
        let mut init_v: i64 = 0;
        if find_const_init_before_loop(b, src, header, bound_local, &lp.members, preds_off, preds, &mut init_v) {
            let mut span_v: i64 = -1;
            if step_is_add && !step_is_sub && bound_val >= init_v {
                span_v = bound_val - init_v;
                if bound_op == tt::TokenType::LessThanEqual as u8 {
                    span_v += 1;
                }
            } else if step_is_sub && !step_is_add && init_v >= bound_val {
                span_v = init_v - bound_val;
                if bound_op == tt::TokenType::GreaterThanEqual as u8 {
                    span_v += 1;
                }
            }
            if span_v >= 0 && span_v <= 1000000 {
                let trips = ((span_v + step_val - 1) / step_val) as u64;
                lp.kind = LOOP_CONST;
                lp.const_trips = if trips == 0 {
                    1u64
                } else {
                    trips
                };
                lp.ind_local = bound_local;
                return;
            }
        }
    }

    if has_log_update {
        lp.kind = LOOP_LOG;
        lp.const_trips = 0;
        return;
    }
    if has_midpoint && cmp_locals.len() >= 2 {
        let l0 = cmp_locals[0];
        let l1 = cmp_locals[1];
        if l0 != l1 {
            let mut w0 = false;
            let mut w1 = false;
            for blk in 0..nb {
                if !lp.members[blk] {
                    continue;
                }
                let bk = b.block(blk as u32);
                for k in 0..bk.stmt_len {
                    let st = b.stmt(bk.stmt_start + k);
                    if st.kind == ir::ST_ASSIGN {
                        let dpl = b.place(st.place);
                        if dpl.proj_len == 0 {
                            if dpl.base == l0 {
                                w0 = true;
                            }
                            if dpl.base == l1 {
                                w1 = true;
                            }
                        }
                    }
                }
            }
            if w0 && w1 {
                lp.kind = LOOP_LOG;
                lp.const_trips = 0;
                return;
            }
        }
    }

    lp.kind = LOOP_LINEAR;
    lp.const_trips = 0;
}

// Analyze Core IR body `b`: build CSR CFG, compute dominators and natural loops, classify each
// loop's trip count, mark panic-only cold blocks, and compute per-block symbolic cost polynomials.
pub(module) fn analyze_body(b: &ir::CoreBody, src: str, line_starts: &Vector<u32>, fn_line: u32, fixed_width_int: bool) BodyAnalysis {
    let nb = b.blocks_len();
    let mut succ_off = Vector::<u32>::with_capacity(nb + 1);
    let mut succs = Vector::<u32>::new();
    let mut tmp = Vector::<u32>::new();
    for u in 0..nb {
        succ_off.push(succs.len() as u32);
        collect_succs(b, u as u32, &mut tmp);
        for j in 0..tmp.len() {
            succs.push(tmp[j]);
        }
    }
    succ_off.push(succs.len() as u32);

    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    for u in 0..nb {
        for e in succ_off[u]..succ_off[u + 1] {
            let v = succs[e as usize] as usize;
            pred_cnt.set(v, pred_cnt[v] + 1);
        }
    }
    let mut preds_off = Vector::<u32>::with_capacity(nb + 1);
    let mut cur_p: u32 = 0;
    for v in 0..nb {
        preds_off.push(cur_p);
        cur_p += pred_cnt[v];
    }
    preds_off.push(cur_p);
    let mut preds = Vector::<u32>::new();
    preds.resize_default(cur_p as usize);
    let mut pred_pos = preds_off.clone();
    for u in 0..nb {
        for e in succ_off[u]..succ_off[u + 1] {
            let v = succs[e as usize] as usize;
            let pos = pred_pos[v];
            preds.set(pos as usize, u as u32);
            pred_pos.set(v, pos + 1);
        }
    }

    let mut cold = Vector::<bool>::new();
    cold.resize_default(nb);
    for ci in 0..b.contracts.len() {
        let cs = b.contracts.at(ci);
        let lo = cs.chain as usize;
        let hi = if cs.cont as usize <= nb {
            cs.cont as usize
        } else {
            nb
        };
        for k in lo..hi {
            cold.set(k, true);
        }
    }
    let mut can_ret = Vector::<bool>::new();
    can_ret.resize_default(nb);
    let mut rq = Vector::<u32>::new();
    for u in 0..nb {
        if b.block(u as u32).term.kind == ir::TM_RETURN {
            can_ret.set(u, true);
            rq.push(u as u32);
        }
    }
    let mut rhead: usize = 0;
    while rhead < rq.len() {
        let v = rq[rhead];
        rhead += 1;
        for pe in preds_off[v as usize]..preds_off[v as usize + 1] {
            let u = preds[pe as usize];
            if !can_ret[u as usize] {
                can_ret.set(u as usize, true);
                rq.push(u);
            }
        }
    }
    if nb > 0 && can_ret[0] {
        for u in 0..nb {
            if !can_ret[u] && b.block(u as u32).term.kind == ir::TM_UNREACHABLE {
                cold.set(u, true);
            }
        }
    }

    let mut vis = Vector::<bool>::new();
    vis.resize_default(nb);
    let mut post = Vector::<u32>::with_capacity(nb);
    if nb > 0 {
        rpo_dfs(0, &succ_off, &succs, &mut vis, &mut post);
    }
    let mut rpo = Vector::<u32>::with_capacity(post.len());
    let mut rpo_pos = Vector::<u32>::new();
    rpo_pos.resize_default(nb);
    for i in 0..nb {
        rpo_pos.set(i, ir::IR_NONE);
    }
    let mut pi = post.len();
    while pi > 0 {
        pi -= 1;
        let blk = post[pi];
        rpo_pos.set(blk as usize, rpo.len() as u32);
        rpo.push(blk);
    }

    let mut idom = Vector::<u32>::new();
    idom.resize_default(nb);
    for i in 0..nb {
        idom.set(i, ir::IR_NONE);
    }
    if nb > 0 && vis[0] {
        idom.set(0, 0);
        let max_passes = nb + 16;
        for _pass in 0..max_passes {
            let mut changed = false;
            for ri in 1..rpo.len() {
                let u = rpo[ri];
                let mut new_idom = ir::IR_NONE;
                for pe in preds_off[u as usize]..preds_off[u as usize + 1] {
                    let pblk = preds[pe as usize];
                    if idom[pblk as usize] != ir::IR_NONE {
                        if new_idom == ir::IR_NONE {
                            new_idom = pblk;
                        } else {
                            new_idom = dom_intersect(pblk, new_idom, &idom, &rpo_pos, nb + 4);
                        }
                    }
                }
                if new_idom != ir::IR_NONE && idom[u as usize] != new_idom {
                    idom.set(u as usize, new_idom);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut header_to_loop = Vector::<i64>::new();
    header_to_loop.resize_default(nb);
    for i in 0..nb {
        header_to_loop.set(i, -1);
    }
    let mut loops = Vector::<LoopInfo>::new();
    for u in 0..nb {
        if !vis[u] || cold[u] {
            continue;
        }
        for e in succ_off[u]..succ_off[u + 1] {
            let h = succs[e as usize];
            if !vis[h as usize] || cold[h as usize] {
                continue;
            }
            if dominates(h, u as u32, &idom, nb) {
                let mut li = header_to_loop[h as usize];
                if li < 0 {
                    li = loops.len() as i64;
                    header_to_loop.set(h as usize, li);
                    let mut mem = Vector::<bool>::new();
                    mem.resize_default(nb);
                    mem.set(h as usize, true);
                    loops.push(
                        LoopInfo {
                            header: h,
                            kind: LOOP_LINEAR,
                            const_trips: 0,
                            ind_local: ir::IR_NONE,
                            bound_local: ir::IR_NONE,
                            submask_of: ir::IR_NONE,
                            is_range: false,
                            members: mem,
                        },
                    );
                }
                let lp = loops.index_mut(li as usize);
                if !lp.members[u] {
                    lp.members.set(u, true);
                    let mut wl = Vector::<u32>::new();
                    wl.push(u as u32);
                    let mut wh: usize = 0;
                    while wh < wl.len() {
                        let cur = wl[wh];
                        wh += 1;
                        for pe in preds_off[cur as usize]..preds_off[cur as usize + 1] {
                            let pr = preds[pe as usize];
                            if vis[pr as usize] && !lp.members[pr as usize] {
                                lp.members.set(pr as usize, true);
                                wl.push(pr);
                            }
                        }
                    }
                }
            }
        }
    }

    for li in 0..loops.len() {
        if fixed_width_int {
            let lp = loops.index_mut(li);
            lp.kind = LOOP_CONST;
            lp.const_trips = 4;
        } else {
            classify_loop(b, src, loops.index_mut(li), &preds_off, &preds);
        }
    }

    let mut blk_ops = Vector::<u64>::with_capacity(nb);
    let mut blk_depth = Vector::<u32>::with_capacity(nb);
    let mut blk_mult = Vector::<Poly>::with_capacity(nb);
    let mut blk_line = Vector::<u32>::with_capacity(nb);
    let mut max_depth: u32 = 0;
    let mut self_poly = Poly::zero();

    let mut paired_loop = Vector::<bool>::new();
    paired_loop.resize_default(loops.len());

    for u in 0..nb {
        let bk = b.block(u as u32);
        let mut ops: u64 = 0;
        let mut first_line: u32 = 0;
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if first_line == 0 && st.span.end > st.span.start {
                first_line = span_line(line_starts, src.len(), st.span);
            }
            if st.kind == ir::ST_ASSIGN {
                ops += 1;
            }
        }
        if first_line == 0 && bk.term.span.end > bk.term.span.start {
            first_line = span_line(line_starts, src.len(), bk.term.span);
        }
        if first_line == 0 {
            first_line = fn_line;
        }
        if bk.term.kind == ir::TM_SWITCH || bk.term.kind == ir::TM_CALL || bk.term.kind == ir::TM_DROP || bk.term.kind == ir::TM_ASSERT || bk.term.kind == ir::TM_RETURN {
            ops += 1;
        } else if ops == 0 {
            ops = 1;
        }
        blk_ops.push(ops);
        blk_line.push(first_line);

        for li in 0..loops.len() {
            paired_loop.set(li, false);
        }
        let mut depth: u32 = 0;
        let mut mult = Poly::constant(1);
        for li in 0..loops.len() {
            let lp_sub = loops.at(li);
            if lp_sub.kind != LOOP_SUBMASK || !lp_sub.members[u] || paired_loop[li] {
                continue;
            }
            for lj in 0..loops.len() {
                if lj == li || paired_loop[lj] {
                    continue;
                }
                let lp_exp = loops.at(lj);
                if lp_exp.kind == LOOP_EXP2 && lp_exp.members[u] && lp_exp.ind_local != ir::IR_NONE && lp_sub.submask_of == lp_exp.ind_local {
                    paired_loop.set(li, true);
                    paired_loop.set(lj, true);
                    depth += 2;
                    let f3 = Poly::exp_n(3);
                    mult = mult.mul(&f3);
                    break;
                }
            }
        }
        for li in 0..loops.len() {
            let lp = loops.at(li);
            if lp.members[u] && !paired_loop[li] {
                depth += 1;
                let factor = loop_factor_poly(lp);
                mult = mult.mul(&factor);
            }
        }
        if depth > max_depth {
            max_depth = depth;
        }
        blk_depth.push(depth);
        if vis[u] && !cold[u] {
            let contrib = mult.scale(ops);
            self_poly = self_poly.add(&contrib);
        }
        blk_mult.push(mult);
    }

    if self_poly.terms.len() == 0 {
        self_poly = Poly::constant(1);
    }

    return BodyAnalysis {
        nb: nb,
        blk_ops: blk_ops,
        blk_depth: blk_depth,
        blk_mult: blk_mult,
        blk_line: blk_line,
        cold: cold,
        preds_off: preds_off,
        preds: preds,
        loops: loops,
        max_depth: max_depth,
        self_poly: self_poly,
    };
}

pub(module) const fn call_arg_is_halved(b: &ir::CoreBody, src: str, blk: u32) bool {
    let bk = b.block(blk);
    let t = bk.term;
    if t.kind != ir::TM_CALL || t.args_len == 0 {
        return false;
    }
    for ai in 0..t.args_len {
        let op_id = b.oper_arg(t.args_start as usize + ai as usize);
        if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
            continue;
        }
        let op = b.operand(op_id);
        if op.kind == ir::OP_CONST {
            continue;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            continue;
        }
        let arg_loc = pl.base;
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len == 0 && dpl.base == arg_loc {
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_BINARY {
                        let is_shr = rv.c == tt::TokenType::RightShift as u8;
                        let is_div = rv.c == tt::TokenType::Slash as u8;
                        if is_shr || is_div {
                            let mut c: i64 = 0;
                            if operand_const_int(b, src, rv.b, blk, &mut c) && (is_shr && c >= 1 || is_div && c >= 2) {
                                return true;
                            }
                        }
                    }
                    break;
                }
            }
        }
    }
    for k in 0..bk.stmt_len {
        let st = b.stmt(bk.stmt_start + k);
        if st.kind != ir::ST_ASSIGN {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == ir::RV_BINARY {
            let is_shr = rv.c == tt::TokenType::RightShift as u8;
            let is_div = rv.c == tt::TokenType::Slash as u8;
            if is_shr || is_div {
                let mut c: i64 = 0;
                if operand_const_int(b, src, rv.b, blk, &mut c) && (is_shr && c >= 1 || is_div && c >= 2) {
                    return true;
                }
            }
        }
    }
    return false;
}

pub(module) fn find_init_local_before_loop(
    b: &ir::CoreBody,
    header: u32,
    target_loc: ir::LocalId,
    members: &Vector<bool>,
    preds_off: &Vector<u32>,
    preds: &Vector<u32>,
) ir::LocalId {
    if target_loc == ir::IR_NONE {
        return ir::IR_NONE;
    }
    let p0 = preds_off[header as usize];
    let p1 = preds_off[header as usize + 1];
    for pe in p0..p1 {
        let pblk = preds[pe as usize];
        if members[pblk as usize] {
            continue;
        }
        let bk = b.block(pblk);
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len == 0 && dpl.base == target_loc {
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let inner = unwrap_local_in_block(b, rv.a, pblk, 0);
                        if inner != ir::IR_NONE {
                            return trace_local_source_outside(b, inner, members, 0);
                        }
                    }
                    break;
                }
            }
        }
    }
    return ir::IR_NONE;
}

pub(module) fn trace_call_arg_pattern(
    b: &ir::CoreBody,
    src: str,
    op_id: ir::OperandId,
    blk: u32,
    out_base: &mut ir::LocalId,
    out_delta: &mut i64,
    out_bitor: &mut bool,
) {
    *out_base = ir::IR_NONE;
    *out_delta = 0;
    *out_bitor = false;
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return;
    }
    let pl = b.place(op.data);
    if pl.proj_len != 0 {
        return;
    }
    let mut cur = pl.base;
    let bk = b.block(blk);
    for _step in 0..4 {
        let mut found = false;
        let mut k = bk.stmt_len;
        while k > 0 {
            k -= 1;
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 || dpl.base != cur {
                continue;
            }
            found = true;
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                let nxt = unwrap_local_in_block(b, rv.a, blk, 0);
                if nxt != ir::IR_NONE && nxt != cur {
                    cur = nxt;
                    break;
                }
                *out_base = cur;
                return;
            }
            if rv.kind == ir::RV_BINARY {
                if rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8 {
                    let mut c: i64 = 0;
                    if operand_const_int(b, src, rv.b, blk, &mut c) && c > 0 {
                        let base = unwrap_local_in_block(b, rv.a, blk, 0);
                        *out_base = base;
                        *out_delta = if rv.c == tt::TokenType::Plus as u8 {
                            c
                        } else {
                            -c
                        };
                        return;
                    }
                    if rv.c == tt::TokenType::Plus as u8 && operand_const_int(b, src, rv.a, blk, &mut c) && c > 0 {
                        let base = unwrap_local_in_block(b, rv.b, blk, 0);
                        *out_base = base;
                        *out_delta = c;
                        return;
                    }
                } else if rv.c == tt::TokenType::Pipe as u8 {
                    let la = unwrap_local_in_block(b, rv.a, blk, 0);
                    let lb = unwrap_local_in_block(b, rv.b, blk, 0);
                    *out_bitor = true;
                    *out_base = if la >= 1 && la <= b.args {
                        la
                    } else if lb >= 1 && lb <= b.args {
                        lb
                    } else {
                        la
                    };
                    return;
                }
            }
            *out_base = cur;
            return;
        }
        if !found {
            break;
        }
    }
    *out_base = cur;
}

fn param_has_const_upper_guard(p: &loader::Package, b: &ir::CoreBody, src: str, param_loc: ir::LocalId) u64 {
    if param_loc < 1 || param_loc > b.args {
        return 0;
    }
    let pnm = local_name_text(b, src, param_loc);
    let is_fuel_nm = pnm.len() != 0 && is_depth_fuel_name(&pnm);
    let nb = b.blocks_len();
    for blk in 0..nb {
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_BINARY {
                continue;
            }
            let is_ord = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8 || rv.c == tt::TokenType::LessThan as u8 || rv.c == tt::TokenType::LessThanEqual as u8;
            if !is_ord {
                continue;
            }
            let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
            let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
            let other = if la == param_loc {
                rv.b
            } else if lb == param_loc {
                rv.a
            } else {
                ir::IR_NONE
            };
            if other == ir::IR_NONE {
                continue;
            }
            let mut c: i64 = 0;
            if operand_const_int(b, src, other, blk as u32, &mut c) && c >= 1 && c <= 64 {
                return c as u64;
            }
            if operand_is_const_item(p, b, other, blk as u32) {
                return 8;
            }
            if is_fuel_nm {
                let oloc = unwrap_local_in_block(b, other, blk as u32, 0);
                if oloc != ir::IR_NONE {
                    let onm = local_name_text(b, src, oloc);
                    let os = onm.as_str();
                    if os == "max_depth" || os == "max_d" || os == "limit" || os == "cap" {
                        return 8;
                    }
                }
            }
        }
    }
    return 0;
}

const fn is_depth_fuel_name(nm: str) bool {
    return nm == "depth" || nm == "d" || nm == "rem_depth" || nm == "max_depth" || nm == "fuel" || nm == "budget" || nm == "limit" || nm == "hops" || nm == "steps_left" || nm == "rem";
}

fn param_is_depth_fuel(b: &ir::CoreBody, src: str, param_loc: ir::LocalId) bool {
    if b.args < 3 || param_loc < 1 || param_loc > b.args {
        return false;
    }
    let nm = local_name_text(b, src, param_loc);
    if nm.len() == 0 || !is_depth_fuel_name(&nm) {
        return false;
    }
    let nb = b.blocks_len();
    for blk in 0..nb {
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_BINARY {
                continue;
            }
            let is_zero_cmp = rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::LessThan as u8 || rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
            if !is_zero_cmp {
                continue;
            }
            let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
            let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
            let mut c: i64 = 0;
            if la == param_loc && operand_const_int(b, src, rv.b, blk as u32, &mut c) && c >= 0 && c <= 1 {
                return true;
            }
            if lb == param_loc && operand_const_int(b, src, rv.a, blk as u32, &mut c) && c >= 0 && c <= 1 {
                return true;
            }
        }
    }
    return false;
}

pub(module) fn call_arg_stepped_kind(p: &loader::Package, b: &ir::CoreBody, src: str, ba: &BodyAnalysis, blk: u32) u8 {
    let t = b.block(blk).term;
    if t.kind != ir::TM_CALL || t.args_len == 0 {
        return 0;
    }
    let mut saw_capped = false;
    let mut saw_unbounded = false;
    for ai in 0..t.args_len {
        let op_id = b.oper_arg(t.args_start as usize + ai as usize);
        let mut base = ir::IR_NONE;
        let mut delta: i64 = 0;
        let mut is_bitor = false;
        trace_call_arg_pattern(b, src, op_id, blk, &mut base, &mut delta, &mut is_bitor);
        if delta == 0 && base != ir::IR_NONE && (base < 1 || base > b.args) {
            let ps = ba.preds_off[blk as usize];
            let pe = ba.preds_off[blk as usize + 1];
            if pe == ps + 1 {
                let pblk = ba.preds[ps as usize];
                let pk = b.block(pblk);
                let mut k = pk.stmt_len;
                while k > 0 {
                    k -= 1;
                    let st = b.stmt(pk.stmt_start + k);
                    if st.kind == ir::ST_ASSIGN {
                        let dpl = b.place(st.place);
                        if dpl.proj_len == 0 && dpl.base == base {
                            let rv = b.rvalue(st.rvalue);
                            if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8) {
                                let mut c: i64 = 0;
                                if operand_const_int(b, src, rv.b, pblk, &mut c) && c > 0 {
                                    let la = unwrap_local_in_block(b, rv.a, pblk, 0);
                                    if la >= 1 && la <= b.args {
                                        base = la;
                                        delta = if rv.c == tt::TokenType::Plus as u8 {
                                            c
                                        } else {
                                            -c
                                        };
                                    }
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
        if delta != 0 && base >= 1 && base <= b.args {
            if delta > 0 && param_has_const_upper_guard(p, b, src, base) > 0 || delta < 0 && param_is_depth_fuel(
                b,
                src,
                base,
            ) {
                saw_capped = true;
            } else {
                saw_unbounded = true;
            }
        }
    }
    return if saw_capped {
        1u8
    } else if saw_unbounded {
        2u8
    } else {
        0u8
    };
}

pub(module) fn max_acyclic_path_rec_calls(b: &ir::CoreBody, ba: &BodyAnalysis, is_rec_blk: &Vector<bool>) u32 {
    let nb = ba.nb;
    if nb == 0 {
        return 0;
    }
    let mut is_hdr = Vector::<bool>::new();
    is_hdr.resize_default(nb);
    for li in 0..ba.loops.len() {
        let h = ba.loops.at(li).header as usize;
        if h < nb {
            is_hdr.set(h, true);
        }
    }
    let mut dp = Vector::<u32>::new();
    dp.resize_default(nb);
    for blk in 0..nb {
        if is_rec_blk[blk] {
            dp.set(blk, 1);
        }
    }
    let mut succs = Vector::<u32>::with_capacity(8);
    let max_iter = if nb < 64 {
        nb
    } else {
        64usize
    };
    for _it in 0..max_iter {
        let mut changed = false;
        let mut blk = nb;
        while blk > 0 {
            blk -= 1;
            if ba.cold[blk] {
                continue;
            }
            succs.truncate(0);
            collect_succs(b, blk as u32, &mut succs);
            let mut best_s: u32 = 0;
            for si in 0..succs.len() {
                let s = succs[si] as usize;
                if s >= nb || ba.cold[s] || s == blk {
                    continue;
                }
                let mut back = false;
                if is_hdr[s] {
                    for li in 0..ba.loops.len() {
                        let lp = ba.loops.at(li);
                        if lp.header as usize == s && lp.members[blk] {
                            back = true;
                            break;
                        }
                    }
                }
                if !back && dp[s] > best_s {
                    best_s = dp[s];
                }
            }
            let nv = best_s + if is_rec_blk[blk] {
                1u32
            } else {
                0u32
            };
            let capped = if nv > 16 {
                16u32
            } else {
                nv
            };
            if capped > dp[blk] {
                dp.set(blk, capped);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    return dp[0];
}

pub(module) fn classify_rec_in_loop(p: &loader::Package, b: &ir::CoreBody, src: str, ba: &BodyAnalysis, call_blk: u32) (
    u8,
    u8,
    bool
) {
    let mut const_prod: u64 = 1;
    let mut has_const_loop = false;
    let mut has_non_const = false;
    let mut lin_idx: i64 = -1;

    for li in 0..ba.loops.len() {
        let lp = ba.loops.at(li);
        if !lp.members[call_blk as usize] {
            continue;
        }
        if lp.kind == LOOP_CONST {
            has_const_loop = true;
            const_prod = const_prod.saturating_mul(lp.const_trips);
            if const_prod > 256 {
                const_prod = 256;
            }
        } else {
            has_non_const = true;
            if lp.kind == LOOP_LINEAR {
                lin_idx = li as i64;
            }
        }
    }

    if !has_non_const && has_const_loop {
        let sk = call_arg_stepped_kind(p, b, src, ba, call_blk);
        if const_prod >= 2 && sk == 2 {
            let kb = if const_prod > 16 {
                16u8
            } else {
                const_prod as u8
            };
            return (REC_IN_LOOP_CONST, kb, false);
        }
        if sk == 1 {
            return (REC_BOUNDED, 0, false);
        }
        return (REC_TREE, 0, false);
    }

    if lin_idx < 0 {
        return (REC_TREE, 0, false);
    }

    let lp = ba.loops.at(lin_idx as usize);
    let t = b.block(call_blk).term;
    if t.kind != ir::TM_CALL || t.args_len == 0 {
        return (REC_TREE, 0, false);
    }

    let ind_init_param = find_init_local_before_loop(b, lp.header, lp.ind_local, &lp.members, &ba.preds_off, &ba.preds);
    let bound_param = lp.bound_local;

    let mut bound_passed_unchanged = false;
    let mut other_param_stepped = false;

    for ai in 0..t.args_len {
        let param_loc = (ai + 1) as ir::LocalId;
        let op_id = b.oper_arg(t.args_start as usize + ai as usize);
        let mut base = ir::IR_NONE;
        let mut delta: i64 = 0;
        let mut is_bitor = false;
        trace_call_arg_pattern(b, src, op_id, call_blk, &mut base, &mut delta, &mut is_bitor);
        if base != ir::IR_NONE && (base < 1 || base > b.args) && base != lp.ind_local {
            base = trace_local_source_outside(b, base, &lp.members, 0);
        }

        if is_bitor && base == param_loc && lp.bound_local != ir::IR_NONE {
            return (REC_FACTORIAL, 0, true);
        }
        if ind_init_param >= 1 && ind_init_param <= b.args && param_loc == ind_init_param && delta > 0 && (base == ind_init_param || base == lp.ind_local) {
            return (REC_FACTORIAL, 0, false);
        }
        if bound_param >= 1 && bound_param <= b.args && param_loc == bound_param && delta < 0 && base == bound_param {
            return (REC_FACTORIAL, 0, false);
        }
        if bound_param >= 1 && bound_param <= b.args && param_loc == bound_param && delta == 0 && base == bound_param {
            bound_passed_unchanged = true;
        }
        if param_loc != bound_param && delta != 0 && base == param_loc {
            other_param_stepped = true;
        }
    }

    if bound_passed_unchanged && other_param_stepped {
        let mut has_mut_before = false;
        let mut has_mut_after = false;
        for blk in 0..ba.nb {
            if !lp.members[blk] || ba.cold[blk] {
                continue;
            }
            let bk = b.block(blk as u32);
            let mut has_idx_write = false;
            for k in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + k);
                if st.kind == ir::ST_ASSIGN {
                    let dpl = b.place(st.place);
                    for pj in 0..dpl.proj_len {
                        let pk = b.proj(dpl.proj_start + pj).kind;
                        if pk == ir::PJ_INDEX_OP || pk == ir::PJ_DEREF {
                            has_idx_write = true;
                            break;
                        }
                    }
                }
                if has_idx_write {
                    break;
                }
            }
            if has_idx_write {
                if blk as u32 <= call_blk {
                    has_mut_before = true;
                }
                if blk as u32 > call_blk {
                    has_mut_after = true;
                }
            }
        }
        if has_mut_before && has_mut_after {
            return (REC_FACTORIAL, 0, false);
        }
        return (REC_SUPER_EXP, 0, false);
    }

    return (REC_TREE, 0, false);
}

pub(module) fn poly_div_n(p: &Poly) Poly {
    if p.terms.len() == 0 {
        return Poly::constant(1);
    }
    let mut out = Vector::<Term>::with_capacity(p.terms.len());
    for i in 0..p.terms.len() {
        let mut t = p.terms[i];
        if t.deg > 0 {
            t.deg -= 1;
        }
        out.push(t);
    }
    let mut res = Poly { terms: out };
    res.normalize();
    return res;
}

pub(module) const fn rec_in_loop_rank(rk: u8, b: u8) u32 {
    if rk == REC_SUPER_EXP {
        return 4000;
    }
    if rk == REC_FACTORIAL {
        return 3000;
    }
    if rk == REC_IN_LOOP_CONST {
        return 2000 + b as u32;
    }
    if rk == REC_TREE {
        return 1000;
    }
    return 0;
}

// Tarjan SCC traversal workspace over the call graph for detecting direct and mutual recursion.
struct TarjanState {
    index: u32,
    dfn: Vector<u32>,
    low: Vector<u32>,
    on_stack: Vector<bool>,
    stack: Vector<usize>,
    comp: Vector<u32>,
    sccs: Vector<Vector<usize>>,
}

fn tarjan_visit(u: usize, fns: &Vector<FnRecord>, edges: &Vector<CallEdge>, st: &mut TarjanState) {
    st.index += 1;
    st.dfn.set(u, st.index);
    st.low.set(u, st.index);
    st.stack.push(u);
    st.on_stack.set(u, true);

    let oe = &fns.at(u).out_edges;
    for i in 0..oe.len() {
        let v = edges.at(oe[i]).callee;
        if st.dfn[v] == 0 {
            tarjan_visit(v, fns, edges, st);
            if st.low[v] < st.low[u] {
                st.low.set(u, st.low[v]);
            }
        } else if st.on_stack[v] {
            if st.dfn[v] < st.low[u] {
                st.low.set(u, st.dfn[v]);
            }
        }
    }

    if st.low[u] == st.dfn[u] {
        let cid = st.sccs.len() as u32;
        let mut grp = Vector::<usize>::new();
        while st.stack.len() != 0 {
            let w = st.stack.pop().unwrap();
            st.on_stack.set(w, false);
            st.comp.set(w, cid);
            grp.push(w);
            if w == u {
                break;
            }
        }
        st.sccs.push(grp);
    }
}

pub(module) fn compute_sccs(fns: &Vector<FnRecord>, edges: &Vector<CallEdge>) (Vector<u32>, Vector<Vector<usize>>) {
    let n = fns.len();
    let mut st = TarjanState {
        index: 0,
        dfn: Vector::<u32>::new(),
        low: Vector::<u32>::new(),
        on_stack: Vector::<bool>::new(),
        stack: Vector::<usize>::new(),
        comp: Vector::<u32>::new(),
        sccs: Vector::<Vector<usize>>::new(),
    };
    st.dfn.resize_default(n);
    st.low.resize_default(n);
    st.on_stack.resize_default(n);
    st.comp.resize_default(n);
    for u in 0..n {
        if st.dfn[u] == 0 {
            tarjan_visit(u, fns, edges, &mut st);
        }
    }
    let comp = replace(&mut st.comp, Vector::<u32>::new());
    let sccs = replace(&mut st.sccs, Vector::<Vector<usize>>::new());
    return (comp, sccs);
}

pub(module) fn local_name_text(b: &ir::CoreBody, src: str, loc: ir::LocalId) String {
    if loc as usize >= b.locals_len() {
        return String::new();
    }
    let ld = b.local(loc);
    if ld.name_len == 0 {
        return String::new();
    }
    let sp = ld.name();
    if sp.end > sp.start && sp.end as usize <= src.len() {
        return String::from_str(src.slice(sp.start as usize, sp.end as usize));
    }
    return String::new();
}

pub(module) fn compute_loop_written_basic(b: &ir::CoreBody, members: &Vector<bool>) Vector<bool> {
    let mut written = Vector::<bool>::new();
    written.resize_default(b.locals_len());
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                written.set(dpl.base as usize, true);
                let rv = b.rvalue(st.rvalue);
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 {
                    let rpl = b.place(rv.a);
                    written.set(rpl.base as usize, true);
                }
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE {
                    written.set(b.place(dp).base as usize, true);
                }
            }
        } else if t.kind == ir::TM_DROP && t.a != ir::IR_NONE {
            written.set(b.place(t.a).base as usize, true);
        }
    }
    return written;
}

pub(module) fn loop_factor_poly(lp: &LoopInfo) Poly {
    if lp.kind == LOOP_CONST {
        return Poly::constant(lp.const_trips);
    }
    if lp.kind == LOOP_LOG {
        return Poly::log_n();
    }
    if lp.kind == LOOP_EXP2 || lp.kind == LOOP_SUBMASK {
        return Poly::exp_n(2);
    }
    return Poly::var_n();
}

pub(module) const fn visible_fn(f: &FnRecord, include_std: bool) bool {
    if !include_std && (f.pkg_kind == PKG_STD || f.pkg_kind == PKG_FFI) {
        return false;
    }
    return true;
}
