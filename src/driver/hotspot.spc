// `super-c hotspot`: static complexity analysis (Big-O + full symbolic expression) linked with
// native runtime block-count profiling (`-fblock-counts` / `SC_BLOCK_PROFILE`).
//
// Walks the lowered Core IR (`irl::Keep`) to build per-function CFGs, dominators, natural loop
// nests, loop bound classifications (constant, logarithmic, linear), interprocedural call graph,
// Tarjan SCCs, and Master-Theorem recursion multipliers, then propagates both self and inclusive
// complexity bottom-up across the call graph. When a runtime block profile is supplied or captured
// live, links exact block execution counts, instruction-weighted self/inclusive runtime share,
// observed loop trip counts, hottest source lines, and caller/callee hotspot chains.
import ast::ast as ast;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import ir::lower as irl;
import lir::ir as lir_ir;
import emit::mangle as mangle;
import module::loader as loader;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psy;
import utils::errors as diag;

const PKG_PROJECT: u8 = 0;
const PKG_VENDOR: u8 = 1;
const PKG_STD: u8 = 2;
const PKG_FFI: u8 = 3;

const REC_NONE: u8 = 0;
const REC_TAIL: u8 = 1;
const REC_LINEAR: u8 = 2;
const REC_LOG: u8 = 3;
const REC_DIV_CONQ: u8 = 4;
const REC_BRANCH: u8 = 5;
const REC_MUTUAL: u8 = 6;
const REC_TREE: u8 = 7;
const REC_IN_LOOP_CONST: u8 = 8;
const REC_FACTORIAL: u8 = 9;
const REC_SUPER_EXP: u8 = 10;
const REC_BOUNDED: u8 = 11;

const LOOP_LINEAR: u8 = 0;
const LOOP_CONST: u8 = 1;
const LOOP_LOG: u8 = 2;
const LOOP_EXP2: u8 = 3;
const LOOP_SUBMASK: u8 = 4;

const MAX_COEF: u64 = 1000000000000;
const MAX_DEG: u8 = 16;
const MAX_LOG: u8 = 8;
const MAX_EXP_BASE: u16 = 256;
const MAX_FACT_DEG: u8 = 4;
const MAX_NN_DEG: u8 = 4;
const MAX_POLY_TERMS: usize = 8;

// ============================================================================
// Symbolic complexity polynomial:
//   sum of coef * (n^n)^nn_deg * (n!)^fact_deg * exp_base^n * n^deg * log(n)^log_deg
// ============================================================================

@derive(Copy)
pub(package) struct Term {
    pub(package) coef: u64,
    pub(package) nn_deg: u8, // (n^n)^nn_deg
    pub(package) fact_deg: u8, // (n!)^fact_deg
    pub(package) exp_base: u16, // 0 = non-exponential, >= 2 = exp_base^n (canonical)
    pub(package) deg: u8,
    pub(package) log_deg: u8,
}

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

const fn clamp_u8(v: u32, hi: u8) u8 {
    return if v > hi as u32 {
        hi
    } else {
        v as u8
    };
}

// Strict total order on (nn_deg, fact_deg, exp_base, deg, log_deg): >0 if a dominates b, 0 iff same key.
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

const fn term_same_key(a: Term, b: Term) bool {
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

    fn normalize(self: &mut Self) {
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

    // O(|self| + |other|) linear merge of two already-normalized polynomials (capped at MAX_POLY_TERMS).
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

    // Interprocedural multiplication (`site_mult * callee.incl_poly` or `scc_base * rec_factor`):
    // prevents runaway transitive compounding across unrelated call layers (e.g. `n^13 * 256^n`):
    // - Never multiplies two super-polynomial factors across a call boundary (keeps the dominant one).
    // - Caps newly compounded polynomial degree at `max(4, max(a.deg, b.deg))` while preserving
    //   any genuine single-function degree > 4.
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
                    // Keep the asymptotically dominant super-polynomial factor instead of squaring 2^n -> 4^n -> 256^n.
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

    // Comparable asymptotic rank (top 32 bits = order, low 32 bits = leading coef):
    // nn_deg (4b) > fact_deg (4b) > exp_base (9b) > deg (7b) > log_deg (8b) > coef (32b).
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

// ============================================================================
// Analysis Data Structures
// ============================================================================

struct LoopInfo {
    header: u32,
    kind: u8, // LOOP_*
    const_trips: u64,
    ind_local: ir::LocalId,
    bound_local: ir::LocalId,
    submask_of: ir::LocalId,
    is_range: bool,
    members: Vector<bool>, // indexed by block id
}

struct BodyAnalysis {
    nb: usize,
    blk_ops: Vector<u64>,
    blk_depth: Vector<u32>,
    blk_mult: Vector<Poly>,
    blk_line: Vector<u32>,
    cold: Vector<bool>,
    preds_off: Vector<u32>,
    preds: Vector<u32>,
    loops: Vector<LoopInfo>,
    max_depth: u32,
    self_poly: Poly,
}

struct CallEdge {
    caller: usize,
    callee: usize,
    block: u32,
    line: u32,
    loop_depth: u32,
    site_mult: Poly,
    runtime_calls: u64,
    is_tail_jump: bool,
}

struct FnRecord {
    kept_idx: usize,
    name: String,
    symbol: String,
    bare_symbol: String,
    file: String,
    line: u32,
    pkg_name: String,
    pkg_kind: u8,
    nb: usize,
    max_loop_depth: u32,
    recursion: u8,
    rec_branch_factor: u8,
    rec_has_bitmask: bool,
    is_pure: bool,
    is_const_fn: bool,
    is_iface_default: bool,
    allocs_in_loops: u32,
    indirect_in_loops: u32,
    self_poly: Poly,
    incl_poly: Poly,
    // Post-optimization LIR summary (when opt >= 1)
    post_opt_seen: bool,
    post_opt_insts: u32,
    post_opt_loop_depth: u32,
    // Per-block data kept for runtime linking
    blk_ops: Vector<u64>,
    blk_line: Vector<u32>,
    preds_off: Vector<u32>,
    preds: Vector<u32>,
    loop_headers: Vector<u32>,
    loop_members: Vector<Vector<bool>>,
    // Runtime metrics (0 when static-only or never executed)
    rt_matched: bool,
    rt_exact_blocks: bool,
    rt_calls: u64,
    rt_blocks: u64,
    rt_self_ops: u64,
    rt_incl_ops: u64,
    rt_hottest_line: u32,
    rt_hottest_execs: u64,
    rt_hot_pc_off: u64,
    rt_obs_max_trips: u64,
    rt_block_counts: Vector<u64>,
    // Graph links (indices into `edges`)
    out_edges: Vector<usize>,
    in_edges: Vector<usize>,
}

struct AlertRecord {
    kind: str<'static>,
    file: String,
    line: u32,
    detail: String,
    runtime_calls: u64,
    severity_rank: u64,
}

struct RewriteSuggestion {
    kind: str<'static>,
    reduction: str<'static>, // "order" or "coefficient"
    confidence: str<'static>, // "exact" or "advisory"
    fn_idx: usize,
    file: String,
    line: u32,
    col: u32,
    span_len: u32,
    loop_line: u32,
    callee_symbol: String,
    before_big_o: String,
    after_big_o: String,
    before_full: String,
    after_full: String,
    runtime_execs: u64,
    summary: String,
    rewrite: String,
    src_line: String,
    loop_src_line: String,
    primary_label: String,
    loop_label: String,
    diff_lines: Vector<String>,
    rank_score: u64,
}

fn clone_suggestion(sg: &RewriteSuggestion) RewriteSuggestion {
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

pub(package) struct HotspotOpts {
    pub(package) static_only: bool,
    pub(package) include_std: bool,
    pub(package) include_cold: bool,
    pub(package) json: bool,
    pub(package) suggest_only: bool,
    pub(package) verbose: bool,
    pub(package) sort_by: u8, // SORT_SELF, SORT_INCL, SORT_CALLS
    pub(package) top: usize, // 0 = all
    pub(package) top_explicit: bool,
    pub(package) profile_source: str<'static>, // "live", "file", "none"
    pub(package) profile_name: String,
    pub(package) opt_level: i32,
    pub(package) child_exit_code: i32,
}

struct BinSym {
    addr: u64,
    name: String,
}

pub(package) struct BinSymTable {
    syms: Vector<BinSym>,
}

extend BinSymTable {
    pub(package) fn empty() BinSymTable {
        return BinSymTable { syms: Vector::<BinSym>::new() };
    }

    const fn resolve(self: &Self, vm_addr: u64) Option<(str, u64)> {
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
        // Sanity cap (4 MiB max single function) so distant shared-library PCs never alias the last text symbol.
        if off >= 4194304 {
            return None;
        }
        return Some((s.name.as_str(), off));
    }
}

struct ExtSample {
    name: String,
    self_samples: u64,
    incl_samples: u64,
}

pub(package) struct HotspotReport {
    fns: Vector<FnRecord>,
    edges: Vector<CallEdge>,
    alerts: Vector<AlertRecord>,
    suggestions: Vector<RewriteSuggestion>,
    ranked: Vector<usize>,
    has_runtime: bool,
    is_sample: bool,
    sample_hz: u64,
    total_samples: u64,
    ext_samples: Vector<ExtSample>,
    post_opt: bool,
    opt_level: i32,
    total_rt_ops: u64,
    total_rt_blocks: u64,
    matched_profile_entries: usize,
    total_profile_entries: usize,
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

// ============================================================================
// Helpers: package info, naming, spans, JSON escaping
// ============================================================================

const fn pkg_info(p: &loader::Package, pkg: u16) (String, u8) {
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

const fn rec_kind_name(k: u8) str<'static> {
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

const fn span_line(line_starts: &Vector<u32>, src_len: usize, sp: tok::Span) u32 {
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

// Verbatim text of 1-based line `line_no` (without trailing CR/LF).
fn source_line_text(line_starts: &Vector<u32>, src: str, line_no: u32) String {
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

// Leading whitespace prefix (spaces/tabs) of `line`.
const fn line_leading_ws(line: str) str {
    let mut i: usize = 0;
    while i < line.len() && (line.byte_at(i) == b' ' || line.byte_at(i) == b'\t') {
        i += 1;
    }
    return line.slice(0, i);
}

// 1-based `(col, len)` of `sp` clipped to 1-based `line_no`; falls back to the trimmed content
// span of `line_no` when `sp` is empty or lies on another line.
const fn span_col_and_len(line_starts: &Vector<u32>, src: str, line_no: u32, sp: tok::Span) (u32, u32) {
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

// Replace `[col-1 .. col-1+span_len)` inside `src_line` with `repl`.
fn replace_span_in_line(src_line: str, col: u32, span_len: u32, repl: str) String {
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

// Extract the upper-bound expression from a simple `for <var> in 0..<expr> {` loop header line.
// Returns empty string when the loop does not start at `0..` or the bound is not a clean single expression.
fn extract_range_bound_from_line(line: str) String {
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
    // Reject expressions with `..` or `&&` / `||` / comments.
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

fn fn_display_name(p: &loader::Package, mg: &mut mangle::Mangler, m: ast::ModuleId, node: ast::NodeId, line: u32) String {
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

fn def_callee_short_name(p: &loader::Package, d: ast::DefId) String {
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

const fn is_alloc_or_grow_name(name: str) bool {
    return name == "alloc" || name == "realloc" || name == "malloc" || name == "calloc" || name == "allocate" || name == "dealloc" || name == "push" || name == "push_str" || name == "push_string" || name == "reserve" || name == "reserve_exact" || name == "resize" || name == "clone" || name == "format" || name == "from_str" || name == "insert" || name == "extend" || name == "with_capacity";
}

fn push_json_escaped(out: &mut String, s: str) {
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

fn format_pct_tenths(num: u64, den: u64) String {
    if den == 0 {
        return String::from_str("0.0");
    }
    let tenths = num.saturating_mul(1000) / den;
    let whole = tenths / 10;
    let frac = tenths % 10;
    return format("{}.{}", whole, frac);
}

fn push_padded_right(out: &mut String, s: str, width: usize) {
    out.push_str(s);
    if s.len() < width {
        for _i in 0..width - s.len() {
            out.push_byte(b' ');
        }
    }
}

fn push_padded_left(out: &mut String, s: str, width: usize) {
    if s.len() < width {
        for _i in 0..width - s.len() {
            out.push_byte(b' ');
        }
    }
    out.push_str(s);
}

// ============================================================================
// Per-Body CFG, Dominators, Natural Loops & Loop Bound Classification
// ============================================================================

fn collect_succs(b: &ir::CoreBody, u: u32, out: &mut Vector<u32>) {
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
    // Iterative DFS so deeply nested CFGs never risk stack overflow.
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

// Extract an integer constant value from operand `op_id` if possible, chasing simple local copies
// within block `blk` (or entry constants).
const fn operand_const_int(b: &ir::CoreBody, src: str, op_id: ir::OperandId, blk: u32, out: &mut i64) bool {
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
        // Scan statements in `blk` backwards for direct assignment `loc = const`.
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

// True when `d` is an immutable compile-time `const` declaration (not `static mut` or `extern`).
const fn def_is_immutable_const(p: &loader::Package, d: ast::DefId) bool {
    if d.node == ast::NODE_NONE || d.module as usize >= p.modules.len() {
        return false;
    }
    let dn = p.module_ast_const(d.module).at_const(d.node);
    return dn.kind == ast::NodeKind::NODE_CONST && !dn.as_const_def().is_static_mut && !dn.as_const_def().is_extern;
}

// True when `op_id` is a named `const` item (`ir::CK_ITEM` or immutable `const` `ir::LS_STATIC_REF`),
// chasing simple local copies in `blk`.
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

// Find a constant initial assignment to `local` in predecessor blocks outside `members`.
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
        // Walk backwards along a short chain of single-predecessor setup blocks (at most 4).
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
                            }
                        }
                        break;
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

// Unwrap `RV_USE` / `RV_CAST` copies within a single block to find the underlying local.
fn unwrap_local_in_block(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32, depth: u32) ir::LocalId {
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

// Trace a local assigned outside `members` through simple `RV_USE` / `RV_CAST` copies.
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

// True when `loc` has a constant upper-bound guard (`loc > K`, `loc >= K`, `K < loc`, `K <= loc`,
// `loc < K`, or `loc <= K` with `1 <= K <= 16`) in a block outside `members`, bounding `1 << loc`
// to a compile-time constant (e.g. `if cl > 8 { return 0; } for r in 0..1u64 << cl`).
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

// Detect whether `loc` is defined as `c << var` (returns 2 for LOOP_EXP2) or `c << K` (returns 1
// with `*out_const = c << K`), searching `header` and blocks outside `members`.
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
                    // Shift amount is a non-constant variable: require it to be loop-invariant.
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

// Detect `sub = (sub - 1) & mask` submask enumeration inside `members`.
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
            // Check both operand orders: `(sub - 1) & mask` and `mask & (sub - 1)`.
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
                // Check if `dec_loc` was computed as `s - 1` earlier in `blk`.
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
            // Confirm `dst` is `sub_cand` or written back to `sub_cand` in `blk`.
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

// Classify one natural loop as constant-bounded, logarithmic, linear, exponential (1 << n), or submask.
fn classify_loop(b: &ir::CoreBody, src: str, lp: &mut LoopInfo, preds_off: &Vector<u32>, preds: &Vector<u32>) {
    let nb = b.blocks_len();
    let header = lp.header;
    let written = compute_loop_written_basic(b, &lp.members);

    // 1. Check `CoreBody.ranges`: `for i in start..end` always steps by +1.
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

    // 1b. Check submask iteration (`sub = (sub - 1) & mask`) before generic while classification.
    let mut sub_loc = ir::IR_NONE;
    let mut mask_loc = ir::IR_NONE;
    if detect_submask_loop(b, src, &lp.members, &written, &mut sub_loc, &mut mask_loc) {
        lp.kind = LOOP_SUBMASK;
        lp.const_trips = 0;
        lp.ind_local = sub_loc;
        lp.submask_of = mask_loc;
        return;
    }

    // Collect locals compared in loop header's exit condition (and any constant or 1 << n bound).
    let mut cmp_locals = Vector::<ir::LocalId>::new();
    let mut has_const_bound = false;
    let mut bound_local: ir::LocalId = ir::IR_NONE;
    let mut bound_val: i64 = 0;
    let mut bound_op: u8 = 0;
    let mut exp2_ind: ir::LocalId = ir::IR_NONE;
    let mut exp2_bound: ir::LocalId = ir::IR_NONE;

    // Inspect header for exit comparison.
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
                bound_op = rv.c;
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

    // 2. Scan loop body for halving/doubling updates (O(log n)) and constant additive step updates.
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
                // Detect halving / doubling: `x = x >> k`, `x = x / k`, `x = x << k`, `x = x * k` (k >= 1/2).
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
                                // Record temp `dst = src_loc <op> k`; confirm only if written back to `src_loc`.
                                scaled_tmps.push(dst);
                                scaled_srcs.push(src_loc);
                            } else if (op == tt::TokenType::RightShift as u8 && rhs_c == 1 || op == tt::TokenType::Slash as u8 && rhs_c == 2) && cmp_locals.len() >= 2 {
                                has_midpoint = true;
                            }
                        }
                    }
                }
                // Detect additive step on `exp2_ind`: `mask += c`.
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
                // Detect constant step on `bound_local`: `i = i + c` or `i = i - c` (possibly via temp).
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

    // Exponential `while mask < (1 << n)` loop check.
    if exp2_ind != ir::IR_NONE && exp2_ind_stepped && !has_log_update {
        lp.kind = LOOP_EXP2;
        lp.const_trips = 0;
        lp.ind_local = exp2_ind;
        lp.bound_local = exp2_bound;
        return;
    }

    // Constant-bounded `while` loop check (requires constant bound, constant init, single monotonic step).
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
    // Binary search confirmation: midpoint computation + both compared locals updated inside loop.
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

fn analyze_body(b: &ir::CoreBody, src: str, line_starts: &Vector<u32>, fn_line: u32, fixed_width_int: bool) BodyAnalysis {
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

    // Build reverse edges (predecessors) CSR.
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

    // Mark cold blocks: contract-check chains and blocks that cannot reach any normal return
    // (pure panic / unreachable paths).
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
    // Backward reachability from `TM_RETURN` blocks: blocks with no path to return (e.g. panic arms)
    // are cold unless the entire function never returns (`@noreturn` / infinite loop).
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

    // Reachability + RPO from block 0.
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

    // Cooper-Harvey-Kennedy iterative dominators.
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

    // Natural loops: group back-edges `u -> h` where `h` dominates `u` by header `h`.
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
                // Backwards DFS from latch `u` to header `h` to collect natural loop body.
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

    // Classify each natural loop. Fixed-width integer operations in `std/int.spc` (`UInt<BITS>`,
    // `Int<BITS>`) loop over compile-time limb counts (`BITS / 64`), which are O(1).
    for li in 0..loops.len() {
        if fixed_width_int {
            let lp = loops.index_mut(li);
            lp.kind = LOOP_CONST;
            lp.const_trips = 4;
        } else {
            classify_loop(b, src, loops.index_mut(li), &preds_off, &preds);
        }
    }

    // Compute per-block depth, symbolic multiplier, static op count, and source line.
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
        // Pair `LOOP_SUBMASK` nested inside matching `LOOP_EXP2` -> exact O(3^n) combined factor.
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

// Check if a recursive call in block `blk` passes an argument computed by halving (`>> k` / `/ k`).
const fn call_arg_is_halved(b: &ir::CoreBody, src: str, blk: u32) bool {
    let bk = b.block(blk);
    let t = bk.term;
    if t.kind != ir::TM_CALL || t.args_len == 0 {
        return false;
    }
    // Check locals defined in `blk` (or direct operand definitions) via `>> k` or `/ k` (k >= 1/2).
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
        // Scan statements in `blk` (and block 0 if small) for `arg_loc = ... >> k` or `... / k`.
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
    // Fallback: check if the body computes a midpoint `(lo + hi) >> 1` or `/ 2` in `blk` (e.g.
    // `quicksort`/`mergesort` passing `mid` or `mid + 1` to recursive calls).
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

// Find a local (typically a function parameter) copied into `target_loc` immediately before loop `header`.
fn find_init_local_before_loop(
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

// Trace a call argument in `blk` to `(base_loc, additive_delta, is_bitwise_or)`.
fn trace_call_arg_pattern(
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

// True when `param_loc` has a constant upper-bound guard (`depth > K` / `depth >= K`, `1 <= K <= 64`)
// True when `param_loc` has a constant/named-const upper guard (`depth > K`, `depth >= K`,
// `depth < K`, `depth <= K`, or `depth >= max_depth` for a depth/fuel parameter) anywhere in `b`,
// capping upward-counting recursion (`depth + 1`) to O(1) levels. Returns `K` (or 8 for named const) or 0.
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

// True when `param_loc` is a bounded fuel/depth counter on a multi-argument structural walker
// (`b.args >= 3`, named `depth`/`d`/`fuel`/..., and guarded by `param == 0` or `param <= 0`).
// Never matches 1-2 arg math recurrences like `fib(n)` or `choose(n, k)`.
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

// Classify whether a recursive call at `blk` passes an unbounded stepped scalar parameter
// (`2`: genuine unbounded scalar step like `fib(n-1)`, `1`: constant-capped depth/fuel parameter
// like `depth + 1` with `depth > 8` or `depth - 1` on a structural walker, `0`: none).
fn call_arg_stepped_kind(p: &loader::Package, b: &ir::CoreBody, src: str, ba: &BodyAnalysis, blk: u32) u8 {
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
        // Check a unique immediate predecessor block (e.g. `let m = n - 1; ...; f(m)`).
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

// Compute the maximum number of recursive calls to `scc_id` along any single acyclic CFG path
// in `b` (skipping loop back-edges). Mutually exclusive `switch`/`if` arms take max(), while
// sequential calls (`fib(n-1) + fib(n-2)`) sum().
fn max_acyclic_path_rec_calls(b: &ir::CoreBody, ba: &BodyAnalysis, is_rec_blk: &Vector<bool>) u32 {
    let nb = ba.nb;
    if nb == 0 {
        return 0;
    }
    // Build a loop-backedge filter: an edge `u -> v` is a back-edge if `v` is header of a loop containing `u`.
    let mut is_hdr = Vector::<bool>::new();
    is_hdr.resize_default(nb);
    for li in 0..ba.loops.len() {
        let h = ba.loops.at(li).header as usize;
        if h < nb {
            is_hdr.set(h, true);
        }
    }
    // Iterative longest-path DP bounded by `nb` iterations (DAG after removing back-edges).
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
                // Skip loop back-edges `blk -> s` where `s` is header of a loop containing `blk`.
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

// Classify a recursive self-call inside one or more loops:
// returns `(rec_kind, branch_base, has_bitmask)`:
// - `REC_IN_LOOP_CONST` (O(K^n)) when enclosed only by constant-bounded loops with product K >= 2 AND a stepped scalar arg
// - `REC_FACTORIAL` (O(n!)) for shrinking-start/end range loops or visited-bitmask recursion
// - `REC_SUPER_EXP` (O(n^n)) for non-shrinking `0..n` loops with a separate decrementing/incrementing depth param
// - `REC_TREE` (O(n)) fallback for general recursion inside a loop (e.g. tree/AST/directory traversal)
fn classify_rec_in_loop(p: &loader::Package, b: &ir::CoreBody, src: str, ba: &BodyAnalysis, call_blk: u32) (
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

        // Factorial pattern 3: visited bitmask (`mask | (1 << i)` passed into the same `mask` param).
        if is_bitor && base == param_loc && lp.bound_local != ir::IR_NONE {
            return (REC_FACTORIAL, 0, true);
        }
        // Factorial pattern 1: shrinking start (`for i in start..n { rec(start + 1, n); }` or `i + 1`).
        if ind_init_param >= 1 && ind_init_param <= b.args && param_loc == ind_init_param && delta > 0 && (base == ind_init_param || base == lp.ind_local) {
            return (REC_FACTORIAL, 0, false);
        }
        // Factorial pattern 2: shrinking end (`for i in 0..rem { rec(rem - 1); }`).
        if bound_param >= 1 && bound_param <= b.args && param_loc == bound_param && delta < 0 && base == bound_param {
            return (REC_FACTORIAL, 0, false);
        }
        // Track super-exponential components: bound param `n` passed unchanged, other param stepped.
        if bound_param >= 1 && bound_param <= b.args && param_loc == bound_param && delta == 0 && base == bound_param {
            bound_passed_unchanged = true;
        }
        if param_loc != bound_param && delta != 0 && base == param_loc {
            other_param_stepped = true;
        }
    }

    if bound_passed_unchanged && other_param_stepped {
        // Check if loop body marks/unmarks a visited array around the call (backtracking -> O(n!)).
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

// Divide a polynomial by one factor of `n` (for recurrences `T(n) = n * T(n-1) + O(n)` where the
// loop driving the recursion already contributed one `n` factor to `self_poly`).
fn poly_div_n(p: &Poly) Poly {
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

const fn rec_in_loop_rank(rk: u8, b: u8) u32 {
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

// ============================================================================
// Tarjan SCC on Call Graph (outputs SCCs in reverse topological order: callees first)
// ============================================================================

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

fn compute_sccs(fns: &Vector<FnRecord>, edges: &Vector<CallEdge>) (Vector<u32>, Vector<Vector<usize>>) {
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

// ============================================================================
// Runtime Profile (`SC_BLOCK_PROFILE`) Parsing & Linking
// ============================================================================

struct ProfileEntry {
    name: String,
    counts: Vector<u64>,
}

fn parse_block_profile(text: str) Vector<ProfileEntry> {
    let mut out = Vector::<ProfileEntry>::new();
    let mut name_idx = Map::<String, usize>::new();
    let mut at: usize = 0;
    while at < text.len() {
        let rest = text.slice(at, text.len());
        let nl = rest.find_byte(b'\n');
        let line = if nl < 0 {
            rest
        } else {
            rest.slice(0, nl as usize)
        };
        at += line.len() + 1;
        // Strip optional trailing '\r'.
        let trimmed = if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line.slice(0, line.len() - 1)
        } else {
            line
        };
        let tab = trimmed.find_byte(b'\t');
        if tab <= 0 {
            continue;
        }
        let nm = trimmed.slice(0, tab as usize);
        let f = trimmed.slice(tab as usize + 1, trimmed.len());
        let mut cs = Vector::<u64>::new();
        let mut v: u64 = 0;
        let mut digits = false;
        let mut ok = f.len() != 0;
        for k in 0..f.len() {
            let ch = f.byte_at(k);
            if ch >= b'0' && ch <= b'9' {
                v = v.saturating_mul(10).saturating_add(ch - b'0');
                digits = true;
            } else if ch == b' ' && digits {
                cs.push(v);
                v = 0;
                digits = false;
            } else {
                ok = false;
            }
        }
        if !ok || !digits {
            continue;
        }
        cs.push(v);
        let key = String::from_str(nm);
        switch name_idx.get(&key) {
            Some(idx) => {
                let pe = out.index_mut(*idx);
                if pe.counts.len() == cs.len() {
                    for k in 0..cs.len() {
                        pe.counts.set(k, pe.counts[k].saturating_add(cs[k]));
                    }
                } else {
                    // Sum total into block 0 if block counts differ across appended runs.
                    let mut tot: u64 = 0;
                    for k in 0..cs.len() {
                        tot = tot.saturating_add(cs[k]);
                    }
                    if pe.counts.len() != 0 {
                        pe.counts.set(0, pe.counts[0].saturating_add(tot));
                    }
                }
            },
            None => {
                let idx = out.len();
                name_idx.insert(key.clone(), idx);
                out.push(ProfileEntry { name: key, counts: cs });
            },
        }
    }
    return out;
}

const fn rd_u16_le(b: str, off: usize) u16 {
    if off + 2 > b.len() {
        return 0;
    }
    return b.byte_at(off) as u16 | b.byte_at(off + 1) as u16 << 8;
}

const fn rd_u32_le(b: str, off: usize) u32 {
    if off + 4 > b.len() {
        return 0;
    }
    return b.byte_at(off) as u32 | b.byte_at(off + 1) as u32 << 8 | b.byte_at(off + 2) as u32 << 16 | b.byte_at(off + 3) as u32 << 24;
}

const fn rd_u64_le(b: str, off: usize) u64 {
    if off + 8 > b.len() {
        return 0;
    }
    let lo = rd_u32_le(b, off) as u64;
    let hi = rd_u32_le(b, off + 4) as u64;
    return lo | hi << 32;
}

const fn rd_cstr_at(b: str, off: usize, limit: usize) str {
    let end_lim = if limit > b.len() {
        b.len()
    } else {
        limit
    };
    if off >= end_lim {
        return "";
    }
    let mut i = off;
    while i < end_lim && b.byte_at(i) != 0 {
        i += 1;
    }
    return b.slice(off, i);
}

const fn parse_hex_u64(s: str) u64 {
    let mut start: usize = 0;
    if s.len() >= 2 && s.byte_at(0) == b'0' && (s.byte_at(1) == b'x' || s.byte_at(1) == b'X') {
        start = 2;
    }
    let mut v: u64 = 0;
    for i in start..s.len() {
        let c = s.byte_at(i);
        let d: u64 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if c >= b'a' && c <= b'f' {
            c - b'a' + 10
        } else if c >= b'A' && c <= b'F' {
            c - b'A' + 10
        } else {
            break;
        };
        v = v << 4 | d;
    }
    return v;
}

fn format_hex_u64(mut v: u64) String {
    if v == 0 {
        return String::from_str("0");
    }
    let digits = "0123456789abcdef";
    let mut buf: [u8; 16] = [0; 16];
    let mut n: usize = 0;
    while v != 0 && n < 16 {
        buf[n] = digits.byte_at((v & 15) as usize);
        v = v >> 4;
        n += 1;
    }
    let mut out = String::with_capacity(n);
    while n > 0 {
        n -= 1;
        out.push_byte(buf[n]);
    }
    return out;
}

fn sym_order_less(addrs: &Vector<u64>, names: &Vector<String>, a: usize, b: usize) bool {
    let aa = addrs[a];
    let ba = addrs[b];
    if aa != ba {
        return aa < ba;
    }
    let an = names.at(a).as_str();
    let bn = names.at(b).as_str();
    // Prefer longer (more specific) symbol names at identical addresses.
    if an.len() != bn.len() {
        return an.len() > bn.len();
    }
    return an.cmp(&bn) < 0;
}

fn heapsort_sym_indices(order: &mut Vector<usize>, addrs: &Vector<u64>, names: &Vector<String>) {
    let n = order.len();
    if n <= 1 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        let mut root = start;
        loop {
            let left = root * 2 + 1;
            if left >= n {
                break;
            }
            let mut big = left;
            let right = left + 1;
            if right < n && sym_order_less(addrs, names, order[big], order[right]) {
                big = right;
            }
            if sym_order_less(addrs, names, order[root], order[big]) {
                let tmp = order[root];
                order.set(root, order[big]);
                order.set(big, tmp);
                root = big;
            } else {
                break;
            }
        }
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        let tmp = order[0];
        order.set(0, order[end]);
        order.set(end, tmp);
        let mut root: usize = 0;
        loop {
            let left = root * 2 + 1;
            if left >= end {
                break;
            }
            let mut big = left;
            let right = left + 1;
            if right < end && sym_order_less(addrs, names, order[big], order[right]) {
                big = right;
            }
            if sym_order_less(addrs, names, order[root], order[big]) {
                let t2 = order[root];
                order.set(root, order[big]);
                order.set(big, t2);
                root = big;
            } else {
                break;
            }
        }
    }
}

/// Load defined executable-section symbols from an unstripped Mach-O 64, ELF 64, or PE/COFF binary.
pub(package) fn load_binary_symbols(bin_path: str) BinSymTable {
    if bin_path.len() == 0 {
        return BinSymTable::empty();
    }
    let data = switch loader::read_file(bin_path) {
        Some(d) => d,
        None => {
            return BinSymTable::empty();
        },
    };
    let b = data.as_str();
    if b.len() < 64 {
        return BinSymTable::empty();
    }
    let mut addrs = Vector::<u64>::new();
    let mut names = Vector::<String>::new();

    let magic = rd_u32_le(b, 0);
    if magic == 0xfeedfacfu32 {
        // Mach-O 64-bit little-endian.
        let ncmds = rd_u32_le(b, 16) as usize;
        let mut off: usize = 32;
        let mut symoff: usize = 0;
        let mut nsyms: usize = 0;
        let mut stroff: usize = 0;
        let mut strsize: usize = 0;
        let mut text_sect = Vector::<bool>::new();
        text_sect.push(false); // 1-based section index 0 = NO_SECT
        for _ci in 0..ncmds {
            if off + 8 > b.len() {
                break;
            }
            let cmd = rd_u32_le(b, off);
            let cmdsize = rd_u32_le(b, off + 4) as usize;
            if cmdsize < 8 || off + cmdsize > b.len() {
                break;
            }
            if cmd == 0x19 && cmdsize >= 72 {
                // LC_SEGMENT_64
                let segname = rd_cstr_at(b, off + 8, off + 24);
                let is_text = segname == "__TEXT";
                let nsects = rd_u32_le(b, off + 64) as usize;
                for _si in 0..nsects {
                    text_sect.push(is_text);
                }
            } else if cmd == 0x02 && cmdsize >= 24 {
                // LC_SYMTAB
                symoff = rd_u32_le(b, off + 8) as usize;
                nsyms = rd_u32_le(b, off + 12) as usize;
                stroff = rd_u32_le(b, off + 16) as usize;
                strsize = rd_u32_le(b, off + 20) as usize;
            }
            off += cmdsize;
        }
        if symoff != 0 && nsyms != 0 && stroff != 0 && stroff + strsize <= b.len() {
            let str_end = stroff + strsize;
            for i in 0..nsyms {
                let eo = symoff + i * 16;
                if eo + 16 > b.len() {
                    break;
                }
                let n_strx = rd_u32_le(b, eo) as usize;
                let n_type = b.byte_at(eo + 4);
                let n_sect = b.byte_at(eo + 5) as usize;
                let n_val = rd_u64_le(b, eo + 8);
                // Non-STAB (`(n_type & 0xE0) == 0`) defined section symbol (`(n_type & 0x0E) == 0x0E`).
                if (n_type & 0xE0) != 0 || (n_type & 0x0E) != 0x0E || n_sect == 0 || n_val == 0 {
                    continue;
                }
                if n_sect >= text_sect.len() || !text_sect[n_sect] {
                    continue;
                }
                let raw = rd_cstr_at(b, stroff + n_strx, str_end);
                if raw.len() == 0 || raw == "__mh_execute_header" || raw == "_mh_execute_header" {
                    continue;
                }
                // Mach-O C symbols carry a leading `_`.
                let clean = if raw.byte_at(0) == b'_' && raw.len() > 1 {
                    raw.slice(1, raw.len())
                } else {
                    raw
                };
                addrs.push(n_val);
                names.push(String::from_str(clean));
            }
        }
    } else if b.byte_at(0) == 0x7f && b.byte_at(1) == b'E' && b.byte_at(2) == b'L' && b.byte_at(3) == b'F' && b.byte_at(
        4,
    ) == 2 {
        // ELF 64-bit little-endian.
        let shoff = rd_u64_le(b, 40) as usize;
        let shent = rd_u16_le(b, 58) as usize;
        let shnum = rd_u16_le(b, 60) as usize;
        if shoff != 0 && shent >= 64 && shnum != 0 && shoff + shent * shnum <= b.len() {
            let mut exec_sect = Vector::<bool>::with_capacity(shnum);
            let mut sym_sh: usize = 0;
            for si in 0..shnum {
                let h = shoff + si * shent;
                let sh_type = rd_u32_le(b, h + 4);
                let sh_flags = rd_u64_le(b, h + 8);
                exec_sect.push((sh_flags & 4) != 0); // SHF_EXECINSTR
                if sh_type == 2 {
                    // SHT_SYMTAB
                    sym_sh = h;
                }
            }
            if sym_sh != 0 {
                let so = rd_u64_le(b, sym_sh + 24) as usize;
                let ssz = rd_u64_le(b, sym_sh + 32) as usize;
                let str_idx = rd_u32_le(b, sym_sh + 40) as usize;
                if str_idx < shnum && so + ssz <= b.len() {
                    let str_h = shoff + str_idx * shent;
                    let stro = rd_u64_le(b, str_h + 24) as usize;
                    let strsz = rd_u64_le(b, str_h + 32) as usize;
                    let str_end = if stro + strsz <= b.len() {
                        stro + strsz
                    } else {
                        b.len()
                    };
                    let nsyms = ssz / 24;
                    for i in 0..nsyms {
                        let eo = so + i * 24;
                        let st_name = rd_u32_le(b, eo) as usize;
                        let st_info = b.byte_at(eo + 4);
                        let st_shndx = rd_u16_le(b, eo + 6) as usize;
                        let st_val = rd_u64_le(b, eo + 8);
                        let st_type = st_info & 0x0f;
                        if st_shndx == 0 || st_shndx >= exec_sect.len() || !exec_sect[st_shndx] || st_val == 0 {
                            continue;
                        }
                        if st_type != 2 && st_type != 0 {
                            continue;
                        }
                        let nm = rd_cstr_at(b, stro + st_name, str_end);
                        if nm.len() == 0 {
                            continue;
                        }
                        addrs.push(st_val);
                        names.push(String::from_str(nm));
                    }
                }
            }
        }
    } else if b.byte_at(0) == b'M' && b.byte_at(1) == b'Z' {
        // PE / COFF symbol table (when unstripped). `std::rt::sampler::image_slide()` returns the
        // runtime image base (`GetModuleHandleA(null)`), so `pc - slide` is an RVA relative to 0.
        let pe = rd_u32_le(b, 0x3c) as usize;
        if pe + 24 <= b.len() && b.byte_at(pe) == b'P' && b.byte_at(pe + 1) == b'E' && b.byte_at(pe + 2) == 0 && b.byte_at(
            pe + 3,
        ) == 0 {
            let nsec = rd_u16_le(b, pe + 6) as usize;
            let sym_off = rd_u32_le(b, pe + 12) as usize;
            let nsyms = rd_u32_le(b, pe + 16) as usize;
            let opt_sz = rd_u16_le(b, pe + 20) as usize;
            let opt_off = pe + 24;
            let sec_off = opt_off + opt_sz;
            if sym_off != 0 && nsyms != 0 && sec_off + nsec * 40 <= b.len() {
                let mut sec_rva = Vector::<u64>::with_capacity(nsec + 1);
                let mut sec_exec = Vector::<bool>::with_capacity(nsec + 1);
                sec_rva.push(0);
                sec_exec.push(false);
                for si in 0..nsec {
                    let sh = sec_off + si * 40;
                    sec_rva.push(rd_u32_le(b, sh + 12));
                    let ch = rd_u32_le(b, sh + 36);
                    sec_exec.push((ch & 0x20000000u32) != 0); // IMAGE_SCN_MEM_EXECUTE
                }
                let str_off = sym_off + nsyms * 18;
                let mut i: usize = 0;
                while i < nsyms {
                    let eo = sym_off + i * 18;
                    if eo + 18 > b.len() {
                        break;
                    }
                    let val = rd_u32_le(b, eo + 8) as u64;
                    let sec_num = rd_u16_le(b, eo + 12) as i16;
                    let sclass = b.byte_at(eo + 16);
                    let aux = b.byte_at(eo + 17) as usize;
                    // Keep only external (2) and static (3) defined executable symbols, skipping
                    // section/debug markers (`.text`, `.bf`, `.ef`, `.L...`).
                    if (sclass == 2 || sclass == 3) && sec_num > 0 && sec_num as usize < sec_exec.len() && sec_exec[sec_num as usize] {
                        let z = rd_u32_le(b, eo);
                        let nm = if z == 0 {
                            let so = rd_u32_le(b, eo + 4) as usize;
                            rd_cstr_at(b, str_off + so, b.len())
                        } else {
                            rd_cstr_at(b, eo, eo + 8)
                        };
                        if nm.len() != 0 && nm.byte_at(0) != b'.' {
                            addrs.push(sec_rva[sec_num as usize] + val);
                            names.push(String::from_str(nm));
                        }
                    }
                    i += 1 + aux;
                }
            }
        }
    }

    let n = addrs.len();
    if n == 0 {
        return BinSymTable::empty();
    }
    let mut order = Vector::<usize>::with_capacity(n);
    for i in 0..n {
        order.push(i);
    }
    heapsort_sym_indices(&mut order, &addrs, &names);
    let mut syms = Vector::<BinSym>::with_capacity(n);
    for i in 0..n {
        let idx = order[i];
        let a = addrs[idx];
        if syms.len() != 0 && syms.at(syms.len() - 1).addr == a {
            continue;
        }
        syms.push(BinSym { addr: a, name: names.at(idx).clone() });
    }
    return BinSymTable { syms: syms };
}

fn strip_first_mod_prefix(s: str) str {
    let cut = s.find("__");
    if cut > 0 && cut as usize + 2 < s.len() {
        return s.slice(cut as usize + 2, s.len());
    }
    return s;
}

// Fast O(segments) lookup of a runtime symbol name (from block-counts, binary symtab, or `dladdr`)
// into `fns` via exact, `main` alias, stripped module prefix, and monomorphized base-name maps.
fn resolve_fn_index(
    raw_name: str,
    exact_map: &Map<String, usize>,
    bare_map: &Map<String, usize>,
    bare_dup: &Set<String>,
) i64 {
    let pnm0 = if raw_name.len() > 1 && raw_name.byte_at(0) == b'_' && !raw_name.starts_with("__sc_") && !raw_name.starts_with(
        "__std",
    ) {
        raw_name.slice(1, raw_name.len())
    } else {
        raw_name
    };
    // Strip LIR optimizer specialization/clone suffixes (`.cp1`, `.cold`, `.v2`, etc.).
    let dot = pnm0.find(".");
    let pnm = if dot > 0 {
        pnm0.slice(0, dot as usize)
    } else {
        pnm0
    };
    let key = String::from_str(pnm);
    // 1. Exact mangled symbol match.
    switch exact_map.get(&key) {
        Some(idx) => {
            return (*idx) as i64;
        },
        None => {},
    }
    // 2. Entry `main` alias (`__sc_user_main`, `__sc_main`, or `main`).
    if pnm == "main" || pnm == "__sc_user_main" || pnm == "__sc_main" {
        let mk = String::from_str("main");
        switch exact_map.get(&mk) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {},
        }
    }
    // 3. Stripped leading module prefix match (`mod__fn` <-> `fn`).
    let stripped = strip_first_mod_prefix(pnm);
    if stripped.len() != pnm.len() {
        let sk = String::from_str(stripped);
        switch exact_map.get(&sk) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {
                if !bare_dup.contains(&sk) {
                    switch bare_map.get(&sk) {
                        Some(idx) => {
                            return (*idx) as i64;
                        },
                        None => {},
                    }
                }
            },
        }
    }
    // 4. Monomorphized generic instance match: strip trailing `__<type_args>` segments in O(segments).
    let mut end = pnm.len();
    while end > 2 {
        let mut found_sep: i64 = -1;
        let mut pos = end - 2;
        loop {
            if pnm.byte_at(pos) == b'_' && pnm.byte_at(pos + 1) == b'_' {
                found_sep = pos as i64;
                break;
            }
            if pos == 0 {
                break;
            }
            pos -= 1;
        }
        if found_sep <= 0 {
            break;
        }
        end = found_sep as usize;
        let cand = String::from_str(pnm.slice(0, end));
        switch exact_map.get(&cand) {
            Some(idx) => {
                return (*idx) as i64;
            },
            None => {},
        }
        let cstrip = strip_first_mod_prefix(&cand);
        if cstrip.len() != cand.len() {
            let ck = String::from_str(cstrip);
            switch exact_map.get(&ck) {
                Some(idx) => {
                    return (*idx) as i64;
                },
                None => {
                    if !bare_dup.contains(&ck) {
                        switch bare_map.get(&ck) {
                            Some(idx) => {
                                return (*idx) as i64;
                            },
                            None => {},
                        }
                    }
                },
            }
        }
    }
    return -1;
}

// Parse and apply an `SC_SAMPLE_PROFILE 1` file (from `std::rt::sampler`) using `bin_syms` + `SYM` fallbacks.
// Returns `(hz, total_samples, matched_unique_fns, total_stacks, ext_samples)`.
fn apply_sample_profile(
    fns: &mut Vector<FnRecord>,
    edges: &mut Vector<CallEdge>,
    profile_text: str,
    bin_syms: &BinSymTable,
) (u64, u64, usize, usize, Vector<ExtSample>) {
    let mut exact_map = Map::<String, usize>::new();
    let mut bare_map = Map::<String, usize>::new();
    let mut bare_dup = Set::<String>::new();
    for i in 0..fns.len() {
        let f = fns.at(i);
        if f.symbol.len() != 0 {
            exact_map.insert(f.symbol.clone(), i);
        }
        if f.bare_symbol.len() != 0 {
            if bare_map.contains_key(&f.bare_symbol) {
                bare_dup.insert(f.bare_symbol.clone());
            } else {
                bare_map.insert(f.bare_symbol.clone(), i);
            }
        }
    }

    let mut hz: u64 = 999;
    let mut slide: u64 = 0;
    let mut total_samples: u64 = 0;
    let mut total_stacks: usize = 0;
    let mut sym_fallback = Map::<u64, (String, u64)>::new();
    // Cache resolved PC -> (fn_idx or -1, byte_offset, ext_name).
    let mut pc_fn_cache = Map::<u64, i64>::new();
    let mut pc_off_cache = Map::<u64, u64>::new();
    let mut pc_ext_cache = Map::<u64, String>::new();
    let mut ext_map = Map::<String, usize>::new();
    let mut ext_samples = Vector::<ExtSample>::new();
    // Per-function hottest PC offset tracking: key = (fi << 32) | (off & 0xffffffff).
    let mut hot_pc_counts = Map::<u64, u64>::new();
    // Edge lookup map: key = (caller << 32) | callee -> first edge index.
    let mut edge_map = Map::<u64, usize>::new();
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        let ek = e.caller as u64 << 32 | e.callee as u64;
        if !edge_map.contains_key(&ek) {
            edge_map.insert(ek, ei);
        }
    }

    // Pass 1: header (`HZ`, `SLIDE`) and `SYM` fallback records.
    let mut pos: usize = 0;
    while pos < profile_text.len() {
        let mut nl = pos;
        while nl < profile_text.len() && profile_text.byte_at(nl) != b'\n' {
            nl += 1;
        }
        let mut line = profile_text.slice(pos, nl);
        if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line = line.slice(0, line.len() - 1);
        }
        pos = if nl < profile_text.len() {
            nl + 1
        } else {
            nl
        };
        if line.starts_with("HZ ") {
            hz = line.slice(3, line.len()).parse_u64().unwrap_or(999);
        } else if line.starts_with("SLIDE ") {
            slide = parse_hex_u64(line.slice(6, line.len()));
        } else if line.starts_with("SYM ") {
            // `SYM <hex_pc> <hex_saddr> <name>`
            let rest = line.slice(4, line.len());
            let sp1 = rest.find(" ");
            if sp1 > 0 {
                let pc = parse_hex_u64(rest.slice(0, sp1 as usize));
                let rest2 = rest.slice(sp1 as usize + 1, rest.len());
                let sp2 = rest2.find(" ");
                if sp2 > 0 {
                    let saddr = parse_hex_u64(rest2.slice(0, sp2 as usize));
                    let nm = rest2.slice(sp2 as usize + 1, rest2.len());
                    if nm.len() != 0 {
                        sym_fallback.insert(pc, (String::from_str(nm), pc.saturating_sub(saddr)));
                    }
                }
            }
        }
    }

    // Pass 2: aggregate `STACK <count> <pc0> <pc1> ...` lines.
    pos = 0;
    let mut stack_fns = Vector::<i64>::new();
    let mut seen_fns = Vector::<usize>::new();
    let mut seen_exts = Vector::<usize>::new();
    while pos < profile_text.len() {
        let mut nl = pos;
        while nl < profile_text.len() && profile_text.byte_at(nl) != b'\n' {
            nl += 1;
        }
        let mut line = profile_text.slice(pos, nl);
        if line.len() != 0 && line.byte_at(line.len() - 1) == b'\r' {
            line = line.slice(0, line.len() - 1);
        }
        pos = if nl < profile_text.len() {
            nl + 1
        } else {
            nl
        };
        if !line.starts_with("STACK ") {
            continue;
        }
        let rest = line.slice(6, line.len());
        let sp = rest.find(" ");
        if sp <= 0 {
            continue;
        }
        let cnt = rest.slice(0, sp as usize).parse_u64().unwrap_or(0);
        if cnt == 0 {
            continue;
        }
        total_samples = total_samples.saturating_add(cnt);
        total_stacks += 1;

        stack_fns.clear();
        seen_fns.clear();
        seen_exts.clear();
        let mut lp = sp as usize + 1;
        let mut depth: usize = 0;
        while lp < rest.len() {
            while lp < rest.len() && rest.byte_at(lp) == b' ' {
                lp += 1;
            }
            if lp >= rest.len() {
                break;
            }
            let st = lp;
            while lp < rest.len() && rest.byte_at(lp) != b' ' {
                lp += 1;
            }
            let pc = parse_hex_u64(rest.slice(st, lp));
            let mut fi: i64 = -1;
            let mut off: u64 = 0;
            let mut ext_nm = String::new();
            switch pc_fn_cache.get(&pc) {
                Some(cached) => {
                    fi = *cached;
                    if fi >= 0 {
                        off = *pc_off_cache.get(&pc).unwrap_or(&0u64);
                    } else {
                        switch pc_ext_cache.get(&pc) {
                            Some(en) => {
                                ext_nm = en.clone();
                            },
                            None => {},
                        }
                    }
                },
                None => {
                    let vm_pc = pc.wrapping_sub(slide);
                    let mut sym_name = String::new();
                    switch bin_syms.resolve(vm_pc) {
                        Some((nm, o)) => {
                            sym_name = String::from_str(nm);
                            off = o;
                        },
                        None => {
                            switch sym_fallback.get(&pc) {
                                Some((nm, o)) => {
                                    sym_name = nm.clone();
                                    off = *o;
                                },
                                None => {},
                            }
                        },
                    }
                    if sym_name.len() != 0 {
                        fi = resolve_fn_index(&sym_name, &exact_map, &bare_map, &bare_dup);
                        if fi < 0 {
                            ext_nm = sym_name;
                            pc_ext_cache.insert(pc, ext_nm.clone());
                        } else {
                            pc_off_cache.insert(pc, off);
                        }
                    }
                    pc_fn_cache.insert(pc, fi);
                },
            }
            stack_fns.push(fi);
            if fi >= 0 {
                let ufi = fi as usize;
                let f = fns.index_mut(ufi);
                f.rt_matched = true;
                if depth == 0 {
                    f.rt_self_ops = f.rt_self_ops.saturating_add(cnt);
                    f.rt_blocks = f.rt_blocks.saturating_add(cnt);
                    let pk = ufi as u64 << 32 | off & 0xffffffffu64;
                    let ncnt = hot_pc_counts.get(&pk).unwrap_or(&0u64).saturating_add(cnt);
                    hot_pc_counts.insert(pk, ncnt);
                    if ncnt > f.rt_hottest_execs {
                        f.rt_hottest_execs = ncnt;
                        f.rt_hot_pc_off = off;
                    }
                }
                let mut dup = false;
                for si in 0..seen_fns.len() {
                    if seen_fns[si] == ufi {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    seen_fns.push(ufi);
                    f.rt_incl_ops = f.rt_incl_ops.saturating_add(cnt);
                    f.rt_calls = f.rt_calls.saturating_add(cnt);
                }
            } else if ext_nm.len() != 0 {
                let eidx = switch ext_map.get(&ext_nm) {
                    Some(ix) => *ix,
                    None => {
                        let ix = ext_samples.len();
                        ext_map.insert(ext_nm.clone(), ix);
                        ext_samples.push(ExtSample { name: ext_nm, self_samples: 0, incl_samples: 0 });
                        ix
                    },
                };
                if depth == 0 {
                    ext_samples.index_mut(eidx).self_samples = ext_samples.at(eidx).self_samples.saturating_add(cnt);
                }
                let mut edup = false;
                for si in 0..seen_exts.len() {
                    if seen_exts[si] == eidx {
                        edup = true;
                        break;
                    }
                }
                if !edup {
                    seen_exts.push(eidx);
                    ext_samples.index_mut(eidx).incl_samples = ext_samples.at(eidx).incl_samples.saturating_add(cnt);
                }
            }
            depth += 1;
        }

        // Attribute stack transitions `(caller = stack[k+1], callee = stack[k])` to static call edges.
        if stack_fns.len() >= 2 {
            for k in 0..stack_fns.len() - 1 {
                let callee = stack_fns[k];
                let caller = stack_fns[k + 1];
                if caller >= 0 && callee >= 0 && caller != callee {
                    let ek = caller as u64 << 32 | callee as u64;
                    switch edge_map.get(&ek) {
                        Some(ei) => {
                            edges.index_mut(*ei).runtime_calls = edges.at(*ei).runtime_calls.saturating_add(cnt);
                        },
                        None => {},
                    }
                }
            }
        }
    }

    // Sort external hotspots by self_samples descending.
    for i in 1..ext_samples.len() {
        let mut j = i;
        while j > 0 && ext_samples.at(j).self_samples > ext_samples.at(j - 1).self_samples {
            let tmp = ExtSample {
                name: ext_samples.at(j).name.clone(),
                self_samples: ext_samples.at(j).self_samples,
                incl_samples: ext_samples.at(j).incl_samples,
            };
            *ext_samples.index_mut(j) = ExtSample {
                name: ext_samples.at(j - 1).name.clone(),
                self_samples: ext_samples.at(j - 1).self_samples,
                incl_samples: ext_samples.at(j - 1).incl_samples,
            };
            *ext_samples.index_mut(j - 1) = tmp;
            j -= 1;
        }
    }

    let mut matched_fns: usize = 0;
    for fi in 0..fns.len() {
        if fns.at(fi).rt_matched {
            matched_fns += 1;
        }
    }
    return (hz, total_samples, matched_fns, total_stacks, ext_samples);
}

fn apply_runtime_profile(
    fns: &mut Vector<FnRecord>,
    edges: &mut Vector<CallEdge>,
    sccs: &Vector<Vector<usize>>,
    comp: &Vector<u32>,
    prof_entries: &Vector<ProfileEntry>,
) (u64, u64, usize) {
    // Build symbol lookup maps: exact mangled symbol and bare symbol (past first `__`).
    let mut exact_map = Map::<String, usize>::new();
    let mut bare_map = Map::<String, usize>::new();
    let mut bare_dup = Set::<String>::new();
    for i in 0..fns.len() {
        let f = fns.at(i);
        if f.symbol.len() != 0 {
            exact_map.insert(f.symbol.clone(), i);
        }
        if f.bare_symbol.len() != 0 {
            if bare_map.contains_key(&f.bare_symbol) {
                bare_dup.insert(f.bare_symbol.clone());
            } else {
                bare_map.insert(f.bare_symbol.clone(), i);
            }
        }
    }

    let mut matched_entries: usize = 0;
    for pi in 0..prof_entries.len() {
        let pe = prof_entries.at(pi);
        let target = resolve_fn_index(&pe.name, &exact_map, &bare_map, &bare_dup);
        if target < 0 {
            continue;
        }
        matched_entries += 1;
        let fi = target as usize;
        let f = fns.index_mut(fi);
        f.rt_matched = true;
        if pe.counts.len() != 0 {
            f.rt_calls = f.rt_calls.saturating_add(pe.counts[0]);
        }
        let mut bsum: u64 = 0;
        for b in 0..pe.counts.len() {
            bsum = bsum.saturating_add(pe.counts[b]);
        }
        f.rt_blocks = f.rt_blocks.saturating_add(bsum);

        if pe.counts.len() == f.nb && f.nb != 0 {
            if f.rt_block_counts.len() == 0 {
                f.rt_block_counts = pe.counts.clone();
                f.rt_exact_blocks = true;
            } else if f.rt_block_counts.len() == f.nb {
                for b in 0..f.nb {
                    f.rt_block_counts.set(b, f.rt_block_counts[b].saturating_add(pe.counts[b]));
                }
            }
        } else {
            // Block layout changed (e.g. `-O2` inlining or monomorphized body): keep weighted estimate.
            let mut avg_ops: u64 = 1;
            if f.nb != 0 {
                let mut sum_o: u64 = 0;
                for b in 0..f.nb {
                    sum_o += f.blk_ops[b];
                }
                avg_ops = sum_o / f.nb as u64;
                if avg_ops == 0 {
                    avg_ops = 1;
                }
            }
            f.rt_self_ops = f.rt_self_ops.saturating_add(bsum.saturating_mul(avg_ops));
            // Estimate observed max trip count from max block / entry count.
            let mut mx: u64 = 0;
            for b in 0..pe.counts.len() {
                if pe.counts[b] > mx {
                    mx = pe.counts[b];
                }
            }
            let denom = if pe.counts.len() != 0 && pe.counts[0] > 0 {
                pe.counts[0]
            } else {
                1u64
            };
            let est_trips = mx / denom;
            if est_trips > f.rt_obs_max_trips {
                f.rt_obs_max_trips = est_trips;
            }
            if mx > f.rt_hottest_execs {
                f.rt_hottest_execs = mx;
                f.rt_hottest_line = f.line;
            }
        }
    }

    // Finalize exact per-block ops, hottest block line, and observed loop trip counts.
    let mut total_ops: u64 = 0;
    let mut total_blocks: u64 = 0;
    for fi in 0..fns.len() {
        let f = fns.index_mut(fi);
        if f.rt_exact_blocks && f.rt_block_counts.len() == f.nb {
            let mut ops_sum: u64 = 0;
            let mut hot_score: u64 = 0;
            let mut hot_line = f.line;
            let mut hot_execs: u64 = 0;
            for b in 0..f.nb {
                let c = f.rt_block_counts[b];
                if c == 0 {
                    continue;
                }
                let bo = c.saturating_mul(f.blk_ops[b]);
                ops_sum = ops_sum.saturating_add(bo);
                if bo > hot_score {
                    hot_score = bo;
                    hot_line = f.blk_line[b];
                    hot_execs = c;
                }
            }
            f.rt_self_ops = f.rt_self_ops.saturating_add(ops_sum);
            if hot_execs > f.rt_hottest_execs {
                f.rt_hottest_execs = hot_execs;
                f.rt_hottest_line = hot_line;
            }
            // Compute observed average trip count per natural loop: header execs / preheader entries.
            for li in 0..f.loop_headers.len() {
                let h = f.loop_headers[li] as usize;
                let mem = f.loop_members.at(li);
                let h_cnt = f.rt_block_counts[h];
                if h_cnt == 0 {
                    continue;
                }
                let mut pre_entries: u64 = 0;
                for pe in f.preds_off[h]..f.preds_off[h + 1] {
                    let pr = f.preds[pe as usize] as usize;
                    if !mem[pr] {
                        pre_entries = pre_entries.saturating_add(f.rt_block_counts[pr]);
                    }
                }
                if pre_entries == 0 {
                    pre_entries = if f.rt_block_counts[0] > 0 {
                        f.rt_block_counts[0]
                    } else {
                        1u64
                    };
                }
                let avg_trips = h_cnt / pre_entries;
                if avg_trips > f.rt_obs_max_trips {
                    f.rt_obs_max_trips = avg_trips;
                }
            }
        }
        total_ops = total_ops.saturating_add(f.rt_self_ops);
        total_blocks = total_blocks.saturating_add(f.rt_blocks);
    }

    // Weight call edges by exact caller block execution count when available.
    for ei in 0..edges.len() {
        let caller = edges.at(ei).caller;
        let callee = edges.at(ei).callee;
        let blk = edges.at(ei).block as usize;
        let cf = fns.at(caller);
        let rc = if cf.rt_exact_blocks && blk < cf.rt_block_counts.len() {
            cf.rt_block_counts[blk]
        } else if cf.rt_matched && fns.at(callee).rt_calls > 0 {
            let cc = fns.at(callee).rt_calls;
            if cf.rt_blocks < cc {
                cf.rt_blocks
            } else {
                cc
            }
        } else {
            0u64
        };
        edges.index_mut(ei).runtime_calls = rc;
    }

    // Propagate inclusive runtime ops bottom-up across the SCC condensation DAG.
    // Precompute total incoming edge runtime calls per function (from outside its SCC).
    let mut in_calls_total = Vector::<u64>::new();
    in_calls_total.resize_default(fns.len());
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        if comp[e.caller] != comp[e.callee] {
            in_calls_total.set(e.callee, in_calls_total[e.callee].saturating_add(e.runtime_calls));
        }
    }

    for si in 0..sccs.len() {
        let grp = sccs.at(si);
        let mut scc_self: u64 = 0;
        let mut scc_child: u64 = 0;
        for gi in 0..grp.len() {
            let u = grp[gi];
            scc_self = scc_self.saturating_add(fns.at(u).rt_self_ops);
            let mut u_share: u64 = 0;
            let n_oe = fns.at(u).out_edges.len();
            for j in 0..n_oe {
                let e = edges.at(fns.at(u).out_edges[j]);
                if comp[e.callee] == comp[u] {
                    continue;
                }
                let child_incl = fns.at(e.callee).rt_incl_ops;
                if child_incl == 0 || e.runtime_calls == 0 {
                    continue;
                }
                let denom = in_calls_total[e.callee];
                let share = if denom == 0 {
                    child_incl
                } else {
                    // Use overflow-safe scaling: divide first if huge.
                    if child_incl > 1000000000000 {
                        (child_incl / denom).saturating_mul(e.runtime_calls)
                    } else {
                        child_incl.saturating_mul(e.runtime_calls) / denom
                    }
                };
                u_share = u_share.saturating_add(share);
            }
            if grp.len() == 1 {
                let cur = fns.at(u).rt_incl_ops.saturating_add(u_share);
                fns.index_mut(u).rt_incl_ops = if cur > total_ops {
                    total_ops
                } else {
                    cur
                };
            } else {
                scc_child = scc_child.saturating_add(u_share);
            }
        }
        if grp.len() == 1 {
            let u = grp[0];
            let cur = fns.at(u).rt_incl_ops.saturating_add(fns.at(u).rt_self_ops);
            fns.index_mut(u).rt_incl_ops = if cur > total_ops {
                total_ops
            } else {
                cur
            };
        } else {
            let scc_tot = scc_self.saturating_add(scc_child);
            let capped = if scc_tot > total_ops {
                total_ops
            } else {
                scc_tot
            };
            for gi in 0..grp.len() {
                fns.index_mut(grp[gi]).rt_incl_ops = capped;
            }
        }
    }

    return (total_ops, total_blocks, matched_entries);
}

// ============================================================================
// Master Analysis Entrypoint: Static Complexity + Optional Runtime Profile Link
// ============================================================================

struct ModLinesCtx {
    p: *const loader::Package,
    out: *mut Vector<u32>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn mod_lines_worker(ctx: *const ModLinesCtx) {
    loop {
        let m = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if m >= unsafe (*ctx).n {
            return;
        }
        let p = unsafe &*(*ctx).p;
        unsafe *((*ctx).out + m) = diag::line_starts_of(&p.modules.at(m).source);
    }
}

struct BodyParCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    mod_lines: *const Vector<Vector<u32>>,
    bas: *mut Option<BodyAnalysis>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn analyze_body_kept(p: &loader::Package, keep: &irl::Keep, mod_lines: &Vector<Vector<u32>>, ki: usize) Option<
    BodyAnalysis
> {
    let nmods = p.modules.len();
    let kb = keep.kept.at(ki);
    let b = &kb.body;
    if b.blocks_len() == 0 || b.owner.node == ast::NODE_NONE || b.owner.module as usize >= nmods {
        return None;
    }
    let m = b.owner.module;
    let node = b.owner.node;
    let md = p.modules.at(m as usize);
    if !md.has_ast {
        return None;
    }
    let a = p.module_ast_const(m);
    if node as usize >= a.nodes.len() {
        return None;
    }
    let sp = a.at_const(node).span;
    let line = span_line(mod_lines.at(m as usize), md.source.len(), sp);
    let (_, pkg_kind) = pkg_info(p, md.pkg);
    let is_fixed_int = pkg_kind == PKG_STD && is_fixed_width_int_file(&md.file);
    return Some(analyze_body(b, &md.source, mod_lines.at(m as usize), line, is_fixed_int));
}

fn body_par_worker(ctx: *const BodyParCtx) {
    let p = unsafe &*(*ctx).p;
    let keep = unsafe &*(*ctx).keep;
    let mod_lines = unsafe &*(*ctx).mod_lines;
    loop {
        let ki = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if ki >= unsafe (*ctx).n {
            return;
        }
        unsafe *((*ctx).bas + ki) = analyze_body_kept(p, keep, mod_lines, ki);
    }
}

fn finish_kept_record(
    p: &loader::Package,
    keep: &irl::Keep,
    mod_lines: &Vector<Vector<u32>>,
    iface_methods: &Set<u64>,
    mg: &mut mangle::Mangler,
    ki: usize,
    ba: BodyAnalysis,
    fns: &mut Vector<FnRecord>,
    def_to_fn: &mut Map<u64, usize>,
    analyses: &mut Vector<BodyAnalysis>,
) {
    let kb = keep.kept.at(ki);
    let b = &kb.body;
    let m = b.owner.module;
    let node = b.owner.node;
    let md = p.modules.at(m as usize);
    let a = p.module_ast_const(m);
    let sp = a.at_const(node).span;
    let line = span_line(mod_lines.at(m as usize), md.source.len(), sp);
    let (pkg_name, pkg_kind) = pkg_info(p, md.pkg);
    let name = fn_display_name(p, mg, m, node, line);
    let mut sym = String::new();
    let nkind = a.at_const(node).kind;
    let mut is_const_fn = false;
    let dkey = m as u64 << 32 | node as u64;
    let is_iface_default = iface_methods.contains(&dkey);
    if nkind == ast::NodeKind::NODE_FUNCTION {
        let tgt = mg.method_target(m, node);
        let _ = mg.fn_sym(m, node, tgt, &mut sym);
        is_const_fn = a.ext(node).function.is_const();
    }
    let bare = String::from_str(strip_first_mod_prefix(&sym));

    let mut lheaders = Vector::<u32>::with_capacity(ba.loops.len());
    let mut lmembers = Vector::<Vector<bool>>::with_capacity(ba.loops.len());
    for li in 0..ba.loops.len() {
        lheaders.push(ba.loops.at(li).header);
        lmembers.push(ba.loops.at(li).members.clone());
    }
    let fi = fns.len();
    def_to_fn.insert(dkey, fi);
    fns.push(
        FnRecord {
            kept_idx: ki,
            name: name,
            symbol: sym,
            bare_symbol: bare,
            file: md.file.clone(),
            line: line,
            pkg_name: pkg_name,
            pkg_kind: pkg_kind,
            nb: ba.nb,
            max_loop_depth: ba.max_depth,
            recursion: REC_NONE,
            rec_branch_factor: 0,
            rec_has_bitmask: false,
            is_pure: false,
            is_const_fn: is_const_fn,
            is_iface_default: is_iface_default,
            allocs_in_loops: 0,
            indirect_in_loops: 0,
            self_poly: ba.self_poly.clone_poly(),
            incl_poly: ba.self_poly.clone_poly(),
            post_opt_seen: false,
            post_opt_insts: 0,
            post_opt_loop_depth: ba.max_depth,
            blk_ops: ba.blk_ops.clone(),
            blk_line: ba.blk_line.clone(),
            preds_off: ba.preds_off.clone(),
            preds: ba.preds.clone(),
            loop_headers: lheaders,
            loop_members: lmembers,
            rt_matched: false,
            rt_exact_blocks: false,
            rt_calls: 0,
            rt_blocks: 0,
            rt_self_ops: 0,
            rt_incl_ops: 0,
            rt_hottest_line: line,
            rt_hottest_execs: 0,
            rt_hot_pc_off: 0,
            rt_obs_max_trips: 0,
            rt_block_counts: Vector::<u64>::new(),
            out_edges: Vector::<usize>::new(),
            in_edges: Vector::<usize>::new(),
        },
    );
    analyses.push(ba);
}

pub(package) fn analyze(
    p: &loader::Package,
    keep: &irl::Keep,
    profile_text: str,
    has_runtime: bool,
    include_std: bool,
    bin_syms: &BinSymTable,
) HotspotReport {
    let nmods = p.modules.len();
    let mut mod_lines = Vector::<Vector<u32>>::with_capacity(nmods);
    if p.jobs != 1 && nmods > 1 {
        let mut nw = if p.jobs == 0 {
            1usize
        } else {
            p.jobs as usize
        };
        if nw > nmods {
            nw = nmods;
        }
        if nw > 1 {
            for _ in 0..nmods {
                mod_lines.push(Vector::<u32>::new());
            }
            let ml_ctx = ModLinesCtx { p: p, out: mod_lines.index_mut(0), next: atm::Atomic::<usize>::new(0), n: nmods };
            prt::set_stack_size(8usize << 20);
            prt::set_worker_count(nw);
            let wg = psy::WaitGroup::new();
            let ctx_addr = ((&ml_ctx) as *const ModLinesCtx) as usize;
            for _ in 1..nw {
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    mod_lines_worker(ctx_addr as *const ModLinesCtx);
                    wgc.done();
                };
            }
            mod_lines_worker(&ml_ctx);
            wg.wait_masked();
        } else {
            for m in 0..nmods {
                mod_lines.push(diag::line_starts_of(&p.modules.at(m).source));
            }
        }
    } else {
        for m in 0..nmods {
            mod_lines.push(diag::line_starts_of(&p.modules.at(m).source));
        }
    }

    let mut fns = Vector::<FnRecord>::new();
    let mut def_to_fn = Map::<u64, usize>::new();
    let mut analyses = Vector::<BodyAnalysis>::new();

    // Pre-scan interface declarations so interface default methods (e.g. `Eq::eq` calling
    // `reflect_any_eq`) are never misclassified as same-type branching self-recursion.
    let mut iface_methods = Set::<u64>::new();
    for m in 0..nmods {
        let md = p.modules.at(m);
        if !md.has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ast::ModuleId);
        if a.root == ast::NODE_NONE || a.root as usize >= a.nodes.len() {
            continue;
        }
        if a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
            continue;
        }
        let items = a.at_const(a.root).as_data.program.items;
        for ii in 0..items.len {
            let nid = a.list(items)[ii as usize];
            if nid != ast::NODE_NONE && nid as usize < a.nodes.len() && a.at_const(nid).kind == ast::NodeKind::NODE_INTERFACE {
                let mlist = a.ext(nid).interface_def.items;
                for mi in 0..mlist.len {
                    let mid = a.list(mlist)[mi as usize];
                    if mid != ast::NODE_NONE && mid as usize < a.nodes.len() && a.at_const(mid).kind == ast::NodeKind::NODE_FUNCTION {
                        iface_methods.insert(m as u64 << 32 | mid as u64);
                    }
                }
            }
        }
    }

    // 1. Analyze every kept Core IR body individually, then assemble in canonical `(module, node)`
    // order so parallel `borrowck_all` worker completion order never affects `fns`, `callers`,
    // or suggestion ordering (`--jobs=1` == `--jobs=N`).
    let nk = keep.kept.len();
    let mut order = Vector::<u128>::with_capacity(nk);
    for ki in 0..nk {
        let o = keep.kept.at(ki).body.owner;
        order.push((o.module as u64 << 32 | o.node as u64) as u128 << 32 | ki as u64);
    }
    order.sort();
    let par_k = p.jobs != 1 && nk > 1;
    let mut nw_k = if p.jobs == 0 {
        1usize
    } else {
        p.jobs as usize
    };
    if nw_k > nk {
        nw_k = nk;
    }
    let mut mg = mangle::Mangler::new(p);
    if par_k && nw_k > 1 {
        let mut bas = Vector::<Option<BodyAnalysis>>::with_capacity(nk);
        for _ in 0..nk {
            bas.push(None);
        }
        let ctx = BodyParCtx {
            p: p,
            keep: keep,
            mod_lines: &mod_lines,
            bas: bas.index_mut(0),
            next: atm::Atomic::<usize>::new(0),
            n: nk,
        };
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw_k);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const BodyParCtx) as usize;
        for _ in 1..nw_k {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                body_par_worker(ctx_addr as *const BodyParCtx);
                wgc.done();
            };
        }
        body_par_worker(&ctx);
        wg.wait_masked();
        fns.reserve(nk);
        analyses.reserve(nk);
        for oi in 0..nk {
            let ki = (order[oi] & 0xFFFFFFFF) as usize;
            let bo = replace(bas.index_mut(ki), Option::<BodyAnalysis>::None);
            if bo.is_some() {
                finish_kept_record(
                    p,
                    keep,
                    &mod_lines,
                    &iface_methods,
                    &mut mg,
                    ki,
                    bo.unwrap(),
                    &mut fns,
                    &mut def_to_fn,
                    &mut analyses,
                );
            }
        }
    } else {
        for oi in 0..nk {
            let ki = (order[oi] & 0xFFFFFFFF) as usize;
            let bo = analyze_body_kept(p, keep, &mod_lines, ki);
            if bo.is_some() {
                finish_kept_record(
                    p,
                    keep,
                    &mod_lines,
                    &iface_methods,
                    &mut mg,
                    ki,
                    bo.unwrap(),
                    &mut fns,
                    &mut def_to_fn,
                    &mut analyses,
                );
            }
        }
    }

    // 2. Build call graph edges + detect allocations/indirect calls inside loops.
    let mut edges = Vector::<CallEdge>::new();
    let mut alerts = Vector::<AlertRecord>::new();
    for fi in 0..fns.len() {
        let ki = fns.at(fi).kept_idx;
        let b = &keep.kept.at(ki).body;
        let ba = analyses.at(fi);
        let m = b.owner.module;
        let md = p.modules.at(m as usize);
        for blk in 0..ba.nb {
            if ba.cold[blk] {
                continue;
            }
            let bk = b.block(blk as u32);
            let t = bk.term;
            if t.kind == ir::TM_CALL {
                let sline = if t.span.end > t.span.start {
                    span_line(mod_lines.at(m as usize), md.source.len(), t.span)
                } else {
                    ba.blk_line[blk]
                };
                if t.callee.node != ast::NODE_NONE {
                    if ba.blk_depth[blk] > 0 {
                        let cname = def_callee_short_name(p, t.callee);
                        if is_alloc_or_grow_name(&cname) {
                            fns.index_mut(fi).allocs_in_loops += 1;
                            if visible_fn(fns.at(fi), include_std) {
                                alerts.push(
                                    AlertRecord {
                                        kind: "alloc-in-loop",
                                        file: fns.at(fi).file.clone(),
                                        line: sline,
                                        detail: format(
                                            "{} calls '{}' inside loop depth {} (mult {})",
                                            fns.at(fi).name.as_str(),
                                            cname.as_str(),
                                            ba.blk_depth[blk],
                                            ba.blk_mult.at(blk).format_full().as_str(),
                                        ),
                                        runtime_calls: 0,
                                        severity_rank: ba.blk_depth[blk] as u64 << 40,
                                    },
                                );
                            }
                        }
                    }
                    let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
                    switch def_to_fn.get(&ckey) {
                        Some(cidx) => {
                            let callee = *cidx;
                            // Skip polymorphic interface default methods (`Eq::eq`, etc.): monomorphized
                            // calls dispatch to concrete `T::eq` (O(1)), not recursive `reflect_any_eq`.
                            if !fns.at(callee).is_iface_default {
                                let ei = edges.len();
                                edges.push(
                                    CallEdge {
                                        caller: fi,
                                        callee: callee,
                                        block: blk as u32,
                                        line: sline,
                                        loop_depth: ba.blk_depth[blk],
                                        site_mult: ba.blk_mult.at(blk).clone_poly(),
                                        runtime_calls: 0,
                                        is_tail_jump: false,
                                    },
                                );
                                fns.index_mut(fi).out_edges.push(ei);
                                fns.index_mut(callee).in_edges.push(ei);
                            }
                        },
                        None => {},
                    }
                } else if ba.blk_depth[blk] > 0 {
                    fns.index_mut(fi).indirect_in_loops += 1;
                }
            }
        }
        // Tail-call jumps (`b.tail_jumps`) represent direct tail self-recursion.
        for ti in 0..b.tail_jumps.len() {
            let tblk = b.tail_jumps[ti] as usize;
            if tblk < ba.nb && !ba.cold[tblk] {
                let ei = edges.len();
                edges.push(
                    CallEdge {
                        caller: fi,
                        callee: fi,
                        block: tblk as u32,
                        line: ba.blk_line[tblk],
                        loop_depth: ba.blk_depth[tblk],
                        site_mult: ba.blk_mult.at(tblk).clone_poly(),
                        runtime_calls: 0,
                        is_tail_jump: true,
                    },
                );
                fns.index_mut(fi).out_edges.push(ei);
                fns.index_mut(fi).in_edges.push(ei);
            }
        }
    }

    // 3. Tarjan SCCs + bottom-up interprocedural complexity propagation + recursion classification.
    let (comp, sccs) = compute_sccs(&fns, &edges);

    for si in 0..sccs.len() {
        let grp = sccs.at(si);
        // Check if this SCC is recursive (size > 1 or self-edge).
        let mut is_rec = grp.len() > 1;
        let mut max_path_rec_sites: u32 = 0;
        let mut any_tail = false;
        let mut any_non_tail = false;
        let mut any_halved = false;
        let mut any_stepped_scalar = false;
        let mut any_const_capped = false;
        let mut any_in_loop = false;
        let mut best_loop_rec: u8 = REC_NONE;
        let mut best_loop_branch: u8 = 0;
        let mut best_loop_bitmask = false;

        for gi in 0..grp.len() {
            let u = grp[gi];
            let kb = keep.kept.at(fns.at(u).kept_idx);
            let ba_u = analyses.at(u);
            let msrc = p.modules.at(kb.body.owner.module as usize).source.as_str();
            let oe = &fns.at(u).out_edges;
            let mut is_rec_blk = Vector::<bool>::new();
            is_rec_blk.resize_default(ba_u.nb);
            let mut has_u_rec = false;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] == comp[u] {
                    is_rec = true;
                    has_u_rec = true;
                    if e.block as usize < ba_u.nb {
                        is_rec_blk.set(e.block as usize, true);
                    }
                    if e.is_tail_jump {
                        any_tail = true;
                    } else {
                        any_non_tail = true;
                        if call_arg_is_halved(&kb.body, msrc, e.block) {
                            any_halved = true;
                        }
                        let sk = call_arg_stepped_kind(p, &kb.body, msrc, ba_u, e.block);
                        if sk == 2 {
                            any_stepped_scalar = true;
                        } else if sk == 1 {
                            any_const_capped = true;
                        }
                    }
                    if e.loop_depth > 0 {
                        any_in_loop = true;
                        let (rk, rb, bm) = if e.callee == u {
                            classify_rec_in_loop(p, &kb.body, msrc, ba_u, e.block)
                        } else {
                            (REC_TREE, 0u8, false)
                        };
                        if rec_in_loop_rank(rk, rb) > rec_in_loop_rank(best_loop_rec, best_loop_branch) {
                            best_loop_rec = rk;
                            best_loop_branch = rb;
                            best_loop_bitmask = bm;
                        } else if rk == REC_FACTORIAL && bm {
                            best_loop_bitmask = true;
                        }
                    }
                }
            }
            if has_u_rec {
                let u_path_rec = max_acyclic_path_rec_calls(&kb.body, ba_u, &is_rec_blk);
                if u_path_rec > max_path_rec_sites {
                    max_path_rec_sites = u_path_rec;
                }
            }
        }

        // First compute base inclusive cost from self + non-SCC outgoing edges.
        let mut scc_base = Poly::zero();
        for gi in 0..grp.len() {
            let u = grp[gi];
            let mut inc = fns.at(u).self_poly.clone_poly();
            let oe = &fns.at(u).out_edges;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] != comp[u] {
                    let child_cost = e.site_mult.mul_interproc(&fns.at(e.callee).incl_poly);
                    inc = inc.add(&child_cost);
                }
            }
            fns.index_mut(u).incl_poly = inc.clone_poly();
            scc_base = scc_base.add(&inc);
        }

        // Bottom-up interprocedural purity: an SCC is pure iff every member is locally pure and
        // every outgoing call to another SCC is pure.
        let mut scc_pure = true;
        for gi in 0..grp.len() {
            let u = grp[gi];
            let kb = keep.kept.at(fns.at(u).kept_idx);
            if !body_locally_pure(p, &kb.body, &def_to_fn) {
                scc_pure = false;
                break;
            }
            let oe = &fns.at(u).out_edges;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] != comp[u] && !fns.at(e.callee).is_pure {
                    scc_pure = false;
                    break;
                }
            }
            if !scc_pure {
                break;
            }
        }
        for gi in 0..grp.len() {
            fns.index_mut(grp[gi]).is_pure = scc_pure;
        }

        if is_rec {
            // Apply recurrence / Master Theorem factor.
            let mut rec_kind = REC_LINEAR;
            let mut branch_b: u8 = 0;
            let mut rec_factor = Poly::var_n();
            let mut div_one_n = false;
            if any_in_loop {
                if best_loop_rec == REC_SUPER_EXP {
                    rec_kind = REC_SUPER_EXP;
                    rec_factor = Poly::n_pow_n();
                    div_one_n = true;
                } else if best_loop_rec == REC_FACTORIAL {
                    rec_kind = REC_FACTORIAL;
                    rec_factor = Poly::fact_n();
                    div_one_n = true;
                } else if best_loop_rec == REC_IN_LOOP_CONST {
                    rec_kind = REC_IN_LOOP_CONST;
                    branch_b = best_loop_branch;
                    rec_factor = Poly::exp_n(branch_b);
                } else if best_loop_rec == REC_BOUNDED {
                    rec_kind = REC_BOUNDED;
                    rec_factor = Poly::constant(8);
                } else {
                    // Tree / AST / directory traversal (`for child in children { walk(child) }`):
                    // total work across the tree is linear in node count O(n), not O(2^n).
                    rec_kind = REC_TREE;
                    rec_factor = Poly::var_n();
                    div_one_n = true;
                }
            } else if max_path_rec_sites >= 2 && any_halved {
                // Divide-and-conquer T(n) = 2*T(n/2) + f(n):
                // f(n) = O(1) -> O(n); f(n) = O(n) -> O(n log n); f(n) = O(n^k), k>=2 -> O(n^k).
                rec_kind = REC_DIV_CONQ;
                let dom = scc_base.dominant();
                if dom.deg == 0 && dom.log_deg == 0 {
                    rec_factor = Poly::var_n();
                } else if dom.deg == 1 {
                    rec_factor = Poly::log_n();
                } else {
                    rec_factor = Poly::constant(2);
                }
            } else if max_path_rec_sites >= 2 && any_stepped_scalar {
                // True scalar branching recursion T(n) = b*T(n-1) + f(n) -> O(b^n).
                rec_kind = REC_BRANCH;
                branch_b = clamp_u8(max_path_rec_sites, 8);
                rec_factor = Poly::exp_n(branch_b);
            } else if any_const_capped && !any_stepped_scalar {
                // Constant-depth-capped recursion (`depth > K` or `depth == 0` fuel guard): O(1) depth.
                rec_kind = REC_BOUNDED;
                rec_factor = Poly::constant(8);
            } else if max_path_rec_sites >= 2 {
                // Multi-branch structural tree/AST traversal (disjoint subtrees) -> O(n).
                rec_kind = REC_TREE;
                rec_factor = Poly::var_n();
            } else if any_halved {
                // Single halving recursion T(n) = T(n/2) + f(n):
                // f(n) = O(1) -> O(log n); f(n) = O(n^k), k>=1 -> O(n^k).
                rec_kind = REC_LOG;
                let dom = scc_base.dominant();
                if dom.deg == 0 {
                    rec_factor = Poly::log_n();
                } else {
                    rec_factor = Poly::constant(2);
                }
            } else if grp.len() > 1 {
                rec_kind = REC_MUTUAL;
                rec_factor = Poly::var_n();
            } else if any_tail && !any_non_tail {
                rec_kind = REC_TAIL;
                rec_factor = Poly::var_n();
            } else {
                rec_kind = REC_LINEAR;
                rec_factor = Poly::var_n();
            }

            let base_adj = if div_one_n {
                poly_div_n(&scc_base)
            } else {
                scc_base.clone_poly()
            };
            let scc_total = base_adj.mul_interproc(&rec_factor);
            for gi in 0..grp.len() {
                let u = grp[gi];
                fns.index_mut(u).recursion = rec_kind;
                fns.index_mut(u).rec_branch_factor = branch_b;
                fns.index_mut(u).rec_has_bitmask = best_loop_bitmask;
                // Update direct self complexity too so self reflects recursive work.
                let self_adj = if div_one_n {
                    poly_div_n(&fns.at(u).self_poly)
                } else {
                    fns.at(u).self_poly.clone_poly()
                };
                let new_self = self_adj.mul_interproc(&rec_factor);
                fns.index_mut(u).self_poly = new_self;
                fns.index_mut(u).incl_poly = scc_total.clone_poly();
                let is_hi_rec = rec_kind == REC_BRANCH || rec_kind == REC_IN_LOOP_CONST || rec_kind == REC_FACTORIAL || rec_kind == REC_SUPER_EXP;
                if is_hi_rec && visible_fn(fns.at(u), include_std) {
                    let akind: str<'static> = if rec_kind == REC_SUPER_EXP {
                        "super-exponential-recursion"
                    } else if rec_kind == REC_FACTORIAL {
                        "factorial-recursion"
                    } else {
                        "exponential-recursion"
                    };
                    alerts.push(
                        AlertRecord {
                            kind: akind,
                            file: fns.at(u).file.clone(),
                            line: fns.at(u).line,
                            detail: format(
                                "{} has {} recursion -> {}",
                                fns.at(u).name.as_str(),
                                rec_kind_name(rec_kind),
                                fns.at(u).self_poly.format_big_o().as_str(),
                            ),
                            runtime_calls: 0,
                            severity_rank: fns.at(u).self_poly.asymptotic_rank(),
                        },
                    );
                }
            }
        }
    }

    // 4. Link runtime profile if provided (auto-detects native sample profile vs block-count profile).
    let mut total_rt_ops: u64 = 0;
    let mut total_rt_blocks: u64 = 0;
    let mut matched_entries: usize = 0;
    let mut total_prof_entries: usize = 0;
    let mut is_sample = false;
    let mut sample_hz: u64 = 0;
    let mut total_samples: u64 = 0;
    let mut ext_samples = Vector::<ExtSample>::new();
    if has_runtime && profile_text.len() != 0 {
        if profile_text.starts_with("SC_SAMPLE_PROFILE ") {
            is_sample = true;
            let (hz, tot, mf, ts, exts) = apply_sample_profile(&mut fns, &mut edges, profile_text, bin_syms);
            sample_hz = hz;
            total_samples = tot;
            total_rt_ops = tot;
            total_rt_blocks = tot;
            matched_entries = mf;
            total_prof_entries = ts;
            ext_samples = exts;
        } else {
            let prof_entries = parse_block_profile(profile_text);
            total_prof_entries = prof_entries.len();
            let (to, tb, me) = apply_runtime_profile(&mut fns, &mut edges, &sccs, &comp, &prof_entries);
            total_rt_ops = to;
            total_rt_blocks = tb;
            matched_entries = me;
        }
    }

    // 5. Generate complexity-amplification alerts (callee with non-O(1) self work called inside a
    // non-O(1) loop — avoids cascading 30,000 alerts through O(1) wrapper chains).
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        if e.loop_depth == 0 || e.site_mult.is_const_order() {
            continue;
        }
        let caller = fns.at(e.caller);
        let callee = fns.at(e.callee);
        if !visible_fn(caller, include_std) {
            continue;
        }
        if (!callee.self_poly.is_const_order() || callee.recursion != REC_NONE) && e.caller != e.callee {
            let amp = e.site_mult.mul_interproc(&callee.self_poly);
            alerts.push(
                AlertRecord {
                    kind: "amplified-call",
                    file: caller.file.clone(),
                    line: e.line,
                    detail: format(
                        "{} calls {} ({}) in loop(d={}) -> {}",
                        caller.name.as_str(),
                        callee.name.as_str(),
                        callee.self_poly.format_big_o().as_str(),
                        e.loop_depth,
                        amp.format_big_o().as_str(),
                    ),
                    runtime_calls: e.runtime_calls,
                    severity_rank: amp.asymptotic_rank(),
                },
            );
        }
    }

    // 6. Rank functions deterministically before collecting rewrite suggestions so the hottest
    // sampled / highest-complexity functions are always scanned first regardless of lowering order.
    let mut ranked = Vector::<usize>::with_capacity(fns.len());
    for i in 0..fns.len() {
        ranked.push(i);
    }
    let use_rt = has_runtime && total_rt_ops > 0 || is_sample && total_samples > 0;
    for i in 1..ranked.len() {
        let key = ranked[i];
        let mut j = i;
        while j > 0 && fn_ranks_before(fns.at(key), fns.at(ranked[j - 1]), use_rt) {
            ranked.set(j, ranked[j - 1]);
            j -= 1;
        }
        ranked.set(j, key);
    }

    // 7. Generate complexity-lowering rewrite suggestions (order + coefficient) in ranked order.
    let mut suggestions = collect_rewrite_suggestions(
        p,
        keep,
        &fns,
        &ranked,
        &analyses,
        &edges,
        &comp,
        &def_to_fn,
        &mod_lines,
        include_std,
    );
    // In native sampling mode, attribute each suggestion's runtime weight from its owning
    // function's self CPU samples so cold wrappers (0 self samples) do not outrank hot kernels.
    if is_sample {
        for i in 0..suggestions.len() {
            let sg = suggestions.index_mut(i);
            if sg.runtime_execs == 0 && sg.fn_idx < fns.len() {
                sg.runtime_execs = fns.at(sg.fn_idx).rt_self_ops;
            }
        }
    }

    // Sort & deduplicate alerts by (kind, file, line).
    for i in 1..alerts.len() {
        let mut j = i;
        while j > 0 && alert_ranks_before(alerts.at(j), alerts.at(j - 1), use_rt) {
            alerts.swap(j, j - 1);
            j -= 1;
        }
    }
    let mut dedup_alerts = Vector::<AlertRecord>::with_capacity(alerts.len());
    let mut seen_alerts = Set::<String>::new();
    for i in 0..alerts.len() {
        let al = alerts.at(i);
        let akey = format("{}:{}:{}", al.kind, al.file.as_str(), al.line);
        if !seen_alerts.contains(&akey) {
            seen_alerts.insert(akey);
            dedup_alerts.push(
                AlertRecord {
                    kind: al.kind,
                    file: al.file.clone(),
                    line: al.line,
                    detail: al.detail.clone(),
                    runtime_calls: al.runtime_calls,
                    severity_rank: al.severity_rank,
                },
            );
        }
    }
    alerts = dedup_alerts;

    // Sort & deduplicate rewrite suggestions by (fn_idx, line, kind).
    for i in 1..suggestions.len() {
        let mut j = i;
        while j > 0 && suggestion_ranks_before(suggestions.at(j), suggestions.at(j - 1), use_rt) {
            suggestions.swap(j, j - 1);
            j -= 1;
        }
    }
    let mut dedup_sugs = Vector::<RewriteSuggestion>::with_capacity(suggestions.len());
    let mut seen_sugs = Set::<String>::new();
    for i in 0..suggestions.len() {
        let sg = suggestions.at(i);
        // Drop any "order" suggestion whose displayed Big-O does not actually improve.
        if sg.reduction == "order" && sg.before_big_o == sg.after_big_o {
            continue;
        }
        let skey = format("{}:{}:{}", sg.fn_idx, sg.line, sg.kind);
        if !seen_sugs.contains(&skey) {
            seen_sugs.insert(skey);
            dedup_sugs.push(clone_suggestion(sg));
        }
    }
    suggestions = dedup_sugs;

    return HotspotReport {
        fns: fns,
        edges: edges,
        alerts: alerts,
        suggestions: suggestions,
        ranked: ranked,
        has_runtime: use_rt || is_sample,
        is_sample: is_sample,
        sample_hz: sample_hz,
        total_samples: total_samples,
        ext_samples: ext_samples,
        post_opt: false,
        opt_level: p.opt,
        total_rt_ops: total_rt_ops,
        total_rt_blocks: total_rt_blocks,
        matched_profile_entries: matched_entries,
        total_profile_entries: total_prof_entries,
    };
}

// ============================================================================
// Purity Analysis & Complexity-Lowering Rewrite Suggestion Engine
// ============================================================================

// True when `b` has no local side effects: not extern/unsafe, no inline asm, no deref writes, no
// static/global refs, no indirect calls, and no calls outside `def_to_fn` (unless `const fn`).
fn body_locally_pure(p: &loader::Package, b: &ir::CoreBody, def_to_fn: &Map<u64, usize>) bool {
    if b.asms.len() != 0 || b.owner.node == ast::NODE_NONE || b.owner.module as usize >= p.modules.len() {
        return false;
    }
    let m = b.owner.module;
    let md = p.modules.at(m as usize);
    if !md.has_ast {
        return false;
    }
    let a = p.module_ast_const(m);
    let n = a.at_const(b.owner.node);
    if n.kind != ast::NodeKind::NODE_FUNCTION {
        return false;
    }
    let fd = a.ext(b.owner.node).function;
    if fd.is_extern() || fd.is_unsafe() {
        return false;
    }
    let is_const = fd.is_const();

    let nb = b.blocks_len();
    for blk in 0..nb {
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if b.local(dpl.base).storage == ir::LS_STATIC_REF {
                return false;
            }
            // Any write through a dereference (`*p = ...` or mut ref parameter write) is a side effect.
            for j in 0..dpl.proj_len {
                if b.proj(dpl.proj_start + j).kind == ir::PJ_DEREF {
                    return false;
                }
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                let rpl = b.place(rv.a);
                if b.local(rpl.base).storage == ir::LS_STATIC_REF {
                    return false;
                }
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            if t.callee.node == ast::NODE_NONE {
                return false;
            }
            let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
            if !def_to_fn.contains_key(&ckey) && !is_const {
                return false;
            }
        }
    }
    return true;
}

fn span_snippet(src: str, sp: tok::Span, max_len: usize) String {
    if sp.end <= sp.start || sp.end as usize > src.len() {
        return String::new();
    }
    let raw = src.slice(sp.start as usize, sp.end as usize);
    let mut out = String::new();
    let mut prev_ws = false;
    for i in 0..raw.len() {
        let ch = raw.byte_at(i);
        if ch == b'\n' || ch == b'\r' || ch == b'\t' || ch == b' ' {
            if out.len() != 0 && !prev_ws {
                out.push_byte(b' ');
                prev_ws = true;
            }
        } else {
            out.push_byte(ch);
            prev_ws = false;
        }
        if out.len() >= max_len {
            out.push_str("...");
            break;
        }
    }
    while out.len() != 0 && out.as_str().byte_at(out.len() - 1) == b' ' {
        let _ = out.pop_byte();
    }
    return out;
}

fn local_name_text(b: &ir::CoreBody, src: str, loc: ir::LocalId) String {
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

// True when local `loc` in `b` has a mutable reference (`&mut T`) or mutable pointer (`*mut T`) type.
const fn local_is_mut_ref_or_ptr(a: &ast::Ast, b: &ir::CoreBody, loc: ir::LocalId) bool {
    if loc == ir::IR_NONE || loc as usize >= b.locals_len() {
        return false;
    }
    let tid = b.local(loc).ty;
    if tid == ast::TYPE_NONE || tid == ast::TYPE_ERROR {
        return false;
    }
    let ty = a.type_at(tid);
    return (ty.kind == ast::TypeKind::TYPE_REFERENCE || ty.kind == ast::TypeKind::TYPE_POINTER) && ty.qualifier == ast::TypeQualifier::TYPE_QUAL_MUT as u8;
}

// Basic loop-written locals (direct assigns, `&mut`/`*mut` borrows, call destinations, drops).
fn compute_loop_written_basic(b: &ir::CoreBody, members: &Vector<bool>) Vector<bool> {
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

// Compute every local potentially mutated (or mutably borrowed / passed as `&mut`/`*mut` to a
// non-pure call / dropped) inside `members`.
fn compute_loop_written(
    p: &loader::Package,
    b: &ir::CoreBody,
    members: &Vector<bool>,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
) Vector<bool> {
    let mut written = compute_loop_written_basic(b, members);
    let a = p.module_ast_const(b.owner.module);
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind == ir::TM_CALL {
            // Check whether callee is known pure; if not, any `&mut`/`*mut` parameter or mutable
            // borrow passed into the call may mutate its underlying local (e.g. `out.pop()` where
            // `out: &mut String` has no fresh `RV_REF`).
            let mut callee_pure = false;
            if t.callee.node != ast::NODE_NONE {
                let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
                if let Some(cidx) = def_to_fn.get(&ckey) {
                    callee_pure = fns.at(*cidx).is_pure;
                }
            }
            if !callee_pure {
                for ai in 0..t.args_len {
                    let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                    let uloc = arg_underlying_local(b, op_id, blk as u32);
                    if uloc != ir::IR_NONE && (operand_is_mut_ref(b, op_id, blk as u32) || local_is_mut_ref_or_ptr(
                        a,
                        b,
                        uloc,
                    )) {
                        written.set(uloc as usize, true);
                    }
                }
            }
        }
    }
    return written;
}

// True when `op_id` evaluates to a loop-invariant value with respect to `written` (chasing up to 4
// intra-block pure temporary definitions).
fn operand_is_invariant(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32, written: &Vector<bool>, depth: u32) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return true;
    }
    let pl = b.place(op.data);
    // Reject dereferences through pointers/refs whose target might be mutated elsewhere in the loop.
    for j in 0..pl.proj_len {
        if b.proj(pl.proj_start + j).kind == ir::PJ_DEREF {
            return false;
        }
    }
    if !written[pl.base as usize] {
        return true;
    }
    if depth >= 4 || pl.proj_len != 0 {
        return false;
    }
    // Temporary local defined within `blk`: check if its defining rvalue is pure and invariant.
    if b.local(pl.base).name_len != 0 {
        return false;
    }
    let bk = b.block(blk);
    let mut def_count: u32 = 0;
    let mut def_rv: ir::RvalueId = ir::IR_NONE;
    for k in 0..bk.stmt_len {
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                def_count += 1;
                def_rv = st.rvalue;
            }
        }
    }
    if def_count != 1 || def_rv == ir::IR_NONE {
        return false;
    }
    let rv = b.rvalue(def_rv);
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
        return operand_is_invariant(b, rv.a, blk, written, depth + 1);
    }
    if rv.kind == ir::RV_BINARY {
        return operand_is_invariant(b, rv.a, blk, written, depth + 1) && operand_is_invariant(
            b,
            rv.b,
            blk,
            written,
            depth + 1,
        );
    }
    if rv.kind == ir::RV_REF && rv.b == 0 {
        let rpl = b.place(rv.a);
        return rpl.proj_len == 0 && !written[rpl.base as usize];
    }
    if rv.kind == ir::RV_LEN {
        let rpl = b.place(rv.a);
        return rpl.proj_len == 0 && !written[rpl.base as usize];
    }
    return false;
}

// True if `op_id` is a mutable reference/pointer temporary produced in `blk`.
const fn operand_is_mut_ref(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return false;
    }
    let pl = b.place(op.data);
    if pl.proj_len != 0 {
        return false;
    }
    let bk = b.block(blk);
    let mut k = bk.stmt_len;
    while k > 0 {
        k -= 1;
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                let rv = b.rvalue(st.rvalue);
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 {
                    return true;
                }
                return false;
            }
        }
    }
    return false;
}

// Recover the base local behind a `&x` / `&mut x` / plain local call argument in `blk`.
const fn arg_underlying_local(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32) ir::LocalId {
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
    if b.local(pl.base).name_len != 0 {
        return pl.base;
    }
    let bk = b.block(blk);
    let mut k = bk.stmt_len;
    while k > 0 {
        k -= 1;
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    let rpl = b.place(rv.a);
                    if rpl.proj_len == 0 {
                        return rpl.base;
                    }
                } else if rv.kind == ir::RV_USE {
                    let inner = b.operand(rv.a);
                    if inner.kind != ir::OP_CONST {
                        let ipl = b.place(inner.data);
                        if ipl.proj_len == 0 {
                            return ipl.base;
                        }
                    }
                }
                return ir::IR_NONE;
            }
        }
    }
    return pl.base;
}

// Recompute `fn_idx`'s inclusive polynomial with edge `override_ei` given multiplier `new_mult`
// (and optional additive setup term `extra_cost`), using `mul_interproc` to match forward propagation.
// Callers must NOT call this to compare against `f.incl_poly` when `f` is in a recursive SCC
// (`f.recursion != REC_NONE`), because intra-SCC edges and `rec_factor` are excluded here.
fn recompute_incl_with_edge(
    fns: &Vector<FnRecord>,
    edges: &Vector<CallEdge>,
    comp: &Vector<u32>,
    fn_idx: usize,
    override_ei: usize,
    new_mult: &Poly,
    new_callee_poly: *const Poly,
    extra_cost: &Poly,
) Poly {
    let f = fns.at(fn_idx);
    let mut inc = f.self_poly.clone_poly();
    for j in 0..f.out_edges.len() {
        let ei = f.out_edges[j];
        let e = edges.at(ei);
        if comp[e.callee] == comp[fn_idx] {
            continue;
        }
        let child_cost = if ei == override_ei {
            let cp = if new_callee_poly != null {
                unsafe &*new_callee_poly
            } else {
                &fns.at(e.callee).incl_poly
            };
            new_mult.mul_interproc(cp)
        } else {
            e.site_mult.mul_interproc(&fns.at(e.callee).incl_poly)
        };
        inc = inc.add(&child_cost);
    }
    if extra_cost.terms.len() != 0 {
        inc = inc.add(extra_cost);
    }
    return inc;
}

// Subtract `delta` from the coefficient of terms matching `mult`'s dominant order (clamped >= 1).
fn poly_reduce_coeff(p: &Poly, mult: &Poly, delta: u64) Poly {
    let md = mult.dominant();
    let mut out = Vector::<Term>::with_capacity(p.terms.len());
    for i in 0..p.terms.len() {
        let mut t = p.terms[i];
        if term_same_key(t, md) && t.coef > delta {
            t.coef -= delta;
        } else if term_same_key(t, md) && t.coef > 1 {
            t.coef = 1;
        }
        out.push(t);
    }
    return Poly { terms: out };
}

fn loop_factor_poly(lp: &LoopInfo) Poly {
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

// True if `recv` already had `reserve` / `reserve_exact` / `with_capacity` called outside `members`,
// or is a reused scratch buffer (`clear`/`truncate` before the loop, or swapped out via `replace`/`take`).
fn container_preallocated_outside_loop(p: &loader::Package, b: &ir::CoreBody, members: &Vector<bool>, recv: ir::LocalId) bool {
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        let t = bk.term;
        if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE {
            continue;
        }
        let cn = def_callee_short_name(p, t.callee);
        let cs = cn.as_str();
        if cs == "reserve" || cs == "reserve_exact" || cs == "clear" || cs == "clear_copy" || cs == "truncate" || cs == "truncate_copy" {
            if t.args_len > 0 {
                let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                if r0 == recv {
                    return true;
                }
            }
        } else if cs == "with_capacity" || cs == "with_capacity_in" || cs == "replace" || cs == "take" {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && b.place(dp).base == recv {
                    return true;
                }
            }
        }
    }
    return false;
}

const fn is_linear_lookup_name(name: str) bool {
    return name == "contains" || name == "find" || name == "position" || name == "index_of" || name == "linear_search";
}

const fn is_assoc_container_file(f: str) bool {
    return f.contains("set.spc") || f.contains("map.spc") || f.contains("btree") || f.contains("hash") || f.contains(
        "cpu.spc",
    ) || f.contains("topology.spc");
}

// Fixed-width integer types in `std/int.spc` (`UInt<BITS>`, `Int<BITS>`, e.g. `u128`/`i128`).
const fn is_fixed_width_int_file(f: str) bool {
    return f.ends_with("/int.spc") || f == "int.spc" || f.ends_with("\\int.spc");
}

// String/str substring search (`s.contains("foo")`, `s.find("x")`) cannot be replaced by a Set/Map.
const fn is_str_file(f: str) bool {
    return f.ends_with("/str.spc") || f == "str.spc" || f.ends_with("/string.spc") || f == "string.spc" || f.ends_with(
        "\\str.spc",
    ) || f.ends_with("\\string.spc");
}

// Trivial zero-cost std field getters (e.g. `Vector::len`, `Slice::is_empty`, `String::as_str`)
// are always inlined and LICM'd at release; hoisting them never reduces complexity.
const fn is_trivial_std_getter(name: str) bool {
    return name == "len" || name == "is_empty" || name == "capacity" || name == "as_ptr" || name == "as_mut_ptr" || name == "ptr" || name == "as_str" || name == "as_slice" || name == "byte_len" || name == "get_ref" || name == "is_none" || name == "is_some" || name == "is_ok" || name == "is_err";
}

// True when loop `li` is the innermost enclosing natural loop containing `blk`.
const fn is_innermost_loop_for_block(ba: &BodyAnalysis, li: usize, blk: usize) bool {
    let my_lp = ba.loops.at(li);
    let mut my_sz: usize = 0;
    for k in 0..ba.nb {
        if my_lp.members[k] {
            my_sz += 1;
        }
    }
    for lj in 0..ba.loops.len() {
        if lj == li {
            continue;
        }
        let other = ba.loops.at(lj);
        if !other.members[blk] {
            continue;
        }
        let mut osz: usize = 0;
        for k in 0..ba.nb {
            if other.members[k] {
                osz += 1;
            }
        }
        if osz < my_sz {
            return false;
        }
    }
    return true;
}

// True when `loc` is defined (parameter or assigned/initialized) outside `members`, so code
// inserted right before the loop header can legally reference `loc`.
const fn local_defined_outside_loop(b: &ir::CoreBody, members: &Vector<bool>, loc: ir::LocalId) bool {
    if loc == ir::IR_NONE || loc as usize >= b.locals_len() {
        return false;
    }
    if loc >= 1 && loc as usize <= b.args as usize {
        return true;
    }
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN && b.place(st.place).base == loc {
                return true;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && b.place(dp).base == loc {
                    return true;
                }
            }
        }
    }
    return false;
}

// True when `recv` is reset (`clear`/`clear_copy`/`truncate`) inside `members`, meaning the
// container is reused across iterations rather than monotonically growing with the loop bound.
fn container_cleared_in_loop(p: &loader::Package, b: &ir::CoreBody, members: &Vector<bool>, recv: ir::LocalId) bool {
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE || t.args_len == 0 {
            continue;
        }
        let cn = def_callee_short_name(p, t.callee);
        let cs = cn.as_str();
        if cs == "clear" || cs == "clear_copy" || cs == "truncate" || cs == "truncate_copy" {
            let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
            if r0 == recv {
                return true;
            }
        }
    }
    return false;
}

// True when `blk` is executed unconditionally on every iteration of `lp` (either the loop header
// itself, or along a non-branching chain from the header's unique in-loop successor).
fn block_is_unconditional_in_loop(b: &ir::CoreBody, lp: &LoopInfo, blk: usize) bool {
    if blk == lp.header as usize {
        return true;
    }
    let mut succs = Vector::<u32>::with_capacity(4);
    collect_succs(b, lp.header, &mut succs);
    let mut cur: i64 = -1;
    for si in 0..succs.len() {
        let s = succs[si] as usize;
        if s < lp.members.len() && lp.members[s] && s != lp.header as usize {
            if cur >= 0 {
                return false;
            }
            cur = s as i64;
        }
    }
    let mut steps: u32 = 0;
    while cur >= 0 && steps < 32 {
        if cur as usize == blk {
            return true;
        }
        let bt = b.block(cur as u32).term;
        if bt.kind == ir::TM_GOTO || bt.kind == ir::TM_CALL || bt.kind == ir::TM_DROP || bt.kind == ir::TM_ASSERT {
            let nxt = bt.t0 as usize;
            if nxt == lp.header as usize || nxt >= lp.members.len() || !lp.members[nxt] {
                return false;
            }
            cur = nxt as i64;
        } else {
            return false;
        }
        steps += 1;
    }
    return false;
}

// Only std growable containers that actually provide `.reserve(n)` should receive `preallocate-loop`.
const fn is_reservable_container_file(f: str) bool {
    return f.ends_with("/vector.spc") || f == "vector.spc" || f.ends_with("\\vector.spc") || f.ends_with("/string.spc") || f == "string.spc" || f.ends_with(
        "\\string.spc",
    ) || f.ends_with("/map.spc") || f == "map.spc" || f.ends_with("\\map.spc") || f.ends_with("/set.spc") || f == "set.spc" || f.ends_with(
        "\\set.spc",
    ) || f.ends_with("/deque.spc") || f == "deque.spc" || f.ends_with("\\deque.spc");
}

const fn is_push_grow_name(name: str) bool {
    return name == "push" || name == "push_byte" || name == "push_str" || name == "push_string" || name == "insert";
}

const fn is_pure_index_read_name(name: str) bool {
    return name == "index" || name == "at" || name == "get_unchecked";
}

const fn is_pure_std_read_name(name: str) bool {
    return is_pure_index_read_name(name) || name == "len" || name == "is_empty" || name == "get" || name == "min" || name == "max" || name == "abs";
}

// Replace exponential base `from_b` with `to_b` in a polynomial (e.g. O(4^n) -> O(3^n)).
fn poly_replace_exp_base(p: &Poly, from_b: u16, to_b: u16) Poly {
    if p.terms.len() == 0 {
        return Poly::constant(1);
    }
    let mut out = Vector::<Term>::with_capacity(p.terms.len());
    for i in 0..p.terms.len() {
        let mut t = p.terms[i];
        if t.exp_base == from_b {
            t.exp_base = to_b;
        }
        out.push(t);
    }
    let mut res = Poly { terms: out };
    res.normalize();
    return res;
}

// Check if `f` is a pure single-parameter linear recurrence (e.g. `fib(n-1) + fib(n-2)`), which
// admits exact O(log n) matrix exponentiation / fast doubling (O(1) space).
fn is_pure_linear_recurrence(
    b: &ir::CoreBody,
    src: str,
    f: &FnRecord,
    edges: &Vector<CallEdge>,
    fi: usize,
    out_order: &mut u64,
) bool {
    if f.recursion != REC_BRANCH || !f.is_pure || b.args != 1 || f.max_loop_depth != 0 {
        return false;
    }
    let mut self_calls: u32 = 0;
    let mut max_k: u64 = 0;
    let mut tainted = Vector::<bool>::new();
    tainted.resize_default(b.locals_len());

    for j in 0..f.out_edges.len() {
        let e = edges.at(f.out_edges[j]);
        if e.callee != fi {
            return false;
        }
        let bk = b.block(e.block);
        let t = bk.term;
        if t.kind != ir::TM_CALL || t.args_len != 1 {
            return false;
        }
        let mut base = ir::IR_NONE;
        let mut delta: i64 = 0;
        let mut is_bitor = false;
        trace_call_arg_pattern(b, src, b.oper_arg(t.args_start as usize), e.block, &mut base, &mut delta, &mut is_bitor);
        if is_bitor || base != 1 || delta >= 0 || -delta > 16 {
            return false;
        }
        let k = (-delta) as u64;
        if k > max_k {
            max_k = k;
        }
        for di in 0..t.dests_len {
            let dp = b.dest_arg(t.dests_start as usize + di as usize);
            if dp != ir::IR_NONE {
                tainted.set(b.place(dp).base as usize, true);
            }
        }
        self_calls += 1;
    }
    if self_calls < 2 || max_k < 2 {
        return false;
    }

    // Verify every operation consuming a recursive result is strictly linear (+, -, const *).
    let nb = b.blocks_len();
    for _pass in 0..4 {
        let mut changed = false;
        for blk in 0..nb {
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
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    if la != ir::IR_NONE && tainted[la as usize] {
                        if rv.kind == ir::RV_UNARY && rv.c != tt::TokenType::Minus as u8 {
                            return false;
                        }
                        if !tainted[dpl.base as usize] {
                            tainted.set(dpl.base as usize, true);
                            changed = true;
                        }
                    }
                } else if rv.kind == ir::RV_BINARY {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                    let ta = la != ir::IR_NONE && tainted[la as usize];
                    let tb = lb != ir::IR_NONE && tainted[lb as usize];
                    if ta || tb {
                        let is_add_sub = rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8;
                        let mut dummy_c: i64 = 0;
                        let is_const_mul = rv.c == tt::TokenType::Star as u8 && (!ta && operand_const_int(
                            b,
                            src,
                            rv.a,
                            blk as u32,
                            &mut dummy_c,
                        ) || !tb && operand_const_int(b, src, rv.b, blk as u32, &mut dummy_c));
                        if !is_add_sub && !is_const_mul {
                            return false;
                        }
                        if !tainted[dpl.base as usize] {
                            tainted.set(dpl.base as usize, true);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    if !tainted[0] {
        return false;
    }
    *out_order = max_k;
    return true;
}

// True when `lp_in` contains an explicit submask filter `(m2 & m1) == m2`, `(m2 & m1) == m1`, or `(m1 | m2) == m1`.
fn loop_has_submask_guard(b: &ir::CoreBody, ba: &BodyAnalysis, lp_in: &LoopInfo, m1: ir::LocalId, m2: ir::LocalId) bool {
    if m1 == ir::IR_NONE || m2 == ir::IR_NONE || m1 == m2 {
        return false;
    }
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        let mut bit_dsts = Vector::<ir::LocalId>::new();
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
            if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Ampersand as u8 || rv.c == tt::TokenType::Pipe as u8) {
                let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                if la == m1 && lb == m2 || la == m2 && lb == m1 {
                    bit_dsts.push(dpl.base);
                }
            } else if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::BangEqual as u8) && bit_dsts.len() != 0 {
                let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                for bi in 0..bit_dsts.len() {
                    let bd = bit_dsts[bi];
                    if la == bd && (lb == m1 || lb == m2) || lb == bd && (la == m1 || la == m2) {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

// True when `members` contains any impure, indirect, or mut-ref call.
fn loop_has_impure_call(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    members: &Vector<bool>,
) bool {
    for blk in 0..ba.nb {
        if !members[blk] || ba.cold[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind != ir::TM_CALL {
            continue;
        }
        if t.callee.node == ast::NODE_NONE {
            return true;
        }
        for ai in 0..t.args_len {
            if operand_is_mut_ref(b, b.oper_arg(t.args_start as usize + ai as usize), blk as u32) {
                return true;
            }
        }
        let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
        switch def_to_fn.get(&ckey) {
            Some(ci) => {
                if !fns.at(*ci).is_pure {
                    let cn = def_callee_short_name(p, t.callee);
                    if !(fns.at(*ci).pkg_kind == PKG_STD && is_pure_std_read_name(&cn)) {
                        return true;
                    }
                }
            },
            None => {
                let cn = def_callee_short_name(p, t.callee);
                if !is_pure_std_read_name(&cn) {
                    return true;
                }
            },
        }
    }
    return false;
}

// True when any block in `region` mutates heap/slice/static memory or passes a mutable reference.
const fn region_mutates_memory(b: &ir::CoreBody, ba: &BodyAnalysis, region: &Vector<bool>) bool {
    for blk in 0..ba.nb {
        if !region[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if b.local(dpl.base).storage == ir::LS_STATIC_REF {
                return true;
            }
            for pj in 0..dpl.proj_len {
                let pk = b.proj(dpl.proj_start + pj).kind;
                if pk == ir::PJ_DEREF || pk == ir::PJ_INDEX_OP || pk == ir::PJ_INDEX_CONST {
                    return true;
                }
            }
            let rv = b.rvalue(st.rvalue);
            if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 {
                return true;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for ai in 0..t.args_len {
                if operand_is_mut_ref(b, b.oper_arg(t.args_start as usize + ai as usize), blk as u32) {
                    return true;
                }
            }
        }
    }
    return false;
}

fn operand_uses_any(b: &ir::CoreBody, op_id: ir::OperandId, set: &Vector<bool>) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return false;
    }
    return place_uses_any(b, op.data, set);
}

fn place_uses_any(b: &ir::CoreBody, pl_id: ir::PlaceId, set: &Vector<bool>) bool {
    if pl_id == ir::IR_NONE || pl_id as usize >= b.places_len() {
        return false;
    }
    let pl = b.place(pl_id);
    if set[pl.base as usize] {
        return true;
    }
    for pj in 0..pl.proj_len {
        let pr = b.proj(pl.proj_start + pj);
        if pr.kind == ir::PJ_INDEX_OP && operand_uses_any(b, pr.data, set) {
            return true;
        }
    }
    return false;
}

fn rvalue_uses_any(b: &ir::CoreBody, rv_id: ir::RvalueId, set: &Vector<bool>) bool {
    if rv_id == ir::IR_NONE || rv_id as usize >= b.rvalues_len() {
        return false;
    }
    let rv = b.rvalue(rv_id);
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
        return operand_uses_any(b, rv.a, set);
    }
    if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
        return operand_uses_any(b, rv.a, set) || operand_uses_any(b, rv.b, set);
    }
    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
        return place_uses_any(b, rv.a, set);
    }
    if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_INTRINSIC {
        for i in 0..rv.b {
            if operand_uses_any(b, b.oper_arg(rv.a as usize + i as usize), set) {
                return true;
            }
        }
    }
    return false;
}

// Compute locals written in `lp_out \ lp_in` whose values actually vary across iterations of `lp_out`
// (distinguishing loop-invariant resets like `let mut inner = 0; j = 0;` from `i += 1`, `tot += inner`).
fn compute_outer_variant_locals(
    b: &ir::CoreBody,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    inner_written: &Vector<bool>,
) Vector<bool> {
    let nl = b.locals_len();
    let mut variant = Vector::<bool>::new();
    variant.resize_default(nl);
    if lp_out.ind_local != ir::IR_NONE && lp_out.ind_local as usize < nl {
        variant.set(lp_out.ind_local as usize, true);
    }
    // Seed: any call destination or projected write in `lp_out \ lp_in` is outer-variant.
    for blk in 0..ba.nb {
        if !lp_out.members[blk] || lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len != 0 {
                    variant.set(dpl.base as usize, true);
                }
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE {
                    variant.set(b.place(dp).base as usize, true);
                }
            }
        }
    }
    // Propagate: any assignment in `lp_out \ lp_in` reading a variant local, itself, or an inner-written local.
    for _pass in 0..8 {
        let mut changed = false;
        for blk in 0..ba.nb {
            if !lp_out.members[blk] || lp_in.members[blk] || ba.cold[blk] {
                continue;
            }
            let bk = b.block(blk as u32);
            for k in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + k);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let dpl = b.place(st.place);
                let dst = dpl.base;
                if variant[dst as usize] {
                    continue;
                }
                if rvalue_uses_any(b, st.rvalue, &variant) || rvalue_uses_any(b, st.rvalue, inner_written) {
                    variant.set(dst as usize, true);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    return variant;
}

// Exact check for hoisting a loop-independent inner loop `lp_in` out of `lp_out`.
fn check_invariant_inner_loop(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    inner_written: &Vector<bool>,
) bool {
    // Reject if `lp_in` sits behind a conditional branch inside `lp_out` (hoisting across a guard
    // could trigger traps/panics or execute dead work when the guard is false).
    if !block_is_unconditional_in_loop(b, lp_out, lp_in.header as usize) {
        return false;
    }
    // Reject if `lp_out \ lp_in` or `lp_in` mutates memory or has impure calls.
    let mut outer_only = Vector::<bool>::new();
    outer_only.resize_default(ba.nb);
    for blk in 0..ba.nb {
        if lp_out.members[blk] && !lp_in.members[blk] {
            outer_only.set(blk, true);
        }
    }
    if region_mutates_memory(b, ba, &outer_only) || region_mutates_memory(b, ba, &lp_in.members) {
        return false;
    }
    if loop_has_impure_call(p, b, fns, def_to_fn, ba, &outer_only) || loop_has_impure_call(
        p,
        b,
        fns,
        def_to_fn,
        ba,
        &lp_in.members,
    ) {
        return false;
    }

    let outer_var = compute_outer_variant_locals(b, ba, lp_out, lp_in, inner_written);

    // Check `lp_in` range bound and initial induction value are not outer-variant.
    if lp_in.bound_local != ir::IR_NONE && outer_var[lp_in.bound_local as usize] {
        return false;
    }
    let init_loc = find_init_local_before_loop(
        b,
        lp_in.header,
        lp_in.ind_local,
        &lp_in.members,
        &ba.preds_off,
        &ba.preds,
    );
    if init_loc != ir::IR_NONE && outer_var[init_loc as usize] {
        return false;
    }

    // Verify every block inside `lp_in` neither reads nor writes any outer-variant local and never returns early.
    let mut stmt_count: u32 = 0;
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            stmt_count += 1;
            if place_uses_any(b, st.place, &outer_var) || rvalue_uses_any(b, st.rvalue, &outer_var) {
                return false;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_RETURN {
            return false;
        }
        if t.kind == ir::TM_SWITCH && operand_uses_any(b, t.a, &outer_var) {
            return false;
        }
        if t.kind == ir::TM_CALL {
            for ai in 0..t.args_len {
                if operand_uses_any(b, b.oper_arg(t.args_start as usize + ai as usize), &outer_var) {
                    return false;
                }
            }
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && place_uses_any(b, dp, &outer_var) {
                    return false;
                }
            }
        }
    }
    return stmt_count >= 2;
}

// Exact check for a pure range-sum inner loop `for j in lo..hi { acc += a[j]; }` where `lo` or `hi`
// varies with `lp_out`, reducible to O(1) per outer iteration via O(n) prefix sums.
fn check_prefix_sum_loop(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    outer_written: &Vector<bool>,
    inner_written: &Vector<bool>,
    src: str,
    out_arr_name: &mut String,
) bool {
    if lp_out.kind != LOOP_LINEAR || lp_in.kind != LOOP_LINEAR || !lp_in.is_range || lp_in.ind_local == ir::IR_NONE {
        return false;
    }
    let mut outer_only = Vector::<bool>::new();
    outer_only.resize_default(ba.nb);
    for blk in 0..ba.nb {
        if lp_out.members[blk] && !lp_in.members[blk] {
            outer_only.set(blk, true);
        }
    }
    if region_mutates_memory(b, ba, &outer_only) || region_mutates_memory(b, ba, &lp_in.members) {
        return false;
    }
    if loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
        return false;
    }

    let outer_var = compute_outer_variant_locals(b, ba, lp_out, lp_in, inner_written);
    let init_loc = find_init_local_before_loop(
        b,
        lp_in.header,
        lp_in.ind_local,
        &lp_in.members,
        &ba.preds_off,
        &ba.preds,
    );
    let bound_is_var = lp_in.bound_local != ir::IR_NONE && outer_var[lp_in.bound_local as usize];
    let start_is_var = init_loc != ir::IR_NONE && outer_var[init_loc as usize];
    if !bound_is_var && !start_is_var {
        return false;
    }

    // Collect pure `index`/`at`/`get_unchecked` calls inside `lp_in`: record `(dest_local, arr_local)`.
    let mut idx_call_dst = Vector::<ir::LocalId>::new();
    let mut idx_call_arr = Vector::<ir::LocalId>::new();
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind == ir::TM_RETURN {
            return false;
        }
        // Disallow extra control-flow branches inside the body (only header exit switch allowed).
        if t.kind == ir::TM_SWITCH && blk as u32 != lp_in.header {
            return false;
        }
        if t.kind == ir::TM_CALL {
            if t.callee.node == ast::NODE_NONE || t.args_len < 2 || t.dests_len == 0 {
                return false;
            }
            let cn = def_callee_short_name(p, t.callee);
            if !is_pure_index_read_name(&cn) {
                return false;
            }
            let recv = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
            let idx_loc = unwrap_local_in_block(b, b.oper_arg(t.args_start as usize + 1), blk as u32, 0);
            if recv == ir::IR_NONE || outer_written[recv as usize] || idx_loc != lp_in.ind_local {
                return false;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            if dp != ir::IR_NONE {
                idx_call_dst.push(b.place(dp).base);
                idx_call_arr.push(recv);
            }
        }
    }

    // Check statements in non-header blocks of `lp_in`: find `acc = acc + arr[j]`, reject any other
    // arithmetic depending on outer-variant locals or non-additive reductions.
    let mut found_sum = false;
    let mut arr_loc = ir::IR_NONE;
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] || blk as u32 == lp_in.header {
            continue;
        }
        let bk = b.block(blk as u32);
        // Track locals within `blk` that hold `arr[j]` (either via `PJ_INDEX_OP` or deref of `idx_call_dst`).
        let mut elem_locs = Vector::<ir::LocalId>::new();
        let mut elem_arrs = Vector::<ir::LocalId>::new();
        for ci in 0..idx_call_dst.len() {
            elem_locs.push(idx_call_dst[ci]);
            elem_arrs.push(idx_call_arr[ci]);
        }

        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 {
                return false;
            }
            let dst = dpl.base;
            let rv = b.rvalue(st.rvalue);

            // Skip bounds-check intrinsics and `len` checks.
            if rv.kind == ir::RV_INTRINSIC || rv.kind == ir::RV_LEN || rv.kind == ir::RV_REF && rv.b == 0 {
                continue;
            }
            // Reject any read of an outer-variant local inside the body (except if `acc` itself is outer-variant).
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                let op = b.operand(rv.a);
                if op.kind != ir::OP_CONST {
                    let pl = b.place(op.data);
                    // Check direct slice/array indexing `a[j]` (`PJ_INDEX_OP`).
                    let mut is_elem_read = false;
                    let mut src_arr = ir::IR_NONE;
                    for pj in 0..pl.proj_len {
                        let pr = b.proj(pl.proj_start + pj);
                        if pr.kind == ir::PJ_INDEX_OP {
                            let ix = unwrap_local_in_block(b, pr.data, blk as u32, 0);
                            if ix == lp_in.ind_local && !outer_written[pl.base as usize] {
                                is_elem_read = true;
                                src_arr = pl.base;
                            }
                        }
                    }
                    if !is_elem_read {
                        for ei in 0..elem_locs.len() {
                            if pl.base == elem_locs[ei] {
                                is_elem_read = true;
                                src_arr = elem_arrs[ei];
                                break;
                            }
                        }
                    }
                    if is_elem_read {
                        elem_locs.push(dst);
                        elem_arrs.push(src_arr);
                    } else if place_uses_any(b, op.data, &outer_var) {
                        return false;
                    }
                }
                continue;
            }
            if rv.kind == ir::RV_BINARY {
                // Allow loop induction increment `j = j + 1`.
                if rv.c == tt::TokenType::Plus as u8 {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                    if la == lp_in.ind_local || lb == lp_in.ind_local {
                        continue;
                    }
                    // Check `acc = acc + elem` or `acc = elem + acc` (possibly via temp written back to `acc`).
                    let mut elem_arr = ir::IR_NONE;
                    let mut acc_loc = ir::IR_NONE;
                    for ei in 0..elem_locs.len() {
                        if lb == elem_locs[ei] && la != ir::IR_NONE {
                            elem_arr = elem_arrs[ei];
                            acc_loc = la;
                            break;
                        }
                        if la == elem_locs[ei] && lb != ir::IR_NONE {
                            elem_arr = elem_arrs[ei];
                            acc_loc = lb;
                            break;
                        }
                    }
                    if elem_arr != ir::IR_NONE && (dst == acc_loc || b.local(dst).name_len == 0) {
                        found_sum = true;
                        arr_loc = elem_arr;
                        continue;
                    }
                }
                // Any other binary op (e.g. `*`, `%`, `^`, bitwise) disqualifies pure prefix-sum.
                return false;
            }
        }
    }

    if !found_sum || arr_loc == ir::IR_NONE {
        return false;
    }
    let aname = local_name_text(b, src, arr_loc);
    *out_arr_name = if aname.len() != 0 {
        aname
    } else {
        String::from_str("arr")
    };
    return true;
}

fn collect_rewrite_suggestions(
    p: &loader::Package,
    keep: &irl::Keep,
    fns: &Vector<FnRecord>,
    ranked: &Vector<usize>,
    analyses: &Vector<BodyAnalysis>,
    edges: &Vector<CallEdge>,
    comp: &Vector<u32>,
    def_to_fn: &Map<u64, usize>,
    mod_lines: &Vector<Vector<u32>>,
    include_std: bool,
) Vector<RewriteSuggestion> {
    let mut out = Vector::<RewriteSuggestion>::new();
    let max_total: usize = if include_std {
        4096
    } else {
        2048
    };

    for ri in 0..ranked.len() {
        let fi = ranked[ri];
        let f = fns.at(fi);
        if !visible_fn(f, include_std) || f.nb == 0 || f.nb > 8000 {
            continue;
        }
        let ki = f.kept_idx;
        let b = &keep.kept.at(ki).body;
        let ba = analyses.at(fi);
        let m = b.owner.module;
        let md = p.modules.at(m as usize);
        let src = md.source.as_str();
        let ml = mod_lines.at(m as usize);
        let fn_src_line = source_line_text(ml, src, f.line);
        let (fn_col, fn_slen) = span_col_and_len(ml, src, f.line, tok::Span {});
        let mut fn_sugs: usize = 0;

        // Detector B1: Exact O(log n) matrix exponentiation for pure 1-arg linear recurrences (O(b^n) -> O(log n)).
        // Detector B2: General pure branching recursion -> memoization / bottom-up DP (O(b^n) -> O(n) or O(n^2)).
        if f.recursion == REC_BRANCH && f.is_pure && b.args >= 1 {
            let mut lin_ord: u64 = 0;
            if is_pure_linear_recurrence(b, src, f, edges, fi, &mut lin_ord) {
                let after_poly = Poly::log_n().scale(lin_ord * lin_ord * lin_ord);
                let bef_bo = f.incl_poly.format_big_o();
                let aft_bo = after_poly.format_big_o();
                let bef_full = f.incl_poly.format_full();
                let aft_full = after_poly.format_full();
                out.push(
                    RewriteSuggestion {
                        kind: "matrix-exponentiation",
                        reduction: "order",
                        confidence: "exact",
                        fn_idx: fi,
                        file: f.file.clone(),
                        line: f.line,
                        col: fn_col,
                        span_len: fn_slen,
                        loop_line: f.line,
                        callee_symbol: String::new(),
                        before_big_o: bef_bo.clone(),
                        after_big_o: aft_bo.clone(),
                        before_full: bef_full,
                        after_full: aft_full,
                        runtime_execs: f.rt_calls,
                        summary: format(
                            "{} is a pure order-{} linear recurrence ({} -> {})",
                            f.name.as_str(),
                            lin_ord,
                            bef_bo.as_str(),
                            aft_bo.as_str(),
                        ),
                        rewrite: format(
                            "Replace {} with {}x{} matrix exponentiation / fast doubling (O(log n) time, O(1) space)",
                            f.name.as_str(),
                            lin_ord,
                            lin_ord,
                        ),
                        src_line: fn_src_line.clone(),
                        loop_src_line: String::new(),
                        primary_label: format("pure order-{} linear recurrence ({})", lin_ord, bef_bo.as_str()),
                        loop_label: String::new(),
                        diff_lines: Vector::<String>::new(),
                        rank_score: f.incl_poly.asymptotic_rank(),
                    },
                );
                fn_sugs += 1;
            } else {
                let vn = Poly::var_n();
                let after_poly = if b.args >= 2 {
                    Poly::constant(f.nb as u64).mul(&vn).mul(&vn)
                } else {
                    Poly::constant(f.nb as u64).mul(&vn)
                };
                let bef_bo = f.incl_poly.format_big_o();
                let aft_bo = after_poly.format_big_o();
                let bef_full = f.incl_poly.format_full();
                let aft_full = after_poly.format_full();
                out.push(
                    RewriteSuggestion {
                        kind: "memoize-recursion",
                        reduction: "order",
                        confidence: "advisory",
                        fn_idx: fi,
                        file: f.file.clone(),
                        line: f.line,
                        col: fn_col,
                        span_len: fn_slen,
                        loop_line: f.line,
                        callee_symbol: String::new(),
                        before_big_o: bef_bo.clone(),
                        after_big_o: aft_bo.clone(),
                        before_full: bef_full,
                        after_full: aft_full,
                        runtime_execs: f.rt_calls,
                        summary: format(
                            "{} is pure branching recursion ({} -> {})",
                            f.name.as_str(),
                            bef_bo.as_str(),
                            aft_bo.as_str(),
                        ),
                        rewrite: format(
                            "Memoize {} by its parameter (Vector/Map cache) or convert to a bottom-up loop",
                            f.name.as_str(),
                        ),
                        src_line: fn_src_line.clone(),
                        loop_src_line: String::new(),
                        primary_label: format("pure branching recursion ({})", bef_bo.as_str()),
                        loop_label: String::new(),
                        diff_lines: Vector::<String>::new(),
                        rank_score: f.incl_poly.asymptotic_rank(),
                    },
                );
                fn_sugs += 1;
            }
        }

        // Detector B3: Factorial recursion O(n!) -> Held-Karp bitmask DP O(n^2 * 2^n) / Hungarian O(n^3).
        if f.recursion == REC_FACTORIAL && fn_sugs < 8 {
            let vn = Poly::var_n();
            let after_poly = Poly::exp_n(2).mul(&vn).mul(&vn);
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let rw = if f.rec_has_bitmask {
                format(
                    "Memoize {} over (visited_mask, current_index) in a 2^n * n Held-Karp DP table (O(n!) -> O(n^2 * 2^n))",
                    f.name.as_str(),
                )
            } else {
                format(
                    "Replace factorial recursion in {} with Held-Karp bitmask DP (O(n^2 * 2^n)), Hungarian matching (O(n^3)), or branch-and-bound pruning",
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: "bitmask-dp",
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} has factorial recursion ({} -> {})",
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("factorial recursion ({})", bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        // Detector B4: Super-exponential O(n^n) recursion -> memoization / DP over (depth, state).
        if f.recursion == REC_SUPER_EXP && fn_sugs < 8 {
            let vn = Poly::var_n();
            let after_poly = vn.mul(&vn);
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let skind: str<'static> = if f.is_pure {
                "memoize-recursion"
            } else {
                "prune-backtracking"
            };
            let rw = if f.is_pure {
                format(
                    "Memoize {} over (depth, state) in an O(n^2) DP table instead of exploring all n^n tuples",
                    f.name.as_str(),
                )
            } else {
                format(
                    "Replace full-width O(n^n) recursion in {} with memoized DP over (depth, state) or constraint pruning",
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: skind,
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} has super-exponential recursion ({} -> {})",
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("super-exponential recursion ({})", bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        // Detector B5: Constant-bounded loop recursion O(K^n) -> memoization / DP O(n).
        if f.recursion == REC_IN_LOOP_CONST && fn_sugs < 8 {
            let after_poly = Poly::var_n().scale(
                if f.rec_branch_factor >= 2 {
                    f.rec_branch_factor
                } else {
                    2u64
                },
            );
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let skind: str<'static> = if f.is_pure {
                "memoize-recursion"
            } else {
                "prune-backtracking"
            };
            let rw = if f.is_pure {
                format(
                    "Memoize {} by its state parameter or convert to bottom-up DP ({} -> {})",
                    f.name.as_str(),
                    bef_bo.as_str(),
                    aft_bo.as_str(),
                )
            } else {
                format(
                    "Add branch-and-bound pruning, visited memo table, or bottom-up DP to reduce {} recursion in {}",
                    bef_bo.as_str(),
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: skind,
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} branches {}x per level inside a constant loop ({} -> {})",
                        f.name.as_str(),
                        f.rec_branch_factor,
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("{}x branching in constant loop ({})", f.rec_branch_factor, bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        if ba.loops.len() == 0 {
            continue;
        }

        // Precompute written-local bitsets for every natural loop of `f`.
        let nloops = ba.loops.len();
        let mut loop_written = Vector::<Vector<bool>>::with_capacity(nloops);
        for li in 0..nloops {
            loop_written.push(compute_loop_written(p, b, &ba.loops.at(li).members, fns, def_to_fn));
        }

        // Track edges already handled by Detector A so Detector C does not duplicate them.
        let mut hoisted_edge = Vector::<bool>::new();
        hoisted_edge.resize_default(f.out_edges.len());

        // Detector A: Hoist loop-invariant pure calls out of enclosing natural loops.
        for j in 0..f.out_edges.len() {
            if fn_sugs >= 8 {
                break;
            }
            let ei = f.out_edges[j];
            let e = edges.at(ei);
            if e.loop_depth == 0 || e.caller == e.callee {
                continue;
            }
            let callee = fns.at(e.callee);
            if !callee.is_pure {
                continue;
            }
            let t = b.block(e.block).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            // Skip trivial 1-2 block O(1) std field getters (`Vector::len`, `Slice::is_empty`, etc.).
            if callee.pkg_kind == PKG_STD && callee.incl_poly.is_const_order() && callee.nb <= 2 {
                let short_c = def_callee_short_name(p, t.callee);
                if is_trivial_std_getter(&short_c) {
                    continue;
                }
            }
            // Reject any call taking a mutable reference/pointer argument.
            let mut has_mut_arg = false;
            for ai in 0..t.args_len {
                let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                if operand_is_mut_ref(b, op_id, e.block) {
                    has_mut_arg = true;
                    break;
                }
            }
            if has_mut_arg {
                continue;
            }

            // Check invariance against each enclosing natural loop separately.
            let mut hoisted_mult = Poly::constant(1);
            let mut hoisted_any = false;
            let mut all_hoists_uncond = true;
            let mut outer_hoist_line: u32 = e.line;
            for li in 0..nloops {
                let lp = ba.loops.at(li);
                if !lp.members[e.block as usize] {
                    continue;
                }
                let wr = loop_written.at(li);
                let mut all_inv = true;
                for ai in 0..t.args_len {
                    let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                    if !operand_is_invariant(b, op_id, e.block, wr, 0) {
                        all_inv = false;
                        break;
                    }
                }
                if all_inv {
                    hoisted_any = true;
                    if !block_is_unconditional_in_loop(b, lp, e.block as usize) {
                        all_hoists_uncond = false;
                    }
                    let hl = ba.blk_line[lp.header as usize];
                    if hl < outer_hoist_line {
                        outer_hoist_line = hl;
                    }
                } else {
                    let lf = loop_factor_poly(lp);
                    hoisted_mult = hoisted_mult.mul(&lf);
                }
            }
            if !hoisted_any {
                continue;
            }
            if hoisted_mult.asymptotic_rank() >= e.site_mult.asymptotic_rank() {
                continue;
            }

            // Hoisting an O(1) callee out of a loop NEVER lowers asymptotic order (the loop itself
            // still runs O(n) iterations). For recursive SCCs, compare the call site's own cost
            // rather than dropping intra-SCC recursion in `recompute_incl_with_edge`.
            let old_site = e.site_mult.mul_interproc(&callee.incl_poly);
            let new_site = hoisted_mult.mul_interproc(&callee.incl_poly);
            let mut red: str<'static> = "coefficient";
            let mut bef_poly = f.incl_poly.clone_poly();
            let mut aft_poly = poly_reduce_coeff(&f.incl_poly, &e.site_mult, 1);
            if !callee.incl_poly.is_const_order() {
                if f.recursion == REC_NONE {
                    let empty_p = Poly::zero();
                    let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &hoisted_mult, null, &empty_p);
                    if after_incl.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        red = "order";
                        aft_poly = after_incl;
                    } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                        red = "order";
                        bef_poly = old_site.clone_poly();
                        aft_poly = new_site.clone_poly();
                    } else {
                        aft_poly = after_incl;
                    }
                } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                    red = "order";
                    bef_poly = old_site.clone_poly();
                    aft_poly = new_site.clone_poly();
                }
            }
            // Never suggest hoisting a conditionally-guarded O(1) call across its branch guard:
            // the guard may protect a precondition and hoisting wastes work on cold paths.
            if !all_hoists_uncond && red != "order" {
                continue;
            }
            hoisted_edge.set(j, true);

            let call_snip = span_snippet(src, t.span, 64);
            let expr_str = if call_snip.len() != 0 {
                call_snip
            } else {
                format("{}(...)", callee.name.as_str())
            };
            let guard_note = if !all_hoists_uncond {
                " (call is inside a branch guard: cache lazily or verify guard preconditions before hoisting)"
            } else if callee.is_const_fn {
                ""
            } else {
                " (guard with loop condition if 0 trips possible)"
            };
            let conf: str<'static> = if all_hoists_uncond {
                "exact"
            } else {
                "advisory"
            };
            let rt_execs = if e.runtime_calls > 0 {
                e.runtime_calls
            } else if f.rt_obs_max_trips > 0 {
                f.rt_obs_max_trips
            } else {
                0u64
            };
            let bef_bo = bef_poly.format_big_o();
            let aft_bo = aft_poly.format_big_o();
            let bef_full = bef_poly.format_full();
            let aft_full = aft_poly.format_full();
            let s_line_txt = source_line_text(ml, src, e.line);
            let l_line_txt = if outer_hoist_line != e.line {
                source_line_text(ml, src, outer_hoist_line)
            } else {
                String::new()
            };
            let (scol, slen) = span_col_and_len(ml, src, e.line, t.span);
            let mut dlines = Vector::<String>::new();
            if all_hoists_uncond {
                let lws = line_leading_ws(
                    if l_line_txt.len() != 0 {
                        l_line_txt.as_str()
                    } else {
                        s_line_txt.as_str()
                    },
                );
                dlines.push(format("{}+{}let _hoisted = {};", outer_hoist_line, lws, expr_str.as_str()));
                if l_line_txt.len() != 0 {
                    dlines.push(format("{}|{}", outer_hoist_line, l_line_txt.as_str()));
                }
                let repl_ln = replace_span_in_line(&s_line_txt, scol, slen, "_hoisted");
                if repl_ln.len() != 0 && repl_ln != s_line_txt {
                    if outer_hoist_line != e.line && e.line > outer_hoist_line + 1 {
                        dlines.push(String::from_str("..."));
                    }
                    dlines.push(format("{}-{}", e.line, s_line_txt.as_str()));
                    dlines.push(format("{}+{}", e.line, repl_ln.as_str()));
                }
            }
            out.push(
                RewriteSuggestion {
                    kind: "hoist-invariant-call",
                    reduction: red,
                    confidence: conf,
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    col: scol,
                    span_len: slen,
                    loop_line: outer_hoist_line,
                    callee_symbol: callee.symbol.clone(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: bef_full,
                    after_full: aft_full,
                    runtime_execs: rt_execs,
                    summary: format(
                        "hoist pure loop-invariant call {} in {} ({} -> {})",
                        callee.name.as_str(),
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: format(
                        "let _hoisted = {}; // move before loop at line {}{}",
                        expr_str.as_str(),
                        outer_hoist_line,
                        guard_note,
                    ),
                    src_line: s_line_txt,
                    loop_src_line: l_line_txt,
                    primary_label: format(
                        "pure {} call with loop-invariant arguments",
                        callee.incl_poly.format_big_o().as_str(),
                    ),
                    loop_label: format("enclosing loop (depth {})", e.loop_depth),
                    diff_lines: dlines,
                    rank_score: old_site.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        // Detector C: Repeated linear lookup in a loop with loop-variant needle -> index into Set/Map.
        for j in 0..f.out_edges.len() {
            if fn_sugs >= 8 {
                break;
            }
            if hoisted_edge[j] {
                continue;
            }
            let ei = f.out_edges[j];
            let e = edges.at(ei);
            if e.loop_depth == 0 || e.site_mult.is_const_order() || e.caller == e.callee {
                continue;
            }
            let callee = fns.at(e.callee);
            let cdom = callee.incl_poly.dominant();
            if callee.recursion != REC_NONE || cdom.nn_deg > 0 || cdom.fact_deg > 0 || cdom.exp_base >= 2 || cdom.deg != 1 {
                continue;
            }
            // Never suggest indexing an already-indexed associative container or a string substring scan.
            if is_assoc_container_file(&callee.file) || is_str_file(&callee.file) {
                continue;
            }
            // Only suggest indexing a non-std O(n) callee into a Map/Set when it is a pure
            // query/lookup (not a mutating builder like `copy_unrolled` or an OS syscall like `fs::stat`).
            if !callee.is_pure && !is_linear_lookup_name(&callee.name) {
                continue;
            }
            let c1 = Poly::constant(2);
            let setup = callee.incl_poly.clone_poly();
            let old_site = e.site_mult.mul_interproc(&callee.incl_poly);
            let new_site = e.site_mult.mul_interproc(&c1).add(&setup);
            let mut bef_poly = f.incl_poly.clone_poly();
            let mut aft_poly = new_site.clone_poly();
            if f.recursion == REC_NONE {
                let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &e.site_mult, &c1, &setup);
                if after_incl.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                    aft_poly = after_incl;
                } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                    bef_poly = old_site.clone_poly();
                    aft_poly = new_site.clone_poly();
                } else {
                    continue;
                }
            } else {
                if new_site.asymptotic_rank() >> 32 >= old_site.asymptotic_rank() >> 32 {
                    continue;
                }
                bef_poly = old_site.clone_poly();
                aft_poly = new_site.clone_poly();
            }
            let bef_bo = bef_poly.format_big_o();
            let aft_bo = aft_poly.format_big_o();
            let bef_full = bef_poly.format_full();
            let aft_full = aft_poly.format_full();
            let mut outer_line = e.line;
            for li in 0..nloops {
                if ba.loops.at(li).members[e.block as usize] {
                    let hl = ba.blk_line[ba.loops.at(li).header as usize];
                    if hl < outer_line {
                        outer_line = hl;
                    }
                }
            }
            let t = b.block(e.block).term;
            let s_line_txt = source_line_text(ml, src, e.line);
            let l_line_txt = if outer_line != e.line {
                source_line_text(ml, src, outer_line)
            } else {
                String::new()
            };
            let (scol, slen) = span_col_and_len(ml, src, e.line, t.span);
            out.push(
                RewriteSuggestion {
                    kind: "index-linear-lookup",
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    col: scol,
                    span_len: slen,
                    loop_line: outer_line,
                    callee_symbol: callee.symbol.clone(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: bef_full,
                    after_full: aft_full,
                    runtime_execs: e.runtime_calls,
                    summary: format(
                        "replace {} call to {} inside loop with indexed lookup ({} -> {})",
                        callee.incl_poly.format_big_o().as_str(),
                        callee.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: format(
                        "Build a Map/Set (or sort + binary search) before loop at line {}, then query in O(1)/O(log n)",
                        outer_line,
                    ),
                    src_line: s_line_txt,
                    loop_src_line: l_line_txt,
                    primary_label: format("O(n) call repeated on every iteration"),
                    loop_label: format("enclosing loop (depth {})", e.loop_depth),
                    diff_lines: Vector::<String>::new(),
                    rank_score: old_site.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        // Nested-loop structural order reductions:
        //   - Exact submask-iteration (O(4^n) -> O(3^n)) when nested 0..(1 << n) filters `(m2 & m1) == m2`
        //   - Advisory SOS DP (O(3^n) / O(4^n) -> O(n * 2^n))
        //   - Advisory meet-in-the-middle (O(2^n) -> O(2^(n/2))) for single 0..(1 << n) loops
        //   - Exact hoist-invariant-loop (O(n^k) -> O(n^(k-1))) for loop-independent inner loops
        //   - Exact prefix-sum (O(n^k) -> O(n^(k-1))) for pure range-sum inner loops
        let mut inner_handled = Vector::<bool>::new();
        inner_handled.resize_default(nloops);
        let mut emitted_sos = false;
        let mut emitted_mitm = false;

        for li in 0..nloops {
            if fn_sugs >= 8 {
                break;
            }
            let lp_in = ba.loops.at(li);
            if lp_in.kind == LOOP_CONST {
                continue;
            }
            let in_line = ba.blk_line[lp_in.header as usize];
            let in_rt = if f.rt_exact_blocks && lp_in.header as usize < f.rt_block_counts.len() {
                f.rt_block_counts[lp_in.header as usize]
            } else {
                0u64
            };

            // Find an enclosing non-const outer loop `lp_out` (preferring immediate/innermost encloser).
            let mut best_out: i64 = -1;
            let mut best_out_size: usize = ba.nb + 1;
            for lj in 0..nloops {
                if lj == li {
                    continue;
                }
                let lp_out = ba.loops.at(lj);
                if lp_out.kind == LOOP_CONST || !lp_out.members[lp_in.header as usize] {
                    continue;
                }
                let mut sz: usize = 0;
                for bk_i in 0..ba.nb {
                    if lp_out.members[bk_i] {
                        sz += 1;
                    }
                }
                if sz < best_out_size {
                    best_out_size = sz;
                    best_out = lj as i64;
                }
            }

            if best_out >= 0 {
                let out_idx = best_out as usize;
                let lp_out = ba.loops.at(out_idx);
                let out_line = ba.blk_line[lp_out.header as usize];

                // G1: Nested LOOP_EXP2 inside LOOP_EXP2 -> exact submask-iteration (O(4^n) -> O(3^n)) and/or SOS DP.
                if lp_out.kind == LOOP_EXP2 && lp_in.kind == LOOP_EXP2 {
                    inner_handled.set(li, true);
                    if loop_has_submask_guard(b, ba, lp_in, lp_out.ind_local, lp_in.ind_local) {
                        let after_p = poly_replace_exp_base(&f.incl_poly, 4, 3);
                        let m1n = local_name_text(b, src, lp_out.ind_local);
                        let m2n = local_name_text(b, src, lp_in.ind_local);
                        let m1s = if m1n.len() != 0 {
                            m1n.as_str()
                        } else {
                            "mask"
                        };
                        let m2s = if m2n.len() != 0 {
                            m2n.as_str()
                        } else {
                            "sub"
                        };
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        let iws = line_leading_ws(&s_line_txt);
                        let mut dlines = Vector::<String>::new();
                        if s_line_txt.len() != 0 {
                            dlines.push(format("{}-{}", in_line, s_line_txt.as_str()));
                        }
                        dlines.push(
                            format(
                                "{}+{}let mut {} = {}; while {} > 0 {{ ...; {} = ({} - 1) & {}; }}",
                                in_line,
                                iws,
                                m2s,
                                m1s,
                                m2s,
                                m2s,
                                m2s,
                                m1s,
                            ),
                        );
                        out.push(
                            RewriteSuggestion {
                                kind: "submask-iteration",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "replace inner 0..(1<<n) submask filter in {} with direct submask loop ({} -> {})",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "let mut {} = {}; while {} > 0 {{ ...; {} = ({} - 1) & {}; }} // replace inner loop at line {}",
                                    m2s,
                                    m1s,
                                    m2s,
                                    m2s,
                                    m2s,
                                    m1s,
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("scans all 2^n masks and filters for submasks"),
                                loop_label: String::from_str("outer 0..(1<<n) bitmask loop"),
                                diff_lines: dlines,
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                    }
                    if !emitted_sos && fn_sugs < 8 && !loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
                        let vn = Poly::var_n();
                        let after_p = Poly::exp_n(2).mul(&vn);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "nested bitmask loops in {} ({} -> {} via SOS DP)",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "If loop at line {} folds associative values over submasks, replace with Sum-over-Subsets DP: `for bit in 0..n {{ for mask in 0..(1 << n) {{ if (mask & (1 << bit)) != 0 {{ dp[mask] += dp[mask ^ (1 << bit)]; }} }} }}`",
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner 0..(1<<n) loop"),
                                loop_label: String::from_str("outer 0..(1<<n) loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        emitted_sos = true;
                        fn_sugs += 1;
                    }
                    continue;
                }

                // G2: Submask loop inside 0..(1 << n) (O(3^n)) -> advisory SOS DP (O(n * 2^n)).
                if lp_out.kind == LOOP_EXP2 && lp_in.kind == LOOP_SUBMASK && lp_in.submask_of == lp_out.ind_local {
                    inner_handled.set(li, true);
                    if !emitted_sos && !loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
                        let vn = Poly::var_n();
                        let after_p = Poly::exp_n(2).mul(&vn);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "submask enumeration in {} ({} -> {} via SOS DP)",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "If submask loop at line {} computes an associative sum/min/max over dp[sub], use Sum-over-Subsets (SOS) DP (O(3^n) -> O(n * 2^n))",
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner submask loop (total O(3^n))"),
                                loop_label: String::from_str("outer 0..(1<<n) loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        emitted_sos = true;
                        fn_sugs += 1;
                    }
                    continue;
                }

                // G3: Exact loop-independent inner loop hoisting (O(n^k) -> O(n^(k-1))).
                if !inner_handled[li] && check_invariant_inner_loop(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    lp_out,
                    lp_in,
                    loop_written.at(li),
                ) {
                    let after_p = if lp_out.kind == LOOP_EXP2 {
                        poly_replace_exp_base(&f.incl_poly, f.incl_poly.dominant().exp_base, 0)
                    } else {
                        poly_div_n(&f.incl_poly)
                    };
                    if after_p.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        inner_handled.set(li, true);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "hoist-invariant-loop",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "hoist loop-independent inner loop in {} ({} -> {})",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "Move inner loop at line {} before outer loop at line {} (reads zero outer-loop variables)",
                                    in_line,
                                    out_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner loop reads no outer-loop variables"),
                                loop_label: String::from_str("outer loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                        continue;
                    }
                }

                // G4: Exact prefix-sum reduction (O(n^k) -> O(n^(k-1))) for pure inner range-sum loops.
                let mut arr_name = String::new();
                if !inner_handled[li] && check_prefix_sum_loop(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    lp_out,
                    lp_in,
                    loop_written.at(out_idx),
                    loop_written.at(li),
                    src,
                    &mut arr_name,
                ) {
                    let after_p = poly_div_n(&f.incl_poly);
                    if after_p.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        inner_handled.set(li, true);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "prefix-sum",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "replace inner range-sum loop over `{}` in {} with prefix sums ({} -> {})",
                                    arr_name.as_str(),
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "Precompute `pref[k + 1] = pref[k] + {}[k]` once in O(n) before loop at line {}, then replace loop at line {} with `pref[hi] - pref[lo]`",
                                    arr_name.as_str(),
                                    out_line,
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: format("O(n) range sum over immutable `{}`", arr_name.as_str()),
                                loop_label: String::from_str("enclosing loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                        continue;
                    }
                }
            }

            // G5: Single 0..(1 << n) loop (O(2^n) or O(n * 2^n)) -> advisory meet-in-the-middle / value DP.
            if !emitted_mitm && lp_in.kind == LOOP_EXP2 && fn_sugs < 8 {
                let dom = f.incl_poly.dominant();
                if dom.nn_deg == 0 && dom.fact_deg == 0 && dom.exp_base == 2 && !loop_has_impure_call(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    &lp_in.members,
                ) {
                    let bef_bo = f.incl_poly.format_big_o();
                    let aft_bo = if dom.deg == 0 {
                        String::from_str("O(2^(n/2))")
                    } else if dom.deg == 1 {
                        String::from_str("O(n * 2^(n/2))")
                    } else {
                        format("O(n^{} * 2^(n/2))", dom.deg)
                    };
                    let aft_full = if dom.deg == 0 {
                        String::from_str("2^(n/2)")
                    } else if dom.deg == 1 {
                        String::from_str("n*2^(n/2)")
                    } else {
                        format("n^{}*2^(n/2)", dom.deg)
                    };
                    let s_line_txt = source_line_text(ml, src, in_line);
                    let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                    out.push(
                        RewriteSuggestion {
                            kind: "meet-in-the-middle",
                            reduction: "order",
                            confidence: "advisory",
                            fn_idx: fi,
                            file: f.file.clone(),
                            line: in_line,
                            col: scol,
                            span_len: slen,
                            loop_line: in_line,
                            callee_symbol: String::new(),
                            before_big_o: bef_bo.clone(),
                            after_big_o: aft_bo.clone(),
                            before_full: f.incl_poly.format_full(),
                            after_full: aft_full,
                            runtime_execs: in_rt,
                            summary: format(
                                "exponential subset loop 0..(1<<n) in {} ({} -> {})",
                                f.name.as_str(),
                                bef_bo.as_str(),
                                aft_bo.as_str(),
                            ),
                            rewrite: format(
                                "Split the n items into two halves of n/2 at line {} (meet-in-the-middle: {}) or use value-indexed DP (O(n * W)) if sums are bounded",
                                in_line,
                                aft_bo.as_str(),
                            ),
                            src_line: s_line_txt,
                            loop_src_line: String::new(),
                            primary_label: String::from_str("enumerates all 2^n subsets"),
                            loop_label: String::new(),
                            diff_lines: Vector::<String>::new(),
                            rank_score: f.incl_poly.asymptotic_rank(),
                        },
                    );
                    emitted_mitm = true;
                    fn_sugs += 1;
                }
            }
        }

        // Scan per-loop patterns: std linear lookup, container preallocation, double map lookup,
        // loop-invariant division/remainder, and unproven hot bounds checks.
        for li in 0..nloops {
            if fn_sugs >= 8 {
                break;
            }
            let lp = ba.loops.at(li);
            if lp.kind == LOOP_CONST {
                continue;
            }
            let wr = loop_written.at(li);
            let hline = ba.blk_line[lp.header as usize];
            let lmult = loop_factor_poly(lp);
            let l_line_txt_hdr = source_line_text(ml, src, hline);

            // Check if this loop corresponds to a `RangeLoop` with an explicit bound.
            let mut has_range = false;
            let mut range_bound_str = String::new();
            for ri in 0..b.ranges.len() {
                let rl = b.ranges.at(ri);
                if rl.head == lp.header {
                    has_range = true;
                    if rl.end_k != ir::IR_NONE {
                        let mut ev: i64 = 0;
                        if b.constant(rl.end_k).int_value(src, &mut ev) && ev > 0 {
                            range_bound_str = format("{}", ev);
                        }
                    } else if rl.end_pl != ir::IR_NONE {
                        let epl = b.place(rl.end_pl);
                        let nm = local_name_text(b, src, epl.base);
                        if nm.len() != 0 {
                            range_bound_str = nm;
                        }
                    }
                    break;
                }
            }
            if has_range && range_bound_str.len() == 0 {
                range_bound_str = extract_range_bound_from_line(&l_line_txt_hdr);
            }

            let mut prealloc_seen = Vector::<ir::LocalId>::new();
            let mut contains_recv = Vector::<ir::LocalId>::new();
            let mut contains_key = Vector::<ir::LocalId>::new();
            let mut contains_line = Vector::<u32>::new();
            let mut emitted_dedup = false;
            let mut emitted_inv_expr = false;
            let mut emitted_bounds = false;
            let mut emitted_std_scan = false;

            for blk in 0..ba.nb {
                if !lp.members[blk] || ba.cold[blk] || fn_sugs >= 8 {
                    continue;
                }
                let bk = b.block(blk as u32);
                let blk_rt = if f.rt_exact_blocks && blk < f.rt_block_counts.len() {
                    f.rt_block_counts[blk]
                } else {
                    0u64
                };

                // Detector F1 & F2: Inspect block statements for loop-invariant div/rem and unproven IN_BOUNDS.
                for k in 0..bk.stmt_len {
                    let st = b.stmt(bk.stmt_start + k);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let rv = b.rvalue(st.rvalue);
                    // F1: Loop-invariant division/remainder (`/` or `%`) with at least one non-const operand.
                    // Never hoist a trapping `/` or `%` across a branch guard inside the loop (the
                    // guard may establish `divisor != 0`, e.g. `if i == pack_ld { j % pack_lanes }`).
                    if !emitted_inv_expr && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Slash as u8 || rv.c == tt::TokenType::Percent as u8) && is_innermost_loop_for_block(
                        ba,
                        li,
                        blk,
                    ) && block_is_unconditional_in_loop(b, lp, blk) {
                        let opa = b.operand(rv.a);
                        let opb = b.operand(rv.b);
                        let both_const = opa.kind == ir::OP_CONST && opb.kind == ir::OP_CONST;
                        if !both_const && operand_is_invariant(b, rv.a, blk as u32, wr, 0) && operand_is_invariant(
                            b,
                            rv.b,
                            blk as u32,
                            wr,
                            0,
                        ) {
                            let sline = if st.span.end > st.span.start {
                                span_line(ml, src.len(), st.span)
                            } else {
                                ba.blk_line[blk]
                            };
                            let snip = span_snippet(src, st.span, 56);
                            let expr_s = if snip.len() != 0 {
                                snip
                            } else {
                                String::from_str("<invariant div/rem>")
                            };
                            let mut div_c: i64 = 0;
                            let safe_const_div = operand_const_int(b, src, rv.b, blk as u32, &mut div_c) && div_c != 0 && div_c != -1;
                            let div_note = if safe_const_div {
                                ""
                            } else {
                                " (ensure divisor != 0 if loop may execute 0 times)"
                            };
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, st.span);
                            let lws = line_leading_ws(
                                if l_line_txt.len() != 0 {
                                    l_line_txt.as_str()
                                } else {
                                    s_line_txt.as_str()
                                },
                            );
                            let mut dlines = Vector::<String>::new();
                            dlines.push(format("{}+{}let _inv = {};", hline, lws, expr_s.as_str()));
                            if l_line_txt.len() != 0 {
                                dlines.push(format("{}|{}", hline, l_line_txt.as_str()));
                            }
                            let repl_ln = replace_span_in_line(&s_line_txt, scol, slen, "_inv");
                            if repl_ln.len() != 0 && repl_ln != s_line_txt {
                                if hline != sline && sline > hline + 1 {
                                    dlines.push(String::from_str("..."));
                                }
                                dlines.push(format("{}-{}", sline, s_line_txt.as_str()));
                                dlines.push(format("{}+{}", sline, repl_ln.as_str()));
                            }
                            out.push(
                                RewriteSuggestion {
                                    kind: "hoist-invariant-expr",
                                    reduction: "coefficient",
                                    confidence: "exact",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bo.clone(),
                                    after_big_o: bo,
                                    before_full: f.incl_poly.format_full(),
                                    after_full: after_p.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "hoist loop-invariant division/remainder in {} (-1 expensive op/iter)",
                                        f.name.as_str(),
                                    ),
                                    rewrite: format(
                                        "let _inv = {}; // move before loop at line {}{}",
                                        expr_s.as_str(),
                                        hline,
                                        div_note,
                                    ),
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: String::from_str("loop-invariant div/rem recomputed every iteration"),
                                    loop_label: String::from_str("enclosing loop"),
                                    diff_lines: dlines,
                                    rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                },
                            );
                            emitted_inv_expr = true;
                            fn_sugs += 1;
                        }
                    }
                    // F2: Unproven bounds check (`IN_BOUNDS` / `IN_RANGE_BOUNDS`) inside loop.
                    if !emitted_bounds && rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS) {
                        let sline = if st.span.end > st.span.start {
                            span_line(ml, src.len(), st.span)
                        } else {
                            ba.blk_line[blk]
                        };
                        let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1);
                        let bo = f.incl_poly.format_big_o();
                        let s_line_txt = source_line_text(ml, src, sline);
                        let l_line_txt = if hline != sline {
                            l_line_txt_hdr.clone()
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, sline, st.span);
                        out.push(
                            RewriteSuggestion {
                                kind: "discharge-bounds-check",
                                reduction: "coefficient",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: sline,
                                col: scol,
                                span_len: slen,
                                loop_line: hline,
                                callee_symbol: String::new(),
                                before_big_o: bo.clone(),
                                after_big_o: bo,
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: blk_rt,
                                summary: format(
                                    "unproven bounds check inside loop in {} (-1 branch/iter)",
                                    f.name.as_str(),
                                ),
                                rewrite: format(
                                    "Bound loop at line {} with `for i in 0..container.len()` or add `requires` so the prover eliminates IN_BOUNDS",
                                    hline,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("bounds check remains in post-opt loop"),
                                loop_label: String::from_str("enclosing loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                            },
                        );
                        emitted_bounds = true;
                        fn_sugs += 1;
                    }
                }

                // Call-based loop patterns (std linear lookup, preallocation, double map lookup).
                let t = bk.term;
                if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE {
                    continue;
                }
                let cname = def_callee_short_name(p, t.callee);
                let cs = cname.as_str();
                let sline = if t.span.end > t.span.start {
                    span_line(ml, src.len(), t.span)
                } else {
                    ba.blk_line[blk]
                };

                // Detector C (std linear scan): `slice/vec.contains(...)` / `find(...)` inside loop.
                // Exclude O(1)/O(log n) associative containers (`Set::contains`, `Map::contains`, `BitSet`, `BTree`)
                // and string substring scans (`str::contains`, `String::find`), which cannot become Set/Map lookups.
                let cfile = if t.callee.module as usize < p.modules.len() {
                    p.modules.at(t.callee.module as usize).file.as_str()
                } else {
                    ""
                };
                let is_assoc_container = is_assoc_container_file(cfile);
                if !emitted_std_scan && !is_assoc_container && !is_str_file(cfile) && is_linear_lookup_name(cs) && t.args_len >= 2 {
                    let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if r0 != ir::IR_NONE && !wr[r0 as usize] {
                        let vn = Poly::var_n();
                        let scan_cost = ba.blk_mult.at(blk).mul(&vn);
                        let mut bef_poly = f.incl_poly.add(&scan_cost);
                        let mut aft_poly = f.incl_poly.add(&vn);
                        if bef_poly.asymptotic_rank() >> 32 == aft_poly.asymptotic_rank() >> 32 {
                            // Unrelated higher-order loop dominates `f.incl_poly`: show the site's own order reduction.
                            bef_poly = scan_cost;
                            aft_poly = ba.blk_mult.at(blk).clone_poly();
                        }
                        if bef_poly.asymptotic_rank() >> 32 > aft_poly.asymptotic_rank() >> 32 {
                            let bef_bo = bef_poly.format_big_o();
                            let aft_bo = aft_poly.format_big_o();
                            let coll_name = local_name_text(b, src, r0);
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                            let rw_txt = if coll_name.len() != 0 {
                                format(
                                    "Index `{}` into a Set/Map before loop at line {} to turn O(n) `{}` into O(1)",
                                    coll_name.as_str(),
                                    hline,
                                    cs,
                                )
                            } else {
                                format(
                                    "Index the searched collection into a Set/Map before loop at line {} to turn O(n) lookup into O(1)",
                                    hline,
                                )
                            };
                            let plab = if coll_name.len() != 0 {
                                format("O(n) linear `{}` scan on `{}` per iteration", cs, coll_name.as_str())
                            } else {
                                format("O(n) linear `{}` scan per iteration", cs)
                            };
                            out.push(
                                RewriteSuggestion {
                                    kind: "index-linear-lookup",
                                    reduction: "order",
                                    confidence: "advisory",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bef_bo.clone(),
                                    after_big_o: aft_bo.clone(),
                                    before_full: bef_poly.format_full(),
                                    after_full: aft_poly.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "repeated linear `{}` lookup inside loop in {} ({} -> {})",
                                        cs,
                                        f.name.as_str(),
                                        bef_bo.as_str(),
                                        aft_bo.as_str(),
                                    ),
                                    rewrite: rw_txt,
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: plab,
                                    loop_label: String::from_str("enclosing loop"),
                                    diff_lines: Vector::<String>::new(),
                                    rank_score: bef_poly.asymptotic_rank(),
                                },
                            );
                            emitted_std_scan = true;
                            fn_sugs += 1;
                        }
                    }
                }

                // Detector D: Container growth (`push`/`push_str`/`insert`) inside an innermost counted RangeLoop.
                // Guard against:
                //   - outer loops (only suggest at the innermost loop enclosing the push)
                //   - containers declared inside the loop (cannot call `.reserve(...)` before the loop)
                //   - reused scratch containers cleared/truncated inside the loop
                //   - unknown loop bounds (never fabricate a nonexistent variable `n`)
                if has_range && range_bound_str.len() != 0 && is_push_grow_name(cs) && is_reservable_container_file(
                    cfile,
                ) && t.args_len >= 2 && is_innermost_loop_for_block(ba, li, blk) {
                    let recv = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if recv != ir::IR_NONE && local_defined_outside_loop(b, &lp.members, recv) && !container_cleared_in_loop(
                        p,
                        b,
                        &lp.members,
                        recv,
                    ) {
                        let vname = local_name_text(b, src, recv);
                        let mut seen = false;
                        for pi in 0..prealloc_seen.len() {
                            if prealloc_seen[pi] == recv {
                                seen = true;
                                break;
                            }
                        }
                        if !seen && vname.len() != 0 && !container_preallocated_outside_loop(p, b, &lp.members, recv) {
                            prealloc_seen.push(recv);
                            let bstr = range_bound_str.as_str();
                            let uncond = block_is_unconditional_in_loop(b, lp, blk);
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, &lmult, 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                            let lws = line_leading_ws(
                                if l_line_txt.len() != 0 {
                                    l_line_txt.as_str()
                                } else {
                                    s_line_txt.as_str()
                                },
                            );
                            let mut dlines = Vector::<String>::new();
                            if uncond {
                                dlines.push(format("{}+{}{}.reserve({});", hline, lws, vname.as_str(), bstr));
                                if l_line_txt.len() != 0 {
                                    dlines.push(format("{}|{}", hline, l_line_txt.as_str()));
                                }
                            }
                            let conf = if uncond {
                                "exact"
                            } else {
                                "advisory"
                            };
                            let rw_txt = if uncond {
                                format("{}.reserve({}); // insert before loop at line {}", vname.as_str(), bstr, hline)
                            } else {
                                format(
                                    "If most iterations push, call `{}.reserve({})` before loop at line {} (conditional push; full reserve may over-allocate)",
                                    vname.as_str(),
                                    bstr,
                                    hline,
                                )
                            };
                            let plab = if uncond {
                                format("grows `{}` on every iteration without prior reserve", vname.as_str())
                            } else {
                                format("conditionally grows `{}` without prior reserve", vname.as_str())
                            };
                            out.push(
                                RewriteSuggestion {
                                    kind: "preallocate-loop",
                                    reduction: "coefficient",
                                    confidence: conf,
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bo.clone(),
                                    after_big_o: bo,
                                    before_full: f.incl_poly.format_full(),
                                    after_full: after_p.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "preallocate `{}` before counted loop in {} (eliminates geometric reallocations)",
                                        vname.as_str(),
                                        f.name.as_str(),
                                    ),
                                    rewrite: rw_txt,
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: plab,
                                    loop_label: format("counted loop (bound `{}`)", bstr),
                                    diff_lines: dlines,
                                    rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                },
                            );
                            fn_sugs += 1;
                        }
                    }
                }

                // Detector E: Double Map/Set lookup (`contains_key` + `get`/`get_mut`/`insert`/`remove`) in same loop.
                if !emitted_dedup && t.args_len >= 2 {
                    let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    let k0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize + 1), blk as u32);
                    if r0 != ir::IR_NONE && k0 != ir::IR_NONE {
                        if cs == "contains_key" {
                            contains_recv.push(r0);
                            contains_key.push(k0);
                            contains_line.push(sline);
                        } else if cs == "get" || cs == "get_mut" || cs == "insert" || cs == "remove" {
                            for ci in 0..contains_recv.len() {
                                if contains_recv[ci] == r0 && contains_key[ci] == k0 && contains_line[ci] <= sline {
                                    let mname = local_name_text(b, src, r0);
                                    let kname = local_name_text(b, src, k0);
                                    let mn = if mname.len() != 0 {
                                        mname.as_str()
                                    } else {
                                        "map"
                                    };
                                    let kn = if kname.len() != 0 {
                                        kname.as_str()
                                    } else {
                                        "key"
                                    };
                                    let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1);
                                    let bo = f.incl_poly.format_big_o();
                                    let first_ln = contains_line[ci];
                                    let s_line_txt = source_line_text(ml, src, sline);
                                    let l_line_txt = if first_ln != 0 && first_ln != sline {
                                        source_line_text(ml, src, first_ln)
                                    } else if hline != sline {
                                        l_line_txt_hdr.clone()
                                    } else {
                                        String::new()
                                    };
                                    let ctx_ln = if first_ln != 0 && first_ln != sline {
                                        first_ln
                                    } else {
                                        hline
                                    };
                                    let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                                    let single_expr = if cs == "get" {
                                        format("if let Some(v) = {}.get(&{})", mn, kn)
                                    } else if cs == "get_mut" {
                                        format("if let Some(v) = {}.get_mut(&{})", mn, kn)
                                    } else if cs == "remove" {
                                        format("if let Some(v) = {}.remove(&{})", mn, kn)
                                    } else {
                                        format("switch {}.get_mut(&{})", mn, kn)
                                    };
                                    let mut dlines = Vector::<String>::new();
                                    if first_ln != 0 && first_ln != sline && l_line_txt.len() != 0 {
                                        let lws = line_leading_ws(&l_line_txt);
                                        dlines.push(format("{}-{}", first_ln, l_line_txt.as_str()));
                                        dlines.push(format("{}+{}{} {{", first_ln, lws, single_expr.as_str()));
                                    }
                                    out.push(
                                        RewriteSuggestion {
                                            kind: "dedup-map-lookup",
                                            reduction: "coefficient",
                                            confidence: "exact",
                                            fn_idx: fi,
                                            file: f.file.clone(),
                                            line: sline,
                                            col: scol,
                                            span_len: slen,
                                            loop_line: ctx_ln,
                                            callee_symbol: String::new(),
                                            before_big_o: bo.clone(),
                                            after_big_o: bo,
                                            before_full: f.incl_poly.format_full(),
                                            after_full: after_p.format_full(),
                                            runtime_execs: blk_rt,
                                            summary: format(
                                                "duplicate lookup on `{}` in {} (contains_key @ L{} + {} @ L{}; 2x -> 1x hash probes)",
                                                mn,
                                                f.name.as_str(),
                                                first_ln,
                                                cs,
                                                sline,
                                            ),
                                            rewrite: format(
                                                "Replace `{}.contains_key(&{})` + `{}.{}(&{})` with a single `{}`",
                                                mn,
                                                kn,
                                                mn,
                                                cs,
                                                kn,
                                                single_expr.as_str(),
                                            ),
                                            src_line: s_line_txt,
                                            loop_src_line: l_line_txt,
                                            primary_label: format(
                                                "second hash lookup (`{}`) for the same key `{}`",
                                                cs,
                                                kn,
                                            ),
                                            loop_label: format("first hash lookup (`contains_key`) on `{}`", mn),
                                            diff_lines: dlines,
                                            rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                        },
                                    );
                                    emitted_dedup = true;
                                    fn_sugs += 1;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }

        if out.len() >= max_total {
            break;
        }
    }
    return out;
}

// ============================================================================
// Post-Optimization LIR Summary & Suggestion Cross-Check
// ============================================================================

const fn path_tail(p: str) str {
    let mut i = p.len();
    while i > 0 {
        i -= 1;
        let c = p[i];
        if c == b'/' || c == b'\\' {
            return p.slice(i + 1, p.len());
        }
    }
    return p;
}

const fn is_panic_sym_name(s: str) bool {
    return s.contains("panic") || s.contains("bounds_fail") || s.contains("index_fail");
}

// Compute natural-loop depth per block of a post-opt LIR `Body` using iterative dominators.
fn lir_body_loop_depths(b: &lir_ir::Body, out_depth: &mut Vector<u32>) u32 {
    let nb = b.blocks.len();
    out_depth.truncate(0);
    out_depth.resize_default(nb);
    if nb <= 1 {
        return 0;
    }

    // Build flat predecessor lists.
    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    let mut succ_e = Vector::<u32>::with_capacity(8);
    let mut total_e: usize = 0;
    for u in 0..nb {
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb {
                pred_cnt.set(v, pred_cnt[v] + 1);
                total_e += 1;
            }
        }
    }
    let mut p_off = Vector::<u32>::with_capacity(nb + 1);
    let mut cur: u32 = 0;
    for u in 0..nb {
        p_off.push(cur);
        cur += pred_cnt[u];
    }
    p_off.push(cur);
    let mut preds = Vector::<u32>::new();
    preds.resize_default(total_e);
    let mut fill = p_off.clone();
    for u in 0..nb {
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb {
                let pos = fill[v] as usize;
                preds.set(pos, u as u32);
                fill.set(v, (pos + 1) as u32);
            }
        }
    }

    // BFS reachability + reverse-postorder-like order from entry block 0.
    let mut reach = Vector::<bool>::new();
    reach.resize_default(nb);
    let mut bfs = Vector::<u32>::with_capacity(nb);
    reach.set(0, true);
    bfs.push(0);
    let mut qi: usize = 0;
    while qi < bfs.len() {
        let u = bfs[qi] as usize;
        qi += 1;
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let v = b.edge_target(succ_e[si]) as usize;
            if v < nb && !reach[v] {
                reach.set(v, true);
                bfs.push(v as u32);
            }
        }
    }

    // Assign bfs rank (smaller = closer to entry) and compute idom via Cooper-Harvey-Kennedy.
    let mut rank = Vector::<u32>::new();
    rank.resize_default(nb);
    for i in 0..bfs.len() {
        rank.set(bfs[i] as usize, i as u32);
    }
    let undef = nb as u32;
    let mut idom = Vector::<u32>::with_capacity(nb);
    for _u in 0..nb {
        idom.push(undef);
    }
    idom.set(0, 0);
    for _iter in 0..64 {
        let mut changed = false;
        for bi in 1..bfs.len() {
            let u = bfs[bi] as usize;
            let ps = p_off[u] as usize;
            let pe = p_off[u + 1] as usize;
            let mut new_idom = undef;
            for pi in ps..pe {
                let pr = preds[pi] as usize;
                if idom[pr] == undef {
                    continue;
                }
                if new_idom == undef {
                    new_idom = pr as u32;
                } else {
                    let mut f1 = pr as u32;
                    let mut f2 = new_idom;
                    let mut guard: u32 = 0;
                    while f1 != f2 && guard < 128 {
                        guard += 1;
                        while rank[f1 as usize] > rank[f2 as usize] && f1 != 0 && guard < 128 {
                            f1 = idom[f1 as usize];
                            guard += 1;
                        }
                        while rank[f2 as usize] > rank[f1 as usize] && f2 != 0 && guard < 128 {
                            f2 = idom[f2 as usize];
                            guard += 1;
                        }
                    }
                    new_idom = if f1 == f2 {
                        f1
                    } else {
                        0
                    };
                }
            }
            if new_idom != undef && new_idom != idom[u] {
                idom.set(u, new_idom);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Collect natural loops by header and increment `out_depth` once per distinct loop header.
    let mut hdr_seen = Vector::<bool>::new();
    hdr_seen.resize_default(nb);
    let mut in_lp = Vector::<bool>::new();
    let mut wl = Vector::<u32>::new();
    let mut max_d: u32 = 0;
    for u in 0..nb {
        if !reach[u] {
            continue;
        }
        let bk = b.blocks[u];
        if bk.len == 0 {
            continue;
        }
        let term = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(term, &mut succ_e);
        for si in 0..succ_e.len() {
            let h = b.edge_target(succ_e[si]) as usize;
            if h >= nb || !reach[h] {
                continue;
            }
            // Check if `h` dominates `u`.
            let mut cur_d = u as u32;
            let mut dom = cur_d == h as u32;
            let mut guard: u32 = 0;
            while !dom && cur_d != 0 && cur_d != undef && guard < 128 {
                cur_d = idom[cur_d as usize];
                guard += 1;
                if cur_d == h as u32 {
                    dom = true;
                }
            }
            if !dom || hdr_seen[h] {
                continue;
            }
            hdr_seen.set(h, true);
            in_lp.truncate(0);
            in_lp.resize_default(nb);
            wl.truncate(0);
            in_lp.set(h, true);
            if !in_lp[u] {
                in_lp.set(u, true);
                wl.push(u as u32);
            }
            // Also seed any other back-edges into the same header `h`.
            let hps = p_off[h] as usize;
            let hpe = p_off[h + 1] as usize;
            for hpi in hps..hpe {
                let hp = preds[hpi] as usize;
                if !reach[hp] || in_lp[hp] {
                    continue;
                }
                let mut cd2 = hp as u32;
                let mut d2 = cd2 == h as u32;
                let mut g2: u32 = 0;
                while !d2 && cd2 != 0 && cd2 != undef && g2 < 128 {
                    cd2 = idom[cd2 as usize];
                    g2 += 1;
                    if cd2 == h as u32 {
                        d2 = true;
                    }
                }
                if d2 {
                    in_lp.set(hp, true);
                    wl.push(hp as u32);
                }
            }
            while wl.len() != 0 {
                let cur_n = wl.pop().unwrap() as usize;
                let ps = p_off[cur_n] as usize;
                let pe = p_off[cur_n + 1] as usize;
                for pi in ps..pe {
                    let pr = preds[pi] as usize;
                    if reach[pr] && !in_lp[pr] {
                        in_lp.set(pr, true);
                        wl.push(pr as u32);
                    }
                }
            }
            for bi in 0..nb {
                if in_lp[bi] {
                    let nd = out_depth[bi] + 1;
                    out_depth.set(bi, nd);
                    if nd > max_d && (b.blocks[bi].flags & lir_ir::BLOCK_COLD) == 0 {
                        max_d = nd;
                    }
                }
            }
        }
    }
    return max_d;
}

// True when block `t` is a trap/panic block (ends in `O_PANIC` or calls a panic helper).
fn lir_block_is_trap(pkg: &lir_ir::Package, b: &lir_ir::Body, bi: usize) bool {
    if bi >= b.blocks.len() {
        return false;
    }
    let bk = b.blocks[bi];
    if bk.len == 0 {
        return false;
    }
    let last = b.insts[(bk.start + bk.len - 1) as usize];
    if last.op == lir_ir::O_PANIC {
        return true;
    }
    for idx in bk.start as usize..(bk.start + bk.len) as usize {
        let inst = b.insts[idx];
        if inst.op == lir_ir::O_PANIC {
            return true;
        }
        if inst.op == lir_ir::O_CALL && inst.a as usize < b.syms.len() {
            let ps = b.syms[inst.a as usize] as usize;
            if ps < pkg.syms.len() && is_panic_sym_name(pkg.spell(pkg.syms[ps].name)) {
                return true;
            }
        }
    }
    return false;
}

struct PostOptParCtx {
    pkg: *const lir_ir::Package,
    syms: *const usize,
    names: *mut String,
    pfs: *mut Option<PostOptFn>,
    divs: *mut Vector<String>,
    panics: *mut Vector<String>,
    callees: *mut Vector<String>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn summarize_one_lir_fn(
    pkg: &lir_ir::Package,
    s: usize,
    depths: &mut Vector<u32>,
    succ_e: &mut Vector<u32>,
    out_name: &mut String,
    out_pf: &mut Option<PostOptFn>,
    div_sites: &mut Vector<String>,
    panic_sites: &mut Vector<String>,
    callees: &mut Vector<String>,
) {
    let sym = pkg.syms[s];
    let b = pkg.bodies.at(sym.def as usize);
    let max_d = lir_body_loop_depths(b, depths);
    let mut pf = PostOptFn {
        insts: b.insts.len() as u32,
        blocks: b.blocks.len() as u32,
        max_loop_depth: max_d,
        has_div_rem_in_loop: false,
        has_panic_in_loop: false,
        has_indirect_in_loop: false,
        loop_callees: Set::<String>::new(),
        loop_div_lines: Set::<u32>::new(),
        loop_panic_lines: Set::<u32>::new(),
        loop_call_lines: Set::<u32>::new(),
    };

    for bi in 0..b.blocks.len() {
        if (*depths)[bi] == 0 {
            continue;
        }
        let bk = b.blocks[bi];
        if (bk.flags & lir_ir::BLOCK_COLD) != 0 || bk.len == 0 {
            continue;
        }
        for idx in bk.start as usize..(bk.start + bk.len) as usize {
            let inst = b.insts[idx];
            let mut line: u32 = 0;
            let mut file_tail: str = "";
            if idx < b.locs.len() {
                let lid = b.locs[idx] as usize;
                if lid != 0 && lid < b.lines.len() {
                    let loc = b.lines[lid];
                    line = loc.line;
                    if loc.file as usize < pkg.files.len() {
                        file_tail = path_tail(pkg.spell(pkg.files[loc.file as usize]));
                    }
                }
            }
            if inst.op == lir_ir::O_SDIV || inst.op == lir_ir::O_UDIV || inst.op == lir_ir::O_SREM || inst.op == lir_ir::O_UREM {
                pf.has_div_rem_in_loop = true;
                if line != 0 {
                    pf.loop_div_lines.insert(line);
                    if file_tail.len() != 0 {
                        div_sites.push(format("{}:{}", file_tail, line));
                    }
                }
            } else if inst.op == lir_ir::O_PANIC {
                pf.has_panic_in_loop = true;
                if line != 0 {
                    pf.loop_panic_lines.insert(line);
                    if file_tail.len() != 0 {
                        panic_sites.push(format("{}:{}", file_tail, line));
                    }
                }
            } else if inst.op == lir_ir::O_CALL {
                if inst.a as usize < b.syms.len() {
                    let ps = b.syms[inst.a as usize] as usize;
                    if ps < pkg.syms.len() {
                        let cname = pkg.spell(pkg.syms[ps].name);
                        if is_panic_sym_name(cname) {
                            pf.has_panic_in_loop = true;
                            if line != 0 {
                                pf.loop_panic_lines.insert(line);
                                if file_tail.len() != 0 {
                                    panic_sites.push(format("{}:{}", file_tail, line));
                                }
                            }
                        } else {
                            pf.loop_callees.insert(String::from_str(cname));
                            callees.push(String::from_str(cname));
                            if line != 0 {
                                pf.loop_call_lines.insert(line);
                            }
                        }
                    }
                }
            } else if inst.op == lir_ir::O_CALLIND {
                pf.has_indirect_in_loop = true;
            }
        }
        // Check whether the loop block's branch targets a cold trap/panic block (bounds check!).
        let term_idx = (bk.start + bk.len - 1) as usize;
        let term = b.insts[term_idx];
        if term.op == lir_ir::O_BR || term.op == lir_ir::O_SWITCH {
            b.succ_edges(term, succ_e);
            for si in 0..succ_e.len() {
                let tgt = b.edge_target((*succ_e)[si]) as usize;
                if tgt < b.blocks.len() && lir_block_is_trap(pkg, b, tgt) {
                    pf.has_panic_in_loop = true;
                    let mut pline: u32 = 0;
                    let mut pfile: str = "";
                    if term_idx < b.locs.len() {
                        let lid = b.locs[term_idx] as usize;
                        if lid != 0 && lid < b.lines.len() {
                            let loc = b.lines[lid];
                            pline = loc.line;
                            if loc.file as usize < pkg.files.len() {
                                pfile = path_tail(pkg.spell(pkg.files[loc.file as usize]));
                            }
                        }
                    }
                    if pline != 0 {
                        pf.loop_panic_lines.insert(pline);
                        if pfile.len() != 0 {
                            panic_sites.push(format("{}:{}", pfile, pline));
                        }
                    }
                    break;
                }
            }
        }
    }
    *out_name = String::from_str(pkg.spell(sym.name));
    *out_pf = Some(pf);
}

fn post_opt_worker(ctx: *const PostOptParCtx) {
    let pkg = unsafe &*(*ctx).pkg;
    let mut depths = Vector::<u32>::new();
    let mut succ_e = Vector::<u32>::with_capacity(8);
    loop {
        let k = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= unsafe (*ctx).n {
            return;
        }
        let s = unsafe *((*ctx).syms + k);
        summarize_one_lir_fn(
            pkg,
            s,
            &mut depths,
            &mut succ_e,
            unsafe &mut *((*ctx).names + k),
            unsafe &mut *((*ctx).pfs + k),
            unsafe &mut *((*ctx).divs + k),
            unsafe &mut *((*ctx).panics + k),
            unsafe &mut *((*ctx).callees + k),
        );
    }
}

/// Extract compact post-optimization LIR facts from `pkg` right after `lir::opt` finishes.
pub(package) fn summarize_post_opt(pkg: &lir_ir::Package, opt_level: i32, jobs: u32) PostOptSummary {
    let mut sum = PostOptSummary {
        active: true,
        opt_level: opt_level,
        fns: Map::<String, PostOptFn>::new(),
        live_loop_callees: Set::<String>::new(),
        live_loop_div_sites: Set::<String>::new(),
        live_loop_panic_sites: Set::<String>::new(),
    };
    let mut work = Vector::<usize>::new();
    for s in 0..pkg.syms.len() {
        let sym = pkg.syms[s];
        if sym.kind == lir_ir::SK_FUNC && sym.def != lir_ir::NONE && sym.def as usize < pkg.bodies.len() {
            work.push(s);
        }
    }
    let nw_tot = work.len();
    let mut nw = if jobs == 0 {
        1usize
    } else {
        jobs as usize
    };
    if nw > nw_tot {
        nw = nw_tot;
    }
    if jobs != 1 && nw > 1 {
        let mut names = Vector::<String>::with_capacity(nw_tot);
        let mut pfs = Vector::<Option<PostOptFn>>::with_capacity(nw_tot);
        let mut divs = Vector::<Vector<String>>::with_capacity(nw_tot);
        let mut panics = Vector::<Vector<String>>::with_capacity(nw_tot);
        let mut callees = Vector::<Vector<String>>::with_capacity(nw_tot);
        for _ in 0..nw_tot {
            names.push(String::new());
            pfs.push(None);
            divs.push(Vector::<String>::new());
            panics.push(Vector::<String>::new());
            callees.push(Vector::<String>::new());
        }
        let ctx = PostOptParCtx {
            pkg: pkg,
            syms: work.as_ptr(),
            names: names.index_mut(0),
            pfs: pfs.index_mut(0),
            divs: divs.index_mut(0),
            panics: panics.index_mut(0),
            callees: callees.index_mut(0),
            next: atm::Atomic::<usize>::new(0),
            n: nw_tot,
        };
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const PostOptParCtx) as usize;
        for _ in 1..nw {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                post_opt_worker(ctx_addr as *const PostOptParCtx);
                wgc.done();
            };
        }
        post_opt_worker(&ctx);
        wg.wait_masked();
        for k in 0..nw_tot {
            let pfo = replace(pfs.index_mut(k), Option::<PostOptFn>::None);
            if pfo.is_some() {
                while let Some(v) = divs.index_mut(k).pop() {
                    sum.live_loop_div_sites.insert(v);
                }
                while let Some(v) = panics.index_mut(k).pop() {
                    sum.live_loop_panic_sites.insert(v);
                }
                while let Some(v) = callees.index_mut(k).pop() {
                    sum.live_loop_callees.insert(v);
                }
                let sname = replace(names.index_mut(k), String::new());
                sum.fns.insert(sname, pfo.unwrap());
            }
        }
        return sum;
    }
    let mut depths = Vector::<u32>::new();
    let mut succ_e = Vector::<u32>::with_capacity(8);
    let mut div_sites = Vector::<String>::new();
    let mut panic_sites = Vector::<String>::new();
    let mut callees = Vector::<String>::new();
    for k in 0..nw_tot {
        let mut sname = String::new();
        let mut pfo = Option::<PostOptFn>::None;
        div_sites.clear();
        panic_sites.clear();
        callees.clear();
        summarize_one_lir_fn(
            pkg,
            work[k],
            &mut depths,
            &mut succ_e,
            &mut sname,
            &mut pfo,
            &mut div_sites,
            &mut panic_sites,
            &mut callees,
        );
        while let Some(v) = div_sites.pop() {
            sum.live_loop_div_sites.insert(v);
        }
        while let Some(v) = panic_sites.pop() {
            sum.live_loop_panic_sites.insert(v);
        }
        while let Some(v) = callees.pop() {
            sum.live_loop_callees.insert(v);
        }
        if pfo.is_some() {
            sum.fns.insert(sname, pfo.unwrap());
        }
    }
    return sum;
}

/// Filter pre-opt Core IR suggestions and update function metadata against the post-optimization
/// LIR summary (`summarize_post_opt`) so anything already inlined, LICM-hoisted, strength-reduced,
/// unrolled, or BCE/prover-discharged at the selected profile's opt level is never suggested.
pub(package) fn apply_post_opt(rep: &mut HotspotReport, post: &PostOptSummary) {
    rep.post_opt = post.active;
    rep.opt_level = post.opt_level;
    if !post.active {
        return;
    }

    for fi in 0..rep.fns.len() {
        let sym = rep.fns.at(fi).symbol.clone();
        if let Some(pf) = post.fns.get(&sym) {
            let f = rep.fns.index_mut(fi);
            f.post_opt_seen = true;
            f.post_opt_insts = pf.insts;
            f.post_opt_loop_depth = pf.max_loop_depth;
        }
    }

    let mut kept = Vector::<RewriteSuggestion>::with_capacity(rep.suggestions.len());
    for si in 0..rep.suggestions.len() {
        let sg = rep.suggestions.at(si);
        let f = rep.fns.at(sg.fn_idx);
        let pf_opt = post.fns.get(&f.symbol);
        let ftail = path_tail(&sg.file);
        let site_key = format("{}:{}", ftail, sg.line);
        let mut keep_sg = true;

        if sg.kind == "hoist-invariant-call" {
            if sg.callee_symbol.len() != 0 {
                if let Some(pf) = pf_opt {
                    if !pf.loop_callees.contains(&sg.callee_symbol) {
                        // Inlining an O(1) helper eliminates the call; inlining an O(n)+ callee
                        // inside an outer loop still leaves a nested loop (`max_loop_depth >= 2`).
                        if sg.reduction != "order" || pf.max_loop_depth < 2 {
                            keep_sg = false;
                        }
                    }
                } else {
                    if !post.live_loop_callees.contains(&sg.callee_symbol) {
                        keep_sg = false;
                    }
                }
            }
        } else if sg.kind == "hoist-invariant-expr" {
            if let Some(pf) = pf_opt {
                if !pf.has_div_rem_in_loop {
                    keep_sg = false;
                } else if sg.line != 0 && pf.loop_div_lines.len() != 0 && !pf.loop_div_lines.contains(&sg.line) {
                    keep_sg = false;
                }
            } else {
                if sg.line != 0 && !post.live_loop_div_sites.contains(&site_key) {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "discharge-bounds-check" {
            if let Some(pf) = pf_opt {
                if !pf.has_panic_in_loop {
                    keep_sg = false;
                } else if sg.line != 0 && pf.loop_panic_lines.len() != 0 && !pf.loop_panic_lines.contains(&sg.line) {
                    keep_sg = false;
                }
            } else {
                if sg.line != 0 && !post.live_loop_panic_sites.contains(&site_key) {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "hoist-invariant-loop" || sg.kind == "prefix-sum" || sg.kind == "submask-iteration" || sg.kind == "sos-dp" {
            if let Some(pf) = pf_opt {
                if pf.max_loop_depth < 2 {
                    keep_sg = false;
                }
            }
        } else if sg.kind == "preallocate-loop" || sg.kind == "dedup-map-lookup" || sg.kind == "index-linear-lookup" {
            if let Some(pf) = pf_opt {
                if pf.max_loop_depth == 0 {
                    keep_sg = false;
                }
            }
            if keep_sg && sg.kind == "index-linear-lookup" && sg.callee_symbol.len() != 0 {
                if let Some(cpf) = post.fns.get(&sg.callee_symbol) {
                    if cpf.max_loop_depth == 0 {
                        keep_sg = false;
                    }
                }
            }
        }

        if keep_sg {
            kept.push(clone_suggestion(sg));
        }
    }
    rep.suggestions = kept;
}

fn suggestion_ranks_before(a: &RewriteSuggestion, b: &RewriteSuggestion, use_rt: bool) bool {
    if use_rt {
        let arun = a.runtime_execs > 0;
        let brun = b.runtime_execs > 0;
        if arun != brun {
            return arun;
        }
    }
    let ao = a.reduction == "order";
    let bo = b.reduction == "order";
    if ao != bo {
        return ao;
    }
    if use_rt && a.runtime_execs != b.runtime_execs {
        return a.runtime_execs > b.runtime_execs;
    }
    let ae = a.confidence == "exact";
    let be = b.confidence == "exact";
    if ae != be {
        return ae;
    }
    if a.rank_score != b.rank_score {
        return a.rank_score > b.rank_score;
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    return a.line < b.line;
}

fn fn_ranks_before_by(a: &FnRecord, b: &FnRecord, use_rt: bool, sort_by: u8) bool {
    if sort_by == SORT_CALLS && use_rt {
        if a.rt_calls != b.rt_calls {
            return a.rt_calls > b.rt_calls;
        }
        if a.rt_self_ops != b.rt_self_ops {
            return a.rt_self_ops > b.rt_self_ops;
        }
    } else if sort_by == SORT_INCL {
        if use_rt {
            if a.rt_incl_ops != b.rt_incl_ops {
                return a.rt_incl_ops > b.rt_incl_ops;
            }
            if a.rt_self_ops != b.rt_self_ops {
                return a.rt_self_ops > b.rt_self_ops;
            }
        }
        let ar = a.incl_poly.asymptotic_rank();
        let br = b.incl_poly.asymptotic_rank();
        if ar != br {
            return ar > br;
        }
        let asr = a.self_poly.asymptotic_rank();
        let bsr = b.self_poly.asymptotic_rank();
        if asr != bsr {
            return asr > bsr;
        }
    } else {
        // Default (`SORT_SELF`): rank by self CPU work (live) or self complexity (static).
        if use_rt {
            if a.rt_self_ops != b.rt_self_ops {
                return a.rt_self_ops > b.rt_self_ops;
            }
            if a.rt_incl_ops != b.rt_incl_ops {
                return a.rt_incl_ops > b.rt_incl_ops;
            }
        }
        let asr = a.self_poly.asymptotic_rank();
        let bsr = b.self_poly.asymptotic_rank();
        if asr != bsr {
            return asr > bsr;
        }
        if a.max_loop_depth != b.max_loop_depth {
            return a.max_loop_depth > b.max_loop_depth;
        }
        let ar = a.incl_poly.asymptotic_rank();
        let br = b.incl_poly.asymptotic_rank();
        if ar != br {
            return ar > br;
        }
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    if a.line != b.line {
        return a.line < b.line;
    }
    let an = a.name.as_str();
    let bn = b.name.as_str();
    return an.cmp(&bn) < 0;
}

fn fn_ranks_before(a: &FnRecord, b: &FnRecord, use_rt: bool) bool {
    return fn_ranks_before_by(a, b, use_rt, SORT_SELF);
}

fn alert_ranks_before(a: &AlertRecord, b: &AlertRecord, use_rt: bool) bool {
    if use_rt && a.runtime_calls != b.runtime_calls {
        return a.runtime_calls > b.runtime_calls;
    }
    if a.severity_rank != b.severity_rank {
        return a.severity_rank > b.severity_rank;
    }
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc < 0;
    }
    return a.line < b.line;
}

// ============================================================================
// Report Rendering: Human-Readable Text & Deterministic JSON
// ============================================================================

const fn visible_fn(f: &FnRecord, include_std: bool) bool {
    if !include_std && (f.pkg_kind == PKG_STD || f.pkg_kind == PKG_FFI) {
        return false;
    }
    return true;
}

fn push_trunc_padded(out: &mut String, s: str, width: usize) {
    if s.len() <= width {
        push_padded_right(out, s, width);
        return;
    }
    if width <= 3 {
        for _i in 0..width {
            out.push_byte(b'.');
        }
        return;
    }
    // Keep the tail (`...Type::method`) because module prefixes are repetitive.
    out.push_str("...");
    out.push_str(s.slice(s.len() - (width - 3), s.len()));
}

fn format_count_compact(n: u64) String {
    if n >= 1000000000 {
        let whole = n / 1000000000;
        let tenth = n % 1000000000 / 100000000;
        return format("{}.{}G", whole, tenth);
    }
    if n >= 1000000 {
        let whole = n / 1000000;
        let tenth = n % 1000000 / 100000;
        return format("{}.{}M", whole, tenth);
    }
    if n >= 10000 {
        let whole = n / 1000;
        let tenth = n % 1000 / 100;
        return format("{}.{}k", whole, tenth);
    }
    return format("{}", n);
}

fn build_flags_str(f: &FnRecord, edges: &Vector<CallEdge>, fns: &Vector<FnRecord>) String {
    let mut s = String::new();
    if f.max_loop_depth > 0 {
        s.format_into("loop(d={})", f.max_loop_depth);
    }
    if f.recursion != REC_NONE {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("rec({})", rec_kind_name(f.recursion));
    }
    if f.allocs_in_loops > 0 {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("alloc({})", f.allocs_in_loops);
    }
    if f.indirect_in_loops > 0 {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("indirect({})", f.indirect_in_loops);
    }
    let mut amplified = false;
    for j in 0..f.out_edges.len() {
        let e = edges.at(f.out_edges[j]);
        if e.loop_depth > 0 && !e.site_mult.is_const_order() && !fns.at(e.callee).self_poly.is_const_order() && e.caller != e.callee {
            amplified = true;
            break;
        }
    }
    if amplified {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.push_str("amplified");
    }
    return s;
}

pub(package) fn render_report(rep: &HotspotReport, opts: &HotspotOpts) String {
    let mut visible = Vector::<usize>::new();
    let mut vis_rt_ops: u64 = 0;
    for i in 0..rep.ranked.len() {
        let fi = rep.ranked[i];
        let f = rep.fns.at(fi);
        if !visible_fn(f, opts.include_std) {
            continue;
        }
        vis_rt_ops = vis_rt_ops.saturating_add(f.rt_self_ops);
        visible.push(fi);
    }
    if opts.sort_by != SORT_SELF {
        for i in 1..visible.len() {
            let key = visible[i];
            let mut j = i;
            while j > 0 && fn_ranks_before_by(
                rep.fns.at(key),
                rep.fns.at(visible[j - 1]),
                rep.has_runtime,
                opts.sort_by,
            ) {
                visible.set(j, visible[j - 1]);
                j -= 1;
            }
            visible.set(j, key);
        }
    }
    let total_visible = visible.len();
    let mut shown = Vector::<usize>::with_capacity(
        if opts.top == 0 || opts.top > total_visible {
            total_visible
        } else {
            opts.top
        },
    );
    for i in 0..total_visible {
        if opts.top == 0 || shown.len() < opts.top {
            shown.push(visible[i]);
        } else {
            break;
        }
    }
    let pct_denom = if rep.is_sample {
        rep.total_samples
    } else if !opts.include_std && vis_rt_ops > 0 {
        vis_rt_ops
    } else {
        rep.total_rt_ops
    };

    let filter_cold = rep.has_runtime && !opts.include_cold && (rep.is_sample && rep.total_samples > 0 || !rep.is_sample && rep.total_rt_ops > 0);
    let mut shown_sugs = Vector::<usize>::with_capacity(rep.suggestions.len());
    for si in 0..rep.suggestions.len() {
        if !filter_cold || rep.suggestions.at(si).runtime_execs > 0 {
            shown_sugs.push(si);
        }
    }
    let hidden_cold = rep.suggestions.len() - shown_sugs.len();

    if opts.json {
        return render_json(rep, &shown, &shown_sugs, hidden_cold, total_visible, vis_rt_ops, pct_denom, opts);
    }

    let mut out = String::new();
    let prof_lbl = if opts.profile_name.len() != 0 {
        opts.profile_name.as_str()
    } else if opts.opt_level > 0 {
        "release"
    } else {
        "debug"
    };
    let opt_stage = if rep.post_opt {
        "post-opt LIR"
    } else {
        "pre-opt"
    };

    // Header summary
    if rep.has_runtime && rep.is_sample {
        let smp_s = format_count_compact(rep.total_samples);
        out.format_into(
            "hotspot [{}, -O{}, {}] sample ({} functions, {} user, {} samples @ {} Hz)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            rep.fns.len(),
            total_visible,
            smp_s.as_str(),
            rep.sample_hz,
        );
        if rep.total_samples == 0 {
            out.push_str(
                "note: 0 samples collected (workload finished in < 1ms; pass --block-counts for exact short-run counts)\n",
            );
        }
    } else if rep.has_runtime {
        let ops_s = format_count_compact(vis_rt_ops);
        let blk_s = format_count_compact(rep.total_rt_blocks);
        out.format_into(
            "hotspot [{}, -O{}, {}] {} ({} functions, {} user, {} ops, {} blocks)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            opts.profile_source,
            rep.fns.len(),
            total_visible,
            ops_s.as_str(),
            blk_s.as_str(),
        );
    } else {
        out.format_into(
            "hotspot [{}, -O{}, {}] static ({} functions, {} user)\n",
            prof_lbl,
            opts.opt_level,
            opt_stage,
            rep.fns.len(),
            total_visible,
        );
    }
    if shown.len() == 0 {
        out.push_str("hotspot: no matching functions found (pass --std to include std/ffi)\n");
        return out;
    }

    if !opts.suggest_only {
        // Compute compact, aligned column widths.
        let mut fn_w: usize = 20;
        let mut self_w: usize = 6;
        let mut incl_w: usize = 6;
        for idx in 0..shown.len() {
            let f = rep.fns.at(shown[idx]);
            if f.name.len() > fn_w {
                fn_w = f.name.len();
            }
            let sbo = f.self_poly.format_big_o();
            let ibo = f.incl_poly.format_big_o();
            if sbo.len() > self_w {
                self_w = sbo.len();
            }
            if ibo.len() > incl_w {
                incl_w = ibo.len();
            }
        }
        if !opts.verbose && fn_w > 36 {
            fn_w = 36;
        }
        if self_w > 18 {
            self_w = 18;
        }
        if incl_w > 18 {
            incl_w = 18;
        }

        out.push_byte(b'\n');
        let mut hdr = String::new();
        push_padded_left(&mut hdr, "#", 3);
        hdr.push_str("  ");
        if rep.has_runtime {
            push_padded_left(&mut hdr, "Self%", 6);
            hdr.push_str("  ");
            push_padded_left(&mut hdr, "Incl%", 6);
            hdr.push_str("  ");
            if rep.is_sample {
                push_padded_left(&mut hdr, "Samples", 7);
                hdr.push_str("  ");
                push_padded_left(&mut hdr, "Incl#", 6);
            } else {
                push_padded_left(&mut hdr, "Calls", 7);
                hdr.push_str("  ");
                push_padded_left(&mut hdr, "Trips", 6);
            }
            hdr.push_str("  ");
        }
        push_padded_right(&mut hdr, "Self", self_w);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Incl", incl_w);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Function", fn_w);
        hdr.push_str("  Location");
        out.push_string(&hdr);
        out.push_byte(b'\n');

        let mut rule = String::with_capacity(hdr.len() + 12);
        let rlen = if hdr.len() + 12 < 104 {
            hdr.len() + 12
        } else {
            104usize
        };
        for _ri in 0..rlen {
            rule.push_byte(b'-');
        }
        out.push_string(&rule);
        out.push_byte(b'\n');

        for idx in 0..shown.len() {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            let mut row = String::new();
            let rank_s = format("{}", idx + 1);
            push_padded_left(&mut row, &rank_s, 3);
            row.push_str("  ");
            if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                let sp = format("{}%", format_pct_tenths(f.rt_self_ops, pct_denom).as_str());
                let ip = format("{}%", format_pct_tenths(incl_capped, pct_denom).as_str());
                let cs = if rep.is_sample {
                    format_count_compact(f.rt_self_ops)
                } else {
                    format_count_compact(f.rt_calls)
                };
                let ts = if rep.is_sample {
                    format_count_compact(f.rt_incl_ops)
                } else if f.rt_obs_max_trips > 0 {
                    format("~{}", format_count_compact(f.rt_obs_max_trips).as_str())
                } else {
                    String::from_str("-")
                };
                push_padded_left(&mut row, &sp, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &ip, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &cs, 7);
                row.push_str("  ");
                push_padded_left(&mut row, &ts, 6);
                row.push_str("  ");
            }
            let sbo = f.self_poly.format_big_o();
            let ibo = f.incl_poly.format_big_o();
            push_padded_right(&mut row, &sbo, self_w);
            row.push_str("  ");
            push_padded_right(&mut row, &ibo, incl_w);
            row.push_str("  ");
            if opts.verbose {
                push_padded_right(&mut row, &f.name, fn_w);
            } else {
                push_trunc_padded(&mut row, &f.name, fn_w);
            }
            row.push_str("  ");
            row.format_into("{}:{}", f.file.as_str(), f.line);
            let flags = build_flags_str(f, &rep.edges, &rep.fns);
            if flags.len() != 0 {
                row.format_into("  [{}]", flags.as_str());
            }
            out.push_string(&row);
            out.push_byte(b'\n');
        }

        // Hot Call Chains: compact caller/callee context for the top functions.
        // Default mode shows top 5 functions and only non-trivial callees (> O(1) or profiled),
        // deduplicated per callee; `--verbose` prints full polynomials and all edges.
        let link_cap = if opts.verbose {
            if shown.len() < 10 {
                shown.len()
            } else {
                10usize
            }
        } else if shown.len() < 5 {
            shown.len()
        } else {
            5usize
        };
        let mut printed_links = false;
        for idx in 0..link_cap {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            // Collect non-trivial callees (or all callees when `--verbose`).
            let mut hot_callees = Vector::<usize>::new();
            let mut seen_callee = Set::<usize>::new();
            for ci in 0..f.out_edges.len() {
                let ei = f.out_edges[ci];
                let e = rep.edges.at(ei);
                let callee = rep.fns.at(e.callee);
                if !visible_fn(callee, opts.include_std) {
                    continue;
                }
                let interesting = opts.verbose || !callee.self_poly.is_const_order() || callee.recursion != REC_NONE || e.runtime_calls > 0 && rep.has_runtime;
                if !interesting {
                    continue;
                }
                if !opts.verbose && seen_callee.contains(&e.callee) {
                    continue;
                }
                seen_callee.insert(e.callee);
                hot_callees.push(ei);
                if !opts.verbose && hot_callees.len() >= 4 {
                    break;
                }
            }
            let mut hot_callers = Vector::<usize>::new();
            let mut seen_caller = Set::<usize>::new();
            for ci in 0..f.in_edges.len() {
                let ei = f.in_edges[ci];
                let e = rep.edges.at(ei);
                let caller = rep.fns.at(e.caller);
                if !visible_fn(caller, opts.include_std) {
                    continue;
                }
                if !opts.verbose && seen_caller.contains(&e.caller) {
                    continue;
                }
                seen_caller.insert(e.caller);
                hot_callers.push(ei);
                if !opts.verbose && hot_callers.len() >= 3 {
                    break;
                }
            }
            let has_detail = hot_callees.len() != 0 || hot_callers.len() != 0 || rep.has_runtime && f.rt_hottest_execs > 0;
            if !has_detail {
                continue;
            }
            if !printed_links {
                out.push_str("\nHot Call Chains:\n");
                printed_links = true;
            }
            if opts.verbose {
                let sfull = f.self_poly.format_full();
                let ifull = f.incl_poly.format_full();
                if rep.has_runtime {
                    let incl_capped = if f.rt_incl_ops > pct_denom {
                        pct_denom
                    } else {
                        f.rt_incl_ops
                    };
                    out.format_into(
                        "  {}. {} ({}:{})  self={} [{}]  incl={} [{}]  rt: {}% / {}%\n",
                        idx + 1,
                        f.name.as_str(),
                        f.file.as_str(),
                        f.line,
                        f.self_poly.format_big_o().as_str(),
                        sfull.as_str(),
                        f.incl_poly.format_big_o().as_str(),
                        ifull.as_str(),
                        format_pct_tenths(f.rt_self_ops, pct_denom).as_str(),
                        format_pct_tenths(incl_capped, pct_denom).as_str(),
                    );
                } else {
                    out.format_into(
                        "  {}. {} ({}:{})  self={} [{}]  incl={} [{}]\n",
                        idx + 1,
                        f.name.as_str(),
                        f.file.as_str(),
                        f.line,
                        f.self_poly.format_big_o().as_str(),
                        sfull.as_str(),
                        f.incl_poly.format_big_o().as_str(),
                        ifull.as_str(),
                    );
                }
            } else if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                out.format_into(
                    "  {}. {}  {}:{}  self={} ({}%)  incl={} ({}%)\n",
                    idx + 1,
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    format_pct_tenths(f.rt_self_ops, pct_denom).as_str(),
                    f.incl_poly.format_big_o().as_str(),
                    format_pct_tenths(incl_capped, pct_denom).as_str(),
                );
            } else {
                out.format_into(
                    "  {}. {}  {}:{}  self={}  incl={}\n",
                    idx + 1,
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    f.incl_poly.format_big_o().as_str(),
                );
            }
            if rep.has_runtime && f.rt_hottest_execs > 0 {
                let hex = format_count_compact(f.rt_hottest_execs);
                if rep.is_sample {
                    let off_hex = format_hex_u64(f.rt_hot_pc_off);
                    out.format_into("     hot pc @ +0x{} ({} samples)\n", off_hex.as_str(), hex.as_str());
                } else if f.rt_obs_max_trips > 0 {
                    let htr = format_count_compact(f.rt_obs_max_trips);
                    out.format_into(
                        "     hot block @ L{} ({} execs, ~{} trips/loop)\n",
                        f.rt_hottest_line,
                        hex.as_str(),
                        htr.as_str(),
                    );
                } else {
                    out.format_into("     hot block @ L{} ({} execs)\n", f.rt_hottest_line, hex.as_str());
                }
            }
            let edge_unit = if rep.is_sample {
                "samples"
            } else {
                "calls"
            };
            for ci in 0..hot_callers.len() {
                let e = rep.edges.at(hot_callers[ci]);
                let caller = rep.fns.at(e.caller);
                if rep.has_runtime && e.runtime_calls > 0 {
                    let rc = format_count_compact(e.runtime_calls);
                    out.format_into(
                        "     <- {} @ {}:{}  loop(d={}), {} {}\n",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                        rc.as_str(),
                        edge_unit,
                    );
                } else {
                    out.format_into(
                        "     <- {} @ {}:{}  loop(d={})\n",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                    );
                }
            }
            for ci in 0..hot_callees.len() {
                let e = rep.edges.at(hot_callees[ci]);
                let callee = rep.fns.at(e.callee);
                let amp = e.site_mult.mul_interproc(&callee.incl_poly);
                if rep.has_runtime && e.runtime_calls > 0 {
                    let rc = format_count_compact(e.runtime_calls);
                    out.format_into(
                        "     -> {} @ L{}  {} * {} = {}  ({} {})\n",
                        callee.name.as_str(),
                        e.line,
                        e.site_mult.format_big_o().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                        rc.as_str(),
                        edge_unit,
                    );
                } else {
                    out.format_into(
                        "     -> {} @ L{}  {} * {} = {}\n",
                        callee.name.as_str(),
                        e.line,
                        e.site_mult.format_big_o().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                    );
                }
            }
        }

        // External / Runtime Library Hotspots (e.g. malloc, memcpy, syscalls) in sample mode.
        if rep.is_sample && rep.total_samples > 0 && rep.ext_samples.len() != 0 {
            let mut ext_shown: usize = 0;
            let ext_lim: usize = if opts.verbose {
                12
            } else {
                5
            };
            for ei in 0..rep.ext_samples.len() {
                if ext_shown >= ext_lim {
                    break;
                }
                let ex = rep.ext_samples.at(ei);
                if ex.self_samples == 0 {
                    continue;
                }
                if !opts.verbose && ex.self_samples.saturating_mul(200) < rep.total_samples {
                    break;
                }
                if ext_shown == 0 {
                    out.push_str("\nExternal / Runtime Hotspots:\n");
                }
                let pct = format("{}%", format_pct_tenths(ex.self_samples, rep.total_samples).as_str());
                let sc = format_count_compact(ex.self_samples);
                let ic = format_count_compact(ex.incl_samples);
                let mut erow = String::from_str("  ");
                push_padded_left(&mut erow, &pct, 6);
                erow.format_into("  ({} self, {} incl)  {}\n", sc.as_str(), ic.as_str(), ex.name.as_str());
                out.push_string(&erow);
                ext_shown += 1;
            }
        }

        // Complexity & Amplification Alerts
        if rep.alerts.len() != 0 {
            let acap = if opts.verbose {
                if rep.alerts.len() < 25 {
                    rep.alerts.len()
                } else {
                    25usize
                }
            } else if rep.alerts.len() < 8 {
                rep.alerts.len()
            } else {
                8usize
            };
            out.push_byte(b'\n');
            if acap < rep.alerts.len() {
                out.format_into("Alerts (showing {} of {}):\n", acap, rep.alerts.len());
            } else {
                out.format_into("Alerts ({}):\n", rep.alerts.len());
            }
            let alert_unit = if rep.is_sample {
                "samples"
            } else {
                "calls"
            };
            for ai in 0..acap {
                let al = rep.alerts.at(ai);
                if rep.has_runtime && al.runtime_calls > 0 {
                    let rc = format_count_compact(al.runtime_calls);
                    out.format_into(
                        "  [{}] {}:{}  {} ({} {})\n",
                        al.kind,
                        al.file.as_str(),
                        al.line,
                        al.detail.as_str(),
                        rc.as_str(),
                        alert_unit,
                    );
                } else {
                    out.format_into("  [{}] {}:{}  {}\n", al.kind, al.file.as_str(), al.line, al.detail.as_str());
                }
            }
        }
    }

    // Complexity-Lowering Rewrite Suggestions
    if shown_sugs.len() != 0 {
        let def_cap = if opts.verbose {
            25usize
        } else {
            10usize
        };
        let scap = if opts.top_explicit {
            if opts.top == 0 || opts.top > shown_sugs.len() {
                shown_sugs.len()
            } else {
                opts.top
            }
        } else if shown_sugs.len() < def_cap {
            shown_sugs.len()
        } else {
            def_cap
        };
        out.push_byte(b'\n');
        if scap < shown_sugs.len() {
            out.format_into("Rewrite Suggestions (showing {} of {}):\n", scap, shown_sugs.len());
        } else {
            out.format_into("Rewrite Suggestions ({}):\n", shown_sugs.len());
        }
        for si in 0..scap {
            out.push_byte(b'\n');
            render_rusty_suggestion(&mut out, rep, rep.suggestions.at(shown_sugs[si]), opts);
        }
        if hidden_cold > 0 {
            out.format_into(
                "\nnote: {} additional rewrite suggestions in unsampled/cold functions (pass --cold to include)\n",
                hidden_cold,
            );
        }
    } else if hidden_cold > 0 {
        out.format_into(
            "\nhotspot: 0 rewrite suggestions in sampled functions ({} in unsampled/cold functions; pass --cold to include)\n",
            hidden_cold,
        );
    } else if opts.suggest_only {
        out.push_str("hotspot: no complexity-lowering rewrites found\n");
    }
    return out;
}

const fn u32_digits(n: u32) usize {
    let mut v = n;
    let mut d: usize = 1;
    while v >= 10 {
        v /= 10;
        d += 1;
    }
    return d;
}

fn push_spaces(out: &mut String, n: usize) {
    for _ in 0..n {
        out.push_byte(b' ');
    }
}

fn push_gutter_num(out: &mut String, n: u32, gw: usize) {
    let d = u32_digits(n);
    if d < gw {
        push_spaces(out, gw - d);
    }
    out.push_u64(n);
}

// Push caret/underline prefix matching tabs in `src_line` for the first `col_0` bytes.
fn push_caret_indent(out: &mut String, src_line: str, col_0: usize) {
    let lim = if col_0 < src_line.len() {
        col_0
    } else {
        src_line.len()
    };
    for i in 0..lim {
        if src_line.byte_at(i) == b'\t' {
            out.push_byte(b'\t');
        } else {
            out.push_byte(b' ');
        }
    }
    if col_0 > lim {
        push_spaces(out, col_0 - lim);
    }
}

fn render_rusty_suggestion(out: &mut String, rep: &HotspotReport, sg: &RewriteSuggestion, opts: &HotspotOpts) {
    let sev = if sg.reduction == "order" {
        "warning"
    } else {
        "help"
    };
    let mut max_ln = sg.line;
    if sg.loop_line > max_ln {
        max_ln = sg.loop_line;
    }
    for di in 0..sg.diff_lines.len() {
        let dl = sg.diff_lines.at(di).as_str();
        let mut p: usize = 0;
        let mut val: u32 = 0;
        while p < dl.len() && dl.byte_at(p) >= b'0' && dl.byte_at(p) <= b'9' {
            val = val.saturating_mul(10).saturating_add(dl.byte_at(p) - b'0');
            p += 1;
        }
        if p > 0 && val > max_ln {
            max_ln = val;
        }
    }
    let gw = if u32_digits(max_ln) < 2 {
        2usize
    } else {
        u32_digits(max_ln)
    };
    let mut pad = String::with_capacity(gw + 1);
    push_spaces(&mut pad, gw);
    let mut gbar = String::with_capacity(gw + 2);
    push_spaces(&mut gbar, gw + 1);

    out.format_into("{}[{}]: {}\n", sev, sg.kind, sg.summary.as_str());
    let col_show = if sg.col != 0 {
        sg.col
    } else {
        1u32
    };
    out.format_into("{}--> {}:{}:{}\n", pad.as_str(), sg.file.as_str(), sg.line, col_show);

    let has_loop_ctx = sg.loop_src_line.len() != 0 && sg.loop_line != 0 && sg.loop_line != sg.line;
    let has_src = sg.src_line.len() != 0;
    if has_loop_ctx || has_src {
        out.format_into("{}|\n", gbar.as_str());
    }

    if has_loop_ctx {
        push_gutter_num(out, sg.loop_line, gw);
        out.push_str(" | ");
        out.push_str(&sg.loop_src_line);
        out.push_byte(b'\n');

        let lstr = sg.loop_src_line.as_str();
        let mut ls: usize = 0;
        while ls < lstr.len() && (lstr.byte_at(ls) == b' ' || lstr.byte_at(ls) == b'\t') {
            ls += 1;
        }
        let mut le = lstr.len();
        while le > ls && (lstr.byte_at(le - 1) == b' ' || lstr.byte_at(le - 1) == b'\t') {
            le -= 1;
        }
        let ulen = if le > ls {
            le - ls
        } else {
            1usize
        };
        out.push_str(&gbar);
        out.push_str("| ");
        push_caret_indent(out, lstr, ls);
        for _ in 0..ulen {
            out.push_byte(b'-');
        }
        if sg.loop_label.len() != 0 {
            out.push_byte(b' ');
            out.push_str(&sg.loop_label);
        }
        out.push_byte(b'\n');
        if has_src && (sg.line > sg.loop_line + 1 || sg.loop_line > sg.line + 1) {
            out.push_str("...\n");
        }
    }

    if has_src {
        push_gutter_num(out, sg.line, gw);
        out.push_str(" | ");
        out.push_str(&sg.src_line);
        out.push_byte(b'\n');

        let col0 = if sg.col > 0 {
            (sg.col - 1) as usize
        } else {
            0usize
        };
        let slen = if sg.span_len > 0 {
            sg.span_len as usize
        } else {
            1usize
        };
        out.push_str(&gbar);
        out.push_str("| ");
        push_caret_indent(out, &sg.src_line, col0);
        for _ in 0..slen {
            out.push_byte(b'^');
        }
        if sg.primary_label.len() != 0 {
            out.push_byte(b' ');
            out.push_str(&sg.primary_label);
        }
        out.push_byte(b'\n');
    }

    if has_loop_ctx || has_src {
        out.format_into("{}|\n", gbar.as_str());
    }

    let f = rep.fns.at(sg.fn_idx);
    let ir_tag = if rep.post_opt {
        "post-opt LIR"
    } else {
        "pre-opt"
    };
    let delta_tag = if sg.reduction == "order" {
        format(", {} -> {}", sg.before_big_o.as_str(), sg.after_big_o.as_str())
    } else {
        format(", {} (lower coeff)", sg.before_big_o.as_str())
    };
    if rep.has_runtime && sg.runtime_execs > 0 {
        let sug_unit = if rep.is_sample {
            "samples"
        } else {
            "execs"
        };
        let rx = format_count_compact(sg.runtime_execs);
        out.format_into(
            "{}= note: in `{}` [{}, {}, {}{}, {} {}]\n",
            gbar.as_str(),
            f.name.as_str(),
            sg.reduction,
            sg.confidence,
            ir_tag,
            delta_tag.as_str(),
            rx.as_str(),
            sug_unit,
        );
    } else {
        out.format_into(
            "{}= note: in `{}` [{}, {}, {}{}]\n",
            gbar.as_str(),
            f.name.as_str(),
            sg.reduction,
            sg.confidence,
            ir_tag,
            delta_tag.as_str(),
        );
    }
    if opts.verbose {
        out.format_into(
            "{}= note: polynomial: {} -> {}\n",
            gbar.as_str(),
            sg.before_full.as_str(),
            sg.after_full.as_str(),
        );
    }
    out.format_into("{}= help: {}\n", gbar.as_str(), sg.rewrite.as_str());

    if sg.diff_lines.len() != 0 {
        out.format_into("{}|\n", gbar.as_str());
        for di in 0..sg.diff_lines.len() {
            let dl = sg.diff_lines.at(di).as_str();
            if dl == "..." {
                out.push_str("...\n");
                continue;
            }
            let mut p: usize = 0;
            let mut ln: u32 = 0;
            while p < dl.len() && dl.byte_at(p) >= b'0' && dl.byte_at(p) <= b'9' {
                ln = ln.saturating_mul(10).saturating_add(dl.byte_at(p) - b'0');
                p += 1;
            }
            if p > 0 && p < dl.len() {
                let op = dl.byte_at(p);
                let body = dl.slice(p + 1, dl.len());
                push_gutter_num(out, ln, gw);
                out.push_byte(b' ');
                out.push_byte(op);
                out.push_byte(b' ');
                out.push_str(body);
                out.push_byte(b'\n');
            }
        }
        out.format_into("{}|\n", gbar.as_str());
    }
}

fn render_json(
    rep: &HotspotReport,
    shown: &Vector<usize>,
    shown_sugs: &Vector<usize>,
    hidden_cold: usize,
    total_visible: usize,
    vis_rt_ops: u64,
    pct_denom: u64,
    opts: &HotspotOpts,
) String {
    let mut out = String::new();
    out.push_str("{\"schema_version\":1,\"mode\":");
    push_json_escaped(
        &mut out,
        if rep.has_runtime {
            "static+runtime"
        } else {
            "static"
        },
    );
    out.push_str(",\"profile_source\":");
    push_json_escaped(&mut out, opts.profile_source);
    out.push_str(",\"profile_mode\":");
    push_json_escaped(
        &mut out,
        if rep.is_sample {
            "sample"
        } else if rep.has_runtime {
            "block-counts"
        } else {
            "none"
        },
    );
    out.push_str(",\"sample_hz\":");
    out.push_u64(rep.sample_hz);
    out.push_str(",\"total_samples\":");
    out.push_u64(rep.total_samples);
    out.push_str(",\"profile\":");
    push_json_escaped(
        &mut out,
        if opts.profile_name.len() != 0 {
            opts.profile_name.as_str()
        } else if opts.opt_level > 0 {
            "release"
        } else {
            "debug"
        },
    );
    out.push_str(",\"opt_level\":");
    out.format_into("{}", opts.opt_level);
    out.push_str(",\"post_opt\":");
    out.push_str(
        if rep.post_opt {
            "true"
        } else {
            "false"
        },
    );
    out.push_str(",\"include_std\":");
    out.push_str(
        if opts.include_std {
            "true"
        } else {
            "false"
        },
    );
    out.push_str(",\"exit_code\":");
    out.format_into("{}", opts.child_exit_code);
    out.push_str(",\"total_functions\":");
    out.push_u64(rep.fns.len() as u64);
    out.push_str(",\"visible_functions\":");
    out.push_u64(total_visible as u64);
    out.push_str(",\"visible_runtime_ops\":");
    out.push_u64(vis_rt_ops);
    out.push_str(",\"total_runtime_ops\":");
    out.push_u64(rep.total_rt_ops);
    out.push_str(",\"total_runtime_blocks\":");
    out.push_u64(rep.total_rt_blocks);
    out.push_str(",\"matched_profile_entries\":");
    out.push_u64(rep.matched_profile_entries as u64);
    out.push_str(",\"hotspots\":[");
    for idx in 0..shown.len() {
        if idx != 0 {
            out.push_byte(b',');
        }
        let fi = shown[idx];
        let f = rep.fns.at(fi);
        out.push_str("{\"rank\":");
        out.push_u64((idx + 1) as u64);
        out.push_str(",\"name\":");
        push_json_escaped(&mut out, &f.name);
        out.push_str(",\"symbol\":");
        push_json_escaped(&mut out, &f.symbol);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &f.file);
        out.push_str(",\"line\":");
        out.push_u64(f.line);
        out.push_str(",\"package\":");
        push_json_escaped(&mut out, &f.pkg_name);
        out.push_str(",\"self_big_o\":");
        push_json_escaped(&mut out, f.self_poly.format_big_o().as_str());
        out.push_str(",\"self_full\":");
        push_json_escaped(&mut out, f.self_poly.format_full().as_str());
        out.push_str(",\"incl_big_o\":");
        push_json_escaped(&mut out, f.incl_poly.format_big_o().as_str());
        out.push_str(",\"incl_full\":");
        push_json_escaped(&mut out, f.incl_poly.format_full().as_str());
        out.push_str(",\"max_loop_depth\":");
        out.push_u64(f.max_loop_depth);
        out.push_str(",\"post_opt_insts\":");
        out.push_u64(f.post_opt_insts);
        out.push_str(",\"recursion\":");
        push_json_escaped(&mut out, rec_kind_name(f.recursion));
        out.push_str(",\"allocs_in_loops\":");
        out.push_u64(f.allocs_in_loops);
        out.push_str(",\"indirect_in_loops\":");
        out.push_u64(f.indirect_in_loops);
        out.push_str(",\"runtime_calls\":");
        out.push_u64(f.rt_calls);
        out.push_str(",\"runtime_blocks\":");
        out.push_u64(f.rt_blocks);
        out.push_str(",\"runtime_self_ops\":");
        out.push_u64(f.rt_self_ops);
        out.push_str(",\"runtime_incl_ops\":");
        out.push_u64(f.rt_incl_ops);
        out.push_str(",\"runtime_self_pct\":");
        let j_spct = format_pct_tenths(f.rt_self_ops, pct_denom);
        out.push_string(&j_spct);
        out.push_str(",\"runtime_incl_pct\":");
        let j_incl_capped = if f.rt_incl_ops > pct_denom {
            pct_denom
        } else {
            f.rt_incl_ops
        };
        let j_ipct = format_pct_tenths(j_incl_capped, pct_denom);
        out.push_string(&j_ipct);
        out.push_str(",\"hottest_line\":");
        out.push_u64(f.rt_hottest_line);
        out.push_str(",\"hottest_block_execs\":");
        out.push_u64(f.rt_hottest_execs);
        out.push_str(",\"hot_pc_offset\":");
        out.push_u64(f.rt_hot_pc_off);
        out.push_str(",\"observed_max_trips\":");
        out.push_u64(f.rt_obs_max_trips);
        out.push_str(",\"callers\":[");
        let mut first_c = true;
        for ci in 0..f.in_edges.len() {
            let e = rep.edges.at(f.in_edges[ci]);
            let caller = rep.fns.at(e.caller);
            if !visible_fn(caller, opts.include_std) {
                continue;
            }
            if !first_c {
                out.push_byte(b',');
            }
            first_c = false;
            out.push_str("{\"name\":");
            push_json_escaped(&mut out, &caller.name);
            out.push_str(",\"file\":");
            push_json_escaped(&mut out, &caller.file);
            out.push_str(",\"line\":");
            out.push_u64(e.line);
            out.push_str(",\"loop_depth\":");
            out.push_u64(e.loop_depth);
            out.push_str(",\"site_mult\":");
            push_json_escaped(&mut out, e.site_mult.format_full().as_str());
            out.push_str(",\"runtime_calls\":");
            out.push_u64(e.runtime_calls);
            out.push_byte(b'}');
        }
        out.push_str("],\"callees\":[");
        let mut first_o = true;
        for ci in 0..f.out_edges.len() {
            let e = rep.edges.at(f.out_edges[ci]);
            let callee = rep.fns.at(e.callee);
            if !visible_fn(callee, opts.include_std) {
                continue;
            }
            if !first_o {
                out.push_byte(b',');
            }
            first_o = false;
            let amp = e.site_mult.mul_interproc(&callee.incl_poly);
            out.push_str("{\"name\":");
            push_json_escaped(&mut out, &callee.name);
            out.push_str(",\"file\":");
            push_json_escaped(&mut out, &f.file);
            out.push_str(",\"line\":");
            out.push_u64(e.line);
            out.push_str(",\"loop_depth\":");
            out.push_u64(e.loop_depth);
            out.push_str(",\"site_mult\":");
            push_json_escaped(&mut out, e.site_mult.format_full().as_str());
            out.push_str(",\"callee_big_o\":");
            push_json_escaped(&mut out, callee.incl_poly.format_big_o().as_str());
            out.push_str(",\"amplified_big_o\":");
            push_json_escaped(&mut out, amp.format_big_o().as_str());
            out.push_str(",\"runtime_calls\":");
            out.push_u64(e.runtime_calls);
            out.push_byte(b'}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"external_hotspots\":[");
    let ext_json_lim = if rep.ext_samples.len() < 32 {
        rep.ext_samples.len()
    } else {
        32usize
    };
    for ei in 0..ext_json_lim {
        if ei != 0 {
            out.push_byte(b',');
        }
        let ex = rep.ext_samples.at(ei);
        out.push_str("{\"name\":");
        push_json_escaped(&mut out, &ex.name);
        out.push_str(",\"self_samples\":");
        out.push_u64(ex.self_samples);
        out.push_str(",\"incl_samples\":");
        out.push_u64(ex.incl_samples);
        out.push_str(",\"self_pct\":");
        let ep = format_pct_tenths(ex.self_samples, pct_denom);
        out.push_string(&ep);
        out.push_byte(b'}');
    }
    out.push_str("],\"alerts\":[");
    for ai in 0..rep.alerts.len() {
        if ai != 0 {
            out.push_byte(b',');
        }
        let al = rep.alerts.at(ai);
        out.push_str("{\"kind\":");
        push_json_escaped(&mut out, al.kind);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &al.file);
        out.push_str(",\"line\":");
        out.push_u64(al.line);
        out.push_str(",\"detail\":");
        push_json_escaped(&mut out, &al.detail);
        out.push_str(",\"runtime_calls\":");
        out.push_u64(al.runtime_calls);
        out.push_byte(b'}');
    }
    out.push_str("],\"hidden_cold_suggestions\":");
    out.push_u64(hidden_cold as u64);
    out.push_str(",\"suggestions\":[");
    for si in 0..shown_sugs.len() {
        if si != 0 {
            out.push_byte(b',');
        }
        let sg = rep.suggestions.at(shown_sugs[si]);
        out.push_str("{\"kind\":");
        push_json_escaped(&mut out, sg.kind);
        out.push_str(",\"reduction\":");
        push_json_escaped(&mut out, sg.reduction);
        out.push_str(",\"confidence\":");
        push_json_escaped(&mut out, sg.confidence);
        out.push_str(",\"function\":");
        push_json_escaped(&mut out, &rep.fns.at(sg.fn_idx).name);
        out.push_str(",\"file\":");
        push_json_escaped(&mut out, &sg.file);
        out.push_str(",\"line\":");
        out.push_u64(sg.line);
        out.push_str(",\"col\":");
        out.push_u64(sg.col);
        out.push_str(",\"loop_line\":");
        out.push_u64(sg.loop_line);
        out.push_str(",\"before_big_o\":");
        push_json_escaped(&mut out, &sg.before_big_o);
        out.push_str(",\"after_big_o\":");
        push_json_escaped(&mut out, &sg.after_big_o);
        out.push_str(",\"before_full\":");
        push_json_escaped(&mut out, &sg.before_full);
        out.push_str(",\"after_full\":");
        push_json_escaped(&mut out, &sg.after_full);
        out.push_str(",\"runtime_execs\":");
        out.push_u64(sg.runtime_execs);
        out.push_str(",\"summary\":");
        push_json_escaped(&mut out, &sg.summary);
        out.push_str(",\"rewrite\":");
        push_json_escaped(&mut out, &sg.rewrite);
        out.push_byte(b'}');
    }
    out.push_str("]}\n");
    return out;
}

/// Read a `SC_BLOCK_PROFILE` file into a String, returning None on I/O failure.
pub(package) fn read_profile_file(path: str) Option<String> {
    return loader::read_file(path);
}
