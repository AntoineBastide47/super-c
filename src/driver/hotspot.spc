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
import emit::mangle as mangle;
import module::loader as loader;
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
const REC_IN_LOOP: u8 = 7;
const REC_IN_LOOP_CONST: u8 = 8;
const REC_FACTORIAL: u8 = 9;
const REC_SUPER_EXP: u8 = 10;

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
    allocs_in_loops: u32,
    indirect_in_loops: u32,
    self_poly: Poly,
    incl_poly: Poly,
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
    loop_line: u32,
    before_big_o: String,
    after_big_o: String,
    before_full: String,
    after_full: String,
    runtime_execs: u64,
    summary: String,
    rewrite: String,
    rank_score: u64,
}

pub(package) struct HotspotOpts {
    pub(package) static_only: bool,
    pub(package) include_std: bool,
    pub(package) json: bool,
    pub(package) suggest_only: bool,
    pub(package) top: usize, // 0 = all
    pub(package) profile_source: str<'static>, // "live", "file", "none"
    pub(package) child_exit_code: i32,
}

pub(package) struct HotspotReport {
    fns: Vector<FnRecord>,
    edges: Vector<CallEdge>,
    alerts: Vector<AlertRecord>,
    suggestions: Vector<RewriteSuggestion>,
    ranked: Vector<usize>,
    has_runtime: bool,
    total_rt_ops: u64,
    total_rt_blocks: u64,
    matched_profile_entries: usize,
    total_profile_entries: usize,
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
    if k == REC_IN_LOOP {
        return "recursive-in-loop";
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
    let written = compute_loop_written(b, &lp.members);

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

fn analyze_body(b: &ir::CoreBody, src: str, line_starts: &Vector<u32>, fn_line: u32) BodyAnalysis {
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

    // Classify each natural loop.
    for li in 0..loops.len() {
        classify_loop(b, src, loops.index_mut(li), &preds_off, &preds);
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

// Classify a recursive self-call inside one or more loops:
// returns `(rec_kind, branch_base, has_bitmask)`:
// - `REC_IN_LOOP_CONST` (O(K^n)) when enclosed only by constant-bounded loops with product K >= 2
// - `REC_FACTORIAL` (O(n!)) for shrinking-start/end range loops or visited-bitmask recursion
// - `REC_SUPER_EXP` (O(n^n)) for non-shrinking `0..n` loops with a separate decrementing/incrementing depth param
// - `REC_IN_LOOP` (O(2^n)) fallback for general recursion inside a loop (e.g. tree/AST traversal)
fn classify_rec_in_loop(b: &ir::CoreBody, src: str, ba: &BodyAnalysis, call_blk: u32) (u8, u8, bool) {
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
        if const_prod >= 2 {
            let kb = if const_prod > 16 {
                16u8
            } else {
                const_prod as u8
            };
            return (REC_IN_LOOP_CONST, kb, false);
        }
        return (REC_LINEAR, 0, false);
    }

    if lin_idx < 0 {
        return (REC_IN_LOOP, 2, false);
    }

    let lp = ba.loops.at(lin_idx as usize);
    let t = b.block(call_blk).term;
    if t.kind != ir::TM_CALL || t.args_len == 0 {
        return (REC_IN_LOOP, 2, false);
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

        // Factorial pattern 3: visited bitmask (`mask | (1 << i)` passed into `mask`).
        if is_bitor && lp.bound_local != ir::IR_NONE {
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

    return (REC_IN_LOOP, 2, false);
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
    if rk == REC_IN_LOOP {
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

fn strip_first_mod_prefix(s: str) str {
    let cut = s.find("__");
    if cut > 0 && cut as usize + 2 < s.len() {
        return s.slice(cut as usize + 2, s.len());
    }
    return s;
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
        let pnm = pe.name.as_str();
        let mut target: i64 = -1;
        // 1. Exact mangled symbol match.
        switch exact_map.get(&pe.name) {
            Some(idx) => {
                target = (*idx) as i64;
            },
            None => {},
        }
        // 2. Entry `main` alias (`__sc_user_main`, `__sc_main`, or `main`).
        if target < 0 && (pnm == "main" || pnm == "__sc_user_main" || pnm == "__sc_main") {
            let mk = String::from_str("main");
            switch exact_map.get(&mk) {
                Some(idx) => {
                    target = (*idx) as i64;
                },
                None => {},
            }
        }
        // 3. Stripped leading module prefix match (`mod__fn` <-> `fn`).
        if target < 0 {
            let stripped = strip_first_mod_prefix(pnm);
            if stripped.len() != pnm.len() {
                let sk = String::from_str(stripped);
                switch exact_map.get(&sk) {
                    Some(idx) => {
                        target = (*idx) as i64;
                    },
                    None => {
                        if !bare_dup.contains(&sk) {
                            switch bare_map.get(&sk) {
                                Some(idx) => {
                                    target = (*idx) as i64;
                                },
                                None => {},
                            }
                        }
                    },
                }
            }
        }
        // 4. Monomorphized generic instance match: `<sym>__<type_args>` -> `<sym>`.
        if target < 0 {
            let mut best_len: usize = 0;
            for fi in 0..fns.len() {
                let sym = fns.at(fi).symbol.as_str();
                if sym.len() > best_len && pnm.len() > sym.len() + 2 && pnm.starts_with(sym) && pnm.byte_at(sym.len()) == b'_' && pnm.byte_at(
                    sym.len() + 1,
                ) == b'_' {
                    best_len = sym.len();
                    target = fi as i64;
                }
            }
        }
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

pub(package) fn analyze(p: &loader::Package, keep: &irl::Keep, profile_text: str, has_runtime: bool) HotspotReport {
    let nmods = p.modules.len();
    let mut mod_lines = Vector::<Vector<u32>>::with_capacity(nmods);
    for m in 0..nmods {
        mod_lines.push(diag::line_starts_of(&p.modules.at(m).source));
    }

    let mut mg = mangle::Mangler::new(p);
    let mut fns = Vector::<FnRecord>::new();
    let mut def_to_fn = Map::<u64, usize>::new();
    let mut analyses = Vector::<BodyAnalysis>::new();

    // 1. Analyze every kept Core IR body individually.
    for ki in 0..keep.kept.len() {
        let kb = keep.kept.at(ki);
        let b = &kb.body;
        if b.owner.node == ast::NODE_NONE || b.owner.module as usize >= nmods {
            continue;
        }
        let m = b.owner.module;
        let node = b.owner.node;
        let md = p.modules.at(m as usize);
        if !md.has_ast {
            continue;
        }
        let a = p.module_ast_const(m);
        let sp = a.at_const(node).span;
        let line = span_line(mod_lines.at(m as usize), md.source.len(), sp);
        let (pkg_name, pkg_kind) = pkg_info(p, md.pkg);
        let name = fn_display_name(p, &mut mg, m, node, line);
        let mut sym = String::new();
        let nkind = a.at_const(node).kind;
        let mut is_const_fn = false;
        if nkind == ast::NodeKind::NODE_FUNCTION {
            let tgt = mg.method_target(m, node);
            let _ = mg.fn_sym(m, node, tgt, &mut sym);
            is_const_fn = a.ext(node).function.is_const();
        }
        let bare = String::from_str(strip_first_mod_prefix(&sym));

        let ba = analyze_body(b, &md.source, mod_lines.at(m as usize), line);
        let mut lheaders = Vector::<u32>::with_capacity(ba.loops.len());
        let mut lmembers = Vector::<Vector<bool>>::with_capacity(ba.loops.len());
        for li in 0..ba.loops.len() {
            lheaders.push(ba.loops.at(li).header);
            lmembers.push(ba.loops.at(li).members.clone());
        }

        let fi = fns.len();
        let dkey = m as u64 << 32 | node as u64;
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
                allocs_in_loops: 0,
                indirect_in_loops: 0,
                self_poly: ba.self_poly.clone_poly(),
                incl_poly: ba.self_poly.clone_poly(),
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
                rt_obs_max_trips: 0,
                rt_block_counts: Vector::<u64>::new(),
                out_edges: Vector::<usize>::new(),
                in_edges: Vector::<usize>::new(),
            },
        );
        analyses.push(ba);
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
                            if fns.at(fi).pkg_kind == PKG_PROJECT {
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
        let mut max_rec_sites: u32 = 0;
        let mut any_tail = false;
        let mut any_non_tail = false;
        let mut any_halved = false;
        let mut any_in_loop = false;
        let mut best_loop_rec: u8 = REC_NONE;
        let mut best_loop_branch: u8 = 0;
        let mut best_loop_bitmask = false;

        for gi in 0..grp.len() {
            let u = grp[gi];
            let mut u_rec_sites: u32 = 0;
            let kb = keep.kept.at(fns.at(u).kept_idx);
            let msrc = p.modules.at(kb.body.owner.module as usize).source.as_str();
            let oe = &fns.at(u).out_edges;
            for j in 0..oe.len() {
                let e = edges.at(oe[j]);
                if comp[e.callee] == comp[u] {
                    is_rec = true;
                    u_rec_sites += 1;
                    if e.is_tail_jump {
                        any_tail = true;
                    } else {
                        any_non_tail = true;
                        if call_arg_is_halved(&kb.body, msrc, e.block) {
                            any_halved = true;
                        }
                    }
                    if e.loop_depth > 0 {
                        any_in_loop = true;
                        let (rk, rb, bm) = if e.callee == u {
                            classify_rec_in_loop(&kb.body, msrc, analyses.at(u), e.block)
                        } else {
                            (REC_IN_LOOP, 2u8, false)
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
            if u_rec_sites > max_rec_sites {
                max_rec_sites = u_rec_sites;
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
                    let child_cost = e.site_mult.mul(&fns.at(e.callee).incl_poly);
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
                } else {
                    rec_kind = REC_IN_LOOP;
                    branch_b = 2;
                    rec_factor = Poly::exp_n(2);
                }
            } else if max_rec_sites >= 2 && any_halved {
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
            } else if max_rec_sites >= 2 {
                // Branching recursion T(n) = b*T(n-1) + f(n) -> O(b^n).
                rec_kind = REC_BRANCH;
                branch_b = clamp_u8(max_rec_sites, 8);
                rec_factor = Poly::exp_n(branch_b);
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
            let scc_total = base_adj.mul(&rec_factor);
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
                let new_self = self_adj.mul(&rec_factor);
                fns.index_mut(u).self_poly = new_self;
                fns.index_mut(u).incl_poly = scc_total.clone_poly();
                let is_hi_rec = rec_kind == REC_BRANCH || rec_kind == REC_IN_LOOP || rec_kind == REC_IN_LOOP_CONST || rec_kind == REC_FACTORIAL || rec_kind == REC_SUPER_EXP;
                if is_hi_rec && fns.at(u).pkg_kind == PKG_PROJECT {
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
                                "{} has {} recursion -> {} (full: {})",
                                fns.at(u).name.as_str(),
                                rec_kind_name(rec_kind),
                                fns.at(u).incl_poly.format_big_o().as_str(),
                                fns.at(u).incl_poly.format_full().as_str(),
                            ),
                            runtime_calls: 0,
                            severity_rank: fns.at(u).incl_poly.asymptotic_rank(),
                        },
                    );
                }
            }
        }
    }

    // 4. Link runtime profile if provided.
    let mut total_rt_ops: u64 = 0;
    let mut total_rt_blocks: u64 = 0;
    let mut matched_entries: usize = 0;
    let mut total_prof_entries: usize = 0;
    if has_runtime && profile_text.len() != 0 {
        let prof_entries = parse_block_profile(profile_text);
        total_prof_entries = prof_entries.len();
        let (to, tb, me) = apply_runtime_profile(&mut fns, &mut edges, &sccs, &comp, &prof_entries);
        total_rt_ops = to;
        total_rt_blocks = tb;
        matched_entries = me;
    }

    // 5. Generate complexity-amplification alerts (non-O(1) callee called inside a non-O(1) loop).
    for ei in 0..edges.len() {
        let e = edges.at(ei);
        if e.loop_depth == 0 || e.site_mult.is_const_order() {
            continue;
        }
        let caller = fns.at(e.caller);
        let callee = fns.at(e.callee);
        if caller.pkg_kind != PKG_PROJECT {
            continue;
        }
        if !callee.incl_poly.is_const_order() && e.caller != e.callee {
            let amp = e.site_mult.mul(&callee.incl_poly);
            alerts.push(
                AlertRecord {
                    kind: "amplified-call",
                    file: caller.file.clone(),
                    line: e.line,
                    detail: format(
                        "{} calls {} ({}) inside loop (mult {}) -> amplifies to {}",
                        caller.name.as_str(),
                        callee.name.as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        e.site_mult.format_full().as_str(),
                        amp.format_big_o().as_str(),
                    ),
                    runtime_calls: e.runtime_calls,
                    severity_rank: amp.asymptotic_rank(),
                },
            );
        }
    }

    // 6. Generate complexity-lowering rewrite suggestions (order + coefficient).
    let mut suggestions = collect_rewrite_suggestions(p, keep, &fns, &analyses, &edges, &comp, &def_to_fn, &mod_lines);

    // 7. Rank functions deterministically.
    let mut ranked = Vector::<usize>::with_capacity(fns.len());
    for i in 0..fns.len() {
        ranked.push(i);
    }
    let use_rt = has_runtime && total_rt_ops > 0;
    for i in 1..ranked.len() {
        let key = ranked[i];
        let mut j = i;
        while j > 0 && fn_ranks_before(fns.at(key), fns.at(ranked[j - 1]), use_rt) {
            ranked.set(j, ranked[j - 1]);
            j -= 1;
        }
        ranked.set(j, key);
    }

    // Sort alerts deterministically by runtime_calls (if profiled), severity_rank, file:line.
    for i in 1..alerts.len() {
        let mut j = i;
        while j > 0 && alert_ranks_before(alerts.at(j), alerts.at(j - 1), use_rt) {
            alerts.swap(j, j - 1);
            j -= 1;
        }
    }

    // Sort rewrite suggestions deterministically: order reductions first, then runtime impact, exact
    // before advisory, severity rank, and file:line.
    for i in 1..suggestions.len() {
        let mut j = i;
        while j > 0 && suggestion_ranks_before(suggestions.at(j), suggestions.at(j - 1), use_rt) {
            suggestions.swap(j, j - 1);
            j -= 1;
        }
    }

    return HotspotReport {
        fns: fns,
        edges: edges,
        alerts: alerts,
        suggestions: suggestions,
        ranked: ranked,
        has_runtime: use_rt,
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

// Compute every local potentially mutated (or mutably borrowed / dropped) inside `members`.
fn compute_loop_written(b: &ir::CoreBody, members: &Vector<bool>) Vector<bool> {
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
// (and optional additive setup term `extra_cost`).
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
            new_mult.mul(cp)
        } else {
            e.site_mult.mul(&fns.at(e.callee).incl_poly)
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

// True if `recv` already had `reserve` / `reserve_exact` / `with_capacity` called outside `members`.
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
        if cs == "reserve" || cs == "reserve_exact" {
            if t.args_len > 0 {
                let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                if r0 == recv {
                    return true;
                }
            }
        } else if cs == "with_capacity" || cs == "with_capacity_in" {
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
    analyses: &Vector<BodyAnalysis>,
    edges: &Vector<CallEdge>,
    comp: &Vector<u32>,
    def_to_fn: &Map<u64, usize>,
    mod_lines: &Vector<Vector<u32>>,
) Vector<RewriteSuggestion> {
    let mut out = Vector::<RewriteSuggestion>::new();
    let max_total: usize = 64;

    for fi in 0..fns.len() {
        let f = fns.at(fi);
        if f.pkg_kind != PKG_PROJECT || f.nb == 0 || f.nb > 4000 {
            continue;
        }
        let ki = f.kept_idx;
        let b = &keep.kept.at(ki).body;
        let ba = analyses.at(fi);
        let m = b.owner.module;
        let md = p.modules.at(m as usize);
        let src = md.source.as_str();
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
                        loop_line: f.line,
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
                        loop_line: f.line,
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
                    loop_line: f.line,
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
                    loop_line: f.line,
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
                    loop_line: f.line,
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
            loop_written.push(compute_loop_written(b, &ba.loops.at(li).members));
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

            hoisted_edge.set(j, true);
            let empty_p = Poly::zero();
            let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &hoisted_mult, null, &empty_p);
            let bef_ord = f.incl_poly.asymptotic_rank() >> 32;
            let aft_ord = after_incl.asymptotic_rank() >> 32;
            let red: str<'static> = if aft_ord < bef_ord {
                "order"
            } else {
                "coefficient"
            };
            let call_snip = span_snippet(src, t.span, 64);
            let expr_str = if call_snip.len() != 0 {
                call_snip
            } else {
                format("{}(...)", callee.name.as_str())
            };
            let guard_note = if callee.is_const_fn {
                ""
            } else {
                " (guard with loop condition if 0 trips possible)"
            };
            let rt_execs = if e.runtime_calls > 0 {
                e.runtime_calls
            } else if f.rt_obs_max_trips > 0 {
                f.rt_obs_max_trips
            } else {
                0u64
            };
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_incl.format_big_o();
            let bef_full = f.incl_poly.format_full();
            let aft_full = after_incl.format_full();
            out.push(
                RewriteSuggestion {
                    kind: "hoist-invariant-call",
                    reduction: red,
                    confidence: "exact",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    loop_line: outer_hoist_line,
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
                    rank_score: e.site_mult.mul(&callee.incl_poly).asymptotic_rank(),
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
            let c1 = Poly::constant(2);
            let setup = callee.incl_poly.clone_poly();
            let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &e.site_mult, &c1, &setup);
            if after_incl.asymptotic_rank() >> 32 >= f.incl_poly.asymptotic_rank() >> 32 {
                continue;
            }
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_incl.format_big_o();
            let bef_full = f.incl_poly.format_full();
            let aft_full = after_incl.format_full();
            let mut outer_line = e.line;
            for li in 0..nloops {
                if ba.loops.at(li).members[e.block as usize] {
                    let hl = ba.blk_line[ba.loops.at(li).header as usize];
                    if hl < outer_line {
                        outer_line = hl;
                    }
                }
            }
            out.push(
                RewriteSuggestion {
                    kind: "index-linear-lookup",
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    loop_line: outer_line,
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
                    rank_score: e.site_mult.mul(&callee.incl_poly).asymptotic_rank(),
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
                        out.push(
                            RewriteSuggestion {
                                kind: "submask-iteration",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                loop_line: out_line,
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
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                loop_line: out_line,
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
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                loop_line: out_line,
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
                        out.push(
                            RewriteSuggestion {
                                kind: "hoist-invariant-loop",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                loop_line: out_line,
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
                        out.push(
                            RewriteSuggestion {
                                kind: "prefix-sum",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                loop_line: out_line,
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
                    out.push(
                        RewriteSuggestion {
                            kind: "meet-in-the-middle",
                            reduction: "order",
                            confidence: "advisory",
                            fn_idx: fi,
                            file: f.file.clone(),
                            line: in_line,
                            loop_line: in_line,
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
                    if !emitted_inv_expr && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Slash as u8 || rv.c == tt::TokenType::Percent as u8) {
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
                                span_line(mod_lines.at(m as usize), src.len(), st.span)
                            } else {
                                ba.blk_line[blk]
                            };
                            let snip = span_snippet(src, st.span, 56);
                            let expr_s = if snip.len() != 0 {
                                snip
                            } else {
                                String::from_str("<invariant div/rem>")
                            };
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            out.push(
                                RewriteSuggestion {
                                    kind: "hoist-invariant-expr",
                                    reduction: "coefficient",
                                    confidence: "exact",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    loop_line: hline,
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
                                        "let _inv = {}; // move before loop at line {}",
                                        expr_s.as_str(),
                                        hline,
                                    ),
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
                            span_line(mod_lines.at(m as usize), src.len(), st.span)
                        } else {
                            ba.blk_line[blk]
                        };
                        let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1);
                        let bo = f.incl_poly.format_big_o();
                        out.push(
                            RewriteSuggestion {
                                kind: "discharge-bounds-check",
                                reduction: "coefficient",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: sline,
                                loop_line: hline,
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
                    span_line(mod_lines.at(m as usize), src.len(), t.span)
                } else {
                    ba.blk_line[blk]
                };

                // Detector C (std linear scan): `slice/vec.contains(...)` / `find(...)` inside loop.
                if !emitted_std_scan && is_linear_lookup_name(cs) && t.args_len >= 2 {
                    let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if r0 != ir::IR_NONE && !wr[r0 as usize] {
                        let vn = Poly::var_n();
                        let scan_cost = ba.blk_mult.at(blk).mul(&vn);
                        let bef_poly = f.incl_poly.add(&scan_cost);
                        let aft_poly = f.incl_poly.add(&vn);
                        out.push(
                            RewriteSuggestion {
                                kind: "index-linear-lookup",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: sline,
                                loop_line: hline,
                                before_big_o: bef_poly.format_big_o(),
                                after_big_o: aft_poly.format_big_o(),
                                before_full: bef_poly.format_full(),
                                after_full: aft_poly.format_full(),
                                runtime_execs: blk_rt,
                                summary: format(
                                    "repeated linear `{}` lookup inside loop in {} ({} -> {})",
                                    cs,
                                    f.name.as_str(),
                                    bef_poly.format_big_o().as_str(),
                                    aft_poly.format_big_o().as_str(),
                                ),
                                rewrite: format(
                                    "Index the searched collection into a Set/Map before loop at line {} to turn O(n) lookup into O(1)",
                                    hline,
                                ),
                                rank_score: bef_poly.asymptotic_rank(),
                            },
                        );
                        emitted_std_scan = true;
                        fn_sugs += 1;
                    }
                }

                // Detector D: Container growth (`push`/`push_str`/`insert`) inside a counted RangeLoop.
                if has_range && is_push_grow_name(cs) && t.args_len >= 2 {
                    let recv = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if recv != ir::IR_NONE {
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
                            let bstr = if range_bound_str.len() != 0 {
                                range_bound_str.as_str()
                            } else {
                                "n"
                            };
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, &lmult, 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            out.push(
                                RewriteSuggestion {
                                    kind: "preallocate-loop",
                                    reduction: "coefficient",
                                    confidence: "exact",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    loop_line: hline,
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
                                    rewrite: format(
                                        "{}.reserve({}); // insert before loop at line {}",
                                        vname.as_str(),
                                        bstr,
                                        hline,
                                    ),
                                    rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                },
                            );
                            fn_sugs += 1;
                        }
                    }
                }

                // Detector E: Double Map/Set lookup (`contains_key` + `get`/`get_mut`/`insert`) in same loop.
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
                                if contains_recv[ci] == r0 && contains_key[ci] == k0 {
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
                                    out.push(
                                        RewriteSuggestion {
                                            kind: "dedup-map-lookup",
                                            reduction: "coefficient",
                                            confidence: "exact",
                                            fn_idx: fi,
                                            file: f.file.clone(),
                                            line: sline,
                                            loop_line: hline,
                                            before_big_o: bo.clone(),
                                            after_big_o: bo,
                                            before_full: f.incl_poly.format_full(),
                                            after_full: after_p.format_full(),
                                            runtime_execs: blk_rt,
                                            summary: format(
                                                "duplicate lookup on `{}` in {} (contains_key @ L{} + {} @ L{}; 2x -> 1x hash probes)",
                                                mn,
                                                f.name.as_str(),
                                                contains_line[ci],
                                                cs,
                                                sline,
                                            ),
                                            rewrite: format(
                                                "Replace `{}.contains_key(&{})` + `{}.{}(&{})` with a single `switch {}.get_mut(&{})`",
                                                mn,
                                                kn,
                                                mn,
                                                cs,
                                                kn,
                                                mn,
                                                kn,
                                            ),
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

fn suggestion_ranks_before(a: &RewriteSuggestion, b: &RewriteSuggestion, use_rt: bool) bool {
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

fn fn_ranks_before(a: &FnRecord, b: &FnRecord, use_rt: bool) bool {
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
    if a.max_loop_depth != b.max_loop_depth {
        return a.max_loop_depth > b.max_loop_depth;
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
        s.format_into("alloc-in-loop({})", f.allocs_in_loops);
    }
    if f.indirect_in_loops > 0 {
        if s.len() != 0 {
            s.push_byte(b',');
        }
        s.format_into("indirect-in-loop({})", f.indirect_in_loops);
    }
    let mut amplified = false;
    for j in 0..f.out_edges.len() {
        let e = edges.at(f.out_edges[j]);
        if e.loop_depth > 0 && !e.site_mult.is_const_order() && !fns.at(e.callee).incl_poly.is_const_order() && e.caller != e.callee {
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

pub(package) fn print_report(rep: &HotspotReport, opts: &HotspotOpts) {
    let mut shown = Vector::<usize>::new();
    let mut total_visible: usize = 0;
    let mut vis_rt_ops: u64 = 0;
    for i in 0..rep.ranked.len() {
        let fi = rep.ranked[i];
        let f = rep.fns.at(fi);
        if !visible_fn(f, opts.include_std) {
            continue;
        }
        total_visible += 1;
        vis_rt_ops = vis_rt_ops.saturating_add(f.rt_self_ops);
        if opts.top == 0 || shown.len() < opts.top {
            shown.push(fi);
        }
    }
    let pct_denom = if !opts.include_std && vis_rt_ops > 0 {
        vis_rt_ops
    } else {
        rep.total_rt_ops
    };

    if opts.json {
        print_json(rep, &shown, total_visible, vis_rt_ops, pct_denom, opts);
        return;
    }

    // Header summary
    if rep.has_runtime {
        if !opts.include_std && vis_rt_ops != rep.total_rt_ops {
            println(
                "hotspot: static+runtime ({}, {} functions analyzed, {} visible, {} user ops / {} total ops, {} block execs)",
                opts.profile_source,
                rep.fns.len(),
                total_visible,
                vis_rt_ops,
                rep.total_rt_ops,
                rep.total_rt_blocks,
            );
        } else {
            println(
                "hotspot: static+runtime ({}, {} functions analyzed, {} visible, {} runtime ops, {} block execs)",
                opts.profile_source,
                rep.fns.len(),
                total_visible,
                rep.total_rt_ops,
                rep.total_rt_blocks,
            );
        }
    } else {
        println(
            "hotspot: static ({} functions analyzed, {} visible; run without --static for runtime profiling)",
            rep.fns.len(),
            total_visible,
        );
    }
    if shown.len() == 0 {
        println("hotspot: no matching functions found (pass --std to include std/ffi)");
        return;
    }

    if !opts.suggest_only {
        // Table header
        let mut hdr = String::new();
        push_padded_left(&mut hdr, "#", 3);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Function", 28);
        hdr.push_str("  ");
        if rep.has_runtime {
            push_padded_left(&mut hdr, "Self%", 6);
            hdr.push_str("  ");
            push_padded_left(&mut hdr, "Incl%", 6);
            hdr.push_str("  ");
            push_padded_left(&mut hdr, "Calls", 8);
            hdr.push_str("  ");
            push_padded_left(&mut hdr, "Trips", 7);
            hdr.push_str("  ");
        }
        push_padded_right(&mut hdr, "Self O()", 12);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Incl O()", 12);
        hdr.push_str("  ");
        push_padded_right(&mut hdr, "Full Complexity (Incl)", 26);
        hdr.push_str("  Location");
        println("{}", hdr.as_str());

        for idx in 0..shown.len() {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            let mut row = String::new();
            let rank_s = format("{}", idx + 1);
            push_padded_left(&mut row, &rank_s, 3);
            row.push_str("  ");
            push_padded_right(&mut row, &f.name, 28);
            row.push_str("  ");
            if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                let sp = format("{}%", format_pct_tenths(f.rt_self_ops, pct_denom).as_str());
                let ip = format("{}%", format_pct_tenths(incl_capped, pct_denom).as_str());
                let cs = format("{}", f.rt_calls);
                let ts = if f.rt_obs_max_trips > 0 {
                    format("~{}", f.rt_obs_max_trips)
                } else {
                    String::from_str("-")
                };
                push_padded_left(&mut row, &sp, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &ip, 6);
                row.push_str("  ");
                push_padded_left(&mut row, &cs, 8);
                row.push_str("  ");
                push_padded_left(&mut row, &ts, 7);
                row.push_str("  ");
            }
            let sbo = f.self_poly.format_big_o();
            let ibo = f.incl_poly.format_big_o();
            let ifull = f.incl_poly.format_full();
            push_padded_right(&mut row, &sbo, 12);
            row.push_str("  ");
            push_padded_right(&mut row, &ibo, 12);
            row.push_str("  ");
            push_padded_right(&mut row, &ifull, 26);
            row.push_str("  ");
            row.format_into("{}:{}", f.file.as_str(), f.line);
            let flags = build_flags_str(f, &rep.edges, &rep.fns);
            if flags.len() != 0 {
                row.format_into(" [{}]", flags.as_str());
            }
            println("{}", row.as_str());
        }

        // Linked Hotspot Call Graph (connect callers, callees, and hot blocks for top hotspots).
        let link_cap = if shown.len() < 10 {
            shown.len()
        } else {
            10usize
        };
        let mut printed_links = false;
        for idx in 0..link_cap {
            let fi = shown[idx];
            let f = rep.fns.at(fi);
            let has_detail = f.in_edges.len() != 0 || f.out_edges.len() != 0 || f.rt_hottest_execs > 0 || f.self_poly.format_full() != f.incl_poly.format_full();
            if !has_detail {
                continue;
            }
            if !printed_links {
                println("");
                println("Linked Hotspots:");
                printed_links = true;
            }
            let sfull = f.self_poly.format_full();
            let ifull = f.incl_poly.format_full();
            if rep.has_runtime {
                let incl_capped = if f.rt_incl_ops > pct_denom {
                    pct_denom
                } else {
                    f.rt_incl_ops
                };
                println(
                    "  {} ({}:{})  self={} [{}]  incl={} [{}]  rt: self {}% / incl {}% ({} ops)",
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    sfull.as_str(),
                    f.incl_poly.format_big_o().as_str(),
                    ifull.as_str(),
                    format_pct_tenths(f.rt_self_ops, pct_denom).as_str(),
                    format_pct_tenths(incl_capped, pct_denom).as_str(),
                    f.rt_incl_ops,
                );
            } else {
                println(
                    "  {} ({}:{})  self={} [{}]  incl={} [{}]",
                    f.name.as_str(),
                    f.file.as_str(),
                    f.line,
                    f.self_poly.format_big_o().as_str(),
                    sfull.as_str(),
                    f.incl_poly.format_big_o().as_str(),
                    ifull.as_str(),
                );
            }
            if rep.has_runtime && f.rt_hottest_execs > 0 {
                if f.rt_obs_max_trips > 0 {
                    println(
                        "    * hot block @ {}:{} ({} execs, max avg loop trips ~{})",
                        f.file.as_str(),
                        f.rt_hottest_line,
                        f.rt_hottest_execs,
                        f.rt_obs_max_trips,
                    );
                } else {
                    println(
                        "    * hot block @ {}:{} ({} execs)",
                        f.file.as_str(),
                        f.rt_hottest_line,
                        f.rt_hottest_execs,
                    );
                }
            }
            // Callers
            for ci in 0..f.in_edges.len() {
                let e = rep.edges.at(f.in_edges[ci]);
                let caller = rep.fns.at(e.caller);
                if !visible_fn(caller, opts.include_std) {
                    continue;
                }
                if rep.has_runtime {
                    println(
                        "    <- called by {} @ {}:{} (loop d={}, mult {}, {} calls)",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                        e.site_mult.format_full().as_str(),
                        e.runtime_calls,
                    );
                } else {
                    println(
                        "    <- called by {} @ {}:{} (loop d={}, mult {})",
                        caller.name.as_str(),
                        caller.file.as_str(),
                        e.line,
                        e.loop_depth,
                        e.site_mult.format_full().as_str(),
                    );
                }
            }
            // Callees
            for ci in 0..f.out_edges.len() {
                let e = rep.edges.at(f.out_edges[ci]);
                let callee = rep.fns.at(e.callee);
                if !visible_fn(callee, opts.include_std) {
                    continue;
                }
                let amp = e.site_mult.mul(&callee.incl_poly);
                if rep.has_runtime {
                    println(
                        "    -> calls {} @ {}:{} (loop d={}, mult {} * {} = {}, {} calls)",
                        callee.name.as_str(),
                        f.file.as_str(),
                        e.line,
                        e.loop_depth,
                        e.site_mult.format_full().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                        e.runtime_calls,
                    );
                } else {
                    println(
                        "    -> calls {} @ {}:{} (loop d={}, mult {} * {} = {})",
                        callee.name.as_str(),
                        f.file.as_str(),
                        e.line,
                        e.loop_depth,
                        e.site_mult.format_full().as_str(),
                        callee.incl_poly.format_big_o().as_str(),
                        amp.format_big_o().as_str(),
                    );
                }
            }
        }

        // Complexity & Amplification Alerts
        if rep.alerts.len() != 0 {
            println("");
            println("Hotspot Alerts ({}):", rep.alerts.len());
            let acap = if rep.alerts.len() < 15 {
                rep.alerts.len()
            } else {
                15usize
            };
            for ai in 0..acap {
                let al = rep.alerts.at(ai);
                if rep.has_runtime && al.runtime_calls > 0 {
                    println(
                        "  [{}] {}:{} {} ({} runtime calls)",
                        al.kind,
                        al.file.as_str(),
                        al.line,
                        al.detail.as_str(),
                        al.runtime_calls,
                    );
                } else {
                    println("  [{}] {}:{} {}", al.kind, al.file.as_str(), al.line, al.detail.as_str());
                }
            }
        }
    }

    // Complexity-Lowering Rewrite Suggestions
    if rep.suggestions.len() != 0 {
        println("");
        println("Rewrite Suggestions ({}):", rep.suggestions.len());
        let scap = if opts.top != 0 && opts.top < rep.suggestions.len() {
            opts.top
        } else if rep.suggestions.len() < 20 {
            rep.suggestions.len()
        } else {
            20usize
        };
        for si in 0..scap {
            let sg = rep.suggestions.at(si);
            if rep.has_runtime && sg.runtime_execs > 0 {
                println(
                    "  [{}/{}/{}] {}:{} {} ({} execs)",
                    sg.reduction,
                    sg.confidence,
                    sg.kind,
                    sg.file.as_str(),
                    sg.line,
                    sg.summary.as_str(),
                    sg.runtime_execs,
                );
            } else {
                println(
                    "  [{}/{}/{}] {}:{} {}",
                    sg.reduction,
                    sg.confidence,
                    sg.kind,
                    sg.file.as_str(),
                    sg.line,
                    sg.summary.as_str(),
                );
            }
            println(
                "    delta:   {} [{}]  ->  {} [{}]",
                sg.before_big_o.as_str(),
                sg.before_full.as_str(),
                sg.after_big_o.as_str(),
                sg.after_full.as_str(),
            );
            println("    rewrite: {}", sg.rewrite.as_str());
        }
    } else if opts.suggest_only {
        println("hotspot: no complexity-lowering rewrites found");
    }
}

fn print_json(
    rep: &HotspotReport,
    shown: &Vector<usize>,
    total_visible: usize,
    vis_rt_ops: u64,
    pct_denom: u64,
    opts: &HotspotOpts,
) {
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
            let amp = e.site_mult.mul(&callee.incl_poly);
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
    out.push_str("],\"suggestions\":[");
    for si in 0..rep.suggestions.len() {
        if si != 0 {
            out.push_byte(b',');
        }
        let sg = rep.suggestions.at(si);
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
    print("{}", out.as_str());
}

/// Read a `SC_BLOCK_PROFILE` file into a String, returning None on I/O failure.
pub(package) fn read_profile_file(path: str) Option<String> {
    return loader::read_file(path);
}
