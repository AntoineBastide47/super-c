// Shared LIR test helpers: parse-and-verify a textual package and share identical branch edges.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;

pub(package) fn parse_and_verify(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let p = q.unwrap();
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return p;
}

pub(package) fn share_edges(b: &mut Body) {
    let mut seen = Vector::<u32>::new();
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let at = (bk.start + bk.len - 1) as usize;
        let mut t = b.insts[at];
        if t.op == O_JMP {
            t.a = shared_edge(b, &mut seen, t.a);
        } else if t.op == O_BR {
            t.b = shared_edge(b, &mut seen, t.b);
            t.c = shared_edge(b, &mut seen, t.c);
        }
        b.insts[at] = t;
    }
}

// The edge of `seen` equal to edge `e` of `b`, else `e`, which `seen` takes.
fn shared_edge(b: &Body, seen: &mut Vector<u32>, e: u32) u32 {
    for j in 0..seen.len() {
        let s = seen[j];
        let mut same = b.edge_target(s) == b.edge_target(e) && b.edge_nargs(s) == b.edge_nargs(e);
        for q in 0..b.edge_nargs(e) {
            same = same && b.edge_arg(s, q) == b.edge_arg(e, q);
        }
        if same {
            return s;
        }
    }
    seen.push(e);
    return e;
}
