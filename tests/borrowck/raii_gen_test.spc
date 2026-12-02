// Deep-RAII generator: synthesizes programs over deeply nested owning types (chains of Option,
// Result<T, i32>, Result<Tr, E>, and Box wrapping a leaf Free type `Tr`, plus Option::None and
// Vector aggregates) and checks every ownership operation: scope-exit free, move-into-call,
// conditional move, binding reassignment (including variant switches), container deep-free, and
// nested switch in all three modes (move-out, borrow-peek, free-elaboration of a bound-but-not-moved
// payload).
//
// Soundness oracle: `Tr::free` prints its unique id in decimal. Every constructed value must be
// freed exactly once: the printed id multiset must equal the constructed id multiset (a missing id
// is a leak, a doubled id a double-free). All scenarios compile and run in one batch.
import tests::harness as h;
import stdio;
import stdlib;
import string as cstring;

// Ops the matrix exercises.
const OP_FREE: i32 = 0; // scope-exit auto-free of a deeply nested owner
const OP_CALL: i32 = 1; // move the whole nested value by value into a consumer that frees it
const OP_COND: i32 = 2; // conditional move: both true (moves into consumer) and false (scope-exit free)
const OP_REASSIGN: i32 = 3; // reassigning a Free binding frees the old value
const OP_VECTOR: i32 = 4; // a Vector of nested owners deep-frees every element
const OP_VPOP: i32 = 5; // pop moves one element out; both it and the remainder free once
const OP_SW_MOVE: i32 = 6; // nested switch moves the leaf Tr out; it frees at scope exit
const OP_SW_FREE: i32 = 7; // nested switch binds-but-doesn't-move the leaf -> free elaboration at the arm
const OP_SW_PEEK: i32 = 8; // nested borrow-peek; the scrutinee stays owned and frees at scope exit

// One batch holds the entire matrix (1,200+ ids, well under ID_CAP).
const ID_CAP: i32 = 2000;
const PROG_CAP: i32 = 4194304; // 4 MiB per-batch program buffer
const CALLS_CAP: i32 = 65536;

// TR_PRE: putchar binding + the leaf tracker whose `free` prints its id in decimal and a space.
const TR_PRE: str = "extern \"C\" { fn putchar(c: i32) i32; }\nfn pr(n: i32) { if n >= 10 { pr(n / 10); } unsafe putchar(48 + n % 10); }\nstruct Tr { pub id: i32 }\nextend Tr as Free { fn free(self: &mut Tr) { pr(self.id); unsafe putchar(32); } }\n";

// Zero-initialized bounded scratch buffers.
struct Buf16 {
    pub b: [char; 16],
}
struct Buf64 {
    pub b: [char; 64],
}
struct Buf256 {
    pub b: [char; 256],
}
struct Buf1024 {
    pub b: [char; 1024],
}
struct Buf2048 {
    pub b: [char; 2048],
}
struct Buf8192 {
    pub b: [char; 8192],
}

// Bounded append into `b` at offset `at` (cap-limited); returns the new end offset. Always NUL-terminates.
fn ap(b: *mut char, at: i32, cap: i32, s: *const char) i32 {
    let n = (unsafe cstring::strlen(s)) as i32;
    assert(at + n < cap, "raii-gen: a generated text fits its buffer");
    unsafe cstring::memcpy(b + at as usize, s, n as usize);
    let end = at + n;
    unsafe b[end as usize] = 0 as char;
    return end;
}

const fn id_need(op: i32) i32 {
    if op == OP_COND || op == OP_REASSIGN || op == OP_VPOP {
        return 2;
    }
    if op == OP_VECTOR {
        return 3;
    }
    return 1;
}

// The Super-C TYPE for shape[p..], e.g. "OR" -> "Option<Result<Tr, i32>>",
// "E" -> "Result<Tr, Tr>" (owning Err payload with an owning Ok variant too).
fn ty(b: *mut char, at: i32, cap: i32, sh: *const char, p: i32) i32 {
    let c = unsafe sh[p as usize];
    if c == 0 as char {
        return ap(b, at, cap, "Tr".ptr() as *const char);
    }
    if c == 'O' {
        let mut a = ap(b, at, cap, "Option<".ptr() as *const char);
        a = ty(b, a, cap, sh, p + 1);
        return ap(b, a, cap, ">".ptr() as *const char);
    }
    if c == 'R' {
        let mut a = ap(b, at, cap, "Result<".ptr() as *const char);
        a = ty(b, a, cap, sh, p + 1);
        return ap(b, a, cap, ", i32>".ptr() as *const char);
    }
    if c == 'E' {
        let mut a = ap(b, at, cap, "Result<Tr, ".ptr() as *const char);
        a = ty(b, a, cap, sh, p + 1);
        return ap(b, a, cap, ">".ptr() as *const char);
    }
    let mut a = ap(b, at, cap, "Box<".ptr() as *const char);
    a = ty(b, a, cap, sh, p + 1);
    return ap(b, a, cap, ">".ptr() as *const char);
}

// A Super-C EXPRESSION building shape[p..] wrapping a single `Tr { id: <id_expr> }`.
fn bld_expr(b: *mut char, at: i32, cap: i32, sh: *const char, p: i32, id_expr: *const char) i32 {
    let c = unsafe sh[p as usize];
    if c == 0 as char {
        let mut t = Buf1024 {};
        unsafe stdio::snprintf(&mut t.b[0], 1024, "Tr { id: %s }".ptr() as *const char, id_expr);
        return ap(b, at, cap, &t.b[0]);
    }
    let mut inner = Buf1024 {};
    let _ = ty(&mut inner.b[0], 0, 1024, sh, p + 1);
    let innerp = (&inner.b[0]) as *const char;
    let mut hdr = Buf1024 {};
    if c == 'O' {
        unsafe stdio::snprintf(&mut hdr.b[0], 1024, "Option::<%s>::Some(".ptr() as *const char, innerp);
    } else if c == 'R' {
        unsafe stdio::snprintf(&mut hdr.b[0], 1024, "Result::<%s, i32>::Ok(".ptr() as *const char, innerp);
    } else if c == 'E' {
        unsafe stdio::snprintf(&mut hdr.b[0], 1024, "Result::<Tr, %s>::Err(".ptr() as *const char, innerp);
    } else {
        unsafe stdio::snprintf(&mut hdr.b[0], 1024, "Box::<%s>::new(".ptr() as *const char, innerp);
    }
    let mut a = ap(b, at, cap, &hdr.b[0]);
    a = bld_expr(b, a, cap, sh, p + 1, id_expr);
    return ap(b, a, cap, ")".ptr() as *const char);
}

fn bld(b: *mut char, at: i32, cap: i32, sh: *const char, p: i32, id: i32) i32 {
    let mut num = Buf16 {};
    unsafe stdio::snprintf(&mut num.b[0], 16, "%d".ptr() as *const char, id);
    return bld_expr(b, at, cap, sh, p, &num.b[0]);
}

// A nested switch over an O/R/E chain. mode 0: move the leaf Tr out (yields Tr); 1: read the leaf id without
// moving it (the Tr frees at the arm, yields i32); 2: borrow-peek through `&` (yields i32, scrutinee owned).
// Dead arms are never taken but must type-check, so they yield a throwaway.
fn sw(b: *mut char, at: i32, cap: i32, sh: *const char, p: i32, var: *const char, mode: i32, top: i32) i32 {
    let c = unsafe sh[p as usize];
    if c == 0 as char {
        if mode == 0 {
            return ap(b, at, cap, var);
        }
        let mut t = Buf1024 {};
        unsafe stdio::snprintf(&mut t.b[0], 1024, "%s.id".ptr() as *const char, var);
        return ap(b, at, cap, &t.b[0]);
    }
    let mut nv = Buf64 {};
    unsafe stdio::snprintf(&mut nv.b[0], 64, "%s_%d".ptr() as *const char, var, p);
    let nvp = (&nv.b[0]) as *const char;
    let pfx = if mode == 2 && top != 0 {
        "&".ptr() as *const char
    } else {
        "".ptr() as *const char
    };
    let dead = if mode == 0 {
        "Tr { id: 0 }".ptr() as *const char
    } else {
        "0".ptr() as *const char
    };
    let mut hdr = Buf256 {};
    if c == 'O' {
        unsafe stdio::snprintf(&mut hdr.b[0], 256, "switch %s%s { Some(%s) => ".ptr() as *const char, pfx, var, nvp);
    } else if c == 'R' {
        unsafe stdio::snprintf(&mut hdr.b[0], 256, "switch %s%s { Ok(%s) => ".ptr() as *const char, pfx, var, nvp);
    } else {
        unsafe stdio::snprintf(&mut hdr.b[0], 256, "switch %s%s { Err(%s) => ".ptr() as *const char, pfx, var, nvp);
    }
    let mut a = ap(b, at, cap, &hdr.b[0]);
    a = sw(b, a, cap, sh, p + 1, nvp, mode, 0);
    let mut tail = Buf256 {};
    if c == 'O' {
        unsafe stdio::snprintf(&mut tail.b[0], 256, ", None => %s, }".ptr() as *const char, dead);
    } else if c == 'R' {
        unsafe stdio::snprintf(&mut tail.b[0], 256, ", Err(_) => %s, }".ptr() as *const char, dead);
    } else {
        unsafe stdio::snprintf(&mut tail.b[0], 256, ", Ok(_) => %s, }".ptr() as *const char, dead);
    }
    return ap(b, a, cap, &tail.b[0]);
}

// Whether `out`, the free trace (each freed id in decimal and a space), frees every id of `exp` exactly
// once and nothing else (order-independent: a missing id is a leak, a doubled one a double free).
fn frees_each_once(out: *const char, exp: &Vector<i32>) bool {
    if out == null {
        return false;
    }
    let mut left = Vector::<i32>::new();
    for _ in 0..ID_CAP + 1 {
        left.push(0);
    }
    for id in exp.iter() {
        left.set((*id) as usize, *left.at((*id) as usize) + 1);
    }
    let text = unsafe str::from_cstr(out);
    let mut n: i32 = -1;
    for i in 0..text.len() {
        let c = text.byte_at(i);
        if c >= b'0' && c <= b'9' {
            n = if n < 0 {
                0
            } else {
                n * 10
            } + (c - b'0') as i32;
            if n > ID_CAP {
                return false;
            }
        } else if c == b' ' && n >= 0 {
            if *left.at(n as usize) == 0 {
                return false;
            }
            left.set(n as usize, *left.at(n as usize) - 1);
            n = -1;
        } else {
            return false;
        }
    }
    for k in left.iter() {
        if *k != 0 {
            return false;
        }
    }
    return n < 0;
}

// A batch accumulator: scenario functions append into `prog`, their call lines into `calls`, and their
// constructed ids into `exp`. When the id budget fills, `flush` assembles + builds + runs the batch.
struct Gen {
    pub prog: *mut char,
    pub at: i32,
    pub calls: *mut char,
    pub cat: i32,
    pub exp: Vector<i32>,
    pub idc: i32,
    pub sc: i32,
    pub nbatch: i32,
}

fn new_gen() Gen {
    let p = (unsafe stdlib::malloc(PROG_CAP as usize)) as *mut char;
    let c = (unsafe stdlib::malloc(CALLS_CAP as usize)) as *mut char;
    unsafe c[0] = 0 as char;
    let mut g = Gen { prog: p, at: 0, calls: c, cat: 0, exp: Vector::<i32>::new(), idc: 0, sc: 0, nbatch: 0 };
    g.at = ap(g.prog, 0, PROG_CAP, TR_PRE.ptr() as *const char);
    return g;
}

extend Gen {
    // Record one id into the expected-free multiset.
    fn push_id(self: &mut Gen, id: i32) {
        self.exp.push(id);
    }

    // Emit one scenario for shape `sh` and operation `op`; flush first if the id budget would overflow.
    fn scenario(self: &mut Gen, sh: *const char, op: i32) {
        if self.idc + id_need(op) > ID_CAP {
            self.flush();
        }
        let mut tb = Buf1024 {};
        let _ = ty(&mut tb.b[0], 0, 1024, sh, 0);
        let tp = (&tb.b[0]) as *const char;
        let id0 = 1 + self.idc;
        self.idc = self.idc + 1;
        let mut id1 = 0;
        let mut id2 = 0;
        self.push_id(id0);
        if id_need(op) >= 2 {
            id1 = 1 + self.idc;
            self.idc = self.idc + 1;
            self.push_id(id1);
        }
        if id_need(op) >= 3 {
            id2 = 1 + self.idc;
            self.idc = self.idc + 1;
            self.push_id(id2);
        }

        let mut e0 = Buf2048 {};
        let _ = bld(&mut e0.b[0], 0, 2048, sh, 0, id0);
        let e0p = (&e0.b[0]) as *const char;
        let sc = self.sc;
        let mut fb = Buf8192 {};
        let fbp = (&fb.b[0]) as *const char;
        let mut cb = Buf256 {};
        let progp = self.prog;

        if op == OP_FREE {
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let v = %s; return 0; }\n".ptr() as *const char,
                sc,
                e0p,
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_CALL {
            unsafe stdio::snprintf(&mut fb.b[0], 8192, "fn c%d(v: %s) i32 { return 0; }\n".ptr() as *const char, sc, tp);
            self.at = ap(progp, self.at, PROG_CAP, fbp);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { return c%d(%s); }\n".ptr() as *const char,
                sc,
                sc,
                e0p,
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_COND {
            let mut ep = Buf2048 {};
            let _ = bld_expr(&mut ep.b[0], 0, 2048, sh, 0, "id".ptr() as *const char);
            unsafe stdio::snprintf(&mut fb.b[0], 8192, "fn c%d(v: %s) i32 { return 0; }\n".ptr() as *const char, sc, tp);
            self.at = ap(progp, self.at, PROG_CAP, fbp);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d(flag: bool, id: i32) i32 { let mut acc = 0; let v = %s; if flag { acc = c%d(v); } return acc; }\n".ptr() as *const char,
                sc,
                &ep.b[0],
                sc,
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_REASSIGN {
            let mut e1 = Buf2048 {};
            let _ = bld(&mut e1.b[0], 0, 2048, sh, 0, id1);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let mut v = %s; v = %s; return 0; }\n".ptr() as *const char,
                sc,
                e0p,
                &e1.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_VECTOR {
            let mut e1 = Buf2048 {};
            let mut e2 = Buf2048 {};
            let _ = bld(&mut e1.b[0], 0, 2048, sh, 0, id1);
            let _ = bld(&mut e2.b[0], 0, 2048, sh, 0, id2);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let mut vec = Vector::<%s>::new(); vec.push(%s); vec.push(%s); vec.push(%s); return 0; }\n".ptr() as *const char,
                sc,
                tp,
                e0p,
                &e1.b[0],
                &e2.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_VPOP {
            let mut e1 = Buf2048 {};
            let _ = bld(&mut e1.b[0], 0, 2048, sh, 0, id1);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let mut vec = Vector::<%s>::new(); vec.push(%s); vec.push(%s); let popped = vec.pop(); return 0; }\n".ptr() as *const char,
                sc,
                tp,
                e0p,
                &e1.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_SW_MOVE {
            let mut s_ = Buf8192 {};
            let _ = sw(&mut s_.b[0], 0, 8192, sh, 0, "v".ptr() as *const char, 0, 1);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let v = %s; let t = %s; return t.id; }\n".ptr() as *const char,
                sc,
                e0p,
                &s_.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_SW_FREE {
            let mut s_ = Buf8192 {};
            let _ = sw(&mut s_.b[0], 0, 8192, sh, 0, "v".ptr() as *const char, 1, 1);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let v = %s; return %s; }\n".ptr() as *const char,
                sc,
                e0p,
                &s_.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        } else if op == OP_SW_PEEK {
            let mut s_ = Buf8192 {};
            let _ = sw(&mut s_.b[0], 0, 8192, sh, 0, "v".ptr() as *const char, 2, 1);
            unsafe stdio::snprintf(
                &mut fb.b[0],
                8192,
                "fn sc%d() i32 { let v = %s; let r = %s; return r; }\n".ptr() as *const char,
                sc,
                e0p,
                &s_.b[0],
            );
            self.at = ap(progp, self.at, PROG_CAP, fbp);
        }

        if op == OP_COND {
            unsafe stdio::snprintf(
                &mut cb.b[0],
                256,
                "  acc = acc + sc%d(true, %d) + sc%d(false, %d);\n".ptr() as *const char,
                sc,
                id0,
                sc,
                id1,
            );
        } else {
            unsafe stdio::snprintf(&mut cb.b[0], 256, "  acc = acc + sc%d();\n".ptr() as *const char, sc);
        }
        self.cat = ap(self.calls, self.cat, CALLS_CAP, &cb.b[0]);
        self.sc = self.sc + 1;
    }

    // Allocate and record one expected-free id.
    fn next_id(self: &mut Gen) i32 {
        let id = 1 + self.idc;
        self.idc = self.idc + 1;
        self.push_id(id);
        return id;
    }

    // Add Option::None and dual-owning Result<Tr, Tr> variant-transition scenarios (reassigning
    // across None/Some and Ok/Err, taking None/Err switch arms, mixed Vectors, conditional moves).
    fn add_none_and_err_cases(self: &mut Gen) {
        if self.idc + 20 > ID_CAP {
            self.flush();
        }
        let ids: [i32; 16] = [
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
            self.next_id(),
        ];
        let mut fb = Buf8192 {};
        unsafe stdio::snprintf(
            &mut fb.b[0],
            8192,
            "fn take_opt_none(v: Option<Tr>) i32 { return 0; }\nfn take_res_both(v: Result<Tr, Tr>) i32 { return 0; }\nfn sc_none_cond(flag: bool, id: i32) i32 { let v0 = Option::<Tr>::None; let v1 = Result::<Tr, Tr>::Err(Tr { id: id }); let mut a = 0; if flag { a = take_opt_none(v0) + take_res_both(v1); } return a; }\nfn sc_none_and_err() i32 {\n  let n0 = Option::<Tr>::None;\n  let n1 = Option::<Option<Tr>>::Some(Option::<Tr>::None);\n  let n2 = Box::<Option<Tr>>::new(Option::<Tr>::None);\n  let n3 = Result::<Option<Tr>, Tr>::Ok(Option::<Tr>::None);\n  let mut o1 = Option::<Tr>::Some(Tr { id: %d }); o1 = Option::<Tr>::None; o1 = Option::<Tr>::Some(Tr { id: %d });\n  let mut o2 = Option::<Tr>::None; o2 = Option::<Tr>::Some(Tr { id: %d }); o2 = Option::<Tr>::None;\n  let mut ob = Option::<Box<Tr>>::Some(Box::<Tr>::new(Tr { id: %d })); ob = Option::<Box<Tr>>::None; ob = Option::<Box<Tr>>::Some(Box::<Tr>::new(Tr { id: %d }));\n  let mut r1 = Result::<Tr, Tr>::Ok(Tr { id: %d }); r1 = Result::<Tr, Tr>::Err(Tr { id: %d }); r1 = Result::<Tr, Tr>::Ok(Tr { id: %d });\n  let mut r2 = Result::<Tr, Tr>::Err(Tr { id: %d }); r2 = Result::<Tr, Tr>::Err(Tr { id: %d });\n  let sw_n = Option::<Tr>::None;\n  let pk = switch &sw_n { Some(v) => v.id, None => 9, };\n  let fr = switch sw_n { Some(v) => v.id, None => 7, };\n  let sw_m = Option::<Tr>::None;\n  let mv = switch sw_m { Some(x) => x, None => Tr { id: %d }, };\n  let mut vo = Vector::<Option<Tr>>::new();\n  vo.push(Option::<Tr>::Some(Tr { id: %d })); vo.push(Option::<Tr>::None); vo.push(Option::<Tr>::Some(Tr { id: %d }));\n  let po = vo.pop();\n  let mut vr = Vector::<Result<Tr, Tr>>::new();\n  vr.push(Result::<Tr, Tr>::Ok(Tr { id: %d })); vr.push(Result::<Tr, Tr>::Err(Tr { id: %d })); vr.push(Result::<Tr, Tr>::Err(Tr { id: %d }));\n  let pr_ = vr.pop();\n  return pk + fr + mv.id;\n}\n".ptr() as *const char,
            ids[0],
            ids[1],
            ids[2],
            ids[3],
            ids[4],
            ids[5],
            ids[6],
            ids[7],
            ids[8],
            ids[9],
            ids[10],
            ids[11],
            ids[12],
            ids[13],
            ids[14],
            ids[15],
        );
        self.at = ap(self.prog, self.at, PROG_CAP, &fb.b[0]);
        let cid0 = self.next_id();
        let cid1 = self.next_id();
        let mut cb = Buf256 {};
        unsafe stdio::snprintf(
            &mut cb.b[0],
            256,
            "  acc = acc + sc_none_and_err() + sc_none_cond(true, %d) + sc_none_cond(false, %d);\n".ptr() as *const char,
            cid0,
            cid1,
        );
        self.cat = ap(self.calls, self.cat, CALLS_CAP, &cb.b[0]);
        self.sc = self.sc + 1;
    }

    // Assemble the accumulated scenarios into one program, build + run it, and assert exit 0 with a matching
    // free multiset. Then reset for the next batch.
    fn flush(self: &mut Gen) {
        if self.sc == 0 {
            return;
        }
        self.at = ap(self.prog, self.at, PROG_CAP, "fn main() i32 { let mut acc = 0;\n".ptr() as *const char);
        self.at = ap(self.prog, self.at, PROG_CAP, self.calls);
        self.at = ap(
            self.prog,
            self.at,
            PROG_CAP,
            "  if acc == i32::MAX { unsafe putchar(33); }\n  return 0; }\n".ptr() as *const char,
        );
        let src = unsafe str::from_raw(self.prog as *const u8, self.at as usize);
        let r = h::compile_and_run(src);
        assert(r.built, "raii-gen: batch failed to build");
        assert_eq(r.exit, 0);
        assert(frees_each_once(r.out, &self.exp), "raii-gen: free multiset mismatch (leak or double-free)");
        self.at = ap(self.prog, 0, PROG_CAP, TR_PRE.ptr() as *const char);
        self.cat = 0;
        unsafe self.calls[0] = 0 as char;
        self.exp.clear();
        self.idc = 0;
        self.sc = 0;
        self.nbatch = self.nbatch + 1;
    }

    fn finish(self: &mut Gen) {
        self.flush();
        if self.prog != null {
            unsafe stdlib::free(self.prog);
            self.prog = null;
        }
        if self.calls != null {
            unsafe stdlib::free(self.calls);
            self.calls = null;
        }
    }
}

// Enumerate every shape over `alphabet` up to `max_depth` (length >= 1), emitting `op` for each.
fn enum_shapes(g: &mut Gen, sh: *mut char, at: i32, max_depth: i32, alphabet: *const char, op: i32) {
    if at > 0 {
        unsafe sh[at as usize] = 0 as char;
        g.scenario(sh, op);
    }
    if at == max_depth {
        return;
    }
    let alen = (unsafe cstring::strlen(alphabet)) as i32;
    for i in 0..alen {
        unsafe sh[at as usize] = unsafe alphabet[i as usize];
        enum_shapes(g, sh, at + 1, max_depth, alphabet, op);
    }
}

@test
fn raii_deep_matrix() {
    let mut g = new_gen();
    let mut sh = Buf16 {};
    // OR-switch shapes through depth 6 in all three switch modes.
    enum_shapes(&mut g, &mut sh.b[0], 0, 6, "OR".ptr() as *const char, OP_SW_MOVE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 6, "OR".ptr() as *const char, OP_SW_FREE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 6, "OR".ptr() as *const char, OP_SW_PEEK);
    // ORB general shapes: depth 5 for scope-exit drop glue, depth 3 for move/cond/reassign/Vector ops.
    enum_shapes(&mut g, &mut sh.b[0], 0, 5, "ORB".ptr() as *const char, OP_FREE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "ORB".ptr() as *const char, OP_CALL);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "ORB".ptr() as *const char, OP_COND);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "ORB".ptr() as *const char, OP_REASSIGN);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "ORB".ptr() as *const char, OP_VPOP);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "ORB".ptr() as *const char, OP_VECTOR);
    // Owning-Err Result<Tr, inner> chains (depth 3) across switch modes and ownership ops.
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "OE".ptr() as *const char, OP_SW_MOVE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "OE".ptr() as *const char, OP_SW_FREE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "OE".ptr() as *const char, OP_SW_PEEK);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "EB".ptr() as *const char, OP_FREE);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "EB".ptr() as *const char, OP_REASSIGN);
    enum_shapes(&mut g, &mut sh.b[0], 0, 3, "EB".ptr() as *const char, OP_VECTOR);
    // Option::None and dual-owning Result<Tr, Tr> variant switches and containers.
    g.add_none_and_err_cases();
    g.finish();
    assert_eq(g.nbatch, 1);
}
