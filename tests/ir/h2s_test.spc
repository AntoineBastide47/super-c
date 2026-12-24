// Core IR and post-LIR-inline heap-to-stack conversion tests:
// - Rung 3 (`h::compile_c_user` + `h::c_fn`): verifies `Box<T, Global>`, bounded `Vector<T, Global>`,
//   and bounded `String<Global>` drop heap allocation/deallocation calls in emitted C while escaping,
//   unbounded, `capacity()`-observing, and oversized containers keep heap calls.
// - Rung 4 (`h::ExitBatch` + `SC_LEAK_CHECK=fatal` + `SC_INLINE=0` parity): verifies runtime results
//   and zero heap leaks for POD and destructible (`Free`) elements, early returns, loop-scoped blocks,
//   `requires` bounds, branch guards, `v.len() < C` guards, and outer-loop `clear()` reuse.
import tests::harness as h;

// Rung 3: Core IR heap-to-stack promotion and conservative rejection checks in emitted C.
@test
fn core_h2s_cemit_promotions_and_rejections() {
    let src = M"(
struct Pair {
    a: i64,
    b: i64,
}

fn sum_slice(xs: []i64) i64 {
    let mut s: i64 = 0;
    for i in 0..xs.len() {
        s += xs[i];
    }
    return s;
}

fn box_fixed(x: i64, y: i64) i64 {
    let mut b = Box::<Pair>::new(Pair { a: x, b: y });
    b.deref_mut().a += 5;
    return b.get().a + b.get().b;
}

fn vec_with_cap_const(x: i64) i64 {
    let mut v = Vector::<i64>::with_capacity(8);
    for i in 0..8 {
        v.push(x + i as i64);
    }
    return sum_slice(v.as_slice());
}

fn vec_new_counted_loop(x: i64) i64 {
    let mut v = Vector::<i64>::new();
    for i in 0..6 {
        v.push(x + i as i64);
    }
    return sum_slice(v.as_slice());
}

fn vec_new_branch_bound(n: usize, x: i64) i64 {
    if n > 10 {
        return 0;
    }
    let mut v = Vector::<i64>::new();
    for i in 0..n {
        v.push(x + i as i64);
    }
    return sum_slice(&v);
}

fn vec_len_guard_loop(n: usize) i64 {
    let mut v = Vector::<i64>::new();
    for i in 0..n {
        if v.len() < 6 {
            v.push(i as i64);
        }
    }
    return sum_slice(v.as_slice());
}

fn vec_outer_clear_reuse(outer: usize) i64 {
    let mut v = Vector::<i64>::new();
    let mut acc: i64 = 0;
    for i in 0..outer {
        v.clear();
        for j in 0..4 {
            v.push(i as i64 + j as i64);
        }
        acc += sum_slice(v.as_slice());
    }
    return acc;
}

fn str_bounded_large(x: u8) usize {
    let mut s = String::with_capacity(48);
    s.push_str("abcdefghijklmnopqrstuvwxyz012345");
    s.push_byte(x);
    return s.len();
}

// Negative cases that MUST stay heap-allocated:
fn box_escapes(x: i64) Box<i64> {
    return Box::<i64>::new(x);
}

fn vec_escapes(x: i64) Vector<i64> {
    let mut v = Vector::<i64>::with_capacity(4);
    v.push(x);
    return v;
}

fn vec_unbounded_loop(n: usize) i64 {
    let mut v = Vector::<i64>::new();
    for i in 0..n {
        v.push(i as i64);
    }
    return sum_slice(v.as_slice());
}

fn vec_observes_cap(x: i64) usize {
    let mut v = Vector::<i64>::new();
    v.push(x);
    return v.capacity();
}

fn stash_slice(out: &mut *const i64, xs: []i64) {
    *out = xs.as_ptr();
}

fn vec_slice_escapes_callee(x: i64, out: &mut *const i64) i64 {
    let mut v = Vector::<i64>::with_capacity(4);
    v.push(x);
    stash_slice(out, &v);
    return *v.at(0);
}

fn bump_vec(v: &mut &mut Vector<i64>) {
    v.push(99);
}

fn vec_mut_ref_to_mut_ref(x: i64) i64 {
    let mut v = Vector::<i64>::new();
    v.push(x);
    let mut mv = &mut v;
    bump_vec(&mut mv);
    return *v.at(0) + *v.at(1);
}

fn vec_oversized(x: i64) i64 {
    let mut v = Vector::<i64>::with_capacity(64);
    v.push(x);
    return *v.at(0);
}

fn main() i32 {
    let b = box_escapes(1);
    let v = vec_escapes(2);
    let mut leaked: *const i64 = null;
    let mut acc = box_fixed(1, 2) + vec_with_cap_const(3) + vec_new_counted_loop(4) + vec_new_branch_bound(5, 1) + vec_len_guard_loop(20) + vec_outer_clear_reuse(3) + vec_unbounded_loop(4) + vec_oversized(9) + vec_slice_escapes_callee(11, &mut leaked) + vec_mut_ref_to_mut_ref(5) + *b.get() + *v.at(0);
    acc += str_bounded_large(65u8) as i64 + vec_observes_cap(7) as i64;
    return (acc & 127) as i32;
}
)";
    let c = h::compile_c_user(src);
    assert(c.ok(), "core h2s C emission compiles");
    let code = unsafe str::from_cstr(c.code);

    // Promoted `Box<Pair>`: no `__new`, `__free`, or `Global__alloc` in `box_fixed`.
    let f_box = h::c_fn(code, "box_fixed");
    assert(!f_box.contains("__new") && !f_box.contains("__free") && !f_box.contains("Global__alloc"), f_box);

    // Promoted `Vector`: no `with_capacity`, no `__free`, no `Global__dealloc`.
    let f_vc = h::c_fn(code, "vec_with_cap_const");
    assert(!f_vc.contains("with_capacity") && !f_vc.contains("__free") && !f_vc.contains("Global__dealloc"), f_vc);

    let f_vn = h::c_fn(code, "vec_new_counted_loop");
    assert(!f_vn.contains("__free") && !f_vn.contains("Global__dealloc"), f_vn);

    let f_vr = h::c_fn(code, "vec_new_branch_bound");
    assert(!f_vr.contains("__free") && !f_vr.contains("Global__dealloc"), f_vr);

    let f_vg = h::c_fn(code, "vec_len_guard_loop");
    assert(!f_vg.contains("__free") && !f_vg.contains("Global__dealloc"), f_vg);

    let f_vo = h::c_fn(code, "vec_outer_clear_reuse");
    assert(!f_vo.contains("__free") && !f_vo.contains("Global__dealloc"), f_vo);

    let f_st = h::c_fn(code, "str_bounded_large");
    assert(!f_st.contains("with_capacity") && !f_st.contains("__free") && !f_st.contains("Global__dealloc"), f_st);

    // Negative cases MUST keep their heap free / constructor calls.
    let f_be = h::c_fn(code, "box_escapes");
    assert(f_be.contains("__new") || f_be.contains("Global__alloc") || f_be.contains("malloc"), f_be);

    let f_ve = h::c_fn(code, "vec_escapes");
    assert(f_ve.contains("with_capacity") || f_ve.contains("Global__alloc") || f_ve.contains("malloc"), f_ve);

    let f_vu = h::c_fn(code, "vec_unbounded_loop");
    assert(f_vu.contains("__free") || f_vu.contains("Global__dealloc") || f_vu.contains("free("), f_vu);

    let f_vcap = h::c_fn(code, "vec_observes_cap");
    assert(f_vcap.contains("__free") || f_vcap.contains("Global__dealloc") || f_vcap.contains("free("), f_vcap);

    let f_vov = h::c_fn(code, "vec_oversized");
    assert(f_vov.contains("with_capacity") || f_vov.contains("__free") || f_vov.contains("Global__dealloc"), f_vov);

    let f_vsc = h::c_fn(code, "vec_slice_escapes_callee");
    assert(f_vsc.contains("with_capacity") || f_vsc.contains("__free") || f_vsc.contains("Global__dealloc"), f_vsc);

    let f_vmr = h::c_fn(code, "vec_mut_ref_to_mut_ref");
    assert(f_vmr.contains("__free") || f_vmr.contains("Global__dealloc") || f_vmr.contains("free("), f_vmr);
}

// Rung 4: batched native execution + `SC_LEAK_CHECK=fatal` + `SC_INLINE=0` parity for POD and
// destructible (`Free`) promoted `Box`, `Vector`, and `String` containers.
@test
fn h2s_runtime_and_leak_check_parity() {
    let src = M"(
struct Pair {
    a: i64,
    b: i64,
}

fn sum_slice(xs: []i64) i64 {
    let mut s: i64 = 0;
    for i in 0..xs.len() {
        s += xs[i];
    }
    return s;
}

fn case_box_pod_and_scope(n: i64) i64 {
    let mut acc: i64 = 0;
    for i in 0..n {
        let mut b = Box::<Pair>::new(Pair { a: i, b: i * 2 });
        b.deref_mut().a += 1;
        acc += b.get().a + b.get().b;
    }
    return acc;
}

fn case_box_destructible(flag: bool) i64 {
    let mut s = String::from_str("hello world from heap-allocated string payload!");
    s.push_str(" extra bytes");
    let b = Box::<String>::new(s);
    if flag {
        return b.get().len() as i64;
    }
    return (b.get().len() + 1) as i64;
}

fn case_vec_destructible_early_return(early: bool) i64 {
    let mut v = Vector::<String>::with_capacity(4);
    for i in 0..4 {
        let mut s = String::from_str("012345678901234567890123456789");
        s.push_u64(i as u64);
        v.push(s);
        if early && i == 1 {
            return v.len() as i64;
        }
    }
    let mut tot: i64 = 0;
    for i in 0..v.len() {
        tot += v.at(i).len() as i64;
    }
    return tot;
}

fn case_vec_array_len_loop(xs: [i64; 6]) i64 {
    let mut v = Vector::<i64>::new();
    for i in 0..xs[0..6].len() {
        v.push(xs[i] * 2);
    }
    return sum_slice(&v);
}

fn case_vec_requires_and_branch(n: usize) i64 {
    if n > 8 {
        return -1;
    }
    let mut v = Vector::<i64>::with_capacity(n);
    for i in 0..n {
        v.push((i + 1) as i64);
    }
    return sum_slice(&v);
}

fn case_vec_len_guard_and_clear(outer: usize) i64 {
    let mut v = Vector::<i64>::new();
    let mut acc: i64 = 0;
    for i in 0..outer {
        v.clear();
        for j in 0usize..10usize {
            if v.len() < 5 {
                v.push((i + j) as i64);
            }
        }
        acc += sum_slice(&v);
    }
    return acc;
}

fn case_str_bounded(n: usize) i64 {
    if n > 4 {
        return -1;
    }
    let mut s = String::with_capacity(64);
    for _ in 0..n {
        s.push_str("abcdefghij");
    }
    s.push_byte(33u8);
    return s.len() as i64;
}

fn main() i32 {
    if case_box_pod_and_scope(5) != 35 {
        return 1;
    }
    if case_box_destructible(true) != 59 || case_box_destructible(false) != 60 {
        return 2;
    }
    if case_vec_destructible_early_return(true) != 2 || case_vec_destructible_early_return(false) != 124 {
        return 3;
    }
    let arr: [i64; 6] = [1, 2, 3, 4, 5, 6];
    if case_vec_array_len_loop(arr) != 42 {
        return 4;
    }
    if case_vec_requires_and_branch(6) != 21 {
        return 5;
    }
    // outer=3: i=0 -> 0+1+2+3+4=10; i=1 -> 1+2+3+4+5=15; i=2 -> 2+3+4+5+6=20; total=45.
    if case_vec_len_guard_and_clear(3) != 45 {
        return 6;
    }
    if case_str_bounded(4) != 41 {
        return 7;
    }
    return 0;
}
)";
    let pa = h::diff_proj();
    let pb = h::diff_proj();
    pa.mkfile("main.spc", src);
    pb.mkfile("main.spc", src);
    let a = h::diff_build_in(pa, ["SC_INLINE=0", "SC_LEAK_CHECK=fatal"]);
    let b = h::diff_build_in(pb, ["SC_LEAK_CHECK=fatal"]);
    assert(a.built, a.diag.as_str());
    assert(b.built, b.diag.as_str());
    let ra = h::diff_run(&a, "");
    let rb = h::diff_run(&b, "");
    if ra.exit != 0 || rb.exit != 0 {
        eprintln(
            "h2s parity failed: A(exit {}, err '{}') vs B(exit {}, err '{}')",
            ra.exit,
            ra.err.as_str(),
            rb.exit,
            rb.err.as_str(),
        );
    }
    assert(ra.exit == 0, "SC_INLINE=0 leak-checked run exits 0");
    assert(rb.exit == 0, "h2s-enabled leak-checked run exits 0");
}
