// Tests for `std::math::approx`: accuracy bounds, FMA-contracted linear algebra, quaternion
// nlerp/slerp, vector elementary SIMD dispatch, and trap-free edge values.

import std::math::all as m;
import std::math::approx as approx;

const fn abs_f32(x: f32) f32 {
    return if x < 0.0 {
        -x
    } else {
        x
    };
}

const fn abs_f64(x: f64) f64 {
    return if x < 0.0 {
        -x
    } else {
        x
    };
}

@test
fn test_rcp_inversesqrt_div_f32() {
    let v = m::vec4::new(1.0, 2.0, 4.0, 16.0);
    let r0 = approx::rcp(v);
    assert(abs_f32(r0.x() - 1.0) < 0.01);
    assert(abs_f32(r0.y() - 0.5) < 0.01);
    assert(abs_f32(r0.z() - 0.25) < 0.01);
    assert(abs_f32(r0.w() - 0.0625) < 0.01);

    let r1 = approx::rcp_nr(v);
    assert(abs_f32(r1.x() - 1.0) < 1e-5);
    assert(abs_f32(r1.y() - 0.5) < 1e-5);
    assert(abs_f32(r1.z() - 0.25) < 1e-5);
    assert(abs_f32(r1.w() - 0.0625) < 1e-5);

    let rs = approx::inversesqrt(v);
    assert(abs_f32(rs.x() - 1.0) < 1e-5);
    assert(abs_f32(rs.y() - 0.70710678) < 1e-5);
    assert(abs_f32(rs.z() - 0.5) < 1e-5);
    assert(abs_f32(rs.w() - 0.25) < 1e-5);

    let a = m::vec4::new(10.0, 9.0, 8.0, 32.0);
    let q = approx::div(a, v);
    assert(abs_f32(q.x() - 10.0) < 1e-3);
    assert(abs_f32(q.y() - 4.5) < 5e-4);
    assert(abs_f32(q.z() - 2.0) < 2e-4);
    assert(abs_f32(q.w() - 2.0) < 2e-4);

    let v2 = m::vec2::new(4.0, 9.0);
    let rs2 = approx::inversesqrt(v2);
    assert(abs_f32(rs2.x() - 0.5) < 1e-4 && abs_f32(rs2.y() - 0.33333334) < 1e-4);

    let v3 = m::vec3::new(1.0, 4.0, 25.0);
    let rs3 = approx::inversesqrt(v3);
    assert(abs_f32(rs3.x() - 1.0) < 1e-4 && abs_f32(rs3.y() - 0.5) < 1e-4 && abs_f32(rs3.z() - 0.2) < 1e-4);

    assert(abs_f32(approx::rcp_nr(4.0f32) - 0.25) < 1e-4);
    assert(abs_f32(approx::inversesqrt(9.0f32) - 0.33333334) < 1e-4);
    assert(abs_f32(approx::div(7.0f32, 2.0f32) - 3.5) < 4e-4);
}

@test
fn test_rcp_inversesqrt_div_f64() {
    let v = m::dvec4::new(1.0, 4.0, 9.0, 16.0);
    let r1 = approx::rcp_nr(v);
    assert(abs_f64(r1.x() - 1.0) < 1e-4);
    assert(abs_f64(r1.y() - 0.25) < 1e-4);
    assert(abs_f64(r1.z() - 1.0 / 9.0) < 1e-4);
    assert(abs_f64(r1.w() - 0.0625) < 1e-4);

    let rs = approx::inversesqrt(v);
    assert(abs_f64(rs.x() - 1.0) < 1e-4);
    assert(abs_f64(rs.y() - 0.5) < 1e-4);
    assert(abs_f64(rs.z() - 1.0 / 3.0) < 1e-4);
    assert(abs_f64(rs.w() - 0.25) < 1e-4);

    let d = approx::div(m::dvec3::new(3.0, 6.0, 10.0), m::dvec3::new(2.0, 3.0, 4.0));
    assert(abs_f64(d.x() - 1.5) < 1e-4 && abs_f64(d.y() - 2.0) < 1e-4 && abs_f64(d.z() - 2.5) < 1e-4);
}

@test
fn test_normalize_types() {
    let v2 = approx::normalize(m::vec2::new(3.0, 4.0));
    assert(abs_f32(v2.x() - 0.6) < 1e-4 && abs_f32(v2.y() - 0.8) < 1e-4);

    let v3 = approx::normalize(m::vec3::new(1.0, 2.0, 2.0));
    assert(abs_f32(m::length(v3) - 1.0) < 1e-4);

    let v4 = approx::normalize(m::vec4::new(1.0, 2.0, 3.0, 4.0));
    assert(abs_f32(m::length(v4) - 1.0) < 1e-5);

    let q = approx::normalize(m::quat::new(1.0, 2.0, 3.0, 4.0));
    assert(abs_f32(m::length(q) - 1.0) < 1e-5);

    let dq_raw = m::dualquat::new(m::quat::new(2.0, 0.0, 0.0, 0.0), m::quat::new(0.0, 4.0, 6.0, 8.0));
    let dq = approx::normalize(dq_raw);
    assert(abs_f32(m::length(dq.real) - 1.0) < 1e-5);
    assert(abs_f32(dq.dual.x - 2.0) < 1e-4 && abs_f32(dq.dual.y - 3.0) < 1e-4 && abs_f32(dq.dual.z - 4.0) < 1e-4);

    let arr = [3.0f32, 4.0, 0.0, 0.0, 12.0];
    let lv = m::LargeVec::<f32>::from_slice(arr[0..5]);
    let lvn = approx::normalized(&lv);
    let exact = lv.normalized();
    for i in 0..lv.len() {
        assert(abs_f32(lvn[i] - exact[i]) < 1e-5);
    }
}

@test
fn test_min_max_clamp() {
    let a = m::vec4::new(-2.0, 5.0, 1.5, 10.0);
    let b = m::vec4::new(0.0, 3.0, 2.5, 4.0);
    let mn = approx::min(a, b);
    let mx = approx::max(a, b);
    assert(mn.x() == -2.0 && mn.y() == 3.0 && mn.z() == 1.5 && mn.w() == 4.0);
    assert(mx.x() == 0.0 && mx.y() == 5.0 && mx.z() == 2.5 && mx.w() == 10.0);

    let cl = approx::clamp(a, m::vec4::splat(0.0), m::vec4::splat(4.0));
    assert(cl.x() == 0.0 && cl.y() == 4.0 && cl.z() == 1.5 && cl.w() == 4.0);

    let c3 = approx::clamp(m::vec3::new(-1.0, 0.5, 2.0), m::vec3::splat(0.0), m::vec3::splat(1.0));
    assert(c3.x() == 0.0 && c3.y() == 0.5 && c3.z() == 1.0);
    assert(approx::clamp(5.0f32, 0.0f32, 3.0f32) == 3.0);
    assert(approx::min(2.0f64, -3.0f64) == -3.0);
    assert(approx::max(2.0f64, -3.0f64) == 2.0);
}

@test
fn test_fma_dot_mix_reflect() {
    let a = m::vec4::new(1.0, 2.0, 3.0, 4.0);
    let b = m::vec4::new(2.0, 3.0, 4.0, 5.0);
    let c = m::vec4::new(0.5, -0.5, 1.0, -1.0);
    let ma = approx::mul_add(a, b, c);
    let ms = approx::mul_sub(a, b, c);
    assert(
        abs_f32(ma.x() - 2.5) < 1e-6 && abs_f32(ma.y() - 5.5) < 1e-6 && abs_f32(ma.z() - 13.0) < 1e-6 && abs_f32(
            ma.w() - 19.0,
        ) < 1e-6,
    );
    assert(
        abs_f32(ms.x() - 1.5) < 1e-6 && abs_f32(ms.y() - 6.5) < 1e-6 && abs_f32(ms.z() - 11.0) < 1e-6 && abs_f32(
            ms.w() - 21.0,
        ) < 1e-6,
    );

    assert(abs_f32(approx::dot(a, b) - 40.0) < 1e-5);
    assert(abs_f32(approx::dot(m::vec3::new(1.0, 2.0, 3.0), m::vec3::new(4.0, 5.0, 6.0)) - 32.0) < 1e-5);
    assert(abs_f32(approx::dot(m::quat::new(1.0, 2.0, 3.0, 4.0), m::quat::new(2.0, 3.0, 4.0, 5.0)) - 40.0) < 1e-5);

    let mx = approx::mix(a, b, 0.25f32);
    assert(
        abs_f32(mx.x() - 1.25) < 1e-6 && abs_f32(mx.y() - 2.25) < 1e-6 && abs_f32(mx.z() - 3.25) < 1e-6 && abs_f32(
            mx.w() - 4.25,
        ) < 1e-6,
    );

    let inc = m::vec3::new(1.0, -1.0, 0.0);
    let nrm = m::vec3::new(0.0, 1.0, 0.0);
    let rf = approx::reflect(inc, nrm);
    assert(abs_f32(rf.x() - 1.0) < 1e-6 && abs_f32(rf.y() - 1.0) < 1e-6 && abs_f32(rf.z()) < 1e-6);
}

@test
fn test_mul_mat_quat_dualquat() {
    let m1 = m::mat4::from_cols(
        [
            m::vec4::new(1.0, 2.0, 3.0, 4.0),
            m::vec4::new(5.0, 6.0, 7.0, 8.0),
            m::vec4::new(9.0, 10.0, 11.0, 12.0),
            m::vec4::new(13.0, 14.0, 15.0, 16.0),
        ],
    );
    let m2 = m::mat4::from_cols(
        [
            m::vec4::new(0.5, -1.0, 2.0, 0.25),
            m::vec4::new(1.5, 0.25, -0.5, 3.0),
            m::vec4::new(-2.0, 1.0, 0.5, 0.75),
            m::vec4::new(0.25, 2.0, -1.5, 1.0),
        ],
    );
    let v = m::vec4::new(1.25, -0.75, 2.5, 0.5);
    let mv_ref = m1 * v;
    let mv_apx = approx::mul(m1, v);
    for i in 0..4 {
        assert(abs_f32(mv_apx.e[i] - mv_ref.e[i]) < 1e-4);
    }

    let mm_ref = m1 * m2;
    let mm_apx = approx::mul(m1, m2);
    for c in 0..4 {
        for r in 0..4 {
            assert(abs_f32(mm_apx.c[c].e[r] - mm_ref.c[c].e[r]) < 1e-4);
        }
    }

    let q1 = m::normalize(m::quat::new(0.7, 0.3, -0.4, 0.5));
    let q2 = m::normalize(m::quat::new(0.5, -0.6, 0.2, 0.55));
    let qq_ref = q1 * q2;
    let qq_apx = approx::mul(q1, q2);
    assert(abs_f32(qq_apx.x - qq_ref.x) < 1e-5);
    assert(abs_f32(qq_apx.y - qq_ref.y) < 1e-5);
    assert(abs_f32(qq_apx.z - qq_ref.z) < 1e-5);
    assert(abs_f32(qq_apx.w - qq_ref.w) < 1e-5);

    let p = m::vec3::new(1.5, -2.25, 3.75);
    let qv_ref = q1 * p;
    let qv_apx = approx::mul(q1, p);
    for i in 0..3 {
        assert(abs_f32(qv_apx.e[i] - qv_ref.e[i]) < 1e-5);
    }

    let dq1 = m::dualquat::from_orientation_translation(q1, m::vec3::new(1.0, -2.0, 3.0));
    let dq2 = m::dualquat::from_orientation_translation(q2, m::vec3::new(-0.5, 4.0, -1.5));
    let dq_ref = dq1 * dq2;
    let dq_apx = approx::mul(dq1, dq2);
    assert(abs_f32(dq_apx.real.x - dq_ref.real.x) < 1e-5);
    assert(abs_f32(dq_apx.real.w - dq_ref.real.w) < 1e-5);
    assert(abs_f32(dq_apx.dual.x - dq_ref.dual.x) < 1e-4);
    assert(abs_f32(dq_apx.dual.y - dq_ref.dual.y) < 1e-4);
    assert(abs_f32(dq_apx.dual.z - dq_ref.dual.z) < 1e-4);
    assert(abs_f32(dq_apx.dual.w - dq_ref.dual.w) < 1e-4);
}

@test
fn test_nlerp_and_slerp() {
    let q0 = m::quat::identity();
    let axes = [
        m::normalize(m::vec3::new(1.0, 0.0, 0.0)),
        m::normalize(m::vec3::new(0.0, 1.0, 1.0)),
        m::normalize(m::vec3::new(1.0, -2.0, 3.0)),
    ];
    let angles = [0.1f32, 0.75, 1.5, 2.3, 3.0];
    let ts = [0.0f32, 0.15, 0.35, 0.5, 0.72, 1.0];
    for ai in 0..3 {
        for gi in 0..5 {
            let half = angles[gi] * 0.5;
            let q1 = m::quat::new(
                half.cos(),
                axes[ai].x() * half.sin(),
                axes[ai].y() * half.sin(),
                axes[ai].z() * half.sin(),
            );
            let q1_neg = -q1;
            for ti in 0..6 {
                let t = ts[ti];
                let exact = m::slerp(q0, q1, t);
                let apx = approx::slerp(q0, q1, t);
                let apx_neg = approx::slerp(q0, q1_neg, t);
                let nl = approx::nlerp(q0, q1, t);
                assert(abs_f32(m::length(apx) - 1.0) < 1e-4);
                assert(abs_f32(m::length(nl) - 1.0) < 1e-4);
                let d1 = abs_f32(m::dot(exact, apx));
                let d2 = abs_f32(m::dot(exact, apx_neg));
                assert(d1 > 0.9999);
                assert(d2 > 0.9999);
                if t == 0.0 || t == 0.5 || t == 1.0 {
                    assert(abs_f32(m::dot(exact, nl)) > 0.9999);
                }
            }
        }
    }
}

@test
fn test_vector_elementary_f32_and_f64() {
    let x4 = m::vec4::new(-1.2, -0.3, 0.5, 2.1);
    let y4 = m::vec4::new(1.0, -1.0, 0.5, -2.0);
    let s4 = approx::sin(x4);
    let c4 = approx::cos(x4);
    let tx = m::vec4::new(-0.8, -0.2, 0.3, 1.0);
    let t4 = approx::tan(tx);
    let e4 = approx::exp(x4);
    let e24 = approx::exp2(x4);
    let p4 = m::vec4::new(0.25, 1.0, 2.5, 10.0);
    let l4 = approx::log(p4);
    let l24 = approx::log2(p4);
    let exps = m::vec4::new(0.5, 2.0, 1.5, -0.5);
    let pw4 = approx::pow(p4, exps);
    let at4 = approx::atan2(x4, y4);
    let exp_pw = m::pow(p4, exps);
    for i in 0..4 {
        assert(abs_f32(s4.e[i] - x4.e[i].sin()) < 1e-3);
        assert(abs_f32(c4.e[i] - x4.e[i].cos()) < 1e-3);
        assert(abs_f32(t4.e[i] - tx.e[i].tan()) < 2e-3);
        assert(abs_f32(e4.e[i] - x4.e[i].exp()) <= 1e-3 * x4.e[i].exp() + 1e-5);
        assert(abs_f32(e24.e[i] - x4.e[i].exp2()) <= 1e-3 * x4.e[i].exp2() + 1e-5);
        assert(abs_f32(l4.e[i] - p4.e[i].ln()) <= 1e-3 * abs_f32(p4.e[i].ln()) + 1e-3);
        assert(abs_f32(l24.e[i] - p4.e[i].log2()) <= 1e-3 * abs_f32(p4.e[i].log2()) + 1e-3);
        assert(abs_f32(pw4.e[i] - exp_pw.e[i]) <= 2e-3 * exp_pw.e[i] + 1e-5);
        assert(abs_f32(at4.e[i] - x4.e[i].atan2(y4.e[i])) < 2e-3);
    }

    let d3 = m::dvec3::new(0.4, 1.1, 2.2);
    let ds3 = approx::sin(d3);
    let dc3 = approx::cos(d3);
    let de3 = approx::exp(d3);
    let dl3 = approx::log(d3);
    for i in 0..3 {
        assert(abs_f64(ds3.e[i] - d3.e[i].sin()) < 1e-6);
        assert(abs_f64(dc3.e[i] - d3.e[i].cos()) < 1e-6);
        assert(abs_f64(de3.e[i] - d3.e[i].exp()) <= 1e-6 * d3.e[i].exp() + 1e-12);
        assert(abs_f64(dl3.e[i] - d3.e[i].ln()) <= 1e-6 * abs_f64(d3.e[i].ln()) + 1e-6);
    }

    let v2 = m::vec2::new(0.5, 1.5);
    let s2 = approx::sin(v2);
    assert(abs_f32(s2.x() - 0.5f32.sin()) < 1e-3 && abs_f32(s2.y() - 1.5f32.sin()) < 1e-3);
}

@test
fn test_trap_free_special_values() {
    let z = m::vec4::zero();
    let neg = m::vec4::splat(-4.0);
    let nan_v = m::vec4::splat(0.0f32 / 0.0f32);
    let inf_v = m::vec4::splat(1.0f32 / 0.0f32);
    let _ = approx::rcp(z);
    let _ = approx::rcp_nr(z);
    let _ = approx::inversesqrt(z);
    let _ = approx::inversesqrt(neg);
    let _ = approx::normalize(z);
    let _ = approx::normalize(nan_v);
    let _ = approx::normalize(inf_v);
    let _ = approx::div(m::vec4::splat(1.0), z);
    let _ = approx::min(nan_v, z);
    let _ = approx::max(nan_v, inf_v);
    let _ = approx::sin(nan_v);
    let _ = approx::log(neg);
    let _ = approx::log(z);
    let _ = approx::exp(inf_v);
    let _ = approx::slerp(m::quat::identity(), m::quat::new(0.0, 0.0, 0.0, 0.0), 0.5);
}
