// Standard AHEasing curves mapping float parameter `a` in `[0, 1]` to eased output values.
// Every function asserts `0 <= a <= 1` and panics on out-of-range or NaN inputs.
// Back easings without `_overshoot` default to overshoot `1.70158`.

import std::math::scalar as *;

fn assert_unit<T: Float>(a: T) {
    assert(a.greater_equal(T::zero()), "easing: the input must not be below 0");
    assert(a.less_equal(T::one()), "easing: the input must not be above 1");
}

/// Returns `a` unchanged.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn linear_interpolation<T: Float>(a: T) T {
    assert_unit(a);
    return a;
}

/// Quadratic ease-in `a * a`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quadratic_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return a * a;
}

/// Quadratic ease-out `-(a * (a - 2))`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quadratic_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    return -(a * (a - T::from_i64(2)));
}

/// Piecewise quadratic ease-in-out (`2 * a^2` below `0.5`, else `-2 * a^2 + 4 * a - 1`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quadratic_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    let twice_square = T::from_i64(2) * a * a;
    if a.less(T::from_f64(0.5)) {
        return twice_square;
    }
    return -twice_square + T::from_i64(4) * a - T::one();
}

/// Cubic ease-in `a^3`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn cubic_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return a * a * a;
}

/// Cubic ease-out `(a - 1)^3 + 1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn cubic_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    let f = a - T::one();
    return f * f * f + T::one();
}

/// Piecewise cubic ease-in-out (`4 * a^3` below `0.5`, else `0.5 * (2 * a - 2)^3 + 1`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn cubic_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    if a.less(T::from_f64(0.5)) {
        return T::from_i64(4) * a * a * a;
    }
    let f = T::from_i64(2) * a - T::from_i64(2);
    return T::from_f64(0.5) * f * f * f + T::one();
}

/// Quartic ease-in `a^4`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quartic_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return a * a * a * a;
}

/// Quartic ease-out `(a - 1)^3 * (1 - a) + 1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quartic_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    let f = a - T::one();
    return f * f * f * (T::one() - a) + T::one();
}

/// Piecewise quartic ease-in-out (`8 * a^4` below `0.5`, else `-8 * (a - 1)^4 + 1`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quartic_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    if a.less(T::from_f64(0.5)) {
        return T::from_i64(8) * a * a * a * a;
    }
    let f = a - T::one();
    return -T::from_i64(8) * f * f * f * f + T::one();
}

/// Quintic ease-in `a^5`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quintic_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return a * a * a * a * a;
}

/// Quintic ease-out `(a - 1)^5 + 1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quintic_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    let f = a - T::one();
    return f * f * f * f * f + T::one();
}

/// Piecewise quintic ease-in-out (`16 * a^5` below `0.5`, else `0.5 * (2 * a - 2)^5 + 1`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn quintic_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    if a.less(T::from_f64(0.5)) {
        return T::from_i64(16) * a * a * a * a * a;
    }
    let f = T::from_i64(2) * a - T::from_i64(2);
    return T::from_f64(0.5) * f * f * f * f * f + T::one();
}

/// Sinusoidal ease-in `sin((a - 1) * pi / 2) + 1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn sine_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return ((a - T::one()) * half_pi::<T>()).sin() + T::one();
}

/// Sinusoidal ease-out `sin(a * pi / 2)`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn sine_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    return (a * half_pi::<T>()).sin();
}

/// Sinusoidal ease-in-out `0.5 * (1 - cos(a * pi))`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn sine_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    return T::from_f64(0.5) * (T::one() - (a * pi::<T>()).cos());
}

/// Circular ease-in `1 - sqrt(1 - a^2)`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn circular_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return T::one() - (T::one() - a * a).sqrt();
}

/// Circular ease-out `sqrt((2 - a) * a)`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn circular_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    return ((T::from_i64(2) - a) * a).sqrt();
}

/// Piecewise circular ease-in-out.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn circular_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    let two = T::from_i64(2);
    if a.less(T::from_f64(0.5)) {
        return T::from_f64(0.5) * (T::one() - (T::one() - T::from_i64(4) * (a * a)).sqrt());
    }
    return T::from_f64(0.5) * ((-(two * a - T::from_i64(3)) * (two * a - T::one())).sqrt() + T::one());
}

/// Exponential ease-in (`0` at `0`, else `2^(10 * (a - 1))`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn exponential_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    if a.less_equal(T::zero()) {
        return a;
    }
    let complementary = a - T::one();
    return T::from_i64(2).pow(complementary * T::from_i64(10));
}

/// Exponential ease-out (`1` at `1`, else `1 - 2^(-10 * a)`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn exponential_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    if a.greater_equal(T::one()) {
        return a;
    }
    return T::one() - T::from_i64(2).pow(-T::from_i64(10) * a);
}

/// Piecewise exponential ease-in-out (`0.5 * 2^(20 * a - 10)` below `0.5`, else `-0.5 * 2^(-20 * a + 10) + 1`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn exponential_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    let two = T::from_i64(2);
    if a.less(T::from_f64(0.5)) {
        return T::from_f64(0.5) * two.pow(T::from_i64(20) * a - T::from_i64(10));
    }
    return -T::from_f64(0.5) * two.pow(-T::from_i64(20) * a + T::from_i64(10)) + T::one();
}

/// Damped elastic ease-in `sin(13 * pi / 2 * a) * 2^(10 * (a - 1))`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn elastic_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    let wave = (T::from_i64(13) * half_pi::<T>() * a).sin();
    return wave * T::from_i64(2).pow(T::from_i64(10) * (a - T::one()));
}

/// Damped elastic ease-out `sin(-13 * pi / 2 * (a + 1)) * 2^(-10 * a) + 1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn elastic_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    let wave = (-T::from_i64(13) * half_pi::<T>() * (a + T::one())).sin();
    return wave * T::from_i64(2).pow(-T::from_i64(10) * a) + T::one();
}

/// Piecewise elastic ease-in-out combining [`elastic_ease_in`] and [`elastic_ease_out`] on each half.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn elastic_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    let half = T::from_f64(0.5);
    let two = T::from_i64(2);
    let thirteen_half_pi = T::from_i64(13) * half_pi::<T>();
    if a.less(half) {
        let wave = (thirteen_half_pi * (two * a)).sin();
        return half * wave * two.pow(T::from_i64(10) * (two * a - T::one()));
    }
    let wave = (-T::from_i64(13) * half_pi::<T>() * (two * a - T::one() + T::one())).sin();
    return half * (wave * two.pow(-T::from_i64(10) * (two * a - T::one())) + two);
}

/// Back ease-in `a^2 * ((o + 1) * a - o)` with explicit overshoot `o`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_in_overshoot<T: Float>(a: T, o: T) T {
    assert_unit(a);
    let z = (o + T::one()) * a - o;
    return a * a * z;
}

/// Back ease-out `(a - 1)^2 * ((o + 1) * (a - 1) + o) + 1` with explicit overshoot `o`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_out_overshoot<T: Float>(a: T, o: T) T {
    assert_unit(a);
    let n = a - T::one();
    let z = (o + T::one()) * n + o;
    return n * n * z + T::one();
}

/// Piecewise back ease-in-out with explicit overshoot `o` (scaled by `1.525`).
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_in_out_overshoot<T: Float>(a: T, o: T) T {
    assert_unit(a);
    let s = o * T::from_f64(1.525);
    let x = T::from_f64(0.5);
    let mut n = a / T::from_f64(0.5);
    if n.less(T::one()) {
        let z = (s + T::one()) * n - s;
        let m = n * n * z;
        return x * m;
    }
    n = n - T::from_i64(2);
    let z = (s + T::one()) * n + s;
    let m = n * n * z + T::from_i64(2);
    return x * m;
}

/// Back ease-in with default overshoot `1.70158`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_in<T: Float>(a: T) T {
    return back_ease_in_overshoot(a, T::from_f64(1.70158));
}

/// Back ease-out with default overshoot `1.70158`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_out<T: Float>(a: T) T {
    return back_ease_out_overshoot(a, T::from_f64(1.70158));
}

/// Back ease-in-out with default overshoot `1.70158`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn back_ease_in_out<T: Float>(a: T) T {
    return back_ease_in_out_overshoot(a, T::from_f64(1.70158));
}

/// Four-parabola bounce ease-out settling at `1`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn bounce_ease_out<T: Float>(a: T) T {
    assert_unit(a);
    if a.less(
        T::from_decimal(
            4.0 / 11.0,
            "0.36363636363636363636363636363636363636363636363636363636363636363636363636363636",
        ),
    ) {
        return T::from_i64(121) * a * a / T::from_i64(16);
    }
    if a.less(
        T::from_decimal(
            8.0 / 11.0,
            "0.72727272727272727272727272727272727272727272727272727272727272727272727272727273",
        ),
    ) {
        return T::from_decimal(363.0 / 40.0, "9.075") * a * a - T::from_decimal(99.0 / 10.0, "9.9") * a + T::from_decimal(
            17.0 / 5.0,
            "3.4",
        );
    }
    if a.less(T::from_decimal(9.0 / 10.0, "0.9")) {
        let quadratic = T::from_decimal(
            4356.0 / 361.0,
            "12.066481994459833795013850415512465373961218836565096952908587257617728531855956",
        ) * a * a;
        return quadratic - T::from_decimal(
            35442.0 / 1805.0,
            "19.635457063711911357340720221606648199445983379501385041551246537396121883656510",
        ) * a + T::from_decimal(
            16061.0 / 1805.0,
            "8.8980609418282548476454293628808864265927977839335180055401662049861495844875346",
        );
    }
    return T::from_decimal(54.0 / 5.0, "10.8") * a * a - T::from_decimal(513.0 / 25.0, "20.52") * a + T::from_decimal(
        268.0 / 25.0,
        "10.72",
    );
}

/// Bounce ease-in `1 - bounce_ease_out(1 - a)`.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn bounce_ease_in<T: Float>(a: T) T {
    assert_unit(a);
    return T::one() - bounce_ease_out(T::one() - a);
}

/// Piecewise bounce ease-in-out combining [`bounce_ease_in`] and [`bounce_ease_out`] on each half.
///
/// Panics: if `a` is NaN or outside `[0, 1]`.
pub fn bounce_ease_in_out<T: Float>(a: T) T {
    assert_unit(a);
    let half = T::from_f64(0.5);
    if a.less(half) {
        return half * (T::one() - bounce_ease_out(T::one() - a * T::from_i64(2)));
    }
    return half * bounce_ease_out(a * T::from_i64(2) - T::one()) + half;
}
