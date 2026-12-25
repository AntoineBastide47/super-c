// Exponential, logarithmic, trigonometric, hyperbolic, and reciprocal trigonometric functions on floats.
// Operations run component-wise with fixed evaluation order and constants; `f32`/`f64` delegate to libc
// and `Float<E, F>` delegates to `std::math::wide`.

import std::math::scalar as *;
import std::math::vec as *;

/// Types accepted by [`exp`], [`log`], and [`sqrt`]: float scalars, vectors, and quaternions.
pub interface Exponential: Copy {
    /// Returns `e^self`.
    fn exp(self: Self) Self;
    /// Returns the natural logarithm of `self`.
    fn log(self: Self) Self;
    /// Returns the square root of `self`.
    fn sqrt(self: Self) Self;
}

/// Returns `e^x` component-wise (or quaternion exponential for quaternions).
pub fn exp<G: Exponential>(x: G) G {
    return x.exp();
}

/// Returns the natural logarithm of `x` component-wise (or quaternion logarithm for quaternions).
pub fn log<G: Exponential>(x: G) G {
    return x.log();
}

/// Returns the square root of `x` component-wise (or quaternion square root for quaternions).
pub fn sqrt<G: Exponential>(x: G) G {
    return x.sqrt();
}

extend<T: Float> T as Exponential {
    pub fn exp(self: T) T {
        return self.exp();
    }
    pub fn log(self: T) T {
        return self.ln();
    }
    pub fn sqrt(self: T) T {
        return self.sqrt();
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Exponential {
    pub fn exp(self: Vec<T, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i].exp();
        }
        return r;
    }
    pub fn log(self: Vec<T, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i].ln();
        }
        return r;
    }
    pub fn sqrt(self: Vec<T, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i].sqrt();
        }
        return r;
    }
}

/// Exponentiation contract for [`pow`] with exponent type `E`.
pub interface Pow<E>: Copy {
    /// Raises `self` to `exponent`.
    fn pow(self: Self, exponent: E) Self;
}

/// Raises each component of `base` to `exponent`, or raises a quaternion to a scalar exponent.
pub fn pow<G: Pow<E>, E>(base: G, exponent: E) G {
    return base.pow(exponent);
}

extend<T: Float> T as Pow<T> {
    pub fn pow(self: T, exponent: T) T {
        return self.pow(exponent);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Pow<Vec<T, N>> {
    pub fn pow(self: Vec<T, N>, exponent: Vec<T, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i].pow(exponent.e[i]);
        }
        return r;
    }
}

/// Returns `2^x` component-wise.
pub fn exp2<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).exp2());
    }
    return r;
}

/// Returns the base-2 logarithm of `x` component-wise.
pub fn log2<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).log2());
    }
    return r;
}

/// Returns `1 / sqrt(x)` component-wise.
pub fn inversesqrt<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, T::one() / x.at(i).sqrt());
    }
    return r;
}

/// Converts angles from degrees to radians component-wise.
pub fn radians<T: Float, G: Gen<T>>(degrees: G) G {
    let k = T::from_decimal(
        0.01745329251994329576923690768489,
        "0.017453292519943295769236907684886127134428718885417254560971914401710091146034494",
    );
    let mut r = degrees;
    for i in 0..G::len() {
        r.put(i, degrees.at(i) * k);
    }
    return r;
}

/// Converts angles from radians to degrees component-wise.
pub fn degrees<T: Float, G: Gen<T>>(radians: G) G {
    let k = T::from_decimal(
        57.295779513082320876798154814105,
        "57.295779513082320876798154814105170332405472466564321549160243861202847148321553",
    );
    let mut r = radians;
    for i in 0..G::len() {
        r.put(i, radians.at(i) * k);
    }
    return r;
}

/// Returns the sine of `angle` (in radians) component-wise.
pub fn sin<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).sin());
    }
    return r;
}

/// Returns the cosine of `angle` (in radians) component-wise.
pub fn cos<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).cos());
    }
    return r;
}

/// Returns the tangent of `angle` (in radians) component-wise.
pub fn tan<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).tan());
    }
    return r;
}

/// Returns the arc sine of `x` in radians component-wise (NaN outside `[-1, 1]`).
pub fn asin<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).asin());
    }
    return r;
}

/// Returns the arc cosine of `x` in radians component-wise (NaN outside `[-1, 1]`).
pub fn acos<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).acos());
    }
    return r;
}

/// Returns the arc tangent of `y_over_x` in `[-pi/2, pi/2]` component-wise.
pub fn atan<T: Float, G: Gen<T>>(y_over_x: G) G {
    let mut r = y_over_x;
    for i in 0..G::len() {
        r.put(i, y_over_x.at(i).atan());
    }
    return r;
}

/// Returns the four-quadrant arc tangent of `(y, x)` in `[-pi, pi]` component-wise.
pub fn atan2<T: Float, G: Gen<T>>(y: G, x: G) G {
    let mut r = y;
    for i in 0..G::len() {
        r.put(i, y.at(i).atan2(x.at(i)));
    }
    return r;
}

/// Returns the hyperbolic sine of `angle` component-wise.
pub fn sinh<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).sinh());
    }
    return r;
}

/// Returns the hyperbolic cosine of `angle` component-wise.
pub fn cosh<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).cosh());
    }
    return r;
}

/// Returns the hyperbolic tangent of `angle` component-wise.
pub fn tanh<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).tanh());
    }
    return r;
}

/// Returns the inverse hyperbolic sine of `x` component-wise.
pub fn asinh<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).asinh());
    }
    return r;
}

/// Returns the inverse hyperbolic cosine of `x` component-wise (NaN below `1`).
pub fn acosh<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).acosh());
    }
    return r;
}

/// Returns the inverse hyperbolic tangent of `x` component-wise (NaN outside `[-1, 1]`).
pub fn atanh<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).atanh());
    }
    return r;
}

/// Returns `1 / cos(angle)` component-wise.
pub fn sec<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, T::one() / angle.at(i).cos());
    }
    return r;
}

/// Returns `1 / sin(angle)` component-wise.
pub fn csc<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, T::one() / angle.at(i).sin());
    }
    return r;
}

/// Returns `tan(pi / 2 - angle)` component-wise.
pub fn cot<T: Float, G: Gen<T>>(angle: G) G {
    let pi_over_2 = T::from_decimal(
        3.1415926535897932384626433832795 / 2.0,
        "1.5707963267948966192313216916397514420985846996875529104874722961539082031431045",
    );
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, (pi_over_2 - angle.at(i)).tan());
    }
    return r;
}

/// Returns `acos(1 / x)` component-wise.
pub fn asec<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, (T::one() / x.at(i)).acos());
    }
    return r;
}

/// Returns `asin(1 / x)` component-wise.
pub fn acsc<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, (T::one() / x.at(i)).asin());
    }
    return r;
}

/// Returns `pi / 2 - atan(x)` component-wise.
pub fn acot<T: Float, G: Gen<T>>(x: G) G {
    let pi_over_2 = T::from_decimal(
        3.1415926535897932384626433832795 / 2.0,
        "1.5707963267948966192313216916397514420985846996875529104874722961539082031431045",
    );
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, pi_over_2 - x.at(i).atan());
    }
    return r;
}

/// Returns `1 / cosh(angle)` component-wise.
pub fn sech<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, T::one() / angle.at(i).cosh());
    }
    return r;
}

/// Returns `1 / sinh(angle)` component-wise.
pub fn csch<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, T::one() / angle.at(i).sinh());
    }
    return r;
}

/// Returns `cosh(angle) / sinh(angle)` component-wise.
pub fn coth<T: Float, G: Gen<T>>(angle: G) G {
    let mut r = angle;
    for i in 0..G::len() {
        r.put(i, angle.at(i).cosh() / angle.at(i).sinh());
    }
    return r;
}

/// Returns `acosh(1 / x)` component-wise.
pub fn asech<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, (T::one() / x.at(i)).acosh());
    }
    return r;
}

/// Returns `asinh(1 / x)` component-wise.
pub fn acsch<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, (T::one() / x.at(i)).asinh());
    }
    return r;
}

/// Returns `atanh(1 / x)` component-wise.
pub fn acoth<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, (T::one() / x.at(i)).atanh());
    }
    return r;
}
