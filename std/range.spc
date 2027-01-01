// Half-open (`start..end`) and inclusive (`start..=end`) range values (`Range<T>`).
// Implements O(1), overflow-free `Iterator` and `DoubleEndedIterator` over builtin integer types;
// iterating advances `start`/`end`/`inclusive` in place, and `start > end` is an empty range.

/// Bounded range produced by `start..end` (`inclusive == false`) or `start..=end` (`inclusive == true`).
pub struct Range<T> {
    pub start: T, /// inclusive lower bound
    pub end: T, /// exclusive (`..`) or inclusive (`..=`) upper bound
    pub inclusive: bool, /// true when `end` is included in the range
}

// Private stepping contract for builtin integers; `up` and `down` are called only strictly between bounds.
interface Step: Copy + Ord {
    fn up(self: Self) Self;
    fn down(self: Self) Self;
    // Sign-extended to u64 so `hi.bits().wrapping_sub(lo.bits())` yields the exact unsigned distance.
    fn bits(self: Self) u64;
    fn plus(self: Self, n: usize) Self;
    fn is_max(self: Self) bool;
    fn minus(self: Self, n: usize) Self;
}

fn step_count<T: Step>(lo: T, hi: T) Option<usize> {
    let d = hi.bits().wrapping_sub(lo.bits());
    if d > usize::MAX as u64 {
        return None;
    }
    return Some(d as usize);
}

extend<T: Step> Range<T> as Iterator<T> {
    pub fn next(self: &mut Range<T>) Option<T> {
        let v = self.start;
        if v < self.end {
            self.start = v.up();
            return Some(v);
        }
        if self.inclusive && v == self.end {
            if !self.end.is_max() {
                self.start = v.up();
            } else {
                self.inclusive = false;
            }
            return Some(v);
        }
        return None;
    }

    pub fn size_hint(self: &Range<T>) (usize, Option<usize>) {
        if self.start < self.end {
            if let Some(n) = step_count(self.start, self.end) {
                if !self.inclusive {
                    return (n, Option::<usize>::Some(n));
                }
                if n < usize::MAX {
                    return (n + 1, Option::<usize>::Some(n + 1));
                }
            }
            return (usize::MAX, Option::<usize>::None);
        }
        if self.inclusive && self.start == self.end {
            return (1, Option::<usize>::Some(1));
        }
        return (0, Option::<usize>::Some(0));
    }

    pub fn advance_by(self: &mut Range<T>, n: usize) bool {
        if self.start < self.end {
            let d = self.end.bits().wrapping_sub(self.start.bits());
            if n as u64 <= d {
                self.start = self.start.plus(n);
                return true;
            }
            let all = self.inclusive && n as u64 - 1 == d;
            self.start = self.end;
            self.inclusive = false;
            return all;
        }
        if n == 0 {
            return true;
        }
        let one = self.inclusive && self.start == self.end && n == 1;
        self.inclusive = false;
        return one;
    }

    pub fn fold<A, F: fn(A, T) A>(self: &mut Range<T>, init: A, f: F) A {
        let mut acc = init;
        let mut cur = self.start;
        let end = self.end;
        while cur < end {
            acc = f(acc, cur);
            cur = cur.up();
        }
        self.start = cur;
        if self.inclusive && cur == end {
            self.inclusive = false;
            acc = f(acc, cur);
        }
        return acc;
    }

    pub fn for_each<F: fn(T) void>(self: &mut Range<T>, f: F) {
        let mut cur = self.start;
        let end = self.end;
        while cur < end {
            f(cur);
            cur = cur.up();
        }
        self.start = cur;
        if self.inclusive && cur == end {
            self.inclusive = false;
            f(cur);
        }
    }
}

extend<T: Step> Range<T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut Range<T>) Option<T> {
        let v = self.end;
        if self.start < v {
            let w = v.down();
            self.end = w;
            if self.inclusive {
                return Some(v);
            }
            return Some(w);
        }
        if self.inclusive && self.start == v {
            self.inclusive = false;
            return Some(v);
        }
        return None;
    }

    pub fn advance_back_by(self: &mut Range<T>, n: usize) bool {
        if n == 0 {
            return true;
        }
        if self.start < self.end {
            let d = self.end.bits().wrapping_sub(self.start.bits());
            if n as u64 <= d {
                self.end = self.end.minus(n);
                return true;
            }
            let all = self.inclusive && n as u64 - 1 == d;
            self.end = self.start;
            self.inclusive = false;
            return all;
        }
        let one = self.inclusive && self.start == self.end && n == 1;
        self.inclusive = false;
        return one;
    }
}

extend i8 as Step {
    @always_inline
    fn up(self: i8) i8 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: i8) i8 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: i8) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: i8, n: usize) i8 {
        return self.bits().wrapping_add(n as u64) as i8;
    }
    @always_inline
    fn is_max(self: i8) bool {
        return self == i8::MAX;
    }
    @always_inline
    fn minus(self: i8, n: usize) i8 {
        return self.bits().wrapping_sub(n as u64) as i8;
    }
}

extend i16 as Step {
    @always_inline
    fn up(self: i16) i16 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: i16) i16 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: i16) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: i16, n: usize) i16 {
        return self.bits().wrapping_add(n as u64) as i16;
    }
    @always_inline
    fn is_max(self: i16) bool {
        return self == i16::MAX;
    }
    @always_inline
    fn minus(self: i16, n: usize) i16 {
        return self.bits().wrapping_sub(n as u64) as i16;
    }
}

extend i32 as Step {
    @always_inline
    fn up(self: i32) i32 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: i32) i32 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: i32) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: i32, n: usize) i32 {
        return self.bits().wrapping_add(n as u64) as i32;
    }
    @always_inline
    fn is_max(self: i32) bool {
        return self == i32::MAX;
    }
    @always_inline
    fn minus(self: i32, n: usize) i32 {
        return self.bits().wrapping_sub(n as u64) as i32;
    }
}

extend i64 as Step {
    @always_inline
    fn up(self: i64) i64 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: i64) i64 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: i64) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: i64, n: usize) i64 {
        return self.bits().wrapping_add(n as u64) as i64;
    }
    @always_inline
    fn is_max(self: i64) bool {
        return self == i64::MAX;
    }
    @always_inline
    fn minus(self: i64, n: usize) i64 {
        return self.bits().wrapping_sub(n as u64) as i64;
    }
}

extend isize as Step {
    @always_inline
    fn up(self: isize) isize {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: isize) isize {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: isize) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: isize, n: usize) isize {
        return self.bits().wrapping_add(n as u64) as isize;
    }
    @always_inline
    fn is_max(self: isize) bool {
        return self == isize::MAX;
    }
    @always_inline
    fn minus(self: isize, n: usize) isize {
        return self.bits().wrapping_sub(n as u64) as isize;
    }
}

extend u8 as Step {
    @always_inline
    fn up(self: u8) u8 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: u8) u8 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: u8) u64 {
        return self;
    }
    @always_inline
    fn plus(self: u8, n: usize) u8 {
        return self.bits().wrapping_add(n as u64) as u8;
    }
    @always_inline
    fn is_max(self: u8) bool {
        return self == u8::MAX;
    }
    @always_inline
    fn minus(self: u8, n: usize) u8 {
        return self.bits().wrapping_sub(n as u64) as u8;
    }
}

extend u16 as Step {
    @always_inline
    fn up(self: u16) u16 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: u16) u16 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: u16) u64 {
        return self;
    }
    @always_inline
    fn plus(self: u16, n: usize) u16 {
        return self.bits().wrapping_add(n as u64) as u16;
    }
    @always_inline
    fn is_max(self: u16) bool {
        return self == u16::MAX;
    }
    @always_inline
    fn minus(self: u16, n: usize) u16 {
        return self.bits().wrapping_sub(n as u64) as u16;
    }
}

extend u32 as Step {
    @always_inline
    fn up(self: u32) u32 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: u32) u32 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: u32) u64 {
        return self;
    }
    @always_inline
    fn plus(self: u32, n: usize) u32 {
        return self.bits().wrapping_add(n as u64) as u32;
    }
    @always_inline
    fn is_max(self: u32) bool {
        return self == u32::MAX;
    }
    @always_inline
    fn minus(self: u32, n: usize) u32 {
        return self.bits().wrapping_sub(n as u64) as u32;
    }
}

extend u64 as Step {
    @always_inline
    fn up(self: u64) u64 {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: u64) u64 {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: u64) u64 {
        return self;
    }
    @always_inline
    fn plus(self: u64, n: usize) u64 {
        return self.wrapping_add(n as u64);
    }
    @always_inline
    fn is_max(self: u64) bool {
        return self == u64::MAX;
    }
    @always_inline
    fn minus(self: u64, n: usize) u64 {
        return self.wrapping_sub(n as u64);
    }
}

extend usize as Step {
    @always_inline
    fn up(self: usize) usize {
        return self.wrapping_add(1);
    }
    @always_inline
    fn down(self: usize) usize {
        return self.wrapping_sub(1);
    }
    @always_inline
    fn bits(self: usize) u64 {
        return self as u64;
    }
    @always_inline
    fn plus(self: usize, n: usize) usize {
        return self.bits().wrapping_add(n as u64) as usize;
    }
    @always_inline
    fn is_max(self: usize) bool {
        return self == usize::MAX;
    }
    @always_inline
    fn minus(self: usize, n: usize) usize {
        return self.bits().wrapping_sub(n as u64) as usize;
    }
}
