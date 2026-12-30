// `IntBits` limb specifications, accessors, addition, subtraction, and multiplication.
import std::spec::seq as *;

extend<const BITS: usize> IntBits<BITS> {
    pub(package) spec fn valid(self: &IntBits<BITS>) bool {
        return BITS >= 1 && BITS <= isize::MAX as usize && (BITS % 64 == 0 || self.limbs[BITS / 64] as int < pow_int(
            2,
            (BITS % 64) as int,
        ));
    }

    pub(package) spec fn limbs_val(self: &IntBits<BITS>, k: usize) int
        decreases k
    {
        if k == 0 || k > BITS / 64 + (BITS % 64 + 63) / 64 {
            return 0;
        }
        return self.limbs_val(k - 1) + self.limbs[k - 1] as int * base64((k - 1) as int);
    }

    pub(package) lemma limbs_val_step(self: &IntBits<BITS>, i: usize)
        requires i < BITS / 64 + (BITS % 64 + 63) / 64
        ensures self.limbs_val(i + 1) == self.limbs_val(i) + self.limbs[i] as int * base64(i as int)
    {}

    pub(package) lemma limbs_val_1(self: &IntBits<BITS>)
        requires BITS >= 1
        ensures self.limbs_val(1) == self.limbs[0] as int
    {
        self.limbs_val_step(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs[0] as int);
    }

    pub(package) lemma limbs_val_hi_0(self: &IntBits<BITS>)
        ensures self.limbs_val_hi(0) == self.uval()
    {
        self.limbs_val_split(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs_val_hi(0));
    }

    pub(package) lemma limb0_lt_pow2(self: &IntBits<BITS>)
        requires self.valid() && BITS < 64
        ensures BITS / 64 == 0 && BITS % 64 == BITS && BITS % 64 != 0 && self.limbs[0] as int < pow_int(
            2,
            (BITS % 64) as int,
        )
    {
        assert BITS / 64 == 0 && BITS % 64 == BITS && BITS % 64 != 0 by {};
    }

    pub(package) spec fn uval(self: &IntBits<BITS>) int {
        return self.limbs_val(IntBits::<BITS>::nlimbs());
    }

    pub(package) spec fn sval(self: &IntBits<BITS>) int {
        return if BITS >= 1 && self.uval() >= pow_int(2, BITS as int - 1) {
            self.uval() - pow_int(2, BITS as int)
        } else {
            self.uval()
        };
    }

    pub(package) lemma limbs_val_bounds(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures 0 <= self.limbs_val(k) && self.limbs_val(k) < base64(k as int)
        decreases k
    {
        if k > 0 {
            self.limbs_val_bounds(k - 1);
            base64_pos((k - 1) as int);
            assert self.limbs[k - 1] as int <= b64() - 1 by {};
            mul_le_nn(self.limbs[k - 1] as int, b64() - 1, base64((k - 1) as int), base64((k - 1) as int));
        }
    }

    pub(package) lemma uval_bounds(self: &IntBits<BITS>)
        requires self.valid()
        ensures 0 <= self.uval() && self.uval() < pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);
        if BITS % 64 == 0 {
            self.limbs_val_bounds(n);
            assert n as int == BITS as int / 64 && base64(n as int) == pow_int(2, BITS as int) by {};
        } else {
            self.limbs_val_bounds(n - 1);
            self.limbs_val_step(n - 1);
            let b = base64((n - 1) as int);
            let p = pow_int(2, BITS as int % 64);
            base64_pos((n - 1) as int);
            pow2_pos(BITS as int % 64);
            self.valid_top();
            assert n - 1 == BITS / 64 && (n - 1) as int == BITS as int / 64 && (BITS % 64) as int == BITS as int % 64 by {};
            uval_bounds_combine(self.limbs_val(n - 1), self.limbs[n - 1] as int, b, p);
        }
    }

    pub(package) lemma limbs_val_zero_range(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        requires forall i in 0..k { self.limbs[i] == 0 }
        ensures self.limbs_val(k) == 0
        decreases k
    {
        if k > 0 {
            self.limbs_val_zero_range(k - 1);
        }
    }

    pub(package) lemma limbs_val_tail_zero(self: &IntBits<BITS>, lo: usize, hi: usize)
        requires lo <= hi && hi <= IntBits::<BITS>::nlimbs()
        requires forall i in lo..hi { self.limbs[i] == 0 }
        ensures self.limbs_val(hi) == self.limbs_val(lo)
        decreases hi - lo
    {
        if hi > lo {
            self.limbs_val_tail_zero(lo, hi - 1);
        }
    }

    pub(package) lemma limbs_val_2(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 2
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64()
    {
        self.limbs_val_step(0);
        self.limbs_val_step(1);
        assert self.limbs_val(0) == 0 && base64(0) == 1 && base64(1) == b64() by {};
    }

    pub(package) lemma limbs_val_4(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64() + self.limbs[2] as int * b128() + self.limbs[3] as int * b192()
    {
        self.limbs_val_step(0);
        self.limbs_val_step(1);
        self.limbs_val_step(2);
        self.limbs_val_step(3);
        base64_small4();
        assert self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs[0] as int);
        mul_eq_r(base64(1), b64(), self.limbs[1] as int);
        mul_eq_r(base64(2), b128(), self.limbs[2] as int);
        mul_eq_r(base64(3), b192(), self.limbs[3] as int);
        mul_comm(self.limbs[0] as int, base64(0));
        mul_comm(self.limbs[1] as int, base64(1));
        mul_comm(self.limbs[2] as int, base64(2));
        mul_comm(self.limbs[3] as int, base64(3));
        mul_comm(self.limbs[1] as int, b64());
        mul_comm(self.limbs[2] as int, b128());
        mul_comm(self.limbs[3] as int, b192());
    }

    pub(package) lemma valid_top(self: &IntBits<BITS>)
        requires self.valid() && BITS % 64 != 0
        ensures self.limbs[BITS / 64] as int < pow_int(2, (BITS % 64) as int)
    {}

    pub(package) lemma limbs_val_unchanged(self: &IntBits<BITS>, other: &IntBits<BITS>, k: usize, idx: usize)
        requires k <= idx && idx < IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == other.limbs[j] }
        ensures self.limbs_val(k) == other.limbs_val(k)
        decreases k
    {
        if k > 0 {
            self.limbs_val_unchanged(other, k - 1, idx);
        }
    }

    pub(package) lemma limbs_val_update_rec(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize, k: usize)
        requires idx < IntBits::<BITS>::nlimbs() && k <= IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures k <= idx ==> self.limbs_val(k) == prev.limbs_val(k)
        ensures k > idx ==> self.limbs_val(k) == prev.limbs_val(k) + (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(
            idx as int,
        )
        decreases k
    {
        if k > 0 {
            self.limbs_val_update_rec(prev, idx, k - 1);
            self.limbs_val_step(k - 1);
            prev.limbs_val_step(k - 1);
            if k - 1 == idx {
                assert (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(idx as int) == self.limbs[idx] as int * base64(
                    idx as int,
                ) - prev.limbs[idx] as int * base64(idx as int) by {};
            }
        }
    }

    pub(package) lemma limbs_val_update(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures self.uval() == prev.uval() + (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(idx as int)
    {
        self.limbs_val_update_rec(prev, idx, IntBits::<BITS>::nlimbs());
    }

    pub(package) lemma limbs_val_eq_uval_limb_zero(self: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.uval() == self.limbs_val(idx)
        ensures self.limbs[idx] == 0
    {
        self.limbs_val_split(idx + 1);
        self.limbs_val_step(idx);
        self.limbs_val_hi_nonneg(idx + 1);
        base64_pos(idx as int);
        base64_pos((idx + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(idx + 1), 0, base64((idx + 1) as int));
        if self.limbs[idx] != 0 {
            mul_le_nn(1, self.limbs[idx] as int, 1, base64(idx as int));
        }
    }

    pub(package) lemma limbs_val_is_zero_iff(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.limbs_val(k) == 0 == forall i in 0..k { self.limbs[i] == 0 }
        decreases k
    {
        if k > 0 {
            self.limbs_val_bounds(k - 1);
            base64_pos((k - 1) as int);
            self.limbs_val_is_zero_iff(k - 1);
            if self.limbs[k - 1] != 0 {
                mul_le_nn(1, self.limbs[k - 1] as int, 1, base64((k - 1) as int));
            }
        }
    }

    pub(package) lemma limbs_val_cmp_at(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize, n: usize)
        requires idx < n && n <= IntBits::<BITS>::nlimbs()
        requires forall j in idx + 1..n { self.limbs[j] == other.limbs[j] }
        requires self.limbs[idx] < other.limbs[idx]
        ensures self.limbs_val(n) < other.limbs_val(n)
        decreases n - idx
    {
        if n == idx + 1 {
            self.limbs_val_bounds(idx);
            other.limbs_val_bounds(idx);
            base64_pos(idx as int);
            mul_le_nn(self.limbs[idx] as int + 1, other.limbs[idx] as int, base64(idx as int), base64(idx as int));
        } else {
            self.limbs_val_cmp_at(other, idx, n - 1);
        }
    }

    pub(package) const fn nlimbs() usize
        ensures |r| r == BITS / 64 + (BITS % 64 + 63) / 64 && r as int == (BITS as int + 63) / 64 && (BITS >= 1 ==> r >= 1)
    {
        return BITS / 64 + (BITS % 64 + 63) / 64;
    }

    pub(package) const fn top_mask() u64
        ensures |r| BITS % 64 == 0 ==> r == 0xFFFFFFFFFFFFFFFF
        ensures |r| BITS % 64 != 0 ==> r == (1u64 << (BITS % 64) as u64) - 1 && r as int == pow_int(
            2,
            (BITS % 64) as int,
        ) - 1
    {
        if BITS % 64 == 0 {
            return 0xFFFFFFFFFFFFFFFF;
        }
        shl1_eq_pow2((BITS % 64) as u64);
        return (1u64 << (BITS % 64) as u64) - 1;
    }

    @inline
    pub(package) const fn get(self: &IntBits<BITS>, i: usize) u64
        ensures |r| i < IntBits::<BITS>::nlimbs() && r == self.limbs[i] || i >= IntBits::<BITS>::nlimbs() && r == 0
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            return 0;
        }
        return self.limbs[i];
    }

    @trusted
    pub(package) lemma bits_width_ok()
        ensures BITS >= 1 && BITS <= isize::MAX as usize;

    @always_inline
    pub(package) const fn set_limb_raw(self: &mut IntBits<BITS>, idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs()
        ensures self.limbs[idx] == v && forall j in 0..IntBits::<BITS>::nlimbs() {
            j == idx || self.limbs[j] == old(self.limbs)[j]
        }
    {
        self.limbs[idx] = v;
    }

    @always_inline
    pub(package) const fn set_limbs_2(self: &mut IntBits<BITS>, lo: u64, hi: u64)
        requires BITS >= 128 && BITS <= isize::MAX as usize
        ensures self.limbs[0] == lo && unsafe self.limbs[1] == hi
        ensures forall j in 2..IntBits::<BITS>::nlimbs() { self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        let i1: usize = 1;
        self.limbs[0] = lo;
        self.limbs[i1] = hi;
        assert old(self.valid()) ==> self.valid() by {
            if BITS % 64 != 0 {
                assert BITS / 64 >= 2 && BITS / 64 < IntBits::<BITS>::nlimbs() by {};
            }
        };
    }

    @inline
    pub(package) const fn set(self: &mut IntBits<BITS>, i: usize, v: u64)
        ensures i < IntBits::<BITS>::nlimbs() ==> self.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        ensures forall j in 0..IntBits::<BITS>::nlimbs() { j == i || self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        if BITS % 64 == 0 {
            if i < BITS / 64 {
                self.limbs[i] = v;
            }
            return;
        }
        let n = BITS / 64 + 1;
        if i < n {
            self.limbs[i] = if i + 1 == n {
                v & IntBits::<BITS>::top_mask()
            } else {
                v
            };
            assert old(self.valid()) ==> self.valid() by {
                if i + 1 == n {
                    let k = (BITS % 64) as u64;
                    mask_pow2_mod(v, k);
                }
            };
        }
    }

    @trusted
    pub(package) lemma zero_struct_ok(self: &IntBits<BITS>)
        ensures BITS >= 1 && BITS <= isize::MAX as usize && forall i in 0..IntBits::<BITS>::nlimbs() {
            self.limbs[i] == 0
        };

    pub(package) const fn zero() IntBits<BITS>
        ensures |r| r.valid() && r.uval() == 0 && forall i in 0..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 }
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let r = IntBits::<BITS> {};
        assert r.valid() && r.uval() == 0 && forall i in 0..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 } by {
            r.zero_struct_ok();
            if BITS % 64 != 0 {
                pow2_pos((BITS % 64) as int);
            }
            r.limbs_val_zero_range(IntBits::<BITS>::nlimbs());
        };
        return r;
    }

    pub(package) lemma tail_zero_after_set0(self: &IntBits<BITS>, prev: &IntBits<BITS>)
        requires BITS >= 1 && BITS <= isize::MAX as usize
        requires forall i in 0..IntBits::<BITS>::nlimbs() { prev.limbs[i] == 0 }
        requires forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == prev.limbs[i] }
        ensures forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {}

    pub(package) lemma one_ok(self: &IntBits<BITS>, prev: &IntBits<BITS>)
        requires BITS >= 1 && BITS <= isize::MAX as usize && self.limbs[0] == 1
        requires forall i in 0..IntBits::<BITS>::nlimbs() { prev.limbs[i] == 0 }
        requires forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == prev.limbs[i] }
        ensures self.valid() && self.uval() == 1
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        self.tail_zero_after_set0(prev);
        if BITS % 64 != 0 {
            pow2_1();
            pow2_mono(1, (BITS % 64) as int);
            if BITS < 64 {
                assert BITS / 64 == 0 && self.limbs[BITS / 64] == 1 && self.limbs[BITS / 64] as int < pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            } else {
                assert BITS / 64 >= 1 && BITS / 64 < n && self.limbs[BITS / 64] == 0 by {};
            }
        }
        self.limbs_val_tail_zero(1, n);
        self.limbs_val_step(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 && self.limbs_val(1) == 1 by {};
    }

    pub(package) const fn from_u64(v: u64) IntBits<BITS>
        ensures |r| r.valid()
        ensures |r| r.limbs[0] == if BITS < 64 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        ensures |r| forall i in 1..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 }
        ensures |r| r.uval() == if BITS < 64 {
            v as int % pow_int(2, BITS as int)
        } else {
            v as int
        }
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        ghost let r0 = r;
        assert BITS >= 1 && BITS <= isize::MAX as usize by {
            IntBits::<BITS>::bits_width_ok();
        };
        if BITS < 64 {
            let k = BITS as u64;
            pow2_pos(k as int);
            mask_pow2_mod(v, k);
            r.set_limb_raw(0, v & IntBits::<BITS>::top_mask());
            r.tail_zero_after_set0(&r0);
            assert BITS / 64 == 0 && BITS % 64 == BITS && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
            assert r.limbs[0] == (v & (1u64 << k) - 1) by {};

            assert r.limbs[0] as int == v as int % pow_int(2, BITS as int) && r.limbs[0] as int < pow_int(
                2,
                BITS as int,
            ) by {};
            assert r.limbs[BITS / 64] == r.limbs[0] && (BITS % 64) as int == BITS as int by {};
            assert pow_int(2, (BITS % 64) as int) == pow_int(2, BITS as int) by {};
        } else {
            r.set_limb_raw(0, v);
            r.tail_zero_after_set0(&r0);
            if BITS % 64 != 0 {
                pow2_pos((BITS % 64) as int);
                assert BITS / 64 >= 1 && BITS / 64 < n && r.limbs[BITS / 64] == 0 by {};
            }
        }
        r.limbs_val_tail_zero(1, n);
        r.limbs_val_step(0);
        assert r.limbs_val(0) == 0 && base64(0) == 1 by {};
        return r;
    }

    pub(package) lemma all_zero_4(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        requires self.limbs[0] == 0 && self.limbs[1] == 0 && self.limbs[2] == 0 && self.limbs[3] == 0
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        for i in 0..4usize
            invariant 0 <= i && i <= 4
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if i == 0 {
                assert self.limbs[i] == 0 by {};
            } else if i == 1 {
                assert self.limbs[i] == 0 by {};
            } else if i == 2 {
                assert self.limbs[i] == 0 by {};
            } else {
                assert i == 3 && self.limbs[i] == 0 by {};
            }
        }
    }

    pub(package) lemma all_zero_9(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 9
        requires self.limbs[0] == 0 && self.limbs[1] == 0 && self.limbs[2] == 0 && self.limbs[3] == 0 && self.limbs[4] == 0
        requires self.limbs[5] == 0 && self.limbs[6] == 0 && self.limbs[7] == 0 && self.limbs[8] == 0
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        for i in 0..9usize
            invariant 0 <= i && i <= 9
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if i == 0 {
                assert self.limbs[i] == 0 by {};
            } else if i == 1 {
                assert self.limbs[i] == 0 by {};
            } else if i == 2 {
                assert self.limbs[i] == 0 by {};
            } else if i == 3 {
                assert self.limbs[i] == 0 by {};
            } else if i == 4 {
                assert self.limbs[i] == 0 by {};
            } else if i == 5 {
                assert self.limbs[i] == 0 by {};
            } else if i == 6 {
                assert self.limbs[i] == 0 by {};
            } else if i == 7 {
                assert self.limbs[i] == 0 by {};
            } else {
                assert i == 8 && self.limbs[i] == 0 by {};
            }
        }
    }

    pub(package) lemma any_nonzero_not_all_zero(self: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.limbs[idx] != 0
        ensures !forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {}

    pub(package) lemma is_zero_4_ok(self: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 4
        requires all == (self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3])
        ensures all == 0 == (self.uval() == 0)
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        self.limbs_val_is_zero_iff(4);
        assert self.uval() == self.limbs_val(4) by {};
        let a01 = self.limbs[0] | self.limbs[1];
        let a012 = a01 | self.limbs[2];
        or_zero_iff(self.limbs[0], self.limbs[1]);
        or_zero_iff(a01, self.limbs[2]);
        or_zero_iff(a012, self.limbs[3]);
        if all == 0 {
            self.all_zero_4();
        } else if self.limbs[0] != 0 {
            self.any_nonzero_not_all_zero(0);
        } else if self.limbs[1] != 0 {
            self.any_nonzero_not_all_zero(1);
        } else if self.limbs[2] != 0 {
            self.any_nonzero_not_all_zero(2);
        } else {
            self.any_nonzero_not_all_zero(3);
        }
    }

    pub(package) lemma is_zero_9_ok(self: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 9
        requires all == (self.limbs[0] | self.limbs[1] | (self.limbs[2] | self.limbs[3]) | (self.limbs[4] | self.limbs[5] | (self.limbs[6] | self.limbs[7])) | self.limbs[8])
        ensures all == 0 == (self.uval() == 0)
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        self.limbs_val_is_zero_iff(9);
        assert self.uval() == self.limbs_val(9) by {};
        let a01 = self.limbs[0] | self.limbs[1];
        let a23 = self.limbs[2] | self.limbs[3];
        let a45 = self.limbs[4] | self.limbs[5];
        let a67 = self.limbs[6] | self.limbs[7];
        let a03 = a01 | a23;
        let a47 = a45 | a67;
        let a07 = a03 | a47;
        or_zero_iff(self.limbs[0], self.limbs[1]);
        or_zero_iff(self.limbs[2], self.limbs[3]);
        or_zero_iff(self.limbs[4], self.limbs[5]);
        or_zero_iff(self.limbs[6], self.limbs[7]);
        or_zero_iff(a01, a23);
        or_zero_iff(a45, a67);
        or_zero_iff(a03, a47);
        or_zero_iff(a07, self.limbs[8]);
        if all == 0 {
            self.all_zero_9();
        } else if self.limbs[0] != 0 {
            self.any_nonzero_not_all_zero(0);
        } else if self.limbs[1] != 0 {
            self.any_nonzero_not_all_zero(1);
        } else if self.limbs[2] != 0 {
            self.any_nonzero_not_all_zero(2);
        } else if self.limbs[3] != 0 {
            self.any_nonzero_not_all_zero(3);
        } else if self.limbs[4] != 0 {
            self.any_nonzero_not_all_zero(4);
        } else if self.limbs[5] != 0 {
            self.any_nonzero_not_all_zero(5);
        } else if self.limbs[6] != 0 {
            self.any_nonzero_not_all_zero(6);
        } else if self.limbs[7] != 0 {
            self.any_nonzero_not_all_zero(7);
        } else {
            self.any_nonzero_not_all_zero(8);
        }
    }

    pub(package) const fn is_zero(self: &IntBits<BITS>) bool
        ensures |r| r == (self.uval() == 0)
        ensures |r| r == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 4 {
            let all = self.limbs[0] | self.get(1) | self.get(2) | self.get(3);

            assert all == 0 == (self.uval() == 0) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == 0
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.is_zero_4_ok(all);
            };
            return all == 0;
        }
        if n == 9 {
            let a01 = self.limbs[0] | self.get(1);
            let a23 = self.get(2) | self.get(3);
            let a45 = self.get(4) | self.get(5);
            let a67 = self.get(6) | self.get(7);
            let all = a01 | a23 | (a45 | a67) | self.get(8);

            assert all == 0 == (self.uval() == 0) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == 0
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.is_zero_9_ok(all);
            };
            return all == 0;
        }
        for i in 0..n
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if self.limbs[i] != 0 {
                assert self.uval() != 0 by {
                    IntBits::<BITS>::bits_width_ok();
                    nlimbs_split(BITS);
                    self.limbs_val_is_zero_iff(n);
                };
                return false;
            }
        }
        assert self.uval() == 0 by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            self.limbs_val_is_zero_iff(n);
        };
        return true;
    }

    pub(package) const fn bit(self: &IntBits<BITS>, i: usize) u64
        ensures |r| r <= 1 && (i >= BITS ==> r == 0)
        ensures |r| i < BITS ==> r == (self.limbs[i / 64] >> (i % 64) as u64 & 1u64)
    {
        if i >= BITS {
            return 0;
        }
        return self.limbs[i / 64] >> (i % 64) as u64 & 1u64;
    }

    pub(package) const fn set_bit(self: &mut IntBits<BITS>, i: usize, on: bool)
        ensures i < BITS ==> self.bit(i) == if on {
            1u64
        } else {
            0u64
        }
        ensures forall j in 0..IntBits::<BITS>::nlimbs() { j == i / 64 || self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        if i >= BITS {
            return;
        }
        let mask = 1u64 << (i % 64) as u64;
        let cur = self.get(i / 64);
        if on {
            self.set(i / 64, cur | mask);
        } else {
            self.set(i / 64, cur & ~mask);
        }
    }

    pub(package) const fn len(self: &IntBits<BITS>) usize
        ensures |r| r <= IntBits::<BITS>::nlimbs()
        ensures |r| r == 0 == (self.uval() == 0)
        ensures |r| r > 0 ==> self.limbs[r - 1] != 0
        ensures |r| forall i in r..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
        ensures |r| self.limbs_val(r) == self.uval()
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        let mut n = nl;
        while n > 0 && self.limbs[n - 1] == 0
            invariant n <= nl && forall i in n..nl { self.limbs[i] == 0 }
        {
            n = n - 1;
        }
        assert self.limbs_val(n) == self.uval() && n == 0 == (self.uval() == 0) by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            self.limbs_val_tail_zero(n, nl);
            self.limbs_val_is_zero_iff(nl);
        };
        return n;
    }

    pub(package) lemma top_bit_bounds(self: &IntBits<BITS>, i: usize, l: u64, bit_in_limb: usize)
        requires self.valid() && i < IntBits::<BITS>::nlimbs() && l == self.limbs[i] && l != 0
        requires forall j in i + 1..IntBits::<BITS>::nlimbs() { self.limbs[j] == 0 }
        requires bit_in_limb < 64 && pow_int(2, bit_in_limb as int) <= l as int && l as int < pow_int(
            2,
            bit_in_limb as int + 1,
        )
        ensures i * 64 + bit_in_limb < BITS
        ensures pow_int(2, (i * 64 + bit_in_limb) as int) <= self.uval()
        ensures self.uval() < pow_int(2, (i * 64 + bit_in_limb) as int + 1)
        ensures self.uval() > 0
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        if i + 1 == n && BITS % 64 != 0 {
            self.valid_top();
            if bit_in_limb >= BITS % 64 {
                pow2_mono((BITS % 64) as int, bit_in_limb as int);
                assert false by {};
            }
        }
        let res = i * 64 + bit_in_limb;
        self.limbs_val_tail_zero(i + 1, n);
        self.limbs_val_step(i);
        self.limbs_val_bounds(i);
        pow2_pos(bit_in_limb as int);
        pow2_pos(res as int);
        base64_eq_pow2(i as int);
        base64_pos(i as int);
        pow2_add(64 * i as int, bit_in_limb as int);
        pow2_add(64 * i as int, bit_in_limb as int + 1);
        mul_eq_r(base64(i as int), pow_int(2, 64 * i as int), pow_int(2, bit_in_limb as int));
        mul_eq_r(base64(i as int), pow_int(2, 64 * i as int), pow_int(2, bit_in_limb as int + 1));
        assert pow_int(2, res as int) == pow_int(2, bit_in_limb as int) * base64(i as int) by {};
        assert pow_int(2, res as int + 1) == pow_int(2, bit_in_limb as int + 1) * base64(i as int) by {};
        mul_le_nn(pow_int(2, bit_in_limb as int), l as int, base64(i as int), base64(i as int));
        mul_le_nn(l as int + 1, pow_int(2, bit_in_limb as int + 1), base64(i as int), base64(i as int));
    }

    pub(package) const fn top_bit(self: &IntBits<BITS>) i64
        requires self.valid()
        ensures |r| self.uval() == 0 ==> r == -1
        ensures |r| self.uval() > 0 ==> 0 <= r && r as int < BITS as int && pow_int(2, r as int) <= self.uval() && self.uval() < pow_int(
            2,
            r as int + 1,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        self.limbs_val_is_zero_iff(n);
        let mut i = n;
        while i > 0
            invariant i <= n && forall j in i..n { self.limbs[j] == 0 }
        {
            i = i - 1;
            let l = self.limbs[i];
            if l != 0 {
                let bit_in_limb = 63 - l.leading_zeros();
                u64_shr_eq_one(l, bit_in_limb as u64);
                self.top_bit_bounds(i, l, bit_in_limb);
                let res = i * 64 + bit_in_limb;
                return res as i64;
            }
        }
        assert self.uval() == 0 by {};
        return -1;
    }

    pub(package) lemma add_limb_pair(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        cin: u64,
        cout: u64,
    )
        requires i < IntBits::<BITS>::nlimbs() && cin <= 1 && cout <= 1
        requires r.limbs_val(i) + cin as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        requires r.limbs[i] as int + cout as int * b64() == self.limbs[i] as int + other.limbs[i] as int + cin as int
        ensures r.limbs_val(i + 1) + cout as int * base64((i + 1) as int) == self.limbs_val(i + 1) + other.limbs_val(
            i + 1,
        )
    {
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        assert base64(i as int + 1) == b64() * base64(i as int) by {};
        add_step_limb(
            self.limbs_val(i),
            other.limbs_val(i),
            r.limbs_val(i),
            self.limbs[i],
            other.limbs[i],
            r.limbs[i],
            cin,
            cout,
            base64(i as int),
            base64(i as int + 1),
        );
    }

    pub(package) lemma sub_limb_pair(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        bin: u64,
        bout: u64,
    )
        requires i < IntBits::<BITS>::nlimbs() && bin <= 1 && bout <= 1
        requires r.limbs_val(i) - bin as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        requires r.limbs[i] as int - bout as int * b64() == self.limbs[i] as int - other.limbs[i] as int - bin as int
        ensures r.limbs_val(i + 1) - bout as int * base64((i + 1) as int) == self.limbs_val(i + 1) - other.limbs_val(
            i + 1,
        )
    {
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        assert base64(i as int + 1) == b64() * base64(i as int) by {};
        sub_step_limb(
            self.limbs_val(i),
            other.limbs_val(i),
            r.limbs_val(i),
            self.limbs[i],
            other.limbs[i],
            r.limbs[i],
            bin,
            bout,
            base64(i as int),
            base64(i as int + 1),
        );
    }

    pub(package) lemma add_256_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        c0: u64,
        t1: u64,
        c1: u64,
        t2: u64,
        c2: u64,
        t3: u64,
        c3: u64,
    )
        requires BITS == 256
        requires r.limbs[0] == self.limbs[0].wrapping_add(other.limbs[0]) && c0 == (r.limbs[0] < self.limbs[0]) as u64
        requires t1 == self.limbs[1].wrapping_add(other.limbs[1]) && r.limbs[1] == t1.wrapping_add(c0) && c1 == ((t1 < self.limbs[1]) as u64 | (r.limbs[1] < t1) as u64)
        requires t2 == self.limbs[2].wrapping_add(other.limbs[2]) && r.limbs[2] == t2.wrapping_add(c1) && c2 == ((t2 < self.limbs[2]) as u64 | (r.limbs[2] < t2) as u64)
        requires t3 == self.limbs[3].wrapping_add(other.limbs[3]) && r.limbs[3] == t3.wrapping_add(c2) && c3 == ((t3 < self.limbs[3]) as u64 | (r.limbs[3] < t3) as u64)
        ensures r.valid() && c3 <= 1
        ensures r.uval() + c3 as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures c3 == 0 ==> r.uval() == self.uval() + other.uval()
        ensures c3 == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        assert IntBits::<BITS>::nlimbs() == 4 && r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && other.limbs_val(0) == 0 by {};
        add_limb0_ident(self.limbs[0], other.limbs[0]);
        self.add_limb_pair(other, r, 0, 0, c0);
        add_limb_ident(self.limbs[1], other.limbs[1], c0);
        self.add_limb_pair(other, r, 1, c0, c1);
        add_limb_ident(self.limbs[2], other.limbs[2], c1);
        self.add_limb_pair(other, r, 2, c1, c2);
        add_limb_ident(self.limbs[3], other.limbs[3], c2);
        self.add_limb_pair(other, r, 3, c2, c3);
        self.add_finish_even(other, r, 4, c3);
        add_carry_split(self.uval(), other.uval(), r.uval(), c3, pow_int(2, BITS as int));
    }

    pub(package) lemma add_top_step(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        cin: u64,
        s2: u64,
        top_c: u64,
    )
        requires self.valid() && other.valid() && r.valid() && BITS % 64 != 0 && i < IntBits::<BITS>::nlimbs() && i + 1 == IntBits::<
            BITS
        >::nlimbs() && cin <= 1
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        requires prev_r.limbs_val(i) + cin as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        requires s2 as int == self.limbs[i] as int + other.limbs[i] as int + cin as int || s2 as int + b64() == self.limbs[i] as int + other.limbs[i] as int + cin as int
        requires r.limbs[i] as int + top_c as int * pow_int(2, (BITS % 64) as int) == s2 as int
        ensures top_c <= 1 && r.uval() + top_c as int * pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let k = (BITS % 64) as u64;
        let a = self.limbs[i];
        let b = other.limbs[i];
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);
        self.valid_top();
        other.valid_top();
        pow2_64();
        pow2_1();
        pow2_add(63, 1);
        pow2_pos(k as int);
        pow2_mono(k as int, 63);
        assert i == BITS / 64 && pow_int(2, 64) == pow_int(2, 63) * 2 && pow_int(2, k as int) <= 9223372036854775808 by {};
        let top_val = r.limbs[i];
        assert a as int < pow_int(2, k as int) && b as int < pow_int(2, k as int) by {};
        assert s2 as int == a as int + b as int + cin as int by {};
        let pk = pow_int(2, k as int);
        assert s2 as int < 2 * pk by {};
        assert top_val as int + top_c as int * pk == s2 as int by {};
        if top_c >= 2 {
            mul_le_nn(2, top_c as int, pk, pk);
            assert false by {};
        }
        assert top_c <= 1 by {};
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        let bi = base64(i as int);

        assert bi == base64(BITS as int / 64) && pk == pow_int(2, BITS as int % 64) && bi * pk == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(top_val as int + top_c as int * pk, a as int + b as int + cin as int, bi);
        assert top_c as int * pk * bi == top_c as int * (bi * pk) by {};
        mul_eq_r(bi * pk, pow_int(2, BITS as int), top_c as int);
        assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() && other.limbs_val(i + 1) == other.uval() by {};
    }

    pub(package) lemma sub_top_step(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        bin: u64,
        d2: u64,
        borrow: u64,
    )
        requires self.valid() && other.valid() && r.valid() && BITS % 64 != 0 && i < IntBits::<BITS>::nlimbs() && i + 1 == IntBits::<
            BITS
        >::nlimbs() && bin <= 1 && borrow <= 1
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        requires prev_r.limbs_val(i) - bin as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        requires d2 as int - borrow as int * b64() == self.limbs[i] as int - other.limbs[i] as int - bin as int
        requires r.limbs[i] == (d2 & IntBits::<BITS>::top_mask())
        ensures r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let k = (BITS % 64) as u64;
        let a = self.limbs[i];
        let b = other.limbs[i];
        nlimbs_split(BITS);
        assert i == BITS / 64 && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
        width_pow2_split(BITS as int);
        self.valid_top();
        other.valid_top();
        sub_top_limb_mask(a, b, bin, k, d2, borrow);
        let top_val = r.limbs[i];
        assert top_val == (d2 & (1u64 << k) - 1) by {};
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        let bi = base64(i as int);
        let pk = pow_int(2, k as int);

        assert bi == base64(BITS as int / 64) && pk == pow_int(2, BITS as int % 64) && bi * pk == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(top_val as int - borrow as int * pk, a as int - b as int - bin as int, bi);
        assert borrow as int * pk * bi == borrow as int * (bi * pk) by {};
        mul_eq_r(bi * pk, pow_int(2, BITS as int), borrow as int);
        assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() && other.limbs_val(i + 1) == other.uval() by {};
    }

    pub(package) lemma add_finish_even(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        n: usize,
        carry: u64,
    )
        requires BITS % 64 == 0 && n == BITS / 64 + (BITS % 64 + 63) / 64 && carry <= 1
        requires r.limbs_val(n) + carry as int * base64(n as int) == self.limbs_val(n) + other.limbs_val(n)
        ensures r.valid() && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);

        assert n == IntBits::<BITS>::nlimbs() && n as int == BITS as int / 64 && base64(n as int) == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(base64(n as int), pow_int(2, BITS as int), carry as int);
        mul_comm(carry as int, base64(n as int));
        mul_comm(carry as int, pow_int(2, BITS as int));
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) && other.uval() == other.limbs_val(n) by {};
    }

    pub(package) lemma sub_finish_even(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        n: usize,
        borrow: u64,
    )
        requires BITS % 64 == 0 && n == BITS / 64 + (BITS % 64 + 63) / 64 && borrow <= 1
        requires r.limbs_val(n) - borrow as int * base64(n as int) == self.limbs_val(n) - other.limbs_val(n)
        ensures r.valid() && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);

        assert n == IntBits::<BITS>::nlimbs() && n as int == BITS as int / 64 && base64(n as int) == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(base64(n as int), pow_int(2, BITS as int), borrow as int);
        mul_comm(borrow as int, base64(n as int));
        mul_comm(borrow as int, pow_int(2, BITS as int));
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) && other.uval() == other.limbs_val(n) by {};
    }

    @inline
    pub(package) fn add_carry_128(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut c: u64 = 0;
        let i1: usize = 1;
        unsafe sc_i128_add(self.limbs[0], self.limbs[i1], other.limbs[0], other.limbs[i1], &mut lo, &mut hi, &mut c);
        let mut r = IntBits::<BITS>::zero();
        r.limbs[0] = lo;
        r.limbs[i1] = hi;

        assert r.valid() && c <= 1 && r.uval() + c as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (c == 0 ==> r.uval() == self.uval() + other.uval()) && (c == 1 ==> r.uval() + pow_int(
            2,
            BITS as int,
        ) == self.uval() + other.uval()) by {
            r.limbs_val_2();
            self.limbs_val_2();
            other.limbs_val_2();
            base64_small();
            width_pow2_split(128);
            assert pow_int(2, 0) == 1 && BITS as int / 64 == 2 && pow_int(2, BITS as int) == b128() by {};
            mul_eq_r(b128(), pow_int(2, BITS as int), c as int);
            add_carry_split(self.uval(), other.uval(), r.uval(), c, pow_int(2, BITS as int));
        };
        unsafe *carry_out = c;
        return r;
    }

    @inline
    pub(package) fn add_carry_256(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires BITS == 256 && self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut r = IntBits::<BITS> {};
        let a0 = self.limbs[0];
        let b0 = other.limbs[0];
        let s0 = a0.wrapping_add(b0);
        let c0 = (s0 < a0) as u64;
        r.limbs[0] = s0;
        let i1: usize = 1;
        let i2: usize = 2;
        let i3: usize = 3;
        let a1 = self.get(1);
        let b1 = other.get(1);
        let t1 = a1.wrapping_add(b1);
        let s1 = t1.wrapping_add(c0);
        let c1 = (t1 < a1) as u64 | (s1 < t1) as u64;
        r.limbs[i1] = s1;
        let a2 = self.get(2);
        let b2 = other.get(2);
        let t2 = a2.wrapping_add(b2);
        let s2 = t2.wrapping_add(c1);
        let c2 = (t2 < a2) as u64 | (s2 < t2) as u64;
        r.limbs[i2] = s2;
        let a3 = self.get(3);
        let b3 = other.get(3);
        let t3 = a3.wrapping_add(b3);
        let s3 = t3.wrapping_add(c2);
        let c3 = (t3 < a3) as u64 | (s3 < t3) as u64;
        r.limbs[i3] = s3;
        self.add_256_ok(other, &r, c0, t1, c1, t2, c2, t3, c3);
        unsafe *carry_out = c3;
        return r;
    }

    @inline
    pub(package) fn add_carry_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut r = IntBits::<BITS>::zero();
        let mut carry: u64 = 0;
        let full = BITS / 64;
        for i in 0..full
            invariant r.valid() && carry <= 1
            invariant r.limbs_val(i) + carry as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        {
            let a = self.limbs[i];
            let b = other.limbs[i];
            let cin = carry;
            let s1 = a.wrapping_add(b);
            let c1 = (s1 < a) as u64;
            let s2 = s1.wrapping_add(cin);
            let c2 = (s2 < s1) as u64;
            ghost let prev_r = r;
            r.limbs[i] = s2;
            carry = c1 | c2;

            assert r.valid() && carry <= 1 && r.limbs_val(i + 1) + carry as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) + other.limbs_val(i + 1) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                add_limb_ident(a, b, cin);
                if BITS % 64 != 0 {
                    assert i < BITS / 64 && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
                }
                r.limbs_val_unchanged(&prev_r, i, i);
                self.add_limb_pair(other, &r, i, cin, carry);
            };
        }
        if BITS % 64 != 0 {
            let a = self.limbs[full];
            let b = other.limbs[full];
            let cin = carry;
            let s2 = a.wrapping_add(b).wrapping_add(cin);
            ghost let prev_r = r;
            r.set(full, s2);
            carry = s2 >> (BITS % 64) as u64;

            assert r.valid() && carry <= 1 && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (carry == 0 ==> r.uval() == self.uval() + other.uval()) && (carry == 1 ==> r.uval() + pow_int(
                2,
                BITS as int,
            ) == self.uval() + other.uval()) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                width_pow2_split(BITS as int);
                add_limb_ident(a, b, cin);
                IntBits::<BITS>::top_mask_split(s2, r.limbs[full]);
                self.add_top_step(other, &r, &prev_r, full, cin, s2, carry);
                add_carry_split(self.uval(), other.uval(), r.uval(), carry, pow_int(2, BITS as int));
            };
            unsafe *carry_out = carry;
            return r;
        }

        assert r.valid() && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (carry == 0 ==> r.uval() == self.uval() + other.uval()) && (carry == 1 ==> r.uval() + pow_int(
            2,
            BITS as int,
        ) == self.uval() + other.uval()) by {
            nlimbs_split(BITS);
            self.add_finish_even(other, &r, full, carry);
            add_carry_split(self.uval(), other.uval(), r.uval(), carry, pow_int(2, BITS as int));
        };
        unsafe *carry_out = carry;
        return r;
    }

    pub(package) fn add_carry(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.add_carry_128(other, carry_out);
        }
        if BITS == 256 {
            return self.add_carry_256(other, carry_out);
        }
        return self.add_carry_loop(other, carry_out);
    }

    pub(package) lemma sub_256_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        k0: u64,
        t1: u64,
        k1: u64,
        t2: u64,
        k2: u64,
        t3: u64,
        k3: u64,
    )
        requires BITS == 256
        requires r.limbs[0] == self.limbs[0].wrapping_sub(other.limbs[0]) && k0 == (self.limbs[0] < other.limbs[0]) as u64
        requires t1 == self.limbs[1].wrapping_sub(other.limbs[1]) && r.limbs[1] == t1.wrapping_sub(k0) && k1 == ((self.limbs[1] < other.limbs[1]) as u64 | (t1 < k0) as u64)
        requires t2 == self.limbs[2].wrapping_sub(other.limbs[2]) && r.limbs[2] == t2.wrapping_sub(k1) && k2 == ((self.limbs[2] < other.limbs[2]) as u64 | (t2 < k1) as u64)
        requires t3 == self.limbs[3].wrapping_sub(other.limbs[3]) && r.limbs[3] == t3.wrapping_sub(k2) && k3 == ((self.limbs[3] < other.limbs[3]) as u64 | (t3 < k2) as u64)
        ensures r.valid() && k3 <= 1
        ensures r.uval() - k3 as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures k3 == 0 ==> r.uval() == self.uval() - other.uval()
        ensures k3 == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        assert IntBits::<BITS>::nlimbs() == 4 && r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && other.limbs_val(0) == 0 by {};
        sub_limb0_ident(self.limbs[0], other.limbs[0]);
        self.sub_limb_pair(other, r, 0, 0, k0);
        sub_limb_ident(self.limbs[1], other.limbs[1], k0);
        self.sub_limb_pair(other, r, 1, k0, k1);
        sub_limb_ident(self.limbs[2], other.limbs[2], k1);
        self.sub_limb_pair(other, r, 2, k1, k2);
        sub_limb_ident(self.limbs[3], other.limbs[3], k2);
        self.sub_limb_pair(other, r, 3, k2, k3);
        self.sub_finish_even(other, r, 4, k3);
        sub_borrow_split(self.uval(), other.uval(), r.uval(), k3, pow_int(2, BITS as int));
    }

    @inline
    pub(package) fn sub_borrow_128(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut b: u64 = 0;
        let i1: usize = 1;
        unsafe sc_i128_sub(self.limbs[0], self.limbs[i1], other.limbs[0], other.limbs[i1], &mut lo, &mut hi, &mut b);
        let mut r = IntBits::<BITS>::zero();
        r.limbs[0] = lo;
        r.limbs[i1] = hi;

        assert r.valid() && b <= 1 && r.uval() - b as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (b == 0 ==> r.uval() == self.uval() - other.uval()) && (b == 1 ==> r.uval() - pow_int(
            2,
            BITS as int,
        ) == self.uval() - other.uval()) by {
            r.limbs_val_2();
            self.limbs_val_2();
            other.limbs_val_2();
            base64_small();
            width_pow2_split(128);
            assert pow_int(2, 0) == 1 && BITS as int / 64 == 2 && pow_int(2, BITS as int) == b128() by {};
            mul_eq_r(b128(), pow_int(2, BITS as int), b as int);
            sub_borrow_split(self.uval(), other.uval(), r.uval(), b, pow_int(2, BITS as int));
        };
        unsafe *borrow_out = b;
        return r;
    }

    @inline
    pub(package) fn sub_borrow_256(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires BITS == 256 && self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut r = IntBits::<BITS> {};
        let a0 = self.limbs[0];
        let b0 = other.limbs[0];
        let d0 = a0.wrapping_sub(b0);
        let k0 = (a0 < b0) as u64;
        r.limbs[0] = d0;
        let i1: usize = 1;
        let i2: usize = 2;
        let i3: usize = 3;
        let a1 = self.get(1);
        let b1 = other.get(1);
        let t1 = a1.wrapping_sub(b1);
        let d1 = t1.wrapping_sub(k0);
        let k1 = (a1 < b1) as u64 | (t1 < k0) as u64;
        r.limbs[i1] = d1;
        let a2 = self.get(2);
        let b2 = other.get(2);
        let t2 = a2.wrapping_sub(b2);
        let d2 = t2.wrapping_sub(k1);
        let k2 = (a2 < b2) as u64 | (t2 < k1) as u64;
        r.limbs[i2] = d2;
        let a3 = self.get(3);
        let b3 = other.get(3);
        let t3 = a3.wrapping_sub(b3);
        let d3 = t3.wrapping_sub(k2);
        let k3 = (a3 < b3) as u64 | (t3 < k2) as u64;
        r.limbs[i3] = d3;
        self.sub_256_ok(other, &r, k0, t1, k1, t2, k2, t3, k3);
        unsafe *borrow_out = k3;
        return r;
    }

    @inline
    pub(package) fn sub_borrow_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut r = IntBits::<BITS>::zero();
        let mut borrow: u64 = 0;
        let full = BITS / 64;
        for i in 0..full
            invariant r.valid() && borrow <= 1
            invariant r.limbs_val(i) - borrow as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        {
            let a = self.limbs[i];
            let b = other.limbs[i];
            let bin = borrow;
            let d1 = a.wrapping_sub(b);
            let b1 = (a < b) as u64;
            let d2 = d1.wrapping_sub(bin);
            let b2 = (d1 < bin) as u64;
            borrow = b1 | b2;
            ghost let prev_r = r;
            r.limbs[i] = d2;

            assert r.valid() && borrow <= 1 && r.limbs_val(i + 1) - borrow as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) - other.limbs_val(i + 1) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                sub_limb_ident(a, b, bin);
                if BITS % 64 != 0 {
                    assert i < BITS / 64 && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
                }
                r.limbs_val_unchanged(&prev_r, i, i);
                self.sub_limb_pair(other, &r, i, bin, borrow);
            };
        }
        if BITS % 64 != 0 {
            let a = self.limbs[full];
            let b = other.limbs[full];
            let bin = borrow;
            let d1 = a.wrapping_sub(b);
            let b1 = (a < b) as u64;
            let d2 = d1.wrapping_sub(bin);
            let b2 = (d1 < bin) as u64;
            borrow = b1 | b2;
            ghost let prev_r = r;
            r.set(full, d2);

            assert r.valid() && borrow <= 1 && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (borrow == 0 ==> r.uval() == self.uval() - other.uval()) && (borrow == 1 ==> r.uval() - pow_int(
                2,
                BITS as int,
            ) == self.uval() - other.uval()) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                width_pow2_split(BITS as int);
                sub_limb_ident(a, b, bin);
                self.sub_top_step(other, &r, &prev_r, full, bin, d2, borrow);
                sub_borrow_split(self.uval(), other.uval(), r.uval(), borrow, pow_int(2, BITS as int));
            };
            unsafe *borrow_out = borrow;
            return r;
        }

        assert r.valid() && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (borrow == 0 ==> r.uval() == self.uval() - other.uval()) && (borrow == 1 ==> r.uval() - pow_int(
            2,
            BITS as int,
        ) == self.uval() - other.uval()) by {
            nlimbs_split(BITS);
            self.sub_finish_even(other, &r, full, borrow);
            sub_borrow_split(self.uval(), other.uval(), r.uval(), borrow, pow_int(2, BITS as int));
        };
        unsafe *borrow_out = borrow;
        return r;
    }

    pub(package) fn sub_borrow(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.sub_borrow_128(other, borrow_out);
        }
        if BITS == 256 {
            return self.sub_borrow_256(other, borrow_out);
        }
        return self.sub_borrow_loop(other, borrow_out);
    }

    pub(package) fn negate(self: &IntBits<BITS>) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| self.uval() == 0 ==> r.uval() == 0
        ensures |r| self.uval() > 0 ==> r.uval() == pow_int(2, BITS as int) - self.uval()
    {
        self.uval_bounds();
        let mut b: u64 = 0;
        let r = IntBits::<BITS>::zero().sub_borrow(self, &mut b);
        r.uval_bounds();
        return r;
    }

    pub(package) lemma mul_wrap_tail_alg(
        r_u: int,
        p0: int,
        hi_q: int,
        carry: int,
        self_i: int,
        a: int,
        other_m: int,
        other_hi: int,
        other_u: int,
        i: int,
        m: int,
        n: int,
    )
        requires 0 <= i && 0 <= m && i + m == n && 0 <= other_hi && 0 <= carry && 0 <= a
        requires p0 + hi_q * base64(n) == self_i * other_u
        requires other_u == other_m + other_hi * base64(m)
        requires r_u + carry * base64(n) == p0 + a * (other_m * base64(i))
        ensures r_u + (hi_q + carry + a * other_hi) * base64(n) == (self_i + a * base64(i)) * other_u
    {
        let bi = base64(i);
        let bm = base64(m);
        let bn = base64(n);
        base64_add(i, m);
        assert bn == bi * bm && bi * bm == bm * bi by {};
        assert (other_m + other_hi * bm) * bi == other_m * bi + other_hi * bm * bi by {};
        mul_assoc(other_hi, bm, bi);
        mul_eq_r(bm * bi, bn, other_hi);
        mul_eq_r(other_u, other_m + other_hi * bm, bi);
        assert other_u * bi == other_m * bi + other_hi * bn by {};
        mul_eq_r(other_u * bi, other_m * bi + other_hi * bn, a);
        assert a * (other_m * bi + other_hi * bn) == a * (other_m * bi) + a * (other_hi * bn) by {};
        mul_assoc(a, other_hi, bn);
        mul_assoc(a, bi, other_u);
        mul_assoc(a, other_u, bi);
        assert bi * other_u == other_u * bi by {};
        mul_eq_r(bi * other_u, other_u * bi, a);
        assert (self_i + a * bi) * other_u == self_i * other_u + a * bi * other_u by {};
        assert (hi_q + carry + a * other_hi) * bn == hi_q * bn + carry * bn + a * other_hi * bn by {};
    }

    pub(package) lemma mul_wrap_128_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, hl: u64, hh: u64)
        requires BITS == 128 && self.valid() && other.valid() && r.valid()
        requires r.limbs[0] as int + r.limbs[1] as int * b64() + hl as int * b128() + hh as int * b192() == (self.limbs[0] as int + self.limbs[1] as int * b64()) * (other.limbs[0] as int + other.limbs[1] as int * b64())
        ensures r.uval() == self.uval() * other.uval() % pow_int(2, 128)
        ensures (hl != 0 || hh != 0) == self.uval() * other.uval() >= pow_int(2, 128)
    {
        r.limbs_val_2();
        self.limbs_val_2();
        other.limbs_val_2();
        r.uval_bounds();
        base64_small4();
        width_pow2_split(128);
        assert pow_int(2, 0) == 1 && base64(2) == pow_int(2, 128) && base64(3) == b64() * base64(2) by {};
        let sa = self.limbs[0] as int + self.limbs[1] as int * b64();
        let sb = other.limbs[0] as int + other.limbs[1] as int * b64();
        mul_eq_r(self.uval(), sa, sb);
        mul_eq_r(other.uval(), sb, self.uval());
        assert self.uval() * other.uval() == sa * sb by {};
        let q = hl as int + hh as int * b64();
        mul_assoc(hh as int, b64(), b128());
        mul_eq_r(b64() * b128(), b192(), hh as int);
        assert q * b128() == hl as int * b128() + hh as int * b192() by {};
        mul_eq_r(b128(), pow_int(2, 128), q);
        assert self.uval() * other.uval() == q * pow_int(2, 128) + r.uval() by {};
        div_mod_unique(self.uval() * other.uval(), pow_int(2, 128), q, r.uval());
        if q > 0 {
            mul_le_nn(1, q, pow_int(2, 128), pow_int(2, 128));
        }
    }

    pub(package) lemma mul_wrap_1limb_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        na: usize,
        nb: usize,
        r: &IntBits<BITS>,
        lo: u64,
        hi: u64,
    )
        requires BITS >= 128 && self.valid() && other.valid() && r.valid()
        requires na <= 1 && nb <= 1 && self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires lo as int + hi as int * b64() == self.limbs[0] as int * other.limbs[0] as int
        requires r.limbs[0] == lo && r.limbs[1] == hi && forall k in 2..IntBits::<BITS>::nlimbs() { r.limbs[k] == 0 }
        ensures r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int) && self.uval() * other.uval() < pow_int(
            2,
            BITS as int,
        )
    {
        base64_small();
        let n = IntBits::<BITS>::nlimbs();
        assert self.limbs_val(0) == 0 && other.limbs_val(0) == 0 && n >= 2 by {};
        if na == 0 {
            self.uval_ge_limb(0);
        } else {
            self.limbs_val_step(0);
        }
        if nb == 0 {
            other.uval_ge_limb(0);
        } else {
            other.limbs_val_step(0);
        }
        assert self.uval() == self.limbs[0] as int && other.uval() == other.limbs[0] as int by {};
        r.limbs_val_tail_zero(2, n);
        r.limbs_val_step(1);
        r.limbs_val_step(0);
        mul_eq_r(base64(0), 1, lo as int);
        mul_eq_r(base64(1), b64(), hi as int);
        assert r.uval() == lo as int + hi as int * b64() && r.uval() == self.uval() * other.uval() by {};
        width_pow2_split(128);
        pow2_mono(128, BITS as int);
        pow2_pos(BITS as int);
        assert pow_int(2, 0) == 1 && base64(2) == pow_int(2, 128) && r.uval() < base64(2) by {};
        div_mod_unique(self.uval() * other.uval(), pow_int(2, BITS as int), 0, r.uval());
    }

    pub(package) lemma mul_wrap_carry_slot_zero(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        hi_q: int,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && hi_q >= 0 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && i + nb < IntBits::<
            BITS
        >::nlimbs()
        requires other.uval() == other.limbs_val(nb)
        requires r.uval() + hi_q * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(i) * other.uval()
        ensures r.limbs[i + nb] == 0
    {
        let n = IntBits::<BITS>::nlimbs();
        self.limbs_val_bounds(i);
        other.limbs_val_bounds(nb);
        base64_pos(i as int);
        base64_pos(nb as int);
        base64_add(i as int, nb as int);
        mul_le_nn(self.limbs_val(i), base64(i as int) - 1, other.uval(), base64(nb as int) - 1);
        let d = n - (i + nb);
        base64_add((i + nb) as int, d as int);
        base64_pos((i + nb) as int);
        base64_pos(d as int);
        mul_le_nn(base64((i + nb) as int), base64((i + nb) as int), 1, base64(d as int));
        r.uval_ge_limb(i + nb);
        r.limbs_val_bounds(n);
        if hi_q > 0 {
            mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
        }
        if r.limbs[i + nb] != 0 {
            mul_le_nn(1, r.limbs[i + nb] as int, base64((i + nb) as int), base64((i + nb) as int));
        }
    }

    pub(package) lemma mul_wrap_row_tail(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        p0: int,
        prev_hi_q: int,
        carry: u64,
        i: usize,
        m: usize,
        na: usize,
        nb: usize,
        small: bool,
        over_in: bool,
    )
        requires self.valid() && other.valid() && prev_hi_q >= 0 && i < na && na <= IntBits::<BITS>::nlimbs() && nb <= IntBits::<
            BITS
        >::nlimbs()
        requires m <= nb && i + m == IntBits::<BITS>::nlimbs() && self.limbs[i] != 0
        requires other.uval() == other.limbs_val(nb)
        requires p0 + prev_hi_q * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(i) * other.uval()
        requires r.uval() + carry as int * base64((i + m) as int) == p0 + self.limbs[i] as int * (other.limbs_val(m) * base64(
            i as int,
        ))
        requires over_in ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        requires prev_hi_q > 0 ==> over_in
        requires small ==> other.uval() > other.limbs_val(IntBits::<BITS>::nlimbs() - i) ==> over_in
        requires !small ==> na + nb - 2 >= IntBits::<BITS>::nlimbs() ==> over_in
        ensures prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m) >= 0
        ensures r.uval() + (prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m)) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.limbs_val(i + 1) * other.uval()
        ensures over_in || carry != 0 ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m) > 0 ==> over_in || carry != 0
    {
        let n = IntBits::<BITS>::nlimbs();
        let a = self.limbs[i];
        let o_hi = other.limbs_val_hi(m);
        let hi_q = prev_hi_q + carry as int + a as int * o_hi;
        other.limbs_val_split(m);
        other.limbs_val_hi_nonneg(m);
        self.limbs_val_step(i);
        mul_le_nn(0, a as int, 0, o_hi);
        assert (i + m) as int == n as int && base64((i + m) as int) == base64(n as int) by {};
        mul_eq_r(base64((i + m) as int), base64(n as int), carry as int);
        IntBits::<BITS>::mul_wrap_tail_alg(
            r.uval(),
            p0,
            prev_hi_q,
            carry as int,
            self.limbs_val(i),
            a as int,
            other.limbs_val(m),
            o_hi,
            other.uval(),
            i as int,
            m as int,
            n as int,
        );
        mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), other.uval());
        if carry != 0 {
            r.limbs_val_bounds(n);
            self.limbs_val_bounds(i + 1);
            self.limbs_val_split(i + 1);
            self.limbs_val_hi_nonneg(i + 1);
            base64_pos((i + 1) as int);
            mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
            other.uval_bounds();
            mul_le_nn(self.limbs_val(i + 1), self.uval(), other.uval(), other.uval());
            base64_pos(n as int);
            mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
        }
        if o_hi > 0 {
            base64_pos(m as int);
            mul_le_nn(1, o_hi, base64(m as int), base64(m as int));
            if small {
                assert m == n - i && other.uval() > other.limbs_val(n - i) by {};
            } else {
                assert m < nb && na + nb - 2 >= n by {};
            }
        }
    }

    pub(package) lemma mul_prod_ge_base(self: &IntBits<BITS>, other: &IntBits<BITS>, i: usize, j: usize)
        requires self.valid() && other.valid() && i < IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs()
        requires i + j >= IntBits::<BITS>::nlimbs() && self.limbs[i] != 0 && other.limbs[j] != 0
        ensures self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        self.uval_ge_limb(i);
        other.uval_ge_limb(j);
        base64_pos(i as int);
        base64_pos(j as int);
        base64_add(i as int, j as int);
        mul_le_nn(1, self.limbs[i] as int, base64(i as int), base64(i as int));
        mul_le_nn(1, other.limbs[j] as int, base64(j as int), base64(j as int));
        mul_le_nn(base64(i as int), self.uval(), base64(j as int), other.uval());
        let d = i + j - n;
        base64_add(n as int, d as int);
        base64_pos(n as int);
        base64_pos(d as int);
        mul_le_nn(base64(n as int), base64(n as int), 1, base64(d as int));
    }

    pub(package) lemma mul_wrap_row_mid(
        r_u: int,
        p0: int,
        hi_q: int,
        self_i: int,
        self_i1: int,
        a: int,
        other_m: int,
        other_u: int,
        i: int,
        n: int,
    )
        requires 0 <= i && self_i1 == self_i + a * base64(i) && other_m == other_u
        requires p0 + hi_q * base64(n) == self_i * other_u
        requires r_u == p0 + a * (other_m * base64(i))
        ensures r_u + hi_q * base64(n) == self_i1 * other_u
    {
        mul_eq_r(other_m, other_u, base64(i));
        mul_eq_r(other_m * base64(i), other_u * base64(i), a);
        mul_assoc(a, base64(i), other_u);
        mul_assoc(a, other_u, base64(i));
        assert other_u * base64(i) == base64(i) * other_u by {};
        mul_eq_r(other_u * base64(i), base64(i) * other_u, a);
        assert (self_i + a * base64(i)) * other_u == self_i * other_u + a * base64(i) * other_u by {};
        mul_eq_r(self_i1, self_i + a * base64(i), other_u);
    }

    pub(package) lemma limbs_at_unchanged(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize, k: usize)
        requires k < IntBits::<BITS>::nlimbs() && k != idx
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures self.limbs[k] == prev.limbs[k]
    {}

    @always_inline
    pub(package) fn mul_wrap_row(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &mut IntBits<BITS>,
        a: u64,
        i: usize,
        m: usize,
        nb: usize,
    ) u64
        requires self.valid() && other.valid() && i < IntBits::<BITS>::nlimbs() && m <= nb && nb <= IntBits::<BITS>::nlimbs() && i + m <= IntBits::<
            BITS
        >::nlimbs()
        requires i + m < IntBits::<BITS>::nlimbs() ==> r.limbs[i + m] == 0
        ensures |carry| i + m < IntBits::<BITS>::nlimbs() ==> r.limbs[i + m] == 0
        ensures |carry| r.uval() + carry as int * base64((i + m) as int) == old(r.uval()) + a as int * (other.limbs_val(
            m,
        ) * base64(i as int))
    {
        ghost let p0 = r.uval();
        let n = IntBits::<BITS>::nlimbs();
        let mut carry: u64 = 0;
        for j in 0..m
            invariant 0 <= j && j <= m && m <= nb && i + m <= n && n == IntBits::<BITS>::nlimbs()
            invariant i + m < n ==> r.limbs[i + m] == 0
            invariant r.uval() + carry as int * base64((i + j) as int) == p0 + a as int * (other.limbs_val(j) * base64(
                i as int,
            ))
        {
            let ij = i + j;
            let mut hi: u64 = 0;
            let b = other.limbs[j];
            let lo = mul_wide(a, b, &mut hi);
            let cur = r.limbs[ij];
            let s1 = cur.wrapping_add(lo);
            ghost let h0 = hi;
            ghost let c_in = carry;
            IntBits::<BITS>::mul_acc_limb(a, b, cur, c_in, lo, h0, s1, s1.wrapping_add(c_in));
            hi = hi + (s1 < cur) as u64;
            let s2 = s1.wrapping_add(carry);
            hi = hi + (s2 < s1) as u64;
            ghost let prev_r = *r;
            carry = hi;
            r.set_limb_raw(ij, s2);
            if i + m < n {
                r.limbs_at_unchanged(&prev_r, ij, i + m);
            }

            assert r.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other.limbs_val(j + 1) * base64(
                i as int,
            )) by {
                r.limbs_val_update(&prev_r, ij);
                other.limbs_val_step(j);
                assert ij as int == i as int + j as int && (i + j + 1) as int == i as int + j as int + 1 by {};
                IntBits::<BITS>::mul_row_step_int(
                    prev_r.uval(),
                    cur as int,
                    s2 as int,
                    c_in as int,
                    carry as int,
                    p0,
                    a as int,
                    other.limbs_val(j),
                    b as int,
                    i as int,
                    j as int,
                );
                mul_eq_r(other.limbs_val(j + 1), other.limbs_val(j) + b as int * base64(j as int), base64(i as int));
                mul_eq_r(
                    other.limbs_val(j + 1) * base64(i as int),
                    (other.limbs_val(j) + b as int * base64(j as int)) * base64(i as int),
                    a as int,
                );
            };
        }
        return carry;
    }

    @always_inline
    pub(package) fn mul_wrap_loop_small(self: &IntBits<BITS>, other: &IntBits<BITS>, out_over: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        ensures |r| *out_over == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let mut over = false;
        ghost let mut hi_q: int = 0;
        for i in 0..n
            invariant 0 <= i && i <= n && n == IntBits::<BITS>::nlimbs()
            invariant hi_q >= 0
            invariant r.uval() + hi_q * base64(n as int) == self.limbs_val(i) * other.uval()
            invariant over ==> self.uval() * other.uval() >= base64(n as int)
            invariant hi_q > 0 ==> over
        {
            let a = self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) by {
                    self.limbs_val_step(i);
                };
                continue;
            }
            for j in n - i..n
                invariant n - i <= j && j <= n
                invariant over ==> self.uval() * other.uval() >= base64(n as int)
                invariant hi_q > 0 ==> over
                invariant other.limbs_val(j) > other.limbs_val(n - i) ==> over
            {
                if other.limbs[j] != 0 {
                    over = true;
                    self.mul_prod_ge_base(other, i, j);
                }
                assert other.limbs_val(j + 1) > other.limbs_val(n - i) ==> over by {
                    other.limbs_val_step(j);
                };
            }
            let m = n - i;
            ghost let p0 = r.uval();
            let carry = self.mul_wrap_row(other, &mut r, a, i, m, n);
            ghost let over_before = over;
            if carry != 0 {
                over = true;
            }
            self.mul_wrap_row_tail(other, &r, p0, hi_q, carry, i, m, n, n, true, over_before);
            ghost hi_q = hi_q + carry as int + a as int * other.limbs_val_hi(m);
        }

        assert r.uval() == self.uval() * other.uval() % base64(n as int) && r.uval() + self.uval() * other.uval() / base64(
            n as int,
        ) * base64(n as int) == self.uval() * other.uval() && over == self.uval() * other.uval() >= base64(n as int) by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            r.limbs_val_bounds(n);
            base64_pos(n as int);
            div_mod_unique(self.uval() * other.uval(), base64(n as int), hi_q, r.uval());
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        *out_over = over;
        return r;
    }

    @always_inline
    pub(package) fn mul_wrap_loop_wide(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        na: usize,
        nb: usize,
        over_in: bool,
        out_over: &mut bool,
    ) IntBits<BITS>
        requires self.valid() && other.valid()
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires na + nb - 2 >= IntBits::<BITS>::nlimbs() ==> over_in
        requires over_in ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        ensures |r| *out_over == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let mut over = over_in;
        ghost let mut hi_q: int = 0;
        for i in 0..na
            invariant 0 <= i && i <= na && na <= n && nb <= n && n == IntBits::<BITS>::nlimbs()
            invariant self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
            invariant hi_q >= 0
            invariant r.uval() + hi_q * base64(n as int) == self.limbs_val(i) * other.uval()
            invariant over ==> self.uval() * other.uval() >= base64(n as int)
            invariant hi_q > 0 ==> over
            invariant na + nb - 2 >= n ==> over
        {
            let a = self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) by {
                    self.limbs_val_step(i);
                };
                continue;
            }
            let m = if nb < n - i {
                nb
            } else {
                n - i
            };
            ghost let p0 = r.uval();
            if i + m < n {
                self.mul_wrap_carry_slot_zero(other, &r, hi_q, i, nb);
            }
            let carry = self.mul_wrap_row(other, &mut r, a, i, m, nb);
            if i + m < n {
                ghost let prev_r = r;
                set_arr(&mut r.limbs, i + m, carry);
                assert r.uval() + hi_q * base64(n as int) == self.limbs_val(i + 1) * other.uval() by {
                    r.limbs_val_update(&prev_r, i + m);
                    self.limbs_val_step(i);
                    IntBits::<BITS>::mul_wrap_row_mid(
                        r.uval(),
                        p0,
                        hi_q,
                        self.limbs_val(i),
                        self.limbs_val(i + 1),
                        a as int,
                        other.limbs_val(m),
                        other.uval(),
                        i as int,
                        n as int,
                    );
                };
            } else {
                ghost let over_before = over;
                if carry != 0 {
                    over = true;
                }
                self.mul_wrap_row_tail(other, &r, p0, hi_q, carry, i, m, na, nb, false, over_before);
                ghost hi_q = hi_q + carry as int + a as int * other.limbs_val_hi(m);
            }
        }

        assert r.uval() == self.uval() * other.uval() % base64(n as int) && r.uval() + self.uval() * other.uval() / base64(
            n as int,
        ) * base64(n as int) == self.uval() * other.uval() && over == self.uval() * other.uval() >= base64(n as int) by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            mul_eq_r(self.limbs_val(na), self.uval(), other.uval());
            r.limbs_val_bounds(n);
            base64_pos(n as int);
            div_mod_unique(self.uval() * other.uval(), base64(n as int), hi_q, r.uval());
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        *out_over = over;
        return r;
    }

    @always_inline
    pub(package) fn mul_wrap_1limb(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        na1: usize,
        nb1: usize,
        overflow: &mut bool,
    ) IntBits<BITS>
        requires self.valid() && other.valid() && BITS >= 128 && na1 <= 1 && nb1 <= 1
        requires forall k in na1..IntBits::<BITS>::nlimbs() { self.limbs[k] == 0 }
        requires forall k in nb1..IntBits::<BITS>::nlimbs() { other.limbs[k] == 0 }
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        self.limbs_val_tail_zero(na1, n);
        other.limbs_val_tail_zero(nb1, n);
        let a0 = self.get(0);
        let b0 = other.get(0);
        assert a0 == self.limbs[0] && b0 == other.limbs[0] by {};
        let mut hi: u64 = 0;
        let lo = mul_wide(a0, b0, &mut hi);
        let hi_v = hi;
        r.set_limbs_2(lo, hi_v);
        *overflow = false;
        assert forall k in 2..IntBits::<BITS>::nlimbs() { r.limbs[k] == 0 } by {};
        assert lo as int + hi_v as int * b64() == self.limbs[0] as int * other.limbs[0] as int by {
            mul_eq_r(a0 as int, self.limbs[0] as int, b0 as int);
            mul_eq_r(b0 as int, other.limbs[0] as int, self.limbs[0] as int);
        };
        self.mul_wrap_1limb_ok(other, na1, nb1, &r, lo, hi_v);
        return r;
    }

    @inline
    pub(package) fn mul_wrap_128(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut hl: u64 = 0;
        let mut hh: u64 = 0;
        let a0 = self.get(0);
        let a1 = self.get(1);
        let b0 = other.get(0);
        let b1 = other.get(1);
        assert a0 == self.limbs[0] && a1 == unsafe self.limbs[1] && b0 == other.limbs[0] && b1 == unsafe other.limbs[1] by {};
        unsafe sc_i128_mul(a0, a1, b0, b1, &mut lo, &mut hi, &mut hl, &mut hh);
        let lo_v = lo;
        let hi_v = hi;
        let hl_v = hl;
        let hh_v = hh;
        let mut r = IntBits::<BITS>::zero();
        r.set_limbs_2(lo_v, hi_v);
        *overflow = hl_v != 0 || hh_v != 0;
        mul_eq_r(r.get(1) as int, hi_v as int, b64());
        mul_eq_r(a1 as int, self.get(1) as int, b64());
        mul_eq_r(b1 as int, other.get(1) as int, b64());
        mul_eq_r(
            a0 as int + a1 as int * b64(),
            self.limbs[0] as int + self.get(1) as int * b64(),
            b0 as int + b1 as int * b64(),
        );
        mul_eq_r(
            b0 as int + b1 as int * b64(),
            other.limbs[0] as int + other.get(1) as int * b64(),
            self.limbs[0] as int + self.get(1) as int * b64(),
        );
        self.mul_wrap_128_ok(other, &r, hl_v, hh_v);
        return r;
    }

    @inline
    pub(package) fn mul_wrap_general(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        if n <= 4 {
            let mut over = false;
            let mut r = self.mul_wrap_loop_small(other, &mut over);
            self.mul_wrap_finish(other, &mut r, over, overflow);
            return r;
        }
        let na = self.len();
        let nb = other.len();
        if na == 0 || nb == 0 {
            let r = IntBits::<BITS>::zero();
            *overflow = false;

            assert r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int) && self.uval() * other.uval() < pow_int(
                2,
                BITS as int,
            ) by {
                self.limbs_val_tail_zero(na, n);
                other.limbs_val_tail_zero(nb, n);
                pow2_pos(BITS as int);
                div_mod_unique(0, pow_int(2, BITS as int), 0, 0);
            };
            return r;
        }
        let mut over = na + nb - 2 >= n;
        if over {
            self.mul_prod_ge_base(other, na - 1, nb - 1);
        }
        self.limbs_val_tail_zero(na, n);
        other.limbs_val_tail_zero(nb, n);
        let mut r = self.mul_wrap_loop_wide(other, na, nb, over, &mut over);
        self.mul_wrap_finish(other, &mut r, over, overflow);
        return r;
    }

    pub(package) fn mul_wrap(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        if BITS == 128 && use_i128() {
            return self.mul_wrap_128(other, overflow);
        }
        if BITS >= 128 {
            let na1 = self.len();
            let nb1 = other.len();
            if na1 <= 1 && nb1 <= 1 {
                return self.mul_wrap_1limb(other, na1, nb1, overflow);
            }
        }
        return self.mul_wrap_general(other, overflow);
    }

    @always_inline
    pub(package) fn mul_wrap_finish(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &mut IntBits<BITS>,
        over_in: bool,
        overflow: &mut bool,
    )
        requires self.valid() && other.valid()
        requires r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        requires r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        requires over_in == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut over = over_in;
        ghost let hi_q = self.uval() * other.uval() / base64(n as int);
        assert hi_q >= 0 && over == hi_q > 0 by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            base64_pos(n as int);
            r.limbs_val_bounds(n);
            if hi_q < 0 {
                mul_le_nn(1, -hi_q, base64(n as int), base64(n as int));
            }
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        ghost let r_raw = *r;
        let top = r.limbs[n - 1];
        let mask = IntBits::<BITS>::top_mask();
        if (top & ~mask) != 0 {
            over = true;
        }
        r.set(n - 1, top);
        r.valid_after_mask_top(top);
        self.uval_bounds();
        other.uval_bounds();
        mul_le_nn(0, self.uval(), 0, other.uval());
        IntBits::<BITS>::mask_top_overflow(&r_raw, r, hi_q, self.uval() * other.uval());
        *overflow = over;
    }

    pub(package) lemma mul_add_limb(a: u64, m: u64, carry: u64, lo: u64, hi: u64, s: u64)
        requires lo as int + hi as int * b64() == a as int * m as int && hi <= 0xFFFFFFFFFFFFFFFE && s == lo.wrapping_add(
            carry,
        )
        ensures hi as int + (s < lo) as int < b64()
        ensures s as int + (hi as int + (s < lo) as int) * b64() == a as int * m as int + carry as int
    {
        wadd_carry_eq(lo, carry, s);
        let c1 = (s < lo) as int;
        assert (hi as int + c1) * b64() == hi as int * b64() + c1 * b64() by {};
    }

    pub(package) lemma mul_acc_limb(a: u64, b: u64, cur: u64, carry: u64, l: u64, h0: u64, s1: u64, s2: u64)
        requires l as int + h0 as int * b64() == a as int * b as int && h0 <= 0xFFFFFFFFFFFFFFFE && s1 == cur.wrapping_add(
            l,
        ) && s2 == s1.wrapping_add(carry)
        ensures h0 as int + (s1 < cur) as int < b64()
        ensures h0 as int + (s1 < cur) as int + (s2 < s1) as int < b64()
        ensures s2 as int + (h0 as int + (s1 < cur) as int + (s2 < s1) as int) * b64() == a as int * b as int + cur as int + carry as int
    {
        wadd_carry_eq(cur, l, s1);
        wadd_carry_eq(s1, carry, s2);
        let c1 = (s1 < cur) as int;
        let c2 = (s2 < s1) as int;
        let h2 = h0 as int + c1 + c2;
        assert h2 * b64() == h0 as int * b64() + c1 * b64() + c2 * b64() by {};
        assert s2 as int + h2 * b64() == a as int * b as int + cur as int + carry as int by {};
        assert a as int <= b64() - 1 && b as int <= b64() - 1 by {};
        mul_le_nn(a as int, b64() - 1, b as int, b64() - 1);
        assert (b64() - 1) * (b64() - 1) + 2 * (b64() - 1) == b64() * b64() - 1 by {};
        if h2 >= b64() {
            mul_le_nn(b64(), h2, b64(), b64());
        }
    }

    pub(package) lemma mask_hi_nonzero_iff(v: u64, k: u64)
        requires 1 <= k && k < 64
        ensures (v & ~((1u64 << k) - 1)) != 0 == (v >> k != 0)
    {
        let m = (1u64 << k) - 1;
        let lo = v & m;
        let hi = v & ~m;
        mask_pow2_mod(v, k);
        shl1_eq_pow2(k);
        assert (lo | hi) == v && (lo & hi) == 0 && lo as int + hi as int == v as int by {};
        assert hi as int == (v >> k) as int * pow_int(2, k as int) by {};
        pow2_pos(k as int);
        if v >> k == 0u64 {
            assert hi as int == 0 && hi == 0u64 by {};
        } else {
            mul_le_nn(1, (v >> k) as int, 1, pow_int(2, k as int));
            assert hi as int >= 1 && hi != 0u64 by {};
        }
    }

    pub(package) lemma mask_top_odd_alg(r_lo: int, top_r: int, top_q: int, carry: int, ti: int, k: int, exact: int)
        requires 0 <= ti && 1 <= k && k < 64 && 0 <= top_r && top_r < pow_int(2, k) && 0 <= r_lo && r_lo < base64(ti) && top_q >= 0 && carry >= 0
        requires r_lo + (top_r + top_q * pow_int(2, k)) * base64(ti) + carry * base64(ti + 1) == exact
        ensures r_lo + top_r * base64(ti) == exact % (base64(ti) * pow_int(2, k))
        ensures (carry > 0 || top_q > 0) == exact >= base64(ti) * pow_int(2, k)
    {
        let bi = base64(ti);
        let pk = pow_int(2, k);
        let pr = pow_int(2, 64 - k);
        let pb = bi * pk;
        base64_pos(ti);
        pow2_pos(k);
        pow2_pos(64 - k);
        pow2_64();
        pow2_add(k, 64 - k);
        assert base64(ti + 1) == b64() * bi && pk * pr == b64() by {};
        mul_eq_r(b64(), pk * pr, bi);
        mul_assoc(bi, pk, pr);
        assert b64() * bi == pb * pr && base64(ti + 1) == pb * pr by {};
        mul_eq_r(base64(ti + 1), pb * pr, carry);
        mul_assoc(carry, pb, pr);
        assert carry * (pb * pr) == carry * pr * pb by {
            mul_assoc(carry, pr, pb);
            assert pb * pr == pr * pb by {};
            mul_eq_r(pb * pr, pr * pb, carry);
        };
        assert (top_r + top_q * pk) * bi == top_r * bi + top_q * pk * bi by {};
        mul_assoc(top_q, pk, bi);
        assert pk * bi == pb by {};
        mul_eq_r(pk * bi, pb, top_q);
        let q = top_q + carry * pr;
        let rem = r_lo + top_r * bi;
        assert q * pb == top_q * pb + carry * pr * pb && exact == q * pb + rem by {};
        mul_le_nn(0, top_r, 0, bi);
        mul_le_nn(top_r, pk - 1, bi, bi);
        assert (pk - 1) * bi == pk * bi - bi && 0 <= rem && rem < pb by {};
        mul_le_nn(0, carry, 0, pr);
        mul_le_nn(0, q, 0, pb);
        mul_le_nn(1, pb, 1, 1);
        assert pb >= 1 && exact >= 0 by {
            mul_le_nn(1, bi, 1, pk);
        };
        div_mod_unique(exact, pb, q, rem);
        if carry > 0 || top_q > 0 {
            assert q >= 1 by {
                if carry > 0 {
                    mul_le_nn(1, carry, 1, pr);
                }
            };
            mul_le_nn(1, q, pb, pb);
        }
    }

    pub(package) lemma top_mask_full(x: u64)
        requires BITS >= 1 && BITS % 64 == 0
        ensures (x & IntBits::<BITS>::top_mask()) == x && (x & ~IntBits::<BITS>::top_mask()) == 0u64
    {
        assert IntBits::<BITS>::top_mask() == 0xFFFFFFFFFFFFFFFFu64 && ~IntBits::<BITS>::top_mask() == 0u64 by {};
    }

    pub(package) lemma top_mask_split(top_raw: u64, top_m: u64)
        requires BITS >= 1 && BITS % 64 != 0 && top_m == (top_raw & IntBits::<BITS>::top_mask())
        ensures top_raw as int == top_m as int + (top_raw >> (BITS % 64) as u64) as int * pow_int(2, (BITS % 64) as int)
        ensures top_m as int < pow_int(2, (BITS % 64) as int)
        ensures (top_raw & ~IntBits::<BITS>::top_mask()) != 0 == (top_raw >> (BITS % 64) as u64 != 0)
    {
        let m = BITS % 64;
        let k = m as u64;
        assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && k as int == m as int && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
        assert (top_raw & IntBits::<BITS>::top_mask()) == (top_raw & (1u64 << k) - 1) && (top_raw & ~IntBits::<BITS>::top_mask()) == (top_raw & ~((1u64 << k) - 1)) by {};
        mask_pow2_mod(top_raw, k);
        IntBits::<BITS>::mask_hi_nonzero_iff(top_raw, k);
    }

    pub(package) lemma mask_top_eq_if_lt(x: u64)
        requires BITS >= 1 && BITS % 64 != 0 && x as int < pow_int(2, (BITS % 64) as int)
        ensures (x & IntBits::<BITS>::top_mask()) == x
    {
        let m = BITS % 64;
        let k = m as u64;

        assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && k as int == m as int && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 && (x & IntBits::<
            BITS
        >::top_mask()) == (x & (1u64 << k) - 1) by {};
        IntBits::<BITS>::mask_lt_pow2_eq(x, k);
    }

    pub(package) lemma mask_top_overflow(r_raw: &IntBits<BITS>, r: &IntBits<BITS>, carry: int, exact: int)
        requires BITS >= 1 && BITS <= isize::MAX as usize && exact >= 0 && carry >= 0
        requires r_raw.uval() + carry * base64(IntBits::<BITS>::nlimbs() as int) == exact
        requires r.valid() && forall j in 0..IntBits::<BITS>::nlimbs() {
            j + 1 == IntBits::<BITS>::nlimbs() || r.limbs[j] == r_raw.limbs[j]
        }
        requires r.limbs[IntBits::<BITS>::nlimbs() - 1] == (r_raw.limbs[IntBits::<BITS>::nlimbs() - 1] & IntBits::<BITS>::top_mask())
        ensures r.uval() == exact % pow_int(2, BITS as int)
        ensures (carry > 0 || (r_raw.limbs[IntBits::<BITS>::nlimbs() - 1] & ~IntBits::<BITS>::top_mask()) != 0) == exact >= pow_int(
            2,
            BITS as int,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        let ti = n - 1;
        let top_raw = r_raw.limbs[ti];
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        r.uval_bounds();
        if BITS % 64 == 0 {
            IntBits::<BITS>::top_mask_full(top_raw);
            assert pow_int(2, 0) == 1 && n == BITS / 64 && base64(n as int) == pow_int(2, BITS as int) by {};
            r.limbs_val_unchanged(r_raw, ti, ti);
            r.limbs_val_step(ti);
            r_raw.limbs_val_step(ti);
            assert r.uval() == r_raw.uval() && exact == carry * pow_int(2, BITS as int) + r.uval() by {};
            div_mod_unique(exact, pow_int(2, BITS as int), carry, r.uval());
            if carry > 0 {
                mul_le_nn(1, carry, pow_int(2, BITS as int), pow_int(2, BITS as int));
            }
        } else {
            let m = BITS % 64;
            let k = m as u64;
            IntBits::<BITS>::top_mask_split(top_raw, r.limbs[ti]);
            r.limbs_val_unchanged(r_raw, ti, ti);
            r.limbs_val_step(ti);
            r_raw.limbs_val_step(ti);
            r.limbs_val_bounds(ti);
            let top_r = r.limbs[ti] as int;
            let top_q = (top_raw >> k) as int;

            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && ti == BITS / 64 && ti as int + 1 == n as int && r_raw.uval() == r.limbs_val(
                ti,
            ) + top_raw as int * base64(ti as int) && base64(ti as int + 1) == base64(n as int) && base64(ti as int) * pow_int(
                2,
                m as int,
            ) == pow_int(2, BITS as int) by {};
            mul_eq_r(top_raw as int, top_r + top_q * pow_int(2, m as int), base64(ti as int));
            IntBits::<BITS>::mask_top_odd_alg(r.limbs_val(ti), top_r, top_q, carry, ti as int, m as int, exact);
        }
    }

    pub(package) lemma valid_after_mask_top(self: &IntBits<BITS>, top: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize
        requires self.limbs[IntBits::<BITS>::nlimbs() - 1] == (top & IntBits::<BITS>::top_mask())
        ensures self.valid()
    {
        if BITS % 64 != 0 {
            let m = BITS % 64;
            let k = m as u64;

            assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && (m + 63) / 64 == 1 && IntBits::<BITS>::nlimbs() - 1 == BITS / 64 && k as int == m as int && IntBits::<
                BITS
            >::top_mask() == (1u64 << k) - 1 && (top & IntBits::<BITS>::top_mask()) == (top & (1u64 << k) - 1) by {};
            mask_pow2_mod(top, k);
        }
    }

    pub(package) lemma mul_limb_add_step_int(
        r_lo: int,
        s: int,
        c_in: int,
        c_out: int,
        s_lo: int,
        a: int,
        m: int,
        c0: int,
        i: int,
    )
        requires 0 <= i && r_lo + c_in * base64(i) == s_lo * m + c0 && s + c_out * b64() == a * m + c_in
        ensures r_lo + s * base64(i) + c_out * base64(i + 1) == (s_lo + a * base64(i)) * m + c0
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(s + c_out * b64(), a * m + c_in, bi);
        assert (s + c_out * b64()) * bi == s * bi + c_out * b64() * bi && (a * m + c_in) * bi == a * m * bi + c_in * bi by {};
        mul_assoc(c_out, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), c_out);
        mul_assoc(a, m, bi);
        mul_assoc(a, bi, m);
        assert m * bi == bi * m by {};
        mul_eq_r(m * bi, bi * m, a);
        assert (s_lo + a * bi) * m == s_lo * m + a * bi * m by {};
    }

    pub(package) fn mul_limb_add(self: &IntBits<BITS>, m: u64, c: u64, overflow: *mut bool) IntBits<BITS>
        requires self.valid() && overflow != null
        ensures |r| r.valid() && r.uval() == (self.uval() * m as int + c as int) % pow_int(2, BITS as int)
        ensures |r| unsafe *overflow == self.uval() * m as int + c as int >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let len = self.len();
        let mut r = IntBits::<BITS>::zero();
        let mut carry = c;
        assert r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && base64(0) == 1 by {
            base64_small();
        };
        for i in 0..len
            invariant n == IntBits::<BITS>::nlimbs() && 0 <= i && i <= len && len <= n
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) + carry as int * base64(i as int) == self.limbs_val(i) * m as int + c as int
        {
            let mut hi: u64 = 0;
            let a = self.limbs[i];
            let lo = mul_wide(a, m, &mut hi);
            let s = lo.wrapping_add(carry);
            ghost let c_in = carry;
            IntBits::<BITS>::mul_add_limb(a, m, c_in, lo, hi, s);
            carry = hi + (s < lo) as u64;
            ghost let prev_r = r;
            r.limbs[i] = s;

            assert r.uval() == r.limbs_val(i + 1) && r.limbs_val(i + 1) + carry as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) * m as int + c as int by {
                prev_r.limbs_val_eq_uval_limb_zero(i);
                r.limbs_val_unchanged(&prev_r, i, i);
                r.limbs_val_update(&prev_r, i);
                r.limbs_val_step(i);
                self.limbs_val_step(i);
                assert (i + 1) as int == i as int + 1 by {};
                IntBits::<BITS>::mul_limb_add_step_int(
                    r.limbs_val(i),
                    s as int,
                    c_in as int,
                    carry as int,
                    self.limbs_val(i),
                    a as int,
                    m as int,
                    c as int,
                    i as int,
                );
                mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), m as int);
            };
        }
        self.limbs_val_tail_zero(len, n);
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, m as int);
        mul_eq_r(self.uval(), self.limbs_val(len), m as int);
        let mut over = false;
        ghost let hi_c: int = if len < n {
            0
        } else {
            carry as int
        };
        if len < n {
            ghost let prev_r = r;
            r.limbs[len] = carry;
            assert r.uval() == self.uval() * m as int + c as int by {
                prev_r.limbs_val_eq_uval_limb_zero(len);
                r.limbs_val_update(&prev_r, len);
            };
        } else {
            over = carry != 0;
        }
        ghost let r_raw = r;
        let top = r.limbs[n - 1];
        let mask = IntBits::<BITS>::top_mask();
        if (top & ~mask) != 0 {
            over = true;
        }
        r.set(n - 1, top);
        r.valid_after_mask_top(top);
        IntBits::<BITS>::mask_top_overflow(&r_raw, &r, hi_c, self.uval() * m as int + c as int);
        unsafe *overflow = over;
        return r;
    }

    pub(package) lemma mul_row_step_int(
        p_val: int,
        cur: int,
        s2: int,
        c_in: int,
        c_out: int,
        p0: int,
        a: int,
        b_lo: int,
        b: int,
        i: int,
        j: int,
    )
        requires 0 <= i && 0 <= j
        requires p_val + c_in * base64(i + j) == p0 + a * (b_lo * base64(i))
        requires s2 + c_out * b64() == a * b + cur + c_in
        ensures p_val + (s2 - cur) * base64(i + j) + c_out * base64(i + j + 1) == p0 + a * ((b_lo + b * base64(j)) * base64(
            i,
        ))
    {
        let bi = base64(i);
        let bj = base64(j);
        let bij = base64(i + j);
        base64_add(i, j);
        assert bij == bi * bj && base64(i + j + 1) == b64() * bij by {};
        mul_eq_r(s2 - cur + c_out * b64(), a * b + c_in, bij);
        assert (s2 - cur + c_out * b64()) * bij == (s2 - cur) * bij + c_out * b64() * bij && (a * b + c_in) * bij == a * b * bij + c_in * bij by {};
        mul_assoc(c_out, b64(), bij);
        mul_eq_r(b64() * bij, base64(i + j + 1), c_out);
        mul_eq_r(bij, bi * bj, a * b);
        mul_assoc(a, b, bi * bj);
        assert b * (bi * bj) == b * bj * bi by {
            mul_assoc(b, bi, bj);
            mul_assoc(b, bj, bi);
            assert bi * bj == bj * bi by {};
            mul_eq_r(bi * bj, bj * bi, b);
        };
        mul_eq_r(b * (bi * bj), b * bj * bi, a);
        assert (b_lo + b * bj) * bi == b_lo * bi + b * bj * bi by {};
        assert a * (b_lo * bi + b * bj * bi) == a * (b_lo * bi) + a * (b * bj * bi) by {};
    }

    pub(package) lemma mul_double_row_top_unchanged(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        idx: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && BITS * 2 % 64 != 0
        requires idx != BITS * 2 / 64
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == idx || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.limbs[BITS * 2 / 64] == prod_prev.limbs[BITS * 2 / 64]
    {
        let ti = BITS * 2 / 64;
        assert ti < IntBits::<{BITS * 2}>::nlimbs() && ti != idx by {};
    }

    pub(package) lemma mul_double_row_finish_hi(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        exact: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs()
        requires prod_prev.valid() && 0 <= exact && exact < pow_int(2, (BITS * 2) as int)
        requires i + nb >= IntBits::<{BITS * 2}>::nlimbs()
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == exact
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == exact
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let d = i + nb - n2;
        assert (i + nb) as int == n2 as int + d as int by {};
        nlimbs_split(BITS * 2);
        assert BITS * 2 % 64 != 0 ==> n2 == BITS * 2 / 64 + 1 by {};
        prod_prev.uval_bounds();
        assert forall k in 0..n2 { prod.limbs[k] == prod_prev.limbs[k] } by {};
        limbs_val_all_eq::<{BITS * 2}>(prod, prod_prev, n2);
        if BITS * 2 % 64 != 0 {
            IntBits::<BITS>::mul_double_row_top_unchanged(prod_prev, prod, i + nb);
        }
        assert prod.valid() && prod.uval() == prod_prev.uval() by {};
        pow2_le_base64_nlimbs(BITS * 2, n2);
        base64_add(n2 as int, d as int);
        base64_pos(n2 as int);
        base64_pos(d as int);
        base64_pos((i + nb) as int);
        mul_le_nn(base64(n2 as int), base64(n2 as int), 1, base64(d as int));
        if carry != 0u64 {
            mul_le_nn(1, carry as int, base64((i + nb) as int), base64((i + nb) as int));
        }
        assert carry == 0u64 && prod.uval() == exact by {};
    }

    pub(package) lemma mul_double_row_finish_in(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        exact: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs()
        requires prod_prev.valid() && 0 <= exact && exact < pow_int(2, (BITS * 2) as int)
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs()
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == exact
        requires prod_prev.limbs[i + nb] == 0
        requires prod.limbs[i + nb] == if i + nb + 1 == IntBits::<{BITS * 2}>::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == exact
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        nlimbs_split(BITS * 2);
        assert BITS * 2 % 64 != 0 ==> n2 == BITS * 2 / 64 + 1 by {};
        prod_prev.uval_bounds();
        if BITS * 2 % 64 != 0 {
            let ti = BITS * 2 / 64;
            assert ti == n2 - 1 && ti < n2 by {};
            if i + nb == ti {
                let m2 = BITS * 2 % 64;
                width_pow2_split((BITS * 2) as int);
                base64_pos((i + nb) as int);
                pow2_pos(m2 as int);

                assert 1 <= m2 && m2 < 64 && base64((i + nb) as int) * pow_int(2, m2 as int) == pow_int(
                    2,
                    (BITS * 2) as int,
                ) by {};
                if carry as int >= pow_int(2, m2 as int) {
                    mul_le_nn(base64((i + nb) as int), base64((i + nb) as int), pow_int(2, m2 as int), carry as int);
                    mul_comm(carry as int, base64((i + nb) as int));
                }
                assert carry as int < pow_int(2, m2 as int) by {};
                IntBits::<{BITS * 2}>::mask_top_eq_if_lt(carry);
            } else {
                IntBits::<BITS>::mul_double_row_top_unchanged(prod_prev, prod, i + nb);
            }
        }
        assert prod.limbs[i + nb] == carry && prod.valid() by {};
        prod.limbs_val_update(prod_prev, i + nb);
    }

    pub(package) lemma mul_double_row_finish(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        self_i: int,
        a: u64,
        other_u: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && prod_prev.valid() && 0 <= self_i && 0 <= other_u && other_u < pow_int(
            2,
            BITS as int,
        )
        requires self_i + a as int * base64(i as int) < pow_int(2, BITS as int)
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == (self_i + a as int * base64(i as int)) * other_u
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod_prev.limbs[i + nb] == 0
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == if i + nb + 1 == IntBits::<
            {BITS * 2}
        >::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == (self_i + a as int * base64(i as int)) * other_u
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let exact = (self_i + a as int * base64(i as int)) * other_u;
        pow2_add(BITS as int, BITS as int);
        pow2_pos(BITS as int);
        let pb = pow_int(2, BITS as int);
        base64_pos(i as int);
        mul_le_nn(0, a as int, 0, base64(i as int));
        mul_le_nn(0, self_i + a as int * base64(i as int), 0, other_u);
        mul_le_nn(self_i + a as int * base64(i as int), pb - 1, other_u, pb - 1);
        sq_pred_lt(pb);
        assert 0 <= exact && exact < pow_int(2, (BITS * 2) as int) by {};
        if i + nb >= n2 {
            IntBits::<BITS>::mul_double_row_finish_hi(prod_prev, prod, exact, carry, i, nb);
        } else {
            IntBits::<BITS>::mul_double_row_finish_in(prod_prev, prod, exact, carry, i, nb);
        }
    }

    pub(package) lemma mul_full_split_ok(
        prod: &IntBits<{BITS * 2}>,
        top: &IntBits<{BITS * 2}>,
        lo: &IntBits<BITS>,
        hi: &IntBits<BITS>,
        top_q: int,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && prod.valid() && top.valid() && lo.valid() && hi.valid()
        requires top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(2, BITS as int)
        requires BITS % 64 == 0 ==> lo.uval() == prod.limbs_val(IntBits::<BITS>::nlimbs())
        requires BITS % 64 != 0 ==> lo.limbs_val(IntBits::<BITS>::nlimbs() - 1) == prod.limbs_val(
            IntBits::<BITS>::nlimbs() - 1,
        ) && top_q >= 0 && prod.limbs[IntBits::<BITS>::nlimbs() - 1] as int == lo.limbs[IntBits::<BITS>::nlimbs() - 1] as int + top_q * pow_int(
            2,
            (BITS % 64) as int,
        )
        requires hi.uval() == top.limbs_val(IntBits::<BITS>::nlimbs())
        ensures lo.uval() + hi.uval() * pow_int(2, BITS as int) == prod.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let qn = BITS / 64;
        nlimbs_split(BITS);
        nlimbs_split(BITS * 2);
        assert (BITS % 64 == 0 ==> n == qn) && (BITS % 64 != 0 ==> n == qn + 1) && n <= n2 by {};
        let pb = pow_int(2, BITS as int);
        pow2_pos(BITS as int);
        prod.uval_bounds();
        lo.uval_bounds();
        for j in n..n2
            invariant n <= j && j <= n2 && top.limbs_val(j) == top.limbs_val(n)
        {
            top.limb_lt_from_uval(j, BITS);
            assert top.limbs[j] == 0 by {};
            top.limbs_val_step(j);
        }
        assert hi.uval() == top.uval() by {};
        width_pow2_split(BITS as int);
        if BITS % 64 == 0 {
            div64_mul_exact(BITS);
            base64_eq_pow2(qn as int);
            assert base64(n as int) == pb by {};
            prod.limbs_val_split(n);
            mul_eq_r(base64(n as int), pb, prod.limbs_val_hi(n));
            div_mod_unique(prod.uval(), pb, prod.limbs_val_hi(n), lo.uval());
        } else {
            let m = BITS % 64;
            let ti = n - 1;
            lo.valid_top();
            prod.limbs_val_split(n);
            prod.limbs_val_hi_nonneg(n);
            prod.limbs_val_step(ti);
            lo.limbs_val_step(ti);
            lo.limbs_val_bounds(ti);
            let top_r = lo.limbs[ti] as int;

            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && ti == BITS / 64 && ti as int + 1 == n as int && lo.uval() == lo.limbs_val(
                ti,
            ) + top_r * base64(ti as int) && prod.uval() == lo.limbs_val(ti) + prod.limbs[ti] as int * base64(ti as int) + prod.limbs_val_hi(
                n,
            ) * base64(ti as int + 1) && base64(ti as int) * pow_int(2, m as int) == pb by {};
            mul_eq_r(prod.limbs[ti] as int, top_r + top_q * pow_int(2, m as int), base64(ti as int));
            IntBits::<BITS>::mask_top_odd_alg(
                lo.limbs_val(ti),
                top_r,
                top_q,
                prod.limbs_val_hi(n),
                ti as int,
                m as int,
                prod.uval(),
            );
            assert prod.uval() % (base64(ti as int) * pow_int(2, m as int)) == prod.uval() % pb by {};
        }
        assert lo.uval() == prod.uval() % pb by {};
        mul_eq_r(hi.uval(), top.uval(), pb);
        div_mod_unique(prod.uval(), pb, prod.uval() / pb, prod.uval() % pb);
    }

    pub(package) lemma mul_full_step(
        prod: &IntBits<{BITS * 2}>,
        top: &IntBits<{BITS * 2}>,
        prev_lo: &IntBits<BITS>,
        lo: &IntBits<BITS>,
        prev_hi: &IntBits<BITS>,
        hi: &IntBits<BITS>,
        i: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && prod.valid() && top.valid() && prev_lo.valid() && lo.valid() && prev_hi.valid() && hi.valid()
        requires i < IntBits::<BITS>::nlimbs() && IntBits::<BITS>::nlimbs() <= IntBits::<{BITS * 2}>::nlimbs()
        requires top.uval() < pow_int(2, BITS as int)
        requires prev_lo.limbs_val(i) == prod.limbs_val(i) && prev_hi.limbs_val(i) == top.limbs_val(i)
        requires lo.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            prod.limbs[i] & IntBits::<BITS>::top_mask()
        } else {
            prod.limbs[i]
        }
        requires hi.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            top.limbs[i] & IntBits::<BITS>::top_mask()
        } else {
            top.limbs[i]
        }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || lo.limbs[j] == prev_lo.limbs[j] }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || hi.limbs[j] == prev_hi.limbs[j] }
        ensures i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 ==> lo.limbs_val(i + 1) == prod.limbs_val(i + 1)
        ensures i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> lo.limbs_val(IntBits::<BITS>::nlimbs() - 1) == prod.limbs_val(
            IntBits::<BITS>::nlimbs() - 1,
        ) && lo.limbs[IntBits::<BITS>::nlimbs() - 1] == (prod.limbs[IntBits::<BITS>::nlimbs() - 1] & IntBits::<BITS>::top_mask())
        ensures hi.limbs_val(i + 1) == top.limbs_val(i + 1)
    {
        let n = IntBits::<BITS>::nlimbs();
        lo.limbs_val_unchanged(prev_lo, i, i);
        if i + 1 < n || BITS % 64 == 0 {
            lo.limbs_val_step(i);
            prod.limbs_val_step(i);
        }
        hi.limbs_val_unchanged(prev_hi, i, i);
        if i + 1 == n && BITS % 64 != 0 {
            let m = BITS % 64;
            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && i == BITS / 64 by {};
            top.limb_lt_from_uval(i, BITS);
            IntBits::<BITS>::mask_top_eq_if_lt(top.limbs[i]);
        }
        hi.limbs_val_step(i);
        top.limbs_val_step(i);
    }

    pub(package) fn mul_full(self: &IntBits<BITS>, other: &IntBits<BITS>, hi_out: *mut IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && hi_out != null
        ensures |lo| lo.valid() && (unsafe *hi_out).valid()
        ensures |lo| lo.uval() + (unsafe *hi_out).uval() * pow_int(2, BITS as int) == self.uval() * other.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        let prod = self.mul_double(other);
        let mut lo = IntBits::<BITS>::zero();
        let mut hi = IntBits::<BITS>::zero();
        let top = prod.shr_logical(BITS);

        assert n <= IntBits::<{BITS * 2}>::nlimbs() && top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(
            2,
            BITS as int,
        ) by {
            nlimbs_split(BITS);
            nlimbs_split(BITS * 2);
            let pb = pow_int(2, BITS as int);
            pow2_pos(BITS as int);
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(self.uval(), pb - 1, other.uval(), pb - 1);
            assert prod.uval() == top.uval() * pb + prod.uval() % pb && prod.uval() % pb >= 0 by {};
            if top.uval() >= pb {
                mul_le_nn(pb, top.uval(), pb, pb);
            }
        };
        for i in 0..n
            invariant n == IntBits::<BITS>::nlimbs() && n <= IntBits::<{BITS * 2}>::nlimbs() && 0 <= i && i <= n && lo.valid() && hi.valid()
            invariant prod.valid() && top.valid() && prod.uval() == self.uval() * other.uval()
            invariant top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(2, BITS as int)
            invariant i < n || BITS % 64 == 0 ==> lo.limbs_val(i) == prod.limbs_val(i)
            invariant i == n && BITS % 64 != 0 ==> lo.limbs_val(n - 1) == prod.limbs_val(n - 1) && lo.limbs[n - 1] == (prod.limbs[n - 1] & IntBits::<
                BITS
            >::top_mask())
            invariant hi.limbs_val(i) == top.limbs_val(i)
        {
            ghost let prev_lo = lo;
            ghost let prev_hi = hi;
            lo.set(i, prod.get(i));
            hi.set(i, top.get(i));
            IntBits::<BITS>::mul_full_step(&prod, &top, &prev_lo, &lo, &prev_hi, &hi, i);
        }
        ghost let top_q: int = if BITS % 64 != 0 {
            let ti = n - 1;
            IntBits::<BITS>::top_mask_split(prod.limbs[ti], lo.limbs[ti]);
            (prod.limbs[ti] >> (BITS % 64) as u64) as int
        } else {
            0
        };
        IntBits::<BITS>::mul_full_split_ok(&prod, &top, &lo, &hi, top_q);
        unsafe *hi_out = hi;
        return lo;
    }

    pub(package) lemma mul_double_step_valid(
        prod: &IntBits<{BITS * 2}>,
        p0: int,
        self_i: int,
        a: u64,
        other_j1: int,
        other_u: int,
        self_i1: int,
        carry: u64,
        i: usize,
        j: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs() && i + j < IntBits::<
            {BITS * 2}
        >::nlimbs()
        requires 0 <= self_i && self_i + a as int * base64(i as int) == self_i1 && self_i1 < pow_int(2, BITS as int)
        requires 0 <= other_j1 && other_j1 <= other_u && other_u < pow_int(2, BITS as int)
        requires p0 == self_i * other_u
        requires prod.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other_j1 * base64(i as int))
        requires BITS * 2 % 64 != 0 ==> i + j == BITS * 2 / 64 || prod.limbs[BITS * 2 / 64] as int < pow_int(
            2,
            (BITS * 2 % 64) as int,
        )
        ensures prod.valid()
    {
        if BITS * 2 % 64 != 0 && i + j == BITS * 2 / 64 {
            let m2 = BITS * 2 % 64;
            let pb = pow_int(2, BITS as int);
            width_pow2_split((BITS * 2) as int);
            base64_pos(i as int);
            base64_pos((i + j) as int);
            base64_pos((i + j + 1) as int);
            pow2_pos(m2 as int);
            pow2_add(BITS as int, BITS as int);
            pow2_pos(BITS as int);
            mul_le_nn(0, other_j1, 0, base64(i as int));
            mul_le_nn(other_j1, other_u, base64(i as int), base64(i as int));
            mul_le_nn(a as int, a as int, other_j1 * base64(i as int), other_u * base64(i as int));
            mul_assoc(a as int, base64(i as int), other_u);
            mul_assoc(a as int, other_u, base64(i as int));
            mul_comm(other_u, base64(i as int));
            mul_eq_r(other_u * base64(i as int), base64(i as int) * other_u, a as int);
            assert (self_i + a as int * base64(i as int)) * other_u == p0 + a as int * base64(i as int) * other_u by {};
            mul_eq_r(self_i + a as int * base64(i as int), self_i1, other_u);
            mul_le_nn(0, a as int, 0, base64(i as int));
            mul_le_nn(self_i1, pb - 1, other_u, pb - 1);
            sq_pred_lt(pb);
            assert prod.uval() + carry as int * base64((i + j + 1) as int) < pow_int(2, (BITS * 2) as int) by {};
            prod.uval_ge_limb(i + j);
            mul_le_nn(0, carry as int, 0, base64((i + j + 1) as int));
            if prod.limbs[i + j] as int >= pow_int(2, m2 as int) {
                mul_le_nn(
                    base64((i + j) as int),
                    base64((i + j) as int),
                    pow_int(2, m2 as int),
                    prod.limbs[i + j] as int,
                );
                mul_comm(prod.limbs[i + j] as int, base64((i + j) as int));
            }
        }
    }

    pub(package) lemma mul_double_len_bound(self: &IntBits<BITS>, other: &IntBits<BITS>, na: usize, nb: usize)
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.limbs[na - 1] != 0 && other.limbs[nb - 1] != 0
        ensures na + nb - 1 <= IntBits::<{BITS * 2}>::nlimbs()
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        nlimbs_split(BITS);
        nlimbs_split(BITS * 2);
        self.uval_ge_limb(na - 1);
        other.uval_ge_limb(nb - 1);
        self.uval_bounds();
        other.uval_bounds();
        base64_pos((na - 1) as int);
        base64_pos((nb - 1) as int);
        base64_add((na - 1) as int, (nb - 1) as int);
        mul_le_nn(1, self.limbs[na - 1] as int, base64((na - 1) as int), base64((na - 1) as int));
        mul_le_nn(1, other.limbs[nb - 1] as int, base64((nb - 1) as int), base64((nb - 1) as int));
        mul_le_nn(base64((na - 1) as int), self.uval(), base64((nb - 1) as int), other.uval());
        pow2_add(BITS as int, BITS as int);
        pow2_pos(BITS as int);
        let pb = pow_int(2, BITS as int);
        mul_le_nn(self.uval(), pb - 1, other.uval(), pb - 1);
        assert (pb - 1) * (pb - 1) < pb * pb by {};
        pow2_le_base64_nlimbs(BITS * 2, n2);
        if na + nb - 1 > n2 {
            let d = na + nb - 2 - n2;
            base64_add(n2 as int, d as int);
            base64_pos(n2 as int);
            base64_pos(d as int);
            mul_le_nn(base64(n2 as int), base64(n2 as int), 1, base64(d as int));
        }
    }

    pub(package) lemma mul_double_carry_slot_zero(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod: &IntBits<{BITS * 2}>,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod.valid()
        requires i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && i + nb < IntBits::<{BITS * 2}>::nlimbs()
        requires other.uval() == other.limbs_val(nb) && prod.uval() == self.limbs_val(i) * other.uval()
        ensures prod.limbs[i + nb] == 0
    {
        self.limbs_val_bounds(i);
        other.limbs_val_bounds(nb);
        base64_pos(i as int);
        base64_pos(nb as int);
        base64_add(i as int, nb as int);
        mul_le_nn(self.limbs_val(i), base64(i as int) - 1, other.uval(), base64(nb as int) - 1);
        prod.uval_ge_limb(i + nb);
        base64_pos((i + nb) as int);
        if prod.limbs[i + nb] != 0 {
            mul_le_nn(1, prod.limbs[i + nb] as int, base64((i + nb) as int), base64((i + nb) as int));
        }
    }

    @always_inline
    pub(package) fn mul_double_row(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod: &mut IntBits<{BITS * 2}>,
        a: u64,
        i: usize,
        nb: usize,
    ) u64
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod.valid()
        requires i < IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs() && i + nb - 1 < IntBits::<
            {BITS * 2}
        >::nlimbs()
        requires a == self.limbs[i] && other.uval() == other.limbs_val(nb) && prod.uval() == self.limbs_val(i) * other.uval()
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == 0
        ensures |carry| prod.valid() && (i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == 0)
        ensures |carry| prod.uval() + carry as int * base64((i + nb) as int) == old(prod.uval()) + a as int * (other.limbs_val(
            nb,
        ) * base64(i as int))
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        ghost let p0 = prod.uval();
        let mut carry: u64 = 0;
        let mut j: usize = 0;
        while j < nb
            invariant 0 <= j && j <= nb && i + nb - 1 < n2
            invariant i + nb < n2 ==> prod.limbs[i + nb] == 0
            invariant prod.valid()
            invariant prod.uval() + carry as int * base64((i + j) as int) == p0 + a as int * (other.limbs_val(j) * base64(
                i as int,
            ))
            decreases nb - j
        {
            let mut h_raw: u64 = 0;
            let b = other.limbs[j];
            let l = mul_wide(a, b, &mut h_raw);
            let h0 = h_raw;
            let cur = prod.limbs[i + j];
            let s1 = cur.wrapping_add(l);
            ghost let c_in = carry;
            let s2 = s1.wrapping_add(carry);
            IntBits::<BITS>::mul_acc_limb(a, b, cur, c_in, l, h0, s1, s2);
            let h = h0 + (s1 < cur) as u64 + (s2 < s1) as u64;
            carry = h;
            ghost let prev_p = *prod;
            prod.set_limb_raw(i + j, s2);
            assert (i + j) as int == i as int + j as int && (i + j + 1) as int == i as int + j as int + 1 by {};

            assert prod.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other.limbs_val(j + 1) * base64(
                i as int,
            )) by {
                prod.limbs_val_update(&prev_p, i + j);
                other.limbs_val_step(j);
                mul_eq_r(carry as int, h0 as int + (s1 < cur) as int + (s2 < s1) as int, b64());
                mul_eq_r(base64((i + j) as int), base64(i as int + j as int), c_in as int);
                mul_eq_r(base64((i + j + 1) as int), base64(i as int + j as int + 1), carry as int);
                mul_eq_r(base64((i + j) as int), base64(i as int + j as int), s2 as int - cur as int);
                IntBits::<BITS>::mul_row_step_int(
                    prev_p.uval(),
                    cur as int,
                    s2 as int,
                    c_in as int,
                    carry as int,
                    p0,
                    a as int,
                    other.limbs_val(j),
                    b as int,
                    i as int,
                    j as int,
                );
                mul_eq_r(other.limbs_val(j + 1), other.limbs_val(j) + b as int * base64(j as int), base64(i as int));
                mul_eq_r(
                    other.limbs_val(j + 1) * base64(i as int),
                    (other.limbs_val(j) + b as int * base64(j as int)) * base64(i as int),
                    a as int,
                );
            };
            assert prod.valid() by {
                self.limbs_val_step(i);
                self.limbs_val_bounds(i);
                self.limbs_val_split(i + 1);
                self.limbs_val_hi_nonneg(i + 1);
                base64_pos((i + 1) as int);
                mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
                self.uval_bounds();
                other.uval_bounds();
                other.limbs_val_bounds(j + 1);
                other.limbs_val_split(j + 1);
                other.limbs_val_hi_nonneg(j + 1);
                base64_pos((j + 1) as int);
                mul_le_nn(0, other.limbs_val_hi(j + 1), 0, base64((j + 1) as int));
                IntBits::<BITS>::mul_double_step_valid(
                    prod,
                    p0,
                    self.limbs_val(i),
                    a,
                    other.limbs_val(j + 1),
                    other.uval(),
                    self.limbs_val(i + 1),
                    carry,
                    i,
                    j,
                );
            };
            j = j + 1;
        }
        assert j == nb && base64((i + j) as int) == base64((i + nb) as int) && other.limbs_val(j) == other.limbs_val(nb) by {};
        mul_eq_r(base64((i + j) as int), base64((i + nb) as int), carry as int);
        mul_eq_r(other.limbs_val(j), other.limbs_val(nb), base64(i as int));
        mul_eq_r(other.limbs_val(j) * base64(i as int), other.limbs_val(nb) * base64(i as int), a as int);
        return carry;
    }

    pub(package) lemma mul_double_row_after(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod_before: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        a: u64,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod_before.valid()
        requires i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && a == self.limbs[i] && other.uval() == other.limbs_val(
            nb,
        )
        requires prod_before.uval() + carry as int * base64((i + nb) as int) == self.limbs_val(i) * other.uval() + a as int * (other.limbs_val(
            nb,
        ) * base64(i as int))
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod_before.limbs[i + nb] == 0
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == if i + nb + 1 == IntBits::<
            {BITS * 2}
        >::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_before.limbs[k] }
        ensures prod.valid() && prod.uval() == self.limbs_val(i + 1) * other.uval()
    {
        mul_eq_r(other.limbs_val(nb), other.uval(), base64(i as int));
        mul_eq_r(other.limbs_val(nb) * base64(i as int), other.uval() * base64(i as int), a as int);
        mul_assoc(a as int, base64(i as int), other.uval());
        mul_assoc(a as int, other.uval(), base64(i as int));
        mul_comm(other.uval(), base64(i as int));
        mul_eq_r(other.uval() * base64(i as int), base64(i as int) * other.uval(), a as int);

        assert prod_before.uval() + carry as int * base64((i + nb) as int) == (self.limbs_val(i) + a as int * base64(
            i as int,
        )) * other.uval() by {};
        self.limbs_val_step(i);
        self.limbs_val_bounds(i);
        self.uval_bounds();
        other.uval_bounds();
        self.limbs_val_split(i + 1);
        self.limbs_val_hi_nonneg(i + 1);
        base64_pos((i + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
        mul_eq_r(a as int, self.limbs[i] as int, base64(i as int));
        IntBits::<BITS>::mul_double_row_finish(prod_before, prod, self.limbs_val(i), a, other.uval(), carry, i, nb);
        mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), other.uval());
    }

    @always_inline
    pub(package) fn mul_double_128(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<{BITS * 2}>
        requires BITS == 128 && self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        let mut prod = IntBits::<{BITS * 2}>::zero();
        let mut p0: u64 = 0;
        let mut p1: u64 = 0;
        let mut p2: u64 = 0;
        let mut p3: u64 = 0;
        unsafe sc_i128_mul(self.get(0), self.get(1), other.get(0), other.get(1), &mut p0, &mut p1, &mut p2, &mut p3);
        prod.set(0, p0);
        prod.set(1, p1);
        prod.set(2, p2);
        prod.set(3, p3);
        assert prod.uval() == self.uval() * other.uval() by {
            prod.limbs_val_4();
            self.limbs_val_2();
            other.limbs_val_2();
        };
        return prod;
    }

    @inline
    pub(package) fn mul_double_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, na: usize, nb: usize) IntBits<
        {BITS * 2}
    >
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires self.limbs[na - 1] != 0 && other.limbs[nb - 1] != 0
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        let mut prod = IntBits::<{BITS * 2}>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        self.mul_double_len_bound(other, na, nb);
        assert prod.uval() == self.limbs_val(0) * other.uval() by {};
        for i in 0..na
            invariant 0 <= i && i <= na && na <= n && nb <= n && n == IntBits::<BITS>::nlimbs() && n2 == IntBits::<
                {BITS * 2}
            >::nlimbs() && prod.valid()
            invariant prod.uval() == self.limbs_val(i) * other.uval()
        {
            let a = self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) && self.limbs_val(i + 1) * other.uval() == self.limbs_val(
                    i,
                ) * other.uval() by {
                    self.limbs_val_step(i);
                    mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i), other.uval());
                };
                continue;
            }
            if i + nb < n2 {
                self.mul_double_carry_slot_zero(other, &prod, i, nb);
            }
            let carry = self.mul_double_row(other, &mut prod, a, i, nb);
            ghost let prod_before = prod;
            prod.set(i + nb, carry);
            self.mul_double_row_after(other, &prod_before, &prod, a, carry, i, nb);
        }
        mul_eq_r(self.limbs_val(na), self.uval(), other.uval());
        return prod;
    }

    pub(package) fn mul_double(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<{BITS * 2}>
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.mul_double_128(other);
        }
        let n = IntBits::<BITS>::nlimbs();
        let na = self.len();
        let nb = other.len();
        self.limbs_val_tail_zero(na, n);
        other.limbs_val_tail_zero(nb, n);
        if na == 0 || nb == 0 {
            let prod = IntBits::<{BITS * 2}>::zero();
            assert prod.uval() == self.uval() * other.uval() by {};
            return prod;
        }
        return self.mul_double_loop(other, na, nb);
    }
}
