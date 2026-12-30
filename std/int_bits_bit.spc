// `IntBits` bitwise operations, shifts, and unsigned comparisons.
import std::spec::seq as *;

extend<const BITS: usize> IntBits<BITS> {
    pub(package) const fn bit_and(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] & other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] & other.limbs[j]) }
        {
            r.limbs[i] = self.limbs[i] & other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] & other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    pub(package) const fn bit_or(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] | other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] | other.limbs[j]) }
        {
            r.limbs[i] = self.limbs[i] | other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] | other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    pub(package) const fn bit_xor(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] ^ other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] ^ other.limbs[j]) }
        {
            r.limbs[i] = self.limbs[i] ^ other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] ^ other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    pub(package) const fn bit_not(self: &IntBits<BITS>) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid() && r.uval() + self.uval() == pow_int(2, BITS as int) - 1
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant r.valid() && (BITS % 64 == 0 || i < n)
            invariant r.limbs_val(i) + self.limbs_val(i) == base64(i as int) - 1
        {
            ghost let prev_r = r;
            let a = self.limbs[i];
            r.set(i, ~a);
            r.limbs_val_unchanged(&prev_r, i, i);
            r.limbs_val_step(i);
            self.limbs_val_step(i);
            if BITS % 64 != 0 && i + 1 == n {
                let k = (BITS % 64) as u64;
                assert i == BITS / 64 by {};
                width_pow2_split(BITS as int);
                self.valid_top();
                bit_ops_lt_pow2(a, 0, k);
                assert r.limbs[i] == (~a & (1u64 << k) - 1) by {};
                ghost let bi = base64(i as int);
                ghost let pk = pow_int(2, k as int);
                assert r.limbs[i] as int + a as int == pk - 1 by {};
                mul_eq_r(r.limbs[i] as int + a as int, pk - 1, bi);
                assert bi * pk == pow_int(2, BITS as int) by {};
                assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() by {};
                return r;
            } else {
                assert r.limbs[i] == ~a && r.limbs[i] as int + a as int == b64() - 1 by {};
                ghost let bi = base64(i as int);
                assert base64(i as int + 1) == b64() * bi by {};
                mul_eq_r(r.limbs[i] as int + a as int, b64() - 1, bi);
            }
        }
        assert BITS % 64 == 0 && n as int == BITS as int / 64 by {};
        width_pow2_split(BITS as int);
        assert base64(n as int) == pow_int(2, BITS as int) by {};
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) by {};
        return r;
    }

    pub(package) spec fn shl_carry(self: &IntBits<BITS>, i: usize, ls: usize, bs: usize) int {
        return if i > ls && i - ls - 1 < IntBits::<BITS>::nlimbs() && bs > 0 && bs < 64 {
            (self.limbs[i - ls - 1] >> (64 - bs) as u64) as int
        } else {
            0
        };
    }

    pub(package) lemma shl_limb_ident(a: u64, prev_hi: u64, s: u64)
        requires 1 <= s && s < 64 && prev_hi as int < pow_int(2, s as int)
        ensures (a << s | prev_hi) as int + (a >> 64 - s) as int * b64() == a as int * pow_int(2, s as int) + prev_hi as int
    {
        shl_u64_split(a, s);
        or_shl_add(a, s, prev_hi);
    }

    pub(package) lemma shl_step_int(
        r_lo: int,
        r_limb: int,
        next_c: int,
        s_lo: int,
        a: int,
        prev_c: int,
        i: int,
        ls: int,
        bs: int,
    )
        requires 0 <= ls && ls <= i && 0 <= bs && bs < 64
        requires r_lo + prev_c * base64(i) == s_lo * pow_int(2, ls * 64 + bs)
        requires r_limb + next_c * b64() == a * pow_int(2, bs) + prev_c
        ensures r_lo + r_limb * base64(i) + next_c * base64(i + 1) == (s_lo + a * base64(i - ls)) * pow_int(
            2,
            ls * 64 + bs,
        )
    {
        let src = i - ls;
        base64_add(ls, src);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        let bi = base64(i);
        let bsrc = base64(src);
        let bls = base64(ls);
        let ps = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        assert ls + src == i && bi == bls * bsrc && base64(i + 1) == b64() * bi && pa == bls * ps by {};
        mul_eq_r(r_limb + next_c * b64(), a * ps + prev_c, bi);
        assert (r_limb + next_c * b64()) * bi == r_limb * bi + next_c * b64() * bi by {};
        assert (a * ps + prev_c) * bi == a * ps * bi + prev_c * bi by {};
        assert next_c * b64() * bi == next_c * (b64() * bi) by {};
        mul_eq_r(b64() * bi, base64(i + 1), next_c);
        mul_eq_r(bi, bls * bsrc, a * ps);
        assert a * ps * (bls * bsrc) == a * bsrc * (bls * ps) by {};
        mul_eq_r(bls * ps, pa, a * bsrc);
        assert (s_lo + a * bsrc) * pa == s_lo * pa + a * bsrc * pa by {};
    }

    pub(package) lemma shl_step_bv(self: &IntBits<BITS>, r: &IntBits<BITS>, i: usize, ls: usize, bs: usize)
        requires self.valid() && ls <= i && i < IntBits::<BITS>::nlimbs() && bs < 64 && ls * 64 + bs < BITS
        requires r.limbs[i] == if bs != 0 && i > ls {
            self.limbs[i - ls] << bs as u64 | self.limbs[i - ls - 1] >> (64 - bs) as u64
        } else {
            self.limbs[i - ls] << bs as u64
        }
        ensures r.limbs[i] as int + self.shl_carry(i + 1, ls, bs) * b64() == self.limbs[i - ls] as int * pow_int(
            2,
            bs as int,
        ) + self.shl_carry(i, ls, bs)
    {
        let src = i - ls;
        let a = self.limbs[src];
        let prev_c = self.shl_carry(i, ls, bs);
        let next_c = self.shl_carry(i + 1, ls, bs);
        if bs == 0 {
            shl_zero(a);
            assert pow_int(2, 0) == 1 && r.limbs[i] == a && prev_c == 0 && next_c == 0 by {};
        } else {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s by {};
            let prev_u: u64 = if src > 0 {
                self.limbs[src - 1] >> 64 - s
            } else {
                0
            };
            if src > 0 {
                shl_u64_split(self.limbs[src - 1], s);
            } else {
                pow2_pos(s as int);
            }
            IntBits::<BITS>::shl_limb_ident(a, prev_u, s);
            assert prev_c == prev_u as int && next_c == (a >> 64 - s) as int by {};
            if src > 0 {
                assert r.limbs[i] == (a << s | prev_u) by {};
            } else {
                u64_bor_zero(a << s);
                assert r.limbs[i] == (a << s | prev_u) by {};
            }
        }
    }

    pub(package) lemma shl_step_full(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        prev_c: int,
        next_c: int,
    )
        requires self.valid() && ls <= i && i < IntBits::<BITS>::nlimbs() && bs < 64 && ls * 64 + bs < BITS
        requires r.limbs_val(i) + prev_c * base64(i as int) == self.limbs_val(i - ls) * pow_int(
            2,
            (ls * 64 + bs) as int,
        )
        requires r.limbs[i] as int + next_c * b64() == self.limbs[i - ls] as int * pow_int(2, bs as int) + prev_c
        ensures r.limbs_val(i + 1) + next_c * base64((i + 1) as int) == self.limbs_val(i + 1 - ls) * pow_int(
            2,
            (ls * 64 + bs) as int,
        )
    {
        let src = i - ls;
        let a = self.limbs[src];
        r.limbs_val_step(i);
        self.limbs_val_step(src);
        assert (i + 1) as int == i as int + 1 && src as int == i as int - ls as int && (ls * 64 + bs) as int == ls as int * 64 + bs as int by {};
        IntBits::<BITS>::shl_step_int(
            r.limbs_val(i),
            r.limbs[i] as int,
            next_c,
            self.limbs_val(src),
            a as int,
            prev_c,
            i as int,
            ls as int,
            bs as int,
        );
        assert r.limbs_val(i + 1) == r.limbs_val(i) + r.limbs[i] as int * base64(i as int) by {};
        assert self.limbs_val(i + 1 - ls) == self.limbs_val(src) + a as int * base64(src as int) by {};
        mul_eq_r(
            self.limbs_val(i + 1 - ls),
            self.limbs_val(src) + a as int * base64(src as int),
            pow_int(2, (ls * 64 + bs) as int),
        );
    }

    pub(package) spec fn limbs_val_hi_rec(self: &IntBits<BITS>, k: usize, m: usize) int
        decreases m
    {
        if m <= k || m > IntBits::<BITS>::nlimbs() {
            return 0;
        }
        return self.limbs_val_hi_rec(k, m - 1) + self.limbs[m - 1] as int * base64((m - 1 - k) as int);
    }

    pub(package) spec fn limbs_val_hi(self: &IntBits<BITS>, k: usize) int {
        return self.limbs_val_hi_rec(k, IntBits::<BITS>::nlimbs());
    }

    pub(package) lemma limbs_val_split(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.uval() == self.limbs_val(k) + self.limbs_val_hi(k) * base64(k as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut m = k;
        while m < n
            invariant k <= m && m <= n
            invariant self.limbs_val(m) == self.limbs_val(k) + self.limbs_val_hi_rec(k, m) * base64(k as int)
            decreases n - m
        {
            self.limbs_val_step(m);
            base64_add(k as int, (m - k) as int);
            let step = self.limbs[m] as int * base64((m - k) as int);
            assert self.limbs_val_hi_rec(k, m + 1) == self.limbs_val_hi_rec(k, m) + step by {};
            mul_eq_r(base64(k as int) * base64((m - k) as int), base64(m as int), self.limbs[m] as int);
            mul_assoc(self.limbs[m] as int, base64((m - k) as int), base64(k as int));
            assert base64((m - k) as int) * base64(k as int) == base64(k as int) * base64((m - k) as int) by {};
            mul_eq_r(base64((m - k) as int) * base64(k as int), base64(m as int), self.limbs[m] as int);

            assert (self.limbs_val_hi_rec(k, m) + step) * base64(k as int) == self.limbs_val_hi_rec(k, m) * base64(
                k as int,
            ) + step * base64(k as int) by {};
            m = m + 1;
        }
    }

    pub(package) lemma shl_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128
        requires r.limbs[0] == 0 && r.limbs[1] == self.limbs[0] << (amount % 64) as u64
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        r.uval_bounds();
        self.uval_bounds();
        base64_small();
        base64_eq_pow2(2);
        pow2_64();
        pow2_add(64, s as int);
        assert pow_int(2, BITS as int) == b128() by {};
        if s == 0 {
            assert lo << 0u64 == lo && pow_int(2, 0) == 1 && pow_int(2, amount as int) == b64() by {};
            assert r.uval() == lo as int * b64() && self.uval() == lo as int + hi as int * b64() by {};
            assert (lo as int + hi as int * b64()) * b64() == lo as int * b64() + hi as int * b128() by {};
            div_mod_unique(self.uval() * b64(), b128(), hi as int, r.uval());
        } else {
            shl_u64_split(lo, s);
            let ps = pow_int(2, s as int);
            let q = hi as int * ps + (lo >> 64 - s) as int;
            mul_eq_r(pow_int(2, 64), b64(), ps);
            assert pow_int(2, amount as int) == b64() * ps by {};
            mul_eq_r(pow_int(2, amount as int), b64() * ps, self.uval());
            assert self.uval() * (b64() * ps) == lo as int * ps * b64() + hi as int * ps * b128() by {};
            assert lo as int * ps * b64() == r.limbs[1] as int * b64() + (lo >> 64 - s) as int * b128() by {};
            assert self.uval() * pow_int(2, amount as int) == q * b128() + r.uval() by {};
            div_mod_unique(self.uval() * pow_int(2, amount as int), b128(), q, r.uval());
        }
    }

    pub(package) lemma shl_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && s < 64
        requires r.limbs[0] == self.limbs[0] << s
        requires r.limbs[1] == (self.limbs[1] << s | self.limbs[0] >> 1 >> (~(s as u32) & 63u32) as u64)
        ensures r.uval() == self.uval() * pow_int(2, s as int) % pow_int(2, BITS as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        r.limbs_val_2();
        self.limbs_val_2();
        r.uval_bounds();
        self.uval_bounds();
        base64_small();
        base64_eq_pow2(2);
        assert pow_int(2, BITS as int) == b128() by {};
        shr_wrap_not(lo, s);
        if s == 0 {
            shl_zero(lo);
            shl_zero(hi);
            u64_bor_zero(hi);
            assert pow_int(2, 0) == 1 && r.uval() == self.uval() by {};
            div_mod_unique(self.uval(), b128(), 0, r.uval());
        } else {
            shl_u64_split(lo, s);
            shl_u64_split(hi, s);
            or_shl_add(hi, s, lo >> 64 - s);
            let ps = pow_int(2, s as int);
            let q = (hi >> 64 - s) as int;
            mul_assoc(hi as int, b64(), ps);
            mul_assoc(hi as int, ps, b64());
            mul_eq_r(b64() * ps, ps * b64(), hi as int);
            mul_eq_r(hi as int * ps, (hi << s) as int + q * b64(), b64());
            assert hi as int * ps * b64() == (hi << s) as int * b64() + q * b128() by {};
            assert self.uval() * ps == q * b128() + r.uval() by {};
            div_mod_unique(self.uval() * ps, b128(), q, r.uval());
        }
    }

    pub(package) lemma shl_even_alg(r_val: int, s_lo: int, s_hi: int, carry_hi: int, n: int, ls: int, bs: int)
        requires 0 <= ls && ls < n && 0 <= bs && bs < 64
        requires r_val + carry_hi * base64(n) == s_lo * pow_int(2, ls * 64 + bs)
        ensures (s_lo + s_hi * base64(n - ls)) * pow_int(2, ls * 64 + bs) == (carry_hi + s_hi * pow_int(2, bs)) * base64(
            n,
        ) + r_val
    {
        let k_lo = n - ls;
        base64_eq_pow2(ls);
        base64_add(k_lo, ls);
        pow2_add(64 * ls, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let pbs = pow_int(2, bs);
        let pb = base64(n);
        let bk = base64(k_lo);
        let bls = base64(ls);
        assert pa == bls * pbs && bk * bls == pb by {};
        mul_eq_r(pa, bls * pbs, bk);
        mul_assoc(bk, bls, pbs);
        mul_eq_r(bk * bls, pb, pbs);
        assert bk * pa == pb * pbs by {};
        mul_eq_r(bk * pa, pb * pbs, s_hi);
        mul_assoc(s_hi, bk, pa);
        mul_assoc(s_hi, pbs, pb);
        assert pbs * pb == pb * pbs by {};
        mul_eq_r(pbs * pb, pb * pbs, s_hi);
        assert (s_lo + s_hi * bk) * pa == s_lo * pa + s_hi * bk * pa by {};
        assert (carry_hi + s_hi * pbs) * pb == carry_hi * pb + s_hi * pbs * pb by {};
    }

    pub(package) lemma shl_finish_even(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, ls: usize, bs: usize)
        requires self.valid() && r.valid() && BITS % 64 == 0 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires r.limbs_val(IntBits::<BITS>::nlimbs()) + self.shl_carry(IntBits::<BITS>::nlimbs(), ls, bs) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.limbs_val(IntBits::<BITS>::nlimbs() - ls) * pow_int(2, amount as int)
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let k_lo = n - ls;
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        pow2_pos(amount as int);
        r.uval_bounds();
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, pow_int(2, amount as int));
        self.limbs_val_split(k_lo);
        let bk = base64(k_lo as int);
        let s_hi = self.limbs_val_hi(k_lo);
        let carry_hi = self.shl_carry(n, ls, bs);

        assert pow_int(2, 0) == 1 && n == BITS / 64 && base64(n as int) == pow_int(2, BITS as int) && amount as int == ls as int * 64 + bs as int && r.uval() == r.limbs_val(
            n,
        ) by {};
        assert k_lo as int == n as int - ls as int by {};
        IntBits::<BITS>::shl_even_alg(r.uval(), self.limbs_val(k_lo), s_hi, carry_hi, n as int, ls as int, bs as int);
        let pa = pow_int(2, amount as int);
        let pb = pow_int(2, BITS as int);
        let q = carry_hi + s_hi * pow_int(2, bs as int);
        mul_eq_r(self.uval(), self.limbs_val(k_lo) + s_hi * bk, pa);
        mul_eq_r(base64(n as int), pb, q);
        assert self.uval() * pa == q * pb + r.uval() by {};
        div_mod_unique(self.uval() * pa, pb, q, r.uval());
    }

    pub(package) lemma shl_odd_scales(ti: int, ls: int, bs: int, k_top: int)
        requires 0 <= ls && ls <= ti && 0 <= bs && bs < 64 && 1 <= k_top && k_top < 64
        ensures base64(ti) == base64(ls) * base64(ti - ls)
        ensures pow_int(2, ls * 64 + bs) == base64(ls) * pow_int(2, bs)
        ensures b64() * base64(ti) == base64(ti) * pow_int(2, k_top) * pow_int(2, 64 - k_top)
        ensures base64(ti - ls + 1) * pow_int(2, ls * 64 + bs) == base64(ti) * pow_int(2, k_top) * (pow_int(
            2,
            64 - k_top,
        ) * pow_int(2, bs))
    {
        let src = ti - ls;
        let bi = base64(ti);
        let pk = pow_int(2, k_top);
        let pr = pow_int(2, 64 - k_top);
        let pb = bi * pk;
        let pbs = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let bsrc = base64(src);
        let bls = base64(ls);
        let bsrc1 = base64(src + 1);
        pow2_64();
        pow2_add(k_top, 64 - k_top);
        base64_add(ls, src);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        assert pk * pr == b64() && bi == bls * bsrc && pa == bls * pbs && bsrc1 == b64() * bsrc by {};
        mul_eq_r(b64(), pk * pr, bi);
        mul_assoc(bi, pk, pr);
        assert b64() * bi == pb * pr by {};
        mul_eq_r(pa, bls * pbs, bsrc1);
        mul_eq_r(bsrc1, b64() * bsrc, bls * pbs);
        mul_assoc(b64() * bsrc, bls, pbs);
        mul_assoc(b64(), bsrc, bls);
        assert bsrc * bls == bi by {};
        mul_eq_r(bsrc * bls, bi, b64());
        mul_eq_r(b64() * bsrc * bls, b64() * bi, pbs);
        mul_eq_r(b64() * bi, pb * pr, pbs);
        mul_assoc(pb, pr, pbs);
    }

    pub(package) lemma shl_odd_alg(
        r_lo: int,
        top_r: int,
        top_q: int,
        hi_drop: int,
        s_lo: int,
        a: int,
        prev_c: int,
        s_hi: int,
        ti: int,
        ls: int,
        bs: int,
        k_top: int,
    )
        requires 0 <= ls && ls <= ti && 0 <= bs && bs < 64 && 1 <= k_top && k_top < 64
        requires r_lo + prev_c * base64(ti) == s_lo * pow_int(2, ls * 64 + bs)
        requires top_r + top_q * pow_int(2, k_top) + hi_drop * b64() == a * pow_int(2, bs) + prev_c
        ensures (s_lo + a * base64(ti - ls) + s_hi * base64(ti - ls + 1)) * pow_int(2, ls * 64 + bs) == (top_q + hi_drop * pow_int(
            2,
            64 - k_top,
        ) + s_hi * (pow_int(2, 64 - k_top) * pow_int(2, bs))) * (base64(ti) * pow_int(2, k_top)) + (r_lo + top_r * base64(
            ti,
        ))
    {
        IntBits::<BITS>::shl_odd_scales(ti, ls, bs, k_top);
        let src = ti - ls;
        let bi = base64(ti);
        let pk = pow_int(2, k_top);
        let pr = pow_int(2, 64 - k_top);
        let pb = bi * pk;
        let pbs = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let bsrc = base64(src);
        let bls = base64(ls);
        let bsrc1 = base64(src + 1);
        assert a * pbs * bi == a * bsrc * pa by {
            mul_eq_r(bi, bls * bsrc, a * pbs);
            assert a * pbs * (bls * bsrc) == a * bsrc * (bls * pbs) by {};
            mul_eq_r(bls * pbs, pa, a * bsrc);
        };
        assert top_r * bi + top_q * pb + hi_drop * (pb * pr) == a * bsrc * pa + prev_c * bi by {
            let t1 = top_r + top_q * pk + hi_drop * b64();
            let t2 = a * pbs + prev_c;
            mul_eq_r(t1, t2, bi);
            assert t1 * bi == top_r * bi + top_q * pk * bi + hi_drop * b64() * bi by {};
            assert t2 * bi == a * pbs * bi + prev_c * bi by {};
            assert top_q * pk * bi == top_q * pb && hi_drop * b64() * bi == hi_drop * (b64() * bi) by {};
            mul_eq_r(b64() * bi, pb * pr, hi_drop);
        };
        let q = top_q + hi_drop * pr + s_hi * (pr * pbs);
        assert q * pb == top_q * pb + hi_drop * (pb * pr) + s_hi * (bsrc1 * pa) by {
            mul_eq_r(bsrc1 * pa, pb * (pr * pbs), s_hi);
            assert q * pb == top_q * pb + hi_drop * pr * pb + s_hi * (pr * pbs) * pb by {};
            assert hi_drop * pr * pb == hi_drop * (pb * pr) && s_hi * (pr * pbs) * pb == s_hi * (pb * (pr * pbs)) by {};
        };
        assert (s_lo + a * bsrc + s_hi * bsrc1) * pa == s_lo * pa + a * bsrc * pa + s_hi * (bsrc1 * pa) by {
            assert (s_lo + a * bsrc) * pa == s_lo * pa + a * bsrc * pa by {};
            assert (s_lo + a * bsrc + s_hi * bsrc1) * pa == (s_lo + a * bsrc) * pa + s_hi * bsrc1 * pa by {};
            assert s_hi * bsrc1 * pa == s_hi * (bsrc1 * pa) by {};
        };
    }

    pub(package) lemma shl_odd_top_bv(
        a: u64,
        prev_limb: u64,
        has_prev: bool,
        k_top: u64,
        bs: usize,
        v_unmasked: u64,
        top_r: u64,
    )
        requires 1 <= k_top && k_top < 64 && bs < 64
        requires v_unmasked == if bs != 0 && has_prev {
            a << bs as u64 | prev_limb >> (64 - bs) as u64
        } else {
            a << bs as u64
        }
        requires top_r == (v_unmasked & (1u64 << k_top) - 1)
        ensures top_r as int + (v_unmasked >> k_top) as int * pow_int(2, k_top as int) + if bs != 0 {
            (a >> (64 - bs) as u64) as int
        } else {
            0
        } * b64() == a as int * pow_int(2, bs as int) + if bs != 0 && has_prev {
            (prev_limb >> (64 - bs) as u64) as int
        } else {
            0
        }
    {
        mask_pow2_mod(v_unmasked, k_top);
        if bs != 0 {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s by {};
            let prev_u: u64 = if has_prev {
                prev_limb >> 64 - s
            } else {
                0
            };
            if has_prev {
                shl_u64_split(prev_limb, s);
            } else {
                pow2_pos(s as int);
            }
            IntBits::<BITS>::shl_limb_ident(a, prev_u, s);
            if has_prev {
                assert v_unmasked == (a << s | prev_u) by {};
            } else {
                assert (a << s | 0u64) == a << s && v_unmasked == (a << s | prev_u) by {};
            }
        } else {
            assert a << 0u64 == a && pow_int(2, 0) == 1 && v_unmasked == a by {};
        }
    }

    pub(package) lemma shl_finish_odd(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        amount: usize,
        ls: usize,
        bs: usize,
        prev_c: int,
        top_q: int,
        hi_drop: int,
    )
        requires self.valid() && r.valid() && BITS % 64 != 0 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + prev_c * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(
            IntBits::<BITS>::nlimbs() - 1 - ls,
        ) * pow_int(2, amount as int)
        requires r.limbs[IntBits::<BITS>::nlimbs() - 1] as int + top_q * pow_int(2, (BITS % 64) as int) + hi_drop * b64() == self.limbs[IntBits::<
            BITS
        >::nlimbs() - 1 - ls] as int * pow_int(2, bs as int) + prev_c
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        let n = IntBits::<BITS>::nlimbs();
        let ti = n - 1;
        let src = ti - ls;
        let k_top = (BITS % 64) as u64;
        let a = self.limbs[src];
        let top_r = r.limbs[ti] as int;
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        pow2_pos(amount as int);
        r.uval_bounds();
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, pow_int(2, amount as int));
        r.limbs_val_step(ti);
        self.limbs_val_step(src);
        self.limbs_val_split(src + 1);
        let s_hi = self.limbs_val_hi(src + 1);
        assert n == BITS / 64 + 1 && ti == BITS / 64 by {};
        assert amount as int == ls as int * 64 + bs as int && ti as int == BITS as int / 64 && k_top as int == BITS as int % 64 by {};
        assert base64(ti as int) * pow_int(2, k_top as int) == pow_int(2, BITS as int) by {};
        assert (src + 1) as int == ti as int - ls as int + 1 && src as int == ti as int - ls as int by {};
        IntBits::<BITS>::shl_odd_alg(
            r.limbs_val(ti),
            top_r,
            top_q,
            hi_drop,
            self.limbs_val(src),
            a as int,
            prev_c,
            s_hi,
            ti as int,
            ls as int,
            bs as int,
            k_top as int,
        );
        let q = top_q + hi_drop * pow_int(2, 64 - k_top as int) + s_hi * (pow_int(2, 64 - k_top as int) * pow_int(
            2,
            bs as int,
        ));
        assert r.uval() == r.limbs_val(ti) + top_r * base64(ti as int) by {};
        assert self.limbs_val(src + 1) == self.limbs_val(src) + a as int * base64(src as int) by {};
        assert self.uval() == self.limbs_val(src) + a as int * base64(src as int) + s_hi * base64((src + 1) as int) by {};

        assert base64(src as int) == base64(ti as int - ls as int) && base64((src + 1) as int) == base64(
            ti as int - ls as int + 1,
        ) by {};
        assert pow_int(2, amount as int) == pow_int(2, ls as int * 64 + bs as int) by {};
        mul_eq_r(
            self.uval(),
            self.limbs_val(src) + a as int * base64(ti as int - ls as int) + s_hi * base64(ti as int - ls as int + 1),
            pow_int(2, amount as int),
        );
        mul_eq_r(base64(ti as int) * pow_int(2, k_top as int), pow_int(2, BITS as int), q);
        assert self.uval() * pow_int(2, amount as int) == q * pow_int(2, BITS as int) + r.uval() by {};
        div_mod_unique(self.uval() * pow_int(2, amount as int), pow_int(2, BITS as int), q, r.uval());
    }

    pub(package) lemma shl_finish_any(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        amount: usize,
        limb_shift: usize,
        bit_shift: usize,
    )
        requires self.valid() && r.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64
        requires BITS % 64 == 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs()) + self.shl_carry(
            IntBits::<BITS>::nlimbs(),
            limb_shift,
            bit_shift,
        ) * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - limb_shift) * pow_int(
            2,
            amount as int,
        )
        requires BITS % 64 != 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + self.shl_carry(
            IntBits::<BITS>::nlimbs() - 1,
            limb_shift,
            bit_shift,
        ) * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - 1 - limb_shift) * pow_int(
            2,
            amount as int,
        )
        requires BITS % 64 != 0 ==> r.limbs[IntBits::<BITS>::nlimbs() - 1] == (if bit_shift != 0 && IntBits::<BITS>::nlimbs() - 1 > limb_shift {
            self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift] << bit_shift as u64 | self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift - 1] >> (64 - bit_shift) as u64
        } else {
            self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift] << bit_shift as u64
        } & IntBits::<BITS>::top_mask())
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        if BITS % 64 == 0 {
            self.shl_finish_even(r, amount, limb_shift, bit_shift);
        } else {
            let ti = IntBits::<BITS>::nlimbs() - 1;
            let src = ti - limb_shift;
            let k_top = (BITS % 64) as u64;
            let a = self.limbs[src];
            let prev_limb = if src > 0 {
                self.limbs[src - 1]
            } else {
                0u64
            };
            let v_unmasked = if bit_shift != 0 && src > 0 {
                a << bit_shift as u64 | prev_limb >> (64 - bit_shift) as u64
            } else {
                a << bit_shift as u64
            };
            assert IntBits::<BITS>::top_mask() == (1u64 << k_top) - 1 by {};
            IntBits::<BITS>::shl_odd_top_bv(a, prev_limb, src > 0, k_top, bit_shift, v_unmasked, r.limbs[ti]);
            let top_q = (v_unmasked >> k_top) as int;
            let hi_drop: int = if bit_shift != 0 {
                (a >> (64 - bit_shift) as u64) as int
            } else {
                0
            };

            assert self.shl_carry(ti, limb_shift, bit_shift) == if bit_shift != 0 && src > 0 {
                (prev_limb >> (64 - bit_shift) as u64) as int
            } else {
                0
            } by {};
            self.shl_finish_odd(
                r,
                amount,
                limb_shift,
                bit_shift,
                self.shl_carry(ti, limb_shift, bit_shift),
                top_q,
                hi_drop,
            );
        }
    }

    pub(package) lemma shl_loop_step(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        limb_shift: usize,
        bit_shift: usize,
        amount: usize,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && r.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64
        requires limb_shift <= i && i < IntBits::<BITS>::nlimbs()
        requires prev_r.limbs_val(i) + self.shl_carry(i, limb_shift, bit_shift) * base64(i as int) == self.limbs_val(
            i - limb_shift,
        ) * pow_int(2, amount as int)
        requires v == if bit_shift != 0 && i > limb_shift {
            self.limbs[i - limb_shift] << bit_shift as u64 | self.limbs[i - limb_shift - 1] >> (64 - bit_shift) as u64
        } else {
            self.limbs[i - limb_shift] << bit_shift as u64
        }
        requires r.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 ==> r.limbs_val(i + 1) + self.shl_carry(
            i + 1,
            limb_shift,
            bit_shift,
        ) * base64((i + 1) as int) == self.limbs_val(i + 1 - limb_shift) * pow_int(2, amount as int)
        ensures i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + self.shl_carry(
            IntBits::<BITS>::nlimbs() - 1,
            limb_shift,
            bit_shift,
        ) * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - 1 - limb_shift) * pow_int(
            2,
            amount as int,
        )
    {
        r.limbs_val_unchanged(prev_r, i, i);
        if i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 {
            assert amount == limb_shift * 64 + bit_shift && amount as int == (limb_shift * 64 + bit_shift) as int by {};
            self.shl_step_bv(r, i, limb_shift, bit_shift);
            self.shl_step_full(
                r,
                i,
                limb_shift,
                bit_shift,
                self.shl_carry(i, limb_shift, bit_shift),
                self.shl_carry(i + 1, limb_shift, bit_shift),
            );
        }
    }

    @inline
    pub(package) const fn shl_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            r.limbs_val_2();
            assert r.limbs[0] == 0 && unsafe r.limbs[1] == 0 && r.uval() == 0 by {};
            return r;
        }
        let i1: usize = 1;
        let lo = self.limbs[0];
        let s = (amount % 64) as u64;
        if amount >= 64 {
            r.limbs[0] = 0u64;
            r.limbs[i1] = lo << s;
            self.shl_128_hi_ok(&r, amount);
            return r;
        }
        r.limbs[0] = lo << s;
        r.limbs[i1] = self.limbs[i1] << s | (lo >> 1).wrapping_shr(~(s as u32));
        self.shl_128_lo_ok(&r, s);
        return r;
    }

    @inline
    pub(package) const fn shl_whole(self: &IntBits<BITS>, amount: usize, limb_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && amount % 64 == 0
        ensures |r| r.valid() && r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        assert n == IntBits::<BITS>::nlimbs() && r.limbs_val(limb_shift) == 0 && self.limbs_val(0) == 0 by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            r.limbs_val_zero_range(limb_shift);
        };
        for i in limb_shift..n
            invariant n == IntBits::<BITS>::nlimbs() && limb_shift <= i && i <= n && r.valid()
            invariant i < n || BITS % 64 == 0 ==> r.limbs_val(i) == self.limbs_val(i - limb_shift) * pow_int(
                2,
                amount as int,
            )
            invariant i == n && BITS % 64 != 0 ==> r.limbs_val(n - 1) == self.limbs_val(n - 1 - limb_shift) * pow_int(
                2,
                amount as int,
            )
            invariant i == n && BITS % 64 != 0 ==> r.limbs[n - 1] == (self.limbs[n - 1 - limb_shift] & IntBits::<BITS>::top_mask())
        {
            let src = i - limb_shift;
            let v = self.limbs[src];
            ghost let prev_r = r;
            r.set(i, v);

            assert i + 1 < n || BITS % 64 == 0 ==> r.limbs_val(i + 1) == self.limbs_val(i + 1 - limb_shift) * pow_int(
                2,
                amount as int,
            ) by {
                r.limbs_val_unchanged(&prev_r, i, i);
                if i + 1 < n || BITS % 64 == 0 {
                    r.limbs_val_step(i);
                    self.limbs_val_step(src);
                    base64_add(src as int, limb_shift as int);
                    base64_eq_pow2(limb_shift as int);
                    mul_eq_r(
                        self.limbs_val(src + 1),
                        self.limbs_val(src) + v as int * base64(src as int),
                        pow_int(2, amount as int),
                    );
                    mul_assoc(v as int, base64(src as int), base64(limb_shift as int));
                    mul_eq_r(pow_int(2, amount as int), base64(limb_shift as int), v as int * base64(src as int));
                    mul_eq_r(base64(i as int), base64(src as int) * base64(limb_shift as int), v as int);
                }
            };
        }
        assert self.shl_carry(n, limb_shift, 0) == 0 && self.shl_carry(n - 1, limb_shift, 0) == 0 by {};
        if BITS % 64 != 0 {
            shl_zero(self.limbs[n - 1 - limb_shift]);
        }
        self.shl_finish_any(&r, amount, limb_shift, 0);
        return r;
    }

    @inline
    pub(package) const fn shl_bits(self: &IntBits<BITS>, amount: usize, limb_shift: usize, bit_shift: usize) IntBits<
        BITS
    >
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64 && 1 <= bit_shift && bit_shift < 64
        ensures |r| r.valid() && r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        assert n == IntBits::<BITS>::nlimbs() && r.limbs_val(limb_shift) == 0 && self.limbs_val(0) == 0 && amount == limb_shift * 64 + bit_shift by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            r.limbs_val_zero_range(limb_shift);
        };
        for i in limb_shift..n
            invariant n == IntBits::<BITS>::nlimbs() && limb_shift <= i && i <= n && r.valid()
            invariant i < n || BITS % 64 == 0 ==> r.limbs_val(i) + self.shl_carry(i, limb_shift, bit_shift) * base64(
                i as int,
            ) == self.limbs_val(i - limb_shift) * pow_int(2, amount as int)
            invariant i == n && BITS % 64 != 0 ==> r.limbs_val(n - 1) + self.shl_carry(n - 1, limb_shift, bit_shift) * base64(
                (n - 1) as int,
            ) == self.limbs_val(n - 1 - limb_shift) * pow_int(2, amount as int)
            invariant i == n && BITS % 64 != 0 ==> r.limbs[n - 1] == (if n - 1 > limb_shift {
                self.limbs[n - 1 - limb_shift] << bit_shift as u64 | self.limbs[n - 1 - limb_shift - 1] >> (64 - bit_shift) as u64
            } else {
                self.limbs[n - 1 - limb_shift] << bit_shift as u64
            } & IntBits::<BITS>::top_mask())
        {
            let src = i - limb_shift;
            let mut v = self.limbs[src] << bit_shift as u64;
            if src > 0 {
                v = v | self.limbs[src - 1] >> (64 - bit_shift) as u64;
            }
            ghost let prev_r = r;
            r.set(i, v);
            self.shl_loop_step(&r, &prev_r, i, limb_shift, bit_shift, amount, v);
        }
        self.shl_finish_any(&r, amount, limb_shift, bit_shift);
        return r;
    }

    pub(package) const fn shl(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        if BITS == 128 {
            return self.shl_128(amount);
        }
        if amount >= BITS {
            return IntBits::<BITS>::zero();
        }
        let limb_shift = amount / 64;
        let bit_shift = amount % 64;
        if bit_shift == 0 {
            return self.shl_whole(amount, limb_shift);
        }
        return self.shl_bits(amount, limb_shift, bit_shift);
    }

    pub(package) spec fn shr_low(self: &IntBits<BITS>, j: usize, bs: usize) int {
        return if j < IntBits::<BITS>::nlimbs() && bs > 0 && bs < 64 {
            (self.limbs[j] & (1u64 << bs as u64) - 1) as int
        } else {
            0
        };
    }

    pub(package) lemma shr_limb_ident_hi(a: u64, next: u64, s: u64, hi: u64, ri: u64, mask: u64, r_next: u64)
        requires 1 <= s && s < 64 && mask == (1u64 << s) - 1
        requires (hi == next << 64 - s || next == 0u64 && hi == 0u64) && ri == (a >> s | hi)
        requires r_next == (next & mask) || next == 0u64 && r_next == 0u64
        ensures ri as int * pow_int(2, s as int) + (a & mask) as int == a as int + r_next as int * b64()
    {
        if next == 0u64 {
            zero_shl(64 - s);
            zero_band(mask);
        }
        IntBits::<BITS>::shr_limb_ident(a, next, s);
    }

    pub(package) lemma shr_limb_ident(a: u64, next: u64, s: u64)
        requires 1 <= s && s < 64
        ensures (a >> s | next << 64 - s) as int * pow_int(2, s as int) + (a & (1u64 << s) - 1) as int == a as int + (next & (1u64 << s) - 1) as int * b64()
    {
        let mask = (1u64 << s) - 1;
        let lo_a = a & mask;
        let lo_n = next & mask;
        let hi_a = a >> s;
        let hi_n = next >> s;
        let ps = pow_int(2, s as int);
        let pr = pow_int(2, (64 - s) as int);
        mask_pow2_mod(a, s);
        mask_pow2_mod(next, s);
        shl_u64_split(next, 64 - s);
        pow2_64();
        pow2_add(s as int, (64 - s) as int);
        assert ps * pr == b64() && a as int == lo_a as int + hi_a as int * ps && next as int == lo_n as int + hi_n as int * ps by {};
        assert (next << 64 - s) as int == lo_n as int * pr by {
            mul_eq_r(next as int, lo_n as int + hi_n as int * ps, pr);
            assert (lo_n as int + hi_n as int * ps) * pr == lo_n as int * pr + hi_n as int * ps * pr by {};
            mul_assoc(hi_n as int, ps, pr);
            mul_eq_r(ps * pr, b64(), hi_n as int);
        };
        assert hi_a as int < pr by {
            if hi_a as int >= pr {
                mul_le_nn(pr, hi_a as int, ps, ps);
                assert a as int >= b64() by {};
            }
        };
        or_shl_add(next, 64 - s, hi_a);
        assert (a >> s | next << 64 - s) == (next << 64 - s | hi_a) by {};
        assert (a >> s | next << 64 - s) as int == lo_n as int * pr + hi_a as int by {};
        mul_eq_r((a >> s | next << 64 - s) as int, lo_n as int * pr + hi_a as int, ps);
        assert (lo_n as int * pr + hi_a as int) * ps == lo_n as int * pr * ps + hi_a as int * ps by {};
        mul_assoc(lo_n as int, pr, ps);
        assert pr * ps == b64() by {};
        mul_eq_r(pr * ps, b64(), lo_n as int);
    }

    pub(package) lemma shr_step_int(
        r_lo: int,
        r_limb: int,
        rem_lo: int,
        s_lo: int,
        a: int,
        lo_a: int,
        lo_next: int,
        i: int,
        ls: int,
        bs: int,
    )
        requires 0 <= i && 0 <= ls && 0 <= bs && bs < 64
        requires r_lo * pow_int(2, ls * 64 + bs) + rem_lo == s_lo + lo_a * base64(i + ls)
        requires r_limb * pow_int(2, bs) + lo_a == a + lo_next * b64()
        ensures (r_lo + r_limb * base64(i)) * pow_int(2, ls * 64 + bs) + rem_lo == s_lo + a * base64(i + ls) + lo_next * base64(
            i + ls + 1,
        )
    {
        let src = i + ls;
        base64_add(i, ls);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        let bi = base64(i);
        let bls = base64(ls);
        let bsrc = base64(src);
        let ps = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        assert bsrc == bi * bls && base64(src + 1) == b64() * bsrc && pa == bls * ps by {};
        mul_eq_r(r_limb * ps + lo_a, a + lo_next * b64(), bsrc);
        assert (r_limb * ps + lo_a) * bsrc == r_limb * ps * bsrc + lo_a * bsrc by {};
        assert (a + lo_next * b64()) * bsrc == a * bsrc + lo_next * b64() * bsrc by {};
        mul_assoc(lo_next, b64(), bsrc);
        mul_eq_r(b64() * bsrc, base64(src + 1), lo_next);
        mul_eq_r(bsrc, bi * bls, r_limb * ps);
        mul_assoc(r_limb, ps, bi * bls);
        assert r_limb * ps * (bi * bls) == r_limb * bi * (bls * ps) by {
            mul_swap2(r_limb, ps, bi, bls);
            assert ps * bls == bls * ps by {};
            mul_eq_r(ps * bls, bls * ps, r_limb * bi);
        };
        mul_eq_r(bls * ps, pa, r_limb * bi);
        assert (r_lo + r_limb * bi) * pa == r_lo * pa + r_limb * bi * pa by {};
    }

    pub(package) lemma shr_step_bv(a: u64, next_limb: u64, has_next: bool, bs: usize, v: u64)
        requires bs < 64
        requires v == if bs != 0 && has_next {
            a >> bs as u64 | next_limb << (64 - bs) as u64
        } else {
            a >> bs as u64
        }
        ensures bs == 0 ==> v as int * pow_int(2, bs as int) == a as int
        ensures bs != 0 && has_next ==> v as int * pow_int(2, bs as int) + (a & (1u64 << bs as u64) - 1) as int == a as int + (next_limb & (1u64 << bs as u64) - 1) as int * b64()
        ensures bs != 0 && !has_next ==> v as int * pow_int(2, bs as int) + (a & (1u64 << bs as u64) - 1) as int == a as int
    {
        if bs == 0 {
            assert a >> 0u64 == a && pow_int(2, 0) == 1 && v == a by {};
        } else {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s && s as int == bs as int by {};
            let nxt: u64 = if has_next {
                next_limb
            } else {
                0u64
            };
            IntBits::<BITS>::shr_limb_ident(a, nxt, s);
            if has_next {
                assert v == (a >> s | nxt << 64 - s) by {};
            } else {
                assert 0u64 << 64 - s == 0u64 && (a >> s | 0u64) == a >> s && (0u64 & (1u64 << s) - 1) == 0u64 && v == (a >> s | nxt << 64 - s) by {};
            }
        }
    }

    pub(package) lemma shr_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128
        requires r.limbs[0] == self.limbs[1] >> (amount % 64) as u64 && r.limbs[1] == 0
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        self.uval_bounds();
        base64_small();
        pow2_64();
        pow2_add(64, s as int);
        if s == 0 {
            assert hi >> 0u64 == hi && pow_int(2, 0) == 1 && pow_int(2, amount as int) == b64() by {};
            assert self.uval() == r.uval() * b64() + lo as int by {};
            div_mod_unique(self.uval(), b64(), r.uval(), lo as int);
        } else {
            let ps = pow_int(2, s as int);
            mask_pow2_mod(hi, s);
            let hlo = (hi & (1u64 << s) - 1) as int;
            let rem = lo as int + hlo * b64();
            let pa = pow_int(2, amount as int);
            assert amount as int == 64 + s as int && r.uval() == (hi >> s) as int && self.uval() == lo as int + hi as int * b64() by {};
            mul_eq_r(pow_int(2, 64), b64(), ps);
            mul_eq_r(r.uval(), (hi >> s) as int, ps);
            assert pa == b64() * ps && hi as int == hlo + r.uval() * ps by {};
            mul_eq_r(hi as int, hlo + r.uval() * ps, b64());
            assert (hlo + r.uval() * ps) * b64() == hlo * b64() + r.uval() * ps * b64() by {};
            mul_assoc(r.uval(), ps, b64());
            assert ps * b64() == pa by {};
            mul_eq_r(ps * b64(), pa, r.uval());
            assert self.uval() == r.uval() * pa + rem by {};
            assert hlo <= ps - 1 && lo as int < b64() by {};
            mul_le_nn(hlo, ps - 1, b64(), b64());
            assert (ps - 1) * b64() == ps * b64() - b64() && ps * b64() == pa && 0 <= rem && rem < pa by {};
            div_mod_unique(self.uval(), pa, r.uval(), rem);
        }
    }

    pub(package) lemma shr_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && amount < 64
        requires r.limbs[0] == (self.limbs[0] >> (amount % 64) as u64 | self.limbs[1] << 1 << (~((amount % 64) as u32) & 63u32) as u64)
        requires r.limbs[1] == self.limbs[1] >> (amount % 64) as u64
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        self.uval_bounds();
        base64_small();
        shl_wrap_not(hi, s);
        if s == 0 {
            shr_zero(lo);
            shr_zero(hi);
            u64_bor_zero(lo);
            assert pow_int(2, 0) == 1 && pow_int(2, amount as int) == 1 by {};
            assert r.uval() == self.uval() by {};
            div_mod_unique(self.uval(), 1, r.uval(), 0);
        } else {
            let ps = pow_int(2, s as int);
            let rem = (lo & (1u64 << s) - 1) as int;
            let hlo = (hi & (1u64 << s) - 1) as int;
            mask_pow2_mod(lo, s);
            mask_pow2_mod(hi, s);
            IntBits::<BITS>::shr_limb_ident(lo, hi, s);
            assert pow_int(2, amount as int) == ps by {};
            assert r.limbs[0] as int * ps + rem == lo as int + hlo * b64() by {};
            assert hi as int == hlo + r.limbs[1] as int * ps by {};
            mul_eq_r(hi as int, hlo + r.limbs[1] as int * ps, b64());
            assert (hlo + r.limbs[1] as int * ps) * b64() == hlo * b64() + r.limbs[1] as int * ps * b64() by {};
            mul_assoc(r.limbs[1] as int, ps, b64());
            mul_assoc(r.limbs[1] as int, b64(), ps);
            assert ps * b64() == b64() * ps by {};
            mul_eq_r(ps * b64(), b64() * ps, r.limbs[1] as int);
            assert r.uval() * ps == r.limbs[0] as int * ps + r.limbs[1] as int * b64() * ps by {};
            assert self.uval() == r.uval() * ps + rem && 0 <= rem && rem < ps by {};
            div_mod_unique(self.uval(), ps, r.uval(), rem);
        }
    }

    pub(package) lemma shr_rem_bound(self: &IntBits<BITS>, ls: usize, bs: usize)
        requires ls < IntBits::<BITS>::nlimbs() && bs < 64
        ensures 0 <= self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int)
        ensures self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int) < pow_int(2, (ls * 64 + bs) as int)
    {
        self.limbs_val_bounds(ls);
        base64_pos(ls as int);
        base64_eq_pow2(ls as int);
        pow2_add(64 * ls as int, bs as int);
        let bls = base64(ls as int);
        let ps = pow_int(2, bs as int);
        if bs == 0 {
            assert pow_int(2, 0) == 1 && self.shr_low(ls, bs) == 0 && pow_int(2, (ls * 64 + bs) as int) == bls by {};
        } else {
            let s = bs as u64;
            mask_pow2_mod(self.limbs[ls], s);
            let lo = self.shr_low(ls, bs);
            assert 0 <= lo && lo <= ps - 1 && pow_int(2, (ls * 64 + bs) as int) == bls * ps by {};
            mul_le_nn(0, lo, 0, bls);
            mul_le_nn(lo, ps - 1, bls, bls);
            assert (ps - 1) * bls == ps * bls - bls && ps * bls == bls * ps by {};
        }
    }

    pub(package) lemma shr_finish(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        amount: usize,
        ls: usize,
        bs: usize,
        lim: usize,
        rem_lo: int,
    )
        requires self.valid() && r.valid() && amount < BITS && ls == amount / 64 && bs == amount % 64 && lim == IntBits::<
            BITS
        >::nlimbs() - ls
        requires r.uval() == r.limbs_val(lim)
        requires rem_lo == self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int)
        requires r.limbs_val(lim) * pow_int(2, amount as int) + rem_lo == self.limbs_val(lim + ls) + self.shr_low(
            lim + ls,
            bs,
        ) * base64((lim + ls) as int)
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        self.uval_bounds();
        self.shr_rem_bound(ls, bs);
        pow2_pos(amount as int);
        assert lim + ls == n && ls * 64 + bs == amount && self.shr_low(n, bs) == 0 && self.shr_low(lim + ls, bs) == 0 by {};
        assert self.shr_low(lim + ls, bs) * base64((lim + ls) as int) == 0 && self.limbs_val(lim + ls) == self.uval() by {};
        mul_eq_r(r.uval(), r.limbs_val(lim), pow_int(2, amount as int));

        assert self.uval() == r.uval() * pow_int(2, amount as int) + rem_lo && 0 <= rem_lo && rem_lo < pow_int(
            2,
            amount as int,
        ) by {};
        div_mod_unique(self.uval(), pow_int(2, amount as int), r.uval(), rem_lo);
    }

    pub(package) lemma shr_step_apply(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        amount: usize,
        rem_lo: int,
    )
        requires self.valid() && bs < 64 && amount < BITS && ls == amount / 64 && bs == amount % 64 && i < IntBits::<
            BITS
        >::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + ls) + self.shr_low(
            i + ls,
            bs,
        ) * base64((i + ls) as int)
        requires r.limbs[i] as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + ls + 1,
            bs,
        ) * b64()
        ensures r.limbs_val(i + 1) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + 1 + ls) + self.shr_low(
            i + 1 + ls,
            bs,
        ) * base64((i + 1 + ls) as int)
    {
        let src = i + ls;
        r.limbs_val_step(i);
        self.limbs_val_step(src);
        assert (i + ls) as int == i as int + ls as int && (src + 1) as int == i as int + ls as int + 1 && amount as int == ls as int * 64 + bs as int by {};

        assert pow_int(2, amount as int) == pow_int(2, ls as int * 64 + bs as int) && base64((i + ls) as int) == base64(
            i as int + ls as int,
        ) by {};
        IntBits::<BITS>::shr_step_int(
            r.limbs_val(i),
            r.limbs[i] as int,
            rem_lo,
            self.limbs_val(src),
            self.limbs[src] as int,
            self.shr_low(src, bs),
            self.shr_low(src + 1, bs),
            i as int,
            ls as int,
            bs as int,
        );

        assert r.limbs_val(i + 1) == r.limbs_val(i) + r.limbs[i] as int * base64(i as int) && self.limbs_val(src + 1) == self.limbs_val(
            src,
        ) + self.limbs[src] as int * base64(src as int) by {};
        assert i + 1 + ls == src + 1 && base64((src + 1) as int) == base64(i as int + ls as int + 1) by {};
        mul_eq_r(r.limbs_val(i + 1), r.limbs_val(i) + r.limbs[i] as int * base64(i as int), pow_int(2, amount as int));
        mul_eq_r(
            pow_int(2, amount as int),
            pow_int(2, ls as int * 64 + bs as int),
            r.limbs_val(i) + r.limbs[i] as int * base64(i as int),
        );
        mul_eq_r(base64((src + 1) as int), base64(i as int + ls as int + 1), self.shr_low(src + 1, bs));
        assert self.limbs_val(i + 1 + ls) == self.limbs_val(src) + self.limbs[src] as int * base64(i as int + ls as int) by {};
    }

    pub(package) lemma mask_lt_pow2_eq(v: u64, k: u64)
        requires 1 <= k && k < 64 && v as int < pow_int(2, k as int)
        ensures (v & (1u64 << k) - 1) == v
    {
        mask_pow2_mod(v, k);
        pow2_pos(k as int);
        if v >> k != 0u64 {
            mul_le_nn(1, (v >> k) as int, pow_int(2, k as int), pow_int(2, k as int));
        }
    }

    pub(package) lemma shr_top_valid(
        self: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && bs < 64 && i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<
            BITS
        >::nlimbs()
        requires i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> v == self.limbs[i + ls] >> bs as u64
        requires r.limbs[i] == v && forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures r.valid()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        let n = IntBits::<BITS>::nlimbs();
        if BITS % 64 != 0 {
            if i + 1 == n {
                self.valid_top();

                assert i == BITS / 64 && ls == 0 && i + ls == BITS / 64 && v == self.limbs[BITS / 64] >> bs as u64 && v <= self.limbs[BITS / 64] && r.limbs[BITS / 64] as int < pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            } else {
                assert BITS / 64 < n && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
            }
        }
    }

    pub(package) lemma shr_loop_bv(self: &IntBits<BITS>, i: usize, ls: usize, bs: usize, v: u64)
        requires bs < 64 && i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires v == if bs != 0 && i + ls + 1 < IntBits::<BITS>::nlimbs() {
            self.limbs[i + ls] >> bs as u64 | self.limbs[i + ls + 1] << (64 - bs) as u64
        } else {
            self.limbs[i + ls] >> bs as u64
        }
        ensures v as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + 1 + ls,
            bs,
        ) * b64()
    {
        let n = IntBits::<BITS>::nlimbs();
        let src = i + ls;
        let next_l = if src + 1 < n {
            self.limbs[src + 1]
        } else {
            0u64
        };
        IntBits::<BITS>::shr_step_bv(self.limbs[src], next_l, src + 1 < n, bs, v);
        if bs == 0 {
            assert self.shr_low(src, bs) == 0 && self.shr_low(src + 1, bs) == 0 by {};
            mul_eq_r(self.shr_low(src + 1, bs), 0, b64());
        } else if src + 1 < n {
            let lo_cur = (self.limbs[src] & (1u64 << bs as u64) - 1) as int;
            let lo_nxt = (next_l & (1u64 << bs as u64) - 1) as int;
            assert self.shr_low(src, bs) == lo_cur && self.shr_low(src + 1, bs) == lo_nxt by {};
            mul_eq_r(self.shr_low(src + 1, bs), lo_nxt, b64());
        } else {
            let lo_cur = (self.limbs[src] & (1u64 << bs as u64) - 1) as int;
            assert self.shr_low(src, bs) == lo_cur && self.shr_low(src + 1, bs) == 0 by {};
            mul_eq_r(self.shr_low(src + 1, bs), 0, b64());
        }
    }

    pub(package) lemma shr_loop_step(
        self: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        amount: usize,
        rem_lo: int,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && r.valid() && bs < 64 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires prev_r.uval() == prev_r.limbs_val(i)
        requires prev_r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + ls) + self.shr_low(
            i + ls,
            bs,
        ) * base64((i + ls) as int)
        requires r.limbs[i] == v && v as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + 1 + ls,
            bs,
        ) * b64()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures r.uval() == r.limbs_val(i + 1)
        ensures r.limbs_val(i + 1) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + 1 + ls) + self.shr_low(
            i + 1 + ls,
            bs,
        ) * base64((i + 1 + ls) as int)
    {
        prev_r.limbs_val_eq_uval_limb_zero(i);
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_update(prev_r, i);
        r.limbs_val_step(i);
        mul_eq_r(r.limbs[i] as int, v as int, pow_int(2, bs as int));
        self.shr_step_apply(r, i, ls, bs, amount, rem_lo);
    }

    @inline
    pub(package) const fn shr_logical_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            r.limbs_val_2();
            assert r.limbs[0] == 0 && unsafe r.limbs[1] == 0 && r.uval() == 0 by {};
            return r;
        }
        let i1: usize = 1;
        let hi = self.limbs[i1];
        let s = (amount % 64) as u64;
        if amount >= 64 {
            r.limbs[0] = hi >> s;
            r.limbs[i1] = 0u64;
            self.shr_128_hi_ok(&r, amount);
            return r;
        }
        r.limbs[0] = self.limbs[0] >> s | (hi << 1).wrapping_shl(~(s as u32));
        r.limbs[i1] = hi >> s;
        self.shr_128_lo_ok(&r, amount);
        return r;
    }

    @inline
    pub(package) const fn shr_logical_whole(self: &IntBits<BITS>, amount: usize, limb_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && amount % 64 == 0
        ensures |r| r.valid() && r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        let lim = n - limb_shift;
        ghost let rem_lo = self.limbs_val(limb_shift);
        assert r.limbs_val(0) == 0 && n == IntBits::<BITS>::nlimbs() by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
        };
        for i in 0..lim
            invariant n == IntBits::<BITS>::nlimbs() && lim == n - limb_shift && 0 <= i && i <= lim && r.valid()
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + limb_shift)
        {
            let src = i + limb_shift;
            let v = self.limbs[src];
            ghost let prev_r = r;
            r.limbs[i] = v;
            if i + 1 == n && BITS % 64 != 0 {
                shr_zero(v);
            }
            self.shr_top_valid(&prev_r, &r, i, limb_shift, 0, v);
            pow2_1();
            assert self.shr_low(src, 0) == 0 && self.shr_low(src + 1, 0) == 0 by {};
            self.shr_loop_step(&prev_r, &r, i, limb_shift, 0, amount, rem_lo, v);
        }
        assert self.shr_low(lim + limb_shift, 0) == 0 by {};
        self.shr_finish(&r, amount, limb_shift, 0, lim, rem_lo);
        return r;
    }

    @inline
    pub(package) const fn shr_logical_bits(self: &IntBits<BITS>, amount: usize, limb_shift: usize, bit_shift: usize) IntBits<
        BITS
    >
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64 && 1 <= bit_shift && bit_shift < 64
        ensures |r| r.valid() && r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        let lim = n - limb_shift;
        ghost let rem_lo = self.limbs_val(limb_shift) + self.shr_low(limb_shift, bit_shift) * base64(limb_shift as int);
        assert r.limbs_val(0) == 0 && amount == limb_shift * 64 + bit_shift by {};
        for i in 0..lim
            invariant n == IntBits::<BITS>::nlimbs() && lim == n - limb_shift && 0 <= i && i <= lim && r.valid()
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + limb_shift) + self.shr_low(
                i + limb_shift,
                bit_shift,
            ) * base64((i + limb_shift) as int)
        {
            let src = i + limb_shift;
            let mut v = self.limbs[src] >> bit_shift as u64;
            if src + 1 < n {
                v = v | self.limbs[src + 1] << (64 - bit_shift) as u64;
            }
            ghost let prev_r = r;
            r.limbs[i] = v;
            self.shr_top_valid(&prev_r, &r, i, limb_shift, bit_shift, v);
            self.shr_loop_bv(i, limb_shift, bit_shift, v);
            self.shr_loop_step(&prev_r, &r, i, limb_shift, bit_shift, amount, rem_lo, v);
        }
        self.shr_finish(&r, amount, limb_shift, bit_shift, lim, rem_lo);
        return r;
    }

    pub(package) const fn shr_logical(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() / pow_int(2, amount as int)
    {
        if BITS == 128 {
            return self.shr_logical_128(amount);
        }
        if amount >= BITS {
            return IntBits::<BITS>::zero();
        }
        let limb_shift = amount / 64;
        let bit_shift = amount % 64;
        if bit_shift == 0 {
            return self.shr_logical_whole(amount, limb_shift);
        }
        return self.shr_logical_bits(amount, limb_shift, bit_shift);
    }

    pub(package) lemma top_bit_ge_pow2(top: u64, bp: u64)
        requires bp < 64 && (bp < 63 ==> top as int < pow_int(2, (bp + 1) as int))
        ensures (top >> bp & 1u64) != 0 == top as int >= pow_int(2, bp as int)
    {
        let p_bp = pow_int(2, bp as int);
        if bp == 63u64 {
            shl1_eq_pow2(63);
            assert p_bp == 9223372036854775808 && (top >> 63u64 & 1u64) != 0 == top >= 9223372036854775808u64 by {};
        } else if bp == 0u64 {
            assert pow_int(2, 0) == 1 && pow_int(2, 1) == 2 && top <= 1 && top >> 0u64 == top by {};
        } else {
            pow2_add(bp as int, 1);
            assert pow_int(2, 1) == 2 && pow_int(2, (bp + 1) as int) == 2 * p_bp by {};
            mask_pow2_mod(top, bp);
            let q = top >> bp;
            assert q <= 1u64 by {
                if q >= 2u64 {
                    mul_le_nn(2, q as int, p_bp, p_bp);
                }
            };
            assert (q & 1u64) == q && q != 0u64 == top as int >= p_bp by {};
        }
    }

    pub(package) lemma sval_half_cmp(u_lo: int, top: int, bti: int, p_bp: int, p_half: int)
        requires 0 <= u_lo && u_lo < bti && bti > 0 && p_bp > 0 && p_half == bti * p_bp && top >= 0
        ensures top >= p_bp == u_lo + top * bti >= p_half
    {
        assert bti * p_bp == p_bp * bti by {};
        if top >= p_bp {
            mul_le_nn(p_bp, top, bti, bti);
        } else {
            assert top <= p_bp - 1 by {};
            mul_le_nn(top, p_bp - 1, bti, bti);
            assert (p_bp - 1) * bti == p_bp * bti - bti by {};
        }
    }

    pub(package) lemma sval_range(self: &IntBits<BITS>)
        requires self.valid()
        ensures -pow_int(2, BITS as int - 1) <= self.sval() && self.sval() < pow_int(2, BITS as int - 1)
        ensures self.sval() < 0 == self.uval() >= pow_int(2, BITS as int - 1)
    {
        self.uval_bounds();
        assert pow_int(2, BITS as int) == 2 * pow_int(2, BITS as int - 1) by {};
    }

    pub(package) lemma sign_bit_iff_gt1(self: &IntBits<BITS>)
        requires self.valid() && BITS > 1
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        let ti = (BITS - 1) / 64;
        let bp = ((BITS - 1) % 64) as u64;
        let top = self.limbs[ti];

        assert ti == n - 1 && ti as int == (BITS as int - 1) / 64 && bp as int == (BITS as int - 1) % 64 && (bp < 63u64 ==> top as int < pow_int(
            2,
            (bp + 1) as int,
        )) by {
            let q = BITS / 64;
            let m = BITS % 64;
            assert BITS == q * 64 + m && m < 64 by {};
            if m == 0 {
                div_mod_unique(BITS as int - 1, 64, q as int - 1, 63);
                assert q >= 1 && n == q && ti == q - 1 && bp == 63u64 by {};
            } else {
                div_mod_unique(BITS as int - 1, 64, q as int, m as int - 1);
                assert 1 <= m && (m + 63) / 64 == 1 && n == q + 1 && ti == q && top == self.limbs[BITS / 64] && bp == (m - 1) as u64 by {};

                assert (bp + 1) as int == (BITS % 64) as int && pow_int(2, (bp + 1) as int) == pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            }
        };
        IntBits::<BITS>::top_bit_ge_pow2(top, bp);
        self.limbs_val_step(ti);
        self.limbs_val_bounds(ti);
        width_pow2_split(BITS as int - 1);
        base64_pos((BITS as int - 1) / 64);
        pow2_pos((BITS as int - 1) % 64);
        let p_half = pow_int(2, BITS as int - 1);
        let p_bp = pow_int(2, (BITS as int - 1) % 64);
        let bti = base64((BITS as int - 1) / 64);
        assert ti + 1 == n && base64(ti as int) == bti && pow_int(2, bp as int) == p_bp && p_half == bti * p_bp by {};
        mul_eq_r(base64(ti as int), bti, top as int);
        assert self.uval() == self.limbs_val(ti) + top as int * bti by {};
        IntBits::<BITS>::sval_half_cmp(self.limbs_val(ti), top as int, bti, p_bp, p_half);
    }

    pub(package) lemma sign_bit_iff(self: &IntBits<BITS>)
        requires self.valid()
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        if BITS == 1 {
            self.limbs_val_step(0);
            self.limbs_val_bounds(0);
            base64_small();
            let top = self.limbs[0];
            assert pow_int(2, 0) == 1 by {};
            assert pow_int(2, 1) == 2 by {};
            assert (BITS - 1) / 64 == 0 && ((BITS - 1) % 64) as u64 == 0u64 && BITS as int - 1 == 0 && BITS / 64 == 0 && (BITS % 64) as int == 1 by {};
            assert self.limbs_val(0) == 0 && base64(0) == 1 && IntBits::<BITS>::nlimbs() == 1 && self.uval() == top as int && top as int < 2 by {};
            assert self.limbs[(BITS - 1) / 64] == top && (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) == (top >> 0u64 & 1u64) by {};
            if top == 0u64 {
                assert (top >> 0u64 & 1u64) == 0u64 && self.uval() == 0 by {};
            } else {
                assert top == 1u64 && (top >> 0u64 & 1u64) == 1u64 && self.uval() == 1 by {};
            }
        } else {
            self.sign_bit_iff_gt1();
        }
    }

    pub(package) lemma sval_bounds(self: &IntBits<BITS>)
        requires self.valid()
        ensures -pow_int(2, BITS as int - 1) <= self.sval() && self.sval() < pow_int(2, BITS as int - 1)
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.sval() < 0
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        self.sval_range();
        self.sign_bit_iff();
    }

    pub(package) lemma sval_128(self: &IntBits<BITS>)
        requires BITS == 128 && self.valid()
        ensures self.sval() == self.limbs[0] as int + (self.limbs[1] as i64) as int * b64()
    {
        self.limbs_val_2();
        base64_small();
        base64_eq_pow2(2);
        let hi_u = self.limbs[1];
        let hi = hi_u as i64;
        assert pow_int(2, BITS as int) == b128() && b64() * b64() == b128() && pow_int(2, 127) == 9223372036854775808 * b64() by {
            assert pow_int(2, 128) == 2 * pow_int(2, 127) && b128() == 2 * (9223372036854775808 * b64()) by {};
        };
        u64_as_i64_split(hi_u);
        if hi < 0 {
            mul_le_nn(9223372036854775808, hi_u as int, b64(), b64());
            assert self.uval() >= pow_int(2, 127) && (hi as int + b64()) * b64() == hi as int * b64() + b128() by {};
        } else {
            mul_le_nn(hi_u as int, 9223372036854775807, b64(), b64());
            assert 9223372036854775807 * b64() == 9223372036854775808 * b64() - b64() && self.uval() < pow_int(2, 127) by {};
        }
    }

    pub(package) lemma i64_ashr_sign(hi: i64, s: u64)
        requires s < 64
        ensures hi >> s as i64 < 0 == hi < 0
    {
        let q = hi >> s as i64;
        if s == 0 {
            assert hi >> 0i64 == hi by {};
        } else {
            i64_ashr_split(hi, s);
            pow2_pos(s as int);
            let ps = pow_int(2, s as int);
            if hi < 0 && q >= 0 {
                mul_le_nn(0, q as int, 0, ps);
            }
            if hi >= 0 && q < 0 {
                assert q as int <= -1 by {};
                mul_le_nn(1, (-q) as int, ps, ps);
                assert (-q) as int * ps == -(q as int * ps) by {};
            }
        }
    }

    pub(package) lemma shr_arith_128_hi_int(lo: int, hi: int, q: int, hlo: int, ps: int, pa: int)
        requires 0 <= lo && lo < b64() && 0 <= hlo && hlo < ps && pa == b64() * ps && hi == q * ps + hlo
        ensures q * pa <= lo + hi * b64() && lo + hi * b64() < (q + 1) * pa
    {
        mul_eq_r(hi, q * ps + hlo, b64());
        assert (q * ps + hlo) * b64() == q * ps * b64() + hlo * b64() by {};
        mul_assoc(q, ps, b64());
        assert ps * b64() == pa by {};
        mul_eq_r(ps * b64(), pa, q);
        mul_le_nn(0, hlo, 0, b64());
        mul_le_nn(hlo, ps - 1, b64(), b64());
        assert (ps - 1) * b64() == ps * b64() - b64() && (q + 1) * pa == q * pa + pa by {};
    }

    pub(package) lemma shr_arith_128_hi_core(lo: u64, hi_u: u64, r0: u64, r1: u64, s: u64, sv: int, rv: int, pa: int)
        requires s < 64 && r0 == (hi_u as i64 >> s as i64) as u64 && r1 == (hi_u as i64 >> 63i64) as u64
        requires sv == lo as int + (hi_u as i64) as int * b64() && rv == r0 as int + (r1 as i64) as int * b64()
        requires pa == b64() * pow_int(2, s as int)
        ensures rv * pa <= sv && sv < (rv + 1) * pa
    {
        let hi = hi_u as i64;
        let q_i = hi >> s as i64;
        IntBits::<BITS>::i64_ashr_sign(hi, s);
        assert r0 == q_i as u64 && r1 == (hi >> 63i64) as u64 by {};
        if hi < 0 {
            assert hi >> 63i64 == -1i64 && r1 == (-1i64) as u64 && r1 as i64 == -1i64 && (r1 as i64) as int == -1 && q_i < 0 && r0 as int == q_i as int + b64() && -1 * b64() == -b64() by {};
            mul_eq_r((r1 as i64) as int, -1, b64());
            assert rv == q_i as int by {};
        } else {
            assert hi >> 63i64 == 0i64 && r1 == 0i64 as u64 && r1 as i64 == 0i64 && (r1 as i64) as int == 0 && q_i >= 0 && r0 as int == q_i as int && 0 * b64() == 0 by {};
            mul_eq_r((r1 as i64) as int, 0, b64());
            assert rv == q_i as int by {};
        }
        if s == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert hi >> 0i64 == hi && q_i == hi && pa == b64() && (hi as int + 1) * b64() == hi as int * b64() + b64() by {};
            mul_eq_r(rv, hi as int, pa);
            mul_eq_r(rv + 1, hi as int + 1, pa);
            mul_eq_r(pa, b64(), hi as int);
            mul_eq_r(pa, b64(), hi as int + 1);
        } else {
            let ps = pow_int(2, s as int);
            let hlo = (hi as u64 & (1u64 << s) - 1) as int;
            assert 0 <= hlo && hlo < ps && hi as int == q_i as int * ps + hlo by {
                i64_ashr_split(hi, s);
            };
            IntBits::<BITS>::shr_arith_128_hi_int(lo as int, hi as int, q_i as int, hlo, ps, pa);
            mul_eq_r(rv, q_i as int, pa);
            mul_eq_r(rv + 1, q_i as int + 1, pa);
        }
    }

    pub(package) lemma shr_arith_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128 && s == (amount % 64) as u64
        requires r.limbs[0] == (self.limbs[1] as i64 >> s as i64) as u64
        requires r.limbs[1] == (self.limbs[1] as i64 >> 63i64) as u64
        ensures r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        self.sval_128();
        r.sval_128();
        pow2_64();
        pow2_add(64, s as int);
        assert amount as int == 64 + s as int by {};
        mul_eq_r(pow_int(2, 64), b64(), pow_int(2, s as int));
        IntBits::<BITS>::shr_arith_128_hi_core(
            self.limbs[0],
            self.limbs[1],
            r.limbs[0],
            r.limbs[1],
            s,
            self.sval(),
            r.sval(),
            pow_int(2, amount as int),
        );
    }

    pub(package) lemma shr_arith_128_lo_int(lo: int, hi: int, r0: int, qhi: int, rem: int, hlo: int, ps: int)
        requires 0 <= rem && rem < ps && r0 * ps + rem == lo + hlo * b64() && hi == qhi * ps + hlo
        ensures (r0 + qhi * b64()) * ps <= lo + hi * b64() && lo + hi * b64() < (r0 + qhi * b64() + 1) * ps
    {
        mul_eq_r(hi, qhi * ps + hlo, b64());
        assert (qhi * ps + hlo) * b64() == qhi * ps * b64() + hlo * b64() by {};
        mul_assoc(qhi, ps, b64());
        mul_assoc(qhi, b64(), ps);
        assert ps * b64() == b64() * ps by {};
        mul_eq_r(ps * b64(), b64() * ps, qhi);
        let rv = r0 + qhi * b64();
        assert rv * ps == r0 * ps + qhi * b64() * ps && (rv + 1) * ps == rv * ps + ps && lo + hi * b64() == rv * ps + rem by {};
    }

    pub(package) lemma shr_arith_128_lo_core(lo: u64, hi_u: u64, r0: u64, r1: u64, s: u64, sv: int, rv: int, pa: int)
        requires s < 64 && pa == pow_int(2, s as int)
        requires r0 == (lo >> s | hi_u << 1 << (~(s as u32) & 63u32) as u64)
        requires r1 == (hi_u as i64 >> s as i64) as u64
        requires sv == lo as int + (hi_u as i64) as int * b64() && rv == r0 as int + (r1 as i64) as int * b64()
        ensures rv * pa <= sv && sv < (rv + 1) * pa
    {
        let hi = hi_u as i64;
        let qhi = hi >> s as i64;

        assert r1 as i64 == qhi && r0 == if s == 0 {
            lo
        } else {
            lo >> s | hi_u << 64 - s
        } by {
            shl_wrap_not(hi_u, s);
            assert lo >> 0u64 == lo && (lo | 0u64) == lo by {};
        };
        if s == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert hi >> 0i64 == hi && qhi == hi && pa == 1 && r0 == lo && r1 as i64 == hi && rv == sv by {};
        } else {
            let ps = pow_int(2, s as int);
            let rem = (lo & (1u64 << s) - 1) as int;
            let hlo = (hi as u64 & (1u64 << s) - 1) as int;
            assert 0 <= rem && rem < ps && r0 as int * ps + rem == lo as int + hlo * b64() && hi as int == qhi as int * ps + hlo by {
                mask_pow2_mod(lo, s);
                i64_ashr_split(hi, s);
                assert hi as u64 == hi_u && (hi as u64 & (1u64 << s) - 1) == (hi_u & (1u64 << s) - 1) by {};
                IntBits::<BITS>::shr_limb_ident(lo, hi_u, s);
                mul_eq_r(r0 as int, (lo >> s | hi_u << 64 - s) as int, ps);
                mul_eq_r(hlo, (hi_u & (1u64 << s) - 1) as int, b64());
            };
            IntBits::<BITS>::shr_arith_128_lo_int(lo as int, hi as int, r0 as int, qhi as int, rem, hlo, ps);
            mul_eq_r(rv, r0 as int + qhi as int * b64(), ps);
            mul_eq_r(rv + 1, r0 as int + qhi as int * b64() + 1, ps);
        }
    }

    pub(package) lemma shr_arith_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && amount < 64 && s == (amount % 64) as u64
        requires r.limbs[0] == (self.limbs[0] >> s | self.limbs[1] << 1 << (~(s as u32) & 63u32) as u64)
        requires r.limbs[1] == (self.limbs[1] as i64 >> s as i64) as u64
        ensures r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        self.sval_128();
        r.sval_128();
        assert amount as int == s as int by {};
        IntBits::<BITS>::shr_arith_128_lo_core(
            self.limbs[0],
            self.limbs[1],
            r.limbs[0],
            r.limbs[1],
            s,
            self.sval(),
            r.sval(),
            pow_int(2, amount as int),
        );
    }

    pub(package) lemma limbs_val_hi_nonneg(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.limbs_val_hi(k) >= 0
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut m = k;
        while m < n
            invariant k <= m && m <= n && self.limbs_val_hi_rec(k, m) >= 0
            decreases n - m
        {
            base64_pos((m - k) as int);
            mul_le_nn(0, self.limbs[m] as int, 0, base64((m - k) as int));
            m = m + 1;
        }
    }

    pub(package) lemma pow2_le_base64(k: int, j: int)
        requires 0 < k && j > k / 64
        ensures pow_int(2, k) <= base64(j)
    {
        let q = k / 64;
        let rem = k % 64;
        width_pow2_split(k);
        base64_add(q + 1, j - q - 1);
        base64_pos(q);
        base64_pos(q + 1);
        base64_pos(j - q - 1);
        pow2_pos(rem);
        pow2_mono(rem, 64);
        pow2_64();
        assert base64(q) * pow_int(2, rem) == pow_int(2, rem) * base64(q) && base64(q + 1) == b64() * base64(q) by {};
        mul_le_nn(pow_int(2, rem), b64(), base64(q), base64(q));
        mul_le_nn(base64(q + 1), base64(q + 1), 1, base64(j - q - 1));
    }

    pub(package) lemma uval_ge_limb(self: &IntBits<BITS>, j: usize)
        requires j < IntBits::<BITS>::nlimbs()
        ensures self.uval() >= self.limbs[j] as int * base64(j as int)
    {
        self.limbs_val_split(j + 1);
        self.limbs_val_step(j);
        self.limbs_val_bounds(j);
        self.limbs_val_hi_nonneg(j + 1);
        base64_pos((j + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(j + 1), 0, base64((j + 1) as int));
    }

    pub(package) lemma limb_lt_from_uval(self: &IntBits<BITS>, j: usize, k: usize)
        requires self.valid() && 0 < k && k < BITS && j < IntBits::<BITS>::nlimbs() && self.uval() < pow_int(
            2,
            k as int,
        )
        ensures j > k / 64 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 == 0 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 != 0 ==> self.limbs[j] as int < pow_int(2, (k % 64) as int)
    {
        let q = k / 64;
        let rem = k % 64;
        self.uval_ge_limb(j);
        base64_pos(j as int);
        assert q as int == k as int / 64 && rem as int == k as int % 64 by {};
        if j > q {
            IntBits::<BITS>::pow2_le_base64(k as int, j as int);
            if self.limbs[j] != 0 {
                mul_le_nn(1, self.limbs[j] as int, base64(j as int), base64(j as int));
                assert 1 * base64(j as int) == base64(j as int) by {};
            }
        } else if j == q {
            width_pow2_split(k as int);
            base64_pos(k as int / 64);
            pow2_pos(k as int % 64);
            let bq = base64(k as int / 64);
            let prem = pow_int(2, k as int % 64);
            assert base64(j as int) == bq && pow_int(2, rem as int) == prem && pow_int(2, k as int) == bq * prem && bq * prem == prem * bq by {};
            mul_eq_r(base64(j as int), bq, self.limbs[j] as int);
            if rem == 0 {
                assert pow_int(2, 0) == 1 && pow_int(2, k as int) == bq by {};
                if self.limbs[j] != 0 {
                    mul_le_nn(1, self.limbs[j] as int, bq, bq);
                    assert 1 * bq == bq by {};
                }
            } else if self.limbs[j] as int >= prem {
                mul_le_nn(prem, self.limbs[j] as int, bq, bq);
            }
        }
    }

    pub(package) lemma limb_low_zero_at_q(limb_q: u64, hi_q: int, mq: int, mult: int, rem: usize)
        requires 1 <= rem && rem < 64 && mq >= 0 && mq == mult * pow_int(2, rem as int) && limb_q as int + hi_q * b64() == mq
        ensures (limb_q & (1u64 << rem as u64) - 1) == 0
    {
        let s = rem as u64;
        let pr = pow_int(2, rem as int);
        let p64r = pow_int(2, (64 - rem) as int);
        pow2_pos(rem as int);
        pow2_64();
        pow2_add(rem as int, (64 - rem) as int);
        mask_pow2_mod(limb_q, s);
        let lo_q = (limb_q & (1u64 << s) - 1) as int;
        let top_q = (limb_q >> s) as int;
        mul_assoc(hi_q, p64r, pr);
        assert p64r * pr == b64() by {};
        mul_eq_r(p64r * pr, b64(), hi_q);
        assert (top_q + hi_q * p64r) * pr == top_q * pr + hi_q * p64r * pr && mq == (top_q + hi_q * p64r) * pr + lo_q by {};
        div_mod_unique(mq, pr, mult, 0);
        div_mod_unique(mq, pr, top_q + hi_q * p64r, lo_q);
    }

    pub(package) lemma limb_low_zero_from_uval_mul(self: &IntBits<BITS>, j: usize, k: usize, mult: int)
        requires self.valid() && 0 < k && k < BITS && j < IntBits::<BITS>::nlimbs() && self.uval() == mult * pow_int(
            2,
            k as int,
        )
        ensures j < k / 64 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 != 0 ==> (self.limbs[j] & (1u64 << (k % 64) as u64) - 1) == 0
    {
        let q = k / 64;
        let rem = k % 64;
        width_pow2_split(k as int);
        base64_pos(q as int);
        pow2_pos(rem as int);
        self.limbs_val_split(q);
        self.limbs_val_bounds(q);
        self.uval_bounds();
        let bq = base64(q as int);
        let pr = pow_int(2, rem as int);
        let mq = mult * pr;

        assert q as int == k as int / 64 && rem as int == k as int % 64 && bq * pr == pow_int(2, k as int) && pr * bq == pow_int(
            2,
            k as int,
        ) by {};
        mul_assoc(mult, pr, bq);
        mul_eq_r(pr * bq, pow_int(2, k as int), mult);
        assert self.uval() == mq * bq by {};
        assert self.limbs_val(q) == 0 && self.limbs_val_hi(q) == mq by {
            div_mod_unique(self.uval(), bq, mq, 0);
            div_mod_unique(self.uval(), bq, self.limbs_val_hi(q), self.limbs_val(q));
        };
        if j < q {
            self.limbs_val_is_zero_iff(q);
        } else if j == q && rem != 0 {
            self.limbs_val_split(q + 1);
            self.limbs_val_step(q);
            assert (q + 1) as int == q as int + 1 && base64((q + 1) as int) == b64() * bq by {};
            let hi_q = self.limbs_val_hi(q + 1);
            mul_eq_r(base64((q + 1) as int), b64() * bq, hi_q);
            mul_assoc(hi_q, b64(), bq);
            assert (self.limbs[q] as int + hi_q * b64()) * bq == self.limbs[q] as int * bq + hi_q * b64() * bq && self.uval() == (self.limbs[q] as int + hi_q * b64()) * bq by {};
            assert self.limbs[q] as int + hi_q * b64() == mq && mq >= 0 by {
                div_mod_unique(self.uval(), bq, self.limbs[q] as int + hi_q * b64(), 0);
                if mq < 0 {
                    mul_le_nn(1, -mq, 1, bq);
                    assert -mq * bq == -(mq * bq) by {};
                }
            };
            IntBits::<BITS>::limb_low_zero_at_q(self.limbs[q], hi_q, mq, mult, rem);
        }
    }

    pub(package) lemma disjoint_or_add(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        res: &IntBits<BITS>,
        k: usize,
        mult: int,
    )
        requires self.valid() && other.valid() && res.valid() && 0 < k && k < BITS
        requires self.uval() < pow_int(2, k as int) && other.uval() == mult * pow_int(2, k as int)
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (self.limbs[i] | other.limbs[i]) }
        ensures res.uval() == self.uval() + other.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        let q = k / 64;
        let rem = k % 64;
        for i in 0..n
            invariant 0 <= i && i <= n && res.limbs_val(i) == self.limbs_val(i) + other.limbs_val(i)
        {
            assert res.limbs[i] as int == self.limbs[i] as int + other.limbs[i] as int by {
                if i < q {
                    other.limb_low_zero_from_uval_mul(i, k, mult);
                    assert other.limbs[i] == 0 && (self.limbs[i] | 0u64) == self.limbs[i] by {};
                } else if i > q {
                    self.limb_lt_from_uval(i, k);
                    assert self.limbs[i] == 0 && (0u64 | other.limbs[i]) == other.limbs[i] by {};
                } else if rem == 0 {
                    self.limb_lt_from_uval(i, k);
                    assert self.limbs[i] == 0 && (0u64 | other.limbs[i]) == other.limbs[i] by {};
                } else {
                    self.limb_lt_from_uval(i, k);
                    other.limb_low_zero_from_uval_mul(i, k, mult);
                    let s = rem as u64;
                    let a = self.limbs[i];
                    let b = other.limbs[i];
                    mask_pow2_mod(b, s);
                    shl_u64_split(b >> s, s);
                    assert b as int == (b >> s) as int * pow_int(2, s as int) by {};
                    assert b >> s >> 64 - s == 0u64 by {
                        pow2_64();
                        pow2_add(s as int, (64 - s) as int);
                        if b >> s >> 64 - s != 0u64 {
                            mul_le_nn(1, (b >> s >> 64 - s) as int, b64(), b64());
                        }
                    };
                    assert b == b >> s << s by {};
                    or_shl_add(b >> s, s, a);
                    assert (a | b) == (b | a) by {};
                }
            };
            res.limbs_val_step(i);
            self.limbs_val_step(i);
            other.limbs_val_step(i);
            mul_eq_r(res.limbs[i] as int, self.limbs[i] as int + other.limbs[i] as int, base64(i as int));

            assert (self.limbs[i] as int + other.limbs[i] as int) * base64(i as int) == self.limbs[i] as int * base64(
                i as int,
            ) + other.limbs[i] as int * base64(i as int) by {};
        }
    }

    pub(package) lemma shr_arith_neg_ok(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        ones: &IntBits<BITS>,
        res: &IntBits<BITS>,
        amount: usize,
    )
        requires self.valid() && r.valid() && ones.valid() && res.valid() && 0 < amount && amount < BITS && self.sval() < 0
        requires r.uval() == self.uval() / pow_int(2, amount as int)
        requires ones.uval() == (pow_int(2, BITS as int) - 1) * pow_int(2, (BITS - amount) as int) % pow_int(
            2,
            BITS as int,
        )
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (r.limbs[i] | ones.limbs[i]) }
        ensures res.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (res.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        let k = BITS - amount;
        self.sval_bounds();
        self.uval_bounds();
        pow2_add(k as int, amount as int);
        pow2_pos(k as int);
        pow2_pos(amount as int);
        pow2_pos(BITS as int);
        let pk = pow_int(2, k as int);
        let pa = pow_int(2, amount as int);
        let pb = pow_int(2, BITS as int);
        assert pb == pk * pa && pa * pk == pk * pa && (pa - 1) * pk == pa * pk - pk && pb - pk == (pa - 1) * pk by {};
        assert ones.uval() == (pa - 1) * pk by {
            pow2_mono(k as int, BITS as int);
            mul_le_nn(0, pb - 1, 0, pk);
            assert (pb - 1) * pk == (pk - 1) * pb + (pb - pk) && 0 <= pb - pk && pb - pk < pb by {};
            div_mod_unique((pb - 1) * pk, pb, pk - 1, pb - pk);
        };
        assert r.uval() < pk by {
            if r.uval() >= pk {
                mul_le_nn(pk, r.uval(), pa, pa);
            }
        };
        r.disjoint_or_add(ones, res, k, pa - 1);
        r.uval_bounds();
        pow2_mono(k as int, BITS as int - 1);

        assert pb == 2 * pow_int(2, BITS as int - 1) && ones.uval() == pb - pk && res.uval() == r.uval() + pb - pk && res.uval() >= pow_int(
            2,
            BITS as int - 1,
        ) by {};
        assert res.sval() == r.uval() - pk && res.sval() * pa == r.uval() * pa - pb && (res.sval() + 1) * pa == (r.uval() + 1) * pa - pb by {
            assert (r.uval() - pk) * pa == r.uval() * pa - pk * pa && (r.uval() - pk + 1) * pa == (r.uval() + 1) * pa - pk * pa by {};
        };
    }

    pub(package) lemma bit_or_zero(self: &IntBits<BITS>, z: &IntBits<BITS>, res: &IntBits<BITS>)
        requires z.uval() == 0
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (self.limbs[i] | z.limbs[i]) }
        ensures res.uval() == self.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        assert z.limbs_val(n) == 0 by {};
        z.limbs_val_is_zero_iff(n);
        for i in 0..n
            invariant res.limbs_val(i) == self.limbs_val(i)
        {
            assert z.limbs[i] == 0u64 && res.limbs[i] == (self.limbs[i] | z.limbs[i]) && (self.limbs[i] | 0u64) == self.limbs[i] && res.limbs[i] == self.limbs[i] by {};
            res.limbs_val_step(i);
            self.limbs_val_step(i);
        }
    }

    pub(package) lemma all1_sval_neg1(self: &IntBits<BITS>)
        requires self.valid() && self.uval() == pow_int(2, BITS as int) - 1
        ensures self.sval() == -1
    {
        pow2_pos(BITS as int - 1);
        assert pow_int(2, BITS as int) == 2 * pow_int(2, BITS as int - 1) && self.uval() >= pow_int(2, BITS as int - 1) by {};
    }

    pub(package) lemma shr_arith_neg_finish(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        all1: &IntBits<BITS>,
        ones: &IntBits<BITS>,
        res: &IntBits<BITS>,
        amount: usize,
    )
        requires self.valid() && r.valid() && all1.valid() && ones.valid() && res.valid() && amount < BITS && self.sval() < 0
        requires r.uval() == self.uval() / pow_int(2, amount as int)
        requires all1.uval() == pow_int(2, BITS as int) - 1
        requires amount == 0 ==> ones.uval() == 0
        requires amount > 0 ==> ones.uval() == all1.uval() * pow_int(2, (BITS - amount) as int) % pow_int(
            2,
            BITS as int,
        )
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (r.limbs[i] | ones.limbs[i]) }
        ensures res.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (res.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        if amount == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert pow_int(2, amount as int) == 1 && ones.uval() == 0 by {};
            self.uval_bounds();
            div_mod_unique(self.uval(), 1, self.uval(), 0);
            assert r.uval() == self.uval() by {};
            r.bit_or_zero(ones, res);
            assert res.uval() == self.uval() && res.sval() == self.sval() by {};
        } else {
            mul_eq_r(all1.uval(), pow_int(2, BITS as int) - 1, pow_int(2, (BITS - amount) as int));
            self.shr_arith_neg_ok(r, ones, res, amount);
        }
    }

    @inline
    pub(package) const fn shr_arith_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.sval() == if self.sval() < 0 {
            -1
        } else {
            0
        }
        ensures |r| amount < BITS ==> r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        let i1: usize = 1;
        let hi_u = self.limbs[i1];
        let hi = hi_u as i64;
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            let sign = (hi >> 63) as u64;
            r.limbs[0] = sign;
            r.limbs[i1] = sign;
            self.sval_128();
            r.sval_128();
            assert r.limbs[i1] as i64 == hi >> 63i64 by {};
            if hi < 0 {
                assert hi >> 63i64 == -1i64 && self.sval() < 0 && r.limbs[0] == 0xFFFFFFFFFFFFFFFFu64 && -1 * b64() == -b64() && r.sval() == -1 by {};
            } else {
                assert hi >> 63i64 == 0i64 && self.sval() >= 0 && r.limbs[0] == 0u64 && r.sval() == 0 by {};
            }
            return r;
        }
        let s = (amount % 64) as u64;
        if amount >= 64 {
            let sign = (hi >> 63) as u64;
            r.limbs[0] = (hi >> s as i64) as u64;
            r.limbs[i1] = sign;
            self.shr_arith_128_hi_ok(&r, amount, s);
            return r;
        }
        r.limbs[0] = self.limbs[0] >> s | (hi_u << 1).wrapping_shl(~(s as u32));
        r.limbs[i1] = (hi >> s as i64) as u64;
        self.shr_arith_128_lo_ok(&r, amount, s);
        return r;
    }

    pub(package) const fn shr_arith(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.sval() == if self.sval() < 0 {
            -1
        } else {
            0
        }
        ensures |r| amount < BITS ==> r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        if BITS == 128 {
            return self.shr_arith_128(amount);
        }
        self.sval_bounds();
        let neg = self.bit(BITS - 1) != 0;
        if !neg {
            let r = self.shr_logical(amount);
            assert amount >= BITS ==> r.sval() == 0 by {
                r.sval_bounds();
            };

            assert amount < BITS ==> r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
                2,
                amount as int,
            ) by {
                if amount < BITS {
                    r.sval_bounds();
                    pow2_pos(amount as int);
                    let pa = pow_int(2, amount as int);
                    assert r.uval() <= self.uval() by {
                        if r.uval() > self.uval() {
                            mul_le_nn(self.uval() + 1, r.uval(), 1, pa);
                        }
                    };
                    assert r.sval() == r.uval() && self.sval() == self.uval() && (r.uval() + 1) * pa == r.uval() * pa + pa by {};
                }
            };
            return r;
        }
        if amount >= BITS {
            let z = IntBits::<BITS>::zero();
            let r = z.bit_not();
            r.all1_sval_neg1();
            return r;
        }
        let r = self.shr_logical(amount);
        let z = IntBits::<BITS>::zero();
        let all1 = z.bit_not();
        let ones = all1.shl(BITS - amount);
        let res = r.bit_or(&ones);
        self.shr_arith_neg_finish(&r, &all1, &ones, &res, amount);
        return res;
    }

    pub(package) lemma cmp_eq_4(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        requires self.limbs[0] == other.limbs[0] && self.limbs[1] == other.limbs[1] && self.limbs[2] == other.limbs[2] && self.limbs[3] == other.limbs[3]
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        for i in 0..4usize
            invariant 0 <= i && i <= 4
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if i == 0 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 1 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 2 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else {
                assert i == 3 && self.limbs[i] == other.limbs[i] by {};
            }
        }
    }

    pub(package) lemma cmp_eq_9(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 9
        requires self.limbs[0] == other.limbs[0] && self.limbs[1] == other.limbs[1] && self.limbs[2] == other.limbs[2] && self.limbs[3] == other.limbs[3] && self.limbs[4] == other.limbs[4]
        requires self.limbs[5] == other.limbs[5] && self.limbs[6] == other.limbs[6] && self.limbs[7] == other.limbs[7] && self.limbs[8] == other.limbs[8]
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        for i in 0..9usize
            invariant 0 <= i && i <= 9
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if i == 0 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 1 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 2 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 3 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 4 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 5 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 6 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 7 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else {
                assert i == 8 && self.limbs[i] == other.limbs[i] by {};
            }
        }
    }

    pub(package) lemma cmp_4_ok(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64() + self.limbs[2] as int * b128() + self.limbs[3] as int * b192()
        ensures other.uval() == other.limbs[0] as int + other.limbs[1] as int * b64() + other.limbs[2] as int * b128() + other.limbs[3] as int * b192()
    {
        self.limbs_val_4();
        other.limbs_val_4();
    }

    pub(package) const fn cmp_unsigned(self: &IntBits<BITS>, other: &IntBits<BITS>) i32
        ensures |r| r == -1 || r == 0 || r == 1
        ensures |r| r == -1 == self.uval() < other.uval()
        ensures |r| r == 0 == (self.uval() == other.uval())
        ensures |r| r == 1 == self.uval() > other.uval()
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 2 {
            assert IntBits::<BITS>::nlimbs() == 2 && self.uval() == self.limbs[0] as int + (unsafe self.limbs[1]) as int * b64() && other.uval() == other.limbs[0] as int + (unsafe other.limbs[1]) as int * b64() by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.limbs_val_2();
                other.limbs_val_2();
            };
            let a1 = self.get(1);
            let b1 = other.get(1);
            if a1 < b1 {
                return -1;
            }
            if a1 > b1 {
                return 1;
            }
            let a0 = self.limbs[0];
            let b0 = other.limbs[0];
            if a0 < b0 {
                return -1;
            }
            if a0 > b0 {
                return 1;
            }
            return 0;
        }
        if n == 4 {
            assert IntBits::<BITS>::nlimbs() == 4 && self.uval() == self.limbs[0] as int + (unsafe self.limbs[1]) as int * b64() + (unsafe self.limbs[2]) as int * b128() + (unsafe self.limbs[3]) as int * b192() && other.uval() == other.limbs[0] as int + (unsafe other.limbs[1]) as int * b64() + (unsafe other.limbs[2]) as int * b128() + (unsafe other.limbs[3]) as int * b192() by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.cmp_4_ok(other);
            };
            let a3 = self.get(3);
            let b3 = other.get(3);
            if a3 != b3 {
                return if a3 < b3 {
                    -1
                } else {
                    1
                };
            }
            let a2 = self.get(2);
            let b2 = other.get(2);
            if a2 != b2 {
                return if a2 < b2 {
                    -1
                } else {
                    1
                };
            }
            let a1 = self.get(1);
            let b1 = other.get(1);
            if a1 < b1 {
                return -1;
            }
            if a1 > b1 {
                return 1;
            }
            let a0 = self.limbs[0];
            let b0 = other.limbs[0];
            if a0 < b0 {
                return -1;
            }
            if a0 > b0 {
                return 1;
            }
            return 0;
        }
        let mut i = n;
        while i > 0
            invariant i <= n && forall j in i..n { self.limbs[j] == other.limbs[j] }
        {
            i = i - 1;
            let a = self.limbs[i];
            let b = other.limbs[i];
            if a < b {
                self.limbs_val_cmp_at(other, i, n);
                return -1;
            }
            if a > b {
                other.limbs_val_cmp_at(self, i, n);
                return 1;
            }
        }
        limbs_val_all_eq::<BITS>(self, other, n);
        return 0;
    }

    pub(package) lemma limbs_val_neq(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize, n: usize)
        requires idx < n && n <= IntBits::<BITS>::nlimbs()
        requires self.limbs[idx] != other.limbs[idx]
        ensures self.limbs_val(n) != other.limbs_val(n)
        decreases n
    {
        if self.limbs[n - 1] != other.limbs[n - 1] {
            if self.limbs[n - 1] < other.limbs[n - 1] {
                self.limbs_val_cmp_at(other, n - 1, n);
            } else {
                other.limbs_val_cmp_at(self, n - 1, n);
            }
        } else {
            self.limbs_val_neq(other, idx, n - 1);
            self.limbs_val_step(n - 1);
            other.limbs_val_step(n - 1);
        }
    }

    pub(package) lemma any_neq_not_all_eq(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.limbs[idx] != other.limbs[idx]
        ensures !forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {}

    pub(package) lemma cmp_eq_2(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 2 && self.limbs[0] == other.limbs[0] && self.limbs[1] == other.limbs[1]
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        for i in 0..2usize
            invariant 0 <= i && i <= 2
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if i == 0 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else {
                assert i == 1 && self.limbs[i] == other.limbs[i] by {};
            }
        }
    }

    pub(package) lemma eq_bits_2_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 2
        requires all == (self.limbs[0] ^ other.limbs[0] | self.limbs[1] ^ other.limbs[1])
        ensures all == 0 == (self.uval() == other.uval())
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let x0 = self.limbs[0] ^ other.limbs[0];
        let x1 = self.limbs[1] ^ other.limbs[1];
        or_zero_iff(x0, x1);
        xor_zero_iff(self.limbs[0], other.limbs[0]);
        xor_zero_iff(self.limbs[1], other.limbs[1]);
        if all == 0 {
            self.cmp_eq_2(other);
            limbs_val_all_eq::<BITS>(self, other, 2);
        } else if x0 != 0 {
            self.any_neq_not_all_eq(other, 0);
            self.limbs_val_neq(other, 0, 2);
        } else {
            self.any_neq_not_all_eq(other, 1);
            self.limbs_val_neq(other, 1, 2);
        }
    }

    pub(package) lemma eq_bits_4_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 4
        requires all == (self.limbs[0] ^ other.limbs[0] | self.limbs[1] ^ other.limbs[1] | self.limbs[2] ^ other.limbs[2] | self.limbs[3] ^ other.limbs[3])
        ensures all == 0 == (self.uval() == other.uval())
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let x0 = self.limbs[0] ^ other.limbs[0];
        let x1 = self.limbs[1] ^ other.limbs[1];
        let x2 = self.limbs[2] ^ other.limbs[2];
        let x3 = self.limbs[3] ^ other.limbs[3];
        let o01 = x0 | x1;
        let o012 = o01 | x2;
        or_zero_iff(x0, x1);
        or_zero_iff(o01, x2);
        or_zero_iff(o012, x3);
        xor_zero_iff(self.limbs[0], other.limbs[0]);
        xor_zero_iff(self.limbs[1], other.limbs[1]);
        xor_zero_iff(self.limbs[2], other.limbs[2]);
        xor_zero_iff(self.limbs[3], other.limbs[3]);
        if all == 0 {
            self.cmp_eq_4(other);
            limbs_val_all_eq::<BITS>(self, other, 4);
        } else if x0 != 0 {
            self.any_neq_not_all_eq(other, 0);
            self.limbs_val_neq(other, 0, 4);
        } else if x1 != 0 {
            self.any_neq_not_all_eq(other, 1);
            self.limbs_val_neq(other, 1, 4);
        } else if x2 != 0 {
            self.any_neq_not_all_eq(other, 2);
            self.limbs_val_neq(other, 2, 4);
        } else {
            self.any_neq_not_all_eq(other, 3);
            self.limbs_val_neq(other, 3, 4);
        }
    }

    pub(package) lemma eq_bits_9_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 9
        requires all == (self.limbs[0] ^ other.limbs[0] | self.limbs[1] ^ other.limbs[1] | (self.limbs[2] ^ other.limbs[2] | self.limbs[3] ^ other.limbs[3]) | (self.limbs[4] ^ other.limbs[4] | self.limbs[5] ^ other.limbs[5] | (self.limbs[6] ^ other.limbs[6] | self.limbs[7] ^ other.limbs[7])) | self.limbs[8] ^ other.limbs[8])
        ensures all == 0 == (self.uval() == other.uval())
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let x0 = self.limbs[0] ^ other.limbs[0];
        let x1 = self.limbs[1] ^ other.limbs[1];
        let x2 = self.limbs[2] ^ other.limbs[2];
        let x3 = self.limbs[3] ^ other.limbs[3];
        let x4 = self.limbs[4] ^ other.limbs[4];
        let x5 = self.limbs[5] ^ other.limbs[5];
        let x6 = self.limbs[6] ^ other.limbs[6];
        let x7 = self.limbs[7] ^ other.limbs[7];
        let x8 = self.limbs[8] ^ other.limbs[8];
        let o01 = x0 | x1;
        let o23 = x2 | x3;
        let o45 = x4 | x5;
        let o67 = x6 | x7;
        let o03 = o01 | o23;
        let o47 = o45 | o67;
        let o07 = o03 | o47;
        or_zero_iff(x0, x1);
        or_zero_iff(x2, x3);
        or_zero_iff(x4, x5);
        or_zero_iff(x6, x7);
        or_zero_iff(o01, o23);
        or_zero_iff(o45, o67);
        or_zero_iff(o03, o47);
        or_zero_iff(o07, x8);
        xor_zero_iff(self.limbs[0], other.limbs[0]);
        xor_zero_iff(self.limbs[1], other.limbs[1]);
        xor_zero_iff(self.limbs[2], other.limbs[2]);
        xor_zero_iff(self.limbs[3], other.limbs[3]);
        xor_zero_iff(self.limbs[4], other.limbs[4]);
        xor_zero_iff(self.limbs[5], other.limbs[5]);
        xor_zero_iff(self.limbs[6], other.limbs[6]);
        xor_zero_iff(self.limbs[7], other.limbs[7]);
        xor_zero_iff(self.limbs[8], other.limbs[8]);
        if all == 0 {
            self.cmp_eq_9(other);
            limbs_val_all_eq::<BITS>(self, other, 9);
        } else if x0 != 0 {
            self.any_neq_not_all_eq(other, 0);
            self.limbs_val_neq(other, 0, 9);
        } else if x1 != 0 {
            self.any_neq_not_all_eq(other, 1);
            self.limbs_val_neq(other, 1, 9);
        } else if x2 != 0 {
            self.any_neq_not_all_eq(other, 2);
            self.limbs_val_neq(other, 2, 9);
        } else if x3 != 0 {
            self.any_neq_not_all_eq(other, 3);
            self.limbs_val_neq(other, 3, 9);
        } else if x4 != 0 {
            self.any_neq_not_all_eq(other, 4);
            self.limbs_val_neq(other, 4, 9);
        } else if x5 != 0 {
            self.any_neq_not_all_eq(other, 5);
            self.limbs_val_neq(other, 5, 9);
        } else if x6 != 0 {
            self.any_neq_not_all_eq(other, 6);
            self.limbs_val_neq(other, 6, 9);
        } else if x7 != 0 {
            self.any_neq_not_all_eq(other, 7);
            self.limbs_val_neq(other, 7, 9);
        } else {
            self.any_neq_not_all_eq(other, 8);
            self.limbs_val_neq(other, 8, 9);
        }
    }

    pub(package) const fn eq_bits(self: &IntBits<BITS>, other: &IntBits<BITS>) bool
        ensures |r| r == (self.uval() == other.uval())
        ensures |r| r == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 2 {
            let all = self.limbs[0] ^ other.limbs[0] | self.get(1) ^ other.get(1);

            assert all == 0 == (self.uval() == other.uval()) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == other.limbs[i]
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.eq_bits_2_ok(other, all);
            };
            return all == 0;
        }
        if n == 4 {
            let all = self.limbs[0] ^ other.limbs[0] | self.get(1) ^ other.get(1) | self.get(2) ^ other.get(2) | self.get(
                3,
            ) ^ other.get(3);

            assert all == 0 == (self.uval() == other.uval()) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == other.limbs[i]
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.eq_bits_4_ok(other, all);
            };
            return all == 0;
        }
        if n == 9 {
            let o01 = self.limbs[0] ^ other.limbs[0] | self.get(1) ^ other.get(1);
            let o23 = self.get(2) ^ other.get(2) | self.get(3) ^ other.get(3);
            let o45 = self.get(4) ^ other.get(4) | self.get(5) ^ other.get(5);
            let o67 = self.get(6) ^ other.get(6) | self.get(7) ^ other.get(7);
            let all = o01 | o23 | (o45 | o67) | self.get(8) ^ other.get(8);

            assert all == 0 == (self.uval() == other.uval()) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == other.limbs[i]
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.eq_bits_9_ok(other, all);
            };
            return all == 0;
        }
        for i in 0..n
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if self.limbs[i] != other.limbs[i] {
                self.limbs_val_neq(other, i, n);
                return false;
            }
        }
        limbs_val_all_eq::<BITS>(self, other, n);
        return true;
    }
}
