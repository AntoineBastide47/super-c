// Bidirectional and linear stable merge algorithms and proofs.
import std::spec::seq as *;

@opaque
pub(package) spec fn merge_perm<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    let cur = d.subrange(d0, out_lo).concat(orig_a.subrange(l, hl)).concat(orig_b.subrange(r, hr)).concat(
        d.subrange(out_hi, d0 + orig_a.len() + orig_b.len()),
    );
    return seq_perm(cur, orig_a.concat(orig_b));
}

@opaque
pub(package) spec fn merge_stable<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    let cur = d.subrange(d0, out_lo).concat(orig_a.subrange(l, hl)).concat(orig_b.subrange(r, hr)).concat(
        d.subrange(out_hi, d0 + orig_a.len() + orig_b.len()),
    );
    return seq_stable_less::<T, L>(cur, orig_a.concat(orig_b));
}

@opaque
pub(package) spec fn merge_lo_ok<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    if out_lo == d0 {
        return true;
    }
    return (l == hl || !L::lt_spec(&orig_a[l], &d[out_lo - 1])) && (r == hr || !L::lt_spec(&orig_b[r], &d[out_lo - 1]));
}

@opaque
pub(package) spec fn merge_hi_ok<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    if out_hi == d0 + orig_a.len() + orig_b.len() {
        return true;
    }
    return (l == hl || !L::lt_spec(&d[out_hi], &orig_a[hl - 1])) && (r == hr || !L::lt_spec(&d[out_hi], &orig_b[hr - 1]));
}

lemma merge_perm_init<T>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_perm(orig_a, orig_b, d, d0, d0, d0 + orig_a.len() + orig_b.len(), 0, orig_a.len(), 0, orig_b.len())
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let orig = orig_a.concat(orig_b);
    let e = Seq::<T>::empty();
    assert d.subrange(d0, d0) == e && d.subrange(d0 + la + lb, d0 + la + lb) == e by {};
    assert orig_a.subrange(0, la) == orig_a && orig_b.subrange(0, lb) == orig_b by {};
    assert e.concat(orig_a).concat(orig_b).concat(e) == orig by {};
    seq_perm_refl(orig);
}

lemma merge_stable_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let orig = orig_a.concat(orig_b);
    let e = Seq::<T>::empty();
    assert d.subrange(d0, d0) == e && d.subrange(d0 + la + lb, d0 + la + lb) == e by {};
    assert orig_a.subrange(0, la) == orig_a && orig_b.subrange(0, lb) == orig_b by {};
    assert e.concat(orig_a).concat(orig_b).concat(e) == orig by {};
    seq_stable_less_refl::<T, L>(orig);
}

lemma merge_lo_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, d0, 0, orig_a.len(), 0, orig_b.len())
{}

lemma merge_hi_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{}

lemma merge_state_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int, ordered_ok: bool)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_perm(orig_a, orig_b, d, d0, d0, d0 + orig_a.len() + orig_b.len(), 0, orig_a.len(), 0, orig_b.len())
    ensures ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
    ensures ordered_ok ==> seq_sorted_range::<T, L>(d, d0, d0) && seq_sorted_range::<T, L>(
        d,
        d0 + orig_a.len() + orig_b.len(),
        d0 + orig_a.len() + orig_b.len(),
    )
    ensures ordered_ok ==> merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, d0, 0, orig_a.len(), 0, orig_b.len())
    ensures ordered_ok ==> merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{
    merge_perm_init(orig_a, orig_b, d, d0);
    if ordered_ok {
        let end = d0 + orig_a.len() + orig_b.len();
        merge_stable_init::<T, L>(orig_a, orig_b, d, d0);
        seq_sorted_range_small::<T, L>(d, d0, d0);
        seq_sorted_range_small::<T, L>(d, end, end);
        merge_lo_init::<T, L>(orig_a, orig_b, d, d0);
        merge_hi_init::<T, L>(orig_a, orig_b, d, d0);
    }
}

lemma merge_step_front_perm<T>(f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>, take_b: bool)
    requires if take_b {
        mr.len() > 0
    } else {
        ml.len() > 0
    }
    ensures !take_b ==> f.push(ml[0]).concat(ml.skip(1)).concat(mr).concat(b) == f.concat(ml).concat(mr).concat(b)
    ensures take_b && ml.len() == 0 ==> f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b) == f.concat(ml).concat(mr).concat(
        b,
    )
    ensures take_b ==> seq_perm(
        f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
        f.concat(ml).concat(mr).concat(b),
    )
{
    if !take_b {
        assert ml == Seq::<T>::empty().push(ml[0]).concat(ml.skip(1)) by {};
        assert f.push(ml[0]).concat(ml.skip(1)) == f.concat(ml) by {};
    } else if ml.len() == 0 {
        assert mr == Seq::<T>::empty().push(mr[0]).concat(mr.skip(1)) by {};
        assert f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b) == f.concat(ml).concat(mr).concat(b) by {};
        seq_perm_refl(f.concat(ml).concat(mr).concat(b));
    } else {
        let one = Seq::<T>::empty().push(mr[0]);
        assert mr == one.concat(mr.skip(1)) by {};
        let c1 = f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b);
        let c2 = f.concat(ml).concat(mr).concat(b);
        assert c1 == f.concat(one.concat(ml)).concat(mr.skip(1).concat(b)) by {};
        assert c2 == f.concat(ml.concat(one)).concat(mr.skip(1).concat(b)) by {};
        seq_perm_rotate(ml, one);
        seq_perm_sym(ml.concat(one), one.concat(ml));
        seq_perm_refl(f);
        seq_perm_refl(mr.skip(1).concat(b));
        seq_perm_concat(f, one.concat(ml), f, ml.concat(one));
        seq_perm_concat(f.concat(one.concat(ml)), mr.skip(1).concat(b), f.concat(ml.concat(one)), mr.skip(1).concat(b));
    }
}

lemma merge_step_front_stable<T, L: SortLess<T>>(less: L, f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>)
    requires L::ordered() && ml.len() > 0 && mr.len() > 0
    requires seq_sorted_range::<T, L>(ml, 0, ml.len())
    requires L::lt_spec(&mr[0], &ml[0])
    ensures seq_stable_less::<T, L>(
        f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
        f.concat(ml).concat(mr).concat(b),
    )
{
    let one = Seq::<T>::empty().push(mr[0]);
    let c1 = f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b);
    let c2 = f.concat(ml).concat(mr).concat(b);
    merge_step_front_perm(f, ml, mr, b, true);
    let mut j: int = 0;
    while j < ml.len() as int
        invariant 0 <= j && j <= ml.len()
        invariant forall q in 0..j { L::lt_spec(&mr[0], &ml[q]) }
        decreases ml.len() as int - j
    {
        seq_sorted_range_pair::<T, L>(less, ml, 0, ml.len(), 0, j);
        if !L::lt_spec(&mr[0], &ml[j]) {
            less.lt_neg_trans(&mr[0], &ml[j], &ml[0]);
        }
        j += 1;
    }
    assert c1 == f.concat(one.concat(ml)).concat(mr.skip(1).concat(b)) by {};
    assert c2 == f.concat(ml.concat(one)).concat(mr.skip(1).concat(b)) by {};
    let n = c2.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(c1, c2[q]) == seq_filter_less::<T, L>(c2, c2[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(f.concat(one.concat(ml)), mr.skip(1).concat(b), c2[i]);
        seq_filter_less_concat::<T, L>(f, one.concat(ml), c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(ml.concat(one)), mr.skip(1).concat(b), c2[i]);
        seq_filter_less_concat::<T, L>(f, ml.concat(one), c2[i]);
        seq_filter_less_swap_disjoint_x::<T, L>(less, ml, one, c2[i]);
        i += 1;
    }
}

lemma merge_step_front_sorted<T, L: SortLess<T>>(
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    end: int,
    picked: T,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= end && end <= d0_s.len()
    requires d1_s == d0_s.update(out_lo, picked)
    requires seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(d0_s, out_hi, end)
    requires out_lo > d0 ==> !L::lt_spec(&picked, &d0_s[out_lo - 1])
    ensures seq_sorted_range::<T, L>(d1_s, d0, out_lo + 1) && seq_sorted_range::<T, L>(d1_s, out_hi, end)
{
    assert forall q in d0..out_lo { d1_s[q] == d0_s[q] } by {};
    assert d1_s[out_lo] == picked by {};
    assert forall q in out_hi..end { d1_s[q] == d0_s[q] } by {};
}

lemma merge_step_front_perm_state<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    ensures merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_b {
        orig_b[r]
    } else {
        orig_a[l]
    };
    assert d1_s.subrange(d0, out_lo + 1) == f.push(picked) && d1_s.subrange(out_hi, d0 + la + lb) == b by {};
    if take_b {
        assert mr.skip(1) == orig_b.subrange(r + 1, hr) by {};
    } else {
        assert ml.skip(1) == orig_a.subrange(l + 1, hl) by {};
    }
    merge_step_front_perm(f, ml, mr, b, take_b);
    if take_b && l < hl {
        seq_perm_trans(
            f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_front_stable_state<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len())
    requires l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l])
    requires merge_stable::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_b {
        orig_b[r]
    } else {
        orig_a[l]
    };
    assert d1_s.subrange(d0, out_lo + 1) == f.push(picked) && d1_s.subrange(out_hi, d0 + la + lb) == b by {};
    if take_b {
        assert mr.skip(1) == orig_b.subrange(r + 1, hr) by {};
    } else {
        assert ml.skip(1) == orig_a.subrange(l + 1, hl) by {};
    }
    merge_step_front_perm(f, ml, mr, b, take_b);
    if take_b && l < hl {
        seq_sorted_subrange_zero::<T, L>(orig_a, l, hl);
        merge_step_front_stable::<T, L>(less, f, ml, mr, b);
        seq_stable_less_trans::<T, L>(
            f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_lo_get<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, out_lo, l, hl, r, hr)
    ensures out_lo > d0 && l < hl ==> !L::lt_spec(&orig_a[l], &d[out_lo - 1])
    ensures out_lo > d0 && r < hr ==> !L::lt_spec(&orig_b[r], &d[out_lo - 1])
{}

lemma merge_hi_get<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d, d0, out_hi, l, hl, r, hr)
    ensures out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d[out_hi], &orig_a[hl - 1])
    ensures out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d[out_hi], &orig_b[hr - 1])
{}

lemma merge_step_front_lo<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l])
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d0_s[out_hi], &orig_a[hl - 1])
    requires out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d0_s[out_hi], &orig_b[hr - 1])
    ensures merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
    ensures out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d1_s[out_hi], &d1_s[out_lo])
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let end = d0 + la + lb;
    if take_b {
        if l < hl {
            less.lt_irrefl(&orig_b[r]);
            if L::lt_spec(&orig_a[l], &orig_b[r]) {
                less.lt_trans(&orig_b[r], &orig_a[l], &orig_b[r]);
            }
        }
        if r + 1 < hr {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, r, r + 1);
        }
        if out_hi < end {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, r, hr - 1);
            less.lt_neg_trans(&d1_s[out_hi], &orig_b[hr - 1], &orig_b[r]);
        }
    } else {
        if l + 1 < hl {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, l, l + 1);
        }
        if out_hi < end {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, l, hl - 1);
            less.lt_neg_trans(&d1_s[out_hi], &orig_a[hl - 1], &orig_a[l]);
        }
    }
}

lemma merge_step_front_hi<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr)
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{}

lemma merge_step_back_perm<T>(f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>, take_a: bool)
    requires if take_a {
        ml.len() > 0
    } else {
        mr.len() > 0
    }
    ensures !take_a ==> f.concat(ml).concat(mr.take(mr.len() - 1)).concat(
        Seq::<T>::empty().push(mr[mr.len() - 1]).concat(b),
    ) == f.concat(ml).concat(mr).concat(b)
    ensures take_a && mr.len() == 0 ==> f.concat(ml.take(ml.len() - 1)).concat(mr).concat(
        Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b),
    ) == f.concat(ml).concat(mr).concat(b)
    ensures take_a ==> seq_perm(
        f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
        f.concat(ml).concat(mr).concat(b),
    )
{
    if !take_a {
        assert mr == mr.take(mr.len() - 1).concat(Seq::<T>::empty().push(mr[mr.len() - 1])) by {};
    } else if mr.len() == 0 {
        let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
        assert ml == ml.take(ml.len() - 1).concat(one) by {};
        assert f.concat(ml.take(ml.len() - 1)).concat(mr).concat(one.concat(b)) == f.concat(ml).concat(mr).concat(b) by {};
        seq_perm_refl(f.concat(ml).concat(mr).concat(b));
    } else {
        let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
        let mlp = ml.take(ml.len() - 1);
        assert ml == mlp.concat(one) by {};
        let c1 = f.concat(mlp).concat(mr).concat(one.concat(b));
        let c2 = f.concat(ml).concat(mr).concat(b);
        assert c1 == f.concat(mlp).concat(mr.concat(one)).concat(b) by {};
        assert c2 == f.concat(mlp).concat(one.concat(mr)).concat(b) by {};
        seq_perm_rotate(one, mr);
        seq_perm_sym(one.concat(mr), mr.concat(one));
        seq_perm_refl(f.concat(mlp));
        seq_perm_refl(b);
        seq_perm_concat(f.concat(mlp), mr.concat(one), f.concat(mlp), one.concat(mr));
        seq_perm_concat(f.concat(mlp).concat(mr.concat(one)), b, f.concat(mlp).concat(one.concat(mr)), b);
    }
}

lemma merge_step_back_stable<T, L: SortLess<T>>(less: L, f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>)
    requires L::ordered() && ml.len() > 0 && mr.len() > 0
    requires seq_sorted_range::<T, L>(mr, 0, mr.len())
    requires L::lt_spec(&mr[mr.len() - 1], &ml[ml.len() - 1])
    ensures seq_stable_less::<T, L>(
        f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
        f.concat(ml).concat(mr).concat(b),
    )
{
    let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
    let mlp = ml.take(ml.len() - 1);
    let c1 = f.concat(mlp).concat(mr).concat(one.concat(b));
    let c2 = f.concat(ml).concat(mr).concat(b);
    merge_step_back_perm(f, ml, mr, b, true);
    let mut j: int = 0;
    while j < mr.len() as int
        invariant 0 <= j && j <= mr.len()
        invariant forall q in 0..j { L::lt_spec(&mr[q], &ml[ml.len() - 1]) }
        decreases mr.len() as int - j
    {
        seq_sorted_range_pair::<T, L>(less, mr, 0, mr.len(), j, mr.len() - 1);
        if !L::lt_spec(&mr[j], &ml[ml.len() - 1]) {
            less.lt_neg_trans(&mr[mr.len() - 1], &mr[j], &ml[ml.len() - 1]);
        }
        j += 1;
    }
    assert c1 == f.concat(mlp).concat(mr.concat(one)).concat(b) by {};
    assert c2 == f.concat(mlp).concat(one.concat(mr)).concat(b) by {};
    let n = c2.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(c1, c2[q]) == seq_filter_less::<T, L>(c2, c2[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(f.concat(mlp).concat(mr.concat(one)), b, c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp), mr.concat(one), c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp).concat(one.concat(mr)), b, c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp), one.concat(mr), c2[i]);
        seq_filter_less_swap_disjoint_x::<T, L>(less, one, mr, c2[i]);
        i += 1;
    }
}

lemma merge_step_back_sorted<T, L: SortLess<T>>(
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    end: int,
    picked: T,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= end && end <= d0_s.len()
    requires d1_s == d0_s.update(out_hi - 1, picked)
    requires seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(d0_s, out_hi, end)
    requires out_hi < end ==> !L::lt_spec(&d0_s[out_hi], &picked)
    ensures seq_sorted_range::<T, L>(d1_s, d0, out_lo) && seq_sorted_range::<T, L>(d1_s, out_hi - 1, end)
{
    assert forall q in d0..out_lo { d1_s[q] == d0_s[q] } by {};
    assert d1_s[out_hi - 1] == picked by {};
    assert forall q in out_hi..end { d1_s[q] == d0_s[q] } by {};
}

lemma merge_step_back_perm_state<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_a {
        orig_a[hl - 1]
    } else {
        orig_b[hr - 1]
    };

    assert d1_s.subrange(d0, out_lo) == f && d1_s.subrange(out_hi - 1, d0 + la + lb) == Seq::<T>::empty().push(picked).concat(
        b,
    ) by {};
    if take_a {
        assert ml.take(ml.len() - 1) == orig_a.subrange(l, hl - 1) by {};
    } else {
        assert mr.take(mr.len() - 1) == orig_b.subrange(r, hr - 1) by {};
    }
    merge_step_back_perm(f, ml, mr, b, take_a);
    if take_a && r < hr {
        seq_perm_trans(
            f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_back_stable_state<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1])
    requires merge_stable::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_a {
        orig_a[hl - 1]
    } else {
        orig_b[hr - 1]
    };

    assert d1_s.subrange(d0, out_lo) == f && d1_s.subrange(out_hi - 1, d0 + la + lb) == Seq::<T>::empty().push(picked).concat(
        b,
    ) by {};
    if take_a {
        assert ml.take(ml.len() - 1) == orig_a.subrange(l, hl - 1) by {};
    } else {
        assert mr.take(mr.len() - 1) == orig_b.subrange(r, hr - 1) by {};
    }
    merge_step_back_perm(f, ml, mr, b, take_a);
    if take_a && r < hr {
        seq_sorted_subrange_zero::<T, L>(orig_b, r, hr);
        merge_step_back_stable::<T, L>(less, f, ml, mr, b);
        seq_stable_less_trans::<T, L>(
            f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_back_hi<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1])
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    if take_a {
        if r < hr {
            less.lt_irrefl(&orig_b[hr - 1]);
            if L::lt_spec(&orig_a[hl - 1], &orig_b[hr - 1]) {
                less.lt_trans(&orig_b[hr - 1], &orig_a[hl - 1], &orig_b[hr - 1]);
            }
        }
        if l < hl - 1 {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, hl - 2, hl - 1);
        }
    } else {
        if r < hr - 1 {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, hr - 2, hr - 1);
        }
    }
}

lemma merge_step_back_lo<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr)
    ensures merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
    ensures out_lo > d0 ==> !L::lt_spec(&d1_s[out_hi - 1], &d1_s[out_lo - 1])
{
    if out_lo > d0 {
        if take_a {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, orig_a.len(), l, hl - 1);
            less.lt_neg_trans(&orig_a[hl - 1], &orig_a[l], &d1_s[out_lo - 1]);
        } else {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, orig_b.len(), r, hr - 1);
            less.lt_neg_trans(&orig_b[hr - 1], &orig_b[r], &d1_s[out_lo - 1]);
        }
    }
}

lemma merge_finish_concat_eq<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()) == d_pre.subrange(d0, out_lo).concat(
        orig_a.subrange(l, hl),
    ).concat(orig_b.subrange(r, hr)).concat(d_pre.subrange(out_hi, d0 + orig_a.len() + orig_b.len()))
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let end = d0 + la + lb;
    let f = d_pre.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d_pre.subrange(out_hi, end);
    let lhs = d_fin.subrange(d0, end);
    let rhs = f.concat(ml).concat(mr).concat(b);
    let mut q: int = 0;
    while q < la + lb
        invariant 0 <= q && q <= la + lb
        invariant forall k in 0..q { lhs[k] == rhs[k] }
        decreases la + lb - q
    {
        assert lhs[q] == d_fin[d0 + q] by {};
        if d0 + q < out_lo {
            assert rhs[q] == f[q] && f[q] == d_pre[d0 + q] by {};
        } else if d0 + q < out_lo + (hl - l) {
            let off = d0 + q - out_lo;
            assert rhs[q] == ml[off] && ml[off] == orig_a[l + off] by {};
        } else if d0 + q < out_hi {
            let off = d0 + q - (out_lo + (hl - l));
            assert rhs[q] == mr[off] && mr[off] == orig_b[r + off] by {};
        } else {
            let off = d0 + q - out_hi;
            assert rhs[q] == b[off] && b[off] == d_pre[out_hi + off] by {};
        }
        q += 1;
    }
    assert lhs.len() == la + lb && rhs.len() == la + lb by {};
}

lemma merge_finish_sorted<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    requires seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    )
    requires out_lo > d0 && l < hl ==> !L::lt_spec(&orig_a[l], &d_pre[out_lo - 1])
    requires out_lo > d0 && r < hr ==> !L::lt_spec(&orig_b[r], &d_pre[out_lo - 1])
    requires out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(
        &d_pre[out_hi],
        &d_pre[out_lo - 1],
    )
    requires out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d_pre[out_hi], &orig_a[hl - 1])
    requires out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d_pre[out_hi], &orig_b[hr - 1])
    ensures seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
{
    let end = d0 + orig_a.len() + orig_b.len();
    let mut i = d0;
    while i < end - 1
        invariant d0 <= i && (end - 1 < d0 || i <= end - 1)
        invariant forall k in d0..i { !L::lt_spec(&d_fin[k + 1], &d_fin[k]) }
        decreases end - i
    {
        if i + 1 < out_lo {
            assert d_fin[i] == d_pre[i] && d_fin[i + 1] == d_pre[i + 1] by {};
        } else if i >= out_hi {
            assert d_fin[i] == d_pre[i] && d_fin[i + 1] == d_pre[i + 1] by {};
        } else if i + 1 == out_lo {
            assert d_fin[i] == d_pre[out_lo - 1] by {};
            if out_lo < out_hi {
                if l < hl {
                    assert d_fin[out_lo] == orig_a[l] by {};
                } else {
                    assert d_fin[out_lo] == orig_b[r] by {};
                }
            } else {
                assert d_fin[out_hi] == d_pre[out_hi] by {};
            }
        } else if i + 1 == out_hi {
            assert d_fin[out_hi] == d_pre[out_hi] by {};
            if l < hl {
                assert d_fin[i] == orig_a[hl - 1] by {};
            } else {
                assert d_fin[i] == orig_b[hr - 1] by {};
            }
        } else {
            if l < hl {
                assert d_fin[i] == orig_a[l + (i - out_lo)] && d_fin[i + 1] == orig_a[l + (i - out_lo) + 1] by {};
            } else {
                assert l == hl && out_lo + (hl - l) == out_lo && d_fin[i] == orig_b[r + (i - out_lo)] && d_fin[i + 1] == orig_b[r + (i - out_lo) + 1] by {};
            }
        }
        i += 1;
    }
}

pub(package) lemma merge_finish_perm<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires merge_perm(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_perm(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
{
    merge_finish_concat_eq(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

pub(package) lemma merge_finish_stable<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires merge_stable::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_stable_less::<T, L>(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
{
    merge_finish_concat_eq(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

pub(package) lemma merge_finish_ord<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    )
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr)
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_hi, l, hl, r, hr)
    requires out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(
        &d_pre[out_hi],
        &d_pre[out_lo - 1],
    )
    requires seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
{
    merge_lo_get::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr);
    merge_hi_get::<T, L>(orig_a, orig_b, d_pre, d0, out_hi, l, hl, r, hr);
    merge_finish_sorted::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

lemma merge_step_front_cf<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
    ordered_ok: bool,
)
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d0_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d0_s[out_hi], &d0_s[out_lo - 1]))
    requires cell_free::<T>() ==> d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len()) && (l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l]))
    ensures cell_free::<T>() ==> merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
    ensures cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && seq_sorted_range::<T, L>(d1_s, d0, out_lo + 1) && seq_sorted_range::<T, L>(
        d1_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && (out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d1_s[out_hi], &d1_s[out_lo]))
{
    if cell_free::<T>() {
        merge_step_front_perm_state(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
        if ordered_ok {
            let picked = if take_b {
                orig_b[r]
            } else {
                orig_a[l]
            };
            merge_step_front_stable_state::<T, L>(
                less,
                orig_a,
                orig_b,
                d0_s,
                d1_s,
                d0,
                out_lo,
                out_hi,
                l,
                hl,
                r,
                hr,
                take_b,
            );
            merge_lo_get::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr);
            merge_hi_get::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr);
            merge_step_front_sorted::<T, L>(d0_s, d1_s, d0, out_lo, out_hi, d0 + orig_a.len() + orig_b.len(), picked);
            merge_step_front_lo::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
            merge_step_front_hi::<T, L>(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
        }
    }
}

lemma merge_step_back_cf<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
    ordered_ok: bool,
)
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d0_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d0_s[out_hi], &d0_s[out_lo - 1]))
    requires cell_free::<T>() ==> d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len()) && (l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1]))
    ensures cell_free::<T>() ==> merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
    ensures cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && seq_sorted_range::<T, L>(d1_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d1_s,
        out_hi - 1,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && (out_lo > d0 ==> !L::lt_spec(&d1_s[out_hi - 1], &d1_s[out_lo - 1]))
{
    if cell_free::<T>() {
        merge_step_back_perm_state(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
        if ordered_ok {
            let picked = if take_a {
                orig_a[hl - 1]
            } else {
                orig_b[hr - 1]
            };
            merge_step_back_stable_state::<T, L>(
                less,
                orig_a,
                orig_b,
                d0_s,
                d1_s,
                d0,
                out_lo,
                out_hi,
                l,
                hl,
                r,
                hr,
                take_a,
            );
            merge_hi_get::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr);
            merge_step_back_sorted::<T, L>(d0_s, d1_s, d0, out_lo, out_hi, d0 + orig_a.len() + orig_b.len(), picked);
            merge_step_back_hi::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
            merge_step_back_lo::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
        }
    }
}

lemma merge_finish_cf<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    ordered_ok: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d_pre,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d_pre,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d_pre[out_hi], &d_pre[out_lo - 1]))
    requires cell_free::<T>() ==> d_fin.len() == d_pre.len()
    requires cell_free::<T>() ==> forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires cell_free::<T>() ==> forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires cell_free::<T>() ==> forall k in out_lo + (hl - l)..out_hi {
        d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))]
    }
    requires cell_free::<T>() ==> forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    requires cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len())
    ensures cell_free::<T>() ==> seq_perm(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
    ensures cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
    ensures cell_free::<T>() && ordered_ok ==> seq_stable_less::<T, L>(
        d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()),
        orig_a.concat(orig_b),
    )
{
    if cell_free::<T>() {
        merge_finish_perm(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
        if ordered_ok {
            merge_finish_stable::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
            merge_finish_ord::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
        }
    }
}

lemma merge_eq_outside_step_cf<T>(d0_s: Seq<T>, d1_s: Seq<T>, s0: Seq<T>, a: int, b: int, idx: int, val: T)
    requires 0 <= a && a <= idx && idx < b && b <= d0_s.len() && s0.len() == d0_s.len()
    requires cell_free::<T>() ==> seq_eq_outside(d0_s, s0, a, b) && d1_s == d0_s.update(idx, val)
    ensures cell_free::<T>() ==> seq_eq_outside(d1_s, s0, a, b)
{
    if cell_free::<T>() {
        seq_eq_outside_update(d0_s, s0, a, b, idx, val);
    }
}

@always_inline
pub(package) const fn slice_copy_one<T>(dst: []mut T, di: usize, src: []mut T, si: usize)
    requires di < dst.len() && si < src.len() && sizeof(T) > 0
    ensures dst.view() == old(dst.view()).update(di as int, src.view()[si as int])
    ensures src.view() == old(src.view())
    panics if false
{
    unsafe {
        memcpy(dst.ptr + di, src.ptr + si, sizeof(T));
    }
}

@always_inline
const fn slice_move_one<T>(v: []mut T, di: usize, si: usize)
    requires di < v.len() && si < v.len() && sizeof(T) > 0
    ensures v.view() == old(v.view()).update(di as int, old(v.view())[si as int])
    panics if false
{
    unsafe {
        memmove(v.ptr + di, v.ptr + si, sizeof(T));
    }
}

lemma seq_sorted_subrange_zero<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires seq_sorted_range::<T, L>(s, lo, hi)
    ensures seq_sorted_range::<T, L>(s.subrange(lo, hi), 0, hi - lo)
{
    let sub = s.subrange(lo, hi);
    let mut i: int = 0;
    while i < hi - lo - 1
        invariant 0 <= i && (hi - lo - 1 < 0 || i <= hi - lo - 1)
        invariant forall q in 0..i { !L::lt_spec(&sub[q + 1], &sub[q]) }
        decreases hi - lo - i
    {
        assert sub[i] == s[lo + i] && sub[i + 1] == s[lo + i + 1] by {};
        i += 1;
    }
}

// Out-of-place linear stable merge of sorted runs `v[a..m]` and `v[m..b]` into scratch `d[0..b - a]`.
// Ties take from the left run first to preserve stability.
fn stable_merge_linear<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, d: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, d.view(), 0, ord_ok);
    let mut l: usize = 0;
    let mut r: usize = 0;
    let mut out: usize = 0;
    while l < la && r < lb
        invariant l <= la && r <= lb && out == l + r
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out as int) && seq_sorted_range::<T, L>(
            d.view(),
            (la + lb) as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out as int, l as int, la as int, r as int, lb as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, (la + lb) as int, l as int, la as int, r as int, lb as int)
        decreases (la - l) as int + (lb - r) as int
    {
        let take_b = less.lt(&unsafe v.ptr[m + r], &unsafe v.ptr[a + l]);
        let src_i = if take_b {
            m + r
        } else {
            a + l
        };
        ghost let d_pre = d.view();
        slice_copy_one(d, out, v, src_i);
        merge_step_front_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
            take_b,
            ord_ok,
        );
        r += take_b as usize;
        l += (!take_b) as usize;
        out += 1;
    }
    ghost let d_mid = d.view();
    if l < la {
        slice_copy(d, out, v, a + l, la - l);
    } else {
        slice_copy(d, out, v, m + r, lb - r);
    }
    merge_finish_cf::<T, L>(
        orig_a,
        orig_b,
        d_mid,
        d.view(),
        0,
        out as int,
        (la + lb) as int,
        l as int,
        la as int,
        r as int,
        lb as int,
        ord_ok,
    );
}

// Branchless front step of bidirectional stable merge: compares `v[a + l]` vs `v[m + r]` and writes
// the smaller element to `d[out_lo]`, returning true if taken from the left run (`<=` keeps stability).
@always_inline
fn stable_merge_bidir_front<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo: usize,
    out_hi: usize,
    l: usize,
    hl: usize,
    r: usize,
    hr: usize,
    less: L,
) bool
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires out_lo < out_hi && out_hi <= b - a && l < m - a && hl <= m - a && r < b - m && hr <= b - m
    requires cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) && l <= hl && r <= hr ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && (out_lo > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int - 1]))
    ensures |take_b| v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures |take_b| cell_free::<T>() ==> v.view() == old(v.view())
    ensures |take_b| cell_free::<T>() && l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr ==> merge_perm(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    )
    ensures |take_b| cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) && l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr ==> merge_stable::<
        T,
        L
    >(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int + 1) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && (out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int]))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let take_b = less.lt(&unsafe v.ptr[m + r], &unsafe v.ptr[a + l]);
    let src_lo = if take_b {
        m + r
    } else {
        a + l
    };
    ghost let d_pre = d.view();
    slice_copy_one(d, out_lo, v, src_lo);
    if l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr {
        merge_step_front_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            take_b,
            ord_ok,
        );
    }
    return take_b;
}

// Branchless back step of bidirectional stable merge: compares `v[a + hl - 1]` vs `v[m + hr - 1]`
// and writes the larger element to `d[out_hi - 1]`, returning true if taken from the right run (`>=` keeps stability).
@always_inline
fn stable_merge_bidir_back<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo: usize,
    out_hi: usize,
    l: usize,
    hl: usize,
    r: usize,
    hr: usize,
    less: L,
) bool
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires out_lo < out_hi && out_hi <= b - a && l <= m - a && hl > 0 && hl <= m - a && r <= b - m && hr > 0 && hr <= b - m
    requires cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) && l <= hl && r <= hr ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && (out_lo > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int - 1]))
    ensures |take_a| v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures |take_a| cell_free::<T>() ==> v.view() == old(v.view())
    ensures |take_a| cell_free::<T>() && l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize ==> merge_perm(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    )
    ensures |take_a| cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) && l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize ==> merge_stable::<
        T,
        L
    >(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int - 1,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && merge_hi_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && (out_lo > 0 ==> !L::lt_spec(&d.view()[out_hi as int - 1], &d.view()[out_lo as int - 1]))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let take_a = less.lt(&unsafe v.ptr[m + hr - 1], &unsafe v.ptr[a + hl - 1]);
    let src_hi = if take_a {
        a + hl - 1
    } else {
        m + hr - 1
    };
    ghost let d_pre = d.view();
    slice_copy_one(d, out_hi - 1, v, src_hi);
    if l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize {
        merge_step_back_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            take_a,
            ord_ok,
        );
    }
    return take_a;
}

// Finish the remaining middle window `[out_lo0, out_hi)` of a bidirectional merge once the front
// and back cursors stop advancing in pairs, draining whichever run tail remains.
@always_inline
fn stable_merge_bidir_tail<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo0: usize,
    out_hi: usize,
    l0: usize,
    hl: usize,
    r0: usize,
    hr: usize,
    less: L,
)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires l0 <= hl && hl <= m - a && r0 <= hr && hr <= b - m
    requires out_lo0 == l0 + r0 && out_lo0 <= out_hi && out_hi <= b - a && b - a - out_hi == m - a - hl + (b - m - hr)
    requires cell_free::<T>() ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo0 as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && (out_lo0 > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo0 as int - 1]))
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    let mut l = l0;
    let mut r = r0;
    let mut out_lo = out_lo0;
    while l < hl && r < hr
        invariant l <= hl && hl <= la && r <= hr && hr <= lb
        invariant out_lo == l + r && out_lo <= out_hi && out_hi <= la + lb && la + lb - out_hi == la - hl + (lb - hr)
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
            d.view(),
            out_hi as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out_lo as int, l as int, hl as int, r as int, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, out_hi as int, l as int, hl as int, r as int, hr as int) && (out_lo > 0 && out_hi < la + lb ==> !L::lt_spec(
            &d.view()[out_hi as int],
            &d.view()[out_lo as int - 1],
        ))
        decreases (hl - l) as int + (hr - r) as int
    {
        let take_b = stable_merge_bidir_front(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        r += take_b as usize;
        l += (!take_b) as usize;
        out_lo += 1;
    }
    ghost let d_mid = d.view();
    if l < hl {
        slice_copy(d, out_lo, v, a + l, hl - l);
        merge_finish_cf::<T, L>(
            orig_a,
            orig_b,
            d_mid,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            ord_ok,
        );
    } else {
        slice_copy(d, out_lo, v, m + r, hr - r);
        merge_finish_cf::<T, L>(
            orig_a,
            orig_b,
            d_mid,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            ord_ok,
        );
    }
}

pub(package) fn stable_merge_bidir<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, d: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    let la = m - a;
    let lb = b - m;
    let k = la.min(lb);
    merge_state_init::<T, L>(orig_a, orig_b, d.view(), 0, ord_ok);
    let mut l: usize = 0;
    let mut r: usize = 0;
    let mut out_lo: usize = 0;
    let mut hl = la;
    let mut hr = lb;
    let mut out_hi = la + lb;
    let mut step: usize = 0;
    while step < k
        invariant step <= k && k <= la && k <= lb
        invariant l <= step && r <= step && out_lo == step && l + r == step
        invariant hl <= la && hr <= lb && la - hl <= step && lb - hr <= step && out_hi == la + lb - step && la - hl + (lb - hr) == step
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok && l <= hl && r <= hr ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
            d.view(),
            out_hi as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out_lo as int, l as int, hl as int, r as int, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, out_hi as int, l as int, hl as int, r as int, hr as int) && (out_lo > 0 && out_hi < la + lb ==> !L::lt_spec(
            &d.view()[out_hi as int],
            &d.view()[out_lo as int - 1],
        ))
        decreases k as int - step as int
    {
        let take_b = stable_merge_bidir_front(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        l += (!take_b) as usize;
        r += take_b as usize;
        out_lo += 1;
        let take_a = stable_merge_bidir_back(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        out_hi -= 1;
        hl -= take_a as usize;
        hr -= (!take_a) as usize;
        step += 1;
    }
    if l > hl || r > hr {
        stable_merge_linear(v, a, m, b, d, less);
        return;
    }
    stable_merge_bidir_tail(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
}

// Stable merge of `v[a..m]` and `v[m..b]` when the left run fits in `buf` (`m - a <= b - m`):
// copies `v[a..m]` into `buf`, then merges forward into `v[a..b]` without overwriting unread elements.
fn stable_merge_slice_left<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && m - a <= b - m && m - a <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, s0, a as int, ord_ok);
    seq_eq_outside_refl(s0, a as int, b as int);
    slice_copy(buf, 0, v, a, la);
    ghost let b0 = buf.view();
    let mut out = a;
    let mut l: usize = 0;
    let mut r: usize = 0;
    while l < la && r < lb
        invariant l <= la && r <= lb && out == a + l + r && out <= m + r
        invariant v.view().len() == s0.len() && buf.view().len() == b0.len()
        invariant cell_free::<T>() ==> buf.view() == b0
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, a as int, b as int)
        invariant cell_free::<T>() ==> forall q in (m + r) as int..b as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            b as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            b as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && seq_sorted_range::<T, L>(v.view(), a as int, out as int) && seq_sorted_range::<T, L>(
            v.view(),
            b as int,
            b as int,
        ) && merge_lo_ok::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && merge_hi_ok::<T, L>(orig_a, orig_b, v.view(), a as int, b as int, l as int, la as int, r as int, lb as int)
        decreases (la - l) as int + (lb - r) as int
    {
        let take_r = less.lt(&unsafe v.ptr[m + r], &unsafe buf.ptr[l]);
        ghost let v_pre = v.view();
        if take_r {
            slice_move_one(v, out, m + r);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_b[r as int]);
            merge_step_front_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                out as int,
                b as int,
                l as int,
                la as int,
                r as int,
                lb as int,
                true,
                ord_ok,
            );
            r += 1;
        } else {
            slice_copy_one(v, out, buf, l);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_a[l as int]);
            merge_step_front_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                out as int,
                b as int,
                l as int,
                la as int,
                r as int,
                lb as int,
                false,
                ord_ok,
            );
            l += 1;
        }
        out += 1;
    }
    ghost let v_mid = v.view();
    slice_copy(v, out, buf, l, la - l);
    merge_slice_finish_cf::<T, L>(
        less,
        s0,
        orig_a,
        orig_b,
        v_mid,
        v.view(),
        a as int,
        b as int,
        out as int,
        b as int,
        l as int,
        la as int,
        r as int,
        lb as int,
        ord_ok,
    );
}

// Stable merge of `v[a..m]` and `v[m..b]` when the right run fits in `buf` (`b - m < m - a`):
// copies `v[m..b]` into `buf`, then merges backward from `b` down to `a` so unread left elements stay intact.
fn stable_merge_slice_right<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - m < m - a && b - m <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, s0, a as int, ord_ok);
    seq_eq_outside_refl(s0, a as int, b as int);
    slice_copy(buf, 0, v, m, lb);
    ghost let b0 = buf.view();
    let mut out = b;
    let mut hl = la;
    let mut hr = lb;
    while hl > 0 && hr > 0
        invariant hl <= la && hr <= lb && out == a + hl + hr && a + hl <= out
        invariant v.view().len() == s0.len() && buf.view().len() == b0.len()
        invariant cell_free::<T>() ==> buf.view() == b0
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, a as int, b as int)
        invariant cell_free::<T>() ==> forall q in a as int..(a + hl) as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            a as int,
            out as int,
            0,
            hl as int,
            0,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            a as int,
            out as int,
            0,
            hl as int,
            0,
            hr as int,
        ) && seq_sorted_range::<T, L>(v.view(), a as int, a as int) && seq_sorted_range::<T, L>(
            v.view(),
            out as int,
            b as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, v.view(), a as int, a as int, 0, hl as int, 0, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, v.view(), a as int, out as int, 0, hl as int, 0, hr as int)
        decreases hl as int + hr as int
    {
        let take_l = less.lt(&unsafe buf.ptr[hr - 1], &unsafe v.ptr[a + hl - 1]);
        out -= 1;
        ghost let v_pre = v.view();
        if take_l {
            slice_move_one(v, out, a + hl - 1);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_a[hl as int - 1]);
            merge_step_back_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                a as int,
                out as int + 1,
                0,
                hl as int,
                0,
                hr as int,
                true,
                ord_ok,
            );
            hl -= 1;
        } else {
            slice_copy_one(v, out, buf, hr - 1);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_b[hr as int - 1]);
            merge_step_back_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                a as int,
                out as int + 1,
                0,
                hl as int,
                0,
                hr as int,
                false,
                ord_ok,
            );
            hr -= 1;
        }
    }
    ghost let v_mid = v.view();
    slice_copy(v, a + hl, buf, 0, hr);
    merge_slice_finish_cf::<T, L>(
        less,
        s0,
        orig_a,
        orig_b,
        v_mid,
        v.view(),
        a as int,
        b as int,
        a as int,
        out as int,
        0,
        hl as int,
        0,
        hr as int,
        ord_ok,
    );
}

@noinline
pub(package) fn stable_merge_slice<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && (m - a).min(b - m) <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    if m - a <= b - m {
        stable_merge_slice_left(v, a, m, b, buf, less);
    } else {
        stable_merge_slice_right(v, a, m, b, buf, less);
    }
}
