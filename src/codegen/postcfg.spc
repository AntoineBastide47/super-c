// Target-independent post-emission CFG layout, jump-forwarding, and tail-merging helpers shared by
// ARM64 (`target::a64gen`) and x86-64 (`target::x64gen`). Operates on dense block/chunk indices
// with caller-owned scratch vectors; all tie-breaks are index-ordered so emission is deterministic.

pub(package) const NONE: u32 = 0xFFFFFFFF;
pub(package) const TAIL_END: u32 = 0x3FFFFFFF;

/// Follow empty-jump forwarding chain `fwd` (`NONE` terminates) for at most 16 hops with cycle guard.
pub(package) const fn resolve_fwd(fwd: []u32, start: u32) u32 {
    let mut cur = start;
    let n = fwd.len() as u32;
    for _ in 0..16u32 {
        if cur >= n {
            break;
        }
        let nxt = fwd[cur as usize];
        if nxt == NONE || nxt == cur || nxt == start {
            break;
        }
        cur = nxt;
    }
    return cur;
}

pub(package) const fn tail_bkey(tkey: u64, op_word: u64, rel_sym: u64) u64 {
    return tkey.wrapping_mul(0x9E3779B97F4A7C15u64) ^ op_word.wrapping_mul(0xBF58476D1CE4E5B9u64) ^ rel_sym.wrapping_mul(
        0x94D049BB133111EBu64,
    );
}

/// Push a tail-merge candidate onto bucket `bkey`, packing `c_info` as
/// `(end << 32) | (is_fall << 31) | next_idx` (30-bit chain, `TAIL_END` = end). Drops entries past `TAIL_END`.
pub(package) fn tail_push(
    c_info: &mut Vector<u64>,
    c_tkey: &mut Vector<u64>,
    buckets: &mut Map<u64, u32>,
    bkey: u64,
    tkey: u64,
    end: u32,
    is_fall: bool,
) {
    let id = c_info.len() as u32;
    if id >= TAIL_END {
        return;
    }
    let head = switch buckets.get(&bkey) {
        Some(x) => *x,
        None => TAIL_END,
    };
    let fbit = if is_fall {
        1u64 << 31
    } else {
        0u64
    };
    c_info.push(end as u64 << 32 | fbit | head as u64);
    c_tkey.push(tkey);
    buckets.insert(bkey, id);
}

/// Greedy zone-by-zone (zones 0..3) trace-chaining orderer over `0..nc` within `max_jump` reach.
/// Pins chunk 0 first in zone 0, `pin_first_z1` first in zone 1 (if `!= NONE`), and `pin_last` last
/// overall (if `< nc`). Writes the permutation to `order` and returns true iff it differs from `0..nc`.
pub(package) fn plan_order(
    nc: usize,
    c_lo: []u32,
    c_zone: []u8,
    succ1: []u32,
    succ2: []u32,
    in_deg0: []u32,
    has_pred2: []bool,
    pin_first_z1: u32,
    pin_last: usize,
    max_jump: i64,
    placed: &mut Vector<bool>,
    in_deg: &mut Vector<u32>,
    order: &mut Vector<u32>,
) bool {
    placed.truncate(0);
    placed.reserve(nc);
    for _ in 0..nc {
        placed.push(false);
    }
    in_deg.truncate(0);
    in_deg.extend_from_slice(in_deg0);
    order.truncate(0);
    order.reserve(nc);
    if pin_last < nc {
        placed[pin_last] = true;
    }
    for z in 0..3u8 {
        let mut z_lo: usize = nc;
        let mut z_hi: usize = 0;
        for c in 0..nc {
            if c_zone[c] == z {
                if z_lo == nc {
                    z_lo = c;
                }
                z_hi = c + 1;
            }
        }
        if z_lo == nc {
            continue;
        }
        let mut cur: usize = nc;
        let z_start = if z_lo == 0 {
            0usize
        } else if z == 1 && pin_first_z1 != NONE && pin_first_z1 as usize < nc {
            pin_first_z1 as usize
        } else {
            nc
        };
        if z_start < nc && !placed[z_start] {
            cur = z_start;
            placed[cur] = true;
            order.push(cur as u32);
            if succ1[cur] != NONE {
                in_deg[succ1[cur] as usize] = in_deg[succ1[cur] as usize].saturating_sub(1);
            }
        }
        let z_cnt = z_hi - z_lo;
        for _ in 0..z_cnt {
            let mut pick: usize = nc;
            if cur < nc {
                let cur_lo = c_lo[cur] as i64;
                let s1 = succ1[cur];
                if s1 != NONE && !placed[s1 as usize] {
                    let d1 = c_lo[s1 as usize] as i64 - cur_lo;
                    if d1 <= max_jump && d1 >= -max_jump {
                        pick = s1 as usize;
                    }
                }
                if pick == nc {
                    let s2 = succ2[cur];
                    if s2 != NONE && !placed[s2 as usize] {
                        let d2 = c_lo[s2 as usize] as i64 - cur_lo;
                        if d2 <= max_jump && d2 >= -max_jump {
                            pick = s2 as usize;
                        }
                    }
                }
            }
            if pick == nc {
                let mut head2: usize = nc;
                let mut fallback: usize = nc;
                for c in z_lo..z_hi {
                    if !placed[c] && c_zone[c] == z {
                        if fallback == nc {
                            fallback = c;
                        }
                        if in_deg[c] == 0 {
                            if !has_pred2[c] {
                                pick = c;
                                break;
                            }
                            if head2 == nc {
                                head2 = c;
                            }
                        }
                    }
                }
                if pick == nc {
                    pick = if head2 != nc {
                        head2
                    } else {
                        fallback
                    };
                }
            }
            if pick == nc {
                break;
            }
            placed[pick] = true;
            order.push(pick as u32);
            if succ1[pick] != NONE {
                in_deg[succ1[pick] as usize] = in_deg[succ1[pick] as usize].saturating_sub(1);
            }
            cur = pick;
        }
    }
    if pin_last < nc {
        order.push(pin_last as u32);
    }
    if order.len() != nc {
        return false;
    }
    for i in 0..nc {
        if order[i] as usize != i {
            return true;
        }
    }
    return false;
}
