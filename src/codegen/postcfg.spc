// Shared post-emission CFG layout, branch threading, and tail-merging solvers (`codegen::postcfg`).
// Both ARM64 (`target::a64gen`) and x86-64 (`target::x64gen`) build thin ISA adapters over these
// target-independent algorithms:
//   1. `resolve_fwd`: bounded forwarding-jump threading with cycle guard.
//   2. `plan_order`: zone-by-zone greedy hot-edge trace chaining (prefers `in_deg == 0` heads and
//      chains `jmp T` / `jcc T1; jmp T2` into fallthroughs so unconditional jumps elide and
//      conditional branches invert cleanly).
//   3. `TailPool`: deterministic bucket + canonical-candidate grouping for within-function tail
//      merging (prefers fallthrough predecessors as canonical targets, zero hash-order leakage).

pub(package) const NONE: u32 = 0xFFFFFFFF;
pub(package) const TAIL_END: u32 = 0x3FFFFFFF;

/// Follow an empty-jump forwarding table `fwd` (`fwd[x] != NONE` means position/block `x` is a sole
/// unconditional jump to `fwd[x]`) for up to 16 hops with cycle protection.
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

/// Deterministic hash-mix of a tail-merge bucket key `(tkey, op_word, rel_sym)`.
pub(package) const fn tail_bkey(tkey: u64, op_word: u64, rel_sym: u64) u64 {
    return tkey.wrapping_mul(0x9E3779B97F4A7C15u64) ^ op_word.wrapping_mul(0xBF58476D1CE4E5B9u64) ^ rel_sym.wrapping_mul(
        0x94D049BB133111EBu64,
    );
}

/// Append one tail-merge candidate to pooled bucket lists (`c_info`, `c_tkey`, `buckets`).
/// `c_info` packs `(end << 32) | (is_fall << 31) | next_idx (30b; TAIL_END = none)`.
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

/// Zone-by-zone greedy trace-chaining block orderer (`0..nc` split across up to 3 zones `0, 1, 2`).
/// Keeps entry chain `0` first in its zone, `pin_first_z1` first in zone 1 (when != NONE), and
/// `pin_last` last overall (when `< nc`). Extends each trace along `succ1` (unconditional jump
/// target) then `succ2` (conditional-branch target after inversion) within `max_jump` units,
/// starting new traces from `in_deg == 0 && !has_pred2` heads first.
/// Writes the permutation into `order` and returns `true` iff `order` differs from `0..nc`.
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
