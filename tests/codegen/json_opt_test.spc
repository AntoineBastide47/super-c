// Regression tests for `&mut` noalias field promotion/hoisting across cold and
// non-aliasing calls, plus interior window bounds-check elimination (BCE).
import std::fs as sfs;
import std::json::ondemand;
import std::platform::env;
import std::platform::fs as pfs;
import std::platform::process;

// --- Part 1: `&mut` noalias load/store promotion and hoisting ---

struct MiniCursor {
    pub p: *const u8,
    pub n: usize,
    pub pos: usize,
    pub ubuf: *mut u8,
    pub upos: usize,
}

@noinline
const fn hot_non_aliasing_hash(p: *const u8, off: usize, n: usize) u64 {
    if off >= n {
        return 0;
    }
    unsafe {
        return (*(p + off)) as u64 * 131 + (n - off) as u64;
    }
}

@noinline
@cold
const fn cold_resync_cursor(cur: &mut MiniCursor) u64 {
    // Advances `pos` by 2 and shrinks `n` by 1 to verify BOTH pre-call write-back
    // of `cur.pos` AND post-call reload of `cur.pos`/`cur.n`.
    if cur.pos + 2 <= cur.n {
        cur.pos += 2;
    } else {
        cur.pos = cur.n;
    }
    if cur.n > cur.pos {
        cur.n -= 1;
    }
    return cur.pos as u64 * 17;
}

@noinline
const fn scan_mini_cursor(cur: &mut MiniCursor, ucap: usize) u64 {
    let mut acc: u64 = 0;
    while cur.pos < cur.n {
        let b: u8 = unsafe {
            *(cur.p + cur.pos)
        };
        if unlikely(b == b'!') {
            acc = acc.wrapping_add(cold_resync_cursor(cur));
            continue;
        }
        if cur.upos < ucap {
            unsafe {
                *(cur.ubuf + cur.upos) = b;
            }
            cur.upos += 1;
        }
        acc = acc.wrapping_add(hot_non_aliasing_hash(cur.p, cur.pos, cur.n));
        cur.pos += 1;
    }
    return acc;
}

@test
fn noalias_cursor_hot_and_cold_paths() {
    let mut ubuf: [u8; 32] = [0; 32];

    // Hot path only (cold call never taken).
    let src1 = "abcdefgh";
    let mut c1 = MiniCursor { p: src1.ptr(), n: src1.len(), pos: 0, ubuf: &mut ubuf[0], upos: 0 };
    let r1 = scan_mini_cursor(&mut c1, 32);
    assert_eq(c1.pos, 8usize);
    assert_eq(c1.upos, 8usize);
    assert_eq(ubuf[0], b'a');
    assert_eq(ubuf[7], b'h');
    let mut expect1: u64 = 0;
    for i in 0..8usize {
        expect1 = expect1.wrapping_add(src1[i] as u64 * 131 + (8 - i) as u64);
    }
    assert_eq(r1, expect1);

    // Cold path triggered mid-loop: verifies write-back before cold call and reload after.
    let src2 = "ab!cdefg";
    let mut c2 = MiniCursor { p: src2.ptr(), n: src2.len(), pos: 0, ubuf: &mut ubuf[0], upos: 0 };
    let r2 = scan_mini_cursor(&mut c2, 32);
    // Iter 0 ('a'): pos 0->1, hash('a', 8)
    // Iter 1 ('b'): pos 1->2, hash('b', 7)
    // Iter 2 ('!'): cold sees pos=2, n=8 -> pos=4, n=7, adds 4*17=68
    // Iter 3 ('d'): pos 4->5, hash('d', 3)
    // Iter 4 ('e'): pos 5->6, hash('e', 2)
    // Iter 5 ('f'): pos 6->7, hash('f', 1) -> loop exits because n shrank to 7.
    assert_eq(c2.pos, 7usize);
    assert_eq(c2.n, 7usize);
    assert_eq(c2.upos, 5usize);
    assert_eq(ubuf[0], b'a');
    assert_eq(ubuf[1], b'b');
    assert_eq(ubuf[2], b'd');
    assert_eq(ubuf[3], b'e');
    assert_eq(ubuf[4], b'f');
    let expect2: u64 = b'a' as u64 * 131 + 8 + (b'b' as u64 * 131 + 7) + 68 + (b'd' as u64 * 131 + 3) + (b'e' as u64 * 131 + 2) + (b'f' as u64 * 131 + 1);
    assert_eq(r2, expect2);
}

// Real `std::json::ondemand::OnDemandCursor` loop with `read_u64`, `read_f64`, `read_bool`,
// `read_str_ref` (both fast and escaped paths), and nested objects.
@noinline
fn checksum_metrics_ondemand(cur: &mut ondemand::OnDemandCursor) u64 {
    let mut sum: u64 = 0;
    if cur.expect_structural(b'[').is_err() {
        return 0;
    }
    if cur.try_consume_structural(b']') {
        return 0;
    }
    loop {
        if cur.expect_structural(b'{').is_err() {
            return sum;
        }
        if cur.try_match_key("id") {
            if let Ok(v) = cur.read_u64() {
                sum = sum.wrapping_add(v);
            }
        }
        if cur.try_match_comma_key("val") {
            if let Ok(f) = cur.read_f64() {
                sum = sum.wrapping_add((f as i64) as u64);
            }
        }
        if cur.try_match_comma_key("meta") {
            if cur.expect_structural(b'{').is_ok() {
                if cur.try_match_key("ok") {
                    if let Ok(b) = cur.read_bool() {
                        sum = sum.wrapping_add(b as u64);
                    }
                }
                if cur.try_match_comma_key("tag") {
                    if let Ok(s) = cur.read_str_ref() {
                        sum = sum.wrapping_add(s.len() as u64);
                    }
                }
                let _ = cur.expect_structural(b'}');
            }
        }
        if cur.expect_structural(b'}').is_err() {
            return sum;
        }
        if cur.try_consume_structural(b',') {
            continue;
        }
        break;
    }
    return sum;
}

@test
fn ondemand_json_cursor_end_to_end() {
    let mut parser = ondemand::OnDemandParser::new();
    let payload = "[{\"id\":10,\"val\":3.5,\"meta\":{\"ok\":true,\"tag\":\"abc\"}},  {\"id\":20,\"val\":7.25,\"meta\":{\"ok\":false,\"tag\":\"a\\nb\"}}]";
    let mut cur = parser.iterate(payload).unwrap();
    let got = checksum_metrics_ondemand(&mut cur);
    // Object 1: 10 + 3 + 1 + 3 = 17
    // Object 2: 20 + 7 + 0 + 3 ("a\nb" -> 3 bytes) = 30
    assert_eq(got, 47u64);
}

// Negative alias test: an escaping `&mut` parameter mutated through a global pointer
// MUST NOT have its fields cached across the mutating call.
struct AliasState {
    pub tag: u64,
    pub pos: u64,
}

static mut ESCAPED_STATE: *mut AliasState = null;

@noinline
fn stash_alias_ptr(st: &mut AliasState) {
    unsafe {
        ESCAPED_STATE = st;
    }
}

@noinline
fn mutate_stashed_state(delta: u64) {
    unsafe {
        if ESCAPED_STATE != null {
            (*ESCAPED_STATE).tag += delta;
            (*ESCAPED_STATE).pos += delta * 2;
        }
    }
}

@noinline
fn loop_with_escaped_mut(st: &mut AliasState, iters: u64) u64 {
    stash_alias_ptr(st);
    let mut total: u64 = 0;
    for i in 0..iters {
        st.pos += 1;
        mutate_stashed_state(i + 1);
        total += st.tag + st.pos;
    }
    return total;
}

@test
fn escaped_mut_pointer_never_cached_unsoundly() {
    let mut st = AliasState { tag: 10, pos: 0 };
    let got = loop_with_escaped_mut(&mut st, 4);
    // i=0: pos 0->1, mutate(1) -> tag=11, pos=3 -> total += 14
    // i=1: pos 3->4, mutate(2) -> tag=13, pos=8 -> total += 21 (35)
    // i=2: pos 8->9, mutate(3) -> tag=16, pos=15 -> total += 31 (66)
    // i=3: pos 15->16, mutate(4) -> tag=20, pos=24 -> total += 44 (110)
    assert_eq(st.tag, 20u64);
    assert_eq(st.pos, 24u64);
    assert_eq(got, 110u64);
    unsafe {
        ESCAPED_STATE = null;
    }
}

// Negative alias test: a hot-path callee receiving `&mut` directly and modifying fields
// MUST invalidate cached register copies.
@noinline
const fn direct_mut_callee(st: &mut AliasState, k: u64) {
    st.tag += k;
    st.pos += 3;
}

@noinline
const fn loop_with_direct_mut_callee(st: &mut AliasState, iters: u64) u64 {
    let mut total: u64 = 0;
    for i in 0..iters {
        st.pos += 1;
        direct_mut_callee(st, i + 1);
        total += st.tag + st.pos;
    }
    return total;
}

@test
fn direct_mut_callee_mutations_always_observed() {
    let mut st = AliasState { tag: 5, pos: 0 };
    let got = loop_with_direct_mut_callee(&mut st, 3);
    // i=0: pos=1 -> callee(1): tag=6, pos=4 -> total += 10
    // i=1: pos=5 -> callee(2): tag=8, pos=8 -> total += 16 (26)
    // i=2: pos=9 -> callee(3): tag=11, pos=12 -> total += 23 (49)
    assert_eq(st.tag, 11u64);
    assert_eq(st.pos, 12u64);
    assert_eq(got, 49u64);
}

// --- Part 2: Interior window-BCE (soundness + overflow/underflow edge cases) ---

@noinline
const fn win_add_checked(s: []u8, pos: usize) u64 {
    if pos + 8 <= s.len() {
        return s[pos] as u64 + s[pos + 1] as u64 + s[pos + 7] as u64;
    }
    return 0;
}

@noinline
const fn win_add_checked_wrap_idx(s: []u8, pos: usize) u64 {
    if pos + 8 <= s.len() {
        return s[pos] as u64 + s[pos.wrapping_add(1)] as u64 + s[pos.wrapping_add(7)] as u64;
    }
    return 0;
}

@noinline
const fn win_sub_checked(s: []u8, pos: usize) u64 {
    if s.len() >= 8 && pos <= s.len() - 8 {
        return s[pos] as u64 + s[pos.wrapping_add(1)] as u64 + s[pos.wrapping_add(7)] as u64;
    }
    return 0;
}

@noinline
const fn win_sub_const_pos(s: []u8) u64 {
    if s.len() >= 8 && 2 <= s.len() - 8 {
        return s[2] as u64 + s[9] as u64;
    }
    return 0;
}

@noinline
const fn win_rem_checked(s: []u8, pos: usize) u64 {
    if pos <= s.len() && s.len() - pos >= 8 {
        return s[pos] as u64 + s[pos.wrapping_add(1)] as u64 + s[pos.wrapping_add(7)] as u64;
    }
    return 0;
}

@noinline
const fn win_loop_wrap_idx(s: []u8) u64 {
    let mut pos: usize = 0;
    let mut acc: u64 = 0;
    while pos + 8 <= s.len() {
        acc = acc.wrapping_add(s[pos]);
        acc = acc.wrapping_add(s[pos.wrapping_add(1)]);
        acc = acc.wrapping_add(s[pos.wrapping_add(7)]);
        pos = pos.wrapping_add(8);
    }
    return acc;
}

@noinline
const fn win_window_64(s: []u8, pos: usize) u64 {
    if pos + 64 <= s.len() {
        return s[pos] as u64 + s[pos.wrapping_add(15)] as u64 + s[pos.wrapping_add(63)] as u64;
    }
    return 0;
}

@test
fn window_bce_valid_patterns_and_boundaries() {
    let mut buf: [u8; 70] = [0; 70];
    for i in 0..70usize {
        buf[i] = (i + 1) as u8;
    }
    let sl = buf[0..70];

    // Exact boundary and out-of-window rejections.
    assert_eq(win_add_checked(buf[0..7], 0), 0u64);
    assert_eq(win_add_checked(buf[0..8], 0), 1u64 + 2 + 8);
    assert_eq(win_add_checked(buf[0..8], 1), 0u64);
    assert_eq(win_add_checked_wrap_idx(buf[0..8], 0), 1u64 + 2 + 8);
    assert_eq(win_add_checked_wrap_idx(sl, 62), 63u64 + 64 + 70);
    assert_eq(win_add_checked_wrap_idx(sl, 63), 0u64);

    assert_eq(win_sub_checked(buf[0..7], 0), 0u64);
    assert_eq(win_sub_checked(buf[0..8], 0), 1u64 + 2 + 8);
    assert_eq(win_sub_checked(sl, 62), 63u64 + 64 + 70);
    assert_eq(win_sub_checked(sl, 63), 0u64);

    assert_eq(win_sub_const_pos(buf[0..9]), 0u64);
    assert_eq(win_sub_const_pos(buf[0..10]), 3u64 + 10);

    assert_eq(win_rem_checked(buf[0..7], 0), 0u64);
    assert_eq(win_rem_checked(buf[0..8], 0), 1u64 + 2 + 8);
    assert_eq(win_rem_checked(buf[0..8], 9), 0u64);
    assert_eq(win_rem_checked(sl, 62), 63u64 + 64 + 70);

    assert_eq(win_loop_wrap_idx(buf[0..0]), 0u64);
    assert_eq(win_loop_wrap_idx(buf[0..7]), 0u64);
    assert_eq(win_loop_wrap_idx(buf[0..8]), 1u64 + 2 + 8);
    assert_eq(win_loop_wrap_idx(buf[0..16]), 1u64 + 2 + 8 + (9u64 + 10 + 16));

    assert_eq(win_window_64(buf[0..63], 0), 0u64);
    assert_eq(win_window_64(buf[0..64], 0), 1u64 + 16 + 64);
    assert_eq(win_window_64(sl, 6), 7u64 + 22 + 70);
    assert_eq(win_window_64(sl, 7), 0u64);
}

// Unsafe wrapping guard: `pos.wrapping_add(8) <= s.len()` wraps for `pos = usize::MAX - 3`.
@noinline
const fn win_wrap_add_guard_unsafe(s: []u8, pos: usize) u64 {
    if pos.wrapping_add(8) <= s.len() {
        return s[pos];
    }
    return 0;
}

@test(should_panic)
fn window_bce_wrap_add_overflow_still_traps() {
    let buf: [u8; 16] = [1; 16];
    let _ = win_wrap_add_guard_unsafe(buf[0..16], usize::MAX - 3);
}

// Unsafe wrapping subtraction guard: `pos <= s.len().wrapping_sub(8)` wraps when `s.len() < 8`.
@noinline
const fn win_wrap_sub_guard_unsafe(s: []u8, pos: usize) u64 {
    if pos <= s.len().wrapping_sub(8) {
        return s[pos];
    }
    return 0;
}

@test(should_panic)
fn window_bce_wrap_sub_underflow_still_traps() {
    let buf: [u8; 3] = [1; 3];
    let _ = win_wrap_sub_guard_unsafe(buf[0..3], 10);
}

// Unsafe wrapping remainder guard without `pos <= s.len()`.
@noinline
const fn win_wrap_rem_guard_unsafe(s: []u8, pos: usize) u64 {
    if s.len().wrapping_sub(pos) >= 8 {
        return s[pos];
    }
    return 0;
}

@test(should_panic)
fn window_bce_wrap_rem_underflow_still_traps() {
    let buf: [u8; 4] = [1; 4];
    let _ = win_wrap_rem_guard_unsafe(buf[0..4], 10);
}

// Off-by-one: `pos + 8 <= s.len()` proves `pos + 7 < s.len()`, NOT `pos + 8 < s.len()`.
@noinline
const fn win_off_by_one(s: []u8, pos: usize) u64 {
    if pos + 8 <= s.len() {
        return s[pos.wrapping_add(8)];
    }
    return 0;
}

@test(should_panic)
fn window_bce_off_by_one_still_traps() {
    let buf: [u8; 8] = [1; 8];
    let _ = win_off_by_one(buf[0..8], 0);
}

// --- Part 3: Optimized-LIR effectiveness assertions ---

@platform(!wasm)
fn find_compiler_bin() Option<String> {
    if let Ok(Some(p)) = env::get("SC_TEST_SUPERC") {
        if p.len() > 0 && pfs::stat(&p).is_ok() {
            return Some(p);
        }
    }
    if let Ok(Some(p)) = env::get("SUPERC") {
        if p.len() > 0 && pfs::stat(&p).is_ok() {
            return Some(p);
        }
    }
    if pfs::stat("build/debug/super-c").is_ok() {
        return Some(String::from("build/debug/super-c"));
    }
    if pfs::stat("./super-c").is_ok() {
        return Some(String::from("./super-c"));
    }
    return None;
}

@platform(!wasm)
fn push_u32_dec(out: &mut String, mut v: u32) {
    let mut digits: [u8; 16] = [0; 16];
    let mut n: usize = 0;
    if v == 0 {
        out.push(b'0');
        return;
    }
    while v > 0 && n < 16 {
        digits[n] = b'0' + (v % 10) as u8;
        v /= 10;
        n += 1;
    }
    while n > 0 {
        n -= 1;
        out.push(digits[n]);
    }
}

@platform(!wasm)
fn extract_fn_lir<'a>(all_lir: str<'a>, fn_header: str) str<'a> {
    let start_i = all_lir.find(fn_header);
    if start_i < 0 {
        return "";
    }
    let start = start_i as usize;
    let rest = all_lir[start + fn_header.len()..all_lir.len()];
    let next_i = rest.find("\nfn @");
    if next_i < 0 {
        return all_lir[start..all_lir.len()];
    }
    return all_lir[start..start + fn_header.len() + next_i as usize];
}

// Counts non-rare (`!unlikely && !cold`) `load`/`store` instructions touching `v0`
// inside hot loop body blocks (excluding `b0`, exit blocks ending in `ret`, and
// single-jump preheader blocks into `b1`).
@platform(!wasm)
fn count_hot_loop_v0_mem_ops(fn_lir: str) usize {
    let mut total: usize = 0;
    let mut blk_id: usize = 0;
    let mut rare = false;
    let mut blk_ops: usize = 0;
    let mut is_exit_or_pre = false;
    let n = fn_lir.len();
    let mut i: usize = 0;
    while i < n {
        let start = i;
        while i < n && fn_lir[i] != b'\n' {
            i += 1;
        }
        let line = fn_lir[start..i];
        if i < n {
            i += 1;
        }
        if line.len() >= 2 && line[0] == b'b' && line[1] >= b'0' && line[1] <= b'9' {
            if blk_id >= 1 && !rare && !is_exit_or_pre {
                total += blk_ops;
            }
            let mut v: usize = 0;
            let mut k: usize = 1;
            while k < line.len() && line[k] >= b'0' && line[k] <= b'9' {
                v = v * 10 + (line[k] - b'0') as usize;
                k += 1;
            }
            blk_id = v;
            rare = line.contains("unlikely") || line.contains("cold");
            blk_ops = 0;
            is_exit_or_pre = false;
            continue;
        }
        if line.contains("  ret ") || line.contains("  jmp b1(") {
            is_exit_or_pre = true;
        }
        if line.contains(" v0") && (line.contains("load.") || line.contains("store ")) {
            blk_ops += 1;
        }
    }
    if blk_id >= 1 && !rare && !is_exit_or_pre {
        total += blk_ops;
    }
    return total;
}

@platform(!wasm)
@test
fn optimized_lir_verifies_promotion_and_window_bce() {
    let bin_opt = find_compiler_bin();
    if bin_opt.is_none() {
        return;
    }
    let bin = bin_opt.unwrap();
    let tmp = pfs::temp_dir().unwrap();
    let dir = sfs::DirCap::open(&tmp).unwrap();
    let pid = process::pid().unwrap();
    let mut src_name = String::from("sc_json_opt_");
    push_u32_dec(&mut src_name, pid);
    src_name.push_str(".spc");
    let mut out_name = String::from("sc_json_opt_");
    push_u32_dec(&mut out_name, pid);
    out_name.push_str(".lir");

    let mut src_path = String::from(&tmp);
    src_path.push_str("/");
    src_path.push_str(&src_name);
    let mut out_path = String::from(&tmp);
    out_path.push_str("/");
    out_path.push_str(&out_name);

    let probe_src = "pub struct Cur { pub p: *const u8, pub n: usize, pub pos: usize, pub ubuf: *mut u8, pub upos: usize }\n@noinline fn hot_hash(p: *const u8, off: usize, n: usize) u64 { if off >= n { return 0; } unsafe { return *(p + off); } }\n@noinline @cold fn cold_fix(c: &mut Cur) u64 { if c.pos < c.n { c.pos += 1; } return c.pos as u64; }\n@noinline pub fn cur_loop(c: &mut Cur, cap: usize) u64 {\n  let mut acc: u64 = 0;\n  while c.pos < c.n {\n    let b: u8 = unsafe { *(c.p + c.pos) };\n    if unlikely(b == b'!') { acc = acc.wrapping_add(cold_fix(c)); continue; }\n    if c.upos < cap { unsafe { *(c.ubuf + c.upos) = b; } c.upos += 1; }\n    acc = acc.wrapping_add(hot_hash(c.p, c.pos, c.n));\n    c.pos += 1;\n  }\n  return acc;\n}\n@noinline pub fn wb_add_wrap(s: []u8, pos: usize) u64 { if pos + 8 <= s.len() { return s[pos] as u64 + s[pos.wrapping_add(1)] as u64 + s[pos.wrapping_add(7)] as u64; } return 0; }\n@noinline pub fn wb_rem(s: []u8, pos: usize) u64 { if pos <= s.len() && s.len() - pos >= 8 { return s[pos] as u64 + s[pos.wrapping_add(1)] as u64 + s[pos.wrapping_add(7)] as u64; } return 0; }\n@noinline pub fn wb_sub_const(s: []u8) u64 { if s.len() >= 8 && 2 <= s.len() - 8 { return s[2] as u64 + s[9] as u64; } return 0; }\n@noinline pub fn wb_loop_wrap(s: []u8) u64 { let mut pos: usize = 0; let mut acc: u64 = 0; while pos + 8 <= s.len() { acc = acc.wrapping_add(s[pos]); acc = acc.wrapping_add(s[pos.wrapping_add(1)]); acc = acc.wrapping_add(s[pos.wrapping_add(7)]); pos = pos.wrapping_add(8); } return acc; }\n@noinline pub fn wb_unsafe_wrap(s: []u8, pos: usize) u64 { if pos.wrapping_add(8) <= s.len() { return s[pos]; } return 0; }\n@noinline pub fn wb_off_by_one(s: []u8, pos: usize) u64 { if pos + 8 <= s.len() { return s[pos.wrapping_add(8)]; } return 0; }\npub fn main() i32 { let mut u: [u8; 16] = [0; 16]; let mut c = Cur { p: &u[0], n: 16, pos: 0, ubuf: &mut u[0], upos: 0 }; let _ = cur_loop(&mut c, 16); let sl = u[0..16]; let _ = wb_add_wrap(sl, 1); let _ = wb_rem(sl, 1); let _ = wb_sub_const(sl); let _ = wb_loop_wrap(sl); let _ = wb_unsafe_wrap(sl, 1); let _ = wb_off_by_one(sl, 1); return 0; }\n";

    let probe_bytes: []u8 = unsafe Slice::<u8> { ptr: probe_src.ptr(), len: probe_src.len() };
    dir.write_all(&src_name, probe_bytes).unwrap();
    let args: [str; 5] = [bin.as_str(), "inspect", "-O2", "--opt-lir", src_path.as_str()];
    let mut cmd = process::Command::new(&args[0..5]);
    cmd.stdout = process::Redirect::Path(out_path.as_str());
    cmd.stderr = process::Redirect::Null;
    let mut child = process::spawn(cmd).unwrap();
    let st = child.wait().unwrap();
    let lir = dir.read_to_string(&out_name).unwrap();
    let _ = dir.remove_file(&src_name);
    let _ = dir.remove_file(&out_name);
    assert_eq(st, process::ExitStatus::Code(0));

    // 1. `&mut Cur` loop promotes `c.p`, `c.n`, `c.pos`, `c.ubuf`, `c.upos` across both
    //    the hot non-aliasing call (`hot_hash`), `ubuf` store, and cold call (`cold_fix`):
    //    ZERO hot loop-body loads/stores of `v0`, and `p`/`ubuf` are frozen across `cold_fix`.
    let cur_lir = extract_fn_lir(&lir, "fn @cur_loop");
    assert(cur_lir.len() > 0, "cur_loop LIR missing");
    assert_eq(count_hot_loop_v0_mem_ops(cur_lir), 0usize);

    // 2. Proven interior windows eliminate all bounds-check panic blocks.
    let f_add = extract_fn_lir(&lir, "fn @wb_add_wrap");
    assert(f_add.len() > 0 && !f_add.contains("unreachable"), "wb_add_wrap kept a bounds check");
    let f_rem = extract_fn_lir(&lir, "fn @wb_rem");
    assert(f_rem.len() > 0 && !f_rem.contains("unreachable"), "wb_rem kept a bounds check");
    let f_sub = extract_fn_lir(&lir, "fn @wb_sub_const");
    assert(f_sub.len() > 0 && !f_sub.contains("unreachable"), "wb_sub_const kept a bounds check");
    let f_loop = extract_fn_lir(&lir, "fn @wb_loop_wrap");
    assert(f_loop.len() > 0 && !f_loop.contains("unreachable"), "wb_loop_wrap kept a bounds check");

    // 3. Unsafe wrapping guard and off-by-one MUST retain their bounds check.
    let f_unsafe = extract_fn_lir(&lir, "fn @wb_unsafe_wrap");
    assert(f_unsafe.len() > 0 && f_unsafe.contains("unreachable"), "wb_unsafe_wrap dropped bounds check");
    let f_obo = extract_fn_lir(&lir, "fn @wb_off_by_one");
    assert(f_obo.len() > 0 && f_obo.contains("unreachable"), "wb_off_by_one dropped bounds check");
}
