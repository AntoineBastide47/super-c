// Target intrinsic lookup, constant-argument expansion, register renaming, and form classification
// across `aarch64`, `x86_64`, and `wasm32`. Consumers pass canonical ISA names from `target::table`;
// lookup strips `__sc_x_` prefixes and distinguishes zero-instruction casts (`has`) from missing rows.
import lir::ir as *;
import target::a64intrin as a64i;
import target::x64intrin as x64i;
import target::wasmintrin as wasmi;
import ast::ast as ast;

/// Return the template for `name` on `isa`, or `""` for an unknown intrinsic or zero-instruction cast (`has`).
pub(package) const fn find(isa: str, name: str) str<'static> {
    let (_k, t) = row(isa, name);
    return t;
}

/// Return true when `name` exists on `isa` and every instruction mnemonic appears in space-separated `ops` (matching x86-64 VEX `v`-prefixed forms against legacy names).
pub(package) const fn constant_time(isa: str, ops: str, name: str) bool {
    let (k, text) = row(isa, name);
    if !k {
        return false;
    }
    let x86 = isa == "x86_64";
    let mut at: usize = 0;
    while at < text.len() {
        let mut end = at;
        while end < text.len() && text.byte_at(end) != b'\n' && text.byte_at(end) != b';' {
            end += 1;
        }
        let ins = text.slice(at, end).trim();
        at = end + 1;
        let mut m: usize = 0;
        while m < ins.len() && ins.byte_at(m) != b' ' && ins.byte_at(m) != b'\t' {
            m += 1;
        }
        let mn = ins.slice(0, m);
        if mn.len() != 0 && !listed(ops, mn) && !(x86 && mn.starts_with("v") && listed(ops, mn.slice(1, mn.len()))) {
            return false;
        }
    }
    return true;
}

const fn listed_mode(ops: str, w: str, mode: u8) bool {
    let mut a: usize = 0;
    for i in 0..ops.len() + 1 {
        if i < ops.len() && ops.byte_at(i) != b' ' {
            continue;
        }
        let e = ops.slice(a, i);
        let hit = if mode == 0 {
            e.len() == w.len() && e == w
        } else if mode == 1 {
            w.starts_with(e)
        } else {
            implicit_of(w, e)
        };
        if hit {
            return true;
        }
        a = i + 1;
    }
    return false;
}

const fn listed(ops: str, w: str) bool {
    return listed_mode(ops, w, 0);
}

/// Return true when `isa` recognizes `name`, including zero-instruction bitcast intrinsics whose `find` result is empty.
pub(package) const fn has(isa: str, name: str) bool {
    let (k, _t) = row(isa, name);
    return k;
}

/// Populate `out` with per-symbol intrinsic templates for `b` on `isa`, stripping `__sc_x_` prefixes and leaving `""` for package-defined or non-intrinsic symbols.
pub(package) fn of_symbols(p: &Package, b: &Body, isa: str, out: &mut Vector<str<'static>>) {
    out.truncate(0);
    for s in 0..b.syms.len() {
        let ps = p.syms[b.syms[s] as usize];
        if p.defines(b.syms[s]) {
            out.push("");
            continue;
        }
        let nm = p.spell(ps.name);
        out.push(
            find(
                isa,
                if nm.starts_with("__sc_x_") {
                    nm.slice(7, nm.len())
                } else {
                    nm
                },
            ),
        );
    }
}

/// Overlay `x64intrin::SSE41_ROWS` onto `out` produced by `of_symbols` for external libm symbols.
pub(package) const fn x64_sse41(p: &Package, b: &Body, out: &mut Vector<str<'static>>) {
    let rows: [](str<'static>, str<'static>) = x64i::SSE41_ROWS;
    for s in 0..b.syms.len() {
        let ps = p.syms[b.syms[s] as usize];
        if p.defines(b.syms[s]) {
            continue;
        }
        let nm = p.spell(ps.name);
        for k in 0..rows.len() {
            if rows[k].0 == nm {
                out[s] = rows[k].1;
            }
        }
    }
}

const fn bsearch(rows: [](str<'static>, str<'static>), name: str) (bool, str<'static>) {
    let mut lo: usize = 0;
    let mut hi = rows.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let k = rows[mid].0;
        if k == name {
            return (true, rows[mid].1);
        }
        if k < name {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return (false, "");
}

const fn bsearch_sub(rows: [](str<'static>, str<'static>), name: str, at: usize, rep: u8) (bool, str<'static>) {
    let mut lo: usize = 0;
    let mut hi = rows.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let k = rows[mid].0;
        let n = k.len().min(name.len());
        let mut c: i32 = 0;
        for i in 0..n {
            let kb = k.byte_at(i);
            let nb = ast::pick(i == at, rep, name.byte_at(i));
            if kb != nb {
                c = kb as i32 - nb as i32;
                break;
            }
        }
        if c == 0 {
            c = k.len() as i32 - name.len() as i32;
        }
        if c == 0 {
            return (true, rows[mid].1);
        }
        if c < 0 {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return (false, "");
}

const fn neon_ty(t: str, w64: bool, fl: bool) bool {
    return listed("s8 s16 s32 u8 u16 u32", t) || fl && t == "f32" || w64 && (t == "s64" || t == "u64" || fl && t == "f64");
}

const fn a64_alias(name: str) (bool, str<'static>) {
    if name.starts_with("vget_low_") && neon_ty(name.slice(9, name.len()), false, true) {
        return (true, "");
    }
    if name.starts_with("vreinterpret_") || name.starts_with("vreinterpretq_") {
        let q = name.byte_at(12) == b'q';
        let rest = name.slice(ast::pick(q, 14usize, 13usize), name.len());
        let sep = rest.find("_");
        if sep > 0 && neon_ty(rest.slice(0, sep as usize), q, true) && neon_ty(
            rest.slice(sep as usize + 1, rest.len()),
            q,
            true,
        ) {
            return (true, "");
        }
        return (false, "");
    }
    let fams: [](str, bool, bool, str) = [
        ("vand_", false, false, "vand_u8"),
        ("vandq_", true, false, "vandq_u8"),
        ("vorr_", false, false, "vorr_u8"),
        ("vorrq_", true, false, "vorrq_u8"),
        ("veor_", false, false, "veor_u8"),
        ("veorq_", true, false, "veorq_u8"),
        ("vbsl_", false, true, "vbsl_u8"),
        ("vbslq_", true, true, "vbslq_u8"),
        ("vld1_", false, true, "vld1_u8"),
        ("vld1q_", true, true, "vld1q_u8"),
        ("vst1_", false, true, "vst1_u8"),
        ("vst1q_", true, true, "vst1q_u8"),
    ];
    for i in 0..fams.len() {
        let f = fams[i];
        if name.starts_with(f.0) && neon_ty(name.slice(f.0.len(), name.len()), f.1, f.2) {
            return bsearch(a64i::ROWS, f.3);
        }
    }
    let lpre: [](str, bool, bool) = [
        ("vld1_lane_", false, true),
        ("vld1q_lane_", true, true),
        ("vst1_lane_", false, false),
        ("vst1q_lane_", true, false),
    ];
    for i in 0..lpre.len() {
        let lp = lpre[i];
        if name.starts_with(lp.0) {
            let ty = name.slice(lp.0.len(), name.len());
            if !neon_ty(ty, lp.1, true) {
                return (false, "");
            }
            let bits = ty.slice(1, ty.len());
            let canon = if lp.2 {
                switch bits {
                    "8" => "vld1_lane_u8",
                    "16" => "vld1_lane_u16",
                    "32" => "vld1_lane_u32",
                    _ => "vld1q_lane_u64",
                }
            } else {
                switch bits {
                    "8" => "vst1_lane_u8",
                    "16" => "vst1_lane_u16",
                    "32" => "vst1_lane_u32",
                    _ => "vst1q_lane_u64",
                }
            };
            return bsearch(a64i::ROWS, canon);
        }
    }
    let su: []str = ["vsub_", "vsubq_", "vdup_n_", "vdupq_n_", "vceq_", "vceqq_", "vclz_", "vclzq_", "vmovn_"];
    for i in 0..su.len() {
        let p = su[i];
        if name.starts_with(p) && name.len() > p.len() && name.byte_at(p.len()) == b's' {
            return bsearch_sub(a64i::ROWS, name, p.len(), b'u');
        }
    }
    return (false, "");
}

const fn x64_alias(name: str) (bool, str<'static>) {
    let pre: [](str, str) = [("_mm_", "si128"), ("_mm256_", "si256"), ("_mm512_", "si512")];
    for p in 0..pre.len() {
        if !name.starts_with(pre[p].0) {
            continue;
        }
        let rest = name.slice(pre[p].0.len(), name.len());
        if rest.starts_with("cast") {
            let tail = rest.slice(4, rest.len());
            let sep = tail.find("_");
            if sep > 0 && listed("ps pd si128 si256 si512 ps256 ps512 pd256 pd512", tail.slice(0, sep as usize)) && listed(
                "ps pd si128 si256 si512 ps256 ps512 pd256 pd512",
                tail.slice(sep as usize + 1, tail.len()),
            ) {
                return (true, "");
            }
            return (false, "");
        }
        let sep = rest.find("_");
        if sep <= 0 {
            return (false, "");
        }
        let op = rest.slice(0, sep as usize);
        let ty = rest.slice(sep as usize + 1, rest.len());
        if ty != "pd" && ty != pre[p].1 {
            return (false, "");
        }
        let ops: [](str, str, str, str) = [
            ("and", "_mm_and_ps", "_mm256_and_ps", "_mm512_and_ps"),
            ("andnot", "_mm_andnot_ps", "_mm256_andnot_ps", "_mm512_andnot_ps"),
            ("or", "_mm_or_ps", "_mm256_or_ps", "_mm512_or_ps"),
            ("xor", "_mm_xor_ps", "_mm256_xor_ps", "_mm512_xor_ps"),
            ("loadu", "_mm_loadu_ps", "_mm256_loadu_ps", "_mm512_loadu_ps"),
            ("storeu", "_mm_storeu_ps", "_mm256_storeu_ps", "_mm512_storeu_ps"),
        ];
        for o in 0..ops.len() {
            if op == ops[o].0 {
                let canon = if p == 0 {
                    ops[o].1
                } else if p == 1 {
                    ops[o].2
                } else {
                    ops[o].3
                };
                return bsearch(x64i::ROWS, canon);
            }
        }
        return (false, "");
    }
    return (false, "");
}

const fn row(isa: str, name: str) (bool, str<'static>) {
    if isa == "aarch64" {
        let hit = bsearch(a64i::ROWS, name);
        return ast::pick(hit.0, hit, a64_alias(name));
    }
    if isa == "x86_64" {
        let hit = bsearch(x64i::ROWS, name);
        return ast::pick(hit.0, hit, x64_alias(name));
    }
    if isa == "wasm32" {
        return bsearch(wasmi::ROWS, name);
    }
    return (false, "");
}

/// Append `text` to `out` with `@k` and `@(k*a+b)` replaced by `imm[k]`; return false if any referenced index has `!known[k]`.
pub(package) fn expand(text: str, imm: []i64, known: []bool, out: &mut String) bool {
    let mut i: usize = 0;
    while i < text.len() {
        let c = text.byte_at(i);
        if c != b'@' || i + 1 >= text.len() {
            out.push_byte(c);
            i += 1;
            continue;
        }
        let mut k: usize = 0;
        let mut a: i64 = 1;
        let mut b: i64 = 0;
        if text.byte_at(i + 1) == b'(' {
            let end = text.slice(i, text.len()).find(")");
            if end < 0 {
                return false;
            }
            let e = text.slice(i + 2, i + end as usize);
            let star = e.find("*");
            if star < 0 {
                return false;
            }
            k = (switch e.slice(0, star as usize).parse_i64() {
                Some(v) => v as usize,
                None => {
                    return false;
                },
            });
            let rest = e.slice(star as usize + 1, e.len());
            let mut s = rest.len();
            while s > 1 && rest.byte_at(s - 1) != b'+' && rest.byte_at(s - 1) != b'-' {
                s -= 1;
            }
            if s <= 1 {
                return false;
            }
            a = (switch rest.slice(0, s - 1).parse_i64() {
                Some(v) => v,
                None => {
                    return false;
                },
            });
            let bt = rest.slice(s - 1, rest.len());
            b = (switch if bt.starts_with("+") {
                bt.slice(1, bt.len())
            } else {
                bt
            }.parse_i64() {
                Some(v) => v,
                None => {
                    return false;
                },
            });
            i += end as usize + 1;
        } else {
            i += 1;
            while i < text.len() && text.byte_at(i) >= b'0' && text.byte_at(i) <= b'9' {
                k = k * 10 + (text.byte_at(i) - b'0') as usize;
                i += 1;
            }
        }
        if k >= imm.len() || !known[k] {
            return false;
        }
        out.push_i64(a * imm[k] + b);
    }
    return true;
}

/// Parse a vector register token at byte `i` of `text`, returning `(reg_num, byte_len)` or `(99, 0)` on miss.
pub(package) const fn vreg_at(a64: bool, text: str, i: usize) (u32, usize) {
    let n = text.len();
    let mut j = i;
    if a64 {
        let c = text.byte_at(i);
        if c != b'v' && c != b'q' && c != b'd' && c != b's' && c != b'h' && c != b'b' {
            return (99, 0);
        }
        if i > 0 && word_byte(text.byte_at(i - 1)) {
            return (99, 0);
        }
        j += 1;
    } else {
        if i + 4 > n || text.byte_at(i) != b'%' || text.byte_at(i + 2) != b'm' || text.byte_at(i + 3) != b'm' {
            return (99, 0);
        }
        let c = text.byte_at(i + 1);
        if c != b'x' && c != b'y' && c != b'z' {
            return (99, 0);
        }
        j += 4;
    }
    let d0 = j;
    let mut r: u32 = 0;
    while j < n && j < d0 + 2 && text.byte_at(j) >= b'0' && text.byte_at(j) <= b'9' {
        r = r * 10 + (text.byte_at(j) - b'0') as u32;
        j += 1;
    }
    if j == d0 || r > 31 || j < n && word_byte(text.byte_at(j)) {
        return (99, 0);
    }
    return (r, j - i);
}

pub(package) const fn vnames(a64: bool, text: str, r: u32) bool {
    for i in 0..text.len() {
        let (k, _l) = vreg_at(a64, text, i);
        if k == r {
            return true;
        }
    }
    return false;
}

/// Return true when x86-64 template `text` pins `r` (`0` for `%xmm0`) as a legacy non-VEX implicit operand (`blendvp*`, `pblendvb`, `sha256rnds2`).
pub(package) const fn vfixed(text: str, r: u32) bool {
    if r != 0 {
        return false;
    }
    let mut at: usize = 0;
    while at < text.len() {
        let mut end = at;
        while end < text.len() && text.byte_at(end) != b'\n' && text.byte_at(end) != b';' {
            end += 1;
        }
        let ins = text.slice(at, end).trim();
        at = end + 1;
        let sp = ins.find(" ");
        if ins.starts_with("v") || sp < 0 {
            continue;
        }
        let ops = ins.slice(sp as usize, ins.len()).trim();
        let mut commas: u32 = 0;
        for j in 0..ops.len() {
            commas += (ops.byte_at(j) == b',') as u32;
        }
        let (k, l) = vreg_at(false, ops, 0);
        if k == 0 && l == 5 && commas == 2 {
            return true;
        }
    }
    return false;
}

/// Return true when arm64 template `text` references `r` inside a multi-register `{ vN, vN+1, ... }` list that requires consecutive register numbers.
pub(package) const fn vlisted(text: str, r: u32) bool {
    let mut depth: i32 = 0;
    let mut found = false;
    let mut commas = 0u32;
    for i in 0..text.len() {
        let c = text.byte_at(i);
        if c == b'{' {
            depth += 1;
            found = false;
            commas = 0;
        } else if c == b'}' {
            depth -= 1;
            if found && commas != 0 {
                return true;
            }
        } else if depth > 0 && c == b',' {
            commas += 1;
        } else if depth > 0 {
            let (k, _l) = vreg_at(true, text, i);
            found = found || k == r;
        }
    }
    return false;
}

/// Return true when template `text` may write vector register `r`; conservatively treats comparisons, loads, swaps, and gathers as writes.
pub(package) const fn vwrites(a64: bool, text: str, r: u32) bool {
    let mut at: usize = 0;
    while at < text.len() {
        let mut end = at;
        while end < text.len() && text.byte_at(end) != b'\n' && text.byte_at(end) != b';' {
            end += 1;
        }
        let ins = text.slice(at, end);
        at = end + 1;
        let mut m: usize = 0;
        while m < ins.len() && ins.byte_at(m) == b' ' {
            m += 1;
        }
        let ms = m;
        while m < ins.len() && ins.byte_at(m) != b' ' {
            m += 1;
        }
        let mn = ins.slice(ms, m);
        if a64 && mn.starts_with("st") {
            continue;
        }
        let all = if a64 {
            mn.starts_with("ld") || mn.starts_with("swp") || mn.starts_with("cas")
        } else {
            mn.contains("xchg") || mn.contains("xadd") || mn.contains("gather")
        };
        let mut ws = m;
        let mut we = ins.len();
        if !all {
            let mut depth: i32 = 0;
            let mut first_end = ins.len();
            let mut last_start = m;
            for j in m..ins.len() {
                let c = ins.byte_at(j);
                if c == b'{' || c == b'[' || c == b'(' {
                    depth += 1;
                } else if c == b'}' || c == b']' || c == b')' {
                    depth -= 1;
                } else if c == b',' && depth == 0 {
                    if first_end == ins.len() {
                        first_end = j;
                    }
                    last_start = j + 1;
                }
            }
            if a64 {
                we = first_end;
            } else {
                ws = last_start;
            }
        }
        for j in ws..we {
            let (k, _l) = vreg_at(a64, ins, j);
            if k == r {
                return true;
            }
        }
    }
    return false;
}

/// Append `text` to `out` with vector registers in `from` renamed to `to`; when `src.0 != 99`, rewrite `src.0` to `src.1` outside the destination operand of a single-instruction template.
pub(package) fn vrename(a64: bool, text: str, from: []u32, to: []u32, src: (u32, u32), out: &mut String) {
    let (ds, de) = if src.0 == 99 {
        (0usize, 0usize)
    } else {
        dest_span(a64, text)
    };
    let mut i: usize = 0;
    while i < text.len() {
        let (k, l) = vreg_at(a64, text, i);
        let mut q = from.len();
        let mut r: u32 = 99;
        if l != 0 && k == src.0 && (i < ds || i >= de) {
            r = src.1;
        } else if l != 0 {
            for j in 0..from.len() {
                if from[j] == k {
                    q = j;
                }
            }
            if q != from.len() {
                r = to[q];
            }
        }
        if r == 99 {
            out.push_byte(text.byte_at(i));
            i += 1;
            continue;
        }
        let letters = ast::pick(a64, 1usize, 4usize);
        out.push_str(text.slice(i, i + letters));
        out.push_u64(r);
        i += l;
    }
}

const fn dest_span(a64: bool, text: str) (usize, usize) {
    let mut depth: i32 = 0;
    let mut first = text.len();
    let mut last = text.len();
    for j in 0..text.len() {
        let c = text.byte_at(j);
        if c == b'{' || c == b'[' || c == b'(' {
            depth += 1;
        } else if c == b'}' || c == b']' || c == b')' {
            depth -= 1;
        } else if c == b',' && depth == 0 {
            if first == text.len() {
                first = j;
            }
            last = j;
        }
    }
    return ast::pick(a64, (0usize, first), (last, text.len()));
}

const READS_DEST: str = "bsl bit bif mla mls fmla fmls fmlal fmlal2 fmlsl fmlsl2 sdot udot usdot sudot bfdot bfmmla smmla ummla usmmla saba uaba sabal sabal2 uabal uabal2 sadalp uadalp smlal smlal2 umlal umlal2 smlsl smlsl2 umlsl umlsl2 sqdmlal sqdmlal2 sqdmlsl sqdmlsl2 sqrdmlah sqrdmlsh ssra usra srsra ursra sri sli tbx ins fcmla aese aesd sha1c sha1m sha1p sha1su0 sha1su1 sha256h sha256h2 sha256su0 sha256su1 sm4e";

const READS_DEST_X64: str = "vfmadd vfmsub vfnmadd vfnmsub vpdp vpermi2 vpermt2 vpgather vgather vpscatter vscatter vpshldv vpshrdv";

/// Return true when `text` is a single non-masked instruction that overwrites whole vector register `r` without reading its prior value while also reading `r` as a source, enabling split-destination renaming via `vrename`.
pub(package) const fn vsplit_dest(a64: bool, text: str, r: u32) bool {
    for j in 0..text.len() {
        let c = text.byte_at(j);
        if c == b'\n' || c == b';' || !a64 && c == b'{' {
            return false;
        }
    }
    let mut m: usize = 0;
    while m < text.len() && text.byte_at(m) == b' ' {
        m += 1;
    }
    let ms = m;
    while m < text.len() && text.byte_at(m) != b' ' {
        m += 1;
    }
    let mn = text.slice(ms, m);
    if a64 {
        if mn.ends_with("n2") || mn.starts_with("ld") || listed(READS_DEST, mn) {
            return false;
        }
    } else if !mn.starts_with("v") || listed_mode(READS_DEST_X64, mn, 1) {
        return false;
    }
    let (ds, de) = dest_span(a64, text);
    if a64 && de == text.len() || !a64 && ds == text.len() {
        return false;
    }
    let mut d0 = ast::pick(a64, m, ds + 1);
    while d0 < de && text.byte_at(d0) == b' ' {
        d0 += 1;
    }
    let (k, l) = vreg_at(a64, text, d0);
    if l == 0 || k != r {
        return false;
    }
    for j in d0..de {
        let c = text.byte_at(j);
        if c == b'[' || c == b'{' || c == b'(' {
            return false;
        }
    }
    for j in m..text.len() {
        if j >= ds && j < de {
            continue;
        }
        let (k2, l2) = vreg_at(a64, text, j);
        if l2 != 0 && k2 == r {
            return true;
        }
    }
    return false;
}

const GP64_X64: [str; 16] = [
    "rax",
    "rcx",
    "rdx",
    "rbx",
    "rsp",
    "rbp",
    "rsi",
    "rdi",
    "r8",
    "r9",
    "r10",
    "r11",
    "r12",
    "r13",
    "r14",
    "r15",
];

const IMPLICIT_GP_X64: str = "mul imul div idiv xadd xchg rep repe repne movs stos lods scas cmps xlat cpuid rdpid rdmsr wrmsr push pop call ret enter leave maskmovdqu maskmovq cmpxchg* xsave* xrstor* rdtsc* pcmpestr* vpcmpestr* pcmpistr* vpcmpistr*";

/// Return a bitmask of x86-64 GP registers (`0..15`) used solely as 64-bit memory base/index operands, or `~0u64` if any GP is used outside memory or touched implicitly.
pub(package) const fn gp_addresses(text: str) u64 {
    let mut m: u64 = 0;
    let mut at: usize = 0;
    while at < text.len() {
        let mut end = at;
        while end < text.len() && text.byte_at(end) != b'\n' && text.byte_at(end) != b';' {
            end += 1;
        }
        let ins = text.slice(at, end).trim();
        at = end + 1;
        let mut ms: usize = 0;
        while ms < ins.len() && word_byte(ins.byte_at(ms)) {
            ms += 1;
        }
        let mn = ins.slice(0, ms);
        if listed_mode(IMPLICIT_GP_X64, mn, 2) {
            return ~0u64;
        }
        let mut depth: u32 = 0;
        let mut j = ms;
        while j < ins.len() {
            let c = ins.byte_at(j);
            if c == b'(' {
                depth += 1;
            } else if c == b')' {
                depth -= 1;
            }
            if c != b'%' {
                j += 1;
                continue;
            }
            let st = j + 1;
            j = st;
            while j < ins.len() && word_byte(ins.byte_at(j)) {
                j += 1;
            }
            let nm = ins.slice(st, j);
            if nm.starts_with("xmm") || nm.starts_with("ymm") || nm.starts_with("zmm") || nm.starts_with("tmm") || nm == "rip" || nm.len() <= 2 && nm.starts_with(
                "k",
            ) {
                continue;
            }
            let mut r: usize = 16;
            for q in 0..16usize {
                if nm == GP64_X64[q] {
                    r = q;
                }
            }
            if r == 16 || depth == 0 {
                return ~0u64;
            }
            m |= 1u64 << r as u64;
        }
    }
    return m;
}

const fn implicit_of(mn: str, e: str) bool {
    if e.ends_with("*") {
        return mn.starts_with(e.slice(0, e.len() - 1));
    }
    let l = mn.len();
    return mn == e || l == e.len() + 1 && mn.starts_with(e) && (mn.ends_with("b") || mn.ends_with("w") || mn.ends_with(
        "l",
    ) || mn.ends_with("q"));
}

pub(package) fn grename(text: str, from: []u8, to: []u8, out: &mut String) {
    let mut i: usize = 0;
    while i < text.len() {
        if text.byte_at(i) != b'%' {
            out.push_byte(text.byte_at(i));
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < text.len() && word_byte(text.byte_at(j)) {
            j += 1;
        }
        let nm = text.slice(i + 1, j);
        let mut r: u8 = 99;
        for q in 0..from.len() {
            if nm == GP64_X64[from[q] as usize] {
                r = to[q];
            }
        }
        out.push_byte(b'%');
        if r == 99 {
            out.push_str(nm);
        } else {
            out.push_str(GP64_X64[r as usize]);
        }
        i = j;
    }
}

const fn word_byte(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
}

pub(package) const MF_NONE: u8 = 0;
pub(package) const MF_LOAD: u8 = 1;
pub(package) const MF_STORE: u8 = 2;

/// Return lane byte width for x86-64 `_mm*_setr_epi*` multi-scalar intrinsics, or `0` otherwise.
pub(package) fn lane_form(isa: str, name: str) u32 {
    if isa != "x86_64" {
        return 0;
    }
    let pre: []str = ["_mm_setr_", "_mm256_setr_", "_mm512_setr_"];
    for p in 0..pre.len() {
        if name.starts_with(pre[p]) {
            return switch name.slice(pre[p].len(), name.len()) {
                "epi8" => 1,
                "epi16" => 2,
                "epi32" => 4,
                "epi64x" => 8,
                _ => 0,
            };
        }
    }
    return 0;
}

const IMPURE_X64: str = "rdtsc rdrand rdseed rdpid rdpmc rdfsbase rdgsbase wrfsbase wrgsbase cpuid xgetbv xsetbv lfence mfence sfence pause serialize xbegin xend xabort xtest maskmov push pop ud2 vzero emms femms monitor mwait umonitor tpause tile ldtilecfg sttilecfg tdp";
const IMPURE_A64: str = "mrs msr rndr rndrrs dmb dsb isb yield wfe wfi sev sevl hint svc brk clrex dc ic tlbi sys udf";

/// Return true when `name0` on `isa` has no memory operands and no side-effecting mnemonics (ignoring FP rounding/exception state).
pub(package) const fn pure(isa: str, name0: str) bool {
    let name = ast::pick(
        name0.starts_with("__sc_x_"),
        name0.slice(ast::pick(name0.starts_with("__sc_x_"), 7usize, 0usize), name0.len()),
        name0,
    );
    let t = find(isa, name);
    let x64 = isa == "x86_64";
    let a64 = isa == "aarch64";
    if t.len() == 0 || x64 && t.contains("(") || a64 && t.contains("[") {
        return false;
    }
    if !x64 && !a64 && (t.contains("load") || t.contains("store") || t.contains("atomic") || t.contains("memory")) {
        return false;
    }
    let mut i: usize = 0;
    while i < t.len() {
        while i < t.len() && (t.byte_at(i) == b' ' || t.byte_at(i) == b'\n' || t.byte_at(i) == b';' || t.byte_at(i) == b'\t') {
            i += 1;
        }
        let ms = i;
        while i < t.len() && word_byte(t.byte_at(i)) {
            i += 1;
        }
        let mn = t.slice(ms, i);
        if x64 && listed_mode(IMPURE_X64, mn, 1) || a64 && listed(IMPURE_A64, mn) {
            return false;
        }
        while i < t.len() && t.byte_at(i) != b'\n' && t.byte_at(i) != b';' {
            i += 1;
        }
    }
    return true;
}

/// Return `(lane_bytes, is_float)` for scalar-to-vector splat intrinsics; `(0, false)` inherits result lanes, and `(0, true)` means non-splat.
pub(package) const fn splat_form(name: str) (u32, bool) {
    let pre: []str = ["_mm_set1_", "_mm256_set1_", "_mm512_set1_"];
    for p in 0..pre.len() {
        if name.starts_with(pre[p]) {
            return switch name.slice(pre[p].len(), name.len()) {
                "epi8" => (1u32, false),
                "epi16" => (2u32, false),
                "epi32" => (4u32, false),
                "epi64x" | "epi64" => (8u32, false),
                "ps" => (4u32, true),
                "pd" => (8u32, true),
                _ => (0u32, true),
            };
        }
    }
    let lanes = name.starts_with("vdup_n_") || name.starts_with("vdupq_n_") || name.starts_with("vmov_n_") || name.starts_with(
        "vmovq_n_",
    ) || name.starts_with("wasm_") && name.ends_with("_splat");
    return (0u32, !lanes);
}

/// Return `(lir_op, lane_bytes, is_float)` for single-instruction whole-vector arithmetic/bitwise intrinsics, or `(0, 0, false)` otherwise.
pub(package) const fn arith_form(name: str) (u8, u32, bool) {
    if name.starts_with("wasm_") {
        return wasm_form(name.slice(5, name.len()));
    }
    if name.starts_with("v") {
        return neon_form(name.slice(1, name.len()));
    }
    let pre: []str = ["_mm_", "_mm256_", "_mm512_"];
    for p in 0..pre.len() {
        if !name.starts_with(pre[p]) {
            continue;
        }
        let rest = name.slice(pre[p].len(), name.len());
        let at = rest.find("_");
        if at < 0 {
            return (0u8, 0u32, false);
        }
        let op = rest.slice(0, at as usize);
        let ty = rest.slice(at as usize + 1, rest.len());
        let fb: u32 = if ty == "ps" {
            4
        } else if ty == "pd" {
            8
        } else {
            0
        };
        let ib: u32 = switch ty {
            "epi8" => 1,
            "epi16" => 2,
            "epi32" => 4,
            "epi64" => 8,
            _ => 0,
        };
        let si: []str = ["si128", "si256", "si512"];
        let bits = op == "and" || op == "or" || op == "xor";
        if bits && (fb != 0 || ty == si[p]) {
            return (
                if op == "and" {
                    O_AND
                } else if op == "or" {
                    O_OR
                } else {
                    O_XOR
                },
                ast::pick(fb != 0, fb, 8u32),
                false
            );
        }
        if fb != 0 {
            let o = switch op {
                "add" => O_FADD,
                "sub" => O_FSUB,
                "mul" => O_FMUL,
                "div" => O_FDIV,
                "sqrt" => O_FSQRT,
                _ => 0u8,
            };
            return (o, ast::pick(o != 0, fb, 0u32), o != 0);
        }
        if ib != 0 && (op == "add" || op == "sub") {
            return (ast::pick(op == "add", O_ADD, O_SUB), ib, false);
        }
        if op == "mullo" && ib == 2 {
            return (O_MUL, 2u32, false);
        }
        return (0u8, 0u32, false);
    }
    return (0u8, 0u32, false);
}

const fn neon_form(rest: str) (u8, u32, bool) {
    let at = rest.find("_");
    if at < 1 {
        return (0u8, 0u32, false);
    }
    let head = rest.slice(0, at as usize);
    let op = if head.ends_with("q") {
        head.slice(0, head.len() - 1)
    } else {
        head
    };
    let ty = rest.slice(at as usize + 1, rest.len());
    let lb: u32 = switch ty {
        "s8" | "u8" => 1,
        "s16" | "u16" => 2,
        "s32" | "u32" | "f32" => 4,
        "s64" | "u64" | "f64" => 8,
        _ => 0,
    };
    let fl = ty == "f32" || ty == "f64";
    let o = if lb == 0 {
        0u8
    } else if fl {
        float_form(op)
    } else {
        switch op {
            "and" => O_AND,
            "orr" => O_OR,
            "eor" => O_XOR,
            _ => int_form(op),
        }
    };
    return (o, ast::pick(o != 0, lb, 0u32), o != 0 && fl);
}

const fn wasm_form(rest: str) (u8, u32, bool) {
    let at = rest.find("_");
    if at < 1 {
        return (0u8, 0u32, false);
    }
    let shape = rest.slice(0, at as usize);
    let op = rest.slice(at as usize + 1, rest.len());
    if shape == "v128" {
        let o = switch op {
            "and" => O_AND,
            "or" => O_OR,
            "xor" => O_XOR,
            _ => 0u8,
        };
        return (o, ast::pick(o != 0, 8u32, 0u32), false);
    }
    let lb: u32 = switch shape {
        "i8x16" => 1,
        "i16x8" => 2,
        "i32x4" | "f32x4" => 4,
        "i64x2" | "f64x2" => 8,
        _ => 0,
    };
    let fl = shape.starts_with("f");
    let o = if lb == 0 {
        0u8
    } else if fl {
        float_form(op)
    } else {
        int_form(op)
    };
    return (o, ast::pick(o != 0, lb, 0u32), o != 0 && fl);
}

const fn int_form(op: str) u8 {
    return switch op {
        "add" => O_ADD,
        "sub" => O_SUB,
        "mul" => O_MUL,
        _ => 0u8,
    };
}

const fn float_form(op: str) u8 {
    return switch op {
        "add" => O_FADD,
        "sub" => O_FSUB,
        "mul" => O_FMUL,
        "div" => O_FDIV,
        "sqrt" => O_FSQRT,
        _ => 0u8,
    };
}

/// Return true for NEON `vget*_lane_*` intrinsics lowered to LIR `vextract` on constant indices.
pub(package) const fn lane_read(name: str) bool {
    return name.starts_with("vget_lane_") || name.starts_with("vgetq_lane_");
}

/// Classify plain whole-vector load/store intrinsics into `MF_LOAD`, `MF_STORE`, or `MF_NONE`; aligned forms treat alignment as a precondition and lower identically to unaligned accesses.
pub(package) const fn mem_form(name: str) u8 {
    if name == "wasm_v128_load" {
        return MF_LOAD;
    }
    if name == "wasm_v128_store" {
        return MF_STORE;
    }
    let neon: []str = ["vld1q_", "vld1_", "vst1q_", "vst1_"];
    for k in 0..neon.len() {
        if name.starts_with(neon[k]) {
            let rest = name.slice(neon[k].len(), name.len());
            return ast::pick(
                listed("s8 s16 s32 s64 u8 u16 u32 u64 f16 f32 f64 p8 p16 p64 bf16", rest),
                ast::pick(k < 2, MF_LOAD, MF_STORE),
                MF_NONE,
            );
        }
    }
    let pre: []str = ["_mm_", "_mm256_", "_mm512_"];
    let ops: []str = ["loadu_", "load_", "lddqu_", "storeu_", "store_"];
    let tys: []str = ["ps", "pd", "si128", "si256", "si512"];
    for p in 0..pre.len() {
        if !name.starts_with(pre[p]) {
            continue;
        }
        let r1 = name.slice(pre[p].len(), name.len());
        for o in 0..ops.len() {
            if !r1.starts_with(ops[o]) {
                continue;
            }
            let r2 = r1.slice(ops[o].len(), r1.len());
            if r2 == "ps" || r2 == "pd" || r2 == tys[p + 2] {
                return ast::pick(o < 3, MF_LOAD, MF_STORE);
            }
        }
    }
    return MF_NONE;
}
