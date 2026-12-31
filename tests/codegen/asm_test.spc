// The instruction tables, their assemblers and disassemblers: every row encodes sample operands, the
// word decodes to a row that encodes it back, and the disassembly assembles to the same word.
import target::a64 as a;
import target::a64tab as at;
import target::a64asm as aa;
import target::table as tgt;
import target::x64 as x;
import target::x64tab as xt;
import target::x64asm as xa;
import target::assembler as asmr;
import target::ctxswitch as ctxs;
import lir::ir as lir_ir;
import codegen::obj as ob;
import target::wasmtab as wt;
import target::wasmasm as wa;
import target::wasmobj as wo;
import target::intrin as intrin;
import target::a64intrin as a64i;
import target::x64intrin as x64i;
import target::wasmintrin as wasmi;
import target::native as nat;
import lir::parse as lparse;
import lir::print as lprint;
import stdlib;
import tests::cli_harness as cli;
import std::platform::fs;
import std::platform::process;
import stdio;

// Sample values for operand kind `k` of arm64 row `r` (variant `q`) at `v[i..]`.
const fn a64_sample(r: at::Row, q: u32, k: u8, v: &mut at::Vals, i: usize) {
    if at::is_reg(k) {
        v[i] = (switch at::reg_pos(k) {
            0 => 1i64,
            5 => 2i64,
            10 => 4i64,
            _ => 3i64,
        });
        return;
    }
    let x = at::is64(r.q, q);
    let sc = at::ldst_scale(r.bits | at::qbits(r.q, q)) as i64;
    switch k {
        at::K::AIMM => {
            v[i] = 5;
            v[i + 1] = 1;
        },
        at::K::LIMM | at::K::LIMMV => {
            v[i] = a::logical_imm(0x0F0F0F0F0F0F0F0Fu64 & at::wmask(x), x);
        },
        at::K::MOVW => {
            v[i] = 0x1234;
            v[i + 1] = 1;
        },
        at::K::MOVZV => {
            v[i] = 0x12340000;
        },
        at::K::MOVNV => {
            v[i] = if x {
                ~0x12340000i64
            } else {
                (~0x12340000u32) as i32
            };
        },
        at::K::IMMR => {
            v[i] = 3;
        },
        at::K::IMMS => {
            v[i] = 9;
        },
        at::K::SHL | at::K::SHR | at::K::SIMM6 => {
            v[i] = 3;
        },
        at::K::SIMM8 => {
            v[i] = -100;
        },
        at::K::V1QD => {
            v[i] = 7;
        },
        at::K::UIMM8 => {
            v[i] = 200;
        },
        at::K::BFX | at::K::BFIZ => {
            v[i] = 2;
            v[i + 1] = 5;
        },
        at::K::LSH | at::K::ASH => {
            v[i] = 1;
            v[i + 1] = 3;
        },
        at::K::EXT => {
            v[i] = 2;
            v[i + 1] = 2;
        },
        at::K::COND | at::K::CONDM => {
            v[i] = 1;
        },
        at::K::CONDI => {
            v[i] = 0;
        },
        at::K::NZCV => {
            v[i] = 5;
        },
        at::K::IMM5 => {
            v[i] = 7;
        },
        at::K::IMM16 | at::K::UDF16 => {
            v[i] = 0x123;
        },
        at::K::FPIMM => {
            v[i] = 0x78;
        },
        at::K::L26 | at::K::L19 | at::K::L14 => {
            v[i] = 64;
        },
        at::K::ADR => {
            v[i] = 100;
        },
        at::K::ADRP => {
            v[i] = 8192;
        },
        at::K::TBIT => {
            v[i] = 5;
        },
        at::K::MU12 => {
            v[i] = 2;
            v[i + 1] = 3 << sc;
        },
        at::K::MS9 => {
            v[i] = 2;
            v[i + 1] = -5;
        },
        at::K::MPRE9 => {
            v[i] = 2;
            v[i + 1] = -16;
        },
        at::K::MPOST9 => {
            v[i] = 2;
            v[i + 1] = 16;
        },
        at::K::MREG => {
            v[i] = 2;
            v[i + 1] = 3;
            v[i + 2] = 6;
            v[i + 3] = 1;
        },
        at::K::MP7 | at::K::MPRE7 | at::K::MPOST7 => {
            v[i] = 2;
            v[i + 1] = 32;
        },
        at::K::M0 | at::K::MZA => {
            v[i] = 2;
        },
        at::K::SYSREG => {
            v[i] = 0x5E82;
        },
        at::K::BARRIER => {
            v[i] = 11;
        },
        at::K::ISB => {
            v[i] = 15;
        },
        at::K::XLR => {
            v[i] = 5;
        },
        at::K::RNM | at::K::VNM | at::K::RTB | at::K::FELEM => {
            v[i] = 2;
        },
        at::K::PG | at::K::PGZ | at::K::PGM => {
            v[i] = 1;
        },
        at::K::PMM => {
            v[i] = 2;
        },
        at::K::PD => {
            v[i] = 3;
        },
        at::K::PND | at::K::PNGZ | at::K::PNG => {
            v[i] = 9;
        },
        at::K::ZL1 | at::K::ZL2 | at::K::ZL4 => {
            v[i] = 4;
        },
        at::K::ZAT => {
            v[i] = 1;
        },
        at::K::ZASL => {
            let e = at::fixed_q(r, q);
            v[i] = if e == 0 {
                0i64
            } else {
                1i64
            };
            v[i + 1] = 1;
            v[i + 2] = 1;
            v[i + 3] = 1;
        },
        at::K::ZAARR => {
            v[i] = 1;
            v[i + 1] = 3;
        },
        at::K::ZAMASK => {
            v[i] = 0x11;
        },
        at::K::PAT => {
            v[i] = 9;
        },
        at::K::MULVL => {
            v[i] = 3;
        },
        at::K::MSV => {
            v[i] = 2;
            v[i + 1] = -2 * at::group(r);
        },
        at::K::MSVR => {
            v[i] = 2;
            v[i + 1] = 3;
        },
        at::K::VLX => {
            v[i] = 1;
        },
        at::K::VIMM8 => {
            v[i] = 0x5A;
        },
        at::K::VIMM8_H => {
            v[i] = 0x34;
            v[i + 1] = 8;
        },
        at::K::VIMM8_S => {
            v[i] = 0x78;
            v[i + 1] = 16;
        },
        at::K::VIMM8_MSL => {
            v[i] = 0x12;
            v[i + 1] = 8;
        },
        at::K::VFPIMM => {
            v[i] = 0x70; // 1.0
        },
        _ => {
            v[i] = 0;
        },
    }
}

// The sample text of every arm64 row and variant, one per line, and the words it encodes.
fn a64_samples(text: &mut String, words: &mut Vector<u32>) {
    let rows: []at::Row = at::ROWS;
    for ri in 0..rows.len() {
        let r = rows[ri];
        for q in 0..8u32 {
            if r.q == at::Q::NONE && q != 0 || r.q != at::Q::NONE && (r.qok as u32 >> q & 1) == 0 {
                continue;
            }
            let mut v = at::Vals::new();
            let mut i: usize = 0;
            for oi in 0..6u32 {
                let k = at::kind_at(r.ops, oi);
                if k == 0 {
                    break;
                }
                a64_sample(r, q, k, &mut v, i);
                i += at::slots(k) as usize;
            }
            if (r.fl & at::FL_SPMOV) != 0 {
                v[1] = 31;
            }
            let mut w: u32 = 0;
            if !at::encode(r, q, &v, &mut w) {
                eprint("row {} '{}' variant {}: the samples do not encode\n", ri, r.mn, q);
                assert(false, "every row encodes its samples");
            }
            let mut ri2: u32 = 0;
            let mut q2: u32 = 0;
            let mut v2 = at::Vals::new();
            assert(at::decode(w, &mut ri2, &mut q2, &mut v2), "the word decodes");
            let mut w2: u32 = 0;
            assert(at::encode(rows[ri2 as usize], q2, &v2, &mut w2) && w2 == w, "the decoded row encodes the word");
            let mut s = String::new();
            assert(aa::disassemble(w, &mut s), "the word disassembles");
            let mut w3: u32 = 0;
            let mut fx = aa::Fix::new();
            let mut err = String::new();
            if !aa::assemble(&s, &mut w3, &mut fx, &mut err) || w3 != w {
                eprint(
                    "row {} '{}' variant {}: 0x{} prints '{}', which assembles to 0x{} ({})\n",
                    ri,
                    r.mn,
                    q,
                    hex(w),
                    s.as_str(),
                    hex(w3),
                    err.as_str(),
                );
                assert(false, "the disassembly assembles to the word");
            }
            text.push_string(&s);
            text.push_byte(b'\n');
            words.push(w);
        }
    }
}

fn hex(w: u32) String {
    let mut s = String::new();
    s.push_hex(w, false);
    return s;
}

// ---- The C compiler's assembler as the oracle ----

const fn le(b: &Vector<u8>, at: usize, n: usize) u64 {
    let mut v: u64 = 0;
    for i in 0..n {
        v |= b[at + i] as u64 << (8 * i) as u64;
    }
    return v;
}

// The bytes of the code section (`__text` of a Mach-O object, `.text` of an ELF one) of object `o`.
fn text_section(o: &Vector<u8>) Vector<u8> {
    let mut out = Vector::<u8>::new();
    if o.len() < 64 {
        return out;
    }
    let mut off: usize = 0;
    let mut size: usize = 0;
    if le(o, 0, 4) == 0xFEEDFACF {
        let ncmds = le(o, 16, 4) as usize;
        let mut c: usize = 32;
        for _ in 0..ncmds {
            let cmd = le(o, c, 4);
            let csize = le(o, c + 4, 4) as usize;
            if cmd == 0x19 {
                let nsects = le(o, c + 64, 4) as usize;
                for k in 0..nsects {
                    let sct = c + 72 + k * 80;
                    if o[sct] == b'_' && o[sct + 2] == b't' && o[sct + 3] == b'e' && o[sct + 4] == b'x' && o[sct + 5] == b't' && o[sct + 6] == 0 {
                        size = le(o, sct + 40, 8) as usize;
                        off = le(o, sct + 48, 4) as usize;
                    }
                }
            }
            c += csize;
        }
    } else if le(o, 0, 4) == 0x464C457F {
        let shoff = le(o, 0x28, 8) as usize;
        let shentsize = le(o, 0x3A, 2) as usize;
        let shnum = le(o, 0x3C, 2) as usize;
        let strndx = le(o, 0x3E, 2) as usize;
        let stroff = le(o, shoff + strndx * shentsize + 0x18, 8) as usize;
        for k in 0..shnum {
            let sh = shoff + k * shentsize;
            let name = stroff + le(o, sh, 4) as usize;
            if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0 {
                off = le(o, sh + 0x18, 8) as usize;
                size = le(o, sh + 0x20, 8) as usize;
            }
        }
    } else if le(o, 0, 2) == 0x8664 {
        return coff_section(o, ".text");
    }
    for i in 0..size {
        out.push(o[off + i]);
    }
    return out;
}

// The bytes of section `name` (8 bytes at most) of COFF object `o`; empty for another format.
fn coff_section(o: &Vector<u8>, name: str) Vector<u8> {
    let mut out = Vector::<u8>::new();
    if o.len() < 20 || le(o, 0, 2) != 0x8664 {
        return out;
    }
    // The section headers follow the 20-byte file header and the optional one.
    let nsects = le(o, 2, 2) as usize;
    let hdr = 20 + le(o, 16, 2) as usize;
    for k in 0..nsects {
        let sh = hdr + k * 40;
        let mut same = true;
        for j in 0..8usize {
            let c = if j < name.len() {
                name.byte_at(j)
            } else {
                0u8
            };
            same = same && o[sh + j] == c;
        }
        if same {
            let size = le(o, sh + 16, 4) as usize;
            let off = le(o, sh + 20, 4) as usize;
            for i in 0..size {
                out.push(o[off + i]);
            }
            return out;
        }
    }
    return out;
}

// The clang the encodings are compared with, in the comparison job only (`cli::has_cc`): the C compiler
// when it is clang, else `clang` when it runs, else empty. The tables take LLVM's choices among equal
// encodings (`xchg`'s operand order, the VEX operand swaps); GNU as takes others.
fn llvm_cc() String {
    if !cli::has_cc() {
        return String::new();
    }
    if cli::cc_is_clang() {
        return String::from_str(unsafe str::from_cstr(cli::cc_name()));
    }
    let out = format("{}/clang_version_{}.txt", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let mut cmd = String::from_str("clang --version");
    let mut outp = out.clone();
    let ok = cli::run_with(cmd.cstr(), null, outp.cstr(), null, "") == 0;
    let _ = fs::unlink(&out);
    return if ok {
        String::from_str("clang")
    } else {
        String::new()
    };
}

// Assemble `src` with clang (`llvm_cc`) and `flags`: the code section's bytes, empty when there is no
// clang or it does not assemble (its error on stderr).
fn cc_assemble(src: str, flags: str) Vector<u8> {
    let mut xdata = Vector::<u8>::new();
    return cc_assemble_xdata(src, flags, &mut xdata);
}

// `cc_assemble`, and the `.xdata` section of a COFF object into `xdata`.
fn cc_assemble_xdata(src: str, flags: str, xdata: &mut Vector<u8>) Vector<u8> {
    let cc = llvm_cc();
    if cc.len() == 0 {
        return Vector::<u8>::new();
    }
    let dir = format("{}/asm_test_{}", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let _ = fs::mkdir_all(&dir);
    let sp = format("{}/t.s", dir.as_str());
    let op = format("{}/t.o", dir.as_str());
    let f = stdio::fopen(&sp, "wb");
    unsafe stdio::fwrite(src.ptr(), 1, src.len(), f);
    unsafe stdio::fclose(f);
    let mut cmd = format("\"{}\" -c {} \"{}\" -o \"{}\"", cc.as_str(), flags, sp.as_str(), op.as_str());
    let mut out = Vector::<u8>::new();
    if cli::run_with(cmd.cstr(), null, null, null, "") == 0 {
        let o = cli::read_bytes(&op);
        out = text_section(&o);
        *xdata = coff_section(&o, ".xdata");
    }
    let _ = fs::remove_all(&dir);
    return out;
}

// Every line of `text` assembled by the C compiler gives `words`; the mismatches name their lines.
fn a64_oracle(text: &String, words: &Vector<u32>) {
    let mut src = String::from_str(".text\n");
    src.push_string(text);
    let got = cc_assemble(&src, "-march=armv9-a+sme2+sme-f64f64+aes+sha2+sha3+crc+rdm+dotprod+i8mm");
    if got.len() == 0 {
        println("skipped: no clang assembles arm64 with SME2");
        return;
    }
    assert_eq(got.len(), words.len() * 4);
    let mut lines = text.split("\n");
    let mut bad: u32 = 0;
    for i in 0..words.len() {
        let line = lines.next().unwrap_or("");
        let w = le(&got, i * 4, 4) as u32;
        if w != words[i] {
            eprint("'{}': ours 0x{}, the C compiler's 0x{}\n", line, hex(words[i]), hex(w));
            bad += 1;
        }
    }
    assert_eq(bad, 0);
}

// A program of many operation kinds: integers of every width, 128-bit and checked arithmetic, floats,
// conversions, vectors, closures, generics, switches, strings and maps, and std's modules with them.
const CORPUS: str = M"(import std::simd as simd;

struct P { pub x: i64, pub y: f64 }

fn pick(k: u32, a: i64, b: i64) i64 {
    return switch k {
        0 => a + b,
        1 => a - b,
        2 => a * b,
        3 => a / (b | 1),
        4 => a % (b | 1),
        5 => a << (b & 63),
        6 => a >> (b & 63),
        _ => a ^ b,
    };
}

fn wide(a: u64, b: u64) u128 {
    let x: u128 = a;
    return x * b + (x << 64) / (b | 1);
}

fn floats(x: f64, y: f32) f64 {
    let z = (x * 2.5 - y as f64) / (x + 1.0);
    return z.sqrt() + (x as i64) as f64 + (y as u32) as f64;
}

fn lanes(a: simd::Simd<i32, 4>, b: simd::Simd<i32, 4>) i32 {
    let c = a + b * a;
    return c[0] + c[3];
}

fn apply<F: fn(i64) i64>(f: F, v: i64) i64 {
    return f(v);
}

fn bits(a: u64, b: u64, n: u32, p: &[u8; 8]) u64 {
    let t: u64 = if (a & a.wrapping_sub(1)) == 0 {
        1
    } else {
        0
    };
    return (a & ~b) ^ (b & b.wrapping_neg()) ^ (a ^ a.wrapping_sub(1)) ^ (a << (n & 63)) ^ (b >> (n & 63)) ^ a.rotate_left(13) ^ a / 7 ^ u64::from_be_bytes(*p) ^ t;
}

fn main() i32 {
    let mut v = Vector::<P>::new();
    for i in 0..20i64 {
        v.push(P { x: i, y: i as f64 * 0.5 });
    }
    let mut m = Map::<String, i64>::new();
    for i in 0..v.len() {
        m.insert(format("k{}", i), pick(i as u32 % 8, v[i].x, 7));
    }
    let k = 3i64;
    let s = apply(|x: i64| x * k + 1, 5);
    let w = wide(0xFFFF_FFFF_FFFF, 12345);
    let f = floats(2.0, 3.5);
    let l = lanes(simd::Simd::<i32, 4>::splat(2), simd::Simd::<i32, 4>::splat(3));
    let (o, ov) = 100i64.overflowing_add(s);
    let bp: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let bt = bits(w as u64, s as u64, 7, &bp);
    println("{} {} {} {} {} {} {} {}", m.len(), s, (w >> 64) as u64, f, l, o, ov, bt);
    return 0;
}
)";

// The code the arm64 generator emits for `CORPUS` and std: every word decodes to a table row, and its
// disassembly assembles back to it.
fn a64_generated() {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS);
    let r = p.run_raw(format("build \"{}/main.spc\"", p.dir()).as_str());
    assert(r.ok(), "the corpus builds natively");
    let mut objs = Vector::<String>::new();
    obj_files(format("{}/build/debug/raw", p.dir()).as_str(), &mut objs);
    assert(objs.len() > 5, "the build's objects");
    let mut words: u64 = 0;
    let mut bad: u32 = 0;
    for i in 0..objs.len() {
        let o = cli::read_bytes(&objs[i]);
        let t = text_section(&o);
        let mut k: usize = 0;
        while k + 4 <= t.len() {
            let w = le(&t, k, 4) as u32;
            k += 4;
            words += 1;
            let mut s = String::new();
            let mut w2: u32 = 0;
            let mut fx = aa::Fix::new();
            let mut err = String::new();
            if !aa::disassemble(w, &mut s) || !aa::assemble(&s, &mut w2, &mut fx, &mut err) || w2 != w {
                if bad < 20 {
                    eprint("{}: 0x{} '{}' ({})\n", objs[i].as_str(), hex(w), s.as_str(), err.as_str());
                }
                bad += 1;
            }
        }
    }
    assert(words > 10000, "the corpus's code");
    assert_eq(bad, 0);
}

// Every `.o` under `dir`, recursively.
fn obj_files(dir: str, out: &mut Vector<String>) {
    let mut d = fs::read_dir(dir).unwrap();
    while let Some(Ok(e)) = d.next() {
        let path = format("{}/{}", dir, e.name);
        if e.kind == Option::<fs::FileKind>::Some(fs::FileKind::Dir) {
            obj_files(&path, out);
        } else if e.name.ends_with(".o") {
            out.push(path);
        }
    }
}

@test
fn a64_generated_code_round_trips() {
    if tgt::isa(tgt::host_isa()).name != "aarch64" || cli::on_wasm() {
        return;
    }
    a64_generated();
}

@test
fn a64_rows_round_trip() {
    let mut text = String::new();
    let mut words = Vector::<u32>::new();
    a64_samples(&mut text, &mut words);
    assert(words.len() > 400, "the table's rows");
    if tgt::isa(tgt::host_isa()).name == "aarch64" {
        a64_oracle(&text, &words);
    }
}

@test
fn a64_extr_round_trips() {
    let cases: [u32; 4] = [0x93c78083u32, 0x93c78124u32, 0x13874083u32, 0x93c48083u32];
    for i in 0..4usize {
        let w = cases[i];
        let mut s = String::new();
        let mut w2: u32 = 0;
        let mut fx = aa::Fix::new();
        let mut err = String::new();
        assert(aa::disassemble(w, &mut s), format("failed to disassemble 0x{}", hex(w)).as_str());
        assert(aa::assemble(&s, &mut w2, &mut fx, &mut err), format("'{}': {}", s.as_str(), err.as_str()).as_str());
        assert_eq(w2, w);
    }
}

// ---- x86-64 ----

// Memory operand `j` of the samples: no displacement, 8-bit, 32-bit with a SIB base, base and index,
// RIP-relative, absolute, index without base.
const fn x64_mem(j: u32) x::Mem {
    return switch j {
        0 => x::at(x::RAX, 0),
        1 => x::at(x::RBP, -8),
        2 => x::at(x::R12, 0x1000),
        3 => x::ix(x::RSP, x::R13, 3, 16),
        4 => x::Mem { base: x::RIP, index: xt::NOREG, scale: 0, disp: 0x40 },
        5 => x::at(xt::NOREG, 0x100),
        _ => x::ix(xt::NOREG, x::RCX, 2, 0),
    };
}

const X64_MEMS: u32 = 7;

// Memory sample `j` with an index register (AMX's base and stride, `xt::K::MS`); false past the last.
const fn x64_sib(j: u32, m: &mut x::Mem) bool {
    *m = (switch j {
        0 => x::ix(x::RSI, x::RDX, 0, 0),
        1 => x::ix(x::R12, x::R9, 0, 16),
        2 => x::ix(x::RBP, x::R13, 0, -0x200),
        _ => {
            return false;
        },
    });
    return true;
}

const fn x64_vsib(j: u32, m: &mut x::Mem) bool {
    *m = (switch j {
        0 => x::ix(x::RAX, 5, 2, 0),
        1 => x::ix(x::RBP, 13, 0, -8),
        2 => x::ix(x::R12, 4, 1, 0x1000),
        3 => x::ix(xt::NOREG, 3, 3, 0x100),
        _ => {
            return false;
        },
    });
    return true;
}

// The operands of sample `var` of row `r` at size `sz` into `n`: registers alone for 0, else memory
// operand `var - 1` in the row's memory position; false when the row has none. A VEX or EVEX row's
// ModRM.rm register is xmm12 (the other source or the other move takes it for a 2-byte VEX prefix);
// an EVEX row takes a mask on odd forms, zeroing on some.
const fn x64_sample(r: xt::Row, sz: u8, var: u32, n: &mut xt::Ins) bool {
    n.sz = sz;
    let mut has_mem = false;
    for i in 0..4u32 {
        let k = xt::kind_at(r.ops, i);
        if k == 0 {
            break;
        }
        let alt = (var + i) % 2 == 1 || r.vx != 0 && xt::in_rm(k);
        if xt::mem_only(k) && var == 0 {
            return false;
        }
        if xt::in_rm(k) && !xt::reg_only(k) && var > 0 && !has_mem {
            has_mem = true;
            n.mem_at = i as u8;
            if xt::is_vsib(k) {
                if !x64_vsib(var - 1, &mut n.m) {
                    return false;
                }
            } else if k == xt::K::MS {
                if !x64_sib(var - 1, &mut n.m) {
                    return false;
                }
            } else {
                n.m = x64_mem(var - 1);
            }
            continue;
        }
        switch k {
            xt::K::R | xt::K::R32 | xt::K::R64 | xt::K::O => {
                n.set_reg(
                    i,
                    if alt {
                        9u8
                    } else if sz == 1 {
                        6u8
                    } else {
                        2u8
                    },
                );
            },
            xt::K::RM | xt::K::RM8 | xt::K::RM16 | xt::K::RM32 | xt::K::RM64 | xt::K::RR32 | xt::K::RR64 | xt::K::IND => {
                n.set_reg(
                    i,
                    if alt {
                        3u8
                    } else {
                        12u8
                    },
                );
            },
            xt::K::X | xt::K::XM | xt::K::XR | xt::K::Y | xt::K::YM | xt::K::YR | xt::K::Z | xt::K::ZM | xt::K::ZR => {
                n.set_reg(
                    i,
                    if alt {
                        12u8
                    } else {
                        3u8
                    },
                );
            },
            xt::K::XV | xt::K::YV | xt::K::ZV | xt::K::RV => {
                n.set_reg(i, 5);
            },
            xt::K::XI4 | xt::K::YI4 => {
                n.set_reg(i, 6);
            },
            xt::K::T | xt::K::TR | xt::K::TV => {
                n.set_reg(
                    i,
                    if alt {
                        7u8
                    } else {
                        i as u8 + 1
                    },
                );
            },
            xt::K::KR | xt::K::KRM | xt::K::KV => {
                n.set_reg(
                    i,
                    if alt {
                        6u8
                    } else {
                        2u8
                    },
                );
            },
            xt::K::CL => {
                n.set_reg(i, 1);
            },
            xt::K::I8 => {
                n.imm = 0x7F;
            },
            xt::K::IS8 => {
                n.imm = -5;
            },
            xt::K::IZ => {
                n.imm = if sz == 2 {
                    0x1234i64
                } else {
                    -300i64
                };
            },
            xt::K::I64 => {
                n.imm = 0x123456789A;
            },
            xt::K::ONE => {
                n.imm = 1;
            },
            xt::K::REL8 => {
                n.imm = 0x10;
            },
            xt::K::REL32 => {
                n.imm = 0x1000;
            },
            _ => {},
        }
    }
    if (r.vx & xt::MR) != 0 || (r.vx & xt::MK) != 0 && var % 2 == 1 {
        n.kmask = 1 + (var % 7) as u8;
        n.zero = (r.vx & xt::MZ) != 0 && n.mem_at != 0 && var % 4 == 1;
    }
    return var == 0 || has_mem;
}

// The sample text of every x86-64 row, size and operand form, one per line, and the bytes the
// assembler gives it (`ends`: each line's end in `bytes`).
fn x64_samples(text: &mut String, bytes: &mut Vector<u8>, ends: &mut Vector<u32>) {
    let rows: []xt::Row = xt::ROWS;
    let mut lines: u32 = 0;
    for ri in 0..rows.len() {
        let r = rows[ri];
        for si in 0..5u32 {
            let sz: u8 = if si == 0 {
                0u8
            } else {
                (1u32 << si - 1) as u8
            };
            if r.sz == 0 && sz != 0 || r.sz != 0 && (sz & r.sz) == 0 {
                continue;
            }
            for var in 0..X64_MEMS + 1 {
                for lk in 0..2u32 {
                    let mut n = xt::Ins::new(ri as u32);
                    if !x64_sample(r, sz, var, &mut n) {
                        break;
                    }
                    if (r.fl & xt::F_CC) != 0 {
                        n.cc = ((ri as u32 + var + si) % 16) as u8;
                    }
                    if lk == 1 {
                        if (r.fl & xt::F_LOCK) == 0 || var == 0 {
                            break;
                        }
                        n.lock = true;
                    }
                    if var == 6 && lk == 0 && ri % 3 == 0 {
                        n.seg = 0x65;
                    }
                    let mut b0 = Vector::<u8>::new();
                    let mut e = xt::Enc::new();
                    if !xt::encode(&n, &mut b0, &mut e) {
                        if (r.vx & xt::MV) != 0 && var == 0 {
                            break; // the next row's form
                        }
                        eprint("row {} '{}' size {} form {}: the sample does not encode\n", ri, r.mn, sz, var);
                        assert(false, "every row encodes its samples");
                    }
                    let mut d = xt::Ins::new(0);
                    let l0 = xt::decode(&b0, 0, &mut d);
                    let mut b2 = Vector::<u8>::new();
                    if l0 as usize != b0.len() || !xt::encode(&d, &mut b2, &mut e) || b2.as_slice() != b0.as_slice() {
                        eprint(
                            "row {} '{}' size {} form {}: {} does not decode to itself\n",
                            ri,
                            r.mn,
                            sz,
                            var,
                            bhex(&b0),
                        );
                        assert(false, "every encoding decodes to itself");
                    }
                    let mut s = String::new();
                    xa::print_ins(&n, &mut s);
                    let mut b1 = Vector::<u8>::new();
                    let mut fx = xa::Fix::new();
                    let mut err = String::new();
                    if !xa::assemble(&s, xa::NOTGT, &mut b1, &mut fx, &mut err) {
                        eprint("row {} '{}': '{}' does not assemble: {}\n", ri, r.mn, s.as_str(), err.as_str());
                        assert(false, "every sample assembles");
                    }
                    // Another row may take the same operands first: the bytes differ only then.
                    let mut d1 = xt::Ins::new(0);
                    let l1 = xt::decode(&b1, 0, &mut d1);
                    if l1 as usize != b1.len() || b1.as_slice() != b0.as_slice() && d1.row == ri as u32 {
                        eprint(
                            "row {} '{}': '{}' assembles to {}, the row gives {}\n",
                            ri,
                            r.mn,
                            s.as_str(),
                            bhex(&b1),
                            bhex(&b0),
                        );
                        assert(false, "the text assembles to the row's bytes");
                    }
                    let mut s1 = String::new();
                    xa::print_ins(&d1, &mut s1);
                    let mut b3 = Vector::<u8>::new();
                    if !xa::assemble(&s1, xa::NOTGT, &mut b3, &mut fx, &mut err) || b3.as_slice() != b1.as_slice() {
                        eprint("'{}' disassembles to '{}', which does not assemble to it\n", s.as_str(), s1.as_str());
                        assert(false, "the disassembly assembles to the bytes");
                    }
                    text.push_string(&s);
                    text.push_byte(b'\n');
                    bytes.extend_copy(&b1);
                    ends.push(bytes.len() as u32);
                    lines += 1;
                }
            }
        }
    }
    assert(lines > 1000, "the samples");
}

fn bhex(b: &Vector<u8>) String {
    let mut s = String::new();
    for i in 0..b.len() {
        if i != 0 {
            s.push_byte(b' ');
        }
        if b[i] < 16 {
            s.push_byte(b'0');
        }
        s.push_hex(b[i], false);
    }
    return s;
}

// Every line of `text` assembled by the C compiler gives its bytes; the mismatches name their lines.
fn x64_oracle(text: &String, bytes: &Vector<u8>, ends: &Vector<u32>) {
    let mut src = String::from_str(".text\n");
    src.push_string(text);
    let flags = if tgt::isa(tgt::host_isa()).name == "x86_64" {
        ""
    } else {
        "--target=x86_64-linux-gnu"
    };
    let got = cc_assemble(&src, flags);
    if got.len() == 0 {
        println("skipped: no clang assembles x86-64");
        return;
    }
    let mut lines = text.split("\n");
    let mut bad: u32 = 0;
    let mut at: usize = 0;
    let mut st: usize = 0;
    for i in 0..ends.len() {
        let line = lines.next().unwrap_or("");
        let end = ends[i] as usize;
        let n = end - st;
        let mut same = at + n <= got.len();
        for k in 0..n {
            same = same && got[at + k] == bytes[st + k];
        }
        if !same {
            let mut ours = Vector::<u8>::new();
            let mut theirs = Vector::<u8>::new();
            for k in st..end {
                ours.push(bytes[k]);
            }
            let mut d = xt::Ins::new(0);
            let l = if at < got.len() {
                xt::decode(&got, at, &mut d) as usize
            } else {
                0usize
            };
            for k in at..at + if l == 0 {
                n
            } else {
                l
            } {
                if k < got.len() {
                    theirs.push(got[k]);
                }
            }
            eprint("'{}': ours {}, clang's {}\n", line, bhex(&ours).as_str(), bhex(&theirs).as_str());
            bad += 1;
            if bad > 40 || l == 0 {
                break;
            }
            at += l;
        } else {
            at += n;
        }
        st = end;
    }
    assert_eq(bad, 0);
    assert_eq(at, got.len());
}

// The code the x86-64 generator emits for `CORPUS` and std on `os` with build flags `flags`: every
// instruction decodes to a table row, and its disassembly assembles back to it.
fn x64_generated(os: str, flags: str) {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS);
    // The link needs the target's C library; the objects come first. The header facts need its headers: a
    // runner without them has no objects to check.
    let r = p.run_raw(format("build --target={} --arch=x86_64{} \"{}/main.spc\"", os, flags, p.dir()).as_str());
    if r.out_has("no sysroot found") {
        return;
    }
    let mut objs = Vector::<String>::new();
    obj_files(format("{}/build/debug/raw", p.dir()).as_str(), &mut objs);
    assert(objs.len() > 5, "the build's objects");
    let mut insts: u64 = 0;
    let mut bad: u32 = 0;
    for i in 0..objs.len() {
        let o = cli::read_bytes(&objs[i]);
        let t = text_section(&o);
        let mut k: usize = 0;
        while k < t.len() {
            let mut s = String::new();
            let n = xa::disassemble(&t, k, &mut s);
            insts += 1;
            if n == 0 {
                let mut b = Vector::<u8>::new();
                let e = if k + 8 < t.len() {
                    k + 8
                } else {
                    t.len()
                };
                for j in k..e {
                    b.push(t[j]);
                }
                eprint("{} at 0x{}: {} decodes to no row\n", objs[i].as_str(), hex(k as u32), bhex(&b).as_str());
                bad += 1;
                break;
            }
            let mut b1 = Vector::<u8>::new();
            let mut fx = xa::Fix::new();
            let mut err = String::new();
            let mut same = xa::assemble(&s, xa::NOTGT, &mut b1, &mut fx, &mut err) && b1.len() == n as usize;
            for j in 0..b1.len() {
                same = same && j < n as usize && b1[j] == t[k + j];
            }
            if !same {
                if bad < 30 || bad % 50 == 0 {
                    eprint(
                        "{} at 0x{}: '{}' assembles to {} ({})\n",
                        objs[i].as_str(),
                        hex(k as u32),
                        s.as_str(),
                        bhex(&b1).as_str(),
                        err.as_str(),
                    );
                }
                bad += 1;
            }
            k += n as usize;
        }
    }
    assert(insts > 10000, "the corpus's code");
    assert_eq(bad, 0);
}

// The x86-64 generator's 64-byte vector code (AVX-512, `Package.vector` 64) for lane-wise arithmetic,
// splats, constants, comparisons, selects and unzips of every lane type, and vectors kept across a call:
// every instruction decodes to a table row and assembles back, and the zmm forms are there. (CI runs
// this code under Intel SDE: `native_test`.)
@test
fn x64_zmm_code_round_trips() {
    let names: []str = ["v64i8", "v32i16", "v16i32", "v8i64", "v16f32", "v8f64"];
    let mnames: []str = ["v64i8", "v32i16", "v16i32", "v8i64", "v16i32", "v8i64"];
    let lty: []str = ["i8", "i16", "i32", "i64", "f32", "f64"];
    let iops: []str = ["add", "sub", "mul", "and", "or", "xor", "neg", "not"];
    let fops: []str = ["fadd", "fsub", "fmul", "fdiv", "fneg"];
    let iconds: []str = ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"];
    let fconds: []str = ["oeq", "une", "olt", "ole", "ogt", "oge"];
    let mut lir = String::from_str("lir ptr 8\nsym @keep fn global noinline\nfn @keep\n  sig () -> void\nb0:\n  ret\n");
    let mut nf: u32 = 0;
    for k in 0..names.len() {
        let fl = lty[k] == "f32" || lty[k] == "f64";
        let ops = if fl {
            fops
        } else {
            iops
        };
        for o in 0..ops.len() {
            lir.format_into(
                "sym @f{} fn global\nfn @f{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n",
                nf,
                nf,
                names[k],
                names[k],
            );
            if ops[o] == "neg" || ops[o] == "not" || ops[o] == "fneg" {
                lir.format_into("  v5 = {}.{} v3\n", ops[o], names[k]);
            } else {
                lir.format_into("  v5 = {}.{} v3, v4\n", ops[o], names[k]);
            }
            lir.push_str("  store v5, v0 align 0\n  ret\n");
            nf += 1;
        }
        let conds = if fl {
            fconds
        } else {
            iconds
        };
        for c in 0..conds.len() {
            lir.format_into(
                "sym @f{} fn global\nfn @f{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = vcmp.{}.{} v3, v4\n  v6 = vsel.{} v5, v3, v4\n  store v6, v0 align 0\n  ret\n",
                nf,
                nf,
                names[k],
                names[k],
                conds[c],
                mnames[k],
                names[k],
            );
            nf += 1;
        }
        // A splat, an unzip, constants, and a vector kept across a call.
        lir.format_into(
            "sym @f{} fn global\nfn @f{}\n  sig (ptr, ptr, {}) -> void\nb0(v0: ptr, v1: ptr, v2: {}):\n  v3 = splat.{} v2\n  v4 = load.{} v1 align 0\n  v5 = vunzip.{} v3, v4\n  call @keep() : () -> void\n  v6 = {}.{} v5, v4\n  store v6, v0 align 0\n  ret\n",
            nf,
            nf,
            lty[k],
            lty[k],
            names[k],
            names[k],
            names[k],
            if fl {
                "fadd"
            } else {
                "add"
            },
            names[k],
        );
        nf += 1;
    }
    let consts: []str = [
        "0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0",
        "0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff",
        "0x5, 0x5, 0x5, 0x5, 0x5, 0x5, 0x5, 0x5",
        "0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8",
    ];
    for c in 0..consts.len() {
        lir.format_into(
            "sym @f{} fn global\nfn @f{}\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = wconst.v8i64 {}\n  store v1, v0 align 0\n  ret\n",
            nf,
            nf,
            consts[c],
        );
        nf += 1;
    }
    let mut err = String::new();
    let q = lparse::parse(&lir, &mut err);
    assert(q.is_some(), err.as_str());
    let mut pk = q.unwrap();
    pk.cpu.vector = 64;
    let mut fs_ = Vector::<u32>::new();
    let ds = Vector::<u32>::new();
    for i in 0..pk.syms.len() {
        if pk.syms[i].def != lir_ir::NONE {
            fs_.push(i as u32);
        }
    }
    for os in ["linux", "windows"] {
        let mut o = Vector::<u8>::new();
        assert(
            nat::object(
                &pk,
                tgt::axis_index(os, false),
                tgt::axis_index("x86_64", true),
                fs_[0..fs_.len()],
                ds[0..ds.len()],
                "",
                &mut o,
                &mut err,
            ),
            err.as_str(),
        );
        let code = text_section(&o);
        let mut all = String::new();
        let mut k: usize = 0;
        let mut bad: u32 = 0;
        while k < code.len() {
            let mut s = String::new();
            let n = xa::disassemble(&code, k, &mut s);
            if n == 0 {
                let mut b = Vector::<u8>::new();
                let e = if k + 12 < code.len() {
                    k + 12
                } else {
                    code.len()
                };
                for j in k..e {
                    b.push(code[j]);
                }
                eprint("{}\n", all.as_str());
                assert(false, format("{} at 0x{}: no row decodes {}", os, hex(k as u32), bhex(&b).as_str()).as_str());
            }
            let mut b1 = Vector::<u8>::new();
            let mut fx = xa::Fix::new();
            let mut same = xa::assemble(&s, xa::NOTGT, &mut b1, &mut fx, &mut err) && b1.len() == n as usize;
            for j in 0..b1.len() {
                same = same && j < n as usize && b1[j] == code[k + j];
            }
            if !same {
                eprint("{} at 0x{}: '{}' assembles to {}\n", os, hex(k as u32), s.as_str(), bhex(&b1).as_str());
                bad += 1;
            }
            all.push_str(&s);
            all.push_str("\n");
            k += n as usize;
        }
        assert_eq(bad, 0);
        let want: []str = [
            "vpaddb",
            "vpaddw",
            "vpaddd",
            "vpaddq",
            "vpmullw",
            "vpmulld",
            "vpmullq",
            "vpandd",
            "vpternlogd",
            "vpternlogq",
            "vaddps",
            "vdivpd",
            "vxorps",
            "vpcmpb",
            "vpcmpuw",
            "vpcmpd",
            "vpcmpuq",
            "vcmpps",
            "vcmppd",
            "vpblendmb",
            "vpblendmq",
            "vpbroadcastb",
            "vpbroadcastq",
            "vbroadcastss",
            "vbroadcastsd",
            "vshufps",
            "vpunpcklqdq",
            "vpackssdw",
            "vpacksswb",
            "vpermq",
            "vshufi64x2",
            "vmovdqu64",
            "%zmm",
            "%k1",
        ];
        for w in want {
            assert(all.as_str().find(w) >= 0, w);
        }
    }
}

@test
fn x64_generated_code_round_trips() {
    if cli::on_wasm() {
        return;
    }
    x64_generated("linux", "");
    x64_generated("windows", "");
    // x86-64-v3: BMI1, BMI2, MOVBE, AVX2 and FMA forms.
    x64_generated("linux", " --target-cpu=x86-64-v3");
}

// `relax` drops a jump nothing reaches (`dead`), and then the jump before it, whose target follows it; the
// positions move with the code.
@test
fn x64_relax_drops_dead_jumps_and_jumps_to_the_next_byte() {
    let mut c = x::Code::new();
    let j1 = c.jmp32(); // past the dead jump
    let j2 = c.jmp32(); // a block of one jump that no branch reaches
    let x_at = c.len();
    c.ret();
    let y_at = c.len();
    c.ret();
    c.land(j1, x_at);
    c.land(j2, y_at);
    c.dead.push(j2);
    let mut at = Vector::<u32>::new();
    at.push(x_at);
    at.push(y_at);
    let none = Vector::<u8>::new();
    let heads = Vector::<u32>::new();
    c.relax(&mut at, &heads, 0, x::NO_INS, none[0..0]);
    assert_eq(c.b.len(), 2);
    assert(c.b[0] == 0xC3 && c.b[1] == 0xC3, "the two returns alone");
    assert(at[0] == 0 && at[1] == 1, "the positions");
}

// `unreached` marks a jump after a jump that nothing reaches, not one a branch or a table entry reaches.
@test
fn x64_unreached_jumps_are_the_ones_nothing_reaches() {
    for k in 0..3u32 {
        let mut c = x::Code::new();
        let j0 = c.jcc32(x::CC_E); // to the end, or (k == 1) to the candidate
        let j1 = c.jmp32();
        let j2 = c.jmp32(); // the candidate
        let end = c.len();
        c.ret();
        c.land(
            j0,
            if k == 1 {
                j2 - 1
            } else {
                end
            },
        );
        c.land(j1, end);
        c.land(j2, end);
        let mut cands = Vector::<u32>::new();
        cands.push(j2);
        let mut also = Vector::<u32>::new();
        if k == 2 {
            also.push(j2 - 1);
        }
        c.unreached(&cands, &also);
        assert_eq(c.dead.len(), (k == 0) as usize);
    }
}

// Bytes `relax` inserts before a position: a jump from before it lands at them, one from past it past them.
@test
fn x64_relax_inserts_bytes_that_only_earlier_jumps_enter() {
    let mut c = x::Code::new();
    let j1 = c.jcc32(x::CC_NE); // from before: into the inserted bytes
    c.ret();
    let i_at = c.len();
    c.ret();
    let j2 = c.jmp32(); // from past: to the code after them
    c.land(j1, i_at);
    c.land(j2, i_at);
    let mut at = Vector::<u32>::new();
    at.push(i_at);
    let pro: [u8; 4] = [0x48, 0x83, 0xEC, 0x08]; // sub rsp, 8
    let heads = Vector::<u32>::new();
    c.relax(&mut at, &heads, 0, i_at, pro[0..4]);
    // jne +1; ret; sub rsp, 8; ret; jmp -3
    let want: [u8; 10] = [0x75, 0x01, 0xC3, 0x48, 0x83, 0xEC, 0x08, 0xC3, 0xEB, 0xFD];
    assert_eq(c.b.len(), 10);
    for k in 0..10usize {
        assert(c.b[k] == want[k], "the bytes");
    }
    assert_eq(at[0], 7);
}

// A 16-bit operation on memory with an immediate takes a 16-bit immediate past 8 bits (the operand-size
// prefix sizes it): each instruction the encoder writes decodes to one row and assembles back to its bytes.
@test
fn x64_word_immediates_to_memory_round_trip() {
    let mut c = x::Code::new();
    c.alu_mi(x::AND, 2, x::at(x::RSP, 0x3c), -3841);
    c.alu_mi(x::ADD, 2, x::at(x::RBP, -8), 300);
    c.alu_mi(x::CMP, 2, x::at(x::RAX, 0), 5);
    let mut k: usize = 0;
    let mut insts: u32 = 0;
    while k < c.b.len() {
        let mut s = String::new();
        let n = xa::disassemble(&c.b, k, &mut s);
        assert(n != 0, "each instruction decodes to a row");
        let mut b1 = Vector::<u8>::new();
        let mut fx = xa::Fix::new();
        let mut err = String::new();
        assert(xa::assemble(&s, xa::NOTGT, &mut b1, &mut fx, &mut err) && b1.len() == n as usize, s.as_str());
        for j in 0..b1.len() {
            assert(b1[j] == c.b[k + j], s.as_str());
        }
        k += n as usize;
        insts += 1;
    }
    assert_eq(insts, 3);
}

// A body compiled for AVX takes the VEX form of every SSE operation (`Code.vex`): each legacy row of the
// table that names an xmm register, encoded over low and high registers and memory, decodes to a row of
// its `v` mnemonic and assembles back to its bytes (the rows are LLVM's: `x64_rows_round_trip`).
@test
fn x64_sse_operations_take_vex_forms() {
    let rows: []xt::Row = xt::ROWS;
    let regs: [(u8, u8); 4] = [(1, 2), (1, 9), (9, 1), (9, 10)];
    let mut insts: u32 = 0;
    for ri in 0..rows.len() {
        let r = rows[ri];
        let k0 = xt::kind_at(r.ops, 0);
        let k1 = xt::kind_at(r.ops, 1);
        let k2 = xt::kind_at(r.ops, 2);
        let x0 = k0 == xt::K::X || k0 == xt::K::XM || k0 == xt::K::XR;
        // SHA's operations have no VEX form (`x::sse_op`).
        if r.vx != 0 || !x0 && k1 != xt::K::X && k1 != xt::K::XM && k1 != xt::K::XR || r.mn.starts_with("sha") {
            continue;
        }
        // The operand in ModRM.rm.
        let km = if xt::in_rm(k0) {
            k0
        } else {
            k1
        };
        for w in 0..2u32 {
            // REX.W where the row takes a 64-bit general operand.
            if w == 1 && (r.sz & xt::SQ) == 0 || w == 0 && r.sz == xt::SQ {
                continue;
            }
            for f in 0..5usize {
                let mem = f == 4;
                // A move to an xmm register or memory goes to memory: the load form moves registers. A
                // 64-bit `movq` between an xmm register and memory is the xmm one (F3 0F 7E, 66 0F D6).
                if mem && (xt::reg_only(km) || k2 == xt::K::X0 || r.sz == xt::SQ) || !mem && (xt::mem_only(km) || k0 == xt::K::XM) {
                    continue;
                }
                let mut c = x::Code::new();
                c.vex = true;
                let reg = if r.dig < 8 {
                    r.dig
                } else if mem {
                    9u8
                } else {
                    regs[f].0
                };
                if mem {
                    c.rm(r.pfx, r.op, w == 1, reg, x::at(x::RAX, 16), false);
                } else {
                    c.rr(r.pfx, r.op, w == 1, reg, regs[f].1, false);
                }
                if k1 == xt::K::I8 || k2 == xt::K::I8 {
                    c.byte(1);
                }
                let mut s = String::new();
                let n = xa::disassemble(&c.b, 0, &mut s);
                assert(n as usize == c.b.len() && s.as_str().starts_with("v"), r.mn);
                let mut b1 = Vector::<u8>::new();
                let mut fx = xa::Fix::new();
                let mut err = String::new();
                assert(
                    xa::assemble(&s, xa::NOTGT, &mut b1, &mut fx, &mut err) && b1.as_slice() == c.b.as_slice(),
                    s.as_str(),
                );
                insts += 1;
            }
        }
    }
    assert(insts > 600, "the SSE rows");
}

// SSE and AVX operations on xmm16..xmm31 take their EVEX forms: W per lane width, the legacy two-operand
// forms' destination as the first source (shifts by an immediate: as V'vvvv), 8-bit displacements in units
// of the operand's bytes. The bytes are LLVM's (`llvm-mc -show-encoding`).
@test
fn x64_upper_vector_registers_take_evex_forms() {
    let mut c = x::Code::new();
    c.vmov(16, 9); // vmovaps xmm16, xmm9
    c.vex_rm(0, 1, 0x58, false, false, 17, 17, x::ix(x::RDI, x::RAX, 2, 0xA0)); // vaddps xmm17, xmm17, [rdi+4*rax+0xa0]
    c.vload(16, 20, x::at(x::RSP, 48)); // vmovdqu32 xmm20, [rsp+48]
    c.vstore(8, 21, x::at(x::RBP, -8)); // vmovq [rbp-8], xmm21
    c.vload(4, 22, x::at(x::RAX, 0x200)); // vmovss xmm22, [rax+0x200]
    c.sse_rr(0xF2, 0x0F58, 18, 3); // vaddsd xmm18, xmm18, xmm3
    c.sse_rr(0x66, 0x0F72, 2, 19); // vpsrld xmm19, xmm19, 5
    c.byte(5);
    c.sse_rr(0x66, 0x0F73, 6, 25); // vpsllq xmm25, xmm25, 1
    c.byte(1);
    c.vex_rr(0x66, 1, 0xD4, false, true, 16, 31, 2); // vpaddq ymm16, ymm31, ymm2
    c.movd_to_x(8, 23, x::RCX); // vmovq xmm23, rcx
    c.cvtsi2f(true, 4, 24, x::R9); // vcvtsi2sd xmm24, xmm24, r9d
    c.vfma231(false, 26, 27, 1); // vfmadd231ss xmm26, xmm27, xmm1
    c.ymov(true, 28, x::at(x::R12, 64)); // vmovdqu32 ymm28, [r12+64]
    c.vones(16, 29); // vpternlogd xmm29, xmm29, xmm29, 0xff
    c.sse_rr(0xF3, 0x0F10, 30, 4); // vmovss xmm30, xmm30, xmm4
    c.sse_rr(0x66, 0x0F70, 18, 18); // vpshufd xmm18, xmm18, 0
    c.byte(0);
    c.movd_from_x(4, x::RAX, 20); // vmovd eax, xmm20
    c.zmov(false, 16, x::at(x::RSP, 128)); // vmovdqu64 [rsp+128], zmm16
    c.cvtf2si(false, 8, x::R10, 19); // vcvttss2si r10, xmm19
    c.sse_rr(0x66, 0x0F2E, 21, 22); // vucomisd xmm21, xmm22
    c.vex_rr(0x66, 2, 0x18, false, true, 16, 0, 5); // vbroadcastss ymm16, xmm5
    c.sse_rr(0x66, 0x0FEF, 17, 17); // vpxord xmm17, xmm17, xmm17
    c.sse_rr(0x66, 0x0F59, 16, 17); // vmulpd xmm16, xmm16, xmm17
    c.sse_rr(0x66, 0x0F14, 23, 23); // vunpcklpd xmm23, xmm23, xmm23
    let want = [
        0x62u8,
        0xC1,
        0x7C,
        0x08,
        0x28,
        0xC1,
        0x62,
        0xE1,
        0x74,
        0x00,
        0x58,
        0x4C,
        0x87,
        0x0A,
        0x62,
        0xE1,
        0x7E,
        0x08,
        0x6F,
        0x64,
        0x24,
        0x03,
        0x62,
        0xE1,
        0xFD,
        0x08,
        0xD6,
        0x6D,
        0xFF,
        0x62,
        0xE1,
        0x7E,
        0x08,
        0x10,
        0xB0,
        0x00,
        0x02,
        0x00,
        0x00,
        0x62,
        0xE1,
        0xEF,
        0x00,
        0x58,
        0xD3,
        0x62,
        0xB1,
        0x65,
        0x00,
        0x72,
        0xD3,
        0x05,
        0x62,
        0x91,
        0xB5,
        0x00,
        0x73,
        0xF1,
        0x01,
        0x62,
        0xE1,
        0x85,
        0x20,
        0xD4,
        0xC2,
        0x62,
        0xE1,
        0xFD,
        0x08,
        0x6E,
        0xF9,
        0x62,
        0x41,
        0x3F,
        0x00,
        0x2A,
        0xC1,
        0x62,
        0x62,
        0x25,
        0x00,
        0xB9,
        0xD1,
        0x62,
        0x41,
        0x7E,
        0x28,
        0x6F,
        0x64,
        0x24,
        0x02,
        0x62,
        0x03,
        0x15,
        0x00,
        0x25,
        0xED,
        0xFF,
        0x62,
        0x61,
        0x0E,
        0x00,
        0x10,
        0xF4,
        0x62,
        0xA1,
        0x7D,
        0x08,
        0x70,
        0xD2,
        0x00,
        0x62,
        0xE1,
        0x7D,
        0x08,
        0x7E,
        0xE0,
        0x62,
        0xE1,
        0xFE,
        0x48,
        0x7F,
        0x44,
        0x24,
        0x02,
        0x62,
        0x31,
        0xFE,
        0x08,
        0x2C,
        0xD3,
        0x62,
        0xA1,
        0xFD,
        0x08,
        0x2E,
        0xEE,
        0x62,
        0xE2,
        0x7D,
        0x28,
        0x18,
        0xC5,
        0x62,
        0xA1,
        0x75,
        0x00,
        0xEF,
        0xC9,
        0x62,
        0xA1,
        0xFD,
        0x00,
        0x59,
        0xC1,
        0x62,
        0xA1,
        0xC5,
        0x00,
        0x14,
        0xFF,
    ];
    assert_eq(c.b.len(), 161);
    for k in 0..161usize {
        assert(c.b[k] == unsafe want[k], format("byte {} of the EVEX forms", k).as_str());
    }
}

@test
fn x64_rows_round_trip() {
    let mut text = String::new();
    let mut bytes = Vector::<u8>::new();
    let mut ends = Vector::<u32>::new();
    x64_samples(&mut text, &mut bytes, &mut ends);
    if !cli::on_wasm() {
        x64_oracle(&text, &bytes, &ends);
    }
}

// ---- Module-level assembly ----

// Assemble module-level block `text` for `isa` and `fmt` with ours and with the C compiler for `triple`,
// and compare the code: false when they differ (`what` names the block in the report).
fn module_block(what: str, text: str, isa: u8, fmt: u8, triple: str) bool {
    let mut o = ob::Obj::new();
    let mut asr = asmr::Asm::new(isa, fmt);
    if !asr.module(&mut o, text) {
        eprint("{}: ours does not assemble it: {}\n", what, asr.err.as_str());
        return false;
    }
    let ours = &o.secs[ob::S_TEXT as usize].bytes;
    if ours.len() == 0 {
        return true; // directives alone
    }
    let mut xdata = Vector::<u8>::new();
    let got = cc_assemble_xdata(text, format("--target={}", triple).as_str(), &mut xdata);
    if got.len() == 0 {
        println("skipped: no clang assembles for {}", triple);
        return true;
    }
    if fmt == asmr::FMT_COFF && o.cfi.as_slice() != xdata.as_slice() {
        eprint(
            "{} for {}: our unwind data {} differs from clang's {}\n",
            what,
            triple,
            bhex(&o.cfi).as_str(),
            bhex(&xdata).as_str(),
        );
        return false;
    }
    let mut same = ours.len() == got.len();
    let mut at: usize = 0;
    while same && at < got.len() {
        same = ours[at] == got[at];
        at += 1;
    }
    if !same {
        eprint(
            "{} for {}: ours differs from the C compiler's at byte {} ({} and {} bytes)\n",
            what,
            triple,
            at - 1,
            ours.len(),
            got.len(),
        );
    }
    return same;
}

// Every module-level assembly block of `path`, for each target its attributes name: ours assembles
// it to the C compiler's code.
fn module_blocks(path: str) u32 {
    let src = cli::read_text(path);
    let s = src.as_str();
    let mut bad: u32 = 0;
    let mut from: usize = 0;
    // Each step consumes one block.
    loop {
        let rest = s.slice(from, s.len());
        let k = rest.find("asm(M\"(");
        if k < 0 {
            break;
        }
        let st = from + k as usize + 7;
        let e = s.slice(st, s.len()).find(")\");");
        assert(e >= 0, "the block ends");
        let body = s.slice(st, st + e as usize);
        // The attributes on the lines before it.
        let head = s.slice(
            if st > 200 {
                st - 200
            } else {
                0usize
            },
            st,
        );
        let x64 = head.contains("@arch(x86_64)");
        let isa = if x64 {
            asmr::ISA_X64
        } else {
            asmr::ISA_A64
        };
        let cpu = if x64 {
            "x86_64"
        } else {
            "aarch64"
        };
        // The last `@platform` before the block: each step moves past one.
        let mut pl = head;
        loop {
            let q = pl.find("@platform(");
            if q < 0 || pl.slice(q as usize + 1, pl.len()).find("@platform(") < 0 {
                pl = pl.slice(
                    if q < 0 {
                        0usize
                    } else {
                        q as usize
                    },
                    pl.len(),
                );
                break;
            }
            pl = pl.slice(q as usize + 1, pl.len());
        }
        let what = format("{} block at byte {}", path, st);
        if pl.contains("macos") && !module_block(
            &what,
            body,
            isa,
            asmr::FMT_MACHO,
            if x64 {
                "x86_64-apple-macos11"
            } else {
                "arm64-apple-macos11 -march=armv9-a+sme2+sme-f64f64"
            },
        ) {
            bad += 1;
        }
        if pl.contains("linux") && !module_block(
            &what,
            body,
            isa,
            asmr::FMT_ELF,
            format(
                "{}-linux-gnu{}",
                cpu,
                if x64 {
                    ""
                } else {
                    " -march=armv9-a+sme2+sme-f64f64"
                },
            ).as_str(),
        ) {
            bad += 1;
        }
        if pl.contains("windows") && !module_block(
            &what,
            body,
            isa,
            asmr::FMT_COFF,
            format("{}-pc-windows-msvc", cpu).as_str(),
        ) {
            bad += 1;
        }
        from = st + e as usize;
    }
    return bad;
}

// The context switch and its entry (`target::ctxswitch`) for each target the native backend writes them
// for: ours assembles them to the C compiler's code and Microsoft x64 unwind data.
fn ctx_blocks() u32 {
    let mut bad: u32 = 0;
    // (x86-64, object format, triple) per target.
    let targets: [(bool, u8, str); 5] = [
        (false, asmr::FMT_MACHO, "arm64-apple-macos11"),
        (false, asmr::FMT_ELF, "aarch64-linux-gnu"),
        (true, asmr::FMT_MACHO, "x86_64-apple-macos11"),
        (true, asmr::FMT_ELF, "x86_64-linux-gnu"),
        (true, asmr::FMT_COFF, "x86_64-pc-windows-msvc"),
    ];
    for t in targets {
        for op in [lir_ir::SYS_CTXSWAP, lir_ir::SYS_CTXENTRY] {
            let mut text = String::new();
            ctxs::text(
                op,
                tgt::axis_index(
                    if t.0 {
                        "x86_64"
                    } else {
                        "aarch64"
                    },
                    true,
                ),
                t.1,
                "f",
                &mut text,
            );
            let what = format("{} of {}", lir_ir::sys_name(op), t.2);
            if !module_block(
                &what,
                &text,
                if t.0 {
                    asmr::ISA_X64
                } else {
                    asmr::ISA_A64
                },
                t.1,
                t.2,
            ) {
                bad += 1;
            }
        }
    }
    return bad;
}

@test
fn module_assembly_matches_the_c_compiler() {
    if cli::on_wasm() {
        return;
    }
    assert_eq(module_blocks("ffi/sc_sme.spc") + ctx_blocks(), 0);
}

// Windows x64 coroutine entry must start its `.pdata` frame at the aligned symbol (not before `.p2align`
// padding), push a zero return address inside the stack, and record `UWOP_ALLOC_SMALL 40` so SEH unwind
// stops cleanly on RIP == 0 instead of reading past StackBase.
@test
fn win64_ctx_entry_seh_frame_terminates_cleanly() {
    let mut text = String::from_str(".text\n  nop\n");
    let x64 = tgt::axis_index("x86_64", true);
    ctxs::text(lir_ir::SYS_CTXENTRY, x64, asmr::FMT_COFF, "sc_ctx_entry", &mut text);
    ctxs::text(lir_ir::SYS_CTXSWAP, x64, asmr::FMT_COFF, "sc_ctx_swap", &mut text);
    let mut o = ob::Obj::new();
    let mut asr = asmr::Asm::new(asmr::ISA_X64, asmr::FMT_COFF);
    assert(asr.module(&mut o, &text), "assembles cleanly");
    assert_eq(o.frames.len(), 2);
    let entry_sym = o.sym("sc_ctx_entry");
    let swap_sym = o.sym("sc_ctx_swap");
    let entry_off = o.syms[entry_sym as usize].off;
    let swap_off = o.syms[swap_sym as usize].off;
    assert_eq(entry_off & 15, 0);
    assert_eq(swap_off & 15, 0);
    assert_eq(o.syms[o.frames[0].sym as usize].off, entry_off);
    assert_eq(o.syms[o.frames[1].sym as usize].off, swap_off);
    let code = &o.secs[ob::S_TEXT as usize].bytes;
    let p = entry_off as usize;
    assert_eq(code[p], 0x6A); // pushq $0
    assert_eq(code[p + 1], 0x00);
    assert_eq(code[p + 2], 0x48); // subq $40, %rsp
    assert_eq(code[p + 3], 0x83);
    assert_eq(code[p + 4], 0xEC);
    assert_eq(code[p + 5], 0x28);
    let cfi = o.cfi.as_slice();
    let c0 = o.frames[0].cfi_at as usize;
    assert_eq(cfi[c0], 1); // UNWIND_INFO version 1
    assert_eq(cfi[c0 + 1], 6); // SizeOfProlog = len(pushq $0; subq $40, %rsp)
    assert_eq(cfi[c0 + 2], 1); // CountOfCodes = 1
    assert_eq(cfi[c0 + 4], 6); // CodeOffset = 6
    assert_eq(cfi[c0 + 5], 0x42); // UWOP_ALLOC_SMALL (2) with info 4 -> (4 + 1) * 8 = 40 bytes
}

// ---- wasm ----

// The bodies of the code section of wasm object `o`: each body's instructions (past its locals) as a
// (start, end) pair in `o`; false when `o` is no wasm module.
fn wasm_bodies(o: &Vector<u8>, out: &mut Vector<(usize, usize)>) bool {
    if o.len() < 8 || le(o, 0, 4) != 0x6D736100 {
        return false;
    }
    let mut p: usize = 8;
    // Each step reads one section.
    while p < o.len() {
        let id = o[p];
        p += 1;
        let size = uleb_at(o, &mut p) as usize;
        let end = p + size;
        if id == 10 {
            let mut q = p;
            let n = uleb_at(o, &mut q);
            for _ in 0..n {
                let bsize = uleb_at(o, &mut q) as usize;
                let bend = q + bsize;
                let runs = uleb_at(o, &mut q);
                for _ in 0..runs {
                    let _ = uleb_at(o, &mut q);
                    q += 1;
                }
                out.push((q, bend));
                q = bend;
            }
        }
        p = end;
    }
    return true;
}

const fn uleb_at(o: &Vector<u8>, p: &mut usize) u64 {
    let mut v: u64 = 0;
    let mut sh: u64 = 0;
    // At most 10 bytes.
    for _ in 0..10 {
        let c = o[*p];
        *p += 1;
        v |= (c & 0x7F) as u64 << sh;
        sh += 7;
        if (c & 0x80) == 0 {
            break;
        }
    }
    return v;
}

// The imports of wasm object `o`, one `module.name` per line.
fn wasm_imports(o: &Vector<u8>) String {
    let mut s = String::new();
    let mut p: usize = 8;
    while p < o.len() {
        let id = o[p];
        p += 1;
        let size = uleb_at(o, &mut p) as usize;
        let end = p + size;
        if id == 2 {
            let mut q = p;
            let n = uleb_at(o, &mut q);
            for _ in 0..n {
                for part in 0..2u32 {
                    let l = uleb_at(o, &mut q) as usize;
                    for k in 0..l {
                        s.push_byte(o[q + k]);
                    }
                    q += l;
                    s.push_byte(
                        if part == 0 {
                            b'.'
                        } else {
                            b'\n'
                        },
                    );
                }
                let kind = o[q];
                q += 1;
                if kind == 0 {
                    let _ = uleb_at(o, &mut q);
                } else if kind == 1 {
                    q += 1;
                    let fl = o[q];
                    q += 1;
                    let _ = uleb_at(o, &mut q);
                    if (fl & 1) != 0 {
                        let _ = uleb_at(o, &mut q);
                    }
                } else if kind == 2 {
                    let fl = o[q];
                    q += 1;
                    let _ = uleb_at(o, &mut q);
                    if (fl & 1) != 0 {
                        let _ = uleb_at(o, &mut q);
                    }
                } else {
                    q += 2;
                }
            }
        }
        p = end;
    }
    return s;
}

// The immediates of the sample of row `r` into `n`, and the text that names a symbol where the
// sample's text needs one (empty: the printed text).
fn wasm_sample(r: wt::Row, n: &mut wt::Ins, sym_text: &mut String) {
    sym_text.clear();
    switch r.imm {
        wt::K::BT => {
            n.a = 0x7F;
        },
        wt::K::LABEL | wt::K::LOCAL | wt::K::SEG | wt::K::SEGMEM => {
            n.a = 0;
        },
        wt::K::BRTABLE => {
            n.targets.push(0);
            n.targets.push(0);
            n.targets.push(0);
        },
        wt::K::FUNC => {
            sym_text.format_into("{} f", r.mn);
            n.wide = 1;
        },
        wt::K::GLOBAL => {
            sym_text.format_into("{} __stack_pointer", r.mn);
            n.wide = 1;
        },
        wt::K::CALLI => {
            sym_text.format_into("{} () -> ()", r.mn);
            n.wide = 3;
        },
        wt::K::MEM | wt::K::MEMLANE => {
            n.a = if r.pfx != 0xFE && r.al > 0 {
                r.al as i64 - 1
            } else {
                r.al
            };
            n.b = 300;
            n.lo = 1;
        },
        wt::K::I32 => {
            n.a = -123456;
        },
        wt::K::I64 => {
            n.a = -0x123456789A;
        },
        wt::K::F32 => {
            n.a = 0x40490FDB;
        },
        wt::K::F64 => {
            n.a = 0x3FB999999999999A;
        },
        wt::K::V128 => {
            n.lo = 0x0123456789ABCDEF;
            n.hi = 0xFEDCBA9876543210;
        },
        wt::K::SHUF => {
            n.lo = 0x0706050403020100;
            n.hi = 0x1F1E1D1C1B1A1918;
        },
        wt::K::LANE => {
            n.a = 1;
        },
        _ => {},
    }
}

// The sample text of every wasm row, one per line, as one function `f` of a module (the control rows
// in balanced structures inside a block), and our object of it.
fn wasm_samples(text: &mut String) u32 {
    let rows: []wt::Row = wt::ROWS;
    text.push_str(
        ".globaltype __stack_pointer, i32\n.functype f () -> ()\n.globl f\n.type f,@function\nf:\n.functype f () -> ()\n.local i32\nblock\n",
    );
    let mut lines: u32 = 0;
    for ri in 0..rows.len() {
        let r = rows[ri];
        if r.mn.starts_with("end") {
            continue;
        }
        let mut n = wt::Ins::new(ri as u32);
        let mut st = String::new();
        wasm_sample(r, &mut n, &mut st);
        let mut b0 = Vector::<u8>::new();
        let mut f = wt::Field { at: 0, wide: false };
        let mut f2 = wt::Field { at: 0, wide: false };
        if !wt::encode(&n, &mut b0, &mut f, &mut f2) {
            eprint("row {} '{}': the sample does not encode\n", ri, r.mn);
            assert(false, "every row encodes its sample");
        }
        let mut d = wt::Ins::new(0);
        let l0 = wt::decode(&b0, 0, b0.len(), &mut d);
        let mut b2 = Vector::<u8>::new();
        if l0 as usize != b0.len() || !wt::encode(&d, &mut b2, &mut f, &mut f2) || b2.as_slice() != b0.as_slice() {
            eprint("row {} '{}': {} does not decode to itself\n", ri, r.mn, bhex(&b0).as_str());
            assert(false, "every encoding decodes to itself");
        }
        let mut s = String::new();
        wa::print_ins(&n, &mut s);
        if st.len() != 0 {
            s = st;
        }
        let mut b1 = Vector::<u8>::new();
        let mut fx = Vector::<wa::Fix>::new();
        let mut err = String::new();
        if !wa::assemble(&s, &mut b1, &mut fx, &mut err) || b1.as_slice() != b0.as_slice() {
            eprint(
                "row {} '{}': '{}' assembles to {} ({}), the row gives {}\n",
                ri,
                r.mn,
                s.as_str(),
                bhex(&b1).as_str(),
                err.as_str(),
                bhex(&b0).as_str(),
            );
            assert(false, "the text assembles to the row's bytes");
        }
        text.push_string(&s);
        text.push_byte(b'\n');
        if r.imm == wt::K::BT {
            text.push_str(
                if r.mn == "block" {
                    "end_block\n"
                } else if r.mn == "loop" {
                    "end_loop\n"
                } else {
                    "end_if\n"
                },
            );
        }
        if r.mn == "else" {
            // In an `if`: the line before is the `if`'s sample's end; open another.
            let cut = text.len() - 5;
            text.truncate(cut);
            text.push_str("if i32\nelse\nend_if\n");
        }
        lines += 1;
    }
    text.push_str("end_block\nend_function\n");
    return lines;
}

@test
fn wasm_rows_round_trip() {
    let mut text = String::new();
    assert(wasm_samples(&mut text) > 400, "the table's rows");
    let mut o = wo::WObj::new();
    let mut err = String::new();
    if !asmr::wasm_module(&mut o, &text, &mut err) {
        eprint("ours does not assemble the samples: {}\n", err.as_str());
        assert(false, "the samples assemble");
    }
    let mut ours = Vector::<u8>::new();
    wo::write(&o, &mut ours);
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 || cli::on_wasm() {
        println("skipped: no WASI_SDK_PATH");
        return;
    }
    wasm_compare("the samples", &ours, &text, &sdk);
}

// Assemble `text` with the wasi-sdk's clang and compare its function bodies and imports with object
// `ours`.
fn wasm_compare(what: str, ours: &Vector<u8>, text: str, sdk: str) {
    let dir = format("{}/asm_wasm_{}", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let _ = fs::mkdir_all(&dir);
    let sp = format("{}/t.s", dir.as_str());
    let op = format("{}/t.o", dir.as_str());
    let f = stdio::fopen(&sp, "wb");
    unsafe stdio::fwrite(text.ptr(), 1, text.len(), f);
    unsafe stdio::fclose(f);
    let mut cmd = format(
        "\"{}/bin/clang\" --target=wasm32-wasip1 -msimd128 -mrelaxed-simd -mbulk-memory -mnontrapping-fptoint -mtail-call -matomics -c -Wa,--no-type-check \"{}\" -o \"{}\"",
        sdk,
        sp.as_str(),
        op.as_str(),
    );
    if cli::run_with(cmd.cstr(), null, null, null, "") != 0 {
        eprint("{}: the wasi-sdk's clang does not assemble {}\n", what, sp.as_str());
        assert(false, "the wasi-sdk's clang assembles it");
    }
    let theirs = cli::read_bytes(&op);
    let _ = fs::remove_all(&dir);
    let mut ba = Vector::<(usize, usize)>::new();
    let mut bb = Vector::<(usize, usize)>::new();
    assert(wasm_bodies(ours, &mut ba) && wasm_bodies(&theirs, &mut bb), "both are wasm modules");
    assert_eq(ba.len(), bb.len());
    let mut bad: u32 = 0;
    for k in 0..ba.len() {
        let (a0, a1) = ba[k];
        let (b0, b1) = bb[k];
        let mut p = a0;
        let mut q = b0;
        // Each step compares one instruction.
        while p < a1 && q < b1 {
            let mut sa = String::new();
            let mut sb = String::new();
            let la = wa::disassemble(ours.as_slice(), p, a1, &mut sa) as usize;
            let lb = wa::disassemble(&theirs, q, b1, &mut sb) as usize;
            let mut same = la != 0 && la == lb;
            for j in 0..la {
                same = same && ours[p + j] == theirs[q + j];
            }
            if !same {
                eprint("{}: body {}: ours '{}', the C compiler's '{}'\n", what, k, sa.as_str(), sb.as_str());
                bad += 1;
                if la == 0 || lb == 0 || bad > 30 {
                    break;
                }
            }
            p += la;
            q += lb;
        }
        if p != a1 || q != b1 {
            bad += 1;
        }
    }
    let ia = wasm_imports(ours);
    let ib = wasm_imports(&theirs);
    if ia.as_str() != ib.as_str() {
        eprint("{}: our imports\n{}the C compiler's\n{}", what, ia.as_str(), ib.as_str());
        bad += 1;
    }
    assert_eq(bad, 0);
}

// Every wasm module-level block of `path`: ours assembles it to the C compiler's code and imports.
fn wasm_blocks(path: str, sdk: str) {
    let src = cli::read_text(path);
    let s = src.as_str();
    let mut from: usize = 0;
    loop {
        let k = s.slice(from, s.len()).find("asm(M\"(");
        if k < 0 {
            break;
        }
        let st = from + k as usize + 7;
        let e = s.slice(st, s.len()).find(")\");");
        assert(e >= 0, "the block ends");
        let body = s.slice(st, st + e as usize);
        let mut o = wo::WObj::new();
        let mut err = String::new();
        if !asmr::wasm_module(&mut o, body, &mut err) {
            eprint("{}: ours does not assemble a block: {}\n", path, err.as_str());
            assert(false, "the block assembles");
        }
        let mut ours = Vector::<u8>::new();
        wo::write(&o, &mut ours);
        wasm_compare(path, &ours, body, sdk);
        from = st + e as usize;
    }
}

@test
fn wasm_module_assembly_matches_the_c_compiler() {
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 || cli::on_wasm() {
        return;
    }
    wasm_blocks("std/rt/libc.spc", &sdk);
    wasm_blocks("std/rt/libm.spc", &sdk);
}

// The code the wasm generator emits for `CORPUS` and std: every instruction decodes to a table row and
// encodes back to its bytes.
@test
fn wasm_generated_code_round_trips() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS);
    let r = p.run_raw(format("build --target=wasm \"{}/main.spc\"", p.dir()).as_str());
    assert(r.ok(), r.text());
    let mut objs = Vector::<String>::new();
    obj_files(format("{}/build/debug/raw", p.dir()).as_str(), &mut objs);
    assert(objs.len() > 5, "the build's objects");
    let mut insts: u64 = 0;
    let mut bad: u32 = 0;
    let mut re = Vector::<u8>::new();
    for i in 0..objs.len() {
        let o = cli::read_bytes(&objs[i]);
        let mut bodies = Vector::<(usize, usize)>::new();
        if !wasm_bodies(&o, &mut bodies) {
            continue;
        }
        for k in 0..bodies.len() {
            let (a0, a1) = bodies[k];
            let mut p2 = a0;
            while p2 < a1 {
                let mut n = wt::Ins::new(0);
                let l = wt::decode(&o, p2, a1, &mut n) as usize;
                insts += 1;
                if l == 0 {
                    eprint("{} body {} at {}: 0x{} decodes to no row\n", objs[i].as_str(), k, p2 - a0, hex(o[p2]));
                    bad += 1;
                    break;
                }
                re.clear();
                let mut f = wt::Field { at: 0, wide: false };
                let mut f2 = wt::Field { at: 0, wide: false };
                let mut same = wt::encode(&n, &mut re, &mut f, &mut f2) && re.len() == l;
                for j in 0..re.len() {
                    same = same && j < l && re[j] == o[p2 + j];
                }
                if !same {
                    if bad < 30 {
                        eprint(
                            "{} body {} at {}: re-encoded {} bytes, expected {}\n",
                            objs[i].as_str(),
                            k,
                            p2 - a0,
                            re.len(),
                            l,
                        );
                    }
                    bad += 1;
                }
                p2 += l;
            }
        }
    }
    assert(insts > 10000, "the corpus's code");
    assert_eq(bad, 0);
}

// ---- Intrinsics ----

// Every arm64 intrinsic row, its constant arguments 1, assembles to the C compiler's words.
@test
fn a64_intrinsics_match_the_c_compiler() {
    let imm: [i64; 8] = [1; 8];
    let known: [bool; 8] = [true; 8];
    let mut text = String::new();
    let mut words = Vector::<u32>::new();
    let mut bad: u32 = 0;
    let rows: [](str, str) = a64i::ROWS;
    for i in 0..rows.len() {
        let mut t = String::new();
        assert(intrin::expand(rows[i].1, imm[0..8], known[0..8], &mut t), rows[i].0);
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut e = String::new();
        let n0 = words.len();
        if !asmr::Asm::inline_a64(&t, false, &mut words, &mut rels, &mut e) {
            eprint("{}: '{}': {}\n", rows[i].0, t.as_str(), e.as_str());
            bad += 1;
            words.truncate(n0);
            continue;
        }
        text.push_string(&t);
        text.push_str("\n");
    }
    assert_eq(bad, 0);
    a64_oracle(&text, &words);
}

// Every wasm intrinsic row, its constant arguments 1, as a function of its signature: ours assembles
// it to the C compiler's bytes.
@test
fn wasm_intrinsics_match_the_c_compiler() {
    let imm: [i64; 18] = [1; 18];
    let known: [bool; 18] = [true; 18];
    let rows: [](str, str) = wasmi::ROWS;
    let sigs: []str = wasmi::SIGS;
    let mut text = String::new();
    for i in 0..rows.len() {
        let mut t = String::new();
        assert(intrin::expand(rows[i].1, imm[0..18], known[0..18], &mut t), rows[i].0);
        text.format_into(
            ".functype f{} {}\n.globl f{}\n.type f{},@function\nf{}:\n.functype f{} {}\n{}\nend_function\n",
            i,
            sigs[i],
            i,
            i,
            i,
            i,
            sigs[i],
            t.as_str(),
        );
    }
    let mut o = wo::WObj::new();
    let mut err = String::new();
    if !asmr::wasm_module(&mut o, &text, &mut err) {
        eprint("ours does not assemble the intrinsics: {}\n", err.as_str());
        assert(false, "the intrinsics assemble");
    }
    let mut ours = Vector::<u8>::new();
    wo::write(&o, &mut ours);
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 || cli::on_wasm() {
        println("skipped: no WASI_SDK_PATH");
        return;
    }
    wasm_compare("the intrinsics", &ours, &text, &sdk);
}

// Every x86-64 intrinsic row and SSE4.1 rounding row, its constant arguments 1, assembles to the C
// compiler's bytes.
@test
fn x64_intrinsics_match_the_c_compiler() {
    let imm: [i64; 8] = [1; 8];
    let known: [bool; 8] = [true; 8];
    let mut text = String::new();
    let mut bytes = Vector::<u8>::new();
    let mut ends = Vector::<u32>::new();
    let mut bad: u32 = 0;
    let mut vtext = String::new();
    let mut vbytes = Vector::<u8>::new();
    let mut vends = Vector::<u32>::new();
    let all: [](str, str) = x64i::ROWS;
    let sse41: [](str, str) = x64i::SSE41_ROWS;
    for i in 0..all.len() + sse41.len() {
        let row = if i < all.len() {
            all[i]
        } else {
            sse41[i - all.len()]
        };
        let mut t = String::new();
        assert(intrin::expand(row.1, imm[0..8], known[0..8], &mut t), row.0);
        let mut lines = t.split("\n");
        loop {
            let line = switch lines.next() {
                Some(l) => l,
                None => {
                    break;
                },
            };
            let mut rels = Vector::<asmr::InlRel>::new();
            let mut e = String::new();
            let n0 = bytes.len();
            if !asmr::Asm::inline_x64(line, false, &mut bytes, &mut rels, &mut e) {
                eprint("{}: '{}': {}\n", row.0, line, e.as_str());
                bad += 1;
                bytes.truncate(n0);
                continue;
            }
            text.push_str(line);
            text.push_str("\n");
            ends.push(bytes.len() as u32);
            // In a body compiled for AVX a legacy SSE statement takes its VEX form, but SHA's, which have none.
            if line.starts_with("v") || line.find("%xmm") < 0 || line.starts_with("sha") {
                continue;
            }
            let v0 = vbytes.len();
            let mut d = String::new();
            if !asmr::Asm::inline_x64(line, true, &mut vbytes, &mut rels, &mut e) || vbytes[v0] != 0xC4 && vbytes[v0] != 0xC5 || xa::disassemble(
                &vbytes,
                v0,
                &mut d,
            ) as usize != vbytes.len() - v0 {
                eprint("{}: '{}': no VEX form\n", row.0, line);
                bad += 1;
                vbytes.truncate(v0);
                continue;
            }
            vtext.push_string(&d);
            vtext.push_str("\n");
            vends.push(vbytes.len() as u32);
        }
    }
    assert_eq(bad, 0);
    x64_oracle(&text, &bytes, &ends);
    assert(vends.len() > 100, "the legacy SSE statements");
    x64_oracle(&vtext, &vbytes, &vends);
}

// An intrinsic that computes from its arguments alone is pure; one that touches the tile registers or
// their configuration (AMX) is not, so the optimizer neither removes nor reorders it (`intrin::pure`).
@test
fn tile_intrinsics_are_not_pure() {
    assert(intrin::pure("x86_64", "_mm_add_epi32"), "_mm_add_epi32");
    let tiles: []str = [
        "_tile_loadconfig",
        "_tile_storeconfig",
        "_tile_release",
        "_tile_loadd",
        "_tile_stored",
        "_tile_zero",
        "_tile_dpbssd",
        "_tile_dpbsud",
        "_tile_dpbusd",
        "_tile_dpbuud",
    ];
    for i in 0..tiles.len() {
        assert(intrin::has("x86_64", tiles[i]) && !intrin::pure("x86_64", tiles[i]), tiles[i]);
    }
}

// The general registers a template reads only as addresses, and their renaming, all at once
// (`intrin::gp_addresses`, `grename`): a register outside a memory operand, a 32-bit address, or an
// instruction that touches a register it does not name leaves the template as it is (all bits).
@test
fn templates_read_their_addresses_from_any_registers() {
    assert_eq(intrin::gp_addresses("tileloadd (%rsi,%rdx), %tmm4"), 1u64 << 6 | 1u64 << 2);
    assert_eq(intrin::gp_addresses("vmaskmovps %xmm1, %xmm0, (%rdi) {%k1}"), 1u64 << 7);
    assert_eq(intrin::gp_addresses("vpaddd %xmm1, %xmm0, %xmm0"), 0);
    assert_eq(intrin::gp_addresses("movq %rdi, %xmm0"), ~0u64);
    assert_eq(intrin::gp_addresses("movl (%edi), %eax"), ~0u64);
    assert_eq(intrin::gp_addresses("mulq (%rdi)"), ~0u64);
    assert_eq(intrin::gp_addresses("ldtilecfg (%rdi)\nrdtscp"), ~0u64);
    assert_eq(intrin::gp_addresses("mulps (%rsi), %xmm0"), 1u64 << 6);
    let from: [u8; 2] = [6, 2];
    let to: [u8; 2] = [2, 12];
    let mut out = String::new();
    intrin::grename("tileloadd (%rsi,%rdx), %tmm4", from[0..2], to[0..2], &mut out);
    assert_eq(out.as_str(), "tileloadd (%rdx,%r12), %tmm4");
}

// A row's constant arguments by index, of one digit or more, and their multiples (`intrin::expand`).
@test
fn row_immediates_expand_by_index() {
    let imm: [i64; 18] = [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51];
    let known: [bool; 18] = [true; 18];
    let mut t = String::new();
    assert(
        intrin::expand("i8x16.shuffle @2, @12, @(17*2+1), @(3*4-2)", imm[0..18], known[0..18], &mut t),
        "the row expands",
    );
    assert_eq(t.as_str(), "i8x16.shuffle 6, 36, 103, 34");
    let unknown: [bool; 18] = [false; 18];
    let mut u = String::new();
    assert(!intrin::expand("@12", imm[0..18], unknown[0..18], &mut u), "an argument of no constant value");
}

// The vector registers a template names and writes, and its renaming (`intrin::vnames`, `vwrites`,
// `vrename`), which the backends use to read an argument where its register holds it.
@test
fn template_registers_read_written_and_renamed() {
    let a = "fmla v0.4s, v2.4s, v1.4s\nfmov w0, s0";
    assert(intrin::vnames(true, a, 2) && !intrin::vnames(true, a, 3), "arm64 names");
    assert(intrin::vwrites(true, a, 0) && !intrin::vwrites(true, a, 1) && !intrin::vwrites(true, a, 2), "arm64 writes");
    assert(intrin::vwrites(true, "ldp q1, q2, [x0]", 2), "a load writes every operand");
    assert(intrin::vwrites(true, "ld1 { v3.s }[1], [x0]", 3), "a register list");
    assert(!intrin::vnames(true, "b.ne 1f\nadd x1, x1, #0x1b", 1), "no register in a branch or an immediate");
    let tbl = "tbl v0.16b, { v0.16b, v1.16b }, v2.16b";
    let listed = intrin::vlisted(tbl, 0) && intrin::vlisted(tbl, 1);
    assert(listed && !intrin::vlisted(tbl, 2), "a register list keeps its registers");
    assert(!intrin::vlisted("tbl v0.16b, { v0.16b }, v1.16b", 0), "a list of one register is any register");
    let mut o = String::new();
    let f: []u32 = [1, 0];
    let t: []u32 = [17, 5];
    intrin::vrename(true, a, f, t, (99, 99), &mut o);
    assert_eq(o.as_str(), "fmla v5.4s, v2.4s, v17.4s\nfmov w0, s5");
    // One instruction that writes its first source: the sources read the argument's register, the
    // destination stays; never for an instruction that reads its destination or for several instructions.
    let fm = "fmax v0.4s, v0.4s, v1.4s";
    assert(intrin::vsplit_dest(true, fm, 0) && !intrin::vsplit_dest(true, fm, 1), "a split destination");
    assert(!intrin::vsplit_dest(true, "bsl v0.16b, v0.16b, v1.16b", 0), "a bit select reads its destination");
    assert(!intrin::vsplit_dest(true, "xtn2 v0.16b, v0.8h", 0), "a narrowing into the high half");
    assert(!intrin::vsplit_dest(true, "mov v0.s[1], v0.s[0]", 0), "a lane destination");
    assert(!intrin::vsplit_dest(true, a, 0), "several instructions");
    let vx = "vaddps %xmm1, %xmm0, %xmm0";
    assert(intrin::vsplit_dest(false, vx, 0) && !intrin::vsplit_dest(false, vx, 1), "an x86-64 three-operand form");
    assert(!intrin::vsplit_dest(false, "addps %xmm1, %xmm0", 0), "a two-operand form reads its destination");
    assert(!intrin::vsplit_dest(false, "vfmadd231ps %xmm2, %xmm1, %xmm0", 0), "a fused multiply-add reads it");
    let mut os = String::new();
    let fs: []u32 = [0];
    let ts: []u32 = [21];
    intrin::vrename(true, fm, fs, ts, (0, 19), &mut os);
    assert_eq(os.as_str(), "fmax v21.4s, v19.4s, v1.4s");
    let mut ox = String::new();
    intrin::vrename(false, vx, fs, ts, (0, 19), &mut ox);
    assert_eq(ox.as_str(), "vaddps %xmm1, %xmm19, %xmm21");
    let x = "vpcmpd $2, %ymm1, %ymm0, %k0\naddps %xmm1, %xmm0";
    assert(intrin::vwrites(false, x, 0) && !intrin::vwrites(false, x, 1), "x86-64 writes the last operand");
    assert(intrin::vwrites(false, "vpgatherdd %xmm2, (%rdi,%xmm1,4), %xmm0", 2), "a gather writes its mask");
    let mut o2 = String::new();
    let f2: []u32 = [1];
    let t2: []u32 = [12];
    intrin::vrename(false, x, f2, t2, (99, 99), &mut o2);
    assert_eq(o2.as_str(), "vpcmpd $2, %ymm12, %ymm0, %k0\naddps %xmm12, %xmm0");
}

// Selects of integers and pointers on a computed condition, in every form the generators fold (plain, a
// constant side, an increment, an absolute value, a maximum with 0, a 0 or 1, 32-bit and pointer ones): no
// conditional branch, as the constant-time check relies on (`lir::ct`), on x86-64, arm64 and wasm32.
const SELECTS: str = M"(lir ptr 8
sym @sel fn global
fn @sel
  sig (i64, i64, i64, i32, ptr, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i32, v4: ptr, v5: ptr):
  v6 = icmp.ult v0, v1
  v7 = select.i64 v6, v1, v2
  v8 = iconst.i64 7
  v9 = select.i64 v6, v8, v7
  v10 = select.i64 v6, v9, v8
  v11 = iconst.i64 1
  v12 = add.i64 v10, v11
  v13 = select.i64 v6, v12, v10
  v14 = iconst.i64 0
  v15 = sub.i64 v14, v13
  v16 = icmp.slt v13, v14
  v17 = select.i64 v16, v15, v13
  v18 = icmp.sgt v17, v14
  v19 = select.i64 v18, v17, v14
  v20 = select.i64 v6, v11, v14
  v21 = iconst.i32 9
  v22 = select.i32 v6, v3, v21
  v23 = select.ptr v6, v4, v5
  v24 = ptrtoint.i64 v23
  v25 = sext.i64 v22
  v26 = add.i64 v19, v20
  v27 = add.i64 v26, v25
  v28 = xor.i64 v27, v24
  ret v28
)";

// `SELECTS` with 4-byte pointers.
const SELECTS32: str = M"(lir ptr 4
sym @sel fn global
fn @sel
  sig (i64, i64, i64, i32, ptr, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i32, v4: ptr, v5: ptr):
  v6 = icmp.ult v0, v1
  v7 = select.i64 v6, v1, v2
  v8 = iconst.i64 7
  v9 = select.i64 v6, v8, v7
  v10 = select.i64 v6, v9, v8
  v11 = iconst.i64 1
  v12 = add.i64 v10, v11
  v13 = select.i64 v6, v12, v10
  v14 = iconst.i64 0
  v15 = sub.i64 v14, v13
  v16 = icmp.slt v13, v14
  v17 = select.i64 v16, v15, v13
  v18 = icmp.sgt v17, v14
  v19 = select.i64 v18, v17, v14
  v20 = select.i64 v6, v11, v14
  v21 = iconst.i32 9
  v22 = select.i32 v6, v3, v21
  v23 = select.ptr v6, v4, v5
  v24 = ptrtoint.i32 v23
  v25 = sext.i64 v22
  v26 = add.i64 v19, v20
  v27 = add.i64 v26, v25
  v28 = zext.i64 v24
  v29 = xor.i64 v27, v28
  ret v29
)";

@test
fn integer_selects_compile_without_a_branch() {
    let mut err = String::new();
    let pk = lparse::parse(SELECTS, &mut err).unwrap();
    let fs_: [u32; 1] = [pk.find_symbol("sel")];
    let ds = Vector::<u32>::new();
    // x86-64: cmov, no jcc.
    let mut o = Vector::<u8>::new();
    assert(
        nat::object(
            &pk,
            tgt::axis_index("linux", false),
            tgt::axis_index("x86_64", true),
            fs_[0..1],
            ds[0..0],
            "",
            &mut o,
            &mut err,
        ),
        err.as_str(),
    );
    let t = text_section(&o);
    let mut all = String::new();
    let mut k: usize = 0;
    while k < t.len() {
        let mut s = String::new();
        let n = xa::disassemble(&t, k, &mut s);
        assert(n != 0, "the code decodes");
        all.push_string(&s);
        all.push_str("\n");
        k += n as usize;
    }
    let mut jcc = false;
    for line in all.as_str().split("\n") {
        jcc = jcc || line.trim().starts_with("j") && !line.trim().starts_with("jmp");
    }
    assert(!jcc && all.as_str().find("cmov") >= 0, all.as_str());
    // arm64: csel and its forms, no conditional branch.
    o.clear();
    assert(
        nat::object(
            &pk,
            tgt::axis_index("macos", false),
            tgt::axis_index("aarch64", true),
            fs_[0..1],
            ds[0..0],
            "",
            &mut o,
            &mut err,
        ),
        err.as_str(),
    );
    let c = text_section(&o);
    all.clear();
    for q in 0..c.len() / 4 {
        assert(aa::disassemble(le(&c, 4 * q, 4) as u32, &mut all), "the word disassembles");
        all.push_str("\n");
    }
    let a = all.as_str();
    assert(a.find("b.") < 0 && a.find("cbz") < 0 && a.find("cbnz") < 0 && a.find("tbz") < 0 && a.find("tbnz") < 0, a);
    assert(a.find("csel") >= 0, a);
    // wasm32: select, no conditional branch.
    o.clear();
    let pw = lparse::parse(SELECTS32, &mut err).unwrap();
    let fw: [u32; 1] = [pw.find_symbol("sel")];
    assert(
        nat::object(
            &pw,
            tgt::axis_index("wasm", false),
            tgt::axis_index("wasm32", true),
            fw[0..1],
            ds[0..0],
            "",
            &mut o,
            &mut err,
        ),
        err.as_str(),
    );
    let w_str = disasm_wasm_bodies(&o, 1);
    let w = w_str.as_str();
    assert(w.find("br_if") < 0 && w.find("\nif") < 0 && w.find("select") >= 0, w);
}

@test
fn a_stored_and_returned_result_takes_the_return_register() {
    let lir = M"(lir ptr 8
sym @g fn global
sym @sr fn global
fn @sr
  sig (ptr) -> i32
b0(v0: ptr):
  call @g() : () -> void
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 2
  v3 = add.i32 v1, v2
  store v3, v0 align 2
  ret v3
)";
    let all = code_of(lir, "sr", "macos", "aarch64", false);
    assert(all.as_str().find("add w0, ") >= 0 && all.as_str().find("mov x0") < 0, all.as_str());
}

fn disasm_wasm_bodies(o: &Vector<u8>, want_bodies: usize) String {
    let mut bodies = Vector::<(usize, usize)>::new();
    assert(wasm_bodies(o, &mut bodies) && bodies.len() == want_bodies, "wasm body count");
    let mut all = String::new();
    for bi in 0..bodies.len() {
        let (w0, w1) = bodies[bi];
        let mut p2 = w0;
        while p2 < w1 {
            let mut s = String::new();
            let l = wa::disassemble(o.as_slice(), p2, w1, &mut s) as usize;
            assert(l != 0, "the body decodes");
            all.push_string(&s);
            all.push_byte(b'\n');
            p2 += l;
        }
    }
    return all;
}

// The disassembly of function `name` of LIR `text`, compiled for target `os`/`isa` (sibling calls when
// `tail`), one instruction a line.
fn code_of(text: str, name: str, os: str, isa: str, tail: bool) String {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let mut pk = q.unwrap();
    pk.tail = tail;
    let fs_: [u32; 1] = [pk.find_symbol(name)];
    let ds = Vector::<u32>::new();
    let mut o = Vector::<u8>::new();
    let ok = nat::object(
        &pk,
        tgt::axis_index(os, false),
        tgt::axis_index(isa, true),
        fs_[0..1],
        ds[0..0],
        "",
        &mut o,
        &mut err,
    );
    assert(ok, err.as_str());
    if isa == "wasm32" {
        return disasm_wasm_bodies(&o, 1);
    }
    let code = text_section(&o);
    let mut all = String::new();
    if isa == "x86_64" {
        let mut k: usize = 0;
        while k < code.len() {
            let n = xa::disassemble(&code, k, &mut all);
            assert(n != 0, "the code decodes");
            all.push_str("\n");
            k += n as usize;
        }
        return all;
    }
    for k in 0..code.len() / 4 {
        assert(aa::disassemble(le(&code, 4 * k, 4) as u32, &mut all), "the word disassembles");
        all.push_str("\n");
    }
    return all;
}

// A fill of a constant size stores 32 bytes per instruction on arm64 (`stp` of q31 from `movi`) and 16 on
// x86-64 (`movdqu` of a `pxor`ed register), and calls nothing: the value that lives across it keeps its
// argument register, with no callee-saved register to save.
@test
fn a_constant_fill_stores_vectors_and_calls_nothing() {
    let lir = M"(lir ptr 8
sym @fz fn global
fn @fz
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 128
  memset v0, v2, v3
  v4 = iconst.i64 1
  v5 = add.i64 v1, v4
  ret v5
)";
    let a = code_of(lir, "fz", "macos", "aarch64", false);
    assert(a.as_str().find("stp q31, q31") >= 0, a.as_str());
    assert(a.as_str().find("str xzr") < 0, a.as_str());
    assert(a.as_str().find("x19") < 0, a.as_str());
    let x = code_of(lir, "fz", "linux", "x86_64", false);
    assert(
        (x.as_str().find("pxor") >= 0 || x.as_str().find("xorps") >= 0) && x.as_str().find("movdqu") >= 0,
        x.as_str(),
    );
    for r in ["%rbx", "%r12", "%r13", "%r14", "%r15"] {
        assert(x.as_str().find(r) < 0, x.as_str());
    }
}

// An indirect sibling call loads its callee straight into x16, which its `br` reads, with no move.
@test
fn an_indirect_sibling_call_loads_its_callee_into_x16() {
    let lir = M"(lir ptr 8
sym @vcall fn global
fn @vcall
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v1+16 align 3
  v3 = call.ind.i64 v2(v0) : (ptr) -> i64
  ret v3
)";
    let a = code_of(lir, "vcall", "macos", "aarch64", true);
    assert(a.as_str().find("br x16") >= 0, a.as_str());
    assert(a.as_str().find("mov x16") < 0, a.as_str());
}

// A shift's count masked to the width and then extended (`x << (n & 63)` of a 32-bit `n`) shifts by `n`'s
// register: the hardware takes the count modulo the width, so neither the mask nor the extension runs.
@test
fn an_extended_shift_mask_folds_into_the_shift() {
    let lir = M"(lir ptr 8
sym @shl fn global
fn @shl
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 63
  v3 = and.i32 v1, v2
  v4 = zext.i64 v3
  v5 = shl.i64 v0, v4
  ret v5
)";
    let a = code_of(lir, "shl", "macos", "aarch64", false);
    assert(a.as_str().find("and ") < 0 && a.as_str().find("lsl") >= 0, a.as_str());
    let x = code_of(lir, "shl", "linux", "x86_64", false);
    assert(x.as_str().find("and") < 0 && x.as_str().find("shl") >= 0, x.as_str());
}

// A loop counter carried extended (`lir::loops::wide_ivs`): its 32-bit step's result, which clears the
// bits above, is the extension the back edge passes (`lv::FOLD_ZX32`), so x86-64 copies nothing.
const WIDE_COUNTER: str = M"(lir ptr 8
sym @strided fn global
fn @strided
  sig (ptr, i32, i32) -> i64
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 0
  v4 = iconst.i64 0
  v5 = icmp.ne v1, v3
  br v5, b1(v4, v4), b3
b1(v6: i64, v7: i64):
  v8 = trunc.i32 v6
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = add.i64 v7, v10
  v12 = add.i32 v8, v2
  v13 = icmp.ult v12, v1
  v14 = zext.i64 v12
  br v13, b1(v14, v11), b2(v11)
b2(v15: i64):
  ret v15
b3:
  ret v4
)";

@test
fn a_32_bit_step_is_its_own_extension() {
    let x = code_of(WIDE_COUNTER, "strided", "linux", "x86_64", false);
    assert(x.as_str().find("addl %edx, %ecx") >= 0 && x.as_str().find("movl %") < 0, x.as_str());
}

// A call of a rare block whose arguments are constants and symbol addresses (a panic's message parts) is
// one call of the object's thunk for them (`const_call`): the site sets no argument register.
const THUNKED_CALL: str = M"(lir ptr 8
sym @site fn global
sym @note fn global
sym @msg data local
data @msg size 4 align 0 ro bytes 61626364
fn @site
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: unlikely
  v3 = symaddr @msg
  v4 = iconst.i64 4
  call @note(v3, v4) : (ptr, i64) -> void
  v5 = iconst.i64 7
  ret v5
b2:
  v6 = add.i64 v0, v0
  ret v6
)";

@test
fn a_rare_call_of_constants_calls_a_thunk() {
    let a = code_of(THUNKED_CALL, "site", "macos", "aarch64", true);
    assert(a.as_str().find("adrp") < 0 && a.as_str().find("bl ") >= 0, a.as_str());
    let x = code_of(THUNKED_CALL, "site", "linux", "x86_64", true);
    assert(x.as_str().find("(%rip)") < 0 && x.as_str().find("call") >= 0, x.as_str());
}

// A loop counter's zero on the edge into a frame a branch sets up is `xor`: that code runs after the
// branch read its condition (`entry_code`). The one between the test and its branch keeps the flags.
const ZERO_INTO_FRAME: str = M"(lir ptr 8
sym @count fn global
sym @g fn global
fn @count
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b3(v1), b1
b1:
  jmp b2(v1, v0)
b2(v3: i32, v4: i32):
  v5 = call.i32 @g(v3) : (i32) -> i32
  v6 = xor.i32 v3, v5
  v7 = iconst.i32 1
  v8 = sub.i32 v4, v7
  v9 = icmp.ne v8, v1
  br v9, b2(v6, v8), b3(v6)
b3(v10: i32):
  ret v10
)";

@test
fn a_zero_into_a_frame_is_xor() {
    let x = code_of(ZERO_INTO_FRAME, "count", "linux", "x86_64", false);
    let at = x.as_str().find("pushq");
    let to = x.as_str().find("call");
    assert(at >= 0 && to > at, x.as_str());
    let setup = x.as_str().slice(at as usize, to as usize);
    assert(setup.find("$0,") < 0 && setup.find("xorl") >= 0, x.as_str());
}

// The callee of an indirect call, loaded right before it, takes a register no argument takes (`def`,
// `callee_next`): the call branches through the loaded register with no move, and on x86-64 with no copy
// on the stack (`ctarget`).
const CALLEE_IN_ARG: str = M"(lir ptr 8
sym @total fn global
sym @tab data global
fn @total
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = symaddr @tab
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = load.i64 v0 align 3
  v5 = mul.i64 v4, v4
  ret v5
b2:
  v6 = load.ptr v1+16 align 3
  v7 = call.ind.i64 v6(v0) : (ptr) -> i64
  ret v7
)";

@test
fn an_indirect_callee_loads_into_the_register_it_calls() {
    let a = code_of(CALLEE_IN_ARG, "total", "macos", "aarch64", false);
    let at = a.as_str().find("blr x");
    assert(at >= 0, a.as_str());
    let r = a.as_str().slice(at as usize + 4, at as usize + 7).trim();
    assert(a.as_str().contains(format("ldr {}, [x1, #16]", r).as_str()), a.as_str());
    let x = code_of(CALLEE_IN_ARG, "total", "linux", "x86_64", false);
    if x.as_str().contains("callq *16(%rsi)") {
        assert(x.as_str().find("(%rsp)") < 0, x.as_str());
    } else {
        let xc = x.as_str().find("callq *%");
        assert(xc >= 0, x.as_str());
        let end = x.as_str().slice(xc as usize + 7, x.len()).find_byte(b'\n');
        let xr = x.as_str().slice(xc as usize + 7, xc as usize + 7 + end as usize);
        assert(
            x.as_str().contains(format("movq 16(%rsi), {}", xr).as_str()) && x.as_str().find("(%rsp)") < 0,
            x.as_str(),
        );
    }
}

// Compact proved encodings across x86-64 (`testb`, `andl`, `movl` for `& 0xFFFFFFFF`), AArch64 (24-bit
// `add` split into two immediate `add`s), and Wasm (stack-slot offset folded into load/store memarg).
const COMPACT_X64_AND_TEST: str = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 64
  v2 = and.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 4660
  v6 = and.i64 v0, v5
  ret v6
b2:
  v7 = iconst.i64 4294967295
  v8 = and.i64 v0, v7
  ret v8
)";

const COMPACT_A64_ADD24: str = M"(lir ptr 8
sym @g fn global
fn @g
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 74565
  v2 = add.i64 v0, v1
  ret v2
)";

const COMPACT_WASM_SLOT: str = M"(lir ptr 4
sym @h fn global
fn @h
  sig (i32) -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s1
  store v0, v1+4 align 2
  v2 = load.i32 v1+4 align 2
  ret v2
)";

@test
fn proved_compact_encodings_fire_across_targets() {
    let x = code_of(COMPACT_X64_AND_TEST, "f", "linux", "x86_64", false);
    assert(x.as_str().find("testb") >= 0 && x.as_str().find("testq") < 0, x.as_str());
    assert(x.as_str().find("andl") >= 0 && x.as_str().find("andq") < 0, x.as_str());
    assert(x.as_str().find("movl %edi, %eax") >= 0, x.as_str());

    let a = code_of(COMPACT_A64_ADD24, "g", "macos", "aarch64", false);
    assert(a.as_str().find("lsl #12") >= 0 && a.as_str().find("movz") < 0 && a.as_str().find("movk") < 0, a.as_str());

    let w = code_of(COMPACT_WASM_SLOT, "h", "wasm", "wasm32", false);
    assert(w.as_str().find("i32.store 20") >= 0 && w.as_str().find("i32.load 20") >= 0, w.as_str());
    assert(w.as_str().find("i32.const 16") < 0, w.as_str());
}

const TAIL_CALL_LIR_64: str = M"(lir ptr 8
sym @even fn global
sym @odd fn global
sym @dispatch fn global
fn @even
  sig (i64) -> i32
  tail_call
b0(v0: i64):
  v1 = call.i32 @odd(v0) : (i64) -> i32
  ret v1
fn @odd
  sig (i64) -> i32
  tail_call
b0(v0: i64):
  v1 = call.i32 @even(v0) : (i64) -> i32
  ret v1
fn @dispatch
  sig (ptr, ptr, ptr, ptr) -> i32
  tail_call
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.ptr v3 align 3
  v5 = call.ind.i32 v4(v0, v1, v2, v3) : (ptr, ptr, ptr, ptr) -> i32
  ret v5
)";

const TAIL_CALL_LIR_WASM: str = M"(lir ptr 4
sym @even fn global
sym @odd fn global
sym @dispatch fn global
fn @even
  sig (i64) -> i32
  tail_call
b0(v0: i64):
  v1 = call.i32 @odd(v0) : (i64) -> i32
  ret v1
fn @odd
  sig (i64) -> i32
  tail_call
b0(v0: i64):
  v1 = call.i32 @even(v0) : (i64) -> i32
  ret v1
fn @dispatch
  sig (ptr, ptr, ptr, ptr) -> i32
  tail_call
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.ptr v3 align 2
  v5 = call.ind.i32 v4(v0, v1, v2, v3) : (ptr, ptr, ptr, ptr) -> i32
  ret v5
)";

const TAIL_CALL_STACK_ARGS_64: str = M"(lir ptr 8
sym @many fn global
sym @caller fn global
fn @many
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64):
  ret v8
fn @caller
  sig (i64) -> i64
  tail_call
b0(v0: i64):
  v1 = call.i64 @many(v0, v0, v0, v0, v0, v0, v0, v0, v0) : (i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  ret v1
)";

@test
fn tail_call_lowers_across_arm64_x64_win64_and_wasm32() {
    // LIR text round-trip preserves `tail_call`.
    let mut err = String::new();
    let pk0 = lparse::parse(TAIL_CALL_LIR_64, &mut err).unwrap();
    let mut printed = String::new();
    lprint::print_package(&pk0, &mut printed);
    assert(printed.as_str().find("  tail_call\n") >= 0, printed.as_str());
    let pk1 = lparse::parse(&printed, &mut err).unwrap();
    assert(
        pk1.bodies[pk1.syms[pk1.find_symbol("dispatch") as usize].def as usize].tail_call,
        "round-trip keeps tail_call",
    );

    // Even with `pk.tail == false` (debug/test), `tail_call` emits guaranteed sibling jumps.
    let a_dir = code_of(TAIL_CALL_LIR_64, "even", "macos", "aarch64", false);
    assert(a_dir.as_str().find("b ") >= 0 && a_dir.as_str().find("bl ") < 0, a_dir.as_str());
    let a_ind = code_of(TAIL_CALL_LIR_64, "dispatch", "macos", "aarch64", false);
    assert(a_ind.as_str().find("br x16") >= 0 && a_ind.as_str().find("blr ") < 0, a_ind.as_str());

    let x_dir = code_of(TAIL_CALL_LIR_64, "even", "linux", "x86_64", false);
    assert(x_dir.as_str().find("jmp") >= 0 && x_dir.as_str().find("call") < 0, x_dir.as_str());
    let x_ind = code_of(TAIL_CALL_LIR_64, "dispatch", "linux", "x86_64", false);
    assert(
        (x_ind.as_str().find("jmpq *%") >= 0 || x_ind.as_str().find("jmpq *(") >= 0) && x_ind.as_str().find("call") < 0,
        x_ind.as_str(),
    );

    // Windows x64 indirect sibling tail call must use SEH-valid REX.W jmp r64 (`48/49 FF E0..E7`).
    let w_ind = code_of(TAIL_CALL_LIR_64, "dispatch", "windows", "x86_64", false);
    assert(w_ind.as_str().find("jmpq *%") >= 0 && w_ind.as_str().find("call") < 0, w_ind.as_str());
    let ds: [u32; 0] = [];
    let mut win_o = Vector::<u8>::new();
    let fwin: [u32; 1] = [pk0.find_symbol("dispatch")];
    assert(
        nat::object(
            &pk0,
            tgt::axis_index("windows", false),
            tgt::axis_index("x86_64", true),
            fwin[0..1],
            ds[0..0],
            "",
            &mut win_o,
            &mut err,
        ),
        err.as_str(),
    );
    let win_code = text_section(&win_o);
    let mut saw_rexw_jmp = false;
    for k in 0..win_code.len() {
        if k + 2 < win_code.len() && (win_code[k] == 0x48 || win_code[k] == 0x49) && win_code[k + 1] == 0xFF && win_code[k + 2] >= 0xE0 && win_code[k + 2] <= 0xE7 {
            saw_rexw_jmp = true;
            break;
        }
    }
    assert(saw_rexw_jmp, "win64 indirect tail call emits REX.W jmp r64");

    // Wasm32 emits `return_call`, `return_call_indirect`, and `+tail-call` target feature.
    let pw = lparse::parse(TAIL_CALL_LIR_WASM, &mut err).unwrap();
    let fw: [u32; 3] = [pw.find_symbol("even"), pw.find_symbol("odd"), pw.find_symbol("dispatch")];
    let mut wo_bytes = Vector::<u8>::new();
    assert(
        nat::object(
            &pw,
            tgt::axis_index("wasm", false),
            tgt::axis_index("wasm32", true),
            fw[0..3],
            ds[0..0],
            "",
            &mut wo_bytes,
            &mut err,
        ),
        err.as_str(),
    );
    let w_all = disasm_wasm_bodies(&wo_bytes, 3);
    assert(w_all.as_str().find("return_call ") >= 0, w_all.as_str());
    assert(w_all.as_str().find("return_call_indirect ") >= 0, w_all.as_str());
    let mut has_tf = false;
    let feat = "tail-call";
    for k in 0..wo_bytes.len() {
        if k + feat.len() <= wo_bytes.len() {
            let mut m = true;
            for j in 0..feat.len() {
                if wo_bytes[k + j] != feat.byte_at(j) {
                    m = false;
                    break;
                }
            }
            if m {
                has_tf = true;
                break;
            }
        }
    }
    assert(has_tf, "wasm object records tail-call target feature");

    // Backend refuses a `@tail_call` function whose callee requires stack-passed arguments.
    let ps = lparse::parse(TAIL_CALL_STACK_ARGS_64, &mut err).unwrap();
    let fs_: [u32; 1] = [ps.find_symbol("caller")];
    for pair in [("macos", "aarch64"), ("linux", "x86_64"), ("windows", "x86_64")] {
        let mut rej = Vector::<u8>::new();
        err.clear();
        let ok = nat::object(
            &ps,
            tgt::axis_index(pair.0, false),
            tgt::axis_index(pair.1, true),
            fs_[0..1],
            ds[0..0],
            "",
            &mut rej,
            &mut err,
        );
        assert(!ok && err.as_str().find("tail call in '@tail_call' function") >= 0, err.as_str());
    }
}

@test
fn x64_evex_rm_and_broadcast_encodings() {
    let mut c = x::Code::new();
    // vbroadcastss 4(%rdx,%rax,4), %zmm9
    c.evex_rm(0x66, 2, 0x18, false, 2, 9, 0, x::ix(x::RDX, x::RAX, 2, 4), 4);
    // vbroadcastsd 8(%rdi), %zmm17
    c.evex_rm(0x66, 2, 0x19, true, 2, 17, 0, x::at(x::RDI, 8), 8);
    // vmulps 4(%rdx,%rax,4){1to16}, %zmm8, %zmm9
    c.evex_rm_bcst(0, 1, 0x59, false, 2, 9, 8, x::ix(x::RDX, x::RAX, 2, 4), 4);
    // vaddpd 8(%rdi){1to8}, %zmm16, %zmm17
    c.evex_rm_bcst(0x66, 1, 0x58, true, 2, 17, 16, x::at(x::RDI, 8), 8);
    let want: [u8; 30] = [
        0x62,
        0x72,
        0x7D,
        0x48,
        0x18,
        0x4C,
        0x82,
        0x01,
        0x62,
        0xE2,
        0xFD,
        0x48,
        0x19,
        0x4F,
        0x01,
        0x62,
        0x71,
        0x3C,
        0x58,
        0x59,
        0x4C,
        0x82,
        0x01,
        0x62,
        0xE1,
        0xFD,
        0x50,
        0x58,
        0x4F,
        0x01,
    ];
    assert_eq(c.b.len(), 30);
    for i in 0..30usize {
        assert_eq(c.b[i], unsafe want[i]);
    }
}

// A cheap vector constant (`wconst` all-zero) passed to multiple loop-header accumulators
// rematerializes directly into each accumulator register on the entry edge instead of copying from
// a single zero register.
@test
fn cheap_vector_zero_rematerializes_directly_on_edge() {
    let lir = M"(lir ptr 8
sym @sum4 fn global
fn @sum4
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 16
  v4 = wconst.v4i32 0x0, 0x0
  jmp b1(v2, v4, v4, v4, v4)
b1(v5: i64, v6: v4i32, v7: v4i32, v8: v4i32, v9: v4i32):
  v10 = ptradd v0, v5 * 4
  v11 = load.v4i32 v10 align 2
  v12 = load.v4i32 v10+16 align 2
  v13 = load.v4i32 v10+32 align 2
  v14 = load.v4i32 v10+48 align 2
  v15 = add.v4i32 v6, v11
  v16 = add.v4i32 v7, v12
  v17 = add.v4i32 v8, v13
  v18 = add.v4i32 v9, v14
  v19 = add.i64 v5, v3
  v20 = icmp.ult v19, v1
  br v20, b1(v19, v15, v16, v17, v18), b2(v15, v16, v17, v18)
b2(v21: v4i32, v22: v4i32, v23: v4i32, v24: v4i32):
  v25 = add.v4i32 v21, v22
  v26 = add.v4i32 v23, v24
  v27 = add.v4i32 v25, v26
  store v27, v0 align 2
  ret v1
)";
    let mut err = String::new();
    let pk = lparse::parse(lir, &mut err).unwrap();
    let fs_: [u32; 1] = [pk.find_symbol("sum4")];
    let ds = Vector::<u32>::new();
    let mut o = Vector::<u8>::new();
    assert(
        nat::object(
            &pk,
            tgt::axis_index("macos", false),
            tgt::axis_index("aarch64", true),
            fs_[0..1],
            ds[0..0],
            "",
            &mut o,
            &mut err,
        ),
        err.as_str(),
    );
    let code = text_section(&o);
    let mut a64_movi: usize = 0;
    let mut a64_vmov: usize = 0;
    for k in 0..code.len() / 4 {
        let w = le(&code, 4 * k, 4) as u32;
        if (w & ~0x1Fu32) == 0x4F00E400 {
            a64_movi += 1;
        }
        if (w & 0xFFE0FC00) == 0x4EA01C00 {
            a64_vmov += 1;
        }
    }
    assert(a64_movi >= 4 && a64_vmov == 0, "a64 should emit 4 direct movi.16b #0 with no mov.16b copies");

    let x64 = code_of(lir, "sum4", "linux", "x86_64", false);
    let mut x64_pxor: usize = 0;
    let mut x64_vmov: usize = 0;
    let mut pos: usize = 0;
    while pos < x64.len() {
        let nl = x64.as_str()[pos..].find("\n");
        let end = if nl < 0 {
            x64.len()
        } else {
            pos + nl as usize
        };
        let line = x64.as_str()[pos..end];
        if line.find("pxor ") >= 0 || line.find("xorps ") >= 0 {
            x64_pxor += 1;
        }
        if line.find("movaps ") >= 0 || line.find("movdqa ") >= 0 {
            x64_vmov += 1;
        }
        pos = end + 1;
    }
    assert(x64_pxor >= 4 && x64_vmov == 0, x64.as_str());
}
