// Raw POD bulk serializer and OS temp-file spill storage for `ir::CoreBody`.
// `pack_body`/`unpack_body` copy `CoreArena` pools and auxiliary POD vectors via single-pass
// `memcpy` blocks (reusing `dst`'s table capacities on scratch unpacks) and re-seal via
// `CoreArena::seal`. Spill files are process-private and never persisted across runs.
import ast::ast as *;
import ir::core as ir;
import lexer::token as tok;
import stdlib;
import std::parallel::atomics as atm;
import std::platform::error as perr;
import std::platform::fs as fs;
import std::platform::process as process;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    fn pread(fd: i32, buf: *mut void, count: usize, offset: i64) isize;
    fn pwrite(fd: i32, buf: *const void, count: usize, offset: i64) isize;
    fn close(fd: i32) i32;
}

static mut SPILL_SEQ: atm::Atomic<u64> = atm::Atomic::<u64>::new(0);

/// Thread-safe append-only spill file backed by an unlinked temporary file on POSIX hosts.
pub(package) struct SpillFile {
    fd: i32,
    off: atm::Atomic<u64>,
}

extend SpillFile as Free {
    @platform(macos | ios | linux | android)
    pub fn free(self: &mut Self) {
        if self.fd >= 0 {
            let _ = unsafe close(self.fd);
            self.fd = -1;
        }
    }

    @platform(windows | wasm)
    pub fn free(self: &mut Self) {
        self.fd = -1;
    }
}

extend SpillFile {
    /// Create a private temporary spill file unless `SC_IR_SPILL=0` or the host lacks `pread`/`pwrite`.
    @platform(macos | ios | linux | android)
    pub(package) fn open_temp() Option<Box<SpillFile>> {
        if stdlib::env_is("SC_IR_SPILL", "0") {
            return None;
        }
        let dir = switch fs::temp_dir() {
            Ok(d) => d,
            Err(_) => {
                return None;
            },
        };
        let seq = unsafe SPILL_SEQ.fetch_add(1, atm::MemoryOrder::Relaxed);
        let pid = process::pid().unwrap_or(0);
        let path = format("{}/superc_ir_{}_{}.spill", dir.as_str(), pid, seq);
        let f = switch fs::open(&path, fs::OpenOptions { read: true, write: true, create_new: true, mode: 0o600 }) {
            Ok(x) => x,
            Err(_) => {
                return None;
            },
        };
        // Unlink while open so kernel reclaims the backing inode automatically even on crash.
        let _ = fs::unlink(&path);
        let fd = f.into_raw();
        return Some(Box::new(SpillFile { fd: fd, off: atm::Atomic::<u64>::new(0) }));
    }

    @platform(windows | wasm)
    pub(package) fn open_temp() Option<Box<SpillFile>> {
        return None;
    }

    /// Atomically reserve `[off, off + data.len())` and write `data` via `pwrite`.
    @platform(macos | ios | linux | android)
    pub(package) fn write_chunk(self: &Self, data: []u8) Option<u64> {
        if self.fd < 0 || data.len() == 0 {
            return None;
        }
        let base = self.off.fetch_add(data.len() as u64, atm::MemoryOrder::Relaxed);
        let mut done: usize = 0;
        while done < data.len() {
            let n = unsafe pwrite(self.fd, data.ptr + done, data.len() - done, (base + done as u64) as i64);
            if n < 0 {
                if perr::interrupted() {
                    continue;
                }
                return None;
            }
            if n == 0 {
                return None;
            }
            done += n as usize;
        }
        return Some(base);
    }

    @platform(windows | wasm)
    pub(package) fn write_chunk(self: &Self, _data: []u8) Option<u64> {
        return None;
    }

    /// Read `len` bytes starting at `off` into `dst` without altering any shared cursor.
    @platform(macos | ios | linux | android)
    pub(package) fn read_at(self: &Self, off: u64, len: usize, dst: *mut u8) bool {
        if self.fd < 0 {
            return false;
        }
        let mut done: usize = 0;
        while done < len {
            let n = unsafe pread(self.fd, dst + done, len - done, (off + done as u64) as i64);
            if n < 0 {
                if perr::interrupted() {
                    continue;
                }
                return false;
            }
            if n == 0 {
                return false;
            }
            done += n as usize;
        }
        return true;
    }

    @platform(windows | wasm)
    pub(package) fn read_at(self: &Self, _off: u64, _len: usize, _dst: *mut u8) bool {
        return false;
    }
}

struct PackHdr {
    owner: DefId,
    module: ModuleId,
    args: u32,
    returns: u32,
    entry: ir::BlockId,
    count_blocks: u32,
    chunks: u32,
    contract_blocks: u32,
    contract_stmts: u32,
    contract_locals: u32,
    ret_rel: u32,
    bflags: u16,
    ret_flags: u16,
    body_flags: u8,
    pad0: u8,
    pad1: u16,
    entry_nonnull: u64,
    noalias_params: u64,
    ret_lo: i64,
    ret_hi: i64,
    n_locals: u32,
    n_blocks: u32,
    n_stmts: u32,
    n_places: u32,
    n_projs: u32,
    n_opers: u32,
    n_rvals: u32,
    n_consts: u32,
    n_op_pool: u32,
    n_dp_pool: u32,
    n_sw_pool: u32,
    n_targ: u32,
    n_asms: u32,
    n_asps: u32,
    n_bytes: u32,
    n_simd: u32,
    n_dem: u32,
    n_tj: u32,
    n_ct: u32,
    n_rg: u32,
    n_qu: u32,
    n_er: u32,
    n_erl: u32,
    n_efr: u32,
    n_efrl: u32,
    n_fp: u32,
    n_ff: u32,
    pad2: u32,
}

@always_inline
const fn write_pod<T: Copy>(dst: *mut u8, pos: &mut usize, v: &Vector<T>) {
    let n = v.len();
    if n == 0 {
        return;
    }
    let nb = n * sizeof(T);
    unsafe memcpy(dst + *pos, v.as_ptr(), nb);
    *pos += nb;
}

@always_inline
fn read_pod<T: Copy>(src: *const u8, pos: &mut usize, n: usize, dst: &mut Vector<T>) {
    dst.clear_copy();
    if n == 0 {
        return;
    }
    if dst.capacity() == 0 {
        dst.reserve_exact(n);
    } else if dst.capacity() < n {
        dst.reserve(n);
    }
    let nb = n * sizeof(T);
    unsafe memcpy(dst.as_mut_ptr(), src + *pos, nb);
    unsafe dst.set_len(n);
    *pos += nb;
}

const fn payload_bytes(h: &PackHdr) usize {
    return h.n_locals as usize * sizeof(ir::LocalDecl) + h.n_blocks as usize * sizeof(ir::BasicBlock) + h.n_stmts as usize * sizeof(ir::Statement) + h.n_places as usize * sizeof(ir::Place) + h.n_projs as usize * sizeof(ir::Projection) + h.n_opers as usize * sizeof(ir::Operand) + h.n_rvals as usize * sizeof(ir::Rvalue) + h.n_consts as usize * sizeof(ir::Constant) + h.n_op_pool as usize * sizeof(ir::OperandId) + h.n_dp_pool as usize * sizeof(ir::PlaceId) + h.n_sw_pool as usize * sizeof(u64) + h.n_targ as usize * sizeof(TypeId) + h.n_asms as usize * sizeof(ir::AsmRec) + h.n_asps as usize * sizeof(tok::Span) + h.n_bytes as usize + h.n_simd as usize * sizeof(u32) + h.n_dem as usize * sizeof(ir::Terminator) + h.n_tj as usize * sizeof(ir::BlockId) + h.n_ct as usize * sizeof(ir::ContractSite) + h.n_rg as usize * sizeof(ir::RangeLoop) + h.n_qu as usize * sizeof(ir::QuantSite) + h.n_er as usize * sizeof(u64) + h.n_erl as usize * sizeof(u64) + h.n_efr as usize * sizeof(u64) + h.n_efrl as usize * sizeof(u64) + h.n_fp as usize * sizeof(u32) + h.n_ff as usize * sizeof(ir::FieldFact);
}

/// Serialize `b` into raw POD bytes in `out`. When `drop_borrowck_only` is true,
/// `has_uninit_decl` and `user_moves` are omitted to match `CoreBody::compact_from`.
pub(package) fn pack_body(b: &ir::CoreBody, drop_borrowck_only: bool, out: &mut Vector<u8>) {
    let t = b.tables_ref();
    let mut bflags: u16 = 0;
    if b.is_generic {
        bflags |= 1 << 0;
    }
    if b.has_reflect {
        bflags |= 1 << 1;
    }
    if b.has_lists {
        bflags |= 1 << 2;
    }
    if b.has_unchecked {
        bflags |= 1 << 3;
    }
    if b.has_zst_cond {
        bflags |= 1 << 4;
    }
    if !drop_borrowck_only && b.has_uninit_decl {
        bflags |= 1 << 5;
    }
    if b.elaborated {
        bflags |= 1 << 6;
    }
    if b.inline_size_ok {
        bflags |= 1 << 7;
    }
    if b.inst_ticks {
        bflags |= 1 << 8;
    }
    let hdr = PackHdr {
        owner: b.owner,
        module: b.module,
        args: b.args,
        returns: b.returns,
        entry: b.entry,
        count_blocks: b.count_blocks,
        chunks: b.chunks,
        contract_blocks: b.contract_blocks,
        contract_stmts: b.contract_stmts,
        contract_locals: b.contract_locals,
        ret_rel: b.ret_rel,
        bflags: bflags,
        ret_flags: b.ret_flags,
        body_flags: b.body_flags,
        pad0: 0,
        pad1: 0,
        entry_nonnull: b.entry_nonnull,
        noalias_params: b.noalias_params,
        ret_lo: b.ret_lo,
        ret_hi: b.ret_hi,
        n_locals: t.locals.len() as u32,
        n_blocks: t.blocks.len() as u32,
        n_stmts: t.statements.len() as u32,
        n_places: t.places.len() as u32,
        n_projs: t.projections.len() as u32,
        n_opers: t.operands.len() as u32,
        n_rvals: t.rvalues.len() as u32,
        n_consts: t.constants.len() as u32,
        n_op_pool: t.oper_pool.len() as u32,
        n_dp_pool: t.dest_pool.len() as u32,
        n_sw_pool: t.switch_pool.len() as u32,
        n_targ: b.targ_pool.len() as u32,
        n_asms: b.asms.len() as u32,
        n_asps: b.asm_spans.len() as u32,
        n_bytes: b.bytes.len() as u32,
        n_simd: b.simd_aux.len() as u32,
        n_dem: b.demands.len() as u32,
        n_tj: b.tail_jumps.len() as u32,
        n_ct: b.contracts.len() as u32,
        n_rg: b.ranges.len() as u32,
        n_qu: b.quants.len() as u32,
        n_er: b.entry_ranges.len() as u32,
        n_erl: b.entry_rels.len() as u32,
        n_efr: b.entry_field_ranges.len() as u32,
        n_efrl: b.entry_field_rels.len() as u32,
        n_fp: b.float_params.len() as u32,
        n_ff: b.field_facts.len() as u32,
        pad2: 0,
    };
    let total = sizeof(PackHdr) + payload_bytes(&hdr);
    out.clear_copy();
    if out.capacity() < total {
        out.reserve(total);
    }
    let dst = out.as_mut_ptr();
    unsafe memcpy(dst, (&hdr) as *const PackHdr, sizeof(PackHdr));
    let mut pos = sizeof(PackHdr);
    write_pod(dst, &mut pos, &t.locals);
    write_pod(dst, &mut pos, &t.blocks);
    write_pod(dst, &mut pos, &t.statements);
    write_pod(dst, &mut pos, &t.places);
    write_pod(dst, &mut pos, &t.projections);
    write_pod(dst, &mut pos, &t.operands);
    write_pod(dst, &mut pos, &t.rvalues);
    write_pod(dst, &mut pos, &t.constants);
    write_pod(dst, &mut pos, &t.oper_pool);
    write_pod(dst, &mut pos, &t.dest_pool);
    write_pod(dst, &mut pos, &t.switch_pool);
    write_pod(dst, &mut pos, &b.targ_pool);
    write_pod(dst, &mut pos, &b.asms);
    write_pod(dst, &mut pos, &b.asm_spans);
    write_pod(dst, &mut pos, &b.bytes);
    write_pod(dst, &mut pos, &b.simd_aux);
    write_pod(dst, &mut pos, &b.demands);
    write_pod(dst, &mut pos, &b.tail_jumps);
    write_pod(dst, &mut pos, &b.contracts);
    write_pod(dst, &mut pos, &b.ranges);
    write_pod(dst, &mut pos, &b.quants);
    write_pod(dst, &mut pos, &b.entry_ranges);
    write_pod(dst, &mut pos, &b.entry_rels);
    write_pod(dst, &mut pos, &b.entry_field_ranges);
    write_pod(dst, &mut pos, &b.entry_field_rels);
    write_pod(dst, &mut pos, &b.float_params);
    write_pod(dst, &mut pos, &b.field_facts);
    unsafe out.set_len(pos);
}

/// Deserialize raw POD bytes from `buf` into `dst`, reusing `dst`'s existing vector capacities.
pub(package) fn unpack_body(buf: []u8, dst: &mut ir::CoreBody) bool {
    if buf.len < sizeof(PackHdr) {
        return false;
    }
    let mut hdr = PackHdr {
        owner: DefId { module: 0, node: NODE_NONE },
        module: 0,
        args: 0,
        returns: 0,
        entry: 0,
        count_blocks: 0,
        chunks: 0,
        contract_blocks: 0,
        contract_stmts: 0,
        contract_locals: 0,
        ret_rel: 0,
        bflags: 0,
        ret_flags: 0,
        body_flags: 0,
        pad0: 0,
        pad1: 0,
        entry_nonnull: 0,
        noalias_params: 0,
        ret_lo: 0,
        ret_hi: 0,
        n_locals: 0,
        n_blocks: 0,
        n_stmts: 0,
        n_places: 0,
        n_projs: 0,
        n_opers: 0,
        n_rvals: 0,
        n_consts: 0,
        n_op_pool: 0,
        n_dp_pool: 0,
        n_sw_pool: 0,
        n_targ: 0,
        n_asms: 0,
        n_asps: 0,
        n_bytes: 0,
        n_simd: 0,
        n_dem: 0,
        n_tj: 0,
        n_ct: 0,
        n_rg: 0,
        n_qu: 0,
        n_er: 0,
        n_erl: 0,
        n_efr: 0,
        n_efrl: 0,
        n_fp: 0,
        n_ff: 0,
        pad2: 0,
    };
    unsafe memcpy((&mut hdr) as *mut PackHdr, buf.ptr, sizeof(PackHdr));
    if sizeof(PackHdr) + payload_bytes(&hdr) != buf.len {
        return false;
    }
    dst.owner = hdr.owner;
    dst.module = hdr.module;
    dst.args = hdr.args;
    dst.returns = hdr.returns;
    dst.entry = hdr.entry;
    dst.is_generic = (hdr.bflags & 1 << 0) != 0;
    dst.has_reflect = (hdr.bflags & 1 << 1) != 0;
    dst.has_lists = (hdr.bflags & 1 << 2) != 0;
    dst.has_unchecked = (hdr.bflags & 1 << 3) != 0;
    dst.has_zst_cond = (hdr.bflags & 1 << 4) != 0;
    dst.has_uninit_decl = (hdr.bflags & 1 << 5) != 0;
    dst.elaborated = (hdr.bflags & 1 << 6) != 0;
    dst.inline_size_ok = (hdr.bflags & 1 << 7) != 0;
    dst.inst_ticks = (hdr.bflags & 1 << 8) != 0;
    dst.count_blocks = hdr.count_blocks;
    dst.chunks = hdr.chunks;
    dst.contract_blocks = hdr.contract_blocks;
    dst.contract_stmts = hdr.contract_stmts;
    dst.contract_locals = hdr.contract_locals;
    dst.entry_nonnull = hdr.entry_nonnull;
    dst.body_flags = hdr.body_flags;
    dst.ret_flags = hdr.ret_flags;
    dst.ret_rel = hdr.ret_rel;
    dst.ret_lo = hdr.ret_lo;
    dst.ret_hi = hdr.ret_hi;
    dst.noalias_params = hdr.noalias_params;

    let mut t = dst.unseal();
    let mut pos = sizeof(PackHdr);
    read_pod(buf.ptr, &mut pos, hdr.n_locals as usize, &mut t.locals);
    read_pod(buf.ptr, &mut pos, hdr.n_blocks as usize, &mut t.blocks);
    read_pod(buf.ptr, &mut pos, hdr.n_stmts as usize, &mut t.statements);
    read_pod(buf.ptr, &mut pos, hdr.n_places as usize, &mut t.places);
    read_pod(buf.ptr, &mut pos, hdr.n_projs as usize, &mut t.projections);
    read_pod(buf.ptr, &mut pos, hdr.n_opers as usize, &mut t.operands);
    read_pod(buf.ptr, &mut pos, hdr.n_rvals as usize, &mut t.rvalues);
    read_pod(buf.ptr, &mut pos, hdr.n_consts as usize, &mut t.constants);
    read_pod(buf.ptr, &mut pos, hdr.n_op_pool as usize, &mut t.oper_pool);
    read_pod(buf.ptr, &mut pos, hdr.n_dp_pool as usize, &mut t.dest_pool);
    read_pod(buf.ptr, &mut pos, hdr.n_sw_pool as usize, &mut t.switch_pool);
    dst.seal_from(&mut t);

    dst.user_moves.clear_copy();
    read_pod(buf.ptr, &mut pos, hdr.n_targ as usize, &mut dst.targ_pool);
    read_pod(buf.ptr, &mut pos, hdr.n_asms as usize, &mut dst.asms);
    read_pod(buf.ptr, &mut pos, hdr.n_asps as usize, &mut dst.asm_spans);
    read_pod(buf.ptr, &mut pos, hdr.n_bytes as usize, &mut dst.bytes);
    read_pod(buf.ptr, &mut pos, hdr.n_simd as usize, &mut dst.simd_aux);
    read_pod(buf.ptr, &mut pos, hdr.n_dem as usize, &mut dst.demands);
    read_pod(buf.ptr, &mut pos, hdr.n_tj as usize, &mut dst.tail_jumps);
    read_pod(buf.ptr, &mut pos, hdr.n_ct as usize, &mut dst.contracts);
    read_pod(buf.ptr, &mut pos, hdr.n_rg as usize, &mut dst.ranges);
    read_pod(buf.ptr, &mut pos, hdr.n_qu as usize, &mut dst.quants);
    read_pod(buf.ptr, &mut pos, hdr.n_er as usize, &mut dst.entry_ranges);
    read_pod(buf.ptr, &mut pos, hdr.n_erl as usize, &mut dst.entry_rels);
    read_pod(buf.ptr, &mut pos, hdr.n_efr as usize, &mut dst.entry_field_ranges);
    read_pod(buf.ptr, &mut pos, hdr.n_efrl as usize, &mut dst.entry_field_rels);
    read_pod(buf.ptr, &mut pos, hdr.n_fp as usize, &mut dst.float_params);
    read_pod(buf.ptr, &mut pos, hdr.n_ff as usize, &mut dst.field_facts);
    return pos == buf.len;
}
