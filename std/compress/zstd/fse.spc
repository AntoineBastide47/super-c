// RFC 8878 entropy codecs: backward bitstreams, FSE (tANS) tables, and 1/4-stream Huffman.
// Provides branchless 64-bit MSB-first backward bit-readers, single-load FSE sequence tables,
// 2-symbol packed 11-bit (`8 KiB`) 4-stream pure-leaf Huffman decoding, and fast table builders.
import std::compress::error as cerr;
import std::compress::zstd::tables as tbl;
import std::mem::ptr;
import std::simd as simd;

@always_inline
pub(module) unsafe const fn read_le_u64(p: *const u8) u64 {
    let v = ptr::read_unaligned::<u64>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
pub(module) unsafe const fn read_le_u32(p: *const u8) u32 {
    let v = ptr::read_unaligned::<u32>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
pub(module) unsafe const fn read_le_u16(p: *const u8) u16 {
    let v = ptr::read_unaligned::<u16>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
pub(module) unsafe const fn write_le_u64(p: *mut u8, v: u64) {
    let x = if ENDIAN == Endian::Big {
        v.swap_bytes()
    } else {
        v
    };
    ptr::write_unaligned::<u64>(p, x);
}

@always_inline
pub(module) unsafe const fn write_le_u32(p: *mut u8, v: u32) {
    let x = if ENDIAN == Endian::Big {
        v.swap_bytes()
    } else {
        v
    };
    ptr::write_unaligned::<u32>(p, x);
}

@always_inline
pub(module) unsafe const fn write_le_u16(p: *mut u8, v: u16) {
    let x = if ENDIAN == Endian::Big {
        v.swap_bytes()
    } else {
        v
    };
    ptr::write_unaligned::<u16>(p, x);
}

// ============================================================================
// Backward Bitstream Reader (`BitReaderRev`) & Writer (`BitWriterRev`)
// ============================================================================

// Left-aligned 64-bit MSB-first backward bitstream reader (RFC 8878 §4.1.1 / §4.2.2).
// `bit_buf` holds unread bits left-aligned at bit 63; `bits_consumed` tracks consumed bits
// within the 8-byte window `[ptr .. ptr + 8]` (or reaches 64 at exact stream end).
pub(module) struct BitReaderRev {
    pub(module) start: *const u8,
    pub(module) ptr: *const u8,
    pub(module) bit_buf: u64,
    pub(module) bits_consumed: u32,
}

extend BitReaderRev {
    // Initialize a backward reader over `src[0..len]`. Fails if `len == 0` or the sentinel byte is 0.
    pub(module) unsafe const fn init(src: *const u8, len: usize) Option<BitReaderRev> {
        if len == 0 {
            return None;
        }
        let last = *(src + len.wrapping_sub(1));
        if last == 0 {
            return None;
        }
        let pad = (last.leading_zeros() as u32).wrapping_add(1);
        if len >= 8 {
            let p = src + len.wrapping_sub(8);
            let raw = read_le_u64(p);
            let bb = if pad >= 64 {
                0u64
            } else {
                raw << pad
            };
            return Some(BitReaderRev { start: src, ptr: p, bit_buf: bb, bits_consumed: pad });
        }
        let mut raw: u64 = 0;
        for i in 0..len {
            raw |= (*(src + i)) as u64 << (i << 3) as u32;
        }
        let bc = ((8usize.wrapping_sub(len) << 3) as u32).wrapping_add(pad);
        let bb = if bc >= 64 {
            0u64
        } else {
            raw << bc
        };
        return Some(BitReaderRev { start: src, ptr: src, bit_buf: bb, bits_consumed: bc });
    }

    // Refill `bit_buf` so at least 57 valid MSB bits are available when `ptr > start`.
    // Returns `true` while `ptr > start` (normal refill), `false` once pinned at `start`.
    @always_inline
    pub(module) unsafe const fn refill(self: &mut BitReaderRev) bool {
        let adv = (self.bits_consumed >> 3) as usize;
        let rem = (self.ptr - self.start) as usize;
        if likely(adv <= rem) {
            self.ptr = self.ptr - adv;
            self.bits_consumed &= 7;
            self.bit_buf = read_le_u64(self.ptr) << self.bits_consumed;
            return true;
        }
        if rem > 0 {
            self.ptr = self.start;
            self.bits_consumed = self.bits_consumed.wrapping_sub(rem as u32 << 3);
            self.bit_buf = if self.bits_consumed >= 64 {
                0u64
            } else {
                read_le_u64(self.start) << self.bits_consumed
            };
        }
        return false;
    }

    // Read `nb` bits (`0..=56`) from MSB without branching on `nb == 0`.
    @always_inline
    pub(module) const fn read_bits(self: &mut BitReaderRev, nb: u32) u64 {
        let val = self.bit_buf >> 1 >> 63u32.wrapping_sub(nb);
        self.bit_buf <<= nb;
        self.bits_consumed = self.bits_consumed.wrapping_add(nb);
        return val;
    }

    @always_inline
    pub(module) const fn is_empty(self: &BitReaderRev) bool {
        return self.ptr == self.start && self.bits_consumed == 64;
    }

    @always_inline
    pub(module) const fn overflowed(self: &BitReaderRev) bool {
        return self.ptr == self.start && self.bits_consumed > 64;
    }

    @always_inline
    pub(module) const fn remaining_bits(self: &BitReaderRev) u64 {
        let bytes = unsafe {
            (self.ptr - self.start) as u64
        };
        let total = bytes.wrapping_mul(8).wrapping_add(64);
        if self.bits_consumed as u64 >= total {
            return 0;
        }
        return total.wrapping_sub(self.bits_consumed);
    }
}

// LSB-first bit accumulator writing backward bitstreams (followed by a sentinel `1` bit on finish).
pub(module) struct BitWriterRev {
    pub(module) bit_buf: u64,
    pub(module) nbits: u32,
    pub(module) dst: *mut u8,
    pub(module) end: *mut u8,
}

extend BitWriterRev {
    @always_inline
    pub(module) const fn init(dst: *mut u8, cap: usize) BitWriterRev {
        return BitWriterRev {
            bit_buf: 0,
            nbits: 0,
            dst: dst,
            end: unsafe {
                dst + cap
            },
        };
    }

    @always_inline
    pub(module) const fn add_bits(self: &mut BitWriterRev, val: u64, nb: u32) {
        let mask = (1u64 << nb).wrapping_sub(1);
        self.bit_buf |= (val & mask) << self.nbits;
        self.nbits = self.nbits.wrapping_add(nb);
    }

    @always_inline
    pub(module) const fn add_bits_fast(self: &mut BitWriterRev, val: u64, nb: u32) {
        self.bit_buf |= val << self.nbits;
        self.nbits = self.nbits.wrapping_add(nb);
    }

    @always_inline
    pub(module) unsafe const fn flush(self: &mut BitWriterRev) bool {
        let nbytes = (self.nbits >> 3) as usize;
        if unlikely(self.dst + 8 > self.end) {
            return self.flush_slow();
        }
        write_le_u64(self.dst, self.bit_buf);
        self.dst = self.dst + nbytes;
        self.bit_buf >>= (nbytes << 3) as u32;
        self.nbits &= 7;
        return true;
    }

    @cold
    @noinline
    unsafe const fn flush_slow(self: &mut BitWriterRev) bool {
        while self.nbits >= 8 {
            if self.dst >= self.end {
                return false;
            }
            *self.dst = self.bit_buf as u8;
            self.dst = self.dst + 1;
            self.bit_buf >>= 8;
            self.nbits = self.nbits.wrapping_sub(8);
        }
        return true;
    }

    // Emit the RFC 8878 sentinel `1` bit, flush remaining bytes, and return total bytes written (0 on overflow).
    pub(module) unsafe const fn close(self: &mut BitWriterRev, start: *mut u8) usize {
        self.add_bits_fast(1, 1);
        while self.nbits >= 8 {
            if self.dst >= self.end {
                return 0;
            }
            *self.dst = self.bit_buf as u8;
            self.dst = self.dst + 1;
            self.bit_buf >>= 8;
            self.nbits = self.nbits.wrapping_sub(8);
        }
        if self.nbits > 0 {
            if self.dst >= self.end {
                return 0;
            }
            *self.dst = self.bit_buf as u8;
            self.dst = self.dst + 1;
        }
        return (self.dst - start) as usize;
    }
}

// ============================================================================
// FSE Normalized Count (`NCount`) Header Decoder & Encoder (RFC 8878 §4.1.1)
// ============================================================================

// Decode an FSE normalized distribution header from `src[0..len]`.
// Populates `norm[0..out_nsyms]`, `*out_log`, and returns bytes consumed (`Err` on malformed input).
pub(module) const fn read_fse_ncount(
    src: []u8,
    max_sym: usize,
    max_log: u32,
    norm: []mut i16,
    out_nsyms: &mut usize,
    out_log: &mut u32,
) Result<usize, cerr::CompressError> {
    let n = src.len();
    if n == 0 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
    }
    let p = src.as_ptr();
    let mut bit_pos: usize = 0;
    let total_bits = n.wrapping_mul(8);

    // Peek up to 32 LSB-first bits at `bit_pos` safely (handles short tail without out-of-bounds read).
    let mut cur_byte: usize = 0;
    let mut acc: u64 = 0;
    let mut acc_bits: usize = 0;

    // Helper closure-free refill pattern via inline loop.
    while acc_bits < 32 && cur_byte < n {
        acc |= (unsafe *(p + cur_byte)) as u64 << acc_bits as u32;
        cur_byte = cur_byte.wrapping_add(1);
        acc_bits = acc_bits.wrapping_add(8);
    }
    if acc_bits < 4 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
    }
    let acc_log = ((acc & 0xF) as u32).wrapping_add(5);
    acc >>= 4;
    acc_bits = acc_bits.wrapping_sub(4);
    bit_pos = bit_pos.wrapping_add(4);
    if acc_log > max_log {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
    }

    let mut remaining: i32 = (1u32 << acc_log) as i32 + 1;
    let mut threshold: i32 = (1u32 << acc_log) as i32;
    let mut nb_bits: u32 = acc_log.wrapping_add(1);
    let mut sym: usize = 0;
    let mut prev_zero = false;

    while remaining > 1 && sym <= max_sym {
        while acc_bits < 32 && cur_byte < n {
            acc |= (unsafe *(p + cur_byte)) as u64 << acc_bits as u32;
            cur_byte = cur_byte.wrapping_add(1);
            acc_bits = acc_bits.wrapping_add(8);
        }
        if prev_zero {
            let mut rep: usize = 0;
            loop {
                while acc_bits < 8 && cur_byte < n {
                    acc |= (unsafe *(p + cur_byte)) as u64 << acc_bits as u32;
                    cur_byte = cur_byte.wrapping_add(1);
                    acc_bits = acc_bits.wrapping_add(8);
                }
                if acc_bits < 2 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, cur_byte));
                }
                let r = (acc & 3) as usize;
                acc >>= 2;
                acc_bits = acc_bits.wrapping_sub(2);
                bit_pos = bit_pos.wrapping_add(2);
                rep = rep.wrapping_add(r);
                if r != 3 {
                    break;
                }
            }
            if sym.wrapping_add(rep) > max_sym.wrapping_add(1) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, cur_byte));
            }
            for _ in 0..rep {
                norm[sym] = 0;
                sym = sym.wrapping_add(1);
            }
            prev_zero = false;
            if sym > max_sym {
                break;
            }
            while acc_bits < 32 && cur_byte < n {
                acc |= (unsafe *(p + cur_byte)) as u64 << acc_bits as u32;
                cur_byte = cur_byte.wrapping_add(1);
                acc_bits = acc_bits.wrapping_add(8);
            }
        }
        let max_small: i32 = 2 * threshold - 1 - remaining;
        let small_bits = nb_bits.wrapping_sub(1);
        if acc_bits < small_bits as usize {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, cur_byte));
        }
        let mut val: i32 = (acc & (1u64 << small_bits).wrapping_sub(1)) as i32;
        if val < max_small {
            acc >>= small_bits;
            acc_bits = acc_bits.wrapping_sub(small_bits as usize);
            bit_pos = bit_pos.wrapping_add(small_bits as usize);
        } else {
            if acc_bits < nb_bits as usize {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, cur_byte));
            }
            val = (acc & (1u64 << nb_bits).wrapping_sub(1)) as i32;
            acc >>= nb_bits;
            acc_bits = acc_bits.wrapping_sub(nb_bits as usize);
            bit_pos = bit_pos.wrapping_add(nb_bits as usize);
            if val >= threshold {
                val -= max_small;
            }
        }
        let prob = val - 1;
        norm[sym] = prob as i16;
        sym = sym.wrapping_add(1);
        let mag = if prob < 0 {
            -prob
        } else {
            prob
        };
        remaining -= mag;
        if remaining < 1 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, cur_byte));
        }
        prev_zero = prob == 0;
        while remaining < threshold {
            nb_bits = nb_bits.wrapping_sub(1);
            threshold >>= 1;
        }
    }
    if remaining != 1 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, cur_byte));
    }
    let used = bit_pos.wrapping_add(7) >> 3;
    if used > n || bit_pos > total_bits {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, n));
    }
    *out_nsyms = sym;
    *out_log = acc_log;
    return Ok(used);
}

// Write an FSE normalized distribution header into `out`.
pub(module) fn write_fse_ncount(norm: []i16, max_sym: usize, acc_log: u32, out: &mut Vector<u8>) {
    let mut bit_buf: u64 = acc_log.wrapping_sub(5) & 0xF;
    let mut nbits: u32 = 4;
    let mut remaining: i32 = (1u32 << acc_log) as i32 + 1;
    let mut threshold: i32 = (1u32 << acc_log) as i32;
    let mut nb_bits: u32 = acc_log.wrapping_add(1);
    let mut s: usize = 0;
    let mut prev_zero = false;

    while remaining > 1 && s <= max_sym {
        if prev_zero {
            let mut zeros: usize = 0;
            while s <= max_sym && norm[s] == 0 {
                zeros = zeros.wrapping_add(1);
                s = s.wrapping_add(1);
            }
            while zeros >= 3 {
                bit_buf |= 3u64 << nbits;
                nbits = nbits.wrapping_add(2);
                zeros = zeros.wrapping_sub(3);
                while nbits >= 8 {
                    out.push(bit_buf as u8);
                    bit_buf >>= 8;
                    nbits = nbits.wrapping_sub(8);
                }
            }
            bit_buf |= zeros as u64 << nbits;
            nbits = nbits.wrapping_add(2);
            prev_zero = false;
            if s > max_sym {
                break;
            }
        }
        let prob = norm[s] as i32;
        s = s.wrapping_add(1);
        let max_small: i32 = 2 * threshold - 1 - remaining;
        let val: i32 = prob + 1;
        if val < max_small {
            bit_buf |= val as u64 << nbits;
            nbits = nbits.wrapping_add(nb_bits.wrapping_sub(1));
        } else {
            let enc = if val >= threshold {
                val + max_small
            } else {
                val
            };
            bit_buf |= enc as u64 << nbits;
            nbits = nbits.wrapping_add(nb_bits);
        }
        while nbits >= 8 {
            out.push(bit_buf as u8);
            bit_buf >>= 8;
            nbits = nbits.wrapping_sub(8);
        }
        let mag = if prob < 0 {
            -prob
        } else {
            prob
        };
        remaining -= mag;
        prev_zero = prob == 0;
        while remaining < threshold {
            nb_bits = nb_bits.wrapping_sub(1);
            threshold >>= 1;
        }
    }
    while nbits >= 8 {
        out.push(bit_buf as u8);
        bit_buf >>= 8;
        nbits = nbits.wrapping_sub(8);
    }
    if nbits > 0 {
        out.push(bit_buf as u8);
    }
}

// ============================================================================
// FSE Sequence Decode Table & Weight Decode Table Builders
// ============================================================================

// Direct-build FSE sequence decode table into `dst[base_off..]` with `next_base` pre-biased by `base_off`.
// Eliminates the redundant `sync_seq_tbl` copy on every dynamic FSE block!
@derive(Copy)
pub(module) struct FseSeqMeta {
    pub(module) log: u32,
    pub(module) max_add_bits: u8,
    pub(module) max_step_bits: u8,
}

extend FseSeqMeta {
    pub(module) const fn empty() FseSeqMeta {
        return FseSeqMeta { log: 0, max_add_bits: 0, max_step_bits: 0 };
    }

    pub(module) unsafe const fn set_predef_into(self: &mut FseSeqMeta, dst: *mut u64, base_off: usize, kind: u8) {
        let bias: u64 = base_off as u64 << 48;
        let dp = dst + base_off;
        if kind == 0 {
            self.log = tbl::PREDEF_LL_LOG;
            self.max_add_bits = 16;
            self.max_step_bits = 22;
            let sp: *const u64 = &tbl::PREDEF_LL_DEC[0];
            for i in 0..64usize {
                *(dp + i) = (*(sp + i)).wrapping_add(bias);
            }
        } else if kind == 1 {
            self.log = tbl::PREDEF_ML_LOG;
            self.max_add_bits = 16;
            self.max_step_bits = 22;
            let sp: *const u64 = &tbl::PREDEF_ML_DEC[0];
            for i in 0..64usize {
                *(dp + i) = (*(sp + i)).wrapping_add(bias);
            }
        } else {
            self.log = tbl::PREDEF_OF_LOG;
            self.max_add_bits = 28;
            self.max_step_bits = 33;
            let sp: *const u64 = &tbl::PREDEF_OF_DEC[0];
            for i in 0..32usize {
                *(dp + i) = (*(sp + i)).wrapping_add(bias);
            }
        }
    }

    pub(module) unsafe const fn set_rle_into(self: &mut FseSeqMeta, dst: *mut u64, base_off: usize, sym: u8, kind: u8) bool {
        let s = sym as usize;
        let bias: u64 = base_off as u64 << 48;
        if kind == 0 {
            if s > tbl::MAX_LL_SYM {
                return false;
            }
            self.log = 0;
            self.max_add_bits = tbl::LL_BITS[s];
            self.max_step_bits = tbl::LL_BITS[s];
            *(dst + base_off) = tbl::pack_fse_seq_entry(tbl::LL_BASE[s], tbl::LL_BITS[s], 0, 0).wrapping_add(bias);
            return true;
        }
        if kind == 1 {
            if s > tbl::MAX_ML_SYM {
                return false;
            }
            self.log = 0;
            self.max_add_bits = tbl::ML_BITS[s];
            self.max_step_bits = tbl::ML_BITS[s];
            *(dst + base_off) = tbl::pack_fse_seq_entry(tbl::ML_BASE[s], tbl::ML_BITS[s], 0, 0).wrapping_add(bias);
            return true;
        }
        if s > tbl::MAX_OF_SYM {
            return false;
        }
        self.log = 0;
        self.max_add_bits = sym;
        self.max_step_bits = sym;
        *(dst + base_off) = tbl::pack_fse_seq_entry(1u32 << sym, sym, 0, 0).wrapping_add(bias);
        return true;
    }

    pub(module) unsafe const fn build_from_norm_into(
        self: &mut FseSeqMeta,
        dst: *mut u64,
        base_off: usize,
        norm: []i16,
        nsyms: usize,
        log: u32,
        kind: u8,
    ) bool {
        let tsize: usize = 1usize << log as usize;
        let tmask: usize = tsize.wrapping_sub(1);
        let mut syms: [u8; 512] = [0; 512];
        let mut next_state: [u16; 64] = [0; 64];
        let mut high_thr: usize = tsize.wrapping_sub(1);
        let mut max_add: u8 = 0;
        let mut max_step: u8 = 0;

        let norm_p = norm.as_ptr();
        let syms_p: *mut u8 = &mut syms[0];
        let ns_p: *mut u16 = &mut next_state[0];

        let mut s: usize = 0;
        while s < nsyms {
            let c = *(norm_p + s);
            if c == -1 {
                *(syms_p + high_thr) = s as u8;
                *(ns_p + s) = 1;
                high_thr = high_thr.wrapping_sub(1);
            } else if c > 0 {
                *(ns_p + s) = c as u16;
            }
            s = s.wrapping_add(1);
        }
        let step: usize = (tsize >> 1).wrapping_add(tsize >> 3).wrapping_add(3);
        let mut pos: usize = 0;
        s = 0;
        while s < nsyms {
            let c = *(norm_p + s);
            if c > 0 {
                let mut k = c as usize;
                while k > 0 {
                    *(syms_p + pos) = s as u8;
                    pos = pos.wrapping_add(step) & tmask;
                    while pos > high_thr {
                        pos = pos.wrapping_add(step) & tmask;
                    }
                    k = k.wrapping_sub(1);
                }
            }
            s = s.wrapping_add(1);
        }
        if pos != 0 {
            return false;
        }
        let ent_p = dst + base_off;
        let bias: u64 = base_off as u64 << 48;
        let ll_bp: *const u32 = &tbl::LL_BASE[0];
        let ll_nbp: *const u8 = &tbl::LL_BITS[0];
        let ml_bp: *const u32 = &tbl::ML_BASE[0];
        let ml_nbp: *const u8 = &tbl::ML_BITS[0];
        let mut u: usize = 0;
        while u < tsize {
            let sym = (*(syms_p + u)) as usize;
            let st = (*(ns_p + sym)) as u32;
            *(ns_p + sym) = st.wrapping_add(1) as u16;
            let nb_bits = log.wrapping_sub(tbl::high_bit32(st));
            let next_base = st.wrapping_shl(nb_bits).wrapping_sub(tsize as u32) as u16;
            let (base, add_bits) = if kind == 0 {
                (*(ll_bp + sym), *(ll_nbp + sym))
            } else if kind == 1 {
                (*(ml_bp + sym), *(ml_nbp + sym))
            } else {
                (1u32.wrapping_shl(sym as u32), sym as u8)
            };
            if add_bits > max_add {
                max_add = add_bits;
            }
            let sb = add_bits.wrapping_add(nb_bits as u8);
            if sb > max_step {
                max_step = sb;
            }
            *(ent_p + u) = tbl::pack_fse_seq_entry(base, add_bits, nb_bits as u8, next_base).wrapping_add(bias);
            u = u.wrapping_add(1);
        }
        self.log = log;
        self.max_add_bits = max_add;
        self.max_step_bits = max_step;
        return true;
    }
}

// Single-load packed FSE table for LL (<=512), ML (<=512), or OF (<=256) sequence decoding.
pub(module) struct FseSeqDecTable {
    pub(module) log: u32,
    pub(module) max_add_bits: u8,
    pub(module) max_step_bits: u8,
    pub(module) entries: [u64; 512],
}

extend FseSeqDecTable {
    pub(module) const fn empty() FseSeqDecTable {
        return FseSeqDecTable { log: 0, max_add_bits: 0, max_step_bits: 0, entries: [0; 512] };
    }

    // Load a compile-time predefined table (`kind`: 0=LL, 1=ML, 2=OF).
    pub(module) const fn set_predef(self: &mut FseSeqDecTable, kind: u8) {
        if kind == 0 {
            self.log = tbl::PREDEF_LL_LOG;
            self.max_add_bits = 16;
            self.max_step_bits = 22;
            for i in 0..64usize {
                self.entries[i] = tbl::PREDEF_LL_DEC[i];
            }
        } else if kind == 1 {
            self.log = tbl::PREDEF_ML_LOG;
            self.max_add_bits = 16;
            self.max_step_bits = 22;
            for i in 0..64usize {
                self.entries[i] = tbl::PREDEF_ML_DEC[i];
            }
        } else {
            self.log = tbl::PREDEF_OF_LOG;
            self.max_add_bits = 28;
            self.max_step_bits = 33;
            for i in 0..32usize {
                self.entries[i] = tbl::PREDEF_OF_DEC[i];
            }
        }
    }

    // Build an RLE single-symbol table (`log = 0`, 0 state bits per step).
    pub(module) const fn set_rle(self: &mut FseSeqDecTable, sym: u8, kind: u8) bool {
        let s = sym as usize;
        if kind == 0 {
            if s > tbl::MAX_LL_SYM {
                return false;
            }
            self.log = 0;
            self.max_add_bits = tbl::LL_BITS[s];
            self.max_step_bits = tbl::LL_BITS[s];
            self.entries[0] = tbl::pack_fse_seq_entry(tbl::LL_BASE[s], tbl::LL_BITS[s], 0, 0);
            return true;
        }
        if kind == 1 {
            if s > tbl::MAX_ML_SYM {
                return false;
            }
            self.log = 0;
            self.max_add_bits = tbl::ML_BITS[s];
            self.max_step_bits = tbl::ML_BITS[s];
            self.entries[0] = tbl::pack_fse_seq_entry(tbl::ML_BASE[s], tbl::ML_BITS[s], 0, 0);
            return true;
        }
        if s > tbl::MAX_OF_SYM {
            return false;
        }
        self.log = 0;
        self.max_add_bits = sym;
        self.max_step_bits = sym;
        self.entries[0] = tbl::pack_fse_seq_entry(1u32 << sym, sym, 0, 0);
        return true;
    }

    // Build an FSE sequence decode table from normalized counts `norm[0..nsyms]`.
    pub(module) const fn build_from_norm(self: &mut FseSeqDecTable, norm: []i16, nsyms: usize, log: u32, kind: u8) bool {
        let tsize: usize = 1usize << log as usize;
        let tmask: usize = tsize.wrapping_sub(1);
        let mut syms: [u8; 512] = [0; 512];
        let mut next_state: [u16; 64] = [0; 64];
        let mut high_thr: usize = tsize.wrapping_sub(1);
        let mut max_add: u8 = 0;
        let mut max_step: u8 = 0;

        let norm_p = norm.as_ptr();
        let syms_p: *mut u8 = &mut syms[0];
        let ns_p: *mut u16 = &mut next_state[0];

        let mut s: usize = 0;
        while s < nsyms {
            let c = unsafe *(norm_p + s);
            if c == -1 {
                unsafe {
                    *(syms_p + high_thr) = s as u8;
                    *(ns_p + s) = 1;
                }
                high_thr = high_thr.wrapping_sub(1);
            } else if c > 0 {
                unsafe {
                    *(ns_p + s) = c as u16;
                }
            }
            s = s.wrapping_add(1);
        }
        let step: usize = (tsize >> 1).wrapping_add(tsize >> 3).wrapping_add(3);
        let mut pos: usize = 0;
        s = 0;
        while s < nsyms {
            let c = unsafe *(norm_p + s);
            if c > 0 {
                let mut k = c as usize;
                while k > 0 {
                    unsafe {
                        *(syms_p + pos) = s as u8;
                    }
                    pos = pos.wrapping_add(step) & tmask;
                    while pos > high_thr {
                        pos = pos.wrapping_add(step) & tmask;
                    }
                    k = k.wrapping_sub(1);
                }
            }
            s = s.wrapping_add(1);
        }
        if pos != 0 {
            return false;
        }
        let ent_p: *mut u64 = &mut self.entries[0];
        let ll_bp: *const u32 = &tbl::LL_BASE[0];
        let ll_nbp: *const u8 = &tbl::LL_BITS[0];
        let ml_bp: *const u32 = &tbl::ML_BASE[0];
        let ml_nbp: *const u8 = &tbl::ML_BITS[0];
        let mut u: usize = 0;
        while u < tsize {
            let sym = (unsafe *(syms_p + u)) as usize;
            let st = (unsafe *(ns_p + sym)) as u32;
            unsafe {
                *(ns_p + sym) = st.wrapping_add(1) as u16;
            }
            let nb_bits = log.wrapping_sub(tbl::high_bit32(st));
            let next_base = st.wrapping_shl(nb_bits).wrapping_sub(tsize as u32) as u16;
            let (base, add_bits) = if kind == 0 {
                unsafe (*(ll_bp + sym), *(ll_nbp + sym))
            } else if kind == 1 {
                unsafe (*(ml_bp + sym), *(ml_nbp + sym))
            } else {
                (1u32.wrapping_shl(sym as u32), sym as u8)
            };
            if add_bits > max_add {
                max_add = add_bits;
            }
            let sb = add_bits.wrapping_add(nb_bits as u8);
            if sb > max_step {
                max_step = sb;
            }
            unsafe {
                *(ent_p + u) = tbl::pack_fse_seq_entry(base, add_bits, nb_bits as u8, next_base);
            }
            u = u.wrapping_add(1);
        }
        self.log = log;
        self.max_add_bits = max_add;
        self.max_step_bits = max_step;
        return true;
    }
}

// ============================================================================
// FSE Frequency Normalizer & Compression Table (`FseEncTable`)
// ============================================================================

// Normalize raw symbol frequencies `counts[0..=max_sym]` into `norm[0..=max_sym]` summing to
// `1 << table_log` (using `-1` for rare nonzero symbols). Returns `true` on success.
pub(module) const fn normalize_counts(counts: []u32, total: u32, max_sym: usize, table_log: u32, norm: []mut i16) bool {
    let table_size: i32 = (1u32 << table_log) as i32;
    let mut active: usize = 0;
    for s in 0..=max_sym {
        norm[s] = 0;
        if counts[s] > 0 {
            active = active.wrapping_add(1);
        }
    }
    if active <= 1 || total == 0 || active > table_size as usize {
        return false;
    }
    // Scale proportionally; every nonzero symbol gets at least `-1` (1 cell).
    let mut assigned: i32 = 0;
    let mut largest_sym: usize = 0;
    let mut largest_cnt: u32 = 0;
    for s in 0..=max_sym {
        let c = counts[s];
        if c == 0 {
            continue;
        }
        if c > largest_cnt {
            largest_cnt = c;
            largest_sym = s;
        }
        let scaled = ((c as u64).wrapping_mul(table_size as u64) / total as u64) as i32;
        if scaled == 0 {
            norm[s] = -1;
            assigned += 1;
        } else {
            norm[s] = scaled as i16;
            assigned += scaled;
        }
    }
    // Distribute remaining deficit/surplus cleanly (guaranteed exact sum == table_size).
    let mut diff = table_size - assigned;
    if diff > 0 {
        norm[largest_sym] = (norm[largest_sym] as i32 + diff) as i16;
    } else if diff < 0 {
        // Reduce positive counts > 1 greedily, largest first.
        while diff < 0 {
            let mut best: usize = 0;
            let mut best_v: i16 = 1;
            for s in 0..=max_sym {
                if norm[s] > best_v {
                    best_v = norm[s];
                    best = s;
                }
            }
            if best_v <= 1 {
                return false;
            }
            let take = if best_v as i32 - 1 < -diff {
                best_v as i32 - 1
            } else {
                -diff
            };
            norm[best] = (best_v as i32 - take) as i16;
            diff += take;
        }
    }
    return true;
}

// FSE compression table supporting `log <= 9` (`<= 512` states) and `<= 64` symbols.
// `sym_tt[s]` packs `delta_nb_bits[s]` (low 32) | `(delta_find_state[s] as u32) << 32` for single-load encoding.
pub(module) struct FseEncTable {
    pub(module) log: u32,
    pub(module) sym_tt: [u64; 64],
    pub(module) state_table: [u16; 512],
}

extend FseEncTable {
    pub(module) const fn empty() FseEncTable {
        return FseEncTable { log: 0, sym_tt: [0; 64], state_table: [0; 512] };
    }

    // Build an RLE compression table (0 bits emitted per symbol).
    pub(module) const fn build_rle(self: &mut FseEncTable, sym: u8) {
        self.log = 0;
        self.sym_tt[sym as usize] = 0;
        self.state_table[0] = 0;
    }

    // Build an FSE compression table from normalized counts `norm[0..=max_sym]`.
    @noinline
    pub(module) const fn build(self: &mut FseEncTable, norm: []i16, max_sym: usize, log: u32) bool {
        if log > 9 || max_sym >= 64 || max_sym >= norm.len() {
            return false;
        }
        let tsize: usize = 1usize << log as usize;
        let tmask: usize = tsize.wrapping_sub(1);
        let mut syms: [u8; 512] = [0; 512];
        let mut cumul: [u32; 65] = [0; 65];
        let mut high_thr: usize = tsize.wrapping_sub(1);

        cumul[0] = 0;
        for s in 0..=max_sym {
            let c = norm[s];
            if c == -1 {
                syms[high_thr & 511] = s as u8;
                high_thr = high_thr.wrapping_sub(1);
                cumul[s + 1] = cumul[s].wrapping_add(1);
            } else if c > 0 {
                cumul[s + 1] = cumul[s].wrapping_add(c as u32);
            } else {
                cumul[s + 1] = cumul[s];
            }
        }
        if cumul[max_sym + 1] as usize != tsize {
            return false;
        }
        let step: usize = (tsize >> 1).wrapping_add(tsize >> 3).wrapping_add(3);
        let mut pos: usize = 0;
        for s in 0..=max_sym {
            let c = norm[s];
            if c > 0 {
                for _ in 0..c as usize {
                    syms[pos & 511] = s as u8;
                    pos = pos.wrapping_add(step) & tmask;
                    while pos > high_thr {
                        pos = pos.wrapping_add(step) & tmask;
                    }
                }
            }
        }
        if pos != 0 {
            return false;
        }
        let mut sym_pos = cumul;
        for u in 0..tsize {
            let s = syms[u] as usize;
            let idx = sym_pos[s] as usize;
            self.state_table[idx] = (tsize + u) as u16;
            sym_pos[s] = sym_pos[s].wrapping_add(1);
        }
        let mut total: i32 = 0;
        for s in 0..=max_sym {
            let c = norm[s] as i32;
            if c == 0 {
                self.sym_tt[s] = 0;
            } else if c == -1 || c == 1 {
                let dnb = (log << 16).wrapping_sub(tsize as u32);
                let dfs = total - 1;
                self.sym_tt[s] = dnb as u64 | (dfs as u32) as u64 << 32;
                total += 1;
            } else {
                let max_bits_out = log.wrapping_sub(tbl::high_bit32((c - 1) as u32));
                let min_state_plus = c as u32 << max_bits_out;
                let dnb = (max_bits_out << 16).wrapping_sub(min_state_plus);
                let dfs = total - c;
                self.sym_tt[s] = dnb as u64 | (dfs as u32) as u64 << 32;
                total += c;
            }
        }
        self.log = log;
        return true;
    }

    @always_inline
    pub(module) const fn init_state(self: &FseEncTable, sym: u8) u32 {
        if self.log == 0 {
            return 0;
        }
        let tt = self.sym_tt[sym as usize];
        let dnb = tt as u32;
        let dfs = (tt >> 32) as i32;
        let nb_bits_out = dnb.wrapping_add(1u32 << 15) >> 16;
        let tmp = (nb_bits_out << 16).wrapping_sub(dnb);
        let idx = ((tmp >> nb_bits_out) as i32 + dfs) as usize;
        return self.state_table[idx];
    }

    @always_inline
    pub(module) const fn encode_sym(self: &FseEncTable, bw: &mut BitWriterRev, state: &mut u32, sym: u8) {
        if self.log == 0 {
            return;
        }
        let tt = self.sym_tt[sym as usize];
        let dnb = tt as u32;
        let dfs = (tt >> 32) as i32;
        let st = *state;
        let nb_bits_out = st.wrapping_add(dnb) >> 16;
        bw.add_bits(st, nb_bits_out);
        let idx = ((st >> nb_bits_out) as i32 + dfs) as usize;
        *state = self.state_table[idx];
    }
}

// ============================================================================
// Huffman Decode Table (`HuffDecTable`) + 1-Stream & 4-Stream Pure-Leaf Decoders
// ============================================================================

// Canonical Huffman decode table (`max_bits <= 11`, scaled to 2048 entries).
// `t1` packs `(sym | (nb_bits << 8))` (`4 KiB`) for L1d-resident 1-stream and 4-stream decode.
pub(module) struct HuffDecTable {
    pub(module) valid: bool,
    pub(module) max_bits: u32,
    pub(module) t1: [u16; 2048],
}

extend HuffDecTable {
    pub(module) const fn empty() HuffDecTable {
        return HuffDecTable { valid: false, max_bits: 0, t1: [0; 2048] };
    }

    // Parse an RFC 8878 §4.2.1 Huffman tree description from `src` and populate `self.t1`.
    // Returns bytes consumed by the Huffman tree header.
    pub(module) const fn decode_header(self: &mut HuffDecTable, src: []u8) Result<usize, cerr::CompressError> {
        if src.len() == 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
        }
        let hdr = src[0] as usize;
        let mut weights: [u8; 256] = [0; 256];
        let mut nsyms: usize = 0;
        let mut header_bytes: usize = 0;

        if hdr >= 128 {
            // Direct 4-bit weights (high nibble = even symbol, low nibble = odd symbol).
            nsyms = hdr - 127;
            let payload_len = nsyms.wrapping_add(1) >> 1;
            header_bytes = 1usize.wrapping_add(payload_len);
            if src.len() < header_bytes {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
            }
            for i in 0..nsyms {
                let b = src[1usize.wrapping_add(i >> 1)];
                weights[i] = if (i & 1) == 0 {
                    b >> 4
                } else {
                    b & 0xF
                };
            }
        } else {
            // FSE-compressed weights of length `hdr` bytes.
            header_bytes = 1usize.wrapping_add(hdr);
            if hdr < 2 || src.len() < header_bytes {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
            }
            let fse_slice = src[1..header_bytes];
            let mut norm: [i16; 16] = [0; 16];
            let mut fse_nsyms: usize = 0;
            let mut fse_log: u32 = 0;
            let ncount_len = switch read_fse_ncount(
                fse_slice,
                12,
                tbl::MAX_HUF_WEIGHT_LOG,
                &mut norm[0..16],
                &mut fse_nsyms,
                &mut fse_log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(e);
                },
            };
            if ncount_len >= fse_slice.len() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, ncount_len));
            }
            // Build tiny weight FSE decode table (`<= 64` entries).
            let tsize: usize = 1usize << fse_log as usize;
            let tmask: usize = tsize.wrapping_sub(1);
            let mut syms: [u8; 64] = [0; 64];
            let mut next_st: [u16; 16] = [0; 16];
            let mut high_thr: usize = tsize.wrapping_sub(1);
            for s in 0..fse_nsyms {
                let c = norm[s];
                if c == -1 {
                    syms[high_thr] = s as u8;
                    high_thr = high_thr.wrapping_sub(1);
                    next_st[s] = 1;
                } else if c > 0 {
                    next_st[s] = c as u16;
                }
            }
            let step: usize = (tsize >> 1).wrapping_add(tsize >> 3).wrapping_add(3);
            let mut pos: usize = 0;
            for s in 0..fse_nsyms {
                let c = norm[s];
                if c > 0 {
                    for _ in 0..c as usize {
                        syms[pos] = s as u8;
                        pos = pos.wrapping_add(step) & tmask;
                        while pos > high_thr {
                            pos = pos.wrapping_add(step) & tmask;
                        }
                    }
                }
            }
            if pos != 0 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
            }
            // Pack `(sym | (nb_bits << 8) | (next_base << 16))` per state.
            let mut wdt: [u32; 64] = [0; 64];
            for u in 0..tsize {
                let s = syms[u] as usize;
                let st = next_st[s] as u32;
                next_st[s] = next_st[s].wrapping_add(1);
                let nb = fse_log.wrapping_sub(tbl::high_bit32(st));
                let nbase = (st << nb).wrapping_sub(tsize as u32);
                wdt[u] = s as u32 | nb << 8 | nbase << 16;
            }
            // Decode 2 interleaved FSE states from the backward bitstream.
            let bs = fse_slice[ncount_len..fse_slice.len()];
            let mut br = switch unsafe BitReaderRev::init(bs.as_ptr(), bs.len()) {
                Some(r) => r,
                None => {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
                },
            };
            let _ = unsafe br.refill();
            let mut st1 = br.read_bits(fse_log) as usize;
            let mut st2 = br.read_bits(fse_log) as usize;
            if br.overflowed() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
            }
            loop {
                let _ = unsafe br.refill();
                let e1 = wdt[st1];
                if nsyms >= 255 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
                }
                weights[nsyms] = (e1 & 0xFF) as u8;
                nsyms = nsyms.wrapping_add(1);
                let nb1 = e1 >> 8 & 0xFF;
                if br.remaining_bits() < nb1 as u64 {
                    weights[nsyms] = (wdt[st2] & 0xFF) as u8;
                    nsyms = nsyms.wrapping_add(1);
                    break;
                }
                st1 = ((e1 >> 16) + br.read_bits(nb1) as u32) as usize;

                let e2 = wdt[st2];
                if nsyms >= 255 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
                }
                weights[nsyms] = (e2 & 0xFF) as u8;
                nsyms = nsyms.wrapping_add(1);
                let nb2 = e2 >> 8 & 0xFF;
                if br.remaining_bits() < nb2 as u64 {
                    weights[nsyms] = (wdt[st1] & 0xFF) as u8;
                    nsyms = nsyms.wrapping_add(1);
                    break;
                }
                st2 = ((e2 >> 16) + br.read_bits(nb2) as u32) as usize;
            }
            if !br.is_empty() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 1));
            }
        }

        if nsyms == 0 || nsyms > 255 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
        }
        let mut weight_total: u32 = 0;
        let mut rank_count: [u32; 13] = [0; 13];
        for i in 0..nsyms {
            let w = weights[i] as u32;
            if w > tbl::MAX_HUFF_LOG {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
            }
            if w > 0 {
                weight_total = weight_total.wrapping_add(1u32 << w.wrapping_sub(1));
                rank_count[w as usize] = rank_count[w as usize].wrapping_add(1);
            }
        }
        if weight_total == 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
        }
        let max_bits = tbl::high_bit32(weight_total).wrapping_add(1);
        if max_bits > tbl::MAX_HUFF_LOG {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
        }
        let left = (1u32 << max_bits).wrapping_sub(weight_total);
        // Remaining gap must be an exact power of two (`last_weight = log2(left) + 1`).
        if left == 0 || (left & left.wrapping_sub(1)) != 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
        }
        let last_w = tbl::high_bit32(left).wrapping_add(1);
        weights[nsyms] = last_w as u8;
        rank_count[last_w as usize] = rank_count[last_w as usize].wrapping_add(1);
        let total_syms = nsyms.wrapping_add(1);

        // Assign canonical table slots scaled directly to `MAX_HUFF_LOG = 11` (2048 entries)
        // so hot decode loops always use a constant `>> 53` shift!
        let scale_shift = tbl::MAX_HUFF_LOG.wrapping_sub(max_bits);
        let mut rank_idx: [usize; 13] = [0; 13];
        let mut idx: usize = 0;
        for w in 1..=max_bits as usize {
            rank_idx[w] = idx;
            let span = rank_count[w] as usize << w - 1 + scale_shift as usize;
            idx = idx.wrapping_add(span);
        }
        if idx != tbl::MAX_HUFF_SIZE {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, 0));
        }
        let t1p: *mut u16 = &mut self.t1[0];
        for s in 0..total_syms {
            let w = weights[s] as usize;
            if w == 0 {
                continue;
            }
            let nb = max_bits.wrapping_add(1).wrapping_sub(w as u32);
            let entry: u16 = s as u16 | nb as u16 << 8;
            let cnt: usize = 1usize << w - 1 + scale_shift as usize;
            let start = rank_idx[w];
            rank_idx[w] = start.wrapping_add(cnt);
            let mut j: usize = 0;
            if cnt >= 8 {
                let v = Simd::<u16, 8>::splat(entry);
                while j + 8 <= cnt {
                    unsafe simd::store_unaligned::<u16, 8>(t1p + start.wrapping_add(j), v);
                    j = j.wrapping_add(8);
                }
            }
            while j < cnt {
                unsafe {
                    *(t1p + start.wrapping_add(j)) = entry;
                }
                j = j.wrapping_add(1);
            }
        }
        self.valid = true;
        self.max_bits = max_bits;
        return Ok(header_bytes);
    }
}

// Decode a single Huffman stream into `dst[0..regen_size]`.
@noinline
pub(module) unsafe const fn huff_decode_1x(
    tbl_ref: &HuffDecTable,
    src: *const u8,
    src_len: usize,
    dst: *mut u8,
    regen_size: usize,
) bool {
    let mut br = switch BitReaderRev::init(src, src_len) {
        Some(r) => r,
        None => {
            return false;
        },
    };
    let t1: *const u16 = &tbl_ref.t1[0];
    let mut op = dst;
    let op_end = dst + regen_size;
    let start = br.start;
    let mut p = br.ptr;
    let mut bb = br.bit_buf;
    let mut bc = br.bits_consumed;

    // Fast loop: 5 symbols per refill (`5 * 11 = 55 <= 56` bits).
    if regen_size >= 5 && p >= start + 8 {
        let op_fast = op_end - 5;
        let p_fast = start + 8;
        while op <= op_fast && p >= p_fast {
            let adv = (bc >> 3) as usize;
            p = p - adv;
            bc &= 7;
            bb = read_le_u64(p).wrapping_shl(bc);

            let e0: u32 = *(t1 + (bb >> 53) as usize);
            *op = e0 as u8;
            let n0 = e0 >> 8;
            bb = bb.wrapping_shl(n0);
            bc = bc.wrapping_add(n0);

            let e1: u32 = *(t1 + (bb >> 53) as usize);
            *(op + 1) = e1 as u8;
            let n1 = e1 >> 8;
            bb = bb.wrapping_shl(n1);
            bc = bc.wrapping_add(n1);

            let e2: u32 = *(t1 + (bb >> 53) as usize);
            *(op + 2) = e2 as u8;
            let n2 = e2 >> 8;
            bb = bb.wrapping_shl(n2);
            bc = bc.wrapping_add(n2);

            let e3: u32 = *(t1 + (bb >> 53) as usize);
            *(op + 3) = e3 as u8;
            let n3 = e3 >> 8;
            bb = bb.wrapping_shl(n3);
            bc = bc.wrapping_add(n3);

            let e4: u32 = *(t1 + (bb >> 53) as usize);
            *(op + 4) = e4 as u8;
            let n4 = e4 >> 8;
            bb = bb.wrapping_shl(n4);
            bc = bc.wrapping_add(n4);

            op = op + 5;
        }
    }
    br.ptr = p;
    br.bit_buf = bb;
    br.bits_consumed = bc;

    while op < op_end {
        let _ = br.refill();
        let e: u32 = *(t1 + (br.bit_buf >> 53) as usize);
        let nb = e >> 8;
        br.bit_buf = br.bit_buf.wrapping_shl(nb);
        br.bits_consumed = br.bits_consumed.wrapping_add(nb);
        if unlikely(br.overflowed()) {
            return false;
        }
        *op = e as u8;
        op = op + 1;
    }
    let _ = br.refill();
    return br.is_empty();
}

// State struct for the pure-leaf 4-stream Huffman decoder (2 register args total -> 0 spills).
struct Huff4State {
    p0: *const u8,
    p1: *const u8,
    p2: *const u8,
    p3: *const u8,
    b0: u64,
    b1: u64,
    b2: u64,
    b3: u64,
    c0: u32,
    c1: u32,
    c2: u32,
    c3: u32,
    o0: *mut u8,
    o1: *mut u8,
    o2: *mut u8,
    o3: *mut u8,
    f0: *const u8,
    f1: *const u8,
    f2: *const u8,
    f3: *const u8,
}

// Pure-leaf 4-stream interleaved 5-symbol/refill Huffman decoder on L1-hot `t1` (`4 KiB`).
// Outer loop computes a safe batch count (`min_rem >> 3`) so the inner loop has ZERO bounds
// branches and ZERO stack spills (`18` live regs), decoding 20 literals per refill!
@noinline
unsafe const fn huff_decode_4x1_loop(t1: *const u16, st: &mut Huff4State, mut iters_left: usize) {
    let mut p0 = st.p0;
    let mut p1 = st.p1;
    let mut p2 = st.p2;
    let mut p3 = st.p3;
    let mut c0 = st.c0;
    let mut c1 = st.c1;
    let mut c2 = st.c2;
    let mut c3 = st.c3;
    let mut o0 = st.o0;
    let mut o1 = st.o1;
    let mut o2 = st.o2;
    let mut o3 = st.o3;

    while iters_left > 0 && p0 > st.f0 && p1 > st.f1 && p2 > st.f2 && p3 > st.f3 {
        let r0 = (p0 - st.f0) as usize;
        let r1 = (p1 - st.f1) as usize;
        let r2 = (p2 - st.f2) as usize;
        let r3 = (p3 - st.f3) as usize;
        let m01 = if r0 < r1 {
            r0
        } else {
            r1
        };
        let m23 = if r2 < r3 {
            r2
        } else {
            r3
        };
        let min_rem = if m01 < m23 {
            m01
        } else {
            m23
        };
        let safe_iters = min_rem >> 3;
        if safe_iters == 0 {
            break;
        }
        let mut batch = if safe_iters < iters_left {
            safe_iters
        } else {
            iters_left
        };
        iters_left = iters_left.wrapping_sub(batch);

        // Zero-bounds, zero-spill inner kernel: 5 symbols/stream (`5 * 11 = 55 <= 56` bits) = 20 B/iter!
        while batch > 0 {
            batch = batch.wrapping_sub(1);
            p0 = p0 - (c0 >> 3) as usize;
            c0 &= 7;
            let mut b0 = read_le_u64(p0).wrapping_shl(c0);
            p1 = p1 - (c1 >> 3) as usize;
            c1 &= 7;
            let mut b1 = read_le_u64(p1).wrapping_shl(c1);
            p2 = p2 - (c2 >> 3) as usize;
            c2 &= 7;
            let mut b2 = read_le_u64(p2).wrapping_shl(c2);
            p3 = p3 - (c3 >> 3) as usize;
            c3 &= 7;
            let mut b3 = read_le_u64(p3).wrapping_shl(c3);

            // Symbol 0..3 packed into 4 `u32` stores + 4 `strb` for Symbol 4 (8 stores vs 20 stores/iter!).
            let e00 = (*(t1 + (b0 >> 53) as usize)) as u32;
            let e10 = (*(t1 + (b1 >> 53) as usize)) as u32;
            let e20 = (*(t1 + (b2 >> 53) as usize)) as u32;
            let e30 = (*(t1 + (b3 >> 53) as usize)) as u32;
            let mut w0 = e00 & 0xFF;
            let mut w1 = e10 & 0xFF;
            let mut w2 = e20 & 0xFF;
            let mut w3 = e30 & 0xFF;
            let n00 = e00 >> 8;
            let n10 = e10 >> 8;
            let n20 = e20 >> 8;
            let n30 = e30 >> 8;
            b0 = b0.wrapping_shl(n00);
            b1 = b1.wrapping_shl(n10);
            b2 = b2.wrapping_shl(n20);
            b3 = b3.wrapping_shl(n30);
            c0 = c0.wrapping_add(n00);
            c1 = c1.wrapping_add(n10);
            c2 = c2.wrapping_add(n20);
            c3 = c3.wrapping_add(n30);

            // Symbol 1
            let e01 = (*(t1 + (b0 >> 53) as usize)) as u32;
            let e11 = (*(t1 + (b1 >> 53) as usize)) as u32;
            let e21 = (*(t1 + (b2 >> 53) as usize)) as u32;
            let e31 = (*(t1 + (b3 >> 53) as usize)) as u32;
            w0 |= (e01 & 0xFF) << 8;
            w1 |= (e11 & 0xFF) << 8;
            w2 |= (e21 & 0xFF) << 8;
            w3 |= (e31 & 0xFF) << 8;
            let n01 = e01 >> 8;
            let n11 = e11 >> 8;
            let n21 = e21 >> 8;
            let n31 = e31 >> 8;
            b0 = b0.wrapping_shl(n01);
            b1 = b1.wrapping_shl(n11);
            b2 = b2.wrapping_shl(n21);
            b3 = b3.wrapping_shl(n31);
            c0 = c0.wrapping_add(n01);
            c1 = c1.wrapping_add(n11);
            c2 = c2.wrapping_add(n21);
            c3 = c3.wrapping_add(n31);

            // Symbol 2
            let e02 = (*(t1 + (b0 >> 53) as usize)) as u32;
            let e12 = (*(t1 + (b1 >> 53) as usize)) as u32;
            let e22 = (*(t1 + (b2 >> 53) as usize)) as u32;
            let e32 = (*(t1 + (b3 >> 53) as usize)) as u32;
            w0 |= (e02 & 0xFF) << 16;
            w1 |= (e12 & 0xFF) << 16;
            w2 |= (e22 & 0xFF) << 16;
            w3 |= (e32 & 0xFF) << 16;
            let n02 = e02 >> 8;
            let n12 = e12 >> 8;
            let n22 = e22 >> 8;
            let n32 = e32 >> 8;
            b0 = b0.wrapping_shl(n02);
            b1 = b1.wrapping_shl(n12);
            b2 = b2.wrapping_shl(n22);
            b3 = b3.wrapping_shl(n32);
            c0 = c0.wrapping_add(n02);
            c1 = c1.wrapping_add(n12);
            c2 = c2.wrapping_add(n22);
            c3 = c3.wrapping_add(n32);

            // Symbol 3
            let e03 = (*(t1 + (b0 >> 53) as usize)) as u32;
            let e13 = (*(t1 + (b1 >> 53) as usize)) as u32;
            let e23 = (*(t1 + (b2 >> 53) as usize)) as u32;
            let e33 = (*(t1 + (b3 >> 53) as usize)) as u32;
            write_le_u32(o0, w0 | (e03 & 0xFF) << 24);
            write_le_u32(o1, w1 | (e13 & 0xFF) << 24);
            write_le_u32(o2, w2 | (e23 & 0xFF) << 24);
            write_le_u32(o3, w3 | (e33 & 0xFF) << 24);
            let n03 = e03 >> 8;
            let n13 = e13 >> 8;
            let n23 = e23 >> 8;
            let n33 = e33 >> 8;
            b0 = b0.wrapping_shl(n03);
            b1 = b1.wrapping_shl(n13);
            b2 = b2.wrapping_shl(n23);
            b3 = b3.wrapping_shl(n33);
            c0 = c0.wrapping_add(n03);
            c1 = c1.wrapping_add(n13);
            c2 = c2.wrapping_add(n23);
            c3 = c3.wrapping_add(n33);

            // Symbol 4
            let e04 = (*(t1 + (b0 >> 53) as usize)) as u32;
            let e14 = (*(t1 + (b1 >> 53) as usize)) as u32;
            let e24 = (*(t1 + (b2 >> 53) as usize)) as u32;
            let e34 = (*(t1 + (b3 >> 53) as usize)) as u32;
            *(o0 + 4) = e04 as u8;
            *(o1 + 4) = e14 as u8;
            *(o2 + 4) = e24 as u8;
            *(o3 + 4) = e34 as u8;
            c0 = c0.wrapping_add(e04 >> 8);
            c1 = c1.wrapping_add(e14 >> 8);
            c2 = c2.wrapping_add(e24 >> 8);
            c3 = c3.wrapping_add(e34 >> 8);

            o0 = o0 + 5;
            o1 = o1 + 5;
            o2 = o2 + 5;
            o3 = o3 + 5;
        }
    }

    st.p0 = p0;
    st.p1 = p1;
    st.p2 = p2;
    st.p3 = p3;
    st.b0 = if c0 >= 64 {
        0u64
    } else {
        read_le_u64(p0).wrapping_shl(c0)
    };
    st.b1 = if c1 >= 64 {
        0u64
    } else {
        read_le_u64(p1).wrapping_shl(c1)
    };
    st.b2 = if c2 >= 64 {
        0u64
    } else {
        read_le_u64(p2).wrapping_shl(c2)
    };
    st.b3 = if c3 >= 64 {
        0u64
    } else {
        read_le_u64(p3).wrapping_shl(c3)
    };
    st.c0 = c0;
    st.c1 = c1;
    st.c2 = c2;
    st.c3 = c3;
    st.o0 = o0;
    st.o1 = o1;
    st.o2 = o2;
    st.o3 = o3;
}

@noinline
unsafe const fn huff_finish_stream(t1: *const u16, br: &mut BitReaderRev, mut op: *mut u8, op_end: *mut u8) bool {
    while op < op_end {
        let _ = br.refill();
        let e: u32 = *(t1 + (br.bit_buf >> 53) as usize);
        let nb = e >> 8;
        br.bit_buf = br.bit_buf.wrapping_shl(nb);
        br.bits_consumed = br.bits_consumed.wrapping_add(nb);
        if unlikely(br.overflowed()) {
            return false;
        }
        *op = e as u8;
        op = op + 1;
    }
    let _ = br.refill();
    return br.is_empty();
}

// Decode a 4-stream Huffman literals block (including its 6-byte jump table) into `dst[0..regen_size]`.
// Safety: `dst` must have at least `regen_size + 16` writable bytes.
@noinline
pub(module) unsafe const fn huff_decode_4x(
    tbl_ref: &mut HuffDecTable,
    src: *const u8,
    src_len: usize,
    dst: *mut u8,
    regen_size: usize,
) bool {
    if src_len < 10 || regen_size < 6 {
        return false;
    }
    let s1_len = read_le_u16(src) as usize;
    let s2_len = read_le_u16(src + 2) as usize;
    let s3_len = read_le_u16(src + 4) as usize;
    let total_payload = src_len.wrapping_sub(6);
    if s1_len.wrapping_add(s2_len).wrapping_add(s3_len) >= total_payload {
        return false;
    }
    let s4_len = total_payload.wrapping_sub(s1_len).wrapping_sub(s2_len).wrapping_sub(s3_len);

    let seg = regen_size.wrapping_add(3) >> 2;
    let seg4 = regen_size.wrapping_sub(seg.wrapping_mul(3));

    let s0 = src + 6;
    let s1 = s0 + s1_len;
    let s2 = s1 + s2_len;
    let s3 = s2 + s3_len;

    let mut br0 = switch BitReaderRev::init(s0, s1_len) {
        Some(r) => r,
        None => {
            return false;
        },
    };
    let mut br1 = switch BitReaderRev::init(s1, s2_len) {
        Some(r) => r,
        None => {
            return false;
        },
    };
    let mut br2 = switch BitReaderRev::init(s2, s3_len) {
        Some(r) => r,
        None => {
            return false;
        },
    };
    let mut br3 = switch BitReaderRev::init(s3, s4_len) {
        Some(r) => r,
        None => {
            return false;
        },
    };

    let mut o0 = dst;
    let mut o1 = dst + seg;
    let mut o2 = dst + seg.wrapping_mul(2);
    let mut o3 = dst + seg.wrapping_mul(3);
    let e0 = o1;
    let e1 = o2;
    let e2 = o3;
    let e3 = dst + regen_size;

    // Fast 4-stream 5-symbol/refill decode on L1-hot `t1` (`4 KiB`, zero inner spills!).
    let fast_iters = seg4 / 5;
    if fast_iters > 0 {
        let mut st = Huff4State {
            p0: br0.ptr,
            p1: br1.ptr,
            p2: br2.ptr,
            p3: br3.ptr,
            b0: br0.bit_buf,
            b1: br1.bit_buf,
            b2: br2.bit_buf,
            b3: br3.bit_buf,
            c0: br0.bits_consumed,
            c1: br1.bits_consumed,
            c2: br2.bits_consumed,
            c3: br3.bits_consumed,
            o0: o0,
            o1: o1,
            o2: o2,
            o3: o3,
            f0: s0 + 8,
            f1: s1 + 8,
            f2: s2 + 8,
            f3: s3 + 8,
        };
        huff_decode_4x1_loop(&tbl_ref.t1[0], &mut st, fast_iters);
        br0.ptr = st.p0;
        br1.ptr = st.p1;
        br2.ptr = st.p2;
        br3.ptr = st.p3;
        br0.bit_buf = st.b0;
        br1.bit_buf = st.b1;
        br2.bit_buf = st.b2;
        br3.bit_buf = st.b3;
        br0.bits_consumed = st.c0;
        br1.bits_consumed = st.c1;
        br2.bits_consumed = st.c2;
        br3.bits_consumed = st.c3;
        o0 = st.o0;
        o1 = st.o1;
        o2 = st.o2;
        o3 = st.o3;
    }

    let t1: *const u16 = &tbl_ref.t1[0];
    if !huff_finish_stream(t1, &mut br0, o0, e0) {
        return false;
    }
    if !huff_finish_stream(t1, &mut br1, o1, e1) {
        return false;
    }
    if !huff_finish_stream(t1, &mut br2, o2, e2) {
        return false;
    }
    return huff_finish_stream(t1, &mut br3, o3, e3);
}

// ============================================================================
// Huffman Encoder (`HuffEncTable`): Canonical Depth-Limited Builder + 1x/4x Emit
// ============================================================================

pub(module) struct HuffEncTable {
    pub(module) valid: bool,
    pub(module) max_bits: u32,
    pub(module) max_sym: usize,
    pub(module) weights: [u8; 256],
    pub(module) nb_bits: [u8; 256],
    pub(module) enc_lut: [u32; 256], // `(code << 6) | nb_bits` so `e >> 6` is code and `wrapping_shl(e)` shifts by `nb_bits`!
}

extend HuffEncTable {
    pub(module) const fn empty() HuffEncTable {
        return HuffEncTable {
            valid: false,
            max_bits: 0,
            max_sym: 0,
            weights: [0; 256],
            nb_bits: [0; 256],
            enc_lut: [0; 256],
        };
    }

    // Build canonical Huffman codes (`max_bits <= 11`) from byte counts `counts[0..256]`.
    // Returns `false` if fewer than 2 distinct symbols are present (caller should use Raw/RLE).
    @noinline
    pub(module) const fn build(self: &mut HuffEncTable, counts: []u32) bool {
        let mut active: [u64; 256] = [0; 256];
        let mut n: usize = 0;
        let mut max_sym: usize = 0;
        for s in 0..256usize {
            let c = counts[s];
            if c > 0 {
                active[n] = c as u64 << 8 | s as u64;
                n = n.wrapping_add(1);
                max_sym = s;
            }
            self.weights[s] = 0;
            self.nb_bits[s] = 0;
            self.enc_lut[s] = 0;
        }
        if n < 2 || n > 256 {
            self.valid = false;
            return false;
        }
        // Sort active symbols ascending by `(count, sym)` via packed-`u64` Shell sort (stable tie-breaking, ~2x fewer moves).
        let gaps: [usize; 5] = [57, 23, 10, 4, 1];
        for gi in 0..5usize {
            let gap = gaps[gi];
            if gap >= n {
                continue;
            }
            for i in gap..n {
                let k = active[i];
                let mut j = i;
                while j >= gap && active[j.wrapping_sub(gap) & 255] > k {
                    let prev = j.wrapping_sub(gap) & 255;
                    active[j] = active[prev];
                    j = prev;
                }
                active[j] = k;
            }
        }
        // Two-queue O(n) Huffman tree construction.
        let mut node_cnt: [u64; 512] = [0; 512];
        let mut parent: [u16; 512] = [0; 512];
        for i in 0..n {
            node_cnt[i] = active[i] >> 8;
        }
        let mut leaf_i: usize = 0;
        let mut int_i: usize = n;
        let mut next_node: usize = n;
        let total_nodes = n.wrapping_mul(2).wrapping_sub(1);
        while next_node < total_nodes {
            let c1 = if leaf_i < n && (int_i >= next_node || node_cnt[leaf_i] <= node_cnt[int_i]) {
                let r = leaf_i;
                leaf_i = leaf_i.wrapping_add(1);
                r
            } else {
                let r = int_i;
                int_i = int_i.wrapping_add(1);
                r
            };
            let c2 = if leaf_i < n && (int_i >= next_node || node_cnt[leaf_i] <= node_cnt[int_i]) {
                let r = leaf_i;
                leaf_i = leaf_i.wrapping_add(1);
                r
            } else {
                let r = int_i;
                int_i = int_i.wrapping_add(1);
                r
            };
            node_cnt[next_node] = node_cnt[c1].wrapping_add(node_cnt[c2]);
            parent[c1] = next_node as u16;
            parent[c2] = next_node as u16;
            next_node = next_node.wrapping_add(1);
        }
        let mut depth: [u8; 512] = [0; 512];
        let mut k = total_nodes.wrapping_sub(1);
        while k > 0 {
            k = k.wrapping_sub(1);
            depth[k] = depth[parent[k] as usize & 511].wrapping_add(1);
        }
        // Clamp depths to `MAX_HUFF_LOG = 11` and enforce exact Kraft sum == `2^11`.
        let mut lens: [u8; 256] = [0; 256];
        let mut kraft: u32 = 0;
        let budget: u32 = 1u32 << tbl::MAX_HUFF_LOG;
        for i in 0..n {
            let mut l = depth[i];
            if l > tbl::MAX_HUFF_LOG as u8 {
                l = tbl::MAX_HUFF_LOG as u8;
            }
            lens[i] = l;
            kraft = kraft.wrapping_add(1u32 << tbl::MAX_HUFF_LOG.wrapping_sub(l));
        }
        // Note: `active[0..n]` is sorted by `(count, sym)` ascending.
        while kraft > budget {
            let mut i: usize = 0;
            while i < n && kraft > budget {
                if lens[i] < tbl::MAX_HUFF_LOG as u8 {
                    let drop_k = 1u32 << tbl::MAX_HUFF_LOG.wrapping_sub(lens[i] as u32 + 1);
                    lens[i] = lens[i].wrapping_add(1);
                    kraft = kraft.wrapping_sub(drop_k);
                }
                i = i.wrapping_add(1);
            }
        }
        while kraft < budget {
            let mut i = n;
            while i > 0 && kraft < budget {
                i = i.wrapping_sub(1);
                if lens[i] > 1 {
                    let gain = 1u32 << tbl::MAX_HUFF_LOG.wrapping_sub(lens[i]);
                    if kraft.wrapping_add(gain) <= budget {
                        lens[i] = lens[i].wrapping_sub(1);
                        kraft = kraft.wrapping_add(gain);
                    }
                }
            }
        }
        let mut max_bits: u32 = 0;
        for i in 0..n {
            let l = lens[i] as u32;
            if l > max_bits {
                max_bits = l;
            }
            self.nb_bits[(active[i] & 0xFF) as usize] = lens[i];
        }
        let mut rank_count: [u32; 13] = [0; 13];
        for s in 0..=max_sym {
            let l = self.nb_bits[s] as u32;
            if l > 0 {
                let w = max_bits.wrapping_add(1).wrapping_sub(l);
                self.weights[s] = w as u8;
                rank_count[w as usize] = rank_count[w as usize].wrapping_add(1);
            }
        }
        // Canonical code assignment matching RFC 8878 §4.2.1.3 (ascending weight, ascending sym).
        let mut rank_code: [u32; 13] = [0; 13];
        let mut idx: u32 = 0;
        for w in 1..=max_bits as usize {
            rank_code[w] = idx >> (w - 1) as u32;
            idx = idx.wrapping_add(rank_count[w] << (w - 1) as u32);
        }
        for s in 0..=max_sym {
            let w = self.weights[s] as usize;
            if w > 0 {
                self.enc_lut[s] = (rank_code[w] & 0x7FF) << 6 | self.nb_bits[s] as u32;
                rank_code[w] = rank_code[w].wrapping_add(1);
            }
        }
        self.max_bits = max_bits;
        self.max_sym = max_sym;
        self.valid = true;
        return true;
    }

    // Estimate encoded bit count for byte histogram `counts[0..256]` using this table (`u64::MAX` if unencodable).
    pub(module) const fn estimate_bits(self: &HuffEncTable, counts: []u32) u64 {
        if !self.valid {
            return 0xFFFFFFFFFFFFFFFFu64;
        }
        let mut bits: u64 = 0;
        for s in 0..256usize {
            let c = counts[s];
            if c > 0 {
                let nb = self.nb_bits[s] as u64;
                if nb == 0 {
                    return 0xFFFFFFFFFFFFFFFFu64;
                }
                bits = bits.wrapping_add((c as u64).wrapping_mul(nb));
            }
        }
        return bits;
    }

    // Serialize the RFC 8878 §4.2.1 Huffman weight description (chooses smaller of direct vs FSE).
    // Returns `false` if the table cannot be represented (e.g., `max_sym > 128` and FSE header >= 128 B).
    @noinline
    pub(module) fn write_header(self: &HuffEncTable, out: &mut Vector<u8>) bool {
        // Omit the last nonzero symbol (`self.max_sym`) — decoder infers it.
        let nsyms = self.max_sym;
        // Direct 4-bit encoding size = 1 + ceil(nsyms / 2) bytes (valid when nsyms <= 128).
        let direct_size = if nsyms <= 128 {
            1usize.wrapping_add(nsyms.wrapping_add(1) >> 1)
        } else {
            9999usize
        };

        // Try FSE weight compression when `nsyms >= 16` (or mandatory when `nsyms > 128`).
        let mut fse_buf = Vector::<u8>::new();
        let mut fse_ok = false;
        if nsyms >= 16 || nsyms > 128 {
            let mut wcnt: [u32; 16] = [0; 16];
            let mut distinct: usize = 0;
            let mut max_w: usize = 0;
            for i in 0..nsyms {
                let w = self.weights[i] as usize;
                if wcnt[w] == 0 {
                    distinct = distinct.wrapping_add(1);
                }
                wcnt[w] = wcnt[w].wrapping_add(1);
                if w > max_w {
                    max_w = w;
                }
            }
            if distinct >= 2 {
                let mut log: u32 = 5;
                if distinct > 16 || nsyms > 128 {
                    log = 6;
                }
                let mut norm: [i16; 16] = [0; 16];
                if normalize_counts(&wcnt[0..16], nsyms as u32, max_w, log, &mut norm[0..16]) {
                    let mut ft = FseEncTable::empty();
                    if ft.build(&norm[0..16], max_w, log) {
                        write_fse_ncount(&norm[0..16], max_w, log, &mut fse_buf);
                        let bs_off = fse_buf.len();
                        let bs_cap = nsyms.wrapping_add(32);
                        fse_buf.resize_default(bs_off.wrapping_add(bs_cap));
                        let bs_ptr = unsafe {
                            fse_buf.as_mut_ptr() + bs_off
                        };
                        let mut bw = BitWriterRev::init(bs_ptr, bs_cap);
                        // Encode weights in exact reverse order for 2 interleaved FSE states!
                        // Decoder emits: w[0](st1), w[1](st2), w[2](st1), ..., stopping after final pair.
                        let mut st1: u32 = 0;
                        let mut st2: u32 = 0;
                        let mut idx = nsyms;
                        if (nsyms & 1) != 0 {
                            // Odd count: decoder stops after emitting st1=w[n-2], st2=w[n-1] -> no!
                            // Trace odd n=3: st1 emits w[0], update st1; st2 emits w[1], update st2;
                            // st1 emits w[2], remaining < nb1 -> wait: decoder emits BOTH st1 and st2!
                            // So decoder ALWAYS emits an EVEN number of weights? Wait:
                            // Look at decode loop:
                            //   emit st1; if rem < nb1 { emit st2; break; } update st1;
                            //   emit st2; if rem < nb2 { emit st1; break; } update st2;
                            // When breaking on first `if`, total emitted = 2k + 2 (EVEN).
                            // When breaking on second `if`, total emitted = 2k + 3 (ODD)!
                            // For ODD n (e.g. 3: w0, w1, w2):
                            //   1) emit w0 (st1), read nb1 -> st1 becomes w2
                            //   2) emit w1 (st2), rem < nb2 -> emit st1 (= w2) and BREAK!
                            // So st1 ends at w[n-1] (init from w[n-1]), st2 ends at w[n-2] (init from w[n-2]),
                            // and the last state update read before break is st1's update (encoding w[n-3])!
                            st1 = ft.init_state(self.weights[nsyms - 1]);
                            st2 = ft.init_state(self.weights[nsyms - 2]);
                            idx = nsyms - 2;
                            if idx > 0 {
                                idx -= 1;
                                ft.encode_sym(&mut bw, &mut st1, self.weights[idx]);
                            }
                        } else {
                            // Even n (e.g. 4: w0, w1, w2, w3):
                            //   1) emit w0 (st1), update st1 -> w2
                            //   2) emit w1 (st2), update st2 -> w3
                            //   3) emit w2 (st1), rem < nb1 -> emit st2 (= w3) and BREAK!
                            // So st2 ends at w[n-1], st1 ends at w[n-2].
                            st2 = ft.init_state(self.weights[nsyms - 1]);
                            st1 = ft.init_state(self.weights[nsyms - 2]);
                            idx = nsyms - 2;
                        }
                        while idx >= 2 {
                            idx -= 1;
                            ft.encode_sym(&mut bw, &mut st2, self.weights[idx]);
                            idx -= 1;
                            ft.encode_sym(&mut bw, &mut st1, self.weights[idx]);
                            let _ = unsafe bw.flush();
                        }
                        let tsize = 1u32 << log;
                        bw.add_bits(st2 - tsize, log);
                        bw.add_bits(st1 - tsize, log);
                        let bs_written = unsafe bw.close(bs_ptr);
                        if bs_written > 0 && bs_off.wrapping_add(bs_written) < 128 {
                            fse_buf.truncate(bs_off.wrapping_add(bs_written));
                            fse_ok = true;
                        }
                    }
                }
            }
        }

        if fse_ok && (1usize.wrapping_add(fse_buf.len()) < direct_size || nsyms > 128) {
            out.push(fse_buf.len() as u8);
            out.extend_from_slice(&fse_buf);
            return true;
        }
        if nsyms > 128 {
            return false;
        }
        // Emit direct 4-bit weights (high nibble first).
        out.push((nsyms + 127) as u8);
        let mut i: usize = 0;
        while i + 1 < nsyms {
            out.push(self.weights[i] << 4 | self.weights[i + 1]);
            i = i.wrapping_add(2);
        }
        if i < nsyms {
            out.push(self.weights[i] << 4);
        }
        return true;
    }
}

// Pure-leaf backward Huffman stream encoder into `dst[0..dst_cap]` (1 packed LUT load/sym, 0 calls).
// Returns bytes written (`0` if output exceeds `dst_cap`).
@noinline
pub(module) unsafe const fn huff_encode_1x(
    tbl_ref: &HuffEncTable,
    src: *const u8,
    src_len: usize,
    dst: *mut u8,
    dst_cap: usize,
) usize {
    let lut: *const u32 = &tbl_ref.enc_lut[0];
    let mut op = dst;
    let op_end = dst + dst_cap;
    let mut bit_buf: u64 = 0;
    let mut nbits: u32 = 0;
    let mut i = src_len;

    // Unrolled 4-symbol loop: max 4 * 11 = 44 <= 56 bits per single `u64` store flush.
    while i >= 4 {
        let e3 = *(lut + (*(src + i.wrapping_sub(1))) as usize);
        let e2 = *(lut + (*(src + i.wrapping_sub(2))) as usize);
        let e1 = *(lut + (*(src + i.wrapping_sub(3))) as usize);
        let e0 = *(lut + (*(src + i.wrapping_sub(4))) as usize);

        bit_buf |= ((e3 >> 6) as u64).wrapping_shl(nbits);
        nbits = nbits.wrapping_add(e3 & 15);
        bit_buf |= ((e2 >> 6) as u64).wrapping_shl(nbits);
        nbits = nbits.wrapping_add(e2 & 15);
        bit_buf |= ((e1 >> 6) as u64).wrapping_shl(nbits);
        nbits = nbits.wrapping_add(e1 & 15);
        bit_buf |= ((e0 >> 6) as u64).wrapping_shl(nbits);
        nbits = nbits.wrapping_add(e0 & 15);

        if unlikely(op + 8 > op_end) {
            while nbits >= 8 {
                if op >= op_end {
                    return 0;
                }
                *op = bit_buf as u8;
                op = op + 1;
                bit_buf >>= 8;
                nbits = nbits.wrapping_sub(8);
            }
        } else {
            write_le_u64(op, bit_buf);
            let adv = (nbits >> 3) as usize;
            op = op + adv;
            bit_buf = bit_buf.wrapping_shr(adv as u32 << 3);
            nbits &= 7;
        }
        i = i.wrapping_sub(4);
    }
    while i > 0 {
        i = i.wrapping_sub(1);
        let e = *(lut + (*(src + i)) as usize);
        bit_buf |= ((e >> 6) as u64).wrapping_shl(nbits);
        nbits = nbits.wrapping_add(e & 15);
    }
    // Emit sentinel `1` bit and flush all remaining bytes.
    bit_buf |= 1u64.wrapping_shl(nbits);
    nbits = nbits.wrapping_add(1);
    while nbits > 0 {
        if op >= op_end {
            return 0;
        }
        *op = bit_buf as u8;
        op = op + 1;
        bit_buf >>= 8;
        nbits = if nbits >= 8 {
            nbits.wrapping_sub(8)
        } else {
            0
        };
    }
    return (op - dst) as usize;
}

// Pure-leaf 2-stream interleaved Huffman encoder (2x ILP, 0 spills, 1 packed LUT load/sym!).
// Pure-leaf 0-spill 2-stream interleaved Huffman encoder (unbounded fast path).
// Caller guarantees `dst0` has `>= len0 + (len0 >> 1) + 16` bytes and `dst1` has `>= len1 + (len1 >> 1) + 16` bytes
// (since `MAX_HUFF_LOG = 11`, worst-case expansion is `11/8 = 1.375x < 1.5x`, so writes can never overflow).
@noinline
unsafe const fn huff_encode_2x_pair(
    lut: *const u32,
    src0: *const u8,
    len0: usize,
    dst0: *mut u8,
    src1: *const u8,
    len1: usize,
    dst1: *mut u8,
) (usize, usize) {
    let mut op0 = dst0;
    let mut op1 = dst1;
    let mut bb0: u64 = 0;
    let mut bb1: u64 = 0;
    let mut nb0: u32 = 0;
    let mut nb1: u32 = 0;
    let mut i0 = len0;
    let mut i1 = len1;
    let mut pairs = if len0 < len1 {
        len0
    } else {
        len1
    } >> 2;

    // 0-spill counted 2x interleaved 4-symbol hot loop with parallel pair-merging!
    while pairs > 0 {
        pairs = pairs.wrapping_sub(1);
        i0 = i0.wrapping_sub(4);
        i1 = i1.wrapping_sub(4);
        let s0_4 = read_le_u32(src0 + i0);
        let s1_4 = read_le_u32(src1 + i1);
        let a3 = *(lut + (s0_4 >> 24) as usize);
        let b3 = *(lut + (s1_4 >> 24) as usize);
        let a2 = *(lut + (s0_4 >> 16 & 0xFF) as usize);
        let b2 = *(lut + (s1_4 >> 16 & 0xFF) as usize);
        let a1 = *(lut + (s0_4 >> 8 & 0xFF) as usize);
        let b1 = *(lut + (s1_4 >> 8 & 0xFF) as usize);
        let a0 = *(lut + (s0_4 & 0xFF) as usize);
        let b0 = *(lut + (s1_4 & 0xFF) as usize);

        let ap_hi = (a3 >> 6) as u64 | ((a2 >> 6) as u64).wrapping_shl(a3);
        let bp_hi = (b3 >> 6) as u64 | ((b2 >> 6) as u64).wrapping_shl(b3);
        let ap_lo = (a1 >> 6) as u64 | ((a0 >> 6) as u64).wrapping_shl(a1);
        let bp_lo = (b1 >> 6) as u64 | ((b0 >> 6) as u64).wrapping_shl(b1);
        // `nb <= 11`, so `nb3 + nb2 <= 22 < 64` and `nb3 + nb2 + nb1 + nb0 <= 44 < 64` (zero carry into bit 6!).
        let an_hi = a3.wrapping_add(a2);
        let bn_hi = b3.wrapping_add(b2);
        let an_tot = an_hi.wrapping_add(a1).wrapping_add(a0) & 63;
        let bn_tot = bn_hi.wrapping_add(b1).wrapping_add(b0) & 63;

        let a_all = ap_hi | ap_lo.wrapping_shl(an_hi);
        let b_all = bp_hi | bp_lo.wrapping_shl(bn_hi);
        bb0 |= a_all.wrapping_shl(nb0);
        bb1 |= b_all.wrapping_shl(nb1);
        nb0 = nb0.wrapping_add(an_tot);
        nb1 = nb1.wrapping_add(bn_tot);

        write_le_u64(op0, bb0);
        write_le_u64(op1, bb1);
        let adv0 = (nb0 >> 3) as usize;
        let adv1 = (nb1 >> 3) as usize;
        op0 = op0 + adv0;
        op1 = op1 + adv1;
        bb0 = bb0.wrapping_shr(adv0 as u32 << 3);
        bb1 = bb1.wrapping_shr(adv1 as u32 << 3);
        nb0 &= 7;
        nb1 &= 7;
    }

    // Drain remaining bytes of stream 0 (`0..3` bytes).
    while i0 > 0 {
        i0 = i0.wrapping_sub(1);
        let e = *(lut + (*(src0 + i0)) as usize);
        bb0 |= ((e >> 6) as u64).wrapping_shl(nb0);
        nb0 = nb0.wrapping_add(e & 15);
        while nb0 >= 8 {
            *op0 = bb0 as u8;
            op0 = op0 + 1;
            bb0 >>= 8;
            nb0 = nb0.wrapping_sub(8);
        }
    }
    bb0 |= 1u64.wrapping_shl(nb0);
    nb0 = nb0.wrapping_add(1);
    while nb0 > 0 {
        *op0 = bb0 as u8;
        op0 = op0 + 1;
        bb0 >>= 8;
        nb0 = if nb0 >= 8 {
            nb0.wrapping_sub(8)
        } else {
            0
        };
    }

    // Drain remaining bytes of stream 1 (`0..3` bytes).
    while i1 > 0 {
        i1 = i1.wrapping_sub(1);
        let e = *(lut + (*(src1 + i1)) as usize);
        bb1 |= ((e >> 6) as u64).wrapping_shl(nb1);
        nb1 = nb1.wrapping_add(e & 15);
        while nb1 >= 8 {
            *op1 = bb1 as u8;
            op1 = op1 + 1;
            bb1 >>= 8;
            nb1 = nb1.wrapping_sub(8);
        }
    }
    bb1 |= 1u64.wrapping_shl(nb1);
    nb1 = nb1.wrapping_add(1);
    while nb1 > 0 {
        *op1 = bb1 as u8;
        op1 = op1 + 1;
        bb1 >>= 8;
        nb1 = if nb1 >= 8 {
            nb1.wrapping_sub(8)
        } else {
            0
        };
    }
    return ((op0 - dst0) as usize, (op1 - dst1) as usize);
}

// Encode a 4-stream Huffman literal payload (6-byte jump table + 4 streams) into `dst`.
// Caller guarantees `dst` has `buf_cap` writable bytes; returns total bytes written (`0` if `> max_out`).
@noinline
pub(module) unsafe const fn huff_encode_4x(
    tbl_ref: &HuffEncTable,
    src: *const u8,
    src_len: usize,
    dst: *mut u8,
    max_out: usize,
    buf_cap: usize,
) usize {
    if max_out <= 10 || src_len < 6 {
        return 0;
    }
    let seg = src_len.wrapping_add(3) >> 2;
    let seg4 = src_len.wrapping_sub(seg.wrapping_mul(3));
    let slot = seg.wrapping_add(seg >> 1).wrapping_add(16);
    let lut: *const u32 = &tbl_ref.enc_lut[0];
    let mut op = dst + 6;

    if likely(buf_cap >= 6usize.wrapping_add(slot.wrapping_mul(4))) {
        let s1_dst = op + slot;
        let (sz1, sz2) = huff_encode_2x_pair(lut, src, seg, op, src + seg, seg, s1_dst);
        if sz1 == 0 || sz2 == 0 || sz1 > 65535 || sz2 > 65535 {
            return 0;
        }
        ptr::copy(s1_dst, op + sz1, sz2);
        op = op + sz1.wrapping_add(sz2);
        let s3_dst = op + slot;
        let (sz3, sz4) = huff_encode_2x_pair(
            lut,
            src + seg.wrapping_mul(2),
            seg,
            op,
            src + seg.wrapping_mul(3),
            seg4,
            s3_dst,
        );
        if sz3 == 0 || sz4 == 0 || sz3 > 65535 {
            return 0;
        }
        ptr::copy(s3_dst, op + sz3, sz4);
        let total = 6usize.wrapping_add(sz1).wrapping_add(sz2).wrapping_add(sz3).wrapping_add(sz4);
        if total > max_out {
            return 0;
        }
        write_le_u16(dst, sz1 as u16);
        write_le_u16(dst + 2, sz2 as u16);
        write_le_u16(dst + 4, sz3 as u16);
        return total;
    }

    // Fallback for tight caller buffers (`buf_cap < 4 * slot + 6`).
    let mut rem = max_out.wrapping_sub(6);
    let sz1 = huff_encode_1x(tbl_ref, src, seg, op, rem);
    if sz1 == 0 || sz1 > 65535 {
        return 0;
    }
    op = op + sz1;
    rem = rem.wrapping_sub(sz1);
    let sz2 = huff_encode_1x(tbl_ref, src + seg, seg, op, rem);
    if sz2 == 0 || sz2 > 65535 {
        return 0;
    }
    op = op + sz2;
    rem = rem.wrapping_sub(sz2);
    let sz3 = huff_encode_1x(tbl_ref, src + seg.wrapping_mul(2), seg, op, rem);
    if sz3 == 0 || sz3 > 65535 {
        return 0;
    }
    op = op + sz3;
    rem = rem.wrapping_sub(sz3);
    let sz4 = huff_encode_1x(tbl_ref, src + seg.wrapping_mul(3), seg4, op, rem);
    if sz4 == 0 {
        return 0;
    }
    write_le_u16(dst, sz1 as u16);
    write_le_u16(dst + 2, sz2 as u16);
    write_le_u16(dst + 4, sz3 as u16);
    return 6usize.wrapping_add(sz1).wrapping_add(sz2).wrapping_add(sz3).wrapping_add(sz4);
}
