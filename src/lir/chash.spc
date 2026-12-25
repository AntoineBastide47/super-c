// Content hashes of the LIR: a symbol, a body or a data definition by the spellings of what it names, so
// a hash means the same in any build. The keys of the native objects (`driver::emit::nat_piece_key`) and of
// the optimizer's results (`lir::ocache`) hash with them.
import lir::ir as *;
import std::spec::seq as *;

// A 64-bit finalizer (SplitMix64's).
pub(package) const fn splitmix(x: u64) u64 {
    let mut z = x.wrapping_add(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

/// A 128-bit content hash in two independent lanes: a collision would link stale code.
pub(package) struct Hash128 {
    pub(package) a: u64,
    pub(package) b: u64,
}

// The state `Hash128::w(v)` leaves from `h`.
spec fn mixed(h: Hash128, v: u64) Hash128 {
    let x = (h.a ^ v).wrapping_mul(0x9E3779B97F4A7C15u64);
    return Hash128 { a: x ^ x >> 29, b: (h.b.rotate_left(23) ^ v).wrapping_mul(0xFF51AFD7ED558CCDu64).wrapping_add(v) };
}

// The state the bytes `b[i..]` leave from `h`: 8 bytes a word, then the rest, maybe none, as one last word.
spec fn hashed(h: Hash128, b: Seq<u8>, i: int) Hash128
    requires 0 <= i && i <= b.len()
    decreases b.len() - i
{
    return if i + 8 <= b.len() {
        hashed(mixed(h, le_word(b, i, 8)), b, i + 8)
    } else {
        mixed(h, le_word(b, i, b.len() - i))
    };
}

extend Hash128 {
    pub(package) const fn w(self: &mut Self, v: u64)
        ensures *self == mixed(old(*self), v)
    {
        let x = (self.a ^ v).wrapping_mul(0x9E3779B97F4A7C15u64);
        self.a = x ^ x >> 29;
        self.b = (self.b.rotate_left(23) ^ v).wrapping_mul(0xFF51AFD7ED558CCDu64).wrapping_add(v);
    }

    // `n` bytes at `p`, after their count (`Hasher::write`).
    pub(package) const fn bytes(self: &mut Self, p: *const u8, n: usize) {
        self.write(unsafe Slice::<u8> { ptr: p, len: n });
    }

    pub(package) const fn s(self: &mut Self, t: str) {
        self.bytes(t.ptr(), t.len());
    }

    // `n` 32-bit words at `p`, after their count.
    pub(package) const fn u32s(self: &mut Self, p: *const u32, n: usize) {
        let mut h = *self;
        h.w(n as u64);
        let mut i: usize = 0;
        while i + 1 < n {
            h.w((unsafe p[i]) as u64 | (unsafe p[i + 1]) as u64 << 32);
            i += 2;
        }
        if i < n {
            h.w(unsafe p[i]);
        }
        *self = h;
    }

    pub(package) const fn u64s(self: &mut Self, v: &Vector<u64>) {
        let n = v.len();
        let mut h = *self;
        h.w(n as u64);
        let sl = v.as_slice();
        for k in 0..n {
            h.w(sl[k]);
        }
        *self = h;
    }

    pub(package) const fn key(self: &Self) u128 {
        return splitmix(self.a) as u128 << 64 | splitmix(self.b ^ self.a.rotate_left(32));
    }
}

// The derived hashes of the records hashed whole (`Cpu`).
extend Hash128 as Hasher {
    spec fn after(self: &Hash128, bytes: Seq<u8>) Hash128 {
        return hashed(mixed(*self, bytes.len() as u64), bytes, 0);
    }

    // The bytes after their count.
    fn write(self: &mut Self, bytes: []u8) {
        let n = bytes.len;
        self.w(n as u64);
        ghost let a1 = self.a;
        ghost let b1 = self.b;
        let mut i: usize = 0;
        while i + 8 <= n
            invariant i <= n && n == bytes.len() && hashed(*self, bytes.view(), i as int) == hashed(
                Hash128 { a: a1, b: b1 },
                bytes.view(),
                0,
            )
        {
            let mut v: u64 = 0;
            for k in 0..8usize
                invariant v == le_word(bytes.view(), i as int, k as int)
            {
                v = v | (unsafe bytes.ptr[i + k]) as u64 << (8 * k) as u64;
            }
            self.w(v);
            i += 8;
        }
        let mut v: u64 = 0;
        for k in i..n
            invariant v == le_word(bytes.view(), i as int, (k - i) as int)
        {
            v = v | (unsafe bytes.ptr[k]) as u64 << (8 * (k - i)) as u64;
        }
        self.w(v);
    }

    fn finish(self: &Self) u64 {
        return (self.key() >> 64) as u64;
    }
}

// The hashes below take every field of these records: a field added to one is added there. A body's size
// is a 64-bit host's (its tables hold pointers).
static_assert(sizeof(Sym) == 64, "sym_hash hashes every field of a symbol");
static_assert(sizeof(usize) != 8 || sizeof(Body) == 544, "body_hash hashes every field of a body");
static_assert(sizeof(DataDef) == 24, "data_hash hashes every field of a data definition");
static_assert(sizeof(Reloc) == 16, "data_hash hashes every field of a relocation");
static_assert(sizeof(Slot) == 8, "body_hash hashes every field of a slot");
static_assert(sizeof(Loc) == 12, "body_hash hashes every field of a location");
static_assert(sizeof(Scope) == 12, "body_hash hashes every field of a scope");
static_assert(sizeof(Inst) == 16, "body_hash hashes an instruction as four words");
static_assert(sizeof(Block) == 16, "body_hash hashes a block as four words");

// Symbol `s` of `pk` as a reference shows it to the code generators: its spelling, kind, linkage, C-library
// mark, a function's kept mark where it decides the call's convention (not an extern binding's: `win64`) and
// section; whether the program defines it (`Package::defines`, the same in a build that replays its unit):
// for a function only where its spelling may name a C function (`intrin`, an `__sc_x_` alias: a C-library
// or kept one), for data always.
pub(package) const fn sym_ref(h: &mut Hash128, pk: &Package, s: u32) {
    let y = pk.syms[s as usize];
    let nm = pk.spell(y.name);
    h.s(nm);
    let undef = !pk.defines(s);
    let named = y.kind != SK_FUNC || y.ext || y.used || nm.starts_with("__sc_x_");
    let kept = y.used && !y.ext && y.kind == SK_FUNC;
    let cold_abi = y.cold || y.rare_callee || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to");
    let pm = cold_abi && !y.no_pm && !y.ext && !y.used && y.sect == NONE && !undef && y.kind == SK_FUNC;
    h.w(
        y.kind as u64 | y.linkage as u64 << 8 | y.ext as u64 << 16 | kept as u64 << 17 | (named && undef) as u64 << 18 | pm as u64 << 19 | y.temp as u64 << 20,
    );
    if y.sect == NONE {
        h.w(0xFFFFFFFFFFFFFFFFu64);
    } else {
        h.s(pk.spell(y.sect));
    }
}

// Symbol `s` of `pk` whole, as the object that defines it or copies it reads it: its spelling and every
// fact, its section by spelling and its parameters' byte ranges (`Sym.span`); its definition and
// signature only as present or not.
pub(package) const fn sym_hash(h: &mut Hash128, pk: &Package, s: u32) {
    let y = pk.syms[s as usize];
    h.s(pk.spell(y.name));
    h.w(
        y.kind as u64 | y.linkage as u64 << 8 | y.fx as u64 << 16 | y.alloc as u64 << 24 | y.used as u64 << 32 | y.noinline as u64 << 33 | y.always as u64 << 34 | y.cold as u64 << 35 | y.sec as u64 << 36 | y.own as u64 << 37 | y.internal as u64 << 38 | y.ext as u64 << 39 | (y.unit != NONE) as u64 << 40 | (y.def != NONE) as u64 << 41 | (y.sig != NONE) as u64 << 42 | y.pkg_internal as u64 << 43 | y.rare_callee as u64 << 44 | y.hot as u64 << 45 | y.no_retain as u64 << 46 | y.temp as u64 << 47 | y.inline_hint as u64 << 48 | y.no_pm as u64 << 49,
    );
    h.w(y.esc);
    h.w(y.wargs);
    if y.sect == NONE {
        h.w(0xFFFFFFFFFFFFFFFFu64);
    } else {
        h.s(pk.spell(y.sect));
    }
    if y.span == NONE {
        h.w(0xFFFFFFFFFFFFFFFFu64);
    } else {
        let n = pk.spans[y.span as usize] as usize;
        for k in 0..n + 1 {
            h.w(pk.spans[y.span as usize + k]);
        }
    }
    if let Some(es) = pk.ext_summary(s) {
        h.w(1u64);
        h.w(es.fx as u64 | es.ret_flags as u64 << 8 | es.ret_rel as u64 << 24);
        h.w(es.wargs);
        h.w(es.esc);
        h.w(es.ret_lo as u64);
        h.w(es.ret_hi as u64);
        h.w(es.rel0);
        h.w(es.rel1);
    }
}

// Body `b` of `pk`, every table, with the symbols it names (into `refs` too: `sym_ref`, or only their
// spellings without `facts`), its messages and, with `lines`, its line rows (their files by spelling).
// Without `lines` only the rows' count: the code generators read a row's values only for debug
// information, and no pass compares them (`Loc` has no equality), so a line move changes no code.
pub(package) fn body_hash(h: &mut Hash128, pk: &Package, b: &Body, facts: bool, lines: bool, refs: &mut Vector<u32>) {
    h.u32s(b.insts.as_ptr() as *const u32, 4 * b.insts.len());
    h.u32s(b.locs.as_ptr(), b.locs.len());
    h.u32s(b.blocks.as_ptr() as *const u32, 4 * b.blocks.len());
    h.bytes(b.params.as_ptr(), b.params.len());
    h.u32s(b.pool.as_ptr(), b.pool.len());
    h.u64s(&b.words);
    h.w(b.slots.len() as u64);
    for k in 0..b.slots.len() {
        h.w(b.slots[k].size as u64 | b.slots[k].align_log2 as u64 << 32 | b.slots[k].owned_mask as u64 << 40);
    }
    h.w(b.syms.len() as u64);
    for k in 0..b.syms.len() {
        if facts {
            sym_ref(h, pk, b.syms[k]);
        } else {
            h.s(pk.spell(pk.syms[b.syms[k] as usize].name));
        }
        refs.push(b.syms[k]);
    }
    h.w(b.msgs.len() as u64);
    for k in 0..b.msgs.len() {
        h.s(pk.spell(pk.msgs[b.msgs[k] as usize]));
    }
    // Entry 0 is "no location": no line row names it (`place::row`), and its file is any.
    h.w(b.lines.len() as u64);
    let rows = if lines {
        b.lines.len()
    } else {
        0
    };
    for k in 1..rows {
        let l = b.lines[k];
        if l.file as usize < pk.files.len() {
            h.s(pk.spell(pk.files[l.file as usize]));
        } else {
            h.w(l.file);
        }
        h.w(l.line as u64 | l.col as u64 << 32);
    }
    h.u32s(b.inl.as_ptr(), b.inl.len());
    h.w(b.sig);
    h.u32s(b.refs.as_ptr(), b.refs.len());
    h.u64s(&b.owned);
    h.w(b.bools);
    h.w(b.sec_params);
    h.u64s(&b.ranges);
    h.u64s(&b.rels);
    h.u64s(&b.field_ranges);
    h.u64s(&b.field_rels);
    h.u64s(&b.counts);
    h.w(
        b.fmath as u64 | b.ct as u64 << 8 | b.naked as u64 << 9 | b.tail_call as u64 << 10 | b.pflags as u64 << 16 | b.seed_ret_flags as u64 << 24,
    );
    h.w(b.seed_ret_rel);
    h.w(b.seed_ret_lo as u64);
    h.w(b.seed_ret_hi as u64);
    h.w(b.scopes.len() as u64);
    for k in 0..b.scopes.len() {
        let c = b.scopes[k];
        h.w(c.site as u64 | c.group as u64 << 32);
        h.w(c.root);
    }
    b.cpu.hash_into(h);
}

// Data definition `d` of `pk`: its facts, bytes and relocations (their targets into `refs` too).
pub(package) fn data_hash(h: &mut Hash128, pk: &Package, d: u32, refs: &mut Vector<u32>) {
    let dd = pk.data[d as usize];
    h.w(dd.size as u64 | dd.align_log2 as u64 << 32 | dd.readonly as u64 << 40);
    h.bytes(unsafe (pk.bytes.as_ptr() + dd.bytes as usize), dd.nbytes as usize);
    h.w(dd.nrelocs);
    for r in dd.relocs..dd.relocs + dd.nrelocs {
        let x = pk.relocs[r as usize];
        h.w(x.offset);
        h.w(x.addend as u64);
        sym_ref(h, pk, x.sym);
        refs.push(x.sym);
    }
}
