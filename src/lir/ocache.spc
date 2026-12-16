// The optimizer's results per body, kept between builds (`lir::opt::Run::job`). A job reads its body and
// the facts the run holds of it (its key), the symbols its body names and those of the copies it inlines
// with the read-only data their relocations reach (each one whole: `sym_hash`), the callees the inliner
// looks at, by level and unit against the body's (`Run::call_read`), and the other jobs' results, which it
// reaches only through `Reads` (`Run::result_read`). An entry holds the key, the ids of what the job read
// into the pack's shared string pool (`index`) and the digest of it, and the result: the form callers
// inline, the final form when it differs and the inliner facts. A build takes the entry of a key when what
// its ids name now has the entry's digest: the passes would read the same and make the same result
// (`SC_OPT_CACHE_VERIFY=1` checks it). The directory holds the entries of the bodies of the last
// optimizing build, its replayed units' held bodies included (`keep_key`): `pack`, and `index`, which
// places them by key and holds the shared string pool.
// The LIR records' `Persist` conformances, which the held records (`lir::hold`) use too, are here.
import lir::ir as *;
import lir::chash as ch;
import utils::persist as *;
import utils::names as nm;
import link::util as lku;
import std::platform::fs;
import std::platform::process;
import std::platform::clock as pclock;
import std::platform::vm;
import string as cstring;
import sc_runtime;

extend Inst as PlainPersist {}
extend Block as PlainPersist {}
extend Loc as PlainPersist {}

// A slot has padding after its alignment: field by field.
extend Slot as Persist {}

extend Cpu as Persist {}

extend Scope as PlainPersist {}
extend BodySum as Persist {}

// Compact unaligned plain vector wire format (`u32` count, no alignment padding).
fn save_pvec<T: PlainPersist>(v: &Vector<T>, w: &mut Writer) {
    let n = v.len() as u32;
    n.save(w);
    if n != 0 {
        w.bytes(v.as_ptr() as *const u8, n as usize * sizeof(T));
    }
}

fn load_pvec<T: PlainPersist>(v: &mut Vector<T>, r: &mut Reader) {
    let n = load_new::<u32>(r) as usize;
    if n == 0 {
        *v = Vector::<T>::new();
        return;
    }
    if sizeof(T) != 0 && n > r.left() / sizeof(T) {
        r.ok = false;
        return;
    }
    let p = r.view(n * sizeof(T));
    if p == null {
        return;
    }
    *v = Vector::<T>::with_capacity(n);
    for i in 0..n {
        let mut e = unsafe zeroed::<T>();
        unsafe cstring::memcpy(((&mut e) as *mut T) as *mut u8, p + i * sizeof(T), sizeof(T));
        v.push(e);
    }
}

// Presence bits for `Body::save` / `Body::load`: omitted vectors/defaults take zero bytes on disk.
const BM_INSTS: u32 = 1 << 0;
const BM_LOCS: u32 = 1 << 1;
const BM_BLOCKS: u32 = 1 << 2;
const BM_PARAMS: u32 = 1 << 3;
const BM_POOL: u32 = 1 << 4;
const BM_WORDS: u32 = 1 << 5;
const BM_SLOTS: u32 = 1 << 6;
const BM_SYMS: u32 = 1 << 7;
const BM_MSGS: u32 = 1 << 8;
const BM_LINES_ONE: u32 = 1 << 9;
const BM_LINES_ALL: u32 = 1 << 10;
const BM_INL: u32 = 1 << 11;
const BM_SIG: u32 = 1 << 12;
const BM_REFS: u32 = 1 << 13;
const BM_OWNED: u32 = 1 << 14;
const BM_BOOLS: u32 = 1 << 15;
const BM_RANGES: u32 = 1 << 16;
const BM_RELS: u32 = 1 << 17;
const BM_FIELD_RANGES: u32 = 1 << 18;
const BM_FIELD_RELS: u32 = 1 << 19;
const BM_COUNTS: u32 = 1 << 20;
const BM_FMATH: u32 = 1 << 21;
const BM_SCOPES: u32 = 1 << 22;
const BM_CT: u32 = 1 << 23;
const BM_CPU_NONE: u32 = 1 << 24;
const BM_CPU_FULL: u32 = 1 << 25;
const BM_NAKED: u32 = 1 << 26;
const BM_PFLAGS: u32 = 1 << 27;
const BM_SEED_RET: u32 = 1 << 28;
const BM_TAIL_CALL: u32 = 1 << 29;

const fn locs_nonzero(locs: &Vector<u32>) bool {
    for i in 0..locs.len() {
        if locs[i] != 0 {
            return true;
        }
    }
    return false;
}

const fn cpu_plain_zero(c: &Cpu) bool {
    return !c.own && c.vector == 0 && c.vec_bits == 0 && c.vec_perm3 == 0 && c.vec_mulw == 0 && c.vec_dot == 0 && c.flags() == 0;
}

extend Body as Persist {
    fn save(self: &Body, w: &mut Writer) {
        let mut m: u32 = 0;
        if self.insts.len() != 0 {
            m |= BM_INSTS;
        }
        if locs_nonzero(&self.locs) || self.locs.len() != self.insts.len() {
            m |= BM_LOCS;
        }
        if self.blocks.len() != 0 {
            m |= BM_BLOCKS;
        }
        if self.params.len() != 0 {
            m |= BM_PARAMS;
        }
        if self.pool.len() != 0 {
            m |= BM_POOL;
        }
        if self.words.len() != 0 {
            m |= BM_WORDS;
        }
        if self.slots.len() != 0 {
            m |= BM_SLOTS;
        }
        if self.syms.len() != 0 {
            m |= BM_SYMS;
        }
        if self.msgs.len() != 0 {
            m |= BM_MSGS;
        }
        if self.lines.len() == 1 && self.lines[0].file == 0 && self.lines[0].line == 0 && self.lines[0].col == 0 {
            m |= BM_LINES_ONE;
        } else if self.lines.len() != 0 {
            m |= BM_LINES_ALL;
        }
        if self.inl.len() != 0 {
            m |= BM_INL;
        }
        if self.sig != NONE {
            m |= BM_SIG;
        }
        if self.refs.len() != 0 {
            m |= BM_REFS;
        }
        if self.owned.len() != 0 {
            m |= BM_OWNED;
        }
        if self.bools != 0 {
            m |= BM_BOOLS;
        }
        if self.ranges.len() != 0 {
            m |= BM_RANGES;
        }
        if self.rels.len() != 0 {
            m |= BM_RELS;
        }
        if self.field_ranges.len() != 0 {
            m |= BM_FIELD_RANGES;
        }
        if self.field_rels.len() != 0 {
            m |= BM_FIELD_RELS;
        }
        if self.counts.len() != 0 {
            m |= BM_COUNTS;
        }
        if self.fmath != 0 {
            m |= BM_FMATH;
        }
        if self.scopes.len() != 0 {
            m |= BM_SCOPES;
        }
        if self.ct {
            m |= BM_CT;
        }
        if cpu_plain_zero(&self.cpu) {
            if self.cpu.half == HALF_NONE {
                m |= BM_CPU_NONE;
            } else if self.cpu.half != 0 {
                m |= BM_CPU_FULL;
            }
        } else {
            m |= BM_CPU_FULL;
        }
        if self.naked {
            m |= BM_NAKED;
        }
        if self.tail_call {
            m |= BM_TAIL_CALL;
        }
        if self.pflags != 0 {
            m |= BM_PFLAGS;
        }
        if self.seed_ret_flags != 0 || self.seed_ret_rel != 0 || self.seed_ret_lo != 0 || self.seed_ret_hi != 0 {
            m |= BM_SEED_RET;
        }
        m.save(w);
        if (m & BM_INSTS) != 0 {
            save_pvec(&self.insts, w);
        }
        if (m & BM_LOCS) != 0 {
            save_pvec(&self.locs, w);
        }
        if (m & BM_BLOCKS) != 0 {
            save_pvec(&self.blocks, w);
        }
        if (m & BM_PARAMS) != 0 {
            save_pvec(&self.params, w);
        }
        if (m & BM_POOL) != 0 {
            save_pvec(&self.pool, w);
        }
        if (m & BM_WORDS) != 0 {
            save_pvec(&self.words, w);
        }
        if (m & BM_SLOTS) != 0 {
            let ns = self.slots.len() as u32;
            ns.save(w);
            for i in 0..self.slots.len() {
                self.slots.at(i).save(w);
            }
        }
        if (m & BM_SYMS) != 0 {
            save_pvec(&self.syms, w);
        }
        if (m & BM_MSGS) != 0 {
            save_pvec(&self.msgs, w);
        }
        if (m & BM_LINES_ALL) != 0 {
            save_pvec(&self.lines, w);
        }
        if (m & BM_INL) != 0 {
            save_pvec(&self.inl, w);
        }
        if (m & BM_SIG) != 0 {
            self.sig.save(w);
        }
        if (m & BM_REFS) != 0 {
            save_pvec(&self.refs, w);
        }
        if (m & BM_OWNED) != 0 {
            save_pvec(&self.owned, w);
        }
        if (m & BM_BOOLS) != 0 {
            self.bools.save(w);
        }
        if (m & BM_RANGES) != 0 {
            save_pvec(&self.ranges, w);
        }
        if (m & BM_RELS) != 0 {
            save_pvec(&self.rels, w);
        }
        if (m & BM_FIELD_RANGES) != 0 {
            save_pvec(&self.field_ranges, w);
        }
        if (m & BM_FIELD_RELS) != 0 {
            save_pvec(&self.field_rels, w);
        }
        if (m & BM_COUNTS) != 0 {
            save_pvec(&self.counts, w);
        }
        if (m & BM_FMATH) != 0 {
            self.fmath.save(w);
        }
        if (m & BM_SCOPES) != 0 {
            save_pvec(&self.scopes, w);
        }
        if (m & BM_CPU_FULL) != 0 {
            self.cpu.save(w);
        }
        if (m & BM_PFLAGS) != 0 {
            self.pflags.save(w);
        }
        if (m & BM_SEED_RET) != 0 {
            self.seed_ret_flags.save(w);
            self.seed_ret_rel.save(w);
            self.seed_ret_lo.save(w);
            self.seed_ret_hi.save(w);
        }
    }

    fn load(self: &mut Body, r: &mut Reader) {
        let m = load_new::<u32>(r);
        if (m & BM_INSTS) != 0 {
            load_pvec(&mut self.insts, r);
        }
        if (m & BM_LOCS) != 0 {
            load_pvec(&mut self.locs, r);
        } else if self.insts.len() != 0 {
            self.locs = Vector::<u32>::new();
            self.locs.resize_default(self.insts.len());
        }
        if (m & BM_BLOCKS) != 0 {
            load_pvec(&mut self.blocks, r);
        }
        if (m & BM_PARAMS) != 0 {
            load_pvec(&mut self.params, r);
        }
        if (m & BM_POOL) != 0 {
            load_pvec(&mut self.pool, r);
        }
        if (m & BM_WORDS) != 0 {
            load_pvec(&mut self.words, r);
        }
        if (m & BM_SLOTS) != 0 {
            let ns = load_new::<u32>(r) as usize;
            if ns > r.left() / 7 {
                r.ok = false;
                return;
            }
            self.slots = Vector::<Slot>::with_capacity(ns);
            for _ in 0..ns {
                self.slots.push(load_new::<Slot>(r));
            }
        }
        if (m & BM_SYMS) != 0 {
            load_pvec(&mut self.syms, r);
        }
        if (m & BM_MSGS) != 0 {
            load_pvec(&mut self.msgs, r);
        }
        if (m & BM_LINES_ONE) != 0 {
            self.lines = Vector::<Loc>::with_capacity(1);
            self.lines.push(Loc { file: 0, line: 0, col: 0 });
        } else if (m & BM_LINES_ALL) != 0 {
            load_pvec(&mut self.lines, r);
        }
        if (m & BM_INL) != 0 {
            load_pvec(&mut self.inl, r);
        }
        if (m & BM_SIG) != 0 {
            self.sig = load_new::<u32>(r);
        } else {
            self.sig = NONE;
        }
        if (m & BM_REFS) != 0 {
            load_pvec(&mut self.refs, r);
        }
        if (m & BM_OWNED) != 0 {
            load_pvec(&mut self.owned, r);
        }
        if (m & BM_BOOLS) != 0 {
            self.bools = load_new::<u64>(r);
        }
        if (m & BM_RANGES) != 0 {
            load_pvec(&mut self.ranges, r);
        }
        if (m & BM_RELS) != 0 {
            load_pvec(&mut self.rels, r);
        }
        if (m & BM_FIELD_RANGES) != 0 {
            load_pvec(&mut self.field_ranges, r);
        }
        if (m & BM_FIELD_RELS) != 0 {
            load_pvec(&mut self.field_rels, r);
        }
        if (m & BM_COUNTS) != 0 {
            load_pvec(&mut self.counts, r);
        }
        if (m & BM_FMATH) != 0 {
            self.fmath = load_new::<u8>(r);
        }
        if (m & BM_SCOPES) != 0 {
            load_pvec(&mut self.scopes, r);
        }
        self.ct = (m & BM_CT) != 0;
        if (m & BM_CPU_FULL) != 0 {
            self.cpu.load(r);
        } else if (m & BM_CPU_NONE) != 0 {
            self.cpu = Cpu::none();
        }
        self.naked = (m & BM_NAKED) != 0;
        self.tail_call = (m & BM_TAIL_CALL) != 0;
        if (m & BM_PFLAGS) != 0 {
            self.pflags = load_new::<u8>(r);
        }
        if (m & BM_SEED_RET) != 0 {
            self.seed_ret_flags = load_new::<u16>(r);
            self.seed_ret_rel = load_new::<u32>(r);
            self.seed_ret_lo = load_new::<i64>(r);
            self.seed_ret_hi = load_new::<i64>(r);
        }
    }
}

const MAGIC: u64 = 0x31454843414F4353u64; // "SCOACHE1"
const VER: u64 = 11;

/// An entry (see the module comment): the symbols read (`syms`), the calls looked at (`calls`), the
/// functions whose results the job read (`reads`), and the bodies' symbols, messages and line files all
/// index the pack's shared string pool stored in `index`.
pub(package) struct Ent {
    pub(package) ka: u64,
    pub(package) kb: u64,
    pub(package) da: u64,
    pub(package) db: u64,
    pub(package) oa: u64,
    pub(package) ob: u64,
    pub(package) ok: u8,
    pub(package) sum: BodySum,
    pub(package) syms: Vector<u32>,
    pub(package) calls: Vector<u32>,
    pub(package) reads: Vector<u32>,
    pub(package) main: Body,
    pub(package) fin: Vector<Body>,
}

extend Ent as Persist {
    fn save(self: &Ent, w: &mut Writer) {
        self.ka.save(w);
        self.kb.save(w);
        self.da.save(w);
        self.db.save(w);
        self.oa.save(w);
        self.ob.save(w);
        self.ok.save(w);
        self.sum.save(w);
        save_pvec(&self.syms, w);
        save_pvec(&self.calls, w);
        save_pvec(&self.reads, w);
        self.main.save(w);
        let hf = (self.fin.len() != 0) as u8;
        hf.save(w);
        if hf != 0 {
            self.fin.at(0).save(w);
        }
    }

    fn load(self: &mut Ent, r: &mut Reader) {
        self.ka = load_new::<u64>(r);
        self.kb = load_new::<u64>(r);
        self.da = load_new::<u64>(r);
        self.db = load_new::<u64>(r);
        self.oa = load_new::<u64>(r);
        self.ob = load_new::<u64>(r);
        self.ok = load_new::<u8>(r);
        self.sum.load(r);
        load_pvec(&mut self.syms, r);
        load_pvec(&mut self.calls, r);
        load_pvec(&mut self.reads, r);
        self.main.load(r);
        let hf = load_new::<u8>(r);
        if hf == 1 {
            self.fin = Vector::<Body>::with_capacity(1);
            self.fin.push(load_new::<Body>(r));
        } else if hf != 0 {
            r.ok = false;
        }
    }
}

/// What a job reads of the other jobs' results (`Run::job`): their bodies and inliner facts, only through
/// `body` and `facts`, which note each body read (`read`), so the job's entry holds every result it read; the
/// package symbol of each call whose callee the inliner looked at (`call`) and each body it copied
/// (`copied`). The fields are this file's: no other code reaches the bodies past these.
pub(package) struct Reads {
    base: *const Body,
    ok: *const u8,
    sums: *const BodySum,
    on: bool,
    read: UnsafeCell<Vector<u32>>,
    calls: UnsafeCell<Vector<u32>>,
    took: UnsafeCell<Vector<u32>>,
}

extend Reads {
    /// The reads of the results at `base` (bodies), `ok` (inliner facts) and `sums` (post-opt summaries), per body.
    pub(package) fn new(base: *const Body, ok: *const u8, sums: *const BodySum, on: bool) Reads {
        return Reads {
            base: base,
            ok: ok,
            sums: sums,
            on: on,
            read: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
            calls: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
            took: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
        };
    }

    /// Body `c`'s post-optimization summary (`BodySum`).
    pub(package) fn summary(self: &Self, c: u32) BodySum {
        if self.on {
            unsafe (*self.read.get()).push(c);
        }
        return unsafe *(self.sums + c as usize);
    }

    /// Body `c`'s result: the form callers inline.
    pub(package) fn body(self: &Self, c: u32) &Body {
        if self.on {
            unsafe (*self.read.get()).push(c);
        }
        return unsafe &*(self.base + c as usize);
    }

    /// Body `c`'s inliner facts (`il::facts`).
    pub(package) fn facts(self: &Self, c: u32) u8 {
        if self.on {
            unsafe (*self.read.get()).push(c);
        }
        return unsafe *(self.ok + c as usize);
    }

    /// The inliner looked at the callee of a call of package symbol `s`.
    pub(package) fn call(self: &Self, s: u32) {
        if self.on {
            unsafe (*self.calls.get()).push(s);
        }
    }

    /// The inliner copied body `c`.
    pub(package) fn copied(self: &Self, c: u32) {
        if self.on {
            unsafe (*self.took.get()).push(c);
        }
    }

    pub(package) const fn read(self: &Self) &Vector<u32> {
        return self.read.get_ref();
    }

    pub(package) const fn calls(self: &Self) &Vector<u32> {
        return self.calls.get_ref();
    }

    pub(package) const fn took(self: &Self) &Vector<u32> {
        return self.took.get_ref();
    }
}

/// The cache of a run, in directory `dir`: the entries in file `pack`, which file `index` places by key
/// (`at`: the earlier build's) and accompanies with the pack's shared string pool (`strs`). A job reads
/// only its own entry; a new one takes the next place at the end of the pack at once (`next`) and waits in
/// its buffer until `FLUSH` bytes go to the file with one write (`out`), so few entries wait in memory and
/// the jobs do not wait for each other's writes; an entry a job takes stays where it is: a build writes its
/// new entries and the index, and the pack compacts once dead bytes exceed 25% of live bytes plus 4 MiB
/// (`commit`). Per body, the hash of its result as its callers read it (`out`) and the place of the entry
/// it keeps (`place`), each written by the body's job alone. The build holds its tree's lock
/// (`bsys::tree_lock`), so it writes the files alone.
pub(package) struct Cache {
    pub(package) on: bool,
    pub(package) cfg: u128,
    dir: String,
    sh: Vector<u128>, // per symbol, `sym_hash`
    out: UnsafeCell<Vector<u128>>,
    at: Map<u64, Place>, // an entry's key's first lane -> its place in the pack
    strs: nm::Names, // shared string pool stored in `index`
    pk_to_pool: Vector<u32>, // `pk.names` id -> `strs` id
    pool_to_sym: Vector<u32>, // `strs` id -> `pk.syms` id (NONE: absent)
    pool_to_msg: Vector<u32>, // `strs` id -> `pk.msgs` id (NONE: absent)
    pool_to_file: Vector<u32>, // `strs` id -> `pk.files` id (NONE: absent)
    nonce: u64, // the pack's, which its index holds
    old: UnsafeCell<Option<fs::File>>,
    next: UnsafeCell<Pack>,
    file: UnsafeCell<Out>,
    oldl: UnsafeCell<i32>,
    nextl: UnsafeCell<i32>,
    outl: UnsafeCell<i32>,
    place: UnsafeCell<Vector<Place>>,
}

// The bytes the pack's buffer holds before they go to the file (`Cache::append`).
const FLUSH: usize = 1 << 20;
// Minimum dead slack before compacting `pack` so small edits do not rewrite the pack on every build.
const COMPACT_FLOOR: u64 = 4 << 20;

/// An entry's place in the pack: its key, offset and length (0: none).
@derive(Copy)
pub(package) struct Place {
    ka: u64,
    kb: u64,
    off: u64,
    len: u64,
}

// The end of the pack a build appends to: its length with the buffered entries, and the entries not
// written yet.
struct Pack {
    len: u64,
    buf: Vector<u8>,
    spare: Vector<u8>,
}

// The pack's file (None when it does not open) and whether a write failed.
struct Out {
    f: Option<fs::File>,
    failed: bool,
}

// A pack's and an index's header: the magic, the version, the settings and the nonce that pairs them.
const HEAD: usize = 40;

// Save `strs` (count, total bytes, offsets, raw bytes) into `w`.
fn save_strings(strs: &nm::Names, w: &mut Writer) {
    let n = strs.count() as u32;
    let raw = strs.raw_bytes();
    let nb = raw.len() as u32;
    n.save(w);
    nb.save(w);
    let offs = strs.raw_offsets();
    w.bytes(offs.as_ptr() as *const u8, (n as usize + 1) * 4);
    if nb != 0 {
        w.bytes(raw.ptr(), nb as usize);
    }
}

// Load raw string pool (`offsets`, `bytes`) from `r`; false when truncated or malformed.
fn load_raw_strings(r: &mut Reader, offsets: &mut Vector<u32>, bytes: &mut String) bool {
    let n = load_new::<u32>(r) as usize;
    let nb = load_new::<u32>(r) as usize;
    if !r.ok || n + 1 > r.left() / 4 {
        return false;
    }
    let op = r.view((n + 1) * 4);
    if op == null {
        return false;
    }
    *offsets = Vector::<u32>::with_capacity(n + 1);
    let mut prev: u32 = 0;
    for i in 0..n + 1 {
        let mut v: u32 = 0;
        unsafe cstring::memcpy(((&mut v) as *mut u32) as *mut u8, op + i * 4, 4);
        if i == 0 && v != 0 || v < prev || v as usize > nb {
            return false;
        }
        prev = v;
        offsets.push(v);
    }
    if prev as usize != nb || nb > r.left() {
        return false;
    }
    let bp = r.view(nb);
    if bp == null && nb != 0 {
        return false;
    }
    *bytes = if nb != 0 {
        String::from_str(unsafe str::from_raw(bp, nb))
    } else {
        String::new()
    };
    return r.ok;
}

/// Read-only view of an earlier build's `.opt_cache` (`nat_trust` / `lir::hold::read`): fetches
/// inlinable `main` bodies stored in `pack` so `.tu_cache` does not duplicate them.
pub(package) struct View {
    at: Map<u64, Place>,
    offsets: Vector<u32>,
    bytes: String,
    pack_map: Option<vm::Mapping>,
    file: UnsafeCell<Option<fs::File>>,
    lock: UnsafeCell<i32>,
}

extend View {
    /// Open `.opt_cache` in directory `dir` for read-only lookups; None when missing, stale, or corrupt.
    pub(package) fn open_read(dir: str) Option<View> {
        let raw = switch lku::read(format("{}/index", dir).as_str()) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        let mut r = Reader::new(raw.as_ptr(), raw.len());
        if r.u64() != MAGIC || r.u64() != VER {
            return None;
        }
        let cfg_hi = r.u64();
        let cfg_lo = r.u64();
        let nonce = r.u64();
        let count = r.u64() as usize;
        if !r.ok || count > r.left() / 32 {
            return None;
        }
        let mut at = Map::<u64, Place>::new();
        for _ in 0..count {
            let pl = Place { ka: r.u64(), kb: r.u64(), off: r.u64(), len: r.u64() };
            if !at.contains_key(&pl.ka) {
                at.insert(pl.ka, pl);
            }
        }
        let mut offsets = Vector::<u32>::new();
        let mut bytes = String::new();
        if !load_raw_strings(&mut r, &mut offsets, &mut bytes) || r.left() != 0 {
            return None;
        }
        let pack_path = format("{}/pack", dir);
        let mut pack_map: Option<vm::Mapping> = None;
        let mut pack_file: Option<fs::File> = None;
        switch vm::map_file_readonly(&pack_path) {
            Ok(mut m) => {
                if m.len() < HEAD {
                    return None;
                }
                let _ = m.advise_all(vm::Advice::Random);
                let mut hr = Reader::new(m.as_ptr(), HEAD);
                if hr.u64() != MAGIC || hr.u64() != VER || hr.u64() != cfg_hi || hr.u64() != cfg_lo || hr.u64() != nonce {
                    return None;
                }
                pack_map = Some(m);
            },
            Err(_) => {
                let mut f = switch fs::open(&pack_path, fs::OpenOptions { read: true }) {
                    Ok(x) => x,
                    Err(_) => {
                        return None;
                    },
                };
                let mut hb = Vector::<u8>::new();
                hb.resize_default(HEAD);
                if !read_all(&mut f, &mut hb) {
                    return None;
                }
                let mut hr = Reader::new(hb.as_ptr(), hb.len());
                if hr.u64() != MAGIC || hr.u64() != VER || hr.u64() != cfg_hi || hr.u64() != cfg_lo || hr.u64() != nonce {
                    return None;
                }
                pack_file = Some(f);
            },
        }
        return Some(
            View {
                at: at,
                offsets: offsets,
                bytes: bytes,
                pack_map: pack_map,
                file: UnsafeCell::<Option<fs::File>>::new(pack_file),
                lock: UnsafeCell::<i32>::new(0),
            },
        );
    }

    pub(package) const fn str_count(self: &Self) u32 {
        return (self.offsets.len() - 1) as u32;
    }

    pub(package) const fn spell(self: &Self, id: u32) str {
        let a = self.offsets[id as usize] as usize;
        let b = self.offsets[id as usize + 1] as usize;
        return self.bytes.as_str().slice(a, b);
    }

    /// The `main` body of the entry under `key`, its symbol/message/file ids indexing `self.spell`.
    pub(package) fn lookup_main(self: &Self, key: u128) Option<Body> {
        let ka = (key >> 64) as u64;
        let kb = key as u64;
        let pl = switch self.at.get(&ka) {
            Some(x) => *x,
            None => {
                return None;
            },
        };
        if pl.kb != kb {
            return None;
        }
        switch &self.pack_map {
            Some(m) => {
                let mlen = m.len() as u64;
                if pl.off > mlen || pl.len > mlen - pl.off {
                    return None;
                }
                let mut r = Reader::new(unsafe (m.as_ptr() + pl.off as usize), pl.len as usize);
                let mut e = load_new::<Ent>(&mut r);
                if !r.ok || r.left() != 0 || e.ka != ka || e.kb != kb || !valid(&e, self.str_count()) {
                    return None;
                }
                return Some(replace(&mut e.main, Body::empty()));
            },
            None => {},
        }
        let mut raw = Vector::<u8>::new();
        raw.resize_default(pl.len as usize);
        unsafe sc_runtime::sc_rt_spin_lock(self.lock.get());
        let read = switch unsafe &mut *self.file.get() {
            Some(f) => f.seek(fs::SeekFrom::Start(pl.off)).is_ok() && read_all(f, &mut raw),
            None => false,
        };
        unsafe sc_runtime::sc_rt_spin_unlock(self.lock.get());
        if !read {
            return None;
        }
        let mut r = Reader::new(raw.as_ptr(), raw.len());
        let mut e = load_new::<Ent>(&mut r);
        if !r.ok || r.left() != 0 || e.ka != ka || e.kb != kb || !valid(&e, self.str_count()) {
            return None;
        }
        return Some(replace(&mut e.main, Body::empty()));
    }
}

// Reusable per-worker scratch for `Cache::put`, avoiding per-body vector and `Writer` allocations.
pub(package) struct PutScratch {
    ss: Vector<u32>,
    cs: Vector<u32>,
    rs: Vector<u32>,
    om_syms: Vector<u32>,
    om_msgs: Vector<u32>,
    om_files: Vector<u32>,
    of_syms: Vector<u32>,
    of_msgs: Vector<u32>,
    of_files: Vector<u32>,
    w: Writer,
}

extend PutScratch {
    pub(package) fn new() PutScratch {
        return PutScratch {
            ss: Vector::<u32>::new(),
            cs: Vector::<u32>::new(),
            rs: Vector::<u32>::new(),
            om_syms: Vector::<u32>::new(),
            om_msgs: Vector::<u32>::new(),
            om_files: Vector::<u32>::new(),
            of_syms: Vector::<u32>::new(),
            of_msgs: Vector::<u32>::new(),
            of_files: Vector::<u32>::new(),
            w: Writer::new(),
        };
    }
}

fn pool_ids_into(
    pk: &Package,
    b: &mut Body,
    pk_to_pool: &Vector<u32>,
    syms: &mut Vector<u32>,
    msgs: &mut Vector<u32>,
    files: &mut Vector<u32>,
) {
    syms.clear_copy();
    syms.reserve(b.syms.len());
    for i in 0..b.syms.len() {
        syms.push(pk_to_pool[pk.syms[b.syms[i] as usize].name as usize]);
    }
    msgs.clear_copy();
    msgs.reserve(b.msgs.len());
    for i in 0..b.msgs.len() {
        msgs.push(pk_to_pool[pk.msgs[b.msgs[i] as usize] as usize]);
    }
    files.clear_copy();
    files.reserve(b.lines.len());
    for i in 0..b.lines.len() {
        files.push(b.lines[i].file);
        if i != 0 {
            b.lines.index_mut(i).file = pk_to_pool[pk.files[b.lines[i].file as usize] as usize];
        }
    }
    let tmp_s = replace(&mut b.syms, replace(syms, Vector::<u32>::new()));
    *syms = tmp_s;
    let tmp_m = replace(&mut b.msgs, replace(msgs, Vector::<u32>::new()));
    *msgs = tmp_m;
}

fn unspell_from(b: &mut Body, syms: &mut Vector<u32>, msgs: &mut Vector<u32>, files: &Vector<u32>) {
    let tmp_s = replace(&mut b.syms, replace(syms, Vector::<u32>::new()));
    *syms = tmp_s;
    let tmp_m = replace(&mut b.msgs, replace(msgs, Vector::<u32>::new()));
    *msgs = tmp_m;
    for i in 0..b.lines.len() {
        b.lines.index_mut(i).file = files[i];
    }
}

extend Cache {
    pub(package) fn off() Cache {
        return Cache {
            on: false,
            cfg: 0,
            dir: String::new(),
            sh: Vector::<u128>::new(),
            out: UnsafeCell::<Vector<u128>>::new(Vector::<u128>::new()),
            at: Map::<u64, Place>::new(),
            strs: nm::Names::with_capacity(0, 16),
            pk_to_pool: Vector::<u32>::new(),
            pool_to_sym: Vector::<u32>::new(),
            pool_to_msg: Vector::<u32>::new(),
            pool_to_file: Vector::<u32>::new(),
            nonce: 0,
            old: UnsafeCell::<Option<fs::File>>::new(None),
            next: UnsafeCell::<Pack>::new(Pack { len: 0, buf: Vector::<u8>::new(), spare: Vector::<u8>::new() }),
            file: UnsafeCell::<Out>::new(Out { f: None, failed: true }),
            oldl: UnsafeCell::<i32>::new(0),
            nextl: UnsafeCell::<i32>::new(0),
            outl: UnsafeCell::<i32>::new(0),
            place: UnsafeCell::<Vector<Place>>::new(Vector::<Place>::new()),
        };
    }

    /// The cache of a run of `n` bodies of `pk` under settings `cfg`, its files in directory `dir`: the
    /// earlier build's pack when its index holds `cfg` and the pack's nonce, else a new one.
    pub(package) fn open(dir: str, cfg: u128, pk: &Package, n: usize) Cache {
        let mut c = Cache::off();
        c.on = true;
        c.cfg = cfg;
        c.dir = String::from_str(dir);
        // A directory an earlier layout left as a file goes, and so do the files a build that stopped left.
        if !fs::mkdir_all(dir).is_ok() {
            let _ = fs::unlink(dir);
            let _ = fs::mkdir_all(dir);
        }
        remove_files(dir, ".tmp");
        c.sh.reserve_exact(pk.syms.len());
        for s in 0..pk.syms.len() {
            c.sh.push(sym_hash(pk, s as u32));
        }
        c.out.get_mut().resize_default(n);
        let place = c.place.get_mut();
        place.reserve_exact(n);
        for _ in 0..n {
            place.push(Place { ka: 0, kb: 0, off: 0, len: 0 });
        }
        let path = c.file("pack");
        if !c.read_index() {
            c.strs = nm::Names::with_capacity(pk.names.raw_bytes().len(), pk.names.count().max(16));
            c.nonce = new_nonce();
            let mut w = Writer::new();
            c.head(&mut w, c.nonce);
            if !lku::write(&path, unsafe Slice::<u8> { ptr: w.buf.as_str().ptr(), len: w.buf.len() }, 0o644) {
                return c;
            }
            if let Ok(f) = fs::open(&path, fs::OpenOptions { read: true }) {
                *c.old.get_mut() = Some(f);
            }
        }
        // Intern every name of `pk` into the shared string pool once before parallel jobs start.
        let nc = pk.names.count();
        c.pk_to_pool.reserve_exact(nc);
        for i in 0..nc {
            c.pk_to_pool.push(c.strs.intern(pk.spell(i as u32)));
        }
        let sc = c.strs.count();
        c.pool_to_sym.reserve_exact(sc);
        c.pool_to_msg.reserve_exact(sc);
        c.pool_to_file.reserve_exact(sc);
        for _ in 0..sc {
            c.pool_to_sym.push(NONE);
            c.pool_to_msg.push(NONE);
            c.pool_to_file.push(NONE);
        }
        for s in 0..pk.syms.len() {
            let sid = c.pk_to_pool[pk.syms[s].name as usize] as usize;
            if c.pool_to_sym[sid] == NONE {
                c.pool_to_sym[sid] = s as u32;
            }
        }
        for m in 0..pk.msgs.len() {
            let sid = c.pk_to_pool[pk.msgs[m] as usize] as usize;
            if c.pool_to_msg[sid] == NONE {
                c.pool_to_msg[sid] = m as u32;
            }
        }
        for f in 0..pk.files.len() {
            let sid = c.pk_to_pool[pk.files[f] as usize] as usize;
            if c.pool_to_file[sid] == NONE {
                c.pool_to_file[sid] = f as u32;
            }
        }
        if let Ok(mut f) = fs::open(&path, fs::OpenOptions { write: true }) {
            if let Ok(len) = f.seek(fs::SeekFrom::End(0)) {
                *c.next.get_mut() = Pack { len: len, buf: Vector::<u8>::with_capacity(FLUSH + FLUSH / 8) };
                *c.file.get_mut() = Out { f: Some(f), failed: false };
            }
        }
        return c;
    }

    // `pack` and `index` of the directory, a new pack's file before it is renamed.
    fn file(self: &Self, name: str) String {
        return format("{}/{}", self.dir.as_str(), name);
    }

    fn tmp(self: &Self, name: str) String {
        return format("{}/{}.{}.tmp", self.dir.as_str(), name, process::pid().unwrap_or(0));
    }

    // Into `w`, a header of nonce `nonce` (`HEAD` bytes).
    fn head(self: &Self, w: &mut Writer, nonce: u64) {
        w.u64(MAGIC);
        w.u64(VER);
        w.u64((self.cfg >> 64) as u64);
        w.u64(self.cfg as u64);
        w.u64(nonce);
    }

    // The earlier build's index and shared string pool, when it and its pack hold this build's settings
    // and the same nonce; whether they do.
    fn read_index(self: &mut Self) bool {
        let raw = switch lku::read(self.file("index").as_str()) {
            Some(x) => x,
            None => {
                return false;
            },
        };
        let mut r = Reader::new(raw.as_ptr(), raw.len());
        if r.u64() != MAGIC || r.u64() != VER || r.u64() != (self.cfg >> 64) as u64 || r.u64() != self.cfg as u64 {
            return false;
        }
        let nonce = r.u64();
        let count = r.u64() as usize;
        if !r.ok || count > r.left() / 32 {
            return false;
        }
        let mut at = Map::<u64, Place>::new();
        for _ in 0..count {
            let pl = Place { ka: r.u64(), kb: r.u64(), off: r.u64(), len: r.u64() };
            if !at.contains_key(&pl.ka) {
                at.insert(pl.ka, pl);
            }
        }
        let mut offsets = Vector::<u32>::new();
        let mut bytes = String::new();
        if !load_raw_strings(&mut r, &mut offsets, &mut bytes) || r.left() != 0 {
            return false;
        }
        let mut f = switch fs::open(self.file("pack").as_str(), fs::OpenOptions { read: true }) {
            Ok(x) => x,
            Err(_) => {
                return false;
            },
        };
        let mut hb = Vector::<u8>::new();
        hb.resize_default(HEAD);
        if !read_all(&mut f, &mut hb) {
            return false;
        }
        let mut hr = Reader::new(hb.as_ptr(), hb.len());
        if hr.u64() != MAGIC || hr.u64() != VER || hr.u64() != (self.cfg >> 64) as u64 || hr.u64() != self.cfg as u64 || hr.u64() != nonce {
            return false;
        }
        let ns = offsets.len() - 1;
        let mut strs = nm::Names::with_capacity(bytes.len(), ns.max(16));
        for i in 0..ns {
            let s = bytes.as_str().slice(offsets[i] as usize, offsets[i + 1] as usize);
            let _ = strs.intern(s);
        }
        self.at = at;
        self.strs = strs;
        self.nonce = nonce;
        *self.old.get_mut() = Some(f);
        return true;
    }

    /// Symbol `s`'s hash (`sh`).
    pub(package) const fn sym(self: &Self, s: u32) u128 {
        return self.sh[s as usize];
    }

    /// The package symbol for shared string pool id `sid`, or NONE.
    pub(package) const fn sym_of(self: &Self, sid: u32) u32 {
        if sid as usize >= self.pool_to_sym.len() {
            return NONE;
        }
        return self.pool_to_sym[sid as usize];
    }

    /// The hash of body `j`'s result as its callers read it (`set_out`).
    pub(package) const fn out_of(self: &Self, j: u32) u128 {
        return self.out.get_ref()[j as usize];
    }

    /// Set `out_of(j)`: by the job of body `j` alone, before its callers start.
    pub(package) const fn set_out(self: &Self, j: u32, h: u128) {
        unsafe *((*self.out.get()).as_mut_ptr() + j as usize) = h;
    }

    /// The earlier build's entry under `key` with its ids in the shared string pool, and its place in the
    /// pack; None when there is none.
    pub(package) fn lookup(self: &Self, key: u128) Option<(Ent, Place)> {
        let pl = switch self.at.get(&((key >> 64) as u64)) {
            Some(x) => *x,
            None => {
                return None;
            },
        };
        let mut raw = Vector::<u8>::new();
        raw.resize_default(pl.len as usize);
        unsafe sc_runtime::sc_rt_spin_lock(self.oldl.get());
        let read = switch unsafe &mut *self.old.get() {
            Some(f) => f.seek(fs::SeekFrom::Start(pl.off)).is_ok() && read_all(f, &mut raw),
            None => false,
        };
        unsafe sc_runtime::sc_rt_spin_unlock(self.oldl.get());
        if !read {
            return None;
        }
        let mut r = Reader::new(raw.as_ptr(), raw.len());
        let e = load_new::<Ent>(&mut r);
        if !r.ok || r.left() != 0 || e.ka != (key >> 64) as u64 || e.kb != key as u64 || !valid(
            &e,
            self.strs.count() as u32,
        ) {
            return None;
        }
        return Some((e, pl));
    }

    /// Body `b` of an entry with the package's symbols, messages and files for its shared string pool ids;
    /// false when `pk` has none of one.
    pub(package) const fn take(self: &Self, b: &mut Body) bool {
        for i in 0..b.syms.len() {
            let s = self.pool_to_sym[b.syms[i] as usize];
            if s == NONE {
                return false;
            }
            b.syms[i] = s;
        }
        for i in 0..b.msgs.len() {
            let m = self.pool_to_msg[b.msgs[i] as usize];
            if m == NONE {
                return false;
            }
            b.msgs[i] = m;
        }
        for i in 1..b.lines.len() {
            let f = self.pool_to_file[b.lines[i].file as usize];
            if f == NONE {
                return false;
            }
            b.lines.index_mut(i).file = f;
        }
        return true;
    }

    /// Keep for body `j` the earlier build's entry at `pl` (`lookup`), where it is.
    pub(package) const fn keep(self: &Self, j: u32, pl: Place) {
        unsafe *((*self.place.get()).as_mut_ptr() + j as usize) = pl;
    }

    /// Keep for body `j` the earlier build's entry under `key` when there is one (`key` 0: none): a held
    /// body's, whose unit's record names it (`lir::ir::Held.keys`).
    pub(package) fn keep_key(self: &Self, j: u32, key: u128) {
        if key == 0 {
            return;
        }
        if let Some(pl) = self.at.get(&((key >> 64) as u64)) {
            if pl.kb == key as u64 {
                self.keep(j, *pl);
            }
        }
    }

    /// The key of the entry body `j` keeps (`keep`, `put`), 0 when none.
    pub(package) const fn key_at(self: &Self, j: u32) u128 {
        let pl = self.place.get_ref()[j as usize];
        if pl.len == 0 {
            return 0;
        }
        return pl.ka as u128 << 64 | pl.kb;
    }

    // Entry `p[0..n]` under `key` for body `j` at the end of the pack: into the buffer, which goes to the file
    // once it holds `FLUSH` bytes. The full buffer takes the file's lock before the next one can fill, so the
    // buffers reach the file in the order of their places.
    fn append(self: &Self, j: u32, key: u128, p: *const u8, n: usize) {
        unsafe sc_runtime::sc_rt_spin_lock(self.nextl.get());
        let pk = unsafe &mut *self.next.get();
        let off = pk.len;
        pk.len += n as u64;
        pk.buf.extend_from_slice(unsafe Slice::<u8> { ptr: p, len: n });
        let full = pk.buf.len() >= FLUSH;
        let mut out = Vector::<u8>::new();
        if full {
            let fresh = if pk.spare.capacity() != 0 {
                replace(&mut pk.spare, Vector::<u8>::new())
            } else {
                Vector::<u8>::with_capacity(FLUSH + FLUSH / 8)
            };
            out = replace(&mut pk.buf, fresh);
            unsafe sc_runtime::sc_rt_spin_lock(self.outl.get());
        }
        unsafe sc_runtime::sc_rt_spin_unlock(self.nextl.get());
        unsafe *((*self.place.get()).as_mut_ptr() + j as usize) = Place {
            ka: (key >> 64) as u64,
            kb: key as u64,
            off: off,
            len: n as u64,
        };
        if full {
            self.write_out(&out);
            unsafe sc_runtime::sc_rt_spin_unlock(self.outl.get());
            out.clear_copy();
            if out.capacity() <= FLUSH * 2 {
                unsafe sc_runtime::sc_rt_spin_lock(self.nextl.get());
                let pk2 = unsafe &mut *self.next.get();
                if pk2.spare.capacity() == 0 {
                    pk2.spare = out;
                }
                unsafe sc_runtime::sc_rt_spin_unlock(self.nextl.get());
            }
        }
    }

    // Bytes `b` at the end of the pack's file, under `outl` or alone; a failed write marks the file.
    fn write_out(self: &Self, b: &Vector<u8>) {
        let o = unsafe &mut *self.file.get();
        let ok = !o.failed && (switch &mut o.f {
            Some(f) => f.write_all(unsafe Slice::<u8> { ptr: b.as_ptr(), len: b.len() }).is_ok(),
            None => false,
        });
        o.failed = !ok;
    }

    /// Write into the next build's file, for body `j`, the entry of its job: key `key`, digest `dig` of what it read (symbols `syms`,
    /// calls `calls` and the results of the functions `reads` of `pk`), result `main`, `fin` and inliner facts `ok`, whose callers read `out`.
    pub(package) fn put(
        self: &Self,
        pk: &Package,
        j: u32,
        key: u128,
        dig: u128,
        out: u128,
        ok: u8,
        sum: BodySum,
        syms: &Vector<u32>,
        calls: &Vector<u32>,
        reads: &Vector<u32>,
        main: &mut Body,
        fin: Option<&mut Body>,
        sc: &mut PutScratch,
    ) {
        sc.ss.clear_copy();
        sc.ss.reserve(syms.len());
        for q in 0..syms.len() {
            sc.ss.push(self.pk_to_pool[pk.syms[syms[q] as usize].name as usize]);
        }
        sc.cs.clear_copy();
        sc.cs.reserve(calls.len());
        for q in 0..calls.len() {
            sc.cs.push(self.pk_to_pool[pk.syms[calls[q] as usize].name as usize]);
        }
        sc.rs.clear_copy();
        sc.rs.reserve(reads.len());
        for q in 0..reads.len() {
            sc.rs.push(self.pk_to_pool[pk.syms[reads[q] as usize].name as usize]);
        }
        let fp: *mut Body = switch fin {
            Some(f) => f,
            None => null,
        };
        pool_ids_into(pk, main, &self.pk_to_pool, &mut sc.om_syms, &mut sc.om_msgs, &mut sc.om_files);
        if fp != null {
            pool_ids_into(pk, unsafe &mut *fp, &self.pk_to_pool, &mut sc.of_syms, &mut sc.of_msgs, &mut sc.of_files);
        }
        sc.w.buf.clear();
        ((key >> 64) as u64).save(&mut sc.w);
        (key as u64).save(&mut sc.w);
        ((dig >> 64) as u64).save(&mut sc.w);
        (dig as u64).save(&mut sc.w);
        ((out >> 64) as u64).save(&mut sc.w);
        (out as u64).save(&mut sc.w);
        ok.save(&mut sc.w);
        sum.save(&mut sc.w);
        save_pvec(&sc.ss, &mut sc.w);
        save_pvec(&sc.cs, &mut sc.w);
        save_pvec(&sc.rs, &mut sc.w);
        main.save(&mut sc.w);
        let hf = (fp != null) as u8;
        hf.save(&mut sc.w);
        if fp != null {
            (unsafe &*fp).save(&mut sc.w);
            unspell_from(unsafe &mut *fp, &mut sc.of_syms, &mut sc.of_msgs, &sc.of_files);
        }
        unspell_from(main, &mut sc.om_syms, &mut sc.om_msgs, &sc.om_files);
        self.append(j, key, sc.w.buf.as_str().ptr(), sc.w.buf.len());
        if sc.w.buf.capacity() > 524288 {
            sc.w.buf = String::new();
        }
    }

    /// The index of the entries the bodies keep, each key once, with the shared string pool, in place of
    /// the earlier build's, after the jobs; the pack compacts once dead bytes exceed 25% of live bytes plus
    /// `COMPACT_FLOOR` (or when no entry stays live). Nothing changes when a write failed.
    pub(package) fn commit(self: &mut Self) {
        let rest = replace(&mut self.next.get_mut().buf, Vector::<u8>::new());
        self.write_out(&rest);
        let size = self.next.get_ref().len;
        let o = self.file.get_mut();
        let mut ok = !o.failed;
        if let Some(f) = replace(&mut o.f, Option::<fs::File>::None) {
            ok = f.close().is_ok() && ok;
        }
        if !ok {
            *self.old.get_mut() = None;
            return;
        }
        let places = self.place.get_ref();
        let mut seen = Set::<u64>::new();
        let mut list = Vector::<Place>::new();
        let mut live: u64 = 0;
        for j in 0..places.len() {
            let pl = places[j];
            if pl.len != 0 && !seen.contains(&pl.ka) {
                seen.insert(pl.ka);
                list.push(pl);
                live += pl.len;
            }
        }
        let need_compact = size > live + live / 4 + HEAD as u64 + COMPACT_FLOOR || live == 0 && size > HEAD as u64;
        if need_compact && !self.compact(&mut list) {
            *self.old.get_mut() = None;
            return;
        }
        *self.old.get_mut() = None;
        let mut w = Writer::new();
        self.head(&mut w, self.nonce);
        w.u64(list.len() as u64);
        for q in 0..list.len() {
            let pl = list[q];
            w.u64(pl.ka);
            w.u64(pl.kb);
            w.u64(pl.off);
            w.u64(pl.len);
        }
        save_strings(&self.strs, &mut w);
        let itmp = self.tmp("index");
        if !lku::write(&itmp, unsafe Slice::<u8> { ptr: w.buf.as_str().ptr(), len: w.buf.len() }, 0o644) || !fs::rename(
            &itmp,
            self.file("index").as_str(),
        ).is_ok() {
            let _ = fs::unlink(&itmp);
        }
    }

    // A pack of entries `list` alone with a garbage-collected string pool, under a new nonce, in place of
    // the pack, each entry's offset and length in it into `list`; false when it is not written.
    fn compact(self: &mut Self, list: &mut Vector<Place>) bool {
        let ptmp = self.tmp("pack");
        let mut out = switch fs::open(&ptmp, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
            Ok(x) => x,
            Err(_) => {
                return false;
            },
        };
        let nonce = new_nonce();
        let mut w = Writer::new();
        self.head(&mut w, nonce);
        let mut ok = out.write_all(unsafe Slice::<u8> { ptr: w.buf.as_str().ptr(), len: w.buf.len() }).is_ok();
        let mut at = HEAD as u64;
        let mut buf = Vector::<u8>::new();
        let mut new_strs = nm::Names::with_capacity(self.strs.raw_bytes().len(), self.strs.count().max(16));
        let mut remap = Vector::<u32>::with_capacity(self.strs.count());
        for _ in 0..self.strs.count() {
            remap.push(NONE);
        }
        let mut ew = Writer::new();
        for q in 0..list.len() {
            let pl = list[q];
            buf.resize_default(pl.len as usize);
            ok = ok && (switch self.old.get_mut() {
                Some(f) => f.seek(fs::SeekFrom::Start(pl.off)).is_ok() && read_all(f, &mut buf),
                None => false,
            });
            if !ok {
                break;
            }
            let mut r = Reader::new(buf.as_ptr(), buf.len());
            let mut e = load_new::<Ent>(&mut r);
            if !r.ok || r.left() != 0 || !valid(&e, self.strs.count() as u32) {
                ok = false;
                break;
            }
            remap_ent(&mut e, &self.strs, &mut new_strs, &mut remap);
            ew.buf.truncate(0);
            e.save(&mut ew);
            let nlen = ew.buf.len() as u64;
            ok = ok && out.write_all(unsafe Slice::<u8> { ptr: ew.buf.as_str().ptr(), len: ew.buf.len() }).is_ok();
            list.index_mut(q).off = at;
            list.index_mut(q).len = nlen;
            at += nlen;
        }
        ok = out.close().is_ok() && ok;
        // Windows replaces no file a handle holds open.
        *self.old.get_mut() = None;
        if !ok || !fs::rename(&ptmp, self.file("pack").as_str()).is_ok() {
            let _ = fs::unlink(&ptmp);
            return false;
        }
        self.strs = new_strs;
        self.nonce = nonce;
        return true;
    }
}

fn remap_id(id: u32, old: &nm::Names, dst: &mut nm::Names, remap: &mut Vector<u32>) u32 {
    let cur = remap[id as usize];
    if cur != NONE {
        return cur;
    }
    let nid = dst.intern(old.spell(id));
    remap[id as usize] = nid;
    return nid;
}

fn remap_body(b: &mut Body, old: &nm::Names, dst: &mut nm::Names, remap: &mut Vector<u32>) {
    for i in 0..b.syms.len() {
        b.syms[i] = remap_id(b.syms[i], old, dst, remap);
    }
    for i in 0..b.msgs.len() {
        b.msgs[i] = remap_id(b.msgs[i], old, dst, remap);
    }
    for i in 1..b.lines.len() {
        b.lines.index_mut(i).file = remap_id(b.lines[i].file, old, dst, remap);
    }
}

fn remap_ent(e: &mut Ent, old: &nm::Names, dst: &mut nm::Names, remap: &mut Vector<u32>) {
    for i in 0..e.syms.len() {
        e.syms[i] = remap_id(e.syms[i], old, dst, remap);
    }
    for i in 0..e.calls.len() {
        e.calls[i] = remap_id(e.calls[i], old, dst, remap);
    }
    for i in 0..e.reads.len() {
        e.reads[i] = remap_id(e.reads[i], old, dst, remap);
    }
    remap_body(&mut e.main, old, dst, remap);
    for i in 0..e.fin.len() {
        remap_body(e.fin.index_mut(i), old, dst, remap);
    }
}

// A pack's nonce: another build's pack has another.
fn new_nonce() u64 {
    return process::pid().unwrap_or(0) as u64 ^ pclock::monotonic_ns().wrapping_mul(0x9E3779B97F4A7C15u64) | 1;
}

// All of `buf` from file `f`'s position; false when it ends first.
fn read_all(f: &mut fs::File, buf: &mut Vector<u8>) bool {
    let mut at: usize = 0;
    let n = buf.len();
    // Bounded by the buffer: each step reads at least one byte or stops.
    while at < n {
        let got = switch f.read(unsafe SliceMut::<u8> { ptr: buf.as_mut_ptr() + at, len: n - at }) {
            Ok(k) => k,
            Err(_) => 0,
        };
        if got == 0 {
            return false;
        }
        at += got;
    }
    return true;
}

/// Remove the cache directory `dir` with its files.
pub(package) fn remove(dir: str) {
    remove_files(dir, "");
    let _ = fs::rmdir(dir);
}

// The files of directory `dir` whose names end in `suffix`.
fn remove_files(dir: str, suffix: str) {
    let mut d = switch fs::read_dir(dir) {
        Ok(x) => x,
        Err(_) => {
            return;
        },
    };
    let mut names = Vector::<String>::new();
    // Bounded by the entries of the directory; a read error ends the walk, as the end does.
    while let Some(Ok(e)) = d.next() {
        if e.name.ends_with(suffix) {
            names.push(format("{}/{}", dir, e.name));
        }
    }
    for q in 0..names.len() {
        let _ = fs::unlink(&names[q]);
    }
}

// Symbol `s` of `pk` whole (`ch::sym_hash`: every field, a field added to a symbol fails its size check
// there) and a data symbol's definition (`ch::data_hash`).
fn sym_hash(pk: &Package, s: u32) u128 {
    let mut h = ch::Hash128 { a: 0x632BE59BD9B4E019u64, b: 0x8CB92BA72F3D8DD7u64 };
    ch::sym_hash(&mut h, pk, s);
    let y = pk.syms[s as usize];
    if y.kind != SK_FUNC && y.def != NONE {
        let mut refs = Vector::<u32>::new();
        ch::data_hash(&mut h, pk, y.def, &mut refs);
    }
    return h.key();
}

// Whether every index of entry `e` is in the shared string pool (`0..nn`).
const fn valid(e: &Ent, nn: u32) bool {
    let mut ok = e.fin.len() <= 1;
    for q in 0..e.syms.len() {
        ok = ok && e.syms[q] < nn;
    }
    for q in 0..e.calls.len() {
        ok = ok && e.calls[q] < nn;
    }
    for q in 0..e.reads.len() {
        ok = ok && e.reads[q] < nn;
    }
    ok = ok && valid_body(&e.main, nn);
    for q in 0..e.fin.len() {
        ok = ok && valid_body(e.fin.at(q), nn);
    }
    return ok;
}

const fn valid_body(b: &Body, nn: u32) bool {
    let mut ok = true;
    for i in 0..b.syms.len() {
        ok = ok && b.syms[i] < nn;
    }
    for i in 0..b.msgs.len() {
        ok = ok && b.msgs[i] < nn;
    }
    for i in 1..b.lines.len() {
        ok = ok && b.lines[i].file < nn;
    }
    return ok;
}
