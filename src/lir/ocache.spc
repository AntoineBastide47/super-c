// The optimizer's results per body, kept between builds (`lir::opt::Run::job`). A job reads its body and
// the facts the run holds of it (its key), the symbols its body names and those of the copies it inlines
// with the read-only data their relocations reach (each one whole: `sym_hash`), the callees the inliner
// looks at, by level and unit against the body's (`Run::call_read`), and the other jobs' results, which it
// reaches only through `Reads` (`Run::result_read`). An entry holds the key, the spellings of what the job
// read and the digest of it, and the result: the form callers inline, the final form when it differs and
// the inliner facts. A build takes the entry of a key when what its spellings name now has the entry's
// digest: the passes would read the same and make the same result (`SC_OPT_CACHE_VERIFY=1` checks it). The
// directory holds the entries of the bodies of the last optimizing build, its replayed units' held bodies
// included (`keep_key`): `pack`, and `index`, which places them by key.
// The LIR records' `Persist` conformances, which the held records (`lir::hold`) use too, are here.
import lir::ir as *;
import lir::chash as ch;
import utils::persist as *;
import link::util as lku;
import std::platform::fs;
import std::platform::process;
import std::platform::clock as pclock;
import sc_runtime;

extend Inst as PlainPersist {}
extend Block as PlainPersist {}
extend Loc as PlainPersist {}

// A slot has padding after its alignment: field by field.
extend Slot as Persist {}

extend Cpu as Persist {}

extend Scope as PlainPersist {}
extend BodySum as Persist {}

extend Body as Persist {
    fn save(self: &Body, w: &mut Writer) {
        self.insts.save(w);
        self.locs.save(w);
        self.blocks.save(w);
        self.params.save(w);
        self.pool.save(w);
        self.words.save(w);
        self.slots.save(w);
        self.syms.save(w);
        self.msgs.save(w);
        self.lines.save(w);
        self.inl.save(w);
        self.sig.save(w);
        self.refs.save(w);
        self.owned.save(w);
        self.bools.save(w);
        self.ranges.save(w);
        self.rels.save(w);
        self.field_ranges.save(w);
        self.field_rels.save(w);
        self.counts.save(w);
        self.fmath.save(w);
        self.scopes.save(w);
        self.ct.save(w);
        self.cpu.save(w);
        self.naked.save(w);
    }

    fn load(self: &mut Body, r: &mut Reader) {
        self.insts.load(r);
        self.locs.load(r);
        self.blocks.load(r);
        self.params.load(r);
        self.pool.load(r);
        self.words.load(r);
        self.slots.load(r);
        self.syms.load(r);
        self.msgs.load(r);
        self.lines.load(r);
        self.inl.load(r);
        self.sig.load(r);
        self.refs.load(r);
        self.owned.load(r);
        self.bools.load(r);
        self.ranges.load(r);
        self.rels.load(r);
        self.field_ranges.load(r);
        self.field_rels.load(r);
        self.counts.load(r);
        self.fmath.load(r);
        self.scopes.load(r);
        self.ct.load(r);
        self.cpu.load(r);
        self.naked.load(r);
    }
}

const MAGIC: u64 = 0x31454843414F4353u64; // "SCOACHE1"
const VER: u64 = 6;

/// An entry (see the module comment), its names spelled: the symbols read (`syms`), the calls looked at
/// (`calls`), the functions whose results the job read (`reads`) and the bodies' symbols, messages and line
/// files index `names`. `Cache::put` writes it field
/// by field, as its conformance reads it: a field added here is added there.
pub(package) struct Ent {
    pub(package) ka: u64,
    pub(package) kb: u64,
    pub(package) da: u64,
    pub(package) db: u64,
    pub(package) oa: u64,
    pub(package) ob: u64,
    pub(package) ok: u8,
    pub(package) sum: BodySum,
    pub(package) names: Vector<String>,
    pub(package) syms: Vector<u32>,
    pub(package) calls: Vector<u32>,
    pub(package) reads: Vector<u32>,
    pub(package) main: Body,
    pub(package) fin: Vector<Body>,
}

extend Ent as Persist {}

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
/// (`at`: the earlier build's). A job reads only its own entry; a new one takes the next place at the end of
/// the pack at once (`next`) and waits in its buffer until `FLUSH` bytes go to the file with one write
/// (`out`), so few entries wait in memory and the jobs do not wait for each other's writes; an entry a job
/// takes stays where it is: a build writes its new entries and the index, and the pack is written again only
/// when its entries no body keeps outweigh the kept ones (`commit`). Per body, the hash of its result as its
/// callers read it (`out`) and the place of the entry it keeps (`place`), each written by the body's job
/// alone. The build holds its tree's lock (`bsys::tree_lock`), so it writes the files alone. Under spin
/// locks (`oldl`, `nextl`, `outl`), held for one read, one copy or one write: a job that parked on a lock
/// would let its worker start another job, and the jobs parked at once would each keep their stack.
pub(package) struct Cache {
    pub(package) on: bool,
    pub(package) cfg: u128,
    dir: String,
    sh: Vector<u128>, // per symbol, `sym_hash`
    out: UnsafeCell<Vector<u128>>,
    at: Map<u64, Place>, // an entry's key's first lane -> its place in the pack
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
}

// The pack's file (None when it does not open) and whether a write failed.
struct Out {
    f: Option<fs::File>,
    failed: bool,
}

// The spellings an entry names, in first-use order (`Ent.names`): package name ids, each once.
struct Spell {
    ids: Vector<u32>,
    at: Map<u32, u32>,
}

extend Spell {
    fn name(self: &mut Self, id: u32) u32 {
        if let Some(k) = self.at.get(&id) {
            return *k;
        }
        let k = self.ids.len() as u32;
        self.ids.push(id);
        self.at.insert(id, k);
        return k;
    }
}

// A pack's and an index's header: the magic, the version, the settings and the nonce that pairs them.
const HEAD: usize = 40;

extend Cache {
    pub(package) fn off() Cache {
        return Cache {
            on: false,
            cfg: 0,
            dir: String::new(),
            sh: Vector::<u128>::new(),
            out: UnsafeCell::<Vector<u128>>::new(Vector::<u128>::new()),
            at: Map::<u64, Place>::new(),
            nonce: 0,
            old: UnsafeCell::<Option<fs::File>>::new(None),
            next: UnsafeCell::<Pack>::new(Pack { len: 0, buf: Vector::<u8>::new() }),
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

    // The earlier build's index, when it and its pack hold this build's settings and the same nonce;
    // whether they do.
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
        if count > r.left() / 32 {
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
        for _ in 0..count {
            let pl = Place { ka: r.u64(), kb: r.u64(), off: r.u64(), len: r.u64() };
            if !self.at.contains_key(&pl.ka) {
                self.at.insert(pl.ka, pl);
            }
        }
        self.nonce = nonce;
        *self.old.get_mut() = Some(f);
        return true;
    }
    /// Symbol `s`'s hash (`sh`).
    pub(package) const fn sym(self: &Self, s: u32) u128 {
        return self.sh[s as usize];
    }

    /// The hash of body `j`'s result as its callers read it (`set_out`).
    pub(package) const fn out_of(self: &Self, j: u32) u128 {
        return self.out.get_ref()[j as usize];
    }

    /// Set `out_of(j)`: by the job of body `j` alone, before its callers start.
    pub(package) const fn set_out(self: &Self, j: u32, h: u128) {
        unsafe *((*self.out.get()).as_mut_ptr() + j as usize) = h;
    }

    /// The earlier build's entry under `key` with its spellings in their tables, and its place in the pack;
    /// None when there is none.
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
        if !r.ok || r.left() != 0 || e.ka != (key >> 64) as u64 || e.kb != key as u64 || !valid(&e) {
            return None;
        }
        return Some((e, pl));
    }

    /// Body `b` of entry `e` with the package's symbols, messages and files for its spellings; false when
    /// `pk` has none of one.
    pub(package) fn take(self: &Self, pk: &Package, e: &Ent, b: &mut Body) bool {
        for i in 0..b.syms.len() {
            let s = pk.find_symbol(e.names.at(b.syms[i] as usize).as_str());
            if s == NONE {
                return false;
            }
            b.syms[i] = s;
        }
        for i in 0..b.msgs.len() {
            let m = pk.find_message(e.names.at(b.msgs[i] as usize).as_str());
            if m == NONE {
                return false;
            }
            b.msgs[i] = m;
        }
        for i in 1..b.lines.len() {
            let f = pk.find_file(e.names.at(b.lines[i].file as usize).as_str());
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
            out = replace(&mut pk.buf, Vector::<u8>::with_capacity(FLUSH + FLUSH / 8));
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
    ) {
        let mut sp = Spell { ids: Vector::<u32>::new(), at: Map::<u32, u32>::new() };
        let mut ss = Vector::<u32>::with_capacity(syms.len());
        for q in 0..syms.len() {
            ss.push(sp.name(pk.syms[syms[q] as usize].name));
        }
        let mut cs = Vector::<u32>::with_capacity(calls.len());
        for q in 0..calls.len() {
            cs.push(sp.name(pk.syms[calls[q] as usize].name));
        }
        let mut rs = Vector::<u32>::with_capacity(reads.len());
        for q in 0..reads.len() {
            rs.push(sp.name(pk.syms[reads[q] as usize].name));
        }
        // The bodies with spellings, which the names then hold: written after them.
        let fp: *mut Body = switch fin {
            Some(f) => f,
            None => null,
        };
        let om = spell(pk, main, &mut sp);
        let of = if fp != null {
            spell(pk, unsafe &mut *fp, &mut sp)
        } else {
            Lent { syms: Vector::<u32>::new(), msgs: Vector::<u32>::new(), files: Vector::<u32>::new() }
        };
        let mut w = Writer::new();
        ((key >> 64) as u64).save(&mut w);
        (key as u64).save(&mut w);
        ((dig >> 64) as u64).save(&mut w);
        (dig as u64).save(&mut w);
        ((out >> 64) as u64).save(&mut w);
        (out as u64).save(&mut w);
        ok.save(&mut w);
        sum.save(&mut w);
        w.u64(sp.ids.len() as u64);
        for i in 0..sp.ids.len() {
            let t = pk.spell(sp.ids[i]);
            w.u64(t.len() as u64);
            w.bytes(t.ptr(), t.len());
        }
        ss.save(&mut w);
        cs.save(&mut w);
        rs.save(&mut w);
        main.save(&mut w);
        w.u64((fp != null) as u64);
        if fp != null {
            (unsafe &*fp).save(&mut w);
            unspell(unsafe &mut *fp, of);
        }
        unspell(main, om);
        self.append(j, key, w.buf.as_str().ptr(), w.buf.len());
    }

    /// The index of the entries the bodies keep, each key once, in place of the earlier build's, after the
    /// jobs; the pack holds only those again when the others outweigh them. Nothing changes when a write
    /// failed.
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
        if size > 2 * (live + HEAD as u64) && !self.compact(&mut list) {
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
        let itmp = self.tmp("index");
        if !lku::write(&itmp, unsafe Slice::<u8> { ptr: w.buf.as_str().ptr(), len: w.buf.len() }, 0o644) || !fs::rename(
            &itmp,
            self.file("index").as_str(),
        ).is_ok() {
            let _ = fs::unlink(&itmp);
        }
    }

    // A pack of entries `list` alone, under a new nonce, in place of the pack, each entry's offset in it
    // into `list`; false when it is not written.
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
        for q in 0..list.len() {
            let pl = list[q];
            buf.resize_default(pl.len as usize);
            ok = ok && (switch self.old.get_mut() {
                Some(f) => f.seek(fs::SeekFrom::Start(pl.off)).is_ok() && read_all(f, &mut buf),
                None => false,
            });
            ok = ok && out.write_all(unsafe Slice::<u8> { ptr: buf.as_ptr(), len: buf.len() }).is_ok();
            list.index_mut(q).off = at;
            at += pl.len;
        }
        ok = out.close().is_ok() && ok;
        // Windows replaces no file a handle holds open.
        *self.old.get_mut() = None;
        if !ok || !fs::rename(&ptmp, self.file("pack").as_str()).is_ok() {
            let _ = fs::unlink(&ptmp);
            return false;
        }
        self.nonce = nonce;
        return true;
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

// A body's own symbols, messages and line files while it holds spellings (`spell`).
struct Lent {
    syms: Vector<u32>,
    msgs: Vector<u32>,
    files: Vector<u32>,
}

// Body `b` of `pk` with its symbols, messages and line files as indices of spellings `sp`: its own ones.
fn spell(pk: &Package, b: &mut Body, sp: &mut Spell) Lent {
    let mut syms = Vector::<u32>::with_capacity(b.syms.len());
    for i in 0..b.syms.len() {
        syms.push(sp.name(pk.syms[b.syms[i] as usize].name));
    }
    let mut msgs = Vector::<u32>::with_capacity(b.msgs.len());
    for i in 0..b.msgs.len() {
        msgs.push(sp.name(pk.msgs[b.msgs[i] as usize]));
    }
    let mut files = Vector::<u32>::with_capacity(b.lines.len());
    for i in 0..b.lines.len() {
        files.push(b.lines[i].file);
        if i != 0 {
            b.lines.index_mut(i).file = sp.name(pk.files[b.lines[i].file as usize]);
        }
    }
    return Lent { syms: replace(&mut b.syms, syms), msgs: replace(&mut b.msgs, msgs), files: files };
}

// Body `b` with its own symbols, messages and line files `l` back (`spell`).
fn unspell(b: &mut Body, l: Lent) {
    let mut x = l;
    b.syms = replace(&mut x.syms, Vector::<u32>::new());
    b.msgs = replace(&mut x.msgs, Vector::<u32>::new());
    for i in 0..b.lines.len() {
        b.lines.index_mut(i).file = x.files[i];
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

// Whether every index of entry `e` is in its tables.
const fn valid(e: &Ent) bool {
    let nn = e.names.len() as u32;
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
