// Byte-string interning table assigning dense u32 IDs in first-intern order.
// Spellings live in one append-only byte arena indexed by open-addressed FNV-1a slots at <= 0.5
// load; offsets never move on growth.
pub(package) struct Names
    invariant self.offsets.view().len() >= 1
    invariant forall i in 0..self.offsets.view().len() - 1 {
        self.offsets.view()[i] <= self.offsets.view()[i + 1] && self.offsets.view()[i + 1] as int <= self.strs.view().len()
    }
    invariant self.offsets.view()[self.offsets.view().len() - 1] as int <= self.strs.view().len()
{
    strs: String,
    offsets: Vector<u32>, // id `i` spans `strs[offsets[i]..offsets[i + 1]]`
    table: Vector<u32>, // `id + 1` per slot, `0` = empty; power of two >= 2 * count
}

pub(package) const fn hash_bytes(p: *const u8, n: usize) u64 {
    let mut h: u64 = 0xcbf29ce484222325u64;
    let mut i: usize = 0;
    while i < n {
        // Safety: caller guarantees `p` is valid for `n` readable bytes.
        let b = unsafe p[i];
        h = (h ^ b as u64).wrapping_mul(0x100000001b3u64);
        i += 1;
    }
    return h;
}

extend Names {
    pub(package) fn with_capacity(bytes: usize, ids: usize) Names {
        let mut slots: usize = 16;
        let need = (ids + 1) * 2;
        while slots < need {
            slots *= 2;
        }
        let mut tab = Vector::<u32>::new();
        tab.resize_default(slots);
        let mut offs = Vector::<u32>::with_capacity(ids + 1);
        offs.push(0);
        return Names { strs: String::with_capacity(bytes), offsets: offs, table: tab };
    }

    pub(package) const fn count(self: &Names) usize {
        return self.offsets.len() - 1;
    }

    pub(package) fn clear(self: &mut Names) {
        self.strs.clear();
        self.offsets.truncate(1);
        self.offsets.set(0, 0);
        for i in 0..self.table.len() {
            self.table.set(i, 0);
        }
    }

    pub(package) const fn raw_bytes(self: &Names) str {
        return self.strs.as_str();
    }

    pub(package) const fn raw_offsets(self: &Names) &Vector<u32> {
        return &self.offsets;
    }

    pub(package) const fn spell(self: &Names, id: u32) str {
        let i = id as usize;
        if i >= self.offsets.len() - 1 {
            panic("Names::spell: id out of bounds");
        }
        let a = self.offsets[i] as usize;
        let b = self.offsets[i + 1] as usize;
        return self.strs.as_str().slice(a, b);
    }

    /// Return the interned ID of `s`, or `-1` if not present.
    pub(package) const fn find(self: &Names, s: str) i64 {
        let mask = self.table.len() - 1;
        let mut i = hash_bytes(s.ptr(), s.len()) as usize & mask;
        // Load is at most 0.5, so every probe sequence hits an empty slot.
        loop {
            let e = self.table[i];
            if e == 0 {
                return -1;
            }
            if self.spell(e - 1) == s {
                return e - 1;
            }
            i = i + 1 & mask;
        }
    }

    pub(package) fn intern(self: &mut Names, s: str) u32 {
        let h = hash_bytes(s.ptr(), s.len());
        let mask = self.table.len() - 1;
        let mut i = h as usize & mask;
        let mut probes: usize = 0;
        while probes <= mask {
            let e = self.table[i];
            if e == 0 {
                break;
            }
            if self.spell(e - 1) == s {
                return e - 1;
            }
            i = i + 1 & mask;
            probes += 1;
        }
        assert(probes <= mask);
        let id = self.count() as u32;
        self.strs.push_str(s);
        let end = self.strs.len();
        assert(end <= u32::MAX as usize && end >= self.offsets[self.offsets.len() - 1] as usize);
        self.offsets.push(end as u32);
        self.table[i] = id + 1;
        if (id as usize + 2) * 2 > self.table.len() {
            self.grow();
        }
        return id;
    }

    fn grow(self: &mut Names) {
        let size = self.table.len() * 2;
        let mut tab = Vector::<u32>::new();
        tab.resize_default(size);
        let mask = size - 1;
        for id in 0..self.count() {
            let s = self.spell(id as u32);
            let mut i = hash_bytes(s.ptr(), s.len()) as usize & mask;
            while tab[i] != 0 {
                i = i + 1 & mask;
            }
            tab[i] = id as u32 + 1;
        }
        self.table = tab;
    }
}
