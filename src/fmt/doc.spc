// Wadler/Prettier document IR and width-aware renderer for the canonical formatter.
// Nodes live in a flat `DocPool` arena (id 0 = shared Nil); nodes are immutable and memoize flat
// width at creation (children precede parents), keeping rendering linear. The renderer decides
// flat vs broken layout per `DOC_GROUP` from remaining width (`W_INF` forces broken).
pub(package) type DocId = u32;

/// Sentinel flat width for nodes containing a hard break; forces every enclosing group to break.
pub(package) const W_INF: u32 = 0xFFFFFFFFu32;

/// Node tag discriminant for arena-allocated Wadler-Lindig pretty-printer documents (`DocNode`).
pub(package) enum DocKind {
    DOC_NIL,
    DOC_TEXT_SPAN, // a: start, b: end byte offsets in `src`
    DOC_TEXT_STR, // a: index into `strs`
    DOC_LINE, // space when flat, break + indent when broken
    DOC_SOFTLINE, // empty when flat, break + indent when broken
    DOC_HARDLINE, // unconditional break
    DOC_BLANKLINE, // unconditional break with one preceding blank line
    DOC_CONCAT, // a: first index in `kids`, b: child count
    DOC_INDENT, // a: child
    DOC_GROUP, // a: child
    DOC_IFBREAK, // b: index into `strs` emitted only when enclosing group breaks
}

/// Arena-allocated Wadler-Lindig document node storing kind tag, payload indices `(a, b)`, and cached flat width `w`.
pub(package) struct DocNode {
    pub(package) kind: u8,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) w: u32, // memoized flat width, or `W_INF`
}

/// Layout node arena over source bytes `src`, which must outlive the pool.
pub(package) struct DocPool<'a> {
    pub(package) docs: Vector<DocNode>,
    pub(package) kids: Vector<DocId>,
    pub(package) strs: Vector<str<'a>>,
    pub(package) src: *const u8,
}

const LINE_ID: DocId = 1;
const SOFTLINE_ID: DocId = 2;
const HARDLINE_ID: DocId = 3;
const BLANKLINE_ID: DocId = 4;
const SPACE_ID: DocId = 5;
const COMMA_ID: DocId = 6;
const SEMI_ID: DocId = 7;
const LPAREN_ID: DocId = 8;
const RPAREN_ID: DocId = 9;
const LBRACE_ID: DocId = 10;
const RBRACE_ID: DocId = 11;
const LBRACK_ID: DocId = 12;
const RBRACK_ID: DocId = 13;
const DOT_ID: DocId = 14;
const COLON_ID: DocId = 15;
const EQ_ID: DocId = 16;
const IFBREAK_COMMA_ID: DocId = 17;

const INDENT_SPACES: str<'static> = "                                                                ";

pub(package) const INDENT_WIDTH: i32 = 4;

const fn wadd(x: u32, y: u32) u32 {
    if x == W_INF || y == W_INF {
        return W_INF;
    }
    return x + y;
}

// Output cursor tracking current column `col`, target line `width`, and destination string buffer `out`.
struct Renderer {
    pub(package) col: i32,
    pub(package) width: i32,
    pub(package) out: *mut String,
}

extend Renderer {
    fn newline(self: &mut Self, indent: i32, blank: bool) {
        // Safety: `self.out` points to the caller's live `out` String for the duration of `render`.
        let o = unsafe &mut *self.out;
        while o.len() > 0 {
            let b = o.as_str().byte_at(o.len() - 1);
            if b != b' ' {
                break;
            }
            o.truncate(o.len() - 1);
        }
        o.push_byte(b'\n');
        if blank {
            o.push_byte(b'\n');
        }
        let mut rem = indent;
        while rem > 0 {
            let chunk = if rem > 64 {
                64
            } else {
                rem
            };
            o.push_str(INDENT_SPACES.slice(0, chunk as usize));
            rem = rem - chunk;
        }
        self.col = indent;
    }
}

extend<'a> DocPool<'a> {
    pub(package) fn new(src: *const u8) DocPool<'a> {
        return DocPool::with_capacity(src, 0);
    }

    pub(package) fn with_capacity(src: *const u8, src_len: usize) DocPool<'a> {
        let mut p = DocPool {
            docs: Vector::<DocNode>::with_capacity(src_len / 3 + 32),
            kids: Vector::<DocId>::with_capacity(src_len / 2 + 32),
            strs: Vector::<str>::with_capacity(src_len / 12 + 32),
            src: src,
        };
        // Pre-populate shared Nil (0), break nodes (1..4), single-byte punctuation (5..16), and `,` ifbreak (17).
        p.docs.push(DocNode { kind: DocKind::DOC_NIL as u8, a: 0, b: 0, w: 0 });
        p.docs.push(DocNode { kind: DocKind::DOC_LINE as u8, a: 0, b: 0, w: 1 });
        p.docs.push(DocNode { kind: DocKind::DOC_SOFTLINE as u8, a: 0, b: 0, w: 0 });
        p.docs.push(DocNode { kind: DocKind::DOC_HARDLINE as u8, a: 0, b: 0, w: W_INF });
        p.docs.push(DocNode { kind: DocKind::DOC_BLANKLINE as u8, a: 0, b: 0, w: W_INF });
        let _ = p.push_str_node(" ");
        let comma_s = p.intern(",");
        p.docs.push(DocNode { kind: DocKind::DOC_TEXT_STR as u8, a: comma_s, b: 0, w: 1 });
        let _ = p.push_str_node(";");
        let _ = p.push_str_node("(");
        let _ = p.push_str_node(")");
        let _ = p.push_str_node("{");
        let _ = p.push_str_node("}");
        let _ = p.push_str_node("[");
        let _ = p.push_str_node("]");
        let _ = p.push_str_node(".");
        let _ = p.push_str_node(":");
        let _ = p.push_str_node("=");
        p.docs.push(DocNode { kind: DocKind::DOC_IFBREAK as u8, a: 0, b: comma_s, w: 0 });
        return p;
    }

    fn push_str_node(self: &mut Self, s: str<'a>) DocId {
        let i = self.intern(s);
        return self.push(DocNode { kind: DocKind::DOC_TEXT_STR as u8, a: i, b: 0, w: s.len() as u32 });
    }

    fn push(self: &mut Self, n: DocNode) DocId {
        let id = self.docs.len() as DocId;
        self.docs.push(n);
        return id;
    }

    pub(package) const fn nil(self: &Self) DocId {
        return 0;
    }

    fn intern(self: &mut Self, s: str<'a>) u32 {
        self.strs.push(s);
        return (self.strs.len() - 1) as u32;
    }

    pub(package) fn txt(self: &mut Self, s: str<'a>) DocId {
        if s.len() == 1 {
            let shared: DocId = switch s.byte_at(0) {
                b' ' => SPACE_ID,
                b',' => COMMA_ID,
                b';' => SEMI_ID,
                b'(' => LPAREN_ID,
                b')' => RPAREN_ID,
                b'{' => LBRACE_ID,
                b'}' => RBRACE_ID,
                b'[' => LBRACK_ID,
                b']' => RBRACK_ID,
                b'.' => DOT_ID,
                b':' => COLON_ID,
                b'=' => EQ_ID,
                _ => 0,
            };
            if shared != 0 {
                return shared;
            }
        }
        return self.push_str_node(s);
    }

    pub(package) fn span(self: &mut Self, start: u32, end: u32) DocId {
        return self.push(DocNode { kind: DocKind::DOC_TEXT_SPAN as u8, a: start, b: end, w: end - start });
    }

    pub(package) const fn line(self: &Self) DocId {
        return LINE_ID;
    }

    pub(package) const fn softline(self: &Self) DocId {
        return SOFTLINE_ID;
    }

    pub(package) const fn hardline(self: &Self) DocId {
        return HARDLINE_ID;
    }

    pub(package) const fn blankline(self: &Self) DocId {
        return BLANKLINE_ID;
    }

    pub(package) fn indent(self: &mut Self, child: DocId) DocId {
        let w = self.docs.at(child as usize).w;
        return self.push(DocNode { kind: DocKind::DOC_INDENT as u8, a: child, b: 0, w: w });
    }

    pub(package) fn group(self: &mut Self, child: DocId) DocId {
        let w = self.docs.at(child as usize).w;
        return self.push(DocNode { kind: DocKind::DOC_GROUP as u8, a: child, b: 0, w: w });
    }

    pub(package) fn ifbreak(self: &mut Self, s: str<'a>) DocId {
        if s.len() == 1 && s.byte_at(0) == b',' {
            return IFBREAK_COMMA_ID;
        }
        let i = self.intern(s);
        return self.push(DocNode { kind: DocKind::DOC_IFBREAK as u8, a: 0, b: i, w: 0 });
    }

    /// Concatenate `parts[from..]` into a single doc (returns Nil for 0 parts, `parts[from]` for 1).
    pub(package) fn concat(self: &mut Self, parts: &Vector<DocId>, from: usize) DocId {
        let n = parts.len() - from;
        if n == 0 {
            return self.nil();
        }
        if n == 1 {
            return parts[from];
        }
        let start = self.kids.len() as u32;
        let mut w: u32 = 0;
        for i in from..parts.len() {
            let c = *parts.at(i);
            self.kids.push(c);
            w = wadd(w, self.docs.at(c as usize).w);
        }
        return self.push(DocNode { kind: DocKind::DOC_CONCAT as u8, a: start, b: n as u32, w: w });
    }

    fn render_doc(self: &Self, r: &mut Renderer, id: DocId, indent: i32, flat: bool) {
        let n = *self.docs.at(id as usize);
        switch n.kind as DocKind {
            DOC_NIL => {},
            DOC_TEXT_SPAN => {
                let len = (n.b - n.a) as usize;
                // Safety: `self.src` outlives the pool and `[n.a, n.b)` is a valid source slice.
                unsafe (*r.out).push_str(str::from_raw(self.src + n.a as usize, len));
                r.col = r.col + len as i32;
            },
            DOC_TEXT_STR => {
                let t = self.strs[n.a as usize];
                unsafe (*r.out).push_str(t);
                r.col = r.col + t.len() as i32;
            },
            DOC_LINE => {
                if flat {
                    unsafe (*r.out).push_byte(b' ');
                    r.col = r.col + 1;
                } else {
                    r.newline(indent, false);
                }
            },
            DOC_SOFTLINE => {
                if !flat {
                    r.newline(indent, false);
                }
            },
            DOC_HARDLINE => {
                r.newline(indent, false);
            },
            DOC_BLANKLINE => {
                r.newline(indent, true);
            },
            DOC_CONCAT => {
                for i in 0..n.b {
                    self.render_doc(r, *self.kids.at((n.a + i) as usize), indent, flat);
                }
            },
            DOC_INDENT => {
                self.render_doc(r, n.a, indent + INDENT_WIDTH, flat);
            },
            DOC_GROUP => {
                let mut f = true;
                if !flat {
                    let rem = r.width - r.col;
                    if n.w == W_INF || n.w as i32 > rem {
                        f = false;
                    }
                }
                self.render_doc(r, n.a, indent, f);
            },
            DOC_IFBREAK => {
                if !flat {
                    let t = self.strs[n.b as usize];
                    unsafe (*r.out).push_str(t);
                    r.col = r.col + t.len() as i32;
                }
            },
        }
    }

    /// Render `root` into `out` at column limit `width`, normalizing non-empty output to one trailing `\n`.
    pub(package) fn render(self: &Self, root: DocId, width: i32, out: &mut String) {
        let mut r = Renderer { col: 0, width: width, out: out };
        self.render_doc(&mut r, root, 0, false);
        while out.len() > 0 {
            let b = out.as_str().byte_at(out.len() - 1);
            if b != b'\n' && b != b' ' {
                break;
            }
            out.truncate(out.len() - 1);
        }
        if out.len() > 0 {
            out.push_byte(b'\n');
        }
    }
}
