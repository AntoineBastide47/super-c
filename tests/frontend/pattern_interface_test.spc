// Tests for interface-driven pattern matching: `Len`, `SeqIndex<T, S>`, and `MatchView`.
import tests::harness as h;

@test
fn seq_index_patterns_run() {
    let mut b = h::ExitBatch::new();
    b.add(
        "Vector, SliceMut, Array, StaticVector, String, str, Deque, RingBuffer via SeqIndex",
        M"(import std::collections::deque;

fn main() i32 {
    // Vector<i32> (by reference and by value)
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    v.push(30);
    v.push(40);
    let r1 = switch &v {
        [] => 0,
        [x] => *x,
        [first, ..mid, last] => *first + mid[0] + mid[1] + *last,
    };
    if r1 != 100 { return 1; }
    if !matches(&v, [10, .., 40]) { return 2; }
    if matches(&v, [99, ..]) { return 3; }

    // SliceMut<i32>
    let mut raw: [i32; 4] = [1, 2, 3, 4];
    let sm: []mut i32 = raw[0..4];
    let r2 = switch sm {
        [a, ..mid, b] => a + mid[0] + mid[1] + b,
        _ => 0,
    };
    if r2 != 10 { return 4; }

    // Vector<String> (non-Copy elements bind as &String, rest is []String)
    let mut vs = Vector::<String>::new();
    vs.push(String::from("alpha"));
    vs.push(String::from("beta"));
    vs.push(String::from("gamma"));
    let r3 = switch vs {
        [first, ..rest] => first.len() + rest.len() + rest[1].len(),
        [] => 0,
    };
    if r3 != 5 + 2 + 5 { return 5; }

    // Array<i32, 3> and StaticVector<i32, 4>
    let mut arr = Array::<i32, 3>::new();
    arr[0] = 4;
    arr[1] = 5;
    arr[2] = 6;
    let r4 = switch arr {
        [a, ..rest] => a * 10 + rest[0] + rest[1],
        [] => 0,
    };
    if r4 != 51 { return 6; }

    let mut sv = StaticVector::<i32, 4>::new();
    sv.push(7);
    sv.push(8);
    sv.push(9);
    let r5 = switch sv {
        [a, ..mid, b] => a + mid[0] + b,
        _ => 0,
    };
    if r5 != 24 { return 7; }

    // str and String (elements are u8, rest is str)
    let p: str = "/api/v1";
    let r6 = switch p {
        [b'/', ..rest] => rest == "api/v1",
        _ => false,
    };
    if !r6 { return 8; }
    let s = String::from("/home");
    if !matches(&s, [b'/', b'h', ..]) { return 9; }
    let r7 = switch s {
        [b'/', ..tail] => tail == "home",
        _ => false,
    };
    if !r7 { return 10; }

    // Wrapped Deque<i32> (non-contiguous ring buffer, rest is RingSlices<i32> = ([]i32, []i32))
    let mut dq = deque::Deque::<i32>::new();
    dq.push_back(20);
    dq.push_back(30);
    dq.push_back(40);
    dq.push_front(10);
    dq.push_back(50);
    let r8 = switch &dq {
        [first, ..mid, last] => {
            let mut sum = *first + *last;
            for i in 0..mid.0.len() { sum += mid.0[i]; }
            for i in 0..mid.1.len() { sum += mid.1[i]; }
            sum
        },
        _ => 0,
    };
    if r8 != 150 { return 11; }

    // RingBuffer<i32, 4>
    let mut rb = deque::RingBuffer::<i32, 4>::new();
    rb.push_back(2);
    rb.push_back(3);
    rb.push_back(4);
    let r9 = switch &rb {
        [a, .., c] => *a * 10 + *c,
        _ => 0,
    };
    if r9 != 24 { return 12; }

    return 0;
}
)",
        0,
    );
    b.add(
        "generic SeqIndex functions and custom user SeqIndex type via blanket",
        M"(struct CustomSub {
    pub start: usize,
    pub end: usize,
}

extend CustomSub as Len {
    pub fn len(self: &Self) usize {
        return self.end - self.start;
    }
}

struct GridRow {
    vals: [i32; 4],
    count: usize,
}

extend GridRow as Len {
    pub fn len(self: &Self) usize {
        return self.count;
    }
}

extend GridRow as Index<i32, CustomSub> {
    pub fn index(self: &Self, i: usize) &i32 {
        return &self.vals[i];
    }
    pub fn index_range(self: &Self, r: Range<usize>) CustomSub {
        return CustomSub { start: r.start, end: r.end };
    }
}

fn head_or<C: SeqIndex<i32, []i32>>(c: &C) i32 {
    return switch c {
        [first, ..] => *first,
        [] => -1,
    };
}

fn mid_len<T, S: Len, C: SeqIndex<T, S>>(c: &C) usize {
    return switch c {
        [_, ..mid, _] => mid.len(),
        _ => 0,
    };
}

fn main() i32 {
    let mut v = Vector::<i32>::new();
    if head_or(&v) != -1 { return 1; }
    v.push(42);
    v.push(43);
    v.push(44);
    if head_or(&v) != 42 { return 2; }

    let mut arr = Array::<i32, 3>::new();
    arr[0] = 7;
    arr[1] = 8;
    arr[2] = 9;
    if head_or(&arr) != 7 { return 3; }

    let row = GridRow { vals: [11, 22, 33, 44], count: 4 };
    let got = switch &row {
        [first, ..mid, last] => *first + *last + mid.len() as i32 * 100,
        _ => 0,
    };
    if got != 255 { return 4; }
    if mid_len::<i32, CustomSub, GridRow>(&row) != 2 { return 5; }
    if mid_len::<i32, []i32, Vector<i32>>(&v) != 1 { return 6; }

    let s = String::from("abcd");
    if mid_len::<u8, str, String>(&s) != 2 { return 7; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn match_view_patterns_run() {
    let mut b = h::ExitBatch::new();
    b.add(
        "MatchView enum, struct, tuple, scalar/range, slice views, if let, while let, matches, nested, owning",
        M"(enum UrlView {
    Http(str),
    Https(str),
    Other(str),
}

struct Url {
    raw: String,
}

extend Url {
    pub fn new(s: str) Url {
        return Url { raw: String::from(s) };
    }
}

extend Url as MatchView {
    type View = UrlView;
    pub fn view(self: &Self) UrlView {
        let s = self.raw.as_str();
        if s.starts_with("https://") {
            return UrlView::Https(s[8..]);
        }
        if s.starts_with("http://") {
            return UrlView::Http(s[7..]);
        }
        return UrlView::Other(s);
    }
}

fn inspect_url<T: MatchView<View = UrlView>>(u: &T) i32 {
    return switch u {
        UrlView::Https(host) => host.len() as i32 + 100,
        UrlView::Http(host) => host.len() as i32,
        UrlView::Other(_) => -1,
    };
}

// Scalar/range view + direct struct match still works
struct Port {
    pub raw: u16,
}

extend Port as MatchView {
    type View = u16;
    pub fn view(self: &Self) u16 {
        return self.raw;
    }
}

// Owning view (contains String): must drop cleanly on match, mismatch, and failed guard
enum OwnedView {
    Tagged(String),
    Empty,
}

struct BoxedTag {
    label: String,
}

extend BoxedTag as MatchView {
    type View = OwnedView;
    pub fn view(self: &Self) OwnedView {
        if self.label.len() == 0 {
            return OwnedView::Empty;
        }
        return OwnedView::Tagged(self.label.clone());
    }
}

// Composing MatchView with SeqIndex: View = []i32
struct Buf {
    xs: [i32; 3],
    n: usize,
}

extend Buf as MatchView {
    type View = []i32;
    pub fn view(self: &Self) []i32 {
        return self.xs[0..self.n];
    }
}

// Counter for while let with MatchView
enum StepView {
    More(i32),
    Done,
}

struct Counter {
    cur: i32,
}

extend Counter as MatchView {
    type View = StepView;
    pub fn view(self: &Self) StepView {
        if self.cur > 0 {
            return StepView::More(self.cur);
        }
        return StepView::Done;
    }
}

// Tuple view and struct view
struct Polar {
    mag: i32,
    ang: i32,
}

extend Polar as MatchView {
    type View = (i32, i32);
    pub fn view(self: &Self) (i32, i32) {
        return (self.mag, self.ang);
    }
}

struct PairView {
    pub lo: i32,
    pub hi: i32,
}

struct SpanWrap {
    a: i32,
    b: i32,
}

extend SpanWrap as MatchView {
    type View = PairView;
    pub fn view(self: &Self) PairView {
        return PairView { lo: self.a, hi: self.b };
    }
}

fn main() i32 {
    // 1. Exhaustive switch on by-ref and by-value owning Url
    let u = Url::new("https://super-c.dev");
    if inspect_url(&u) != 111 { return 1; }
    let r1 = switch Url::new("http://example.com") {
        UrlView::Http(h) => h == "example.com",
        UrlView::Https(_) => false,
        UrlView::Other(_) => false,
    };
    if !r1 { return 2; }

    // 2. if let and matches with guard
    if let UrlView::Https(host) = &u {
        if host != "super-c.dev" { return 3; }
    } else {
        return 4;
    }
    if !matches(&u, UrlView::Https(h) if h == "super-c.dev") { return 5; }
    if matches(&u, UrlView::Http(_)) { return 6; }

    // 3. Nested MatchView inside Option<Url>
    let opt: Option<Url> = Some(Url::new("http://nested.org"));
    let r2 = switch &opt {
        Some(UrlView::Http(h)) => h == "nested.org",
        Some(UrlView::Https(_)) => false,
        Some(UrlView::Other(_)) => false,
        None => false,
    };
    if !r2 { return 7; }

    // 4. Scalar/range MatchView AND direct struct matching
    let p = Port { raw: 443 };
    let well_known = switch p {
        80 | 443 => true,
        8000..=8999 => true,
        _ => false,
    };
    if !well_known { return 8; }
    let direct_raw = switch p {
        Port { raw } => raw,
    };
    if direct_raw != 443 { return 9; }

    // 5. Owning View (String inside View): match, guard fail, and nested Option
    let bt = BoxedTag { label: String::from("hello") };
    let r3 = switch &bt {
        OwnedView::Tagged(s) if s.len() > 10 => 1,
        OwnedView::Tagged(s) => s.len() as i32,
        OwnedView::Empty => 0,
    };
    if r3 != 5 { return 10; }

    let opt_bt: Option<BoxedTag> = Some(BoxedTag { label: String::from("world") });
    let r4 = switch &opt_bt {
        Some(OwnedView::Empty) => 1,
        Some(OwnedView::Tagged(s)) => s.len() as i32,
        None => 0,
    };
    if r4 != 5 { return 11; }

    // 6. MatchView -> []i32 composing with SeqIndex slice pattern
    let buf = Buf { xs: [3, 6, 9], n: 3 };
    let r5 = switch buf {
        [a, ..mid, b] => a + mid[0] + b,
        _ => 0,
    };
    if r5 != 18 { return 12; }

    // 7. while let with MatchView
    let mut ctr = Counter { cur: 4 };
    let mut acc: i32 = 0;
    while let StepView::More(n) = &ctr {
        acc += n;
        ctr.cur -= 1;
    }
    if acc != 10 { return 13; }

    // 8. Tuple view and struct view
    let pol = Polar { mag: 5, ang: 90 };
    let r6 = switch pol {
        (5, a) => a,
        _ => 0,
    };
    if r6 != 90 { return 14; }
    let sw = SpanWrap { a: 3, b: 11 };
    let r7 = switch sw {
        PairView { lo, hi } => hi - lo,
    };
    if r7 != 8 { return 15; }

    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn pattern_interface_errors() {
    h::expect_err_msg(
        "blanket SeqIndex checks exact element and slice types",
        M"(fn bad<C: SeqIndex<str, str>>(c: &C) usize {
    return c.len();
}
fn main() i32 {
    let v = Vector::<i32>::new();
    let _ = bad(&v);
    return 0;
}
)",
        "does not satisfy",
    );
    h::expect_err_msg(
        "MatchView switch is exhaustiveness checked against Self::View",
        M"(enum ColorView {
    Red,
    Green,
    Blue,
}
struct Pixel {
    v: u8,
}
extend Pixel as MatchView {
    type View = ColorView;
    pub fn view(self: &Self) ColorView {
        if self.v == 0 { return ColorView::Red; }
        if self.v == 1 { return ColorView::Green; }
        return ColorView::Blue;
    }
}
fn classify(p: Pixel) i32 {
    return switch p {
        ColorView::Red => 1,
        ColorView::Green => 2,
    };
}
fn main() i32 { return classify(Pixel { v: 0 }); }
)",
        "not exhaustive",
    );
}
