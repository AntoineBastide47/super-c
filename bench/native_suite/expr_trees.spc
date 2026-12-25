// native-benchmarks port: expr_trees (8 mirror + literal rewrite passes over a depth-N perfect binary tree).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;
const PASSES: usize = 8;

struct Node {
    tag: u32,
    val: u32,
    l: u32,
    r: u32,
}

const fn mix(x: u64) u64 {
    let mut z = x.wrapping_add(0x9e3779b97f4a7c15u64);
    z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111ebu64);
    return z ^ z >> 31;
}

const fn rnd(seed: u64, i: u64) u64 {
    return mix((seed << 40).wrapping_add(i));
}

const fn dig(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001b3u64);
}

const fn parse_u64(s: str, def: u64) u64 {
    return s.parse_u64_radix(10).unwrap_or(def);
}

fn build(nodes: &mut Vector<Node>, seed: u64, d: u64, id: u64) u32 {
    let x = rnd(seed, id);
    if d == 0 {
        let idx = nodes.len() as u32;
        nodes.push(Node { tag: 0, val: x as u32, l: 0, r: 0 });
        return idx;
    }
    let l = build(nodes, seed, d - 1, 2 * id);
    let r = build(nodes, seed, d - 1, 2 * id + 1);
    let idx = nodes.len() as u32;
    nodes.push(Node { tag: 1 + (x & 1) as u32, val: 0, l: l, r: r });
    return idx;
}

fn pass_tree(src: []Node, dst: &mut Vector<Node>, idx: u32) u32 {
    let t = src[idx as usize];
    if t.tag == 0 {
        let ni = dst.len() as u32;
        dst.push(Node { tag: 0, val: t.val.wrapping_mul(3).wrapping_add(1), l: 0, r: 0 });
        return ni;
    }
    let nl = pass_tree(src, dst, t.r);
    let nr = pass_tree(src, dst, t.l);
    let ni = dst.len() as u32;
    dst.push(Node { tag: t.tag, val: 0, l: nl, r: nr });
    return ni;
}

fn dig_tree(nodes: []Node, h: u64, idx: u32) u64 {
    let t = nodes[idx as usize];
    if t.tag == 0 {
        return dig(h, t.val);
    }
    let h1 = dig(h, t.tag);
    let h2 = dig_tree(nodes, h1, t.l);
    return dig_tree(nodes, h2, t.r);
}

@noinline
fn run_passes(mut cur: Vector<Node>, mut root: u32) (Vector<Node>, u32) {
    let cap = cur.len();
    let mut nxt = Vector::<Node>::with_capacity(cap);
    for _ in 0..PASSES {
        nxt.truncate(0);
        root = pass_tree(&cur, &mut nxt, root);
        let tmp = cur;
        cur = nxt;
        nxt = tmp;
    }
    return cur, root;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 10)
    } else {
        10u64
    };
    let iters = if args.len() >= 3 {
        parse_u64(args[2], 3)
    } else {
        3u64
    };
    let cap = (1usize << (n + 1) as usize) - 1;
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut nodes = Vector::<Node>::with_capacity(cap);
        let root0 = build(&mut nodes, k, n, 1);
        let t0 = clock::monotonic_ns();
        let (out_nodes, root_out) = run_passes(nodes, root0);
        ns += clock::monotonic_ns() - t0;
        h = dig(h, dig_tree(&out_nodes, DIG0, root_out));
        if k == 0 && iters > 1 {
            ns = 0;
        }
    }
    println("# kernel_ns={}", ns);
    println("{} 0 {}", n * iters, h);
    return 0;
}
