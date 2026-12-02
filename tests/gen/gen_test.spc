// The seeded program generator (tests/gen): a fixed seed list per model, a planted defect the scalar
// model must find and reduce, and the long randomized run (`super-c command gen`).
import tests::gen::driver as gen;
import tests::gen::scalar as scalar;
import tests::gen::loops as loops;
import tests::gen::vector as vector;
import tests::gen::math as math;
import driver::util as dutil;
import stdlib;

fn expect_seeds<M: gen::Model + Clone>(m: &mut M, seeds: []u64) {
    for seed in seeds {
        let r = gen::run_seed(m, seed);
        if r.len() != 0 {
            eprintln("{}", r.as_str());
        }
        assert(r.len() == 0, "a fixed generator seed fails");
    }
}

@test
fn gen_scalar_seeds() {
    let seeds: [u64; 3] = [1, 2, 3];
    let mut m = scalar::scalar_model(6, 3);
    for seed in seeds {
        let mut rng = gen::Rng::new(seed);
        m.append(&mut rng);
    }
    let mut ok = true;
    for k in 0..m.oracles() {
        if m.check(k).len() != 0 {
            ok = false;
            break;
        }
    }
    if !ok {
        let mut single = scalar::scalar_model(6, 3);
        expect_seeds(&mut single, seeds);
    }
}

@test
fn gen_loop_seeds() {
    let seeds: [u64; 3] = [1, 2, 3];
    if loops::check_seeds(6, seeds).len() != 0 {
        let mut m = loops::loop_model(6);
        expect_seeds(&mut m, seeds);
    }
}

@test
fn gen_vector_seeds() {
    // Exhaustive op/type/width coverage lives in `tests/simd/simd_ops_test.spc`; one seed covers
    // `VectorModel::generate` and `driver::run_seed`.
    let mut m = vector::vector_model(8);
    expect_seeds(&mut m, [1]);
}

@test(timeout = 300)
fn gen_math_seeds() {
    let seeds: [u64; 3] = [1, 2, 3];
    let mut m = math::math_model(6);
    for seed in seeds {
        let mut rng = gen::Rng::new(seed);
        m.append(&mut rng);
    }
    let mut ok = true;
    for k in 0..m.oracles() {
        if m.check(k).len() != 0 {
            ok = false;
            break;
        }
    }
    if !ok {
        let mut single = math::math_model(6);
        expect_seeds(&mut single, seeds);
    }
}

// The run time without overflow checks (the release profile wraps): the constants still trap, the run
// time wraps. The generator finds it, names the seed and reduces the program to the one overflowing case.
@test
fn gen_finds_planted_defect() {
    let mut m = scalar::scalar_model(2, 1);
    m.opts.push(String::from_str("--profile=release"));
    let r = gen::run_seed(&mut m, 1272); // seed 1272 draws `(-isize::MIN)` + one clean case (4 reduction checks)
    assert(r.contains("model 'scalar' seed 1272 fails oracle 0"), "the seed and the oracle are named");
    assert(r.contains("const:    trap: arithmetic overflow"), "the constant traps");
    assert(r.contains("run time: value"), "the run time wraps");
    assert(r.contains("const PARITY_C0:"), "the reduced program keeps one case");
    assert(!r.contains("PARITY_C1"), "the reduced program drops the other cases");
    assert_eq(m.roots.len(), 1);
    let t = r.as_str();
    let ex = t.slice(t.find("const PARITY_C0:") as usize, t.len());
    assert(count_leaves(ex.slice(0, ex.find("\n") as usize)) <= 2, "the reduced expression is at most one operator");
}

// In-memory mock model exercising `driver::run_seed`, delta reduction, the `unbuildable` guard,
// `REDUCE_CHECKS_MAX`, and `Rng` determinism without spawning compiler builds.
@derive(Clone)
struct MockModel {
    items: Vector<i32>,
    cap_mode: bool,
}

extend MockModel as gen::Model {
    pub fn name(self: &Self) str<'static> {
        return "mock";
    }

    pub fn generate(self: &mut Self, rng: &mut gen::Rng) {
        let _ = rng.next();
        self.items.clear();
        if self.cap_mode {
            for _ in 0..gen::REDUCE_CHECKS_MAX + 10 {
                self.items.push(1);
            }
        } else {
            // Item 7 triggers a runtime mismatch; item 99 triggers "does not build" if left alone.
            self.items.push(1);
            self.items.push(7);
            self.items.push(2);
            self.items.push(99);
        }
    }

    pub fn oracles(self: &Self) usize {
        return 1;
    }

    pub fn check(self: &Self, _k: usize) String {
        if self.cap_mode {
            return String::from_str("always fails\n");
        }
        let mut has7 = false;
        let mut has99 = false;
        for i in 0..self.items.len() {
            if self.items[i] == 7 {
                has7 = true;
            }
            if self.items[i] == 99 {
                has99 = true;
            }
        }
        if has7 && !has99 {
            return String::from_str("the program does not build: missing 99\n");
        }
        if has7 {
            return String::from_str("mismatch on 7\n");
        }
        return String::new();
    }

    pub fn render(self: &Self, _k: usize) String {
        let mut s = String::new();
        for i in 0..self.items.len() {
            s.format_into("{} ", self.items[i]);
        }
        s.push_byte(b'\n');
        return s;
    }

    pub fn candidates(self: &Self) usize {
        return self.items.len();
    }

    pub fn reduce(self: &mut Self, i: usize) bool {
        if self.items.len() <= 1 || i >= self.items.len() {
            return false;
        }
        let _ = self.items.remove(i);
        return true;
    }
}

@test
fn gen_driver_reduces_and_bounds() {
    let mut r1 = gen::Rng::new(42);
    let mut r2 = gen::Rng::new(42);
    for _ in 0..16 {
        assert_eq(r1.next(), r2.next());
    }

    // Reduction drops irrelevant items (1, 2) but refuses to drop 99 because that turns the
    // mismatch into a "does not build" failure (`unbuildable` guard).
    let mut m = MockModel { items: Vector::<i32>::new(), cap_mode: false };
    let rep = gen::run_seed(&mut m, 1);
    assert(rep.contains("model 'mock' seed 1 fails oracle 0"), "mock report header");
    assert(rep.contains("mismatch on 7"), "mock report preserves original failure class");
    assert_eq(m.items.len(), 2);
    assert_eq(m.items[0], 7);
    assert_eq(m.items[1], 99);

    // Reduction stops at `REDUCE_CHECKS_MAX` even when every candidate still fails.
    let mut capped = MockModel { items: Vector::<i32>::new(), cap_mode: true };
    let crep = gen::run_seed(&mut capped, 2);
    assert(
        crep.contains(format("({} reduction checks)", gen::REDUCE_CHECKS_MAX).as_str()),
        "reduction stops at REDUCE_CHECKS_MAX",
    );
}

// The `opq::<` inputs of a generated expression.
const fn count_leaves(text: str) usize {
    let mut n: usize = 0;
    let mut rest = text;
    loop {
        let k = rest.find("opq::<");
        if k < 0 {
            return n;
        }
        n += 1;
        rest = rest.slice(k as usize + 6, rest.len());
    }
}

fn env_u64(name: str, dflt: u64) u64 {
    let v = stdlib::getenv(name);
    if v == null || unsafe *v == 0 as char {
        return dflt;
    }
    let p = unsafe str::from_cstr(v).parse_u64();
    assert(p.is_some(), "a generator variable is not a number");
    return p.unwrap();
}

// The long randomized run: SC_GEN_RUNS seeds from SC_GEN_SEED (default: the clock) for the model
// SC_GEN_MODEL names (default: every model). Without SC_GEN_RUNS it does nothing, so the normal suite
// skips it; `super-c command gen` sets it.
@test
fn gen_random_run() {
    let runs = env_u64("SC_GEN_RUNS", 0);
    if runs == 0 {
        return;
    }
    let base = env_u64("SC_GEN_SEED", dutil::ticks_ms() as u64);
    let only = stdlib::getenv("SC_GEN_MODEL");
    let model = if only == null {
        ""
    } else {
        unsafe str::from_cstr(only)
    };
    eprintln("gen: {} runs from seed {}", runs, base);
    let mut failures: u64 = 0;
    let mut sm = scalar::scalar_model(6, 3);
    let mut lm = loops::loop_model(6);
    let mut vm = vector::vector_model(8);
    let mut mm = math::math_model(6);
    for i in 0..runs {
        let seed = base + i;
        if model.len() == 0 || model == "scalar" {
            let r = gen::run_seed(&mut sm, seed);
            if r.len() != 0 {
                eprintln("{}", r.as_str());
                failures += 1;
            }
        }
        if model.len() == 0 || model == "loops" {
            let r = gen::run_seed(&mut lm, seed);
            if r.len() != 0 {
                eprintln("{}", r.as_str());
                failures += 1;
            }
        }
        if model.len() == 0 || model == "vector" {
            let r = gen::run_seed(&mut vm, seed);
            if r.len() != 0 {
                eprintln("{}", r.as_str());
                failures += 1;
            }
        }
        if model.len() == 0 || model == "math" {
            let r = gen::run_seed(&mut mm, seed);
            if r.len() != 0 {
                eprintln("{}", r.as_str());
                failures += 1;
            }
        }
    }
    assert_eq(failures, 0);
}
