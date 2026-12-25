// The backend entries against the lane loops (tests/gen/simd_entry.spc): std/simd/backend/wasm.spc on
// the vector conformance lane (`SC_SIMD_LANE=wasm`), the aarch64 or x86_64 file on such a host; every
// native-LIR entry the run's features allow in eight parts that run in parallel, plus a compact
// C-emission check covering every active entry.
import tests::gen::simd_entry as se;
import tests::harness as h;
import tests::cli_harness as cli;
import driver_shim as shim;

// The backend file the differential builds use: the wasm one in the conformance lane, the host's own
// elsewhere.
fn backend() str<'static> {
    if h::simd_lane() {
        return "std/simd/backend/wasm.spc";
    }
    if unsafe shim::sc_host_arch() == 1 {
        return "std/simd/backend/aarch64.spc";
    }
    if unsafe shim::sc_host_arch() == 0 {
        return "std/simd/backend/x86_64.spc";
    }
    return "";
}

fn part(k: usize) {
    if backend().len() == 0 {
        return;
    }
    let text = cli::read_text(backend());
    assert(se::entries(&text).len() > 200, "the backend file parses");
    let r = se::check(&text, k, 2, 2);
    if r.len() != 0 {
        eprintln("{}", r.as_str());
    }
    assert(r.len() == 0, "an entry differs from its lane loop");
}

// Each part builds and runs a lean program of the native-LIR entries the run's features reach.
@test(timeout = 300)
fn entries_part_00() {
    part(0);
}

@test(timeout = 300)
fn entries_part_01() {
    part(1);
}

@test(timeout = 300)
fn entries_c_calls() {
    if backend().len() == 0 {
        return;
    }
    let text = cli::read_text(backend());
    assert(se::entries(&text).len() > 200, "the backend file parses");
    let r = se::check_c_calls(&text);
    if r.len() != 0 {
        eprintln("{}", r.as_str());
    }
    assert(r.len() == 0, "an active entry is not called in planned C or scalar C calls an entry");
}

@test
fn memory_and_mask_test_entries() {
    if backend().len() == 0 {
        return;
    }
    let r = se::check_memory(cli::read_text(backend()).as_str());
    if r.len() != 0 {
        eprintln("{}", r.as_str());
    }
    assert(r.len() == 0, "a load, store or mask test differs from its lane loop");
}
