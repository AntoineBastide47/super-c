# Correct Tests and Oracles That Can Fail

## Correct Tests

- Test the contract: exit codes, diagnostics, emitted C needles, files a command writes. Not
  internal data structure shapes.
- One assertion per concept, each with a label that names the case.
- Deterministic: no dependence on scheduler order, clock, host core count, or another test.
  Wait for a state, never for a duration (`super-c-concurrency`,
  [diagnostics.md](../../super-c-concurrency/references/diagnostics.md)).
- A host-specific output difference is a defect where the bytes are produced. Never normalize
  it in the test.
- Every test is isolated by fork; shared state goes through `@test_init(global)`, and the
  suite's global fixture belongs to `tests/harness.spc` (the prelude snapshot).
- A failing case must name itself: `ExitBatch`, `cli::Batch` and the differential oracles report
  the label.
- Before adding a test, search `tests/` for the function or feature name: do not duplicate a
  case another test already asserts on the same code path.

## Oracles That Can Fail

A test must fail for the defect it names. Before handoff, take each assertion and name one wrong
implementation it rejects; when you cannot name one, the assertion is not an oracle.

- **Transform needles:** a needle the input already holds proves nothing. Assert a fact the input
  does not have: a count that changes, an instruction that disappears, an order that is new.
  Check the needle against the input LIR, the source, and the unoptimized output.
- **Unique needles:** `"call m"` matches every call; `"mismatched types"` matches every pair of
  types. Name the callee, the types, the value.
- **Rejection messages:** name the expected message, never only `!c.ok()` or a nonzero exit: an
  unrelated error or a crash passes too.
- **Pass execution:** a gate or analysis that prints nothing on success needs a positive mark (a
  count, `0 violations`) or a run counter the test reads.
- **Separating inputs:** `<` needs an equal lane (must be false); a predicate needs true and
  false cases; `min`/`max` get different args; `normalize` gets non-unit input; `row`/`column`
  get a non-symmetric matrix; a cast changes the type; a rotation moves its input; vector lanes
  differ (no `splat`).
- **Round trips:** compare against the original input, not a second round trip
  (`unpack(pack(unpack(pack(x)))) == unpack(pack(x))` holds for a packer writing 0).
- **Exact bounds:** `"differs from X"`, `"is not zero"`, and `"is later than t0"` are not
  oracles. Assert the value or the stated bound.
- **`should_panic`:** hold no assertion that fails on unchecked code (that panic passes the
  test). Call the function and discard its result.
- **Scenario waits and timestamps:** wait for state (`rt::tasks_waiting(rt::WK_MUTEX)`, counter),
  never a sleep; take start times before starting work; set file timestamps explicitly (`touch -t`).
- **Host limits:** fixed sizes that must fit a host limit (recursion depth, page buffer) depend
  on each ABI/profile frame size. Derive from the limit or keep a multi-frame safety margin.
