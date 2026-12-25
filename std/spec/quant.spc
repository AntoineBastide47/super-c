// Explicit quantifier instantiation triggers for formal proofs (`trigger`).
// Overrides the prover's default trigger inference inside `forall` facts and `exists` goals
// by directing instantiation at every ground term matching the wrapped expression shape.

/// Return `x` unchanged while registering `x` as an explicit quantifier trigger in proofs.
pub const fn trigger<T>(x: T) T {
    return x;
}
