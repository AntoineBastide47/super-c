// Public CLI entrypoint wrapper for embedding the compiler driver with custom lint tool hooks.
// Delegates directly to `main::run` with the caller-supplied argument list and optional tool callback.
import main as m;

/// Callback invoked by `super-c lint` to run project-defined analysis tools on a workspace path.
pub type LintTools = fn(str) i32;

/// Execute the Super-C CLI driver with `args` and optional custom lint tool callback `tools`.
/// Returns the process exit status (`0` on success).
pub fn run(args: Vector<str>, tools: Option<LintTools>) i32 {
    return m::run(args, tools);
}
