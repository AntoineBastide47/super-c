// Pluggable LIR code-generation backend interface and native backend adapter (`api::backend`).
// Verifies backend interface version, target support, and LIR validity before emission, then sorts
// and validates emitted artifact names for deterministic builds.
import api::errors as *;
import api::lir as lir;
import target::native as native;
import target::table as tgt;

/// Expected return value of `Backend::api_version` for this compiler release.
pub const BACKEND_API: u32 = 1;

/// Single named binary output produced by a backend (for example, an object file).
pub struct Artifact {
    /// Unique filename without path separators, `.`, or `..` (validated by `sort_artifacts`).
    pub name: String,
    /// Raw emitted artifact payload bytes owned by the caller.
    pub bytes: Vector<u8>,
}

/// Code-generation backend consuming verified LIR (`api::lir::Program`) and emitting `Artifact`s.
pub interface Backend {
    fn api_version(self: &Self) u32;
    fn supports(self: &Self, os: str, isa: str) bool;
    fn emit(self: &mut Self, prog: &lir::Program, os: str, isa: str, out: &mut Vector<Artifact>) Result<Unit, ApiError>;
}

/// Built-in backend delegating to the compiler's native object emitter (`target::native`).
pub struct NativeBackend {}

extend NativeBackend as Backend {
    /// Return `BACKEND_API`.
    pub fn api_version(self: &Self) u32 {
        return BACKEND_API;
    }

    /// Return true if the built-in native codegen supports `(os, isa)`.
    pub fn supports(self: &Self, os: str, isa: str) bool {
        let o = tgt::axis_index(os, false);
        let i = tgt::axis_index(isa, true);
        return o >= 0 && i >= 0 && native::supported(o, i);
    }

    /// Emit a single native object artifact named `"program.o"` for `(os, isa)`.
    pub fn emit(self: &mut Self, prog: &lir::Program, os: str, isa: str, out: &mut Vector<Artifact>) Result<
        Unit,
        ApiError
    > {
        let bytes = prog.object(os, isa)?;
        out.push(Artifact { name: String::from_str("program.o"), bytes: bytes });
        return Ok(Unit {});
    }
}

/// Verify `b` and `prog`, emit artifacts for `(os, isa)`, and return them sorted by name.
/// Errors: `VersionMismatch`, `UnsupportedCapability`, or `VerificationFailed`.
pub fn run(b: &mut dyn Backend, prog: &lir::Program, os: str, isa: str) Result<Vector<Artifact>, ApiError> {
    if b.api_version() != BACKEND_API {
        return Err(
            ApiError::new(
                Code::VersionMismatch,
                format("the backend implements interface {}, the compiler runs {}", b.api_version(), BACKEND_API).as_str(),
            ),
        );
    }
    if !b.supports(os, isa) {
        return Err(
            ApiError::new(
                Code::UnsupportedCapability,
                format("the backend does not generate code for {} {}", os, isa).as_str(),
            ),
        );
    }
    prog.verify()?;
    let mut out = Vector::<Artifact>::new();
    b.emit(prog, os, isa, &mut out)?;
    sort_artifacts(&mut out)?;
    return Ok(out);
}

/// Sort `out` by ascending artifact name and reject empty, path-separator, traversal, or duplicate names.
/// Errors: `VerificationFailed` if any artifact name is invalid or duplicated.
pub fn sort_artifacts(out: &mut Vector<Artifact>) Result<Unit, ApiError> {
    out.sort_by(
        |x: &Artifact, y: &Artifact| {
            let yn = y.name.as_str();
            return x.name.as_str().cmp(&yn);
        },
    );
    for i in 0..out.len() {
        let n = out[i].name.as_str();
        if n.len() == 0 || n == "." || n == ".." || n.find("/") >= 0 || n.find("\\") >= 0 || i > 0 && out[i - 1].name.as_str() == n {
            return Err(ApiError::new(Code::VerificationFailed, format("an artifact is named '{}'", n).as_str()));
        }
    }
    return Ok(Unit {});
}
