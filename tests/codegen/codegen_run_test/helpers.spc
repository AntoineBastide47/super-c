// Shared prelude snippet (`PRE`) and `exit_case` helper for `tests::codegen::codegen_run_test`.
import tests::harness as h;

pub(module) const PRE: str = "extern \"C\" { @noreturn fn exit(code: i32) void; fn putchar(c: i32) i32; }\n";

// `run_exit` as a case of batch `b`.
pub(module) fn exit_case(b: &mut h::ExitBatch, label: str, body: str, code: i32) {
    let mut src = String::from_str(PRE);
    src.push_str(body);
    b.add(label, &src, code);
}
