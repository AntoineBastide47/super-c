// Compile-time rejection tests for std::wire: Secret<T>, raw pointers, function pointers,
// unions, and payload-enum derived Decode must all fail at compile time.
import tests::harness as h;

@test
fn wire_rejects_secret_pointers_fnptrs_and_unions_at_compile_time() {
    h::expect_build_err(
        "secret_field",
        M"(import std::crypto::secret as *;
import std::wire as wire;
import std::wire as *;

@derive(Encode)
struct Creds {
    pub token: Secret<u32>,
}

fn main() i32 {
    let c = Creds { token: Secret::<u32>::new(42) };
    let _ = wire::to_json(&c);
    return 0;
}
)",
        "Secret<u32>",
    );

    h::expect_build_err(
        "secret_direct",
        M"(import std::crypto::secret as *;
import std::wire as wire;
import std::wire as *;

extend Secret<u32> as Encode {}

fn main() i32 {
    let s = Secret::<u32>::new(7);
    let _ = wire::to_json(&s);
    return 0;
}
)",
        "Secret<T> cannot be encoded",
    );

    h::expect_build_err(
        "raw_ptr",
        M"(import std::wire as wire;
import std::wire as *;

@derive(Encode)
struct WithPtr {
    pub p: *const u8,
}

fn main() i32 {
    let w = WithPtr { p: null };
    let _ = wire::to_json(&w);
    return 0;
}
)",
        "does not satisfy a bound",
    );

    h::expect_build_err(
        "fn_ptr",
        M"(import std::wire as wire;
import std::wire as *;

@derive(Encode)
struct WithFn {
    pub cb: fn(i32) i32,
}

fn id(x: i32) i32 { return x; }

fn main() i32 {
    let w = WithFn { cb: id };
    let _ = wire::to_json(&w);
    return 0;
}
)",
        "does not satisfy a bound",
    );

    h::expect_build_err(
        "union_derive",
        M"(import std::wire as wire;
import std::wire as *;

@derive(Encode)
union RawBits {
    pub i: i32,
    pub f: f32,
}

fn main() i32 {
    let u = RawBits { i: 1 };
    let _ = wire::to_json(&u);
    return 0;
}
)",
        "unions cannot derive std::wire",
    );

    h::expect_build_err(
        "payload_enum_decode",
        M"(import std::wire as wire;
import std::wire as *;

@derive(Decode)
enum PayloadEnum {
    A(i32),
    B,
}

fn main() i32 {
    let _ = wire::from_json::<PayloadEnum>("\"B\"");
    return 0;
}
)",
        "payload enums",
    );
}
