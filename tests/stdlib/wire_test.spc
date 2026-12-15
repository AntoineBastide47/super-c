// End-to-end tests for std::wire reflection-derived JSON and binary wire codecs.
import std::wire as wire;
import std::wire as *;

@derive(Copy, Eq, Format, Encode, Decode)
enum Role {
    Admin,
    @reflect(rename = "member_user")
    Member,
    Guest,
}

@derive(Encode)
enum Event {
    Quit,
    Click(i32, i32),
    @reflect(rename = "msg")
    Message(String),
}

@derive(Eq, Encode, Decode)
struct Tag {
    pub id: u32,
    pub label: String,
}

@derive(Eq, Encode, Decode)
struct User {
    @reflect(rename = "user_name")
    pub name: String,
    pub age: u16,
    pub active: bool,
    pub role: Role,
    pub nickname: Option<String>,
    pub tags: Vector<Tag>,
    @reflect(default)
    pub score: i64,
    @reflect(skip)
    pub cached_flag: i32,
}

@test
fn wire_primitives_and_escaping_roundtrip() {
    assert_eq(wire::to_json(&true), String::from_str("true"));
    assert_eq(wire::to_json(&false), String::from_str("false"));
    assert_eq(wire::from_json::<bool>("  true \n").unwrap(), true);
    assert_eq(wire::from_json::<i32>("-12345").unwrap(), -12345);
    assert_eq(wire::from_json::<u64>("18446744073709551615").unwrap(), u64::MAX);

    let tricky = String::from_str("hello \"world\"\n\t\\/\x01");
    let js = wire::to_json(&tricky);
    assert_eq(js, String::from_str("\"hello \\\"world\\\"\\n\\t\\\\/\\u0001\""));
    let back = wire::from_json::<String>(&js).unwrap();
    assert_eq(back, tricky);

    // Surrogate pair \uD83D\uDE80 -> U+1F680 (UTF-8: F0 9F 9A 80).
    let rocket = wire::from_json::<String>("\"\\uD83D\\uDE80\"").unwrap();
    assert_eq(rocket.len(), 4);
    assert_eq(rocket.as_str().byte_at(0), 0xF0u8);
    assert_eq(rocket.as_str().byte_at(1), 0x9Fu8);
    assert_eq(rocket.as_str().byte_at(2), 0x9Au8);
    assert_eq(rocket.as_str().byte_at(3), 0x80u8);

    // Binary primitive round-trips.
    let f: f64 = 3.25;
    let fb = wire::to_bytes(&f);
    assert_eq(wire::from_bytes::<f64>(&fb).unwrap(), 3.25);

    let sb = wire::to_bytes(&tricky);
    assert_eq(wire::from_bytes::<String>(&sb).unwrap(), tricky);
}

@test
fn wire_struct_json_and_binary_roundtrip() {
    let mut tags = Vector::<Tag>::new();
    tags.push(Tag { id: 1, label: String::from_str("core") });
    tags.push(Tag { id: 2, label: String::from_str("wire") });

    let u = User {
        name: String::from_str("Alice"),
        age: 31,
        active: true,
        role: Member,
        nickname: Some(String::from_str("ali")),
        tags: tags,
        score: 99,
        cached_flag: 777,
    };

    let js = wire::to_json(&u);
    assert(js.as_str().contains("\"user_name\":\"Alice\""), "renamed field used");
    assert(js.as_str().contains("\"member_user\""), "renamed enum variant used");
    assert(!js.as_str().contains("cached_flag"), "skipped field omitted");

    let decoded = wire::from_json::<User>(&js).unwrap();
    assert_eq(decoded.name, u.name);
    assert_eq(decoded.age, 31);
    assert_eq(decoded.active, true);
    assert_eq(decoded.role, Member);
    assert_eq(decoded.nickname.as_ref().unwrap().as_str(), "ali");
    assert_eq(decoded.tags.len(), 2);
    assert_eq(decoded.tags[1].label, String::from_str("wire"));
    assert_eq(decoded.score, 99);
    assert_eq(decoded.cached_flag, 0);

    // Binary round-trip.
    let bin = wire::to_bytes(&u);
    let from_b = wire::from_bytes::<User>(&bin).unwrap();
    assert_eq(from_b.name, u.name);
    assert_eq(from_b.age, 31);
    assert_eq(from_b.role, Member);
    assert_eq(from_b.tags.len(), 2);
    assert_eq(from_b.tags[0].label, String::from_str("core"));
    assert_eq(from_b.score, 99);
    assert_eq(from_b.cached_flag, 0);
}

@test
fn wire_json_out_of_order_unknown_duplicate_and_default_fields() {
    // Out-of-order keys, unknown nested object skipped, duplicate owning String key (tests drop),
    // and omitted `@reflect(default)` field `score` -> 0.
    let raw = M"({
        "unknown_nested": [1, {"a": true, "b": null}],
        "role": "Admin",
        "user_name": "first_value_dropped",
        "user_name": "Bob",
        "tags": [],
        "nickname": null,
        "active": false,
        "age": 42
    })";
    let u = wire::from_json::<User>(raw).unwrap();
    assert_eq(u.name, String::from_str("Bob"));
    assert_eq(u.age, 42);
    assert_eq(u.active, false);
    assert_eq(u.role, Admin);
    assert(u.nickname.is_none(), "null decodes to None");
    assert_eq(u.score, 0);
    assert_eq(u.cached_flag, 0);
}

@test
fn wire_containers_and_payload_enums() {
    let ok_val: Result<i32, String> = Ok(42);
    let err_val: Result<i32, String> = Err(String::from_str("boom"));
    assert_eq(wire::to_json(&ok_val), String::from_str("{\"Ok\":42}"));
    assert_eq(wire::from_json::<Result<i32, String>>("{\"Ok\":42}").unwrap().unwrap(), 42);
    assert_eq(
        wire::from_bytes::<Result<i32, String>>(wire::to_bytes(&err_val).as_slice()).unwrap().unwrap_err(),
        String::from_str("boom"),
    );

    let boxed = Box::new(String::from_str("heap"));
    assert_eq(*wire::from_json::<Box<String>>(wire::to_json(&boxed).as_str()).unwrap(), String::from_str("heap"));
    assert_eq(*wire::from_bytes::<Box<String>>(wire::to_bytes(&boxed).as_slice()).unwrap(), String::from_str("heap"));

    let mut arr = Array::<i32, 3>::new();
    arr.set(0, 10);
    arr.set(1, 20);
    arr.set(2, 30);
    assert_eq(wire::to_json(&arr), String::from_str("[10,20,30]"));
    let arr2 = wire::from_json::<Array<i32, 3>>("[10,20,30]").unwrap();
    assert_eq(arr2[2], 30);
    let arr3 = wire::from_bytes::<Array<i32, 3>>(wire::to_bytes(&arr).as_slice()).unwrap();
    assert_eq(arr3[1], 20);

    // Payload enum encoding (unit, multi-payload, renamed single-payload).
    let ev_q = Event::Quit;
    let ev_c = Event::Click(3, 4);
    let ev_m = Event::Message(String::from_str("hi"));
    assert_eq(wire::to_json(&ev_q), String::from_str("\"Quit\""));
    assert_eq(wire::to_json(&ev_c), String::from_str("{\"Click\":[3,4]}"));
    assert_eq(wire::to_json(&ev_m), String::from_str("{\"msg\":\"hi\"}"));
}

@test
fn wire_error_paths_are_leak_free() {
    // Missing required field after allocating an owned String field (`user_name`) must drop cleanly.
    let missing = wire::from_json::<User>("{\"user_name\":\"AllocatedThenDropped\",\"age\":10}");
    assert(missing.is_err(), "missing fields fail");
    assert_eq(missing.unwrap_err().kind, MissingField);

    // Syntax error partway through object after allocating an owned String field.
    let bad_mid = wire::from_json::<User>("{\"user_name\":\"AllocatedThenBad\",\"age\":\"not_a_num\"}");
    assert(bad_mid.is_err(), "type mismatch fails");
    assert_eq(bad_mid.unwrap_err().kind, InvalidNumber);

    // Trailing garbage rejected.
    let trailing = wire::from_json::<i32>("123 456");
    assert_eq(trailing.unwrap_err().kind, TrailingData);

    // Truncated binary rejected cleanly without leaking already-decoded String fields.
    let mut partial = wire::to_bytes(&Tag { id: 9, label: String::from_str("long_owned_label") });
    partial.pop();
    let trunc = wire::from_bytes::<Tag>(&partial);
    assert_eq(trunc.unwrap_err().kind, UnexpectedEof);

    // Corrupt absurd vector length rejected before allocation.
    let bogus: [u8; 8] = [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x00u8, 0x00u8, 0x00u8, 0x00u8];
    let bad_vec = wire::from_bytes::<Vector<u8>>(bogus[0..]);
    assert_eq(bad_vec.unwrap_err().kind, UnexpectedEof);

    // Invalid UTF-8 in binary string rejected.
    let bad_utf8: [u8; 10] = [2u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0xFFu8, 0xFEu8];
    let bad_s = wire::from_bytes::<String>(bad_utf8[0..]);
    assert_eq(bad_s.unwrap_err().kind, InvalidUtf8);
}
