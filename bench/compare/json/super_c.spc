// Super-C side of the cross-parser JSON benchmark suite (bench/compare/json).
// Runs Stage 1 (1T and MT), TapeParser DOM, OnDemandParser, schema-specialized typed decode,
// direct-to-SoA decode, parallel NDJSON, nested escaped structs/DOM, and Dragonbox+SIMD serialize.
import std::collections::soa as soa;
import std::json as json;
import std::parallel::runtime as rt;
import std::platform::clock as clock;
import std::wire as wire;
import std::wire as *;
import stdio;
import stdlib;

@derive(Copy, Eq, Encode, Decode)
struct MetricPoint {
    pub id: u64,
    pub ts: u64,
    pub host_id: u32,
    pub val: f64,
    pub delta: f64,
    pub ok: bool,
}

@derive(Eq, Encode, Decode)
struct NestedMeta {
    pub tier: u64,
    pub region: String,
    pub active: bool,
}

@derive(Eq, Encode, Decode)
struct NestedRecord {
    pub id: u64,
    pub name: String,
    pub tags: Vector<String>,
    pub scores: Vector<u64>,
    pub meta: NestedMeta,
}

fn read_file_str(path: &String) String {
    let f = stdio::fopen(path.as_str(), "rb");
    if f == null {
        println("ERROR: failed to open {}", path);
        unsafe stdlib::exit(1);
    }
    let _ = unsafe stdio::fseek(f, 0, stdio::SEEK_END);
    let sz = unsafe stdio::ftell(f);
    let _ = unsafe stdio::fseek(f, 0, stdio::SEEK_SET);
    let n = sz as usize;
    let mut out = String::with_capacity(n);
    if n > 0 {
        let mut buf = Vector::<u8>::new();
        buf.resize_default(n);
        let got = unsafe stdio::fread(buf.as_mut_ptr(), 1, n, f);
        if got != n {
            println("ERROR: short read on {}", path);
            unsafe stdlib::exit(1);
        }
        out.push_str(unsafe str::from_raw(buf.as_ptr(), n));
    }
    let _ = unsafe stdio::fclose(f);
    return out;
}

fn env_str(name: str, fallback: str) String {
    let p = stdlib::getenv(name);
    if p == null {
        return String::from(fallback);
    }
    return String::from(unsafe str::from_cstr(p));
}

fn env_usize(name: str, fallback: usize) usize {
    let p = stdlib::getenv(name);
    if p == null {
        return fallback;
    }
    let got = unsafe stdlib::atoi(p);
    return if got > 0 {
        got as usize
    } else {
        fallback
    };
}

@always_inline
const fn metric_hash(id: u64, ts: u64, host_id: u32, val: f64, delta: f64, ok: bool) u64 {
    let v4 = ((val * 4.0) as i64) as u64;
    let d8 = ((delta * 8.0) as i64) as u64;
    let okb: u64 = if ok {
        1u64
    } else {
        0u64
    };
    return id ^ ts ^ host_id as u64 ^ v4 ^ d8 ^ okb;
}

const fn checksum_metrics_vec(v: &Vector<MetricPoint>) u64 {
    let mut sum: u64 = 0;
    for i in 0..v.len() {
        let m = *v.at(i);
        sum = sum.wrapping_add(metric_hash(m.id, m.ts, m.host_id, m.val, m.delta, m.ok));
    }
    return sum;
}

const fn checksum_metrics_soa(s: &soa::SoA<MetricPoint>) u64 {
    let mut sum: u64 = 0;
    let n = s.len();
    for i in 0..n {
        sum = sum.wrapping_add(metric_hash(s.id[i], s.ts[i], s.host_id[i], s.val[i], s.delta[i], s.ok[i]));
    }
    return sum;
}

@noinline
@cold
fn checksum_metrics_tape_fallback(obj: json::TapeObject) u64 {
    let mut id: u64 = 0;
    let mut ts: u64 = 0;
    let mut host_id: u32 = 0;
    let mut val: f64 = 0.0;
    let mut delta: f64 = 0.0;
    let mut ok = false;
    let mut it = obj.iter();
    while let Some((k, v)) = it.next() {
        if k == "id" {
            id = v.as_u64().unwrap();
        } else if k == "ts" {
            ts = v.as_u64().unwrap();
        } else if k == "host_id" {
            host_id = v.as_u64().unwrap() as u32;
        } else if k == "val" {
            val = v.as_f64().unwrap();
        } else if k == "delta" {
            delta = v.as_f64().unwrap();
        } else if k == "ok" {
            ok = v.as_bool().unwrap();
        }
    }
    return metric_hash(id, ts, host_id, val, delta, ok);
}

@noinline
fn checksum_metrics_tape(root: json::TapeRef) u64 {
    let mut sum: u64 = 0;
    let arr = root.as_array().unwrap();
    for elem in arr.iter() {
        let obj = elem.as_object().unwrap();
        let mut cur = obj.cursor();
        if let Some(id) = cur.try_match_key_u64("id") {
            if let Some(ts) = cur.try_match_key_u64("ts") {
                if let Some(host_id) = cur.try_match_key_u64("host_id") {
                    if let Some(val) = cur.try_match_key_f64("val") {
                        if let Some(delta) = cur.try_match_key_f64("delta") {
                            if let Some(ok) = cur.try_match_key_bool("ok") {
                                if likely(cur.is_done()) {
                                    sum = sum.wrapping_add(metric_hash(id, ts, host_id as u32, val, delta, ok));
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
        sum = sum.wrapping_add(checksum_metrics_tape_fallback(obj));
    }
    return sum;
}

const fn checksum_metrics_arena(root: json::ArenaValue) u64 {
    let mut sum: u64 = 0;
    let arr = root.as_array().unwrap();
    for elem in arr.iter() {
        let obj = elem.as_object().unwrap();
        let id = obj.get("id").unwrap().as_u64().unwrap();
        let ts = obj.get("ts").unwrap().as_u64().unwrap();
        let host_id = obj.get("host_id").unwrap().as_u64().unwrap() as u32;
        let val = obj.get("val").unwrap().as_f64().unwrap();
        let delta = obj.get("delta").unwrap().as_f64().unwrap();
        let ok = obj.get("ok").unwrap().as_bool().unwrap();
        sum = sum.wrapping_add(metric_hash(id, ts, host_id, val, delta, ok));
    }
    return sum;
}

@noinline
@cold
fn checksum_metrics_ondemand_fallback(
    cur: &mut json::OnDemandCursor,
    id: &mut u64,
    ts: &mut u64,
    host_id: &mut u32,
    val: &mut f64,
    delta: &mut f64,
    ok: &mut bool,
    after_field: bool,
) {
    if after_field {
        if !cur.try_consume_structural(b',') {
            cur.expect_structural(b'}').unwrap();
            return;
        }
    } else if cur.try_consume_structural(b'}') {
        return;
    }
    loop {
        let ks = cur.read_str_ref().unwrap();
        cur.expect_structural(b':').unwrap();
        if ks == "id" {
            *id = cur.read_u64().unwrap();
        } else if ks == "ts" {
            *ts = cur.read_u64().unwrap();
        } else if ks == "host_id" {
            *host_id = cur.read_u64().unwrap() as u32;
        } else if ks == "val" {
            *val = cur.read_f64().unwrap();
        } else if ks == "delta" {
            *delta = cur.read_f64().unwrap();
        } else if ks == "ok" {
            *ok = cur.read_bool().unwrap();
        } else {
            cur.skip_value().unwrap();
        }
        if !cur.try_consume_structural(b',') {
            break;
        }
    }
    cur.expect_structural(b'}').unwrap();
}

@noinline
fn checksum_metrics_ondemand(cur: &mut json::OnDemandCursor) u64 {
    let mut sum: u64 = 0;
    cur.expect_structural(b'[').unwrap();
    if cur.try_consume_structural(b']') {
        return 0;
    }
    loop {
        cur.expect_structural(b'{').unwrap();
        let mut id: u64 = 0;
        let mut ts: u64 = 0;
        let mut host_id: u32 = 0;
        let mut val: f64 = 0.0;
        let mut delta: f64 = 0.0;
        let mut ok = false;
        if likely(cur.try_match_key("id")) {
            id = cur.read_u64().unwrap();
            if likely(cur.try_match_comma_key("ts")) {
                ts = cur.read_u64().unwrap();
                if likely(cur.try_match_comma_key("host_id")) {
                    host_id = cur.read_u64().unwrap() as u32;
                    if likely(cur.try_match_comma_key("val")) {
                        val = cur.read_f64().unwrap();
                        if likely(cur.try_match_comma_key("delta")) {
                            delta = cur.read_f64().unwrap();
                            if likely(cur.try_match_comma_key("ok")) {
                                ok = cur.read_bool().unwrap();
                                if likely(cur.try_consume_structural(b'}')) {
                                    sum = sum.wrapping_add(metric_hash(id, ts, host_id, val, delta, ok));
                                    if likely(cur.try_consume_structural(b',')) {
                                        continue;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            checksum_metrics_ondemand_fallback(cur, &mut id, &mut ts, &mut host_id, &mut val, &mut delta, &mut ok, true);
        } else {
            checksum_metrics_ondemand_fallback(
                cur,
                &mut id,
                &mut ts,
                &mut host_id,
                &mut val,
                &mut delta,
                &mut ok,
                false,
            );
        }
        sum = sum.wrapping_add(metric_hash(id, ts, host_id, val, delta, ok));
        if !cur.try_consume_structural(b',') {
            break;
        }
    }
    cur.expect_structural(b']').unwrap();
    return sum;
}

@noinline
@cold
fn checksum_nested_meta_fallback(
    cur: &mut json::OnDemandCursor,
    tier: &mut u64,
    region_len: &mut u64,
    act: &mut u64,
    after_field: bool,
) {
    if after_field {
        if !cur.try_consume_structural(b',') {
            cur.expect_structural(b'}').unwrap();
            return;
        }
    } else if cur.try_consume_structural(b'}') {
        return;
    }
    loop {
        let mks = cur.read_str_ref().unwrap();
        cur.expect_structural(b':').unwrap();
        if mks == "tier" {
            *tier = cur.read_u64().unwrap();
        } else if mks == "region" {
            *region_len = cur.read_str_ref().unwrap().len() as u64;
        } else if mks == "active" {
            *act = if cur.read_bool().unwrap() {
                1u64
            } else {
                0u64
            };
        } else {
            cur.skip_value().unwrap();
        }
        if !cur.try_consume_structural(b',') {
            break;
        }
    }
    cur.expect_structural(b'}').unwrap();
}

@noinline
@cold
fn checksum_nested_ondemand_fallback(
    cur: &mut json::OnDemandCursor,
    id: &mut u64,
    name_len: &mut u64,
    tags_len: &mut u64,
    ssum: &mut u64,
    tier: &mut u64,
    region_len: &mut u64,
    act: &mut u64,
    after_field: bool,
) {
    if after_field {
        if !cur.try_consume_structural(b',') {
            cur.expect_structural(b'}').unwrap();
            return;
        }
    } else if cur.try_consume_structural(b'}') {
        return;
    }
    loop {
        let ks = cur.read_str_ref().unwrap();
        cur.expect_structural(b':').unwrap();
        if ks == "id" {
            *id = cur.read_u64().unwrap();
        } else if ks == "name" {
            *name_len = cur.read_str_ref().unwrap().len() as u64;
        } else if ks == "tags" {
            cur.expect_structural(b'[').unwrap();
            if !cur.try_consume_structural(b']') {
                loop {
                    cur.skip_value().unwrap();
                    *tags_len = tags_len.wrapping_add(1);
                    if !cur.try_consume_structural(b',') {
                        break;
                    }
                }
                cur.expect_structural(b']').unwrap();
            }
        } else if ks == "scores" {
            cur.expect_structural(b'[').unwrap();
            if !cur.try_consume_structural(b']') {
                loop {
                    *ssum = ssum.wrapping_add(cur.read_u64().unwrap());
                    if !cur.try_consume_structural(b',') {
                        break;
                    }
                }
                cur.expect_structural(b']').unwrap();
            }
        } else if ks == "meta" {
            cur.expect_structural(b'{').unwrap();
            checksum_nested_meta_fallback(cur, tier, region_len, act, false);
        } else {
            cur.skip_value().unwrap();
        }
        if !cur.try_consume_structural(b',') {
            break;
        }
    }
    cur.expect_structural(b'}').unwrap();
}

@noinline
fn checksum_nested_ondemand(cur: &mut json::OnDemandCursor) u64 {
    let mut sum: u64 = 0;
    cur.expect_structural(b'[').unwrap();
    if cur.try_consume_structural(b']') {
        return 0;
    }
    loop {
        cur.expect_structural(b'{').unwrap();
        let mut id: u64 = 0;
        let mut name_len: u64 = 0;
        let mut tags_len: u64 = 0;
        let mut ssum: u64 = 0;
        let mut tier: u64 = 0;
        let mut region_len: u64 = 0;
        let mut act: u64 = 0;
        if likely(cur.try_match_key("id")) {
            id = cur.read_u64().unwrap();
            if likely(cur.try_match_comma_key("name")) {
                name_len = cur.read_str_ref().unwrap().len() as u64;
                if likely(cur.try_match_comma_key("tags")) {
                    tags_len = cur.count_array_elements().unwrap() as u64;
                    if likely(cur.try_match_comma_key("scores")) {
                        cur.expect_structural(b'[').unwrap();
                        if !cur.try_consume_structural(b']') {
                            loop {
                                ssum = ssum.wrapping_add(cur.read_u64().unwrap());
                                if !cur.try_consume_structural(b',') {
                                    break;
                                }
                            }
                            cur.expect_structural(b']').unwrap();
                        }
                        if likely(cur.try_match_comma_key("meta")) {
                            cur.expect_structural(b'{').unwrap();
                            if likely(cur.try_match_key("tier")) {
                                tier = cur.read_u64().unwrap();
                                if likely(cur.try_match_comma_key("region")) {
                                    region_len = cur.read_str_ref().unwrap().len() as u64;
                                    if likely(cur.try_match_comma_key("active")) {
                                        act = if cur.read_bool().unwrap() {
                                            1u64
                                        } else {
                                            0u64
                                        };
                                        if likely(cur.try_consume_structural(b'}')) {
                                            if likely(cur.try_consume_structural(b'}')) {
                                                let h = id ^ name_len ^ tags_len ^ ssum ^ tier ^ region_len ^ act;
                                                sum = sum.wrapping_add(h);
                                                if likely(cur.try_consume_structural(b',')) {
                                                    continue;
                                                }
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            checksum_nested_meta_fallback(cur, &mut tier, &mut region_len, &mut act, true);
                        }
                    }
                }
            }
            checksum_nested_ondemand_fallback(
                cur,
                &mut id,
                &mut name_len,
                &mut tags_len,
                &mut ssum,
                &mut tier,
                &mut region_len,
                &mut act,
                true,
            );
        } else {
            checksum_nested_ondemand_fallback(
                cur,
                &mut id,
                &mut name_len,
                &mut tags_len,
                &mut ssum,
                &mut tier,
                &mut region_len,
                &mut act,
                false,
            );
        }
        let h = id ^ name_len ^ tags_len ^ ssum ^ tier ^ region_len ^ act;
        sum = sum.wrapping_add(h);
        if !cur.try_consume_structural(b',') {
            break;
        }
    }
    cur.expect_structural(b']').unwrap();
    return sum;
}

const fn checksum_nested_vec(v: &Vector<NestedRecord>) u64 {
    let mut sum: u64 = 0;
    for i in 0..v.len() {
        let r = v.at(i);
        let mut ssum: u64 = 0;
        for j in 0..r.scores.len() {
            ssum = ssum.wrapping_add(*r.scores.at(j));
        }
        let act: u64 = if r.meta.active {
            1u64
        } else {
            0u64
        };
        let h = r.id ^ r.name.len() as u64 ^ r.tags.len() as u64 ^ ssum ^ r.meta.tier ^ r.meta.region.len() as u64 ^ act;
        sum = sum.wrapping_add(h);
    }
    return sum;
}

@noinline
@cold
fn checksum_nested_tape_fallback(obj: json::TapeObject) u64 {
    let mut id: u64 = 0;
    let mut name_len: u64 = 0;
    let mut tags_len: u64 = 0;
    let mut ssum: u64 = 0;
    let mut tier: u64 = 0;
    let mut region_len: u64 = 0;
    let mut act: u64 = 0;
    let mut it = obj.iter();
    while let Some((k, v)) = it.next() {
        if k == "id" {
            id = v.as_u64().unwrap();
        } else if k == "name" {
            name_len = v.as_str().unwrap().len() as u64;
        } else if k == "tags" {
            tags_len = v.as_array().unwrap().len() as u64;
        } else if k == "scores" {
            for sv in v.as_array().unwrap().iter() {
                ssum = ssum.wrapping_add(sv.as_u64().unwrap());
            }
        } else if k == "meta" {
            for (mk, mv) in v.as_object().unwrap().iter() {
                if mk == "tier" {
                    tier = mv.as_u64().unwrap();
                } else if mk == "region" {
                    region_len = mv.as_str().unwrap().len() as u64;
                } else if mk == "active" {
                    act = if mv.as_bool().unwrap() {
                        1u64
                    } else {
                        0u64
                    };
                }
            }
        }
    }
    return id ^ name_len ^ tags_len ^ ssum ^ tier ^ region_len ^ act;
}

@noinline
fn checksum_nested_tape(root: json::TapeRef) u64 {
    let mut sum: u64 = 0;
    let arr = root.as_array().unwrap();
    for elem in arr.iter() {
        let obj = elem.as_object().unwrap();
        let mut cur = obj.cursor();
        if let Some(id) = cur.try_match_key_u64("id") {
            if let Some(v_name) = cur.try_match_key("name") {
                if let Some(v_tags) = cur.try_match_key("tags") {
                    if let Some(v_scores) = cur.try_match_key("scores") {
                        if let Some(v_meta) = cur.try_match_key("meta") {
                            if likely(cur.is_done()) {
                                let name_len = v_name.as_str().unwrap().len() as u64;
                                let tags_len = v_tags.as_array().unwrap().len() as u64;
                                let mut ssum: u64 = 0;
                                for sv in v_scores.as_array().unwrap().iter() {
                                    ssum = ssum.wrapping_add(sv.as_u64().unwrap());
                                }
                                let meta_obj = v_meta.as_object().unwrap();
                                let mut mcur = meta_obj.cursor();
                                if let Some(tier) = mcur.try_match_key_u64("tier") {
                                    if let Some(v_reg) = mcur.try_match_key("region") {
                                        if let Some(act_b) = mcur.try_match_key_bool("active") {
                                            if likely(mcur.is_done()) {
                                                let region_len = v_reg.as_str().unwrap().len() as u64;
                                                let act: u64 = if act_b {
                                                    1u64
                                                } else {
                                                    0u64
                                                };
                                                sum = sum.wrapping_add(
                                                    id ^ name_len ^ tags_len ^ ssum ^ tier ^ region_len ^ act,
                                                );
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        sum = sum.wrapping_add(checksum_nested_tape_fallback(obj));
    }
    return sum;
}

const fn checksum_nested_arena(root: json::ArenaValue) u64 {
    let mut sum: u64 = 0;
    let arr = root.as_array().unwrap();
    for elem in arr.iter() {
        let obj = elem.as_object().unwrap();
        let id = obj.get("id").unwrap().as_u64().unwrap();
        let name = obj.get("name").unwrap().as_str().unwrap();
        let tags = obj.get("tags").unwrap().as_array().unwrap();
        let scores = obj.get("scores").unwrap().as_array().unwrap();
        let mut ssum: u64 = 0;
        for sc in scores.iter() {
            ssum = ssum.wrapping_add(sc.as_u64().unwrap());
        }
        let meta = obj.get("meta").unwrap().as_object().unwrap();
        let tier = meta.get("tier").unwrap().as_u64().unwrap();
        let reg = meta.get("region").unwrap().as_str().unwrap();
        let act: u64 = if meta.get("active").unwrap().as_bool().unwrap() {
            1u64
        } else {
            0u64
        };
        sum = sum.wrapping_add(id ^ name.len() as u64 ^ tags.len() as u64 ^ ssum ^ tier ^ reg.len() as u64 ^ act);
    }
    return sum;
}

@always_inline
const fn round_micro(v: f64) u64 {
    let scaled = v * 1000000.0 + if v >= 0.0 {
        0.5
    } else {
        -0.5
    };
    return (scaled as i64) as u64;
}

const fn checksum_geo_tape(root: json::TapeRef) u64 {
    let mut sum: u64 = 0;
    let feats = root.get("features").unwrap().as_array().unwrap();
    for feat in feats.iter() {
        let coords = feat.get("geometry").unwrap().get("coordinates").unwrap().as_array().unwrap();
        for ring in coords.iter() {
            let rarr = ring.as_array().unwrap();
            for pt in rarr.iter() {
                let pa = pt.as_array().unwrap();
                let mut pit = pa.iter();
                let lon = pit.next().unwrap().as_f64().unwrap();
                let lat = pit.next().unwrap().as_f64().unwrap();
                sum = sum.wrapping_add(round_micro(lon) ^ round_micro(lat));
            }
        }
    }
    return sum;
}

const fn checksum_geo_arena(root: json::ArenaValue) u64 {
    let mut sum: u64 = 0;
    let feats = root.get("features").unwrap().as_array().unwrap();
    for feat in feats.iter() {
        let coords = feat.get("geometry").unwrap().get("coordinates").unwrap().as_array().unwrap();
        for ring in coords.iter() {
            let rarr = ring.as_array().unwrap();
            for pt in rarr.iter() {
                let pa = pt.as_array().unwrap();
                let lon = pa.at(0).unwrap().as_f64().unwrap();
                let lat = pa.at(1).unwrap().as_f64().unwrap();
                sum = sum.wrapping_add(round_micro(lon) ^ round_micro(lat));
            }
        }
    }
    return sum;
}

@noinline
@cold
const fn checksum_social_tape_fallback(obj: json::TapeObject) u64 {
    let id = obj.get("id").unwrap().as_u64().unwrap();
    let txt = obj.get("text").unwrap().as_str().unwrap();
    let rt_cnt = obj.get("retweet_count").unwrap().as_u64().unwrap();
    let usr = obj.get("user").unwrap().as_object().unwrap();
    let ver: u64 = if usr.get("verified").unwrap().as_bool().unwrap() {
        1u64
    } else {
        0u64
    };
    let rep: u64 = switch obj.get("in_reply_to") {
        Some(v) => v.as_u64().unwrap(),
        None => 0u64,
    };
    return id ^ txt.len() as u64 ^ rt_cnt ^ ver ^ rep;
}

const fn checksum_social_tape(root: json::TapeRef) u64 {
    let mut sum: u64 = 0;
    let statuses = root.get("statuses").unwrap().as_array().unwrap();
    for st in statuses.iter() {
        let obj = st.as_object().unwrap();
        let mut cur = obj.cursor();
        if let Some(id) = cur.try_match_key_u64("id") {
            if let Some(v_txt) = cur.try_match_key("text") {
                if let Some(_) = cur.try_match_key("lang") {
                    if let Some(v_usr) = cur.try_match_key("user") {
                        if let Some(rt_cnt) = cur.try_match_key_u64("retweet_count") {
                            let rep: u64 = if cur.is_done() {
                                0u64
                            } else if let Some(r) = cur.try_match_key_u64("in_reply_to") {
                                r
                            } else {
                                sum = sum.wrapping_add(checksum_social_tape_fallback(obj));
                                continue;
                            };
                            if likely(cur.is_done()) {
                                let txt = v_txt.as_str().unwrap();
                                let usr = v_usr.as_object().unwrap();
                                let ver: u64 = if usr.get_fast("verified").unwrap().as_bool().unwrap() {
                                    1u64
                                } else {
                                    0u64
                                };
                                sum = sum.wrapping_add(id ^ txt.len() as u64 ^ rt_cnt ^ ver ^ rep);
                                continue;
                            }
                        }
                    }
                }
            }
        }
        sum = sum.wrapping_add(checksum_social_tape_fallback(obj));
    }
    return sum;
}

const fn checksum_social_arena(root: json::ArenaValue) u64 {
    let mut sum: u64 = 0;
    let statuses = root.get("statuses").unwrap().as_array().unwrap();
    for st in statuses.iter() {
        let obj = st.as_object().unwrap();
        let id = obj.get("id").unwrap().as_u64().unwrap();
        let txt = obj.get("text").unwrap().as_str().unwrap();
        let rt_cnt = obj.get("retweet_count").unwrap().as_u64().unwrap();
        let usr = obj.get("user").unwrap().as_object().unwrap();
        let ver: u64 = if usr.get("verified").unwrap().as_bool().unwrap() {
            1u64
        } else {
            0u64
        };
        let rep: u64 = switch obj.get("in_reply_to") {
            Some(v) => v.as_u64().unwrap(),
            None => 0u64,
        };
        sum = sum.wrapping_add(id ^ txt.len() as u64 ^ rt_cnt ^ ver ^ rep);
    }
    return sum;
}

@noinline
@cold
const fn checksum_catalog_tape_fallback(ev: json::TapeObject, klen: u64) u64 {
    let id = ev.get("id").unwrap().as_u64().unwrap();
    let seats = ev.get("seats").unwrap().as_array().unwrap().len() as u64;
    let act: u64 = if ev.get("active").unwrap().as_bool().unwrap() {
        1u64
    } else {
        0u64
    };
    let name = ev.get("name").unwrap().as_str().unwrap();
    return id ^ seats ^ act ^ name.len() as u64 ^ klen;
}

const fn checksum_catalog_tape(root: json::TapeRef) u64 {
    let mut sum: u64 = 0;
    let events = root.get("events").unwrap().as_object().unwrap();
    let mut it = events.iter();
    while let Some((k, v)) = it.next() {
        let ev = v.as_object().unwrap();
        let mut cur = ev.cursor();
        if let Some(id) = cur.try_match_key_u64("id") {
            if let Some(v_name) = cur.try_match_key("name") {
                if let Some(v_seats) = cur.try_match_key("seats") {
                    if let Some(act_b) = cur.try_match_key_bool("active") {
                        let name = v_name.as_str().unwrap();
                        let seats = v_seats.as_array().unwrap().len() as u64;
                        let act: u64 = if act_b {
                            1u64
                        } else {
                            0u64
                        };
                        sum = sum.wrapping_add(id ^ seats ^ act ^ name.len() as u64 ^ k.len() as u64);
                        continue;
                    }
                }
            }
        }
        sum = sum.wrapping_add(checksum_catalog_tape_fallback(ev, k.len() as u64));
    }
    return sum;
}

const fn checksum_catalog_arena(root: json::ArenaValue) u64 {
    let mut sum: u64 = 0;
    let events = root.get("events").unwrap().as_object().unwrap();
    let mut it = events.iter();
    while let Some((k, v)) = it.next() {
        let ev = v.as_object().unwrap();
        let id = ev.get("id").unwrap().as_u64().unwrap();
        let seats = ev.get("seats").unwrap().as_array().unwrap().len() as u64;
        let act: u64 = if ev.get("active").unwrap().as_bool().unwrap() {
            1u64
        } else {
            0u64
        };
        let name = ev.get("name").unwrap().as_str().unwrap();
        sum = sum.wrapping_add(id ^ seats ^ act ^ name.len() as u64 ^ k.len() as u64);
    }
    return sum;
}

fn report(workload: str, lane: str, bytes: usize, times: &mut Vector<f64>, checksum: u64) {
    times.sort();
    let n = times.len();
    let med_ns = *times.at(n / 2);
    let min_ns = *times.at(0);
    let med_ms = med_ns / 1_000_000.0;
    let min_ms = min_ns / 1_000_000.0;
    let med_mbs = bytes as f64 / (med_ns / 1000.0);
    let max_mbs = bytes as f64 / (min_ns / 1000.0);
    println("{} {} {} {} {} {} {}", workload, lane, med_ms, min_ms, med_mbs, max_mbs, checksum);
}

fn run_mem_lane(
    spec: str,
    p_metrics: &String,
    p_nested: &String,
    p_ndjson: &String,
    p_geo: &String,
    p_social: &String,
    p_catalog: &String,
) i32 {
    if spec == "metrics:superc-ondemand" {
        let src = read_file_str(p_metrics);
        let pad = json::PaddedBuf::from_str(&src);
        let mut odp = json::OnDemandParser::with_capacity(src.len());
        let mut cur = odp.iterate_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        let c = checksum_metrics_ondemand(&mut cur);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-typed" {
        let src = read_file_str(p_metrics);
        let items = wire::from_json::<Vector<MetricPoint>>(&src).unwrap();
        let c = checksum_metrics_vec(&items);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-soa" {
        let src = read_file_str(p_metrics);
        let soa = json::from_json_soa::<MetricPoint>(&src).unwrap();
        let c = checksum_metrics_soa(&soa);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-tape" {
        let src = read_file_str(p_metrics);
        let pad = json::PaddedBuf::from_str(&src);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        let c = checksum_metrics_tape(root);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-arena-dom" {
        let src = read_file_str(p_metrics);
        let doc = json::parse_value_arena(&src).unwrap();
        let c = checksum_metrics_arena(doc.root());
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-array-mt" {
        let src = read_file_str(p_metrics);
        let items = json::parse_json_array_parallel::<MetricPoint>(&src).unwrap();
        let c = checksum_metrics_vec(&items);
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "metrics:superc-array-mt-reduce" {
        let src = read_file_str(p_metrics);
        let c = json::reduce_json_array_parallel::<MetricPoint, u64, _, _, _>(
            &src,
            || 0u64,
            |m: &MetricPoint, acc: &mut u64| {
                *acc = acc.wrapping_add(metric_hash(m.id, m.ts, m.host_id, m.val, m.delta, m.ok));
            },
            |a: u64, b: u64| a.wrapping_add(b),
        ).unwrap();
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "nested:superc-ondemand" {
        let src = read_file_str(p_nested);
        let pad = json::PaddedBuf::from_str(&src);
        let mut odp = json::OnDemandParser::with_capacity(src.len());
        let mut cur = odp.iterate_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        let c = checksum_nested_ondemand(&mut cur);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "nested:superc-typed" {
        let src = read_file_str(p_nested);
        let recs = wire::from_json::<Vector<NestedRecord>>(&src).unwrap();
        let c = checksum_nested_vec(&recs);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "nested:superc-tape" {
        let src = read_file_str(p_nested);
        let pad = json::PaddedBuf::from_str(&src);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        let c = checksum_nested_tape(root);
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "ndjson:superc-ndjson-mt" {
        let src = read_file_str(p_ndjson);
        let items = json::parse_ndjson_parallel::<MetricPoint>(&src).unwrap();
        let c = checksum_metrics_vec(&items);
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "ndjson:superc-ndjson-mt-reduce" {
        let src = read_file_str(p_ndjson);
        let c = json::reduce_ndjson_parallel::<MetricPoint, u64, _, _, _>(
            &src,
            || 0u64,
            |m: &MetricPoint, acc: &mut u64| {
                *acc = acc.wrapping_add(metric_hash(m.id, m.ts, m.host_id, m.val, m.delta, m.ok));
            },
            |a: u64, b: u64| a.wrapping_add(b),
        ).unwrap();
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "serialize:superc-serialize" {
        let src = read_file_str(p_metrics);
        let items = wire::from_json::<Vector<MetricPoint>>(&src).unwrap();
        let out = wire::to_json(&items);
        assert(out.len() != 0, "serialize");
        return 0;
    }
    if spec == "serialize:superc-serialize-mt" {
        let src = read_file_str(p_metrics);
        let items = wire::from_json::<Vector<MetricPoint>>(&src).unwrap();
        let out = json::to_json_parallel(&items);
        assert(out.len() != 0, "serialize-mt");
        rt::shutdown();
        return 0;
    }
    if spec == "serialize:superc-arena-serialize" {
        let src = read_file_str(p_metrics);
        let doc = json::parse_value_arena(&src).unwrap();
        let out = doc.to_string();
        assert(out.len() != 0, "arena-serialize");
        return 0;
    }
    if spec == "serialize:superc-tape-serialize" {
        let src = read_file_str(p_metrics);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse(&src).unwrap();
        let mut out = String::with_capacity(src.len());
        root.dump_into(&mut out);
        assert(out.len() != 0, "tape-serialize");
        return 0;
    }
    if spec == "serialize:superc-pretty" {
        let src = read_file_str(p_metrics);
        let items = wire::from_json::<Vector<MetricPoint>>(&src).unwrap();
        let out = wire::to_json_pretty(&items, 2);
        assert(out.len() != 0, "pretty");
        return 0;
    }
    if spec == "nested:superc-arena-dom" {
        let src = read_file_str(p_nested);
        let doc = json::parse_value_arena(&src).unwrap();
        let c = checksum_nested_arena(doc.root());
        assert(c != 0, "checksum");
        return 0;
    }
    if spec == "metrics:superc-array-arena-mt" {
        let src = read_file_str(p_metrics);
        let docs = json::parse_json_array_arena_parallel(&src).unwrap();
        let mut c: u64 = 0;
        for i in 0..docs.len() {
            c = c.wrapping_add(checksum_metrics_arena(docs[i].root()));
        }
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "ndjson:superc-jsonl-arena-mt" {
        let src = read_file_str(p_ndjson);
        let docs = json::parse_jsonl_arena_parallel(&src).unwrap();
        let mut c: u64 = 0;
        for i in 0..docs.len() {
            c = c.wrapping_add(checksum_metrics_arena(docs[i].root()));
        }
        assert(c != 0, "checksum");
        rt::shutdown();
        return 0;
    }
    if spec == "geo_floats:superc-tape" {
        let src = read_file_str(p_geo);
        let pad = json::PaddedBuf::from_str(&src);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        assert(checksum_geo_tape(root) != 0, "checksum");
        return 0;
    }
    if spec == "geo_floats:superc-arena-dom" {
        let src = read_file_str(p_geo);
        let doc = json::parse_value_arena(&src).unwrap();
        assert(checksum_geo_arena(doc.root()) != 0, "checksum");
        return 0;
    }
    if spec == "social_utf8:superc-tape" {
        let src = read_file_str(p_social);
        let pad = json::PaddedBuf::from_str(&src);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        assert(checksum_social_tape(root) != 0, "checksum");
        return 0;
    }
    if spec == "social_utf8:superc-arena-dom" {
        let src = read_file_str(p_social);
        let doc = json::parse_value_arena(&src).unwrap();
        assert(checksum_social_arena(doc.root()) != 0, "checksum");
        return 0;
    }
    if spec == "catalog_pretty:superc-tape" {
        let src = read_file_str(p_catalog);
        let pad = json::PaddedBuf::from_str(&src);
        let mut tp = json::TapeParser::with_capacity(src.len());
        let root = tp.parse_padded(json::PaddedSlice::from_buf(&pad), true).unwrap();
        assert(checksum_catalog_tape(root) != 0, "checksum");
        return 0;
    }
    if spec == "catalog_pretty:superc-arena-dom" {
        let src = read_file_str(p_catalog);
        let doc = json::parse_value_arena(&src).unwrap();
        assert(checksum_catalog_arena(doc.root()) != 0, "checksum");
        return 0;
    }
    return 2;
}

fn main() i32 {
    let dir = env_str("SC_JSON_DIR", ".");
    let warmup = env_usize("WARMUP", 3);
    let iters = env_usize("ITERS", 25);

    let mut p_metrics = String::from(&dir);
    p_metrics.push_str("/metrics.json");
    let mut p_nested = String::from(&dir);
    p_nested.push_str("/nested.json");
    let mut p_ndjson = String::from(&dir);
    p_ndjson.push_str("/ndjson.jsonl");
    let mut p_geo = String::from(&dir);
    p_geo.push_str("/geo_floats.json");
    let mut p_social = String::from(&dir);
    p_social.push_str("/social_utf8.json");
    let mut p_catalog = String::from(&dir);
    p_catalog.push_str("/catalog_pretty.json");

    let mem_lane = env_str("SC_MEM_LANE", "");
    if mem_lane.len() != 0 {
        return run_mem_lane(&mem_lane, &p_metrics, &p_nested, &p_ndjson, &p_geo, &p_social, &p_catalog);
    }

    let metrics_src = read_file_str(&p_metrics);
    let nested_src = read_file_str(&p_nested);
    let ndjson_src = read_file_str(&p_ndjson);
    let geo_src = read_file_str(&p_geo);
    let social_src = read_file_str(&p_social);
    let catalog_src = read_file_str(&p_catalog);

    let metrics_pad = json::PaddedBuf::from_str(&metrics_src);
    let nested_pad = json::PaddedBuf::from_str(&nested_src);

    // Run all single-threaded lanes before initializing the parallel worker pool so background
    // worker threads never contend with or demote 1T timing loops on heterogeneous cores.
    // 1. Stage 1 SIMD indexing (1T) on metrics.json
    {
        let mut idx = json::Stage1Index::with_capacity(metrics_src.len() / 2);
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut tok_count: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let err = json::index_buf(&metrics_pad, true, &mut idx);
            let t1 = clock::monotonic_ns();
            assert(err == json::Stage1Error::Ok, "stage1 1t failed");
            tok_count = idx.len() as u64;
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("stage1", "superc-stage1-1t", metrics_src.len(), &mut times, tok_count);
    }

    // 2. metrics (1T): TapeParser, OnDemandParser, Typed, SoA, Mutable Arena DOM
    {
        let mut tp = json::TapeParser::with_capacity(metrics_src.len());
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let root = tp.parse_padded(json::PaddedSlice::from_buf(&metrics_pad), true).unwrap();
            csum = checksum_metrics_tape(root);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-tape", metrics_src.len(), &mut times, csum);

        let mut odp = json::OnDemandParser::with_capacity(metrics_src.len());
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let mut cur = odp.iterate_padded(json::PaddedSlice::from_buf(&metrics_pad), true).unwrap();
            csum = checksum_metrics_ondemand(&mut cur);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-ondemand", metrics_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let items = wire::from_json::<Vector<MetricPoint>>(&metrics_src).unwrap();
            csum = checksum_metrics_vec(&items);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-typed", metrics_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let soa = json::from_json_soa::<MetricPoint>(&metrics_src).unwrap();
            csum = checksum_metrics_soa(&soa);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-soa", metrics_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let doc = json::parse_value_arena(&metrics_src).unwrap();
            csum = checksum_metrics_arena(doc.root());
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-arena-dom", metrics_src.len(), &mut times, csum);
    }

    // 3. nested (1T): TapeParser DOM + OnDemand + Typed nested struct decode + Mutable Arena DOM
    {
        let mut tp = json::TapeParser::with_capacity(nested_src.len());
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let root = tp.parse_padded(json::PaddedSlice::from_buf(&nested_pad), true).unwrap();
            csum = checksum_nested_tape(root);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("nested", "superc-tape", nested_src.len(), &mut times, csum);

        let mut odp = json::OnDemandParser::with_capacity(nested_src.len());
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let mut cur = odp.iterate_padded(json::PaddedSlice::from_buf(&nested_pad), true).unwrap();
            csum = checksum_nested_ondemand(&mut cur);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("nested", "superc-ondemand", nested_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let recs = wire::from_json::<Vector<NestedRecord>>(&nested_src).unwrap();
            csum = checksum_nested_vec(&recs);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("nested", "superc-typed", nested_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let doc = json::parse_value_arena(&nested_src).unwrap();
            csum = checksum_nested_arena(doc.root());
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("nested", "superc-arena-dom", nested_src.len(), &mut times, csum);
    }

    // 4. serialize (1T): typed, Arena DOM, Tape DOM, and single-pass pretty-print
    {
        let items = wire::from_json::<Vector<MetricPoint>>(&metrics_src).unwrap();
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut out_len: usize = 0;
        let mut last_out = String::new();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let out = wire::to_json(&items);
            let t1 = clock::monotonic_ns();
            out_len = out.len();
            if r + 1 == warmup + iters {
                last_out = out;
            }
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        let check_items = wire::from_json::<Vector<MetricPoint>>(&last_out).unwrap();
        let csum = checksum_metrics_vec(&check_items);
        report("serialize", "superc-serialize", out_len, &mut times, csum);

        let adoc = json::parse_value_arena(&metrics_src).unwrap();
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let out = adoc.to_string();
            let t1 = clock::monotonic_ns();
            out_len = out.len();
            if r + 1 == warmup + iters {
                last_out = out;
            }
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        let check_arena = wire::from_json::<Vector<MetricPoint>>(&last_out).unwrap();
        report("serialize", "superc-arena-serialize", out_len, &mut times, checksum_metrics_vec(&check_arena));

        let mut tp_ser = json::TapeParser::with_capacity(metrics_src.len());
        let tref_ser = tp_ser.parse(&metrics_src).unwrap();
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let mut out = String::with_capacity(metrics_src.len());
            tref_ser.dump_into(&mut out);
            let t1 = clock::monotonic_ns();
            out_len = out.len();
            if r + 1 == warmup + iters {
                last_out = out;
            }
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        let check_tape = wire::from_json::<Vector<MetricPoint>>(&last_out).unwrap();
        report("serialize", "superc-tape-serialize", out_len, &mut times, checksum_metrics_vec(&check_tape));

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let out = wire::to_json_pretty(&items, 2);
            let t1 = clock::monotonic_ns();
            out_len = out.len();
            if r + 1 == warmup + iters {
                last_out = out;
            }
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        let check_pretty = wire::from_json::<Vector<MetricPoint>>(&last_out).unwrap();
        report("serialize", "superc-pretty", out_len, &mut times, checksum_metrics_vec(&check_pretty));
    }

    // 5. Real-world stress corpora (1T): geo_floats, social_utf8, catalog_pretty
    {
        let geo_pad = json::PaddedBuf::from_str(&geo_src);
        let mut tp = json::TapeParser::with_capacity(geo_src.len());
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let root = tp.parse_padded(json::PaddedSlice::from_buf(&geo_pad), true).unwrap();
            csum = checksum_geo_tape(root);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("geo_floats", "superc-tape", geo_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let doc = json::parse_value_arena(&geo_src).unwrap();
            csum = checksum_geo_arena(doc.root());
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("geo_floats", "superc-arena-dom", geo_src.len(), &mut times, csum);
    }

    {
        let social_pad = json::PaddedBuf::from_str(&social_src);
        let mut tp = json::TapeParser::with_capacity(social_src.len());
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let root = tp.parse_padded(json::PaddedSlice::from_buf(&social_pad), true).unwrap();
            csum = checksum_social_tape(root);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("social_utf8", "superc-tape", social_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let doc = json::parse_value_arena(&social_src).unwrap();
            csum = checksum_social_arena(doc.root());
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("social_utf8", "superc-arena-dom", social_src.len(), &mut times, csum);
    }

    {
        let catalog_pad = json::PaddedBuf::from_str(&catalog_src);
        let mut tp = json::TapeParser::with_capacity(catalog_src.len());
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let root = tp.parse_padded(json::PaddedSlice::from_buf(&catalog_pad), true).unwrap();
            csum = checksum_catalog_tape(root);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("catalog_pretty", "superc-tape", catalog_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let doc = json::parse_value_arena(&catalog_src).unwrap();
            csum = checksum_catalog_arena(doc.root());
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("catalog_pretty", "superc-arena-dom", catalog_src.len(), &mut times, csum);
    }

    // 6. Multi-threaded lanes (stage1-mt, metrics array-mt*, ndjson-mt*, serialize-mt)
    {
        let mut idx = json::Stage1Index::with_capacity(metrics_src.len() / 2);
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut tok_count: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let err = json::index_parallel(json::PaddedSlice::from_buf(&metrics_pad), true, &mut idx);
            let t1 = clock::monotonic_ns();
            assert(err == json::Stage1Error::Ok, "stage1 mt failed");
            tok_count = idx.len() as u64;
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("stage1", "superc-stage1-mt", metrics_src.len(), &mut times, tok_count);
    }

    {
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let items = json::parse_json_array_parallel::<MetricPoint>(&metrics_src).unwrap();
            csum = checksum_metrics_vec(&items);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-array-mt", metrics_src.len(), &mut times, csum);

        let mut arr_buf = Vector::<MetricPoint>::new();
        let mut arr_scratch = json::ArrayParallelScratch::<MetricPoint>::new();
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            json::parse_json_array_parallel_with_scratch::<MetricPoint>(&metrics_src, &mut arr_buf, &mut arr_scratch).unwrap();
            csum = checksum_metrics_vec(&arr_buf);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-array-mt-reuse", metrics_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            csum = json::reduce_json_array_parallel::<MetricPoint, u64, _, _, _>(
                &metrics_src,
                || 0u64,
                |m: &MetricPoint, acc: &mut u64| {
                    *acc = acc.wrapping_add(metric_hash(m.id, m.ts, m.host_id, m.val, m.delta, m.ok));
                },
                |a: u64, b: u64| a.wrapping_add(b),
            ).unwrap();
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-array-mt-reduce", metrics_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let docs = json::parse_json_array_arena_parallel(&metrics_src).unwrap();
            let mut s: u64 = 0;
            for c in 0..docs.len() {
                s = s.wrapping_add(checksum_metrics_arena(docs[c].root()));
            }
            csum = s;
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("metrics", "superc-array-arena-mt", metrics_src.len(), &mut times, csum);
    }

    {
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut csum: u64 = 0;
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let items = json::parse_ndjson_parallel::<MetricPoint>(&ndjson_src).unwrap();
            csum = checksum_metrics_vec(&items);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("ndjson", "superc-ndjson-mt", ndjson_src.len(), &mut times, csum);

        let mut nd_buf = Vector::<MetricPoint>::new();
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            json::parse_ndjson_parallel_into::<MetricPoint>(&ndjson_src, &mut nd_buf).unwrap();
            csum = checksum_metrics_vec(&nd_buf);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("ndjson", "superc-ndjson-mt-reuse", ndjson_src.len(), &mut times, csum);

        let mut nd_scratch = json::NdjsonParallelScratch::<MetricPoint>::new();
        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            json::parse_ndjson_parallel_with_scratch::<MetricPoint>(&ndjson_src, &mut nd_buf, &mut nd_scratch).unwrap();
            csum = checksum_metrics_vec(&nd_buf);
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("ndjson", "superc-ndjson-mt-scratch", ndjson_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            csum = json::reduce_ndjson_parallel::<MetricPoint, u64, _, _, _>(
                &ndjson_src,
                || 0u64,
                |m: &MetricPoint, acc: &mut u64| {
                    *acc = acc.wrapping_add(metric_hash(m.id, m.ts, m.host_id, m.val, m.delta, m.ok));
                },
                |a: u64, b: u64| a.wrapping_add(b),
            ).unwrap();
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("ndjson", "superc-ndjson-mt-reduce", ndjson_src.len(), &mut times, csum);

        times.clear_copy();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let docs = json::parse_jsonl_arena_parallel(&ndjson_src).unwrap();
            let mut s: u64 = 0;
            for c in 0..docs.len() {
                s = s.wrapping_add(checksum_metrics_arena(docs[c].root()));
            }
            csum = s;
            let t1 = clock::monotonic_ns();
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        report("ndjson", "superc-jsonl-arena-mt", ndjson_src.len(), &mut times, csum);
    }

    {
        let items = wire::from_json::<Vector<MetricPoint>>(&metrics_src).unwrap();
        let mut times = Vector::<f64>::with_capacity(iters);
        let mut out_len: usize = 0;
        let mut last_out = String::new();
        for r in 0..warmup + iters {
            let t0 = clock::monotonic_ns();
            let out = json::to_json_parallel(&items);
            let t1 = clock::monotonic_ns();
            out_len = out.len();
            if r + 1 == warmup + iters {
                last_out = out;
            }
            if r >= warmup {
                times.push((t1 - t0) as f64);
            }
        }
        let check_mt = wire::from_json::<Vector<MetricPoint>>(&last_out).unwrap();
        report("serialize", "superc-serialize-mt", out_len, &mut times, checksum_metrics_vec(&check_mt));
    }

    rt::shutdown();
    return 0;
}
