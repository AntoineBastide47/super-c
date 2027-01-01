// C/C++ side of the cross-parser JSON benchmark suite (bench/compare/json).
// Supports simdjson (DOM, On-Demand, Typed, NDJSON 1T & MT, builder serialize),
// Glaze (SIMD typed decode, NDJSON, serialize), and yyjson (immutable & mutable DOM, serialize)
// via compile-time feature macros so unavailable libraries are cleanly skipped.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

#ifdef HAS_SIMDJSON
#include <simdjson.h>
#endif

#ifdef HAS_GLAZE
#include <glaze/glaze.hpp>
#endif

#ifdef HAS_YYJSON
#include <yyjson.h>
#endif

struct MetricPoint {
    uint64_t id;
    uint64_t ts;
    uint32_t host_id;
    double val;
    double delta;
    bool ok;
};

struct NestedMeta {
    uint64_t tier;
    std::string region;
    bool active;
};

struct NestedRecord {
    uint64_t id;
    std::string name;
    std::vector<std::string> tags;
    std::vector<uint64_t> scores;
    NestedMeta meta;
};

static inline uint64_t metric_hash(const MetricPoint& m) {
    uint64_t v4 = static_cast<uint64_t>(static_cast<int64_t>(m.val * 4.0));
    uint64_t d8 = static_cast<uint64_t>(static_cast<int64_t>(m.delta * 8.0));
    uint64_t okb = m.ok ? 1ULL : 0ULL;
    return m.id ^ m.ts ^ static_cast<uint64_t>(m.host_id) ^ v4 ^ d8 ^ okb;
}

static uint64_t checksum_metrics(const std::vector<MetricPoint>& v) {
    uint64_t sum = 0;
    for (const auto& m : v) {
        sum += metric_hash(m);
    }
    return sum;
}

static uint64_t checksum_nested(const std::vector<NestedRecord>& recs) {
    uint64_t sum = 0;
    for (const auto& r : recs) {
        uint64_t ssum = 0;
        for (uint64_t s : r.scores) ssum += s;
        uint64_t act = r.meta.active ? 1ULL : 0ULL;
        sum += r.id ^ static_cast<uint64_t>(r.name.size()) ^ static_cast<uint64_t>(r.tags.size()) ^ ssum ^
               r.meta.tier ^ static_cast<uint64_t>(r.meta.region.size()) ^ act;
    }
    return sum;
}

static inline uint64_t round_micro(double v) {
    double scaled = v * 1000000.0 + (v >= 0.0 ? 0.5 : -0.5);
    return static_cast<uint64_t>(static_cast<int64_t>(scaled));
}

static std::string read_file(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) {
        std::cerr << "ERROR: cannot open " << path << "\n";
        std::exit(1);
    }
    auto sz = ifs.tellg();
    std::string out(static_cast<size_t>(sz), '\0');
    ifs.seekg(0);
    ifs.read(out.data(), sz);
    return out;
}

static size_t env_usize(const char* name, size_t fallback) {
    const char* s = std::getenv(name);
    if (!s || !*s) return fallback;
    size_t v = static_cast<size_t>(std::strtoull(s, nullptr, 10));
    return v == 0 ? fallback : v;
}

static void report(const char* workload, const char* lane, size_t bytes, std::vector<double>& times, uint64_t checksum) {
    std::sort(times.begin(), times.end());
    double med_ns = times[times.size() / 2];
    double min_ns = times[0];
    double med_ms = med_ns / 1e6;
    double min_ms = min_ns / 1e6;
    double med_mbs = static_cast<double>(bytes) / (med_ns / 1e3);
    double max_mbs = static_cast<double>(bytes) / (min_ns / 1e3);
    std::cout << workload << " " << lane << " " << std::fixed << std::setprecision(4)
              << med_ms << " " << min_ms << " " << std::setprecision(2)
              << med_mbs << " " << max_mbs << " " << checksum << "\n";
}

using Clock = std::chrono::steady_clock;

static inline double elapsed_ns(Clock::time_point t0, Clock::time_point t1) {
    return static_cast<double>(std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count());
}

#ifdef HAS_SIMDJSON
static std::vector<MetricPoint> simdjson_parse_metrics_vec(const simdjson::padded_string& pad) {
    simdjson::ondemand::parser parser;
    std::vector<MetricPoint> items;
    items.reserve(40000);
    auto doc = parser.iterate(pad);
    for (simdjson::ondemand::object obj : doc.get_array()) {
        MetricPoint m{};
        m.id = uint64_t(obj["id"]);
        m.ts = uint64_t(obj["ts"]);
        m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
        m.val = double(obj["val"]);
        m.delta = double(obj["delta"]);
        m.ok = bool(obj["ok"]);
        items.push_back(m);
    }
    return items;
}

static uint64_t simdjson_run_ndjson_mt(const std::string& ndjson_src) {
    unsigned hw = std::thread::hardware_concurrency();
    if (hw == 0) hw = 4;
    size_t n = ndjson_src.size();
    std::vector<size_t> bounds;
    bounds.push_back(0);
    for (unsigned t = 1; t < hw; ++t) {
        size_t approx = (n * t) / hw;
        size_t nl = ndjson_src.find('\n', approx);
        if (nl != std::string::npos && nl + 1 < n) {
            if (nl + 1 > bounds.back()) bounds.push_back(nl + 1);
        }
    }
    bounds.push_back(n);
    size_t nchunks = bounds.size() - 1;
    std::vector<std::vector<MetricPoint>> parts(nchunks);
    std::vector<std::thread> threads;
    threads.reserve(nchunks);
    for (size_t c = 0; c < nchunks; ++c) {
        threads.emplace_back([&, c]() {
            size_t s = bounds[c], e = bounds[c + 1];
            simdjson::padded_string chunk(ndjson_src.data() + s, e - s);
            simdjson::ondemand::parser parser;
            simdjson::ondemand::document_stream stream;
            auto err = parser.iterate_many(chunk).get(stream);
            if (err) return;
            auto& dst = parts[c];
            dst.reserve((e - s) / 64);
            for (auto doc : stream) {
                simdjson::ondemand::object obj = doc.get_object();
                MetricPoint m{};
                m.id = uint64_t(obj["id"]);
                m.ts = uint64_t(obj["ts"]);
                m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
                m.val = double(obj["val"]);
                m.delta = double(obj["delta"]);
                m.ok = bool(obj["ok"]);
                dst.push_back(m);
            }
        });
    }
    for (auto& th : threads) th.join();
    size_t total = 0;
    for (auto& p : parts) total += p.size();
    std::vector<MetricPoint> merged;
    merged.reserve(total);
    for (auto& p : parts) merged.insert(merged.end(), p.begin(), p.end());
    return checksum_metrics(merged);
}

static std::string simdjson_serialize_metrics(const std::vector<MetricPoint>& items, size_t& out_len) {
    simdjson::builder::string_builder sb(items.size() * 88);
    sb.start_array();
    for (size_t i = 0; i < items.size(); ++i) {
        if (i != 0) sb.append_comma();
        const MetricPoint& m = items[i];
        sb.append_raw("{\"id\":", 6);
        sb.append(m.id);
        sb.append_raw(",\"ts\":", 6);
        sb.append(m.ts);
        sb.append_raw(",\"host_id\":", 11);
        sb.append(m.host_id);
        sb.append_raw(",\"val\":", 7);
        sb.append(m.val);
        sb.append_raw(",\"delta\":", 9);
        sb.append(m.delta);
        sb.append_raw(",\"ok\":", 6);
        sb.append(m.ok);
        sb.end_object();
    }
    sb.end_array();
    std::string_view sv;
    auto err = sb.view().get(sv);
    if (err) {
        std::cerr << "simdjson serialize error\n";
        std::exit(1);
    }
    out_len = sv.size();
    return std::string(sv);
}
#endif

#ifdef HAS_GLAZE
static uint64_t glaze_checksum_ondemand_metrics(const std::string& src) {
    auto doc = glz::lazy_json(src);
    if (!doc) { std::cerr << "glaze lazy metrics error\n"; std::exit(1); }
    uint64_t sum = 0;
    for (auto&& obj : doc->root()) {
        MetricPoint m{};
        m.id = obj["id"].get<uint64_t>().value();
        m.ts = obj["ts"].get<uint64_t>().value();
        m.host_id = static_cast<uint32_t>(obj["host_id"].get<uint64_t>().value());
        m.val = obj["val"].get<double>().value();
        m.delta = obj["delta"].get<double>().value();
        m.ok = obj["ok"].get<bool>().value();
        sum += metric_hash(m);
    }
    return sum;
}

static uint64_t glaze_checksum_ondemand_nested(const std::string& src) {
    auto doc = glz::lazy_json(src);
    if (!doc) { std::cerr << "glaze lazy nested error\n"; std::exit(1); }
    uint64_t sum = 0;
    for (auto&& obj : doc->root()) {
        uint64_t id = obj["id"].get<uint64_t>().value();
        std::string name = obj["name"].get<std::string>().value();
        size_t ntags = 0;
        for (auto&& t : obj["tags"]) { (void)t; ++ntags; }
        uint64_t ssum = 0;
        for (auto&& sc : obj["scores"]) { ssum += sc.get<uint64_t>().value(); }
        auto meta = obj["meta"];
        uint64_t tier = meta["tier"].get<uint64_t>().value();
        std::string reg = meta["region"].get<std::string>().value();
        uint64_t act = meta["active"].get<bool>().value() ? 1ULL : 0ULL;
        sum += id ^ static_cast<uint64_t>(name.size()) ^ static_cast<uint64_t>(ntags) ^ ssum ^ tier ^
               static_cast<uint64_t>(reg.size()) ^ act;
    }
    return sum;
}

static uint64_t glaze_checksum_dom_metrics(const std::string& src) {
    glz::generic root;
    if (glz::read_json(root, src)) { std::cerr << "glaze dom error\n"; std::exit(1); }
    uint64_t sum = 0;
    for (const auto& elem : root.get_array()) {
        const auto& obj = elem.get_object();
        MetricPoint m{};
        m.id = static_cast<uint64_t>(obj.at("id").get_number());
        m.ts = static_cast<uint64_t>(obj.at("ts").get_number());
        m.host_id = static_cast<uint32_t>(obj.at("host_id").get_number());
        m.val = obj.at("val").get_number();
        m.delta = obj.at("delta").get_number();
        m.ok = obj.at("ok").get_boolean();
        sum += metric_hash(m);
    }
    return sum;
}

static uint64_t glaze_run_ndjson_mt(const std::string& ndjson_src) {
    unsigned hw = std::thread::hardware_concurrency();
    if (hw == 0) hw = 4;
    size_t n = ndjson_src.size();
    std::vector<size_t> bounds;
    bounds.push_back(0);
    for (unsigned t = 1; t < hw; ++t) {
        size_t approx = (n * t) / hw;
        size_t nl = ndjson_src.find('\n', approx);
        if (nl != std::string::npos && nl + 1 < n) {
            if (nl + 1 > bounds.back()) bounds.push_back(nl + 1);
        }
    }
    bounds.push_back(n);
    size_t nchunks = bounds.size() - 1;
    std::vector<std::vector<MetricPoint>> parts(nchunks);
    std::vector<std::thread> threads;
    threads.reserve(nchunks);
    for (size_t c = 0; c < nchunks; ++c) {
        threads.emplace_back([&, c]() {
            size_t s = bounds[c], e = bounds[c + 1];
            std::string_view chunk(ndjson_src.data() + s, e - s);
            auto ec = glz::read_ndjson(parts[c], chunk);
            if (ec) { std::cerr << "glaze ndjson mt error\n"; std::exit(1); }
        });
    }
    for (auto& th : threads) th.join();
    size_t total = 0;
    for (auto& p : parts) total += p.size();
    std::vector<MetricPoint> merged;
    merged.reserve(total);
    for (auto& p : parts) merged.insert(merged.end(), p.begin(), p.end());
    return checksum_metrics(merged);
}
#endif

#ifdef HAS_YYJSON
static uint64_t yyjson_checksum_metrics_root(yyjson_val* root) {
    uint64_t sum = 0;
    size_t idx, max;
    yyjson_val* obj;
    yyjson_arr_foreach(root, idx, max, obj) {
        MetricPoint m{};
        m.id = yyjson_get_uint(yyjson_obj_getn(obj, "id", 2));
        m.ts = yyjson_get_uint(yyjson_obj_getn(obj, "ts", 2));
        m.host_id = static_cast<uint32_t>(yyjson_get_uint(yyjson_obj_getn(obj, "host_id", 7)));
        m.val = yyjson_get_num(yyjson_obj_getn(obj, "val", 3));
        m.delta = yyjson_get_num(yyjson_obj_getn(obj, "delta", 5));
        m.ok = yyjson_get_bool(yyjson_obj_getn(obj, "ok", 2));
        sum += metric_hash(m);
    }
    return sum;
}

static uint64_t yyjson_checksum_mut_metrics_root(yyjson_mut_val* root) {
    uint64_t sum = 0;
    size_t idx, max;
    yyjson_mut_val* obj;
    yyjson_mut_arr_foreach(root, idx, max, obj) {
        MetricPoint m{};
        m.id = yyjson_mut_get_uint(yyjson_mut_obj_getn(obj, "id", 2));
        m.ts = yyjson_mut_get_uint(yyjson_mut_obj_getn(obj, "ts", 2));
        m.host_id = static_cast<uint32_t>(yyjson_mut_get_uint(yyjson_mut_obj_getn(obj, "host_id", 7)));
        m.val = yyjson_mut_get_num(yyjson_mut_obj_getn(obj, "val", 3));
        m.delta = yyjson_mut_get_num(yyjson_mut_obj_getn(obj, "delta", 5));
        m.ok = yyjson_mut_get_bool(yyjson_mut_obj_getn(obj, "ok", 2));
        sum += metric_hash(m);
    }
    return sum;
}

static uint64_t yyjson_checksum_nested_root(yyjson_val* root) {
    uint64_t sum = 0;
    size_t idx, max;
    yyjson_val* obj;
    yyjson_arr_foreach(root, idx, max, obj) {
        uint64_t id = yyjson_get_uint(yyjson_obj_getn(obj, "id", 2));
        size_t name_len = yyjson_get_len(yyjson_obj_getn(obj, "name", 4));
        size_t tags_len = yyjson_arr_size(yyjson_obj_getn(obj, "tags", 4));
        uint64_t ssum = 0;
        yyjson_val* scores = yyjson_obj_getn(obj, "scores", 6);
        size_t si, sm;
        yyjson_val* sv;
        yyjson_arr_foreach(scores, si, sm, sv) {
            ssum += yyjson_get_uint(sv);
        }
        yyjson_val* meta = yyjson_obj_getn(obj, "meta", 4);
        uint64_t tier = yyjson_get_uint(yyjson_obj_getn(meta, "tier", 4));
        size_t reg_len = yyjson_get_len(yyjson_obj_getn(meta, "region", 6));
        uint64_t act = yyjson_get_bool(yyjson_obj_getn(meta, "active", 6)) ? 1ULL : 0ULL;
        sum += id ^ static_cast<uint64_t>(name_len) ^ static_cast<uint64_t>(tags_len) ^ ssum ^ tier ^
               static_cast<uint64_t>(reg_len) ^ act;
    }
    return sum;
}

static char* yyjson_serialize_metrics(const std::vector<MetricPoint>& items, size_t& out_len) {
    yyjson_mut_doc* doc = yyjson_mut_doc_new(nullptr);
    yyjson_mut_val* arr = yyjson_mut_arr(doc);
    yyjson_mut_doc_set_root(doc, arr);
    for (const auto& m : items) {
        yyjson_mut_val* obj = yyjson_mut_obj(doc);
        yyjson_mut_obj_add_uint(doc, obj, "id", m.id);
        yyjson_mut_obj_add_uint(doc, obj, "ts", m.ts);
        yyjson_mut_obj_add_uint(doc, obj, "host_id", m.host_id);
        yyjson_mut_obj_add_real(doc, obj, "val", m.val);
        yyjson_mut_obj_add_real(doc, obj, "delta", m.delta);
        yyjson_mut_obj_add_bool(doc, obj, "ok", m.ok);
        yyjson_mut_arr_append(arr, obj);
    }
    char* json = yyjson_mut_write(doc, 0, &out_len);
    yyjson_mut_doc_free(doc);
    return json;
}

static std::vector<MetricPoint> yyjson_parse_metrics_vec(const std::string& src) {
    yyjson_doc* doc = yyjson_read(src.data(), src.size(), 0);
    if (!doc) { std::cerr << "yyjson typed error\n"; std::exit(1); }
    std::vector<MetricPoint> out;
    out.reserve(40000);
    size_t idx, max;
    yyjson_val* obj;
    yyjson_arr_foreach(yyjson_doc_get_root(doc), idx, max, obj) {
        out.push_back(MetricPoint{yyjson_get_uint(yyjson_obj_getn(obj, "id", 2)),
                                  yyjson_get_uint(yyjson_obj_getn(obj, "ts", 2)),
                                  static_cast<uint32_t>(yyjson_get_uint(yyjson_obj_getn(obj, "host_id", 7))),
                                  yyjson_get_num(yyjson_obj_getn(obj, "val", 3)),
                                  yyjson_get_num(yyjson_obj_getn(obj, "delta", 5)),
                                  yyjson_get_bool(yyjson_obj_getn(obj, "ok", 2))});
    }
    yyjson_doc_free(doc);
    return out;
}

static uint64_t yyjson_run_ndjson_mt(const std::string& ndjson_src) {
    unsigned hw = std::thread::hardware_concurrency();
    if (hw == 0) hw = 4;
    size_t n = ndjson_src.size();
    std::vector<size_t> bounds;
    bounds.push_back(0);
    for (unsigned t = 1; t < hw; ++t) {
        size_t approx = (n * t) / hw;
        size_t nl = ndjson_src.find('\n', approx);
        if (nl != std::string::npos && nl + 1 < n) {
            if (nl + 1 > bounds.back()) bounds.push_back(nl + 1);
        }
    }
    bounds.push_back(n);
    size_t nchunks = bounds.size() - 1;
    std::vector<std::vector<MetricPoint>> parts(nchunks);
    std::vector<std::thread> threads;
    threads.reserve(nchunks);
    for (size_t c = 0; c < nchunks; ++c) {
        threads.emplace_back([&, c]() {
            size_t s = bounds[c], e = bounds[c + 1];
            auto& dst = parts[c];
            dst.reserve((e - s) / 64);
            const char* p = ndjson_src.data() + s;
            const char* end = ndjson_src.data() + e;
            while (p < end) {
                while (p < end && (*p == '\n' || *p == '\r' || *p == ' ')) ++p;
                if (p >= end) break;
                const char* nl = static_cast<const char*>(std::memchr(p, '\n', static_cast<size_t>(end - p)));
                size_t len = nl ? static_cast<size_t>(nl - p) : static_cast<size_t>(end - p);
                yyjson_doc* doc = yyjson_read(p, len, 0);
                if (!doc) { std::cerr << "yyjson ndjson mt error\n"; std::exit(1); }
                yyjson_val* obj = yyjson_doc_get_root(doc);
                dst.push_back(MetricPoint{yyjson_get_uint(yyjson_obj_getn(obj, "id", 2)),
                                          yyjson_get_uint(yyjson_obj_getn(obj, "ts", 2)),
                                          static_cast<uint32_t>(yyjson_get_uint(yyjson_obj_getn(obj, "host_id", 7))),
                                          yyjson_get_num(yyjson_obj_getn(obj, "val", 3)),
                                          yyjson_get_num(yyjson_obj_getn(obj, "delta", 5)),
                                          yyjson_get_bool(yyjson_obj_getn(obj, "ok", 2))});
                yyjson_doc_free(doc);
                p = nl ? (nl + 1) : end;
            }
        });
    }
    for (auto& th : threads) th.join();
    size_t total = 0;
    for (auto& p : parts) total += p.size();
    std::vector<MetricPoint> merged;
    merged.reserve(total);
    for (auto& p : parts) merged.insert(merged.end(), p.begin(), p.end());
    return checksum_metrics(merged);
}
#endif

static int run_mem_lane(const std::string& spec, const std::string& dir) {
    volatile uint64_t sink = 0;
#ifdef HAS_SIMDJSON
    if (spec == "metrics:simdjson-dom") {
        std::string src = read_file(dir + "/metrics.json");
        simdjson::padded_string pad(src);
        simdjson::dom::parser parser;
        simdjson::dom::element doc;
        if (parser.parse(pad).get(doc)) return 1;
        uint64_t sum = 0;
        for (simdjson::dom::object obj : doc.get_array()) {
            MetricPoint m{uint64_t(obj["id"]), uint64_t(obj["ts"]),
                          static_cast<uint32_t>(uint64_t(obj["host_id"])),
                          double(obj["val"]), double(obj["delta"]), bool(obj["ok"])};
            sum += metric_hash(m);
        }
        sink = sum;
        return 0;
    }
    if (spec == "metrics:simdjson-ondemand") {
        std::string src = read_file(dir + "/metrics.json");
        simdjson::padded_string pad(src);
        simdjson::ondemand::parser parser;
        auto doc = parser.iterate(pad);
        uint64_t sum = 0;
        for (simdjson::ondemand::object obj : doc.get_array()) {
            MetricPoint m{uint64_t(obj["id"]), uint64_t(obj["ts"]),
                          static_cast<uint32_t>(uint64_t(obj["host_id"])),
                          double(obj["val"]), double(obj["delta"]), bool(obj["ok"])};
            sum += metric_hash(m);
        }
        sink = sum;
        return 0;
    }
    if (spec == "metrics:simdjson-typed") {
        std::string src = read_file(dir + "/metrics.json");
        simdjson::padded_string pad(src);
        auto out = simdjson_parse_metrics_vec(pad);
        sink = checksum_metrics(out);
        return 0;
    }
    if (spec == "nested:simdjson-dom") {
        std::string src = read_file(dir + "/nested.json");
        simdjson::padded_string pad(src);
        simdjson::dom::parser parser;
        simdjson::dom::element doc;
        if (parser.parse(pad).get(doc)) return 1;
        uint64_t sum = 0;
        for (simdjson::dom::object obj : doc.get_array()) {
            uint64_t id = uint64_t(obj["id"]);
            std::string_view name = obj["name"];
            size_t ntags = obj["tags"].get_array().size();
            uint64_t ssum = 0;
            for (uint64_t sc : obj["scores"].get_array()) ssum += sc;
            simdjson::dom::object meta = obj["meta"];
            uint64_t tier = uint64_t(meta["tier"]);
            std::string_view reg = meta["region"];
            uint64_t act = bool(meta["active"]) ? 1ULL : 0ULL;
            sum += id ^ name.size() ^ ntags ^ ssum ^ tier ^ reg.size() ^ act;
        }
        sink = sum;
        return 0;
    }
    if (spec == "nested:simdjson-ondemand") {
        std::string src = read_file(dir + "/nested.json");
        simdjson::padded_string pad(src);
        simdjson::ondemand::parser parser;
        auto doc = parser.iterate(pad);
        uint64_t sum = 0;
        for (simdjson::ondemand::object obj : doc.get_array()) {
            uint64_t id = uint64_t(obj["id"]);
            std::string_view name = obj["name"];
            size_t ntags = 0;
            for (auto t : obj["tags"].get_array()) { (void)t; ++ntags; }
            uint64_t ssum = 0;
            for (uint64_t sc : obj["scores"].get_array()) ssum += sc;
            simdjson::ondemand::object meta = obj["meta"];
            uint64_t tier = uint64_t(meta["tier"]);
            std::string_view reg = meta["region"];
            uint64_t act = bool(meta["active"]) ? 1ULL : 0ULL;
            sum += id ^ name.size() ^ ntags ^ ssum ^ tier ^ reg.size() ^ act;
        }
        sink = sum;
        return 0;
    }
    if (spec == "ndjson:simdjson-ndjson-1t") {
        std::string src = read_file(dir + "/ndjson.jsonl");
        simdjson::padded_string pad(src);
        simdjson::ondemand::parser parser;
        simdjson::ondemand::document_stream stream;
        if (parser.iterate_many(pad).get(stream)) return 1;
        std::vector<MetricPoint> out;
        out.reserve(80000);
        for (auto doc : stream) {
            simdjson::ondemand::object obj = doc.get_object();
            out.push_back(MetricPoint{uint64_t(obj["id"]), uint64_t(obj["ts"]),
                                      static_cast<uint32_t>(uint64_t(obj["host_id"])),
                                      double(obj["val"]), double(obj["delta"]), bool(obj["ok"])});
        }
        sink = checksum_metrics(out);
        return 0;
    }
    if (spec == "ndjson:simdjson-ndjson-mt") {
        std::string src = read_file(dir + "/ndjson.jsonl");
        sink = simdjson_run_ndjson_mt(src);
        return 0;
    }
    if (spec == "serialize:simdjson-serialize") {
        std::string src = read_file(dir + "/metrics.json");
        simdjson::padded_string pad(src);
        auto items = simdjson_parse_metrics_vec(pad);
        size_t out_len = 0;
        std::string out = simdjson_serialize_metrics(items, out_len);
        sink = out.size();
        return 0;
    }
#endif
#ifdef HAS_GLAZE
    if (spec == "metrics:glaze-ondemand") {
        std::string src = read_file(dir + "/metrics.json");
        sink = glaze_checksum_ondemand_metrics(src);
        return 0;
    }
    if (spec == "metrics:glaze-typed") {
        std::string src = read_file(dir + "/metrics.json");
        std::vector<MetricPoint> out;
        if (glz::read_json(out, src)) return 1;
        sink = checksum_metrics(out);
        return 0;
    }
    if (spec == "metrics:glaze-dom") {
        std::string src = read_file(dir + "/metrics.json");
        sink = glaze_checksum_dom_metrics(src);
        return 0;
    }
    if (spec == "nested:glaze-ondemand") {
        std::string src = read_file(dir + "/nested.json");
        sink = glaze_checksum_ondemand_nested(src);
        return 0;
    }
    if (spec == "nested:glaze-typed") {
        std::string src = read_file(dir + "/nested.json");
        std::vector<NestedRecord> out;
        if (glz::read_json(out, src)) return 1;
        sink = checksum_nested(out);
        return 0;
    }
    if (spec == "ndjson:glaze-ndjson-1t") {
        std::string src = read_file(dir + "/ndjson.jsonl");
        std::vector<MetricPoint> out;
        if (glz::read_ndjson(out, src)) return 1;
        sink = checksum_metrics(out);
        return 0;
    }
    if (spec == "ndjson:glaze-ndjson-mt") {
        std::string src = read_file(dir + "/ndjson.jsonl");
        sink = glaze_run_ndjson_mt(src);
        return 0;
    }
    if (spec == "serialize:glaze-serialize") {
        std::string src = read_file(dir + "/metrics.json");
        std::vector<MetricPoint> items;
        if (glz::read_json(items, src)) return 1;
        std::string out;
        if (glz::write_json(items, out)) return 1;
        sink = out.size();
        return 0;
    }
#endif
#ifdef HAS_YYJSON
    if (spec == "metrics:yyjson-typed") {
        std::string src = read_file(dir + "/metrics.json");
        auto out = yyjson_parse_metrics_vec(src);
        sink = checksum_metrics(out);
        return 0;
    }
    if (spec == "metrics:yyjson-dom") {
        std::string src = read_file(dir + "/metrics.json");
        yyjson_doc* doc = yyjson_read(src.data(), src.size(), 0);
        if (!doc) return 1;
        sink = yyjson_checksum_metrics_root(yyjson_doc_get_root(doc));
        yyjson_doc_free(doc);
        return 0;
    }
    if (spec == "metrics:yyjson-mut-dom") {
        std::string src = read_file(dir + "/metrics.json");
        yyjson_doc* idoc = yyjson_read(src.data(), src.size(), 0);
        if (!idoc) return 1;
        yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
        yyjson_doc_free(idoc);
        if (!mdoc) return 1;
        sink = yyjson_checksum_mut_metrics_root(yyjson_mut_doc_get_root(mdoc));
        yyjson_mut_doc_free(mdoc);
        return 0;
    }
    if (spec == "nested:yyjson-dom") {
        std::string src = read_file(dir + "/nested.json");
        yyjson_doc* doc = yyjson_read(src.data(), src.size(), 0);
        if (!doc) return 1;
        sink = yyjson_checksum_nested_root(yyjson_doc_get_root(doc));
        yyjson_doc_free(doc);
        return 0;
    }
    if (spec == "ndjson:yyjson-ndjson-mt") {
        std::string src = read_file(dir + "/ndjson.jsonl");
        sink = yyjson_run_ndjson_mt(src);
        return 0;
    }
    if (spec == "serialize:yyjson-serialize") {
        std::string src = read_file(dir + "/metrics.json");
        yyjson_doc* doc = yyjson_read(src.data(), src.size(), 0);
        if (!doc) return 1;
        std::vector<MetricPoint> items;
        items.reserve(40000);
        size_t idx, max;
        yyjson_val* obj;
        yyjson_arr_foreach(yyjson_doc_get_root(doc), idx, max, obj) {
            MetricPoint m{yyjson_get_uint(yyjson_obj_getn(obj, "id", 2)),
                          yyjson_get_uint(yyjson_obj_getn(obj, "ts", 2)),
                          static_cast<uint32_t>(yyjson_get_uint(yyjson_obj_getn(obj, "host_id", 7))),
                          yyjson_get_num(yyjson_obj_getn(obj, "val", 3)),
                          yyjson_get_num(yyjson_obj_getn(obj, "delta", 5)),
                          yyjson_get_bool(yyjson_obj_getn(obj, "ok", 2))};
            items.push_back(m);
        }
        yyjson_doc_free(doc);
        size_t out_len = 0;
        char* json = yyjson_serialize_metrics(items, out_len);
        sink = out_len;
        std::free(json);
        return 0;
    }
    if (spec == "nested:yyjson-mut-dom") {
        std::string src = read_file(dir + "/nested.json");
        yyjson_doc* idoc = yyjson_read(src.data(), src.size(), 0);
        yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
        yyjson_doc_free(idoc);
        sink = yyjson_mut_arr_size(yyjson_mut_doc_get_root(mdoc));
        yyjson_mut_doc_free(mdoc);
        return 0;
    }
    if (spec == "geo_floats:yyjson-dom" || spec == "social_utf8:yyjson-dom" || spec == "catalog_pretty:yyjson-dom") {
        std::string fname = spec.substr(0, spec.find(':')) + ".json";
        std::string src = read_file(dir + "/" + fname);
        yyjson_doc* doc = yyjson_read(src.data(), src.size(), 0);
        sink = doc ? 1 : 0;
        yyjson_doc_free(doc);
        return 0;
    }
    if (spec == "geo_floats:yyjson-mut-dom" || spec == "social_utf8:yyjson-mut-dom" || spec == "catalog_pretty:yyjson-mut-dom") {
        std::string fname = spec.substr(0, spec.find(':')) + ".json";
        std::string src = read_file(dir + "/" + fname);
        yyjson_doc* idoc = yyjson_read(src.data(), src.size(), 0);
        yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
        yyjson_doc_free(idoc);
        sink = mdoc ? 1 : 0;
        yyjson_mut_doc_free(mdoc);
        return 0;
    }
#endif
#ifdef HAS_SIMDJSON
    if (spec == "geo_floats:simdjson-dom" || spec == "social_utf8:simdjson-dom" || spec == "catalog_pretty:simdjson-dom") {
        std::string fname = spec.substr(0, spec.find(':')) + ".json";
        std::string src = read_file(dir + "/" + fname);
        simdjson::padded_string pad(src);
        simdjson::dom::parser parser;
        simdjson::dom::element doc;
        auto err = parser.parse(pad).get(doc);
        sink = err ? 0 : 1;
        return 0;
    }
#endif
    (void)sink;
    return 2;
}

int main() {
    const char* dir_env = std::getenv("SC_JSON_DIR");
    std::string dir = dir_env ? dir_env : ".";
    if (const char* mem_lane = std::getenv("SC_MEM_LANE"); mem_lane && *mem_lane) {
        return run_mem_lane(mem_lane, dir);
    }

    size_t warmup = env_usize("WARMUP", 3);
    size_t iters = env_usize("ITERS", 25);

    std::string metrics_src = read_file(dir + "/metrics.json");
    std::string nested_src = read_file(dir + "/nested.json");
    std::string ndjson_src = read_file(dir + "/ndjson.jsonl");
    std::string geo_src = read_file(dir + "/geo_floats.json");
    std::string social_src = read_file(dir + "/social_utf8.json");
    std::string catalog_src = read_file(dir + "/catalog_pretty.json");

#ifdef HAS_SIMDJSON
    {
        simdjson::padded_string metrics_pad(metrics_src);
        simdjson::padded_string nested_pad(nested_src);
        simdjson::padded_string ndjson_pad(ndjson_src);
        simdjson::padded_string geo_pad(geo_src);
        simdjson::padded_string social_pad(social_src);
        simdjson::padded_string catalog_pad(catalog_src);

        // simdjson DOM on geo_floats.json
        {
            simdjson::dom::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::dom::element doc;
                auto err = parser.parse(geo_pad).get(doc);
                if (err) { std::cerr << "simdjson geo error\n"; std::exit(1); }
                uint64_t sum = 0;
                for (simdjson::dom::object feat : doc["features"].get_array()) {
                    for (simdjson::dom::array ring : feat["geometry"]["coordinates"].get_array()) {
                        for (simdjson::dom::array pt : ring) {
                            auto it = pt.begin();
                            double lon = double(*it);
                            ++it;
                            double lat = double(*it);
                            sum += round_micro(lon) ^ round_micro(lat);
                        }
                    }
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("geo_floats", "simdjson-dom", geo_src.size(), times, csum);
        }

        // simdjson DOM on social_utf8.json
        {
            simdjson::dom::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::dom::element doc;
                auto err = parser.parse(social_pad).get(doc);
                if (err) { std::cerr << "simdjson social error\n"; std::exit(1); }
                uint64_t sum = 0;
                for (simdjson::dom::object st : doc["statuses"].get_array()) {
                    uint64_t id = uint64_t(st["id"]);
                    std::string_view txt = std::string_view(st["text"]);
                    uint64_t rt_cnt = uint64_t(st["retweet_count"]);
                    uint64_t ver = bool(st["user"]["verified"]) ? 1ULL : 0ULL;
                    uint64_t rep = 0;
                    uint64_t rep_v = 0;
                    if (!st["in_reply_to"].get_uint64().get(rep_v)) rep = rep_v;
                    sum += id ^ static_cast<uint64_t>(txt.size()) ^ rt_cnt ^ ver ^ rep;
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("social_utf8", "simdjson-dom", social_src.size(), times, csum);
        }

        // simdjson DOM on catalog_pretty.json
        {
            simdjson::dom::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::dom::element doc;
                auto err = parser.parse(catalog_pad).get(doc);
                if (err) { std::cerr << "simdjson catalog error\n"; std::exit(1); }
                uint64_t sum = 0;
                for (auto [k, v] : doc["events"].get_object()) {
                    simdjson::dom::object ev = v.get_object();
                    uint64_t id = uint64_t(ev["id"]);
                    uint64_t seats = ev["seats"].get_array().size();
                    uint64_t act = bool(ev["active"]) ? 1ULL : 0ULL;
                    std::string_view name = std::string_view(ev["name"]);
                    sum += id ^ seats ^ act ^ static_cast<uint64_t>(name.size()) ^ static_cast<uint64_t>(k.size());
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("catalog_pretty", "simdjson-dom", catalog_src.size(), times, csum);
        }

        // simdjson DOM on metrics.json
        {
            simdjson::dom::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::dom::element doc;
                auto err = parser.parse(metrics_pad).get(doc);
                if (err) { std::cerr << "simdjson dom error\n"; std::exit(1); }
                uint64_t sum = 0;
                for (simdjson::dom::object obj : doc.get_array()) {
                    MetricPoint m{};
                    m.id = uint64_t(obj["id"]);
                    m.ts = uint64_t(obj["ts"]);
                    m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
                    m.val = double(obj["val"]);
                    m.delta = double(obj["delta"]);
                    m.ok = bool(obj["ok"]);
                    sum += metric_hash(m);
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "simdjson-dom", metrics_src.size(), times, csum);
        }

        // simdjson On-Demand streaming scan on metrics.json
        {
            simdjson::ondemand::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                auto doc = parser.iterate(metrics_pad);
                uint64_t sum = 0;
                for (simdjson::ondemand::object obj : doc.get_array()) {
                    MetricPoint m{};
                    m.id = uint64_t(obj["id"]);
                    m.ts = uint64_t(obj["ts"]);
                    m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
                    m.val = double(obj["val"]);
                    m.delta = double(obj["delta"]);
                    m.ok = bool(obj["ok"]);
                    sum += metric_hash(m);
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "simdjson-ondemand", metrics_src.size(), times, csum);
        }

        // simdjson On-Demand -> std::vector<MetricPoint> (typed materialization)
        {
            simdjson::ondemand::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                auto doc = parser.iterate(metrics_pad);
                std::vector<MetricPoint> out;
                out.reserve(40000);
                for (simdjson::ondemand::object obj : doc.get_array()) {
                    MetricPoint m{};
                    m.id = uint64_t(obj["id"]);
                    m.ts = uint64_t(obj["ts"]);
                    m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
                    m.val = double(obj["val"]);
                    m.delta = double(obj["delta"]);
                    m.ok = bool(obj["ok"]);
                    out.push_back(m);
                }
                uint64_t sum = checksum_metrics(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "simdjson-typed", metrics_src.size(), times, csum);
        }

        // simdjson DOM on nested.json
        {
            simdjson::dom::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::dom::element doc;
                auto err = parser.parse(nested_pad).get(doc);
                if (err) { std::cerr << "simdjson nested error\n"; std::exit(1); }
                uint64_t sum = 0;
                for (simdjson::dom::object obj : doc.get_array()) {
                    uint64_t id = uint64_t(obj["id"]);
                    std::string_view name = obj["name"];
                    size_t ntags = obj["tags"].get_array().size();
                    uint64_t ssum = 0;
                    for (uint64_t sc : obj["scores"].get_array()) ssum += sc;
                    simdjson::dom::object meta = obj["meta"];
                    uint64_t tier = uint64_t(meta["tier"]);
                    std::string_view reg = meta["region"];
                    uint64_t act = bool(meta["active"]) ? 1ULL : 0ULL;
                    sum += id ^ static_cast<uint64_t>(name.size()) ^ static_cast<uint64_t>(ntags) ^
                           ssum ^ tier ^ static_cast<uint64_t>(reg.size()) ^ act;
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "simdjson-dom", nested_src.size(), times, csum);
        }

        // simdjson On-Demand on nested.json
        {
            simdjson::ondemand::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                auto doc = parser.iterate(nested_pad);
                uint64_t sum = 0;
                for (simdjson::ondemand::object obj : doc.get_array()) {
                    uint64_t id = uint64_t(obj["id"]);
                    std::string_view name = obj["name"];
                    size_t ntags = 0;
                    for (auto t : obj["tags"].get_array()) { (void)t; ++ntags; }
                    uint64_t ssum = 0;
                    for (uint64_t sc : obj["scores"].get_array()) ssum += sc;
                    simdjson::ondemand::object meta = obj["meta"];
                    uint64_t tier = uint64_t(meta["tier"]);
                    std::string_view reg = meta["region"];
                    uint64_t act = bool(meta["active"]) ? 1ULL : 0ULL;
                    sum += id ^ static_cast<uint64_t>(name.size()) ^ static_cast<uint64_t>(ntags) ^
                           ssum ^ tier ^ static_cast<uint64_t>(reg.size()) ^ act;
                }
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "simdjson-ondemand", nested_src.size(), times, csum);
        }

        // simdjson NDJSON 1T (iterate_many)
        {
            simdjson::ondemand::parser parser;
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::ondemand::document_stream stream;
                auto err = parser.iterate_many(ndjson_pad).get(stream);
                if (err) { std::cerr << "simdjson ndjson error\n"; std::exit(1); }
                std::vector<MetricPoint> out;
                out.reserve(80000);
                for (auto doc : stream) {
                    simdjson::ondemand::object obj = doc.get_object();
                    MetricPoint m{};
                    m.id = uint64_t(obj["id"]);
                    m.ts = uint64_t(obj["ts"]);
                    m.host_id = static_cast<uint32_t>(uint64_t(obj["host_id"]));
                    m.val = double(obj["val"]);
                    m.delta = double(obj["delta"]);
                    m.ok = bool(obj["ok"]);
                    out.push_back(m);
                }
                uint64_t sum = checksum_metrics(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("ndjson", "simdjson-ndjson-1t", ndjson_src.size(), times, csum);
        }

        // simdjson NDJSON MT (line-aligned parallel chunks with std::thread + iterate_many)
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = simdjson_run_ndjson_mt(ndjson_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("ndjson", "simdjson-ndjson-mt", ndjson_src.size(), times, csum);
        }

        // simdjson builder::string_builder serialize
        {
            auto items = simdjson_parse_metrics_vec(metrics_pad);
            std::vector<double> times;
            times.reserve(iters);
            size_t out_len = 0;
            std::string last_out;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                simdjson::builder::string_builder sb(items.size() * 88);
                sb.start_array();
                for (size_t i = 0; i < items.size(); ++i) {
                    if (i != 0) sb.append_comma();
                    const MetricPoint& m = items[i];
                    sb.append_raw("{\"id\":", 6);
                    sb.append(m.id);
                    sb.append_raw(",\"ts\":", 6);
                    sb.append(m.ts);
                    sb.append_raw(",\"host_id\":", 11);
                    sb.append(m.host_id);
                    sb.append_raw(",\"val\":", 7);
                    sb.append(m.val);
                    sb.append_raw(",\"delta\":", 9);
                    sb.append(m.delta);
                    sb.append_raw(",\"ok\":", 6);
                    sb.append(m.ok);
                    sb.end_object();
                }
                sb.end_array();
                std::string_view sv;
                auto err = sb.view().get(sv);
                auto t1 = Clock::now();
                if (err) { std::cerr << "simdjson serialize error\n"; std::exit(1); }
                out_len = sv.size();
                if (r + 1 == warmup + iters) last_out.assign(sv);
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            simdjson::padded_string check_pad(last_out);
            uint64_t scsum = checksum_metrics(simdjson_parse_metrics_vec(check_pad));
            report("serialize", "simdjson-serialize", out_len, times, scsum);
        }
    }
#endif

#ifdef HAS_GLAZE
    {
        // Glaze lazy on-demand on metrics.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = glaze_checksum_ondemand_metrics(metrics_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "glaze-ondemand", metrics_src.size(), times, csum);
        }

        // Glaze mutable generic DOM on metrics.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = glaze_checksum_dom_metrics(metrics_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "glaze-dom", metrics_src.size(), times, csum);
        }

        // Glaze typed decode on metrics.json
        std::vector<MetricPoint> last_items;
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                std::vector<MetricPoint> out;
                auto ec = glz::read_json(out, metrics_src);
                if (ec) { std::cerr << "glaze metrics error\n"; std::exit(1); }
                uint64_t sum = checksum_metrics(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r + 1 == warmup + iters) last_items = std::move(out);
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "glaze-typed", metrics_src.size(), times, csum);
        }

        // Glaze serialize on 40,000 MetricPoint structs
        {
            std::vector<double> times;
            times.reserve(iters);
            size_t out_len = 0;
            std::string last_out;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                std::string out;
                auto ec = glz::write_json(last_items, out);
                auto t1 = Clock::now();
                if (ec) { std::cerr << "glaze serialize error\n"; std::exit(1); }
                out_len = out.size();
                if (r + 1 == warmup + iters) last_out = std::move(out);
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            std::vector<MetricPoint> check;
            if (glz::read_json(check, last_out)) { std::cerr << "glaze roundtrip error\n"; std::exit(1); }
            report("serialize", "glaze-serialize", out_len, times, checksum_metrics(check));
        }

        // Glaze lazy on-demand on nested.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = glaze_checksum_ondemand_nested(nested_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "glaze-ondemand", nested_src.size(), times, csum);
        }

        // Glaze typed decode on nested.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                std::vector<NestedRecord> out;
                auto ec = glz::read_json(out, nested_src);
                if (ec) { std::cerr << "glaze nested error\n"; std::exit(1); }
                uint64_t sum = checksum_nested(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "glaze-typed", nested_src.size(), times, csum);
        }

        // Glaze NDJSON 1T
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                std::vector<MetricPoint> out;
                auto ec = glz::read_ndjson(out, ndjson_src);
                if (ec) { std::cerr << "glaze ndjson error\n"; std::exit(1); }
                uint64_t sum = checksum_metrics(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("ndjson", "glaze-ndjson-1t", ndjson_src.size(), times, csum);
        }

        // Glaze NDJSON MT
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = glaze_run_ndjson_mt(ndjson_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("ndjson", "glaze-ndjson-mt", ndjson_src.size(), times, csum);
        }
    }
#endif

#ifdef HAS_YYJSON
    {
        // yyjson typed materialization on metrics.json
        std::vector<MetricPoint> items;
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                auto out = yyjson_parse_metrics_vec(metrics_src);
                uint64_t sum = checksum_metrics(out);
                auto t1 = Clock::now();
                csum = sum;
                if (r + 1 == warmup + iters) items = std::move(out);
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "yyjson-typed", metrics_src.size(), times, csum);
        }

        // yyjson immutable flat DOM on metrics.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* doc = yyjson_read(metrics_src.data(), metrics_src.size(), 0);
                if (!doc) { std::cerr << "yyjson metrics error\n"; std::exit(1); }
                uint64_t sum = yyjson_checksum_metrics_root(yyjson_doc_get_root(doc));
                yyjson_doc_free(doc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "yyjson-dom", metrics_src.size(), times, csum);
        }

        // yyjson mutable DOM on metrics.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* idoc = yyjson_read(metrics_src.data(), metrics_src.size(), 0);
                if (!idoc) { std::cerr << "yyjson mut read error\n"; std::exit(1); }
                yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
                yyjson_doc_free(idoc);
                uint64_t sum = yyjson_checksum_mut_metrics_root(yyjson_mut_doc_get_root(mdoc));
                yyjson_mut_doc_free(mdoc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("metrics", "yyjson-mut-dom", metrics_src.size(), times, csum);
        }

        // yyjson immutable DOM on nested.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* doc = yyjson_read(nested_src.data(), nested_src.size(), 0);
                if (!doc) { std::cerr << "yyjson nested error\n"; std::exit(1); }
                uint64_t sum = yyjson_checksum_nested_root(yyjson_doc_get_root(doc));
                yyjson_doc_free(doc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "yyjson-dom", nested_src.size(), times, csum);
        }

        // yyjson NDJSON MT
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                uint64_t sum = yyjson_run_ndjson_mt(ndjson_src);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("ndjson", "yyjson-ndjson-mt", ndjson_src.size(), times, csum);
        }

        // yyjson serialize from MetricPoint structs
        {
            std::vector<double> times;
            times.reserve(iters);
            size_t out_len = 0;
            std::string last_out;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                char* json = yyjson_serialize_metrics(items, out_len);
                auto t1 = Clock::now();
                if (!json) { std::cerr << "yyjson serialize error\n"; std::exit(1); }
                if (r + 1 == warmup + iters) last_out.assign(json, out_len);
                std::free(json);
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            yyjson_doc* check = yyjson_read(last_out.data(), last_out.size(), 0);
            uint64_t scsum = yyjson_checksum_metrics_root(yyjson_doc_get_root(check));
            yyjson_doc_free(check);
            report("serialize", "yyjson-serialize", out_len, times, scsum);
        }

        // yyjson immutable & mutable DOM on nested.json (mutable) + 3 real-world corpora
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* idoc = yyjson_read(nested_src.data(), nested_src.size(), 0);
                yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
                yyjson_doc_free(idoc);
                yyjson_mut_val* root = yyjson_mut_doc_get_root(mdoc);
                uint64_t sum = 0;
                size_t idx, max;
                yyjson_mut_val* elem;
                yyjson_mut_arr_foreach(root, idx, max, elem) {
                    uint64_t id = yyjson_mut_get_uint(yyjson_mut_obj_get(elem, "id"));
                    size_t nlen = yyjson_mut_get_len(yyjson_mut_obj_get(elem, "name"));
                    size_t tlen = yyjson_mut_arr_size(yyjson_mut_obj_get(elem, "tags"));
                    yyjson_mut_val* scores = yyjson_mut_obj_get(elem, "scores");
                    uint64_t ssum = 0;
                    size_t si, sm;
                    yyjson_mut_val* sv;
                    yyjson_mut_arr_foreach(scores, si, sm, sv) { ssum += yyjson_mut_get_uint(sv); }
                    yyjson_mut_val* meta = yyjson_mut_obj_get(elem, "meta");
                    uint64_t tier = yyjson_mut_get_uint(yyjson_mut_obj_get(meta, "tier"));
                    size_t rlen = yyjson_mut_get_len(yyjson_mut_obj_get(meta, "region"));
                    uint64_t act = yyjson_mut_get_bool(yyjson_mut_obj_get(meta, "active")) ? 1ULL : 0ULL;
                    sum += id ^ static_cast<uint64_t>(nlen) ^ static_cast<uint64_t>(tlen) ^ ssum ^ tier ^ static_cast<uint64_t>(rlen) ^ act;
                }
                yyjson_mut_doc_free(mdoc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("nested", "yyjson-mut-dom", nested_src.size(), times, csum);
        }

        // yyjson immutable & mutable DOM on geo_floats.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* doc = yyjson_read(geo_src.data(), geo_src.size(), 0);
                yyjson_val* feats = yyjson_obj_get(yyjson_doc_get_root(doc), "features");
                uint64_t sum = 0;
                size_t fi, fm; yyjson_val* feat;
                yyjson_arr_foreach(feats, fi, fm, feat) {
                    yyjson_val* coords = yyjson_obj_get(yyjson_obj_get(feat, "geometry"), "coordinates");
                    size_t ri, rm; yyjson_val* ring;
                    yyjson_arr_foreach(coords, ri, rm, ring) {
                        size_t pi, pm; yyjson_val* pt;
                        yyjson_arr_foreach(ring, pi, pm, pt) {
                            yyjson_val* v0 = yyjson_arr_get_first(pt);
                            yyjson_val* v1 = unsafe_yyjson_get_next(v0);
                            sum += round_micro(yyjson_get_num(v0)) ^ round_micro(yyjson_get_num(v1));
                        }
                    }
                }
                yyjson_doc_free(doc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("geo_floats", "yyjson-dom", geo_src.size(), times, csum);

            times.clear();
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* idoc = yyjson_read(geo_src.data(), geo_src.size(), 0);
                yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
                yyjson_doc_free(idoc);
                yyjson_mut_val* feats = yyjson_mut_obj_get(yyjson_mut_doc_get_root(mdoc), "features");
                uint64_t sum = 0;
                size_t fi, fm; yyjson_mut_val* feat;
                yyjson_mut_arr_foreach(feats, fi, fm, feat) {
                    yyjson_mut_val* coords = yyjson_mut_obj_get(yyjson_mut_obj_get(feat, "geometry"), "coordinates");
                    size_t ri, rm; yyjson_mut_val* ring;
                    yyjson_mut_arr_foreach(coords, ri, rm, ring) {
                        size_t pi, pm; yyjson_mut_val* pt;
                        yyjson_mut_arr_foreach(ring, pi, pm, pt) {
                            yyjson_mut_val* v0 = yyjson_mut_arr_get_first(pt);
                            yyjson_mut_val* v1 = yyjson_mut_arr_get(pt, 1);
                            sum += round_micro(yyjson_mut_get_num(v0)) ^ round_micro(yyjson_mut_get_num(v1));
                        }
                    }
                }
                yyjson_mut_doc_free(mdoc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("geo_floats", "yyjson-mut-dom", geo_src.size(), times, csum);
        }

        // yyjson immutable & mutable DOM on social_utf8.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* doc = yyjson_read(social_src.data(), social_src.size(), 0);
                yyjson_val* statuses = yyjson_obj_get(yyjson_doc_get_root(doc), "statuses");
                uint64_t sum = 0;
                size_t si, sm; yyjson_val* st;
                yyjson_arr_foreach(statuses, si, sm, st) {
                    uint64_t id = yyjson_get_uint(yyjson_obj_get(st, "id"));
                    size_t tlen = yyjson_get_len(yyjson_obj_get(st, "text"));
                    uint64_t rt_cnt = yyjson_get_uint(yyjson_obj_get(st, "retweet_count"));
                    uint64_t ver = yyjson_get_bool(yyjson_obj_get(yyjson_obj_get(st, "user"), "verified")) ? 1ULL : 0ULL;
                    yyjson_val* repv = yyjson_obj_get(st, "in_reply_to");
                    uint64_t rep = repv ? yyjson_get_uint(repv) : 0ULL;
                    sum += id ^ static_cast<uint64_t>(tlen) ^ rt_cnt ^ ver ^ rep;
                }
                yyjson_doc_free(doc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("social_utf8", "yyjson-dom", social_src.size(), times, csum);

            times.clear();
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* idoc = yyjson_read(social_src.data(), social_src.size(), 0);
                yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
                yyjson_doc_free(idoc);
                yyjson_mut_val* statuses = yyjson_mut_obj_get(yyjson_mut_doc_get_root(mdoc), "statuses");
                uint64_t sum = 0;
                size_t si, sm; yyjson_mut_val* st;
                yyjson_mut_arr_foreach(statuses, si, sm, st) {
                    uint64_t id = yyjson_mut_get_uint(yyjson_mut_obj_get(st, "id"));
                    size_t tlen = yyjson_mut_get_len(yyjson_mut_obj_get(st, "text"));
                    uint64_t rt_cnt = yyjson_mut_get_uint(yyjson_mut_obj_get(st, "retweet_count"));
                    uint64_t ver = yyjson_mut_get_bool(yyjson_mut_obj_get(yyjson_mut_obj_get(st, "user"), "verified")) ? 1ULL : 0ULL;
                    yyjson_mut_val* repv = yyjson_mut_obj_get(st, "in_reply_to");
                    uint64_t rep = repv ? yyjson_mut_get_uint(repv) : 0ULL;
                    sum += id ^ static_cast<uint64_t>(tlen) ^ rt_cnt ^ ver ^ rep;
                }
                yyjson_mut_doc_free(mdoc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("social_utf8", "yyjson-mut-dom", social_src.size(), times, csum);
        }

        // yyjson immutable & mutable DOM on catalog_pretty.json
        {
            std::vector<double> times;
            times.reserve(iters);
            uint64_t csum = 0;
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* doc = yyjson_read(catalog_src.data(), catalog_src.size(), 0);
                yyjson_val* events = yyjson_obj_get(yyjson_doc_get_root(doc), "events");
                uint64_t sum = 0;
                size_t ei, em; yyjson_val* ek; yyjson_val* ev;
                yyjson_obj_foreach(events, ei, em, ek, ev) {
                    uint64_t id = yyjson_get_uint(yyjson_obj_get(ev, "id"));
                    size_t seats = yyjson_arr_size(yyjson_obj_get(ev, "seats"));
                    uint64_t act = yyjson_get_bool(yyjson_obj_get(ev, "active")) ? 1ULL : 0ULL;
                    size_t nlen = yyjson_get_len(yyjson_obj_get(ev, "name"));
                    size_t klen = yyjson_get_len(ek);
                    sum += id ^ static_cast<uint64_t>(seats) ^ act ^ static_cast<uint64_t>(nlen) ^ static_cast<uint64_t>(klen);
                }
                yyjson_doc_free(doc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("catalog_pretty", "yyjson-dom", catalog_src.size(), times, csum);

            times.clear();
            for (size_t r = 0; r < warmup + iters; ++r) {
                auto t0 = Clock::now();
                yyjson_doc* idoc = yyjson_read(catalog_src.data(), catalog_src.size(), 0);
                yyjson_mut_doc* mdoc = yyjson_doc_mut_copy(idoc, nullptr);
                yyjson_doc_free(idoc);
                yyjson_mut_val* events = yyjson_mut_obj_get(yyjson_mut_doc_get_root(mdoc), "events");
                uint64_t sum = 0;
                size_t ei, em; yyjson_mut_val* ek; yyjson_mut_val* ev;
                yyjson_mut_obj_foreach(events, ei, em, ek, ev) {
                    uint64_t id = yyjson_mut_get_uint(yyjson_mut_obj_get(ev, "id"));
                    size_t seats = yyjson_mut_arr_size(yyjson_mut_obj_get(ev, "seats"));
                    uint64_t act = yyjson_mut_get_bool(yyjson_mut_obj_get(ev, "active")) ? 1ULL : 0ULL;
                    size_t nlen = yyjson_mut_get_len(yyjson_mut_obj_get(ev, "name"));
                    size_t klen = yyjson_mut_get_len(ek);
                    sum += id ^ static_cast<uint64_t>(seats) ^ act ^ static_cast<uint64_t>(nlen) ^ static_cast<uint64_t>(klen);
                }
                yyjson_mut_doc_free(mdoc);
                auto t1 = Clock::now();
                csum = sum;
                if (r >= warmup) times.push_back(elapsed_ns(t0, t1));
            }
            report("catalog_pretty", "yyjson-mut-dom", catalog_src.size(), times, csum);
        }
    }
#endif

    return 0;
}
