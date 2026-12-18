// Temporary LLVM IR (.ll) -> Super-C LIR (.lir) converter for experiment.
// Targets arm64-apple-darwin (64-bit, little-endian, opaque pointers).
#include <algorithm>
#include <cassert>
#include <cctype>
#include <cerrno>
#include <cinttypes>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void die(const std::string& msg) {
    std::fprintf(stderr, "llvm2lir error: %s\n", msg.c_str());
    std::exit(1);
}

static inline uint32_t align_to_log2(uint32_t a) {
    if (a <= 1) return 0;
    uint32_t l = 0;
    while ((1u << l) < a && l < 15) l++;
    return l;
}

static inline uint64_t align_up(uint64_t v, uint64_t a) {
    if (a <= 1) return v;
    return (v + a - 1) & ~(a - 1);
}

static inline std::string_view trim(std::string_view s) {
    while (!s.empty() && (s.front() == ' ' || s.front() == '\t' || s.front() == '\r' || s.front() == '\n')) s.remove_prefix(1);
    while (!s.empty() && (s.back() == ' ' || s.back() == '\t' || s.back() == '\r' || s.back() == '\n')) s.remove_suffix(1);
    return s;
}

// Normalize LLVM symbol name (strip leading @, unquote "...", strip Darwin \01_ prefix).
std::string clean_sym_name(std::string_view raw) {
    if (!raw.empty() && raw[0] == '@') raw.remove_prefix(1);
    std::string out;
    if (raw.size() >= 2 && raw.front() == '"' && raw.back() == '"') {
        raw.remove_prefix(1);
        raw.remove_suffix(1);
        for (size_t i = 0; i < raw.size(); ++i) {
            if (raw[i] == '\\' && i + 2 < raw.size() && std::isxdigit((unsigned char)raw[i+1]) && std::isxdigit((unsigned char)raw[i+2])) {
                auto hex = [](char c) -> uint8_t {
                    if (c >= '0' && c <= '9') return (uint8_t)(c - '0');
                    if (c >= 'a' && c <= 'f') return (uint8_t)(c - 'a' + 10);
                    return (uint8_t)(c - 'A' + 10);
                };
                out.push_back((char)((hex(raw[i+1]) << 4) | hex(raw[i+2])));
                i += 2;
            } else {
                out.push_back(raw[i]);
            }
        }
    } else {
        out.assign(raw.begin(), raw.end());
    }
    if (out.size() >= 2 && out[0] == '\x01' && out[1] == '_') {
        out.erase(0, 2);
    }
    return out;
}

std::string format_lir_name(const std::string& s) {
    bool plain = !s.empty();
    for (unsigned char c : s) {
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '$')) {
            plain = false;
            break;
        }
    }
    if (plain) return "@" + s;
    std::string r = "@\"";
    static const char* hx = "0123456789abcdef";
    for (unsigned char c : s) {
        if (c == '"' || c == '\\') {
            r.push_back('\\');
            r.push_back((char)c);
        } else if (c >= 32 && c < 127) {
            r.push_back((char)c);
        } else {
            r += "\\x";
            r.push_back(hx[c >> 4]);
            r.push_back(hx[c & 15]);
        }
    }
    r.push_back('"');
    return r;
}

std::string format_lir_quoted(const std::string& s) {
    std::string r = "\"";
    static const char* hx = "0123456789abcdef";
    for (unsigned char c : s) {
        if (c == '"' || c == '\\') {
            r.push_back('\\');
            r.push_back((char)c);
        } else if (c >= 32 && c < 127) {
            r.push_back((char)c);
        } else {
            r += "\\x";
            r.push_back(hx[c >> 4]);
            r.push_back(hx[c & 15]);
        }
    }
    r.push_back('"');
    return r;
}

// ---- LLVM Type System -------------------------------------------------------

enum class TyKind {
    Void, Int, Half, Float, Double, Ptr, Vec, Array, Struct, Opaque, Named
};

struct LlType {
    TyKind kind = TyKind::Void;
    uint32_t bits = 0;        // Int bits
    uint64_t count = 0;       // Array / Vec element count
    bool packed = false;      // Struct packed
    std::string name;         // Named struct name (%struct.Foo)
    std::shared_ptr<LlType> elem;
    std::vector<std::shared_ptr<LlType>> fields;

    // Cached layout
    mutable bool layout_done = false;
    mutable uint64_t alloc_size = 0;
    mutable uint64_t store_size = 0;
    mutable uint32_t abi_align = 1;
    mutable std::vector<uint64_t> field_offsets;
};

using TypePtr = std::shared_ptr<LlType>;

struct TypeCtx {
    uint32_t ptr_bytes = 8;
    std::unordered_map<std::string, TypePtr> named;

    const char* ptr_int_ty() const { return ptr_bytes == 4 ? "i32" : "i64"; }
    uint32_t ptr_align_log2() const { return ptr_bytes == 4 ? 2 : 3; }

    TypePtr resolve(const TypePtr& t) const {
        if (t && t->kind == TyKind::Named) {
            auto it = named.find(t->name);
            if (it != named.end()) return it->second;
            die("unresolved named type: " + t->name);
        }
        return t;
    }

    void compute_layout(const TypePtr& t0) const {
        TypePtr t = resolve(t0);
        if (t->layout_done) return;
        t->layout_done = true;
        switch (t->kind) {
            case TyKind::Void:
            case TyKind::Opaque:
                t->alloc_size = 0; t->store_size = 0; t->abi_align = 1;
                break;
            case TyKind::Int:
                if (t->bits <= 8) { t->store_size = 1; t->alloc_size = 1; t->abi_align = 1; }
                else if (t->bits <= 16) { t->store_size = 2; t->alloc_size = 2; t->abi_align = 2; }
                else if (t->bits == 24) { t->store_size = 3; t->alloc_size = 4; t->abi_align = 4; }
                else if (t->bits <= 32) { t->store_size = 4; t->alloc_size = 4; t->abi_align = 4; }
                else if (t->bits == 40) { t->store_size = 5; t->alloc_size = 8; t->abi_align = 8; }
                else if (t->bits <= 64) { t->store_size = 8; t->alloc_size = 8; t->abi_align = 8; }
                else if (t->bits <= 128) { t->store_size = 16; t->alloc_size = 16; t->abi_align = 16; }
                else die("unsupported int bits: " + std::to_string(t->bits));
                break;
            case TyKind::Half:
                t->store_size = 2; t->alloc_size = 2; t->abi_align = 2;
                break;
            case TyKind::Float:
                t->store_size = 4; t->alloc_size = 4; t->abi_align = 4;
                break;
            case TyKind::Double:
                t->store_size = 8; t->alloc_size = 8; t->abi_align = 8;
                break;
            case TyKind::Ptr:
                t->store_size = ptr_bytes; t->alloc_size = ptr_bytes; t->abi_align = ptr_bytes;
                break;
            case TyKind::Vec: {
                compute_layout(t->elem);
                auto e = resolve(t->elem);
                uint64_t sz = (e->kind == TyKind::Int && e->bits == 1) ? ((t->count + 7) / 8) : (t->count * e->alloc_size);
                t->store_size = sz;
                t->alloc_size = sz;
                t->abi_align = (uint32_t)std::min<uint64_t>(sz, 16);
                if (t->abi_align == 0) t->abi_align = 1;
                break;
            }
            case TyKind::Array: {
                compute_layout(t->elem);
                auto e = resolve(t->elem);
                t->store_size = t->count * e->alloc_size;
                t->alloc_size = t->store_size;
                t->abi_align = e->abi_align;
                break;
            }
            case TyKind::Struct: {
                uint64_t off = 0;
                uint32_t max_al = 1;
                t->field_offsets.resize(t->fields.size());
                for (size_t i = 0; i < t->fields.size(); ++i) {
                    compute_layout(t->fields[i]);
                    auto f = resolve(t->fields[i]);
                    uint32_t fal = t->packed ? 1 : f->abi_align;
                    off = align_up(off, fal);
                    t->field_offsets[i] = off;
                    off += f->alloc_size;
                    if (!t->packed && fal > max_al) max_al = fal;
                }
                t->abi_align = t->packed ? 1 : max_al;
                t->alloc_size = align_up(off, t->abi_align);
                t->store_size = t->alloc_size;
                break;
            }
            case TyKind::Named:
                break;
        }
    }

    uint64_t alloc_size(const TypePtr& t) const {
        auto r = resolve(t);
        compute_layout(r);
        return r->alloc_size;
    }

    uint32_t abi_align(const TypePtr& t) const {
        auto r = resolve(t);
        compute_layout(r);
        return r->abi_align;
    }
};

// Cursor parser for LLVM IR fragments.
struct Cursor {
    std::string_view s;
    size_t p = 0;

    Cursor(std::string_view sv) : s(sv) {}

    void ws() {
        while (p < s.size() && (s[p] == ' ' || s[p] == '\t' || s[p] == '\r' || s[p] == '\n')) p++;
    }
    bool eof() { ws(); return p >= s.size(); }
    char peek() { ws(); return p < s.size() ? s[p] : '\0'; }
    bool eat(char c) {
        ws();
        if (p < s.size() && s[p] == c) { p++; return true; }
        return false;
    }
    bool starts_with(std::string_view lit) {
        ws();
        return s.substr(p).substr(0, lit.size()) == lit;
    }
    bool eat_kw(std::string_view kw) {
        ws();
        if (p + kw.size() > s.size()) return false;
        if (s.substr(p, kw.size()) != kw) return false;
        if (p + kw.size() < s.size()) {
            unsigned char nx = (unsigned char)s[p + kw.size()];
            if (std::isalnum(nx) || nx == '_' || nx == '.' || nx == '$') return false;
        }
        p += kw.size();
        return true;
    }
    std::string_view read_word() {
        ws();
        size_t st = p;
        while (p < s.size()) {
            unsigned char c = (unsigned char)s[p];
            if (std::isalnum(c) || c == '_' || c == '.' || c == '$' || c == '-' || c == '+') p++;
            else break;
        }
        return s.substr(st, p - st);
    }
    // Read an identifier starting with % or @ (may be quoted like @"..." or %"...").
    std::string_view read_sigil_ident() {
        ws();
        size_t st = p;
        if (p >= s.size() || (s[p] != '%' && s[p] != '@')) return {};
        p++;
        if (p < s.size() && s[p] == '"') {
            p++;
            while (p < s.size() && s[p] != '"') p++;
            if (p < s.size()) p++;
        } else {
            while (p < s.size()) {
                unsigned char c = (unsigned char)s[p];
                if (std::isalnum(c) || c == '_' || c == '.' || c == '$' || c == '-' || c == '+') p++;
                else break;
            }
        }
        return s.substr(st, p - st);
    }
    std::string_view read_quoted_raw() {
        ws();
        if (p >= s.size() || s[p] != '"') return {};
        size_t st = p++;
        while (p < s.size() && s[p] != '"') p++;
        if (p < s.size()) p++;
        return s.substr(st, p - st);
    }
    void skip_balanced(char open, char close) {
        ws();
        if (p >= s.size() || s[p] != open) return;
        int d = 0;
        bool in_q = false;
        while (p < s.size()) {
            char c = s[p++];
            if (c == '"') in_q = !in_q;
            if (in_q) continue;
            if (c == open) d++;
            else if (c == close) {
                d--;
                if (d == 0) break;
            }
        }
    }
};

std::string unescape_llvm_str(std::string_view raw_quoted) {
    if (raw_quoted.size() >= 2 && raw_quoted.front() == '"' && raw_quoted.back() == '"') {
        raw_quoted.remove_prefix(1);
        raw_quoted.remove_suffix(1);
    }
    std::string out;
    out.reserve(raw_quoted.size());
    auto hex = [](char c) -> uint8_t {
        if (c >= '0' && c <= '9') return (uint8_t)(c - '0');
        if (c >= 'a' && c <= 'f') return (uint8_t)(c - 'a' + 10);
        return (uint8_t)(c - 'A' + 10);
    };
    for (size_t i = 0; i < raw_quoted.size(); ++i) {
        if (raw_quoted[i] == '\\' && i + 2 < raw_quoted.size() &&
            std::isxdigit((unsigned char)raw_quoted[i+1]) && std::isxdigit((unsigned char)raw_quoted[i+2])) {
            out.push_back((char)((hex(raw_quoted[i+1]) << 4) | hex(raw_quoted[i+2])));
            i += 2;
        } else if (raw_quoted[i] == '\\' && i + 1 < raw_quoted.size() && raw_quoted[i+1] == '\\') {
            out.push_back('\\');
            i++;
        } else {
            out.push_back(raw_quoted[i]);
        }
    }
    return out;
}

TypePtr parse_type(Cursor& cur) {
    cur.ws();
    if (cur.p >= cur.s.size()) die("unexpected eof parsing type");
    char c = cur.s[cur.p];
    if (c == '%') {
        auto id = cur.read_sigil_ident();
        auto t = std::make_shared<LlType>();
        t->kind = TyKind::Named;
        t->name = std::string(id);
        return t;
    }
    if (c == '[') {
        cur.p++;
        auto nw = cur.read_word();
        uint64_t n = std::stoull(std::string(nw));
        if (!cur.eat_kw("x")) die("expected 'x' in array type: " + std::string(cur.s.substr(cur.p, 30)));
        auto elem = parse_type(cur);
        if (!cur.eat(']')) die("expected ']' in array type");
        auto t = std::make_shared<LlType>();
        t->kind = TyKind::Array;
        t->count = n;
        t->elem = elem;
        return t;
    }
    if (c == '<') {
        cur.p++;
        if (cur.eat('{')) {
            auto t = std::make_shared<LlType>();
            t->kind = TyKind::Struct;
            t->packed = true;
            if (!cur.eat('}')) {
                do {
                    t->fields.push_back(parse_type(cur));
                } while (cur.eat(','));
                if (!cur.eat('}')) die("expected '}' in packed struct");
            }
            if (!cur.eat('>')) die("expected '>' in packed struct");
            return t;
        }
        auto nw = cur.read_word();
        uint64_t n = std::stoull(std::string(nw));
        if (!cur.eat_kw("x")) die("expected 'x' in vector type");
        auto elem = parse_type(cur);
        if (!cur.eat('>')) die("expected '>' in vector type");
        auto t = std::make_shared<LlType>();
        t->kind = TyKind::Vec;
        t->count = n;
        t->elem = elem;
        return t;
    }
    if (c == '{') {
        cur.p++;
        auto t = std::make_shared<LlType>();
        t->kind = TyKind::Struct;
        t->packed = false;
        if (!cur.eat('}')) {
            do {
                t->fields.push_back(parse_type(cur));
            } while (cur.eat(','));
            if (!cur.eat('}')) die("expected '}' in struct type");
        }
        return t;
    }
    auto w = cur.read_word();
    auto t = std::make_shared<LlType>();
    if (w == "void" || w == "metadata" || w == "token") { t->kind = TyKind::Void; return t; }
    if (w == "ptr") { t->kind = TyKind::Ptr; return t; }
    if (w == "half") { t->kind = TyKind::Half; return t; }
    if (w == "float") { t->kind = TyKind::Float; return t; }
    if (w == "double") { t->kind = TyKind::Double; return t; }
    if (w == "fp128" || w == "x86_fp80") { t->kind = TyKind::Int; t->bits = 128; return t; }
    if (w == "opaque") { t->kind = TyKind::Opaque; return t; }
    if (w.size() >= 2 && w[0] == 'i' && std::isdigit((unsigned char)w[1])) {
        t->kind = TyKind::Int;
        t->bits = (uint32_t)std::stoul(std::string(w.substr(1)));
        return t;
    }
    die("unknown LLVM type '" + std::string(w) + "' at: " + std::string(cur.s.substr(cur.p, 40)));
}

// Check if type is a single-field vector wrapper: `[1 x <N x T>]` or `{ <N x T> }` (e.g. %struct.__sc_v*).
TypePtr unwrap_vec_wrapper(const TypeCtx& tc, const TypePtr& t0) {
    auto t = tc.resolve(t0);
    if (t->kind == TyKind::Vec) return t;
    if (t->kind == TyKind::Array && t->count == 1) {
        auto e = tc.resolve(t->elem);
        if (e->kind == TyKind::Vec) return e;
    }
    if (t->kind == TyKind::Struct && t->fields.size() == 1) {
        auto f = tc.resolve(t->fields[0]);
        if (f->kind == TyKind::Vec) return f;
    }
    return nullptr;
}

// LIR machine type names.
std::string lir_ty_of(const TypeCtx& tc, const TypePtr& t0) {
    auto t = tc.resolve(t0);
    if (auto v = unwrap_vec_wrapper(tc, t)) {
        auto e = tc.resolve(v->elem);
        std::string et;
        if (e->kind == TyKind::Int) {
            if (e->bits <= 8) et = "i8";
            else if (e->bits <= 16) et = "i16";
            else if (e->bits <= 32) et = "i32";
            else if (e->bits <= 64) et = "i64";
            else die("bad vec elem bits");
        } else if (e->kind == TyKind::Float) et = "f32";
        else if (e->kind == TyKind::Double) et = "f64";
        else die("bad vec elem kind");
        return "v" + std::to_string(v->count) + et;
    }
    switch (t->kind) {
        case TyKind::Void: return "void";
        case TyKind::Int:
            if (t->bits <= 8) return "i8";
            if (t->bits <= 16) return "i16";
            if (t->bits <= 32) return "i32";
            if (t->bits <= 64) return "i64";
            if (t->bits <= 128) return "i128";
            die("bad int width");
        case TyKind::Half: return "i16";
        case TyKind::Float: return "f32";
        case TyKind::Double: return "f64";
        case TyKind::Ptr: return "ptr";
        default: return "AGG";
    }
}

bool is_agg_type(const TypeCtx& tc, const TypePtr& t0) {
    auto t = tc.resolve(t0);
    if (unwrap_vec_wrapper(tc, t)) return false;
    return t->kind == TyKind::Array || t->kind == TyKind::Struct;
}

bool is_i1(const TypeCtx& tc, const TypePtr& t0) {
    auto t = tc.resolve(t0);
    return t->kind == TyKind::Int && t->bits == 1;
}

// Skip LLVM param/return attributes (noundef, nonnull, noalias, readonly, signext, zeroext, align N, dereferenceable(N), sret(...), etc.)
struct ParamAttrs {
    bool signext = false;
    bool zeroext = false;
    bool sret = false;
    bool nonnull = false;
    bool noalias = false;
    bool readonly = false;
    TypePtr byval_ty = nullptr;
};

void skip_llvm_attrs(Cursor& cur, ParamAttrs* pa = nullptr) {
    while (true) {
        cur.ws();
        size_t save = cur.p;
        auto w = cur.read_word();
        if (w.empty()) { cur.p = save; break; }
        if (w == "signext") { if (pa) pa->signext = true; continue; }
        if (w == "zeroext") { if (pa) pa->zeroext = true; continue; }
        if (w == "nonnull") { if (pa) pa->nonnull = true; continue; }
        if (w == "noalias") { if (pa) pa->noalias = true; continue; }
        if (w == "readonly") { if (pa) pa->readonly = true; continue; }
        if (w == "noundef" || w == "nocapture" || w == "writeonly" ||
            w == "readnone" || w == "returned" || w == "inreg" || w == "nest" || w == "swiftself" ||
            w == "swifterror" || w == "immarg" || w == "dead_on_unwind" || w == "dead_on_return" ||
            w == "writable" || w == "nofree" || w == "nosync" || w == "willreturn" || w == "nounwind" ||
            w == "cold" || w == "convergent" || w == "inaccessiblememonly" || w == "argmemonly" ||
            w == "speculatable" || w == "noinline" || w == "alwaysinline" || w == "inlinehint" ||
            w == "optnone" || w == "optsize" || w == "minsize" || w == "fastcc" || w == "ccc" ||
            w == "win64cc" || w == "x86_64_sysvcc" || w == "x86_stdcallcc" || w == "x86_fastcallcc" ||
            w == "x86_thiscallcc" || w == "aarch64_aapcscc" || w == "dllimport" || w == "dllexport" ||
            w == "mustprogress" || w == "noprofile" ||
            w == "dso_local" || w == "local_unnamed_addr" || w == "unnamed_addr" || w == "internal" ||
            w == "private" || w == "external" || w == "linkonce_odr" || w == "weak_odr" || w == "weak" ||
            w == "available_externally" || w == "hidden" || w == "protected" || w == "default" ||
            w == "nneg" || w == "nuw" || w == "nsw" || w == "exact" || w == "disjoint" ||
            w == "nnan" || w == "ninf" || w == "nsz" || w == "arcp" || w == "contract" || w == "afn" || w == "reassoc" || w == "fast") {
            continue;
        }
        if (w == "align" || w == "alignstack" || w == "dereferenceable" || w == "dereferenceable_or_null" ||
            w == "sret" || w == "byval" || w == "byref" || w == "preallocated" || w == "inalloca" ||
            w == "elementtype" || w == "range" || w == "captures" || w == "initializes" || w == "dead_on_return" ||
            w == "memory" || w == "uwtable" || w == "allocalign" || w == "allocptr" ||
            w == "nofpclass" || w == "comdat" || w == "addrspace") {
            if (w == "sret" && pa) pa->sret = true;
            cur.ws();
            if (cur.p < cur.s.size() && cur.s[cur.p] == '(') {
                if (w == "byval" && pa) {
                    Cursor inner = cur;
                    inner.eat('(');
                    pa->byval_ty = parse_type(inner);
                }
                cur.skip_balanced('(', ')');
            } else if (w == "align") {
                cur.read_word();
            }
            continue;
        }
        cur.p = save;
        break;
    }
}

// Parse 128-bit integer (decimal, optional leading '-').
void parse_i128(std::string_view sv, uint64_t& lo, uint64_t& hi) {
    sv = trim(sv);
    bool neg = false;
    if (!sv.empty() && sv[0] == '-') { neg = true; sv.remove_prefix(1); }
    unsigned __int128 v = 0;
    for (char c : sv) {
        if (c < '0' || c > '9') break;
        v = v * 10 + (unsigned)(c - '0');
    }
    if (neg) v = (unsigned __int128)0 - v;
    lo = (uint64_t)v;
    hi = (uint64_t)(v >> 64);
}

// Parse LLVM float/double constant to IEEE-754 bits (64-bit for double, 32-bit in low half for float).
uint64_t parse_llvm_float_bits(std::string_view sv, bool is_f32) {
    sv = trim(sv);
    if (sv == "undef" || sv == "poison" || sv == "zeroinitializer") return 0;
    double d = 0.0;
    if (sv.size() > 3 && sv[0] == 'f' && sv[1] == '0' && (sv[2] == 'x' || sv[2] == 'X')) {
        sv.remove_prefix(1);
    }
    if (sv.size() > 2 && sv[0] == '0' && (sv[1] == 'x' || sv[1] == 'X')) {
        uint64_t bits = std::strtoull(std::string(sv.substr(2)).c_str(), nullptr, 16);
        std::memcpy(&d, &bits, 8);
    } else {
        d = std::strtod(std::string(sv).c_str(), nullptr);
    }
    if (is_f32) {
        float f = (float)d;
        uint32_t fb = 0;
        std::memcpy(&fb, &f, 4);
        return fb;
    } else {
        uint64_t db = 0;
        std::memcpy(&db, &d, 8);
        return db;
    }
}

// ---- Global Data Serialization ----------------------------------------------

struct Reloc {
    uint64_t offset;
    std::string sym;
    int64_t addend;
};

struct GlobalInfo {
    std::string name;
    bool is_local = false;
    bool is_tls = false;
    bool is_ro = false;
    bool is_used = false;
    bool is_ext = false;
    std::string section;
    TypePtr type;
    std::string_view init_raw;
    uint32_t align = 0;
};

struct FuncParam {
    TypePtr type;
    ParamAttrs attrs;
    std::string name; // e.g. "%0"
};

struct FuncInfo {
    std::string name;
    bool is_local = false;
    bool is_ext = false;
    bool noinline = false;
    bool always = false;
    bool cold = false;
    bool variadic = false;
    TypePtr ret_type;
    ParamAttrs ret_attrs;
    std::vector<FuncParam> params;
    size_t body_start = 0;
    size_t body_end = 0;
};

void serialize_const(const TypeCtx& tc, const TypePtr& t0, Cursor& cur,
                     std::vector<uint8_t>& buf, std::vector<Reloc>& relocs,
                     std::unordered_set<std::string>& extra_syms) {
    auto t = tc.resolve(t0);
    tc.compute_layout(t);
    size_t start_off = buf.size();
    cur.ws();
    if (cur.eat_kw("zeroinitializer") || cur.eat_kw("undef") || cur.eat_kw("poison")) {
        buf.resize(start_off + t->alloc_size, 0);
        return;
    }
    if (t->kind == TyKind::Int) {
        uint64_t lo = 0, hi = 0;
        if (cur.eat_kw("true")) lo = 1;
        else if (cur.eat_kw("false")) lo = 0;
        else {
            auto w = cur.read_word();
            parse_i128(w, lo, hi);
        }
        buf.resize(start_off + t->alloc_size, 0);
        if (t->alloc_size <= 8) {
            std::memcpy(buf.data() + start_off, &lo, t->alloc_size);
        } else {
            std::memcpy(buf.data() + start_off, &lo, 8);
            std::memcpy(buf.data() + start_off + 8, &hi, 8);
        }
        return;
    }
    if (t->kind == TyKind::Float || t->kind == TyKind::Double) {
        auto w = cur.read_word();
        uint64_t bits = parse_llvm_float_bits(w, t->kind == TyKind::Float);
        buf.resize(start_off + t->alloc_size, 0);
        std::memcpy(buf.data() + start_off, &bits, t->alloc_size);
        return;
    }
    if (t->kind == TyKind::Ptr) {
        buf.resize(start_off + tc.ptr_bytes, 0);
        if (cur.eat_kw("null")) return;
        if (cur.peek() == '@') {
            auto id = cur.read_sigil_ident();
            std::string sym = clean_sym_name(id);
            relocs.push_back(Reloc{start_off, sym, 0});
            extra_syms.insert(sym);
            return;
        }
        if (cur.eat_kw("getelementptr")) {
            cur.eat_kw("inbounds");
            cur.eat_kw("nuw");
            cur.eat_kw("nusw");
            if (!cur.eat('(')) die("expected '(' in const gep");
            auto base_ty = parse_type(cur);
            cur.eat(',');
            auto ptr_ty = parse_type(cur);
            (void)ptr_ty;
            auto id = cur.read_sigil_ident();
            std::string sym = clean_sym_name(id);
            int64_t addend = 0;
            TypePtr cur_ty = base_ty;
            bool first = true;
            while (cur.eat(',')) {
                auto ity = parse_type(cur);
                (void)ity;
                auto iw = cur.read_word();
                int64_t idx = std::stoll(std::string(iw));
                if (first) {
                    addend += idx * (int64_t)tc.alloc_size(cur_ty);
                    first = false;
                } else {
                    auto rt = tc.resolve(cur_ty);
                    tc.compute_layout(rt);
                    if (rt->kind == TyKind::Struct) {
                        addend += (int64_t)rt->field_offsets[(size_t)idx];
                        cur_ty = rt->fields[(size_t)idx];
                    } else if (rt->kind == TyKind::Array || rt->kind == TyKind::Vec) {
                        cur_ty = rt->elem;
                        addend += idx * (int64_t)tc.alloc_size(cur_ty);
                    } else {
                        die("bad const gep type");
                    }
                }
            }
            if (!cur.eat(')')) die("expected ')' in const gep");
            relocs.push_back(Reloc{start_off, sym, addend});
            extra_syms.insert(sym);
            return;
        }
        if (cur.eat_kw("inttoptr")) {
            cur.eat('(');
            parse_type(cur);
            auto w = cur.read_word();
            uint64_t lo = 0, hi = 0;
            parse_i128(w, lo, hi);
            cur.eat_kw("to");
            parse_type(cur);
            cur.eat(')');
            std::memcpy(buf.data() + start_off, &lo, tc.ptr_bytes);
            return;
        }
        die("unsupported ptr const: " + std::string(cur.s.substr(cur.p, 60)));
    }
    if (t->kind == TyKind::Array) {
        if (cur.starts_with("c\"")) {
            cur.p++; // skip 'c'
            auto q = cur.read_quoted_raw();
            std::string bytes = unescape_llvm_str(q);
            buf.resize(start_off + t->alloc_size, 0);
            size_t n = std::min(bytes.size(), (size_t)t->alloc_size);
            std::memcpy(buf.data() + start_off, bytes.data(), n);
            return;
        }
        if (!cur.eat('[')) die("expected '[' in array const: " + std::string(cur.s.substr(cur.p, 40)));
        if (!cur.eat(']')) {
            for (uint64_t i = 0; i < t->count; ++i) {
                if (i > 0) cur.eat(',');
                auto et = parse_type(cur);
                serialize_const(tc, et, cur, buf, relocs, extra_syms);
            }
            if (!cur.eat(']')) die("expected ']' in array const");
        }
        buf.resize(start_off + t->alloc_size, 0);
        return;
    }
    if (t->kind == TyKind::Vec) {
        if (cur.eat_kw("splat")) {
            cur.eat('(');
            auto et = parse_type(cur);
            std::vector<uint8_t> one;
            std::vector<Reloc> dummy;
            serialize_const(tc, et, cur, one, dummy, extra_syms);
            cur.eat(')');
            buf.resize(start_off + t->alloc_size, 0);
            for (uint64_t i = 0; i < t->count; ++i) {
                std::memcpy(buf.data() + start_off + i * one.size(), one.data(), one.size());
            }
            return;
        }
        if (!cur.eat('<')) die("expected '<' in vec const");
        for (uint64_t i = 0; i < t->count; ++i) {
            if (i > 0) cur.eat(',');
            auto et = parse_type(cur);
            serialize_const(tc, et, cur, buf, relocs, extra_syms);
        }
        cur.eat('>');
        buf.resize(start_off + t->alloc_size, 0);
        return;
    }
    if (t->kind == TyKind::Struct) {
        bool pk = false;
        if (cur.starts_with("<{")) { cur.p += 2; pk = true; }
        else if (!cur.eat('{')) die("expected '{' in struct const: " + std::string(cur.s.substr(cur.p, 40)));
        for (size_t i = 0; i < t->fields.size(); ++i) {
            if (i > 0) cur.eat(',');
            size_t foff = start_off + t->field_offsets[i];
            if (buf.size() < foff) buf.resize(foff, 0);
            auto ft = parse_type(cur);
            serialize_const(tc, ft, cur, buf, relocs, extra_syms);
        }
        if (pk) { cur.eat('}'); cur.eat('>'); }
        else cur.eat('}');
        buf.resize(start_off + t->alloc_size, 0);
        return;
    }
    die("unsupported global const type");
}

// ---- Function Body Representation & Translation -----------------------------

struct LirVal {
    int id = -1; // internal value index (-1 = none)
};

struct LirInst {
    int res1 = -1; // internal value id, or -1
    int res2 = -1; // overflow flag id, or -1
    std::string text_template; // uses \x01<idx>\x02 placeholders for internal value IDs!
};

struct LirBlock {
    std::vector<std::pair<int, std::string>> params; // (internal val id, lir type)
    std::vector<LirInst> insts;
};

struct LirSlot {
    uint32_t size;
    uint32_t align_log2;
};

struct LirLayout {
    uint32_t size;
    uint32_t align_log2;
    std::vector<std::pair<uint32_t, std::string>> leaves;
    std::string key;
};

struct SlotBase {
    int slot = -1;
    int64_t off = 0;
};

struct OvfPair {
    int val_id = -1;
    int flag_id = -1;
    std::string ty;
};

struct CasPair {
    int ok_id = -1;
    int ptr_id = -1;
    int exp_id = -1;
    std::string ty;
};

struct PhiEntry {
    std::string res_name;
    TypePtr type;
    int param_val_id = -1;
    std::vector<std::pair<std::string, std::string>> incoming; // (val_raw, pred_label)
};

struct ParsedLlBlock {
    std::string label; // e.g. "%0" or "%bb1"
    std::vector<std::string> lines; // raw instruction strings (switch joined onto one line)
    std::vector<PhiEntry> phis;
    std::vector<std::string> succ_labels;
    int lir_idx = -1;
};

// Placeholder encoding for internal value IDs inside instruction text.
static inline std::string vref(int id) {
    assert(id >= 0);
    return "\x01" + std::to_string(id) + "\x02";
}

struct ConvertOpts {
    bool emit_expect = false;
    bool emit_tbaa = true;
    bool emit_ref = true;
    bool emit_bool = true;
};

struct FnBuilder {
    const TypeCtx& tc;
    const std::unordered_map<std::string, FuncInfo>& funcs;
    const std::unordered_set<int>& non_char_tbaa;
    const ConvertOpts& opts;
    std::unordered_set<std::string>& needed_ext_fns;

    int next_vid = 0;
    std::vector<LirSlot> slots;
    std::vector<LirLayout> layouts;
    std::unordered_map<std::string, int> layout_map;
    std::vector<LirBlock> blocks;
    int cur_blk = 0;

    std::unordered_map<std::string, int> val_map;         // "%x" -> internal val id
    std::unordered_map<std::string, TypePtr> val_llty;    // "%x" -> LLVM type
    std::unordered_map<int, std::string> val_lir_ty;      // internal val id -> actual emitted LIR type (for <N x i1> masks)
    std::unordered_map<int, SlotBase> slot_base;          // internal val id -> known slot base
    std::unordered_map<std::string, OvfPair> ovf_map;     // "%x" -> overflow pair
    std::unordered_map<std::string, CasPair> cas_map;     // "%x" -> cmpxchg pair
    std::unordered_map<std::string, int64_t> expect_val;  // "%x" -> expected constant from llvm.expect

    int ret_slot_vid = -1;
    TypePtr fn_ret_type;

    FnBuilder(const TypeCtx& tc_, const std::unordered_map<std::string, FuncInfo>& funcs_,
              const std::unordered_set<int>& non_char_tbaa_,
              const ConvertOpts& opts_,
              std::unordered_set<std::string>& needed_)
        : tc(tc_), funcs(funcs_), non_char_tbaa(non_char_tbaa_), opts(opts_), needed_ext_fns(needed_) {}

    static int lir_tbaa_tag(const std::string& lt) {
        // Matches src/lir/ir.spc::tbaa_of (i8 -> 0, i16 -> 2, i32 -> 3, i64 -> 4, i128 -> 5, f32 -> 6, f64 -> 7, ptr -> 8).
        std::string s = lt;
        if (!s.empty() && s[0] == 'v') {
            size_t k = 1;
            while (k < s.size() && std::isdigit((unsigned char)s[k])) k++;
            s = s.substr(k);
        }
        if (s == "i16") return 2;
        if (s == "i32") return 3;
        if (s == "i64") return 4;
        if (s == "i128") return 5;
        if (s == "f32") return 6;
        if (s == "f64") return 7;
        if (s == "ptr") return 8;
        return 0;
    }

    int parse_tbaa_id(const std::string& line) const {
        size_t p = line.find("!tbaa !");
        if (p == std::string::npos) return -1;
        return std::atoi(line.c_str() + p + 7);
    }

    std::string tbaa_suffix(const std::string& line, const std::string& lt) const {
        if (!opts.emit_tbaa) return "";
        int id = parse_tbaa_id(line);
        if (id < 0 || !non_char_tbaa.count(id)) return "";
        int tag = lir_tbaa_tag(lt);
        if (tag == 0) return "";
        return " tbaa " + std::to_string(tag);
    }

    int alloc_vid() { return next_vid++; }

    int alloc_slot(uint32_t sz, uint32_t align_bytes) {
        if (sz == 0) sz = 1;
        uint32_t al = align_to_log2(align_bytes);
        int idx = (int)slots.size();
        slots.push_back(LirSlot{sz, al});
        return idx;
    }

    // Emit a raw instruction into current block.
    int emit1(const std::string& rhs) {
        int id = alloc_vid();
        blocks[cur_blk].insts.push_back(LirInst{id, -1, rhs});
        return id;
    }
    std::pair<int, int> emit2(const std::string& rhs) {
        int id1 = alloc_vid();
        int id2 = alloc_vid();
        blocks[cur_blk].insts.push_back(LirInst{id1, id2, rhs});
        return {id1, id2};
    }
    void emit0(const std::string& stmt) {
        blocks[cur_blk].insts.push_back(LirInst{-1, -1, stmt});
    }

    int emit_slotaddr(int s) {
        int id = emit1("slotaddr s" + std::to_string(s));
        slot_base[id] = SlotBase{s, 0};
        return id;
    }

    // Flatten an aggregate type into scalar leaves for a LIR layout.
    void flatten_leaves(const TypePtr& t0, uint32_t base_off, std::vector<std::pair<uint32_t, std::string>>& leaves) {
        auto t = tc.resolve(t0);
        tc.compute_layout(t);
        if (!is_agg_type(tc, t)) {
            leaves.push_back({base_off, lir_ty_of(tc, t)});
            return;
        }
        if (t->kind == TyKind::Array) {
            auto e = tc.resolve(t->elem);
            uint64_t esz = tc.alloc_size(e);
            for (uint64_t i = 0; i < t->count; ++i) {
                flatten_leaves(e, (uint32_t)(base_off + i * esz), leaves);
            }
            return;
        }
        if (t->kind == TyKind::Struct) {
            for (size_t i = 0; i < t->fields.size(); ++i) {
                flatten_leaves(t->fields[i], (uint32_t)(base_off + t->field_offsets[i]), leaves);
            }
            return;
        }
        die("cannot flatten type");
    }

    int get_layout(const TypePtr& t0) {
        auto t = tc.resolve(t0);
        tc.compute_layout(t);
        std::vector<std::pair<uint32_t, std::string>> leaves;
        uint32_t sz = (uint32_t)t->alloc_size;
        if (sz <= 64) {
            flatten_leaves(t, 0, leaves);
        }
        uint32_t al = align_to_log2(t->abi_align);
        std::string key = std::to_string(sz) + ":" + std::to_string(al);
        for (auto& lf : leaves) key += "," + std::to_string(lf.first) + ":" + lf.second;
        auto it = layout_map.find(key);
        if (it != layout_map.end()) return it->second;
        int idx = (int)layouts.size();
        layouts.push_back(LirLayout{sz, al, std::move(leaves), key});
        layout_map[key] = idx;
        return idx;
    }

    std::string sig_type_str(const TypePtr& t0, const ParamAttrs& pa) {
        if (pa.byval_ty) {
            return "l" + std::to_string(get_layout(pa.byval_ty));
        }
        auto t = tc.resolve(t0);
        if (t->kind == TyKind::Void) return "void";
        if (is_agg_type(tc, t)) {
            return "l" + std::to_string(get_layout(t));
        }
        std::string lt = lir_ty_of(tc, t);
        if (pa.signext && (lt == "i8" || lt == "i16")) lt += ".s";
        return lt;
    }

    int coerce_ptr_int(int vid, const std::string& lt, bool sign_ext = false) {
        std::string pt = tc.ptr_int_ty();
        if (lt == pt) return vid;
        if (pt == "i32" && (lt == "i64" || lt == "i128")) {
            return emit1("trunc.i32 " + vref(vid));
        }
        if (pt == "i64" && lt == "i128") {
            return emit1("trunc.i64 " + vref(vid));
        }
        return emit1(std::string(sign_ext ? "sext." : "zext.") + pt + " " + vref(vid));
    }

    static std::string mask_int_ty(uint64_t nlanes) {
        if (nlanes <= 8) return "i8";
        if (nlanes <= 16) return "i16";
        if (nlanes <= 32) return "i32";
        return "i64";
    }

    static std::string vec_mask_ty(const std::string& vt) {
        auto pos = vt.find('f');
        if (pos != std::string::npos) {
            std::string m = vt;
            m[pos] = 'i';
            return m;
        }
        return vt;
    }

    static size_t vec_ty_bytes(const std::string& vt) {
        size_t i = 1;
        uint64_t n = 0;
        while (i < vt.size() && std::isdigit((unsigned char)vt[i])) {
            n = n * 10 + (uint64_t)(vt[i] - '0');
            i++;
        }
        if (i < vt.size()) i++; // skip 'i' or 'f'
        uint64_t bits = 0;
        while (i < vt.size() && std::isdigit((unsigned char)vt[i])) {
            bits = bits * 10 + (uint64_t)(vt[i] - '0');
            i++;
        }
        return (size_t)((n * bits) / 8);
    }

    static std::string vec_lane_ty(const std::string& vt) {
        size_t i = 1;
        while (i < vt.size() && std::isdigit((unsigned char)vt[i])) i++;
        return vt.substr(i);
    }

    int emit_vec_const_words(const std::string& vt, uint64_t word) {
        size_t nw = (vec_ty_bytes(vt) + 7) / 8;
        if (nw == 0) nw = 1;
        std::string rhs = "wconst." + vt;
        char buf[32];
        for (size_t k = 0; k < nw; ++k) {
            std::snprintf(buf, sizeof(buf), "%s0x%" PRIx64, (k == 0 ? " " : ", "), word);
            rhs += buf;
        }
        int id = emit1(rhs);
        val_lir_ty[id] = vt;
        return id;
    }

    int coerce_int_ty(int v, const std::string& from_ty, const std::string& to_ty) {
        if (from_ty == to_ty) return v;
        auto bits_of = [](const std::string& t) -> int {
            if (t == "i8") return 8;
            if (t == "i16") return 16;
            if (t == "i32") return 32;
            if (t == "i64") return 64;
            if (t == "i128") return 128;
            return 0;
        };
        int fb = bits_of(from_ty), tb = bits_of(to_ty);
        if (fb == 0 || tb == 0) die("cannot coerce int mask from " + from_ty + " to " + to_ty);
        int id = emit1(std::string(tb > fb ? "zext." : "trunc.") + to_ty + " " + vref(v));
        val_lir_ty[id] = to_ty;
        return id;
    }

    // Convert a <N x i1> SSA value (either a full-lane vector mask from vcmp or a scalar bitmask)
    // into a scalar bitmask of type mask_int_ty(nlanes).
    int to_int_mask(int v, uint64_t nlanes) {
        std::string mt = mask_int_ty(nlanes);
        auto it = val_lir_ty.find(v);
        if (it != val_lir_ty.end()) {
            const std::string& vt = it->second;
            if (vt == "i8" || vt == "i16" || vt == "i32" || vt == "i64") {
                return coerce_int_ty(v, vt, mt);
            }
            if (!vt.empty() && vt[0] == 'v') {
                int z = emit_vec_const_words(vt, 0);
                int m = emit1("vop.lt.s." + mt + " (" + vref(v) + ", " + vref(z) + ")");
                val_lir_ty[m] = mt;
                return m;
            }
        }
        std::string vt = "v" + std::to_string(nlanes) + "i8";
        int z = emit_vec_const_words(vt, 0);
        int m = emit1("vop.lt.s." + mt + " (" + vref(v) + ", " + vref(z) + ")");
        val_lir_ty[m] = mt;
        return m;
    }

    // Clamp alignment log2 against slot_base if ptr is slot-derived.
    uint32_t clamp_align(int ptr_id, uint32_t req_al_log2, int64_t extra_off = 0) {
        uint32_t al = std::min<uint32_t>(req_al_log2, 15);
        auto it = slot_base.find(ptr_id);
        if (it != slot_base.end() && it->second.slot >= 0) {
            const auto& sl = slots[it->second.slot];
            if (al > sl.align_log2) al = sl.align_log2;
            int64_t off = it->second.off + extra_off;
            while (al > 0 && ((uint64_t)off & ((1ULL << al) - 1)) != 0) al--;
        }
        return al;
    }

    // Copy an aggregate between two pointers (scalarized for [2 x word]/[2 x ptr] so SROA promotes it!).
    void copy_agg(const TypePtr& t0, int dst_ptr, uint32_t dst_al, int src_ptr, uint32_t src_al) {
        auto t = tc.resolve(t0);
        tc.compute_layout(t);
        if (t->kind == TyKind::Array && t->count == 2) {
            auto e = tc.resolve(t->elem);
            if ((e->kind == TyKind::Int && e->bits == tc.ptr_bytes * 8) || e->kind == TyKind::Ptr) {
                std::string et = (e->kind == TyKind::Ptr) ? "ptr" : std::string(tc.ptr_int_ty());
                uint32_t pal = tc.ptr_align_log2();
                uint32_t pstep = tc.ptr_bytes;
                uint32_t sa0 = clamp_align(src_ptr, std::min<uint32_t>(src_al, pal), 0);
                uint32_t sa1 = clamp_align(src_ptr, std::min<uint32_t>(src_al, pal), pstep);
                uint32_t da0 = clamp_align(dst_ptr, std::min<uint32_t>(dst_al, pal), 0);
                uint32_t da1 = clamp_align(dst_ptr, std::min<uint32_t>(dst_al, pal), pstep);
                int w0 = emit1("load." + et + " " + vref(src_ptr) + " align " + std::to_string(sa0));
                int w1 = emit1("load." + et + " " + vref(src_ptr) + "+" + std::to_string(pstep) + " align " + std::to_string(sa1));
                emit0("store " + vref(w0) + ", " + vref(dst_ptr) + " align " + std::to_string(da0));
                emit0("store " + vref(w1) + ", " + vref(dst_ptr) + "+" + std::to_string(pstep) + " align " + std::to_string(da1));
                return;
            }
        }
        int szv = emit1(std::string("iconst.") + tc.ptr_int_ty() + " " + std::to_string((int64_t)t->alloc_size));
        emit0("memcpy " + vref(dst_ptr) + ", " + vref(src_ptr) + ", " + vref(szv));
    }

    // Materialize an LLVM operand (value, literal, global, vector const, undef/poison/zeroinitializer).
    int materialize(const TypePtr& t0, std::string_view raw) {
        raw = trim(raw);
        auto t = tc.resolve(t0);
        if (!raw.empty() && raw[0] == '%') {
            std::string key(raw);
            auto it = val_map.find(key);
            if (it == val_map.end()) {
                die("undefined SSA value: " + key);
            }
            return it->second;
        }
        if (!raw.empty() && raw[0] == '@') {
            std::string sym = clean_sym_name(raw);
            return emit1("symaddr " + format_lir_name(sym));
        }
        if (is_agg_type(tc, t)) {
            tc.compute_layout(t);
            int s = alloc_slot((uint32_t)t->alloc_size, t->abi_align);
            int p = emit_slotaddr(s);
            if (raw == "zeroinitializer" || raw == "undef" || raw == "poison") {
                if (t->alloc_size == 16 && t->abi_align >= 8) {
                    int z = emit1("iconst.i64 0");
                    emit0("store " + vref(z) + ", " + vref(p) + " align 3");
                    emit0("store " + vref(z) + ", " + vref(p) + "+8 align 3");
                } else {
                    int z = emit1("iconst.i8 0");
                    int n = emit1(std::string("iconst.") + tc.ptr_int_ty() + " " + std::to_string((int64_t)t->alloc_size));
                    emit0("memset " + vref(p) + ", " + vref(z) + ", " + vref(n));
                }
                return p;
            }
            die("unsupported aggregate constant operand: " + std::string(raw));
        }
        if (auto v = unwrap_vec_wrapper(tc, t)) {
            if (is_i1(tc, v->elem)) {
                uint64_t bits = 0;
                if (raw == "zeroinitializer" || raw == "undef" || raw == "poison") {
                    bits = 0;
                } else if (raw.rfind("splat", 0) == 0) {
                    if (raw.find("true") != std::string_view::npos || raw.find(" 1)") != std::string_view::npos) {
                        bits = (v->count >= 64) ? ~uint64_t(0) : ((uint64_t(1) << v->count) - 1);
                    }
                } else if (!raw.empty() && raw[0] == '<') {
                    Cursor cc(raw);
                    cc.eat('<');
                    uint64_t idx = 0;
                    while (!cc.eof() && cc.peek() != '>') {
                        auto et = parse_type(cc);
                        (void)et;
                        auto ew = cc.read_word();
                        if (ew == "true" || ew == "1") bits |= (uint64_t(1) << idx);
                        idx++;
                        cc.eat(',');
                    }
                }
                std::string mt = mask_int_ty(v->count);
                int64_t sv = (mt == "i8") ? (int8_t)bits : (mt == "i16") ? (int16_t)bits : (mt == "i32") ? (int32_t)bits : (int64_t)bits;
                int id = emit1("iconst." + mt + " " + std::to_string(sv));
                val_lir_ty[id] = mt;
                return id;
            }
            std::string vt = lir_ty_of(tc, v);
            tc.compute_layout(v);
            size_t nw = (v->alloc_size + 7) / 8;
            std::vector<uint8_t> bytes(nw * 8, 0);
            if (raw != "zeroinitializer" && raw != "undef" && raw != "poison") {
                Cursor cc(raw);
                std::vector<uint8_t> tmp;
                std::vector<Reloc> dummy;
                std::unordered_set<std::string> ds;
                serialize_const(tc, v, cc, tmp, dummy, ds);
                std::memcpy(bytes.data(), tmp.data(), std::min(bytes.size(), tmp.size()));
            }
            std::string rhs = "wconst." + vt;
            for (size_t k = 0; k < nw; ++k) {
                uint64_t w = 0;
                std::memcpy(&w, bytes.data() + k * 8, 8);
                char buf[32];
                std::snprintf(buf, sizeof(buf), "%s0x%" PRIx64, (k == 0 ? " " : ", "), w);
                rhs += buf;
            }
            return emit1(rhs);
        }
        if (t->kind == TyKind::Ptr) {
            if (raw == "null" || raw == "undef" || raw == "poison" || raw == "zeroinitializer") {
                return emit1("iconst.ptr 0");
            }
            if (raw.rfind("getelementptr", 0) == 0) {
                Cursor cc(raw);
                cc.eat_kw("getelementptr");
                while (cc.eat_kw("inbounds") || cc.eat_kw("nuw") || cc.eat_kw("nusw")) {}
                if (!cc.eat('(')) die("expected '(' in inline const gep: " + std::string(raw));
                auto base_ty = parse_type(cc);
                cc.eat(',');
                auto ptr_ty = parse_type(cc);
                auto ptok = read_operand_token(cc);
                int base_v = materialize(ptr_ty, ptok);
                int64_t addend = 0;
                TypePtr cur_ty = base_ty;
                bool first = true;
                while (cc.eat(',')) {
                    auto ity = parse_type(cc);
                    (void)ity;
                    auto iw = cc.read_word();
                    int64_t idx = std::stoll(std::string(iw));
                    if (first) {
                        addend += idx * (int64_t)tc.alloc_size(cur_ty);
                        first = false;
                    } else {
                        auto rt = tc.resolve(cur_ty);
                        tc.compute_layout(rt);
                        if (rt->kind == TyKind::Struct) {
                            addend += (int64_t)rt->field_offsets[(size_t)idx];
                            cur_ty = rt->fields[(size_t)idx];
                        } else if (rt->kind == TyKind::Array || rt->kind == TyKind::Vec) {
                            cur_ty = rt->elem;
                            addend += idx * (int64_t)tc.alloc_size(cur_ty);
                        } else die("bad inline const gep type");
                    }
                }
                if (addend == 0) return base_v;
                if (addend >= -2147483648LL && addend <= 2147483647LL) {
                    std::string os = (addend > 0 ? "+" : "") + std::to_string(addend);
                    return emit1("ptradd " + vref(base_v) + os);
                }
                int ov = emit1(std::string("iconst.") + tc.ptr_int_ty() + " " + std::to_string(addend));
                return emit1("ptradd " + vref(base_v) + ", " + vref(ov) + " * 1");
            }
            if (raw.rfind("inttoptr", 0) == 0) {
                Cursor cc(raw);
                cc.eat_kw("inttoptr");
                cc.eat('(');
                auto ity = parse_type(cc);
                auto itok = read_operand_token(cc);
                int iv = materialize(ity, itok);
                iv = coerce_ptr_int(iv, lir_ty_of(tc, ity), false);
                return emit1("inttoptr.ptr " + vref(iv));
            }
            die("unsupported ptr operand: " + std::string(raw));
        }
        if (t->kind == TyKind::Float || t->kind == TyKind::Double) {
            bool f32 = (t->kind == TyKind::Float);
            uint64_t bits = parse_llvm_float_bits(raw, f32);
            char buf[64];
            std::snprintf(buf, sizeof(buf), "fconst.%s 0x%" PRIx64, f32 ? "f32" : "f64", bits);
            return emit1(buf);
        }
        if (t->kind == TyKind::Int) {
            std::string lt = lir_ty_of(tc, t);
            if (raw.rfind("ptrtoint", 0) == 0) {
                Cursor cc(raw);
                cc.eat_kw("ptrtoint");
                cc.eat('(');
                auto pty = parse_type(cc);
                auto ptok = read_operand_token(cc);
                int pv = materialize(pty, ptok);
                std::string pt = tc.ptr_int_ty();
                int iv = emit1("ptrtoint." + pt + " " + vref(pv));
                return coerce_int_ty(iv, pt, lt);
            }
            uint64_t lo = 0, hi = 0;
            if (raw == "true") lo = 1;
            else if (raw == "false" || raw == "undef" || raw == "poison" || raw == "zeroinitializer") lo = 0;
            else if (!raw.empty() && (raw[0] == '-' || std::isdigit((unsigned char)raw[0]))) parse_i128(raw, lo, hi);
            else die("unsupported int constant operand: " + std::string(raw));
            if (lt == "i128") {
                char buf[80];
                std::snprintf(buf, sizeof(buf), "wconst.i128 0x%" PRIx64 ", 0x%" PRIx64, lo, hi);
                return emit1(buf);
            }
            int64_t sv = 0;
            if (lt == "i8") sv = (int8_t)lo;
            else if (lt == "i16") sv = (int16_t)lo;
            else if (lt == "i32") sv = (int32_t)lo;
            else sv = (int64_t)lo;
            return emit1("iconst." + lt + " " + std::to_string(sv));
        }
        die("cannot materialize operand '" + std::string(raw) + "'");
    }

    static std::string map_order(std::string_view o) {
        if (o == "monotonic" || o == "unordered") return "relaxed";
        if (o == "acquire") return "acquire";
        if (o == "release") return "release";
        if (o == "acq_rel") return "acq_rel";
        if (o == "seq_cst") return "seq_cst";
        die("unknown atomic order: " + std::string(o));
    }

    // Parse an LLVM operand value starting at cursor (handles %x, @x, literals, splat(...), <...>, null, true/false, undef/poison/zeroinitializer).
    static std::string_view read_operand_token(Cursor& cur) {
        cur.ws();
        size_t st = cur.p;
        if (cur.p >= cur.s.size()) return {};
        char c = cur.s[cur.p];
        if (c == '%' || c == '@') {
            return cur.read_sigil_ident();
        }
        if (c == '<') {
            cur.skip_balanced('<', '>');
            return cur.s.substr(st, cur.p - st);
        }
        if (cur.starts_with("splat") || cur.starts_with("getelementptr") ||
            cur.starts_with("inttoptr") || cur.starts_with("ptrtoint") || cur.starts_with("bitcast")) {
            // Advance to '(' then skip balanced (...)
            while (cur.p < cur.s.size() && cur.s[cur.p] != '(' && cur.s[cur.p] != ',' && cur.s[cur.p] != ')') cur.p++;
            if (cur.p < cur.s.size() && cur.s[cur.p] == '(') cur.skip_balanced('(', ')');
            return cur.s.substr(st, cur.p - st);
        }
        while (cur.p < cur.s.size()) {
            char ch = cur.s[cur.p];
            if (ch == ',' || ch == ')' || ch == ']' || ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') break;
            cur.p++;
        }
        return cur.s.substr(st, cur.p - st);
    }

    // Translate one LLVM non-phi, non-terminator instruction.
    void translate_inst(const std::string& line) {
        Cursor cur(line);
        cur.ws();
        std::string res_name;
        if (cur.peek() == '%') {
            res_name = std::string(cur.read_sigil_ident());
            if (!cur.eat('=')) die("expected '=' after " + res_name + " in: " + line);
        }
        auto op = cur.read_word();
        if (op == "tail" || op == "musttail" || op == "notail") {
            op = cur.read_word();
        }

        // ---- alloca ----
        if (op == "alloca") {
            auto ty = parse_type(cur);
            tc.compute_layout(ty);
            uint64_t count = 1;
            uint32_t align = tc.abi_align(ty);
            while (cur.eat(',')) {
                if (cur.eat_kw("align")) {
                    align = (uint32_t)std::stoul(std::string(cur.read_word()));
                } else {
                    auto cty = parse_type(cur);
                    (void)cty;
                    auto cw = cur.read_word();
                    count = std::stoull(std::string(cw));
                }
            }
            uint64_t sz = tc.alloc_size(ty) * count;
            int s = alloc_slot((uint32_t)sz, align);
            int id = emit_slotaddr(s);
            val_map[res_name] = id;
            val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Ptr});
            return;
        }

        // ---- load ----
        if (op == "load") {
            bool is_atomic = cur.eat_kw("atomic");
            bool is_volatile = cur.eat_kw("volatile");
            auto ty = parse_type(cur);
            if (!cur.eat(',')) die("expected ',' in load: " + line);
            auto pty = parse_type(cur);
            (void)pty;
            auto ptok = read_operand_token(cur);
            int ptr_id = materialize(pty, ptok);
            std::string order;
            if (is_atomic) {
                if (cur.eat_kw("syncscope")) cur.skip_balanced('(', ')');
                order = map_order(cur.read_word());
            }
            uint32_t align = tc.abi_align(ty);
            while (cur.eat(',')) {
                if (cur.eat_kw("align")) {
                    align = (uint32_t)std::stoul(std::string(cur.read_word()));
                } else {
                    break; // metadata !tbaa etc.
                }
            }
            auto rt = tc.resolve(ty);
            val_llty[res_name] = rt;
            if (is_atomic) {
                std::string lt = lir_ty_of(tc, rt);
                int id = emit1("aload." + lt + " " + vref(ptr_id) + " " + order);
                if (is_i1(tc, rt)) {
                    int one = emit1("iconst.i8 1");
                    id = emit1("and.i8 " + vref(id) + ", " + vref(one));
                }
                val_map[res_name] = id;
                return;
            }
            uint32_t al = align_to_log2(align);
            if (is_agg_type(tc, rt)) {
                tc.compute_layout(rt);
                int s = alloc_slot((uint32_t)rt->alloc_size, rt->abi_align);
                int dst = emit_slotaddr(s);
                copy_agg(rt, dst, align_to_log2(rt->abi_align), ptr_id, al);
                val_map[res_name] = dst;
                return;
            }
            // Special i24 / i40 loads (exact store-size reads).
            if (rt->kind == TyKind::Int && rt->bits == 24) {
                uint32_t a0 = clamp_align(ptr_id, std::min<uint32_t>(al, 1), 0);
                uint32_t a2 = clamp_align(ptr_id, 0, 2);
                int lo = emit1("load.i16 " + vref(ptr_id) + " align " + std::to_string(a0));
                int hi = emit1("load.i8 " + vref(ptr_id) + "+2 align " + std::to_string(a2));
                int lo32 = emit1("zext.i32 " + vref(lo));
                int hi32 = emit1("zext.i32 " + vref(hi));
                int sh = emit1("iconst.i32 16");
                int hi_s = emit1("shl.i32 " + vref(hi32) + ", " + vref(sh));
                val_map[res_name] = emit1("or.i32 " + vref(lo32) + ", " + vref(hi_s));
                return;
            }
            if (rt->kind == TyKind::Int && rt->bits == 40) {
                uint32_t a0 = clamp_align(ptr_id, std::min<uint32_t>(al, 2), 0);
                uint32_t a4 = clamp_align(ptr_id, 0, 4);
                int lo = emit1("load.i32 " + vref(ptr_id) + " align " + std::to_string(a0));
                int hi = emit1("load.i8 " + vref(ptr_id) + "+4 align " + std::to_string(a4));
                int lo64 = emit1("zext.i64 " + vref(lo));
                int hi64 = emit1("zext.i64 " + vref(hi));
                int sh = emit1("iconst.i64 32");
                int hi_s = emit1("shl.i64 " + vref(hi64) + ", " + vref(sh));
                val_map[res_name] = emit1("or.i64 " + vref(lo64) + ", " + vref(hi_s));
                return;
            }
            al = clamp_align(ptr_id, al, 0);
            if (auto sbit = slot_base.find(ptr_id); sbit != slot_base.end() && sbit->second.slot >= 0) {
                int64_t off = sbit->second.off;
                uint64_t sz = tc.alloc_size(rt);
                if (off < 0 || (uint64_t)off + sz > slots[sbit->second.slot].size) {
                    int z = emit1(std::string("iconst.") + tc.ptr_int_ty() + " 0");
                    ptr_id = emit1("ptradd " + vref(ptr_id) + ", " + vref(z) + " * 1");
                }
            }
            std::string lt = lir_ty_of(tc, rt);
            int id = emit1("load." + lt + " " + vref(ptr_id) + " align " + std::to_string(al) + (is_volatile ? " volatile" : "") + tbaa_suffix(line, lt));
            if (is_i1(tc, rt)) {
                int one = emit1("iconst.i8 1");
                id = emit1("and.i8 " + vref(id) + ", " + vref(one));
            }
            val_map[res_name] = id;
            return;
        }

        // ---- store ----
        if (op == "store") {
            bool is_atomic = cur.eat_kw("atomic");
            bool is_volatile = cur.eat_kw("volatile");
            auto vty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            if (!cur.eat(',')) die("expected ',' in store: " + line);
            auto pty = parse_type(cur);
            auto ptok = read_operand_token(cur);
            int val_id = materialize(vty, vtok);
            int ptr_id = materialize(pty, ptok);
            std::string order;
            if (is_atomic) {
                if (cur.eat_kw("syncscope")) cur.skip_balanced('(', ')');
                order = map_order(cur.read_word());
            }
            uint32_t align = tc.abi_align(vty);
            while (cur.eat(',')) {
                if (cur.eat_kw("align")) {
                    align = (uint32_t)std::stoul(std::string(cur.read_word()));
                } else {
                    break;
                }
            }
            auto rt = tc.resolve(vty);
            if (is_atomic) {
                emit0("astore " + vref(val_id) + ", " + vref(ptr_id) + " " + order);
                return;
            }
            uint32_t al = align_to_log2(align);
            if (is_agg_type(tc, rt)) {
                copy_agg(rt, ptr_id, al, val_id, align_to_log2(rt->abi_align));
                return;
            }
            if (rt->kind == TyKind::Int && rt->bits == 24) {
                uint32_t a0 = clamp_align(ptr_id, std::min<uint32_t>(al, 1), 0);
                uint32_t a2 = clamp_align(ptr_id, 0, 2);
                int lo = emit1("trunc.i16 " + vref(val_id));
                int sh = emit1("iconst.i32 16");
                int hi32 = emit1("lshr.i32 " + vref(val_id) + ", " + vref(sh));
                int hi = emit1("trunc.i8 " + vref(hi32));
                emit0("store " + vref(lo) + ", " + vref(ptr_id) + " align " + std::to_string(a0));
                emit0("store " + vref(hi) + ", " + vref(ptr_id) + "+2 align " + std::to_string(a2));
                return;
            }
            if (rt->kind == TyKind::Int && rt->bits == 40) {
                uint32_t a0 = clamp_align(ptr_id, std::min<uint32_t>(al, 2), 0);
                uint32_t a4 = clamp_align(ptr_id, 0, 4);
                int lo = emit1("trunc.i32 " + vref(val_id));
                int sh = emit1("iconst.i64 32");
                int hi64 = emit1("lshr.i64 " + vref(val_id) + ", " + vref(sh));
                int hi = emit1("trunc.i8 " + vref(hi64));
                emit0("store " + vref(lo) + ", " + vref(ptr_id) + " align " + std::to_string(a0));
                emit0("store " + vref(hi) + ", " + vref(ptr_id) + "+4 align " + std::to_string(a4));
                return;
            }
            al = clamp_align(ptr_id, al, 0);
            if (auto sbit = slot_base.find(ptr_id); sbit != slot_base.end() && sbit->second.slot >= 0) {
                int64_t off = sbit->second.off;
                uint64_t sz = tc.alloc_size(rt);
                if (off < 0 || (uint64_t)off + sz > slots[sbit->second.slot].size) {
                    int z = emit1(std::string("iconst.") + tc.ptr_int_ty() + " 0");
                    ptr_id = emit1("ptradd " + vref(ptr_id) + ", " + vref(z) + " * 1");
                }
            }
            std::string lt = lir_ty_of(tc, rt);
            emit0("store " + vref(val_id) + ", " + vref(ptr_id) + " align " + std::to_string(al) + (is_volatile ? " volatile" : "") + tbaa_suffix(line, lt));
            return;
        }

        // ---- getelementptr ----
        if (op == "getelementptr") {
            bool inbounds = false;
            while (true) {
                if (cur.eat_kw("inbounds")) { inbounds = true; continue; }
                if (cur.eat_kw("nuw") || cur.eat_kw("nusw")) continue;
                break;
            }
            auto base_ty = parse_type(cur);
            if (!cur.eat(',')) die("expected ',' in gep: " + line);
            auto pty = parse_type(cur);
            auto ptok = read_operand_token(cur);
            int cur_ptr = materialize(pty, ptok);
            SlotBase sb = {-1, 0};
            auto sbit = slot_base.find(cur_ptr);
            if (sbit != slot_base.end()) sb = sbit->second;

            int64_t const_off = 0;
            bool has_dyn = false;
            TypePtr cur_ty = base_ty;
            bool first = true;
            while (cur.eat(',')) {
                auto ity = parse_type(cur);
                auto itok = read_operand_token(cur);
                bool is_const = (!itok.empty() && (itok[0] == '-' || std::isdigit((unsigned char)itok[0])));
                int64_t cidx = is_const ? std::stoll(std::string(itok)) : 0;
                if (first) {
                    first = false;
                    uint64_t stride = tc.alloc_size(cur_ty);
                    if (is_const) {
                        const_off += cidx * (int64_t)stride;
                    } else if (stride > 0) {
                        has_dyn = true;
                        int iv = materialize(ity, itok);
                        iv = coerce_ptr_int(iv, lir_ty_of(tc, ity), true);
                        if (stride <= 16383) {
                            cur_ptr = emit1("ptradd " + vref(cur_ptr) + ", " + vref(iv) + " * " + std::to_string(stride) + (inbounds ? " inbounds" : ""));
                        } else {
                            std::string pt = tc.ptr_int_ty();
                            int sc = emit1("iconst." + pt + " " + std::to_string((int64_t)stride));
                            int prod = emit1("mul." + pt + " " + vref(iv) + ", " + vref(sc));
                            cur_ptr = emit1("ptradd " + vref(cur_ptr) + ", " + vref(prod) + " * 1" + (inbounds ? " inbounds" : ""));
                        }
                    }
                } else {
                    auto rt = tc.resolve(cur_ty);
                    tc.compute_layout(rt);
                    if (rt->kind == TyKind::Struct) {
                        assert(is_const);
                        const_off += (int64_t)rt->field_offsets[(size_t)cidx];
                        cur_ty = rt->fields[(size_t)cidx];
                    } else if (rt->kind == TyKind::Array || rt->kind == TyKind::Vec) {
                        cur_ty = rt->elem;
                        uint64_t stride = tc.alloc_size(cur_ty);
                        if (is_const) {
                            const_off += cidx * (int64_t)stride;
                        } else if (stride > 0) {
                            has_dyn = true;
                            int iv = materialize(ity, itok);
                            iv = coerce_ptr_int(iv, lir_ty_of(tc, ity), true);
                            if (stride <= 16383) {
                                cur_ptr = emit1("ptradd " + vref(cur_ptr) + ", " + vref(iv) + " * " + std::to_string(stride) + (inbounds ? " inbounds" : ""));
                            } else {
                                std::string pt = tc.ptr_int_ty();
                                int sc = emit1("iconst." + pt + " " + std::to_string((int64_t)stride));
                                int prod = emit1("mul." + pt + " " + vref(iv) + ", " + vref(sc));
                                cur_ptr = emit1("ptradd " + vref(cur_ptr) + ", " + vref(prod) + " * 1" + (inbounds ? " inbounds" : ""));
                            }
                        }
                    } else {
                        die("bad gep step type in: " + line);
                    }
                }
            }
            bool oob_slot = (!has_dyn && sb.slot >= 0 && (sb.off + const_off < 0 || (uint64_t)(sb.off + const_off) >= slots[sb.slot].size));
            if (const_off != 0) {
                if (!oob_slot && const_off >= -2147483648LL && const_off <= 2147483647LL) {
                    std::string off_s = (const_off > 0 ? "+" : "") + std::to_string(const_off);
                    cur_ptr = emit1("ptradd " + vref(cur_ptr) + off_s + (inbounds ? " inbounds" : ""));
                } else {
                    int ov = emit1(std::string("iconst.") + tc.ptr_int_ty() + " " + std::to_string(const_off));
                    cur_ptr = emit1("ptradd " + vref(cur_ptr) + ", " + vref(ov) + " * 1");
                    has_dyn = true;
                }
            }
            if (!has_dyn && sb.slot >= 0) {
                slot_base[cur_ptr] = SlotBase{sb.slot, sb.off + const_off};
            }
            val_map[res_name] = cur_ptr;
            val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Ptr});
            return;
        }

        // ---- integer & float binary ops ----
        if (op == "add" || op == "sub" || op == "mul" || op == "udiv" || op == "sdiv" ||
            op == "urem" || op == "srem" || op == "shl" || op == "lshr" || op == "ashr" ||
            op == "and" || op == "or" || op == "xor" ||
            op == "fadd" || op == "fsub" || op == "fmul" || op == "fdiv" || op == "frem") {
            skip_llvm_attrs(cur);
            auto ty = parse_type(cur);
            auto a_tok = read_operand_token(cur);
            cur.eat(',');
            auto b_tok = read_operand_token(cur);
            int a = materialize(ty, a_tok);
            int b = materialize(ty, b_tok);
            auto rt = tc.resolve(ty);
            val_llty[res_name] = rt;
            if (op == "frem") {
                bool f32 = (rt->kind == TyKind::Float);
                std::string fn = f32 ? "fmodf" : "fmod";
                std::string ft = f32 ? "f32" : "f64";
                needed_ext_fns.insert(fn);
                val_map[res_name] = emit1("call." + ft + " @" + fn + "(" + vref(a) + ", " + vref(b) + ") : (" + ft + ", " + ft + ") -> " + ft);
                return;
            }
            if (rt->kind == TyKind::Vec && is_i1(tc, rt->elem)) {
                auto ita = val_lir_ty.find(a);
                auto itb = val_lir_ty.find(b);
                if (ita != val_lir_ty.end() && itb != val_lir_ty.end() && ita->second == itb->second) {
                    int id = emit1(std::string(op) + "." + ita->second + " " + vref(a) + ", " + vref(b));
                    val_lir_ty[id] = ita->second;
                    val_map[res_name] = id;
                    return;
                }
                std::string mt = mask_int_ty(rt->count);
                int ma = to_int_mask(a, rt->count);
                int mb = to_int_mask(b, rt->count);
                int id = emit1(std::string(op) + "." + mt + " " + vref(ma) + ", " + vref(mb));
                val_lir_ty[id] = mt;
                val_map[res_name] = id;
                return;
            }
            std::string lt = lir_ty_of(tc, rt);
            int id = emit1(std::string(op) + "." + lt + " " + vref(a) + ", " + vref(b));
            if (is_i1(tc, rt) && (op == "add" || op == "sub" || op == "mul")) {
                int one = emit1("iconst.i8 1");
                id = emit1("and.i8 " + vref(id) + ", " + vref(one));
            }
            val_map[res_name] = id;
            return;
        }

        // ---- fneg ----
        if (op == "fneg") {
            skip_llvm_attrs(cur);
            auto ty = parse_type(cur);
            auto a_tok = read_operand_token(cur);
            int a = materialize(ty, a_tok);
            val_llty[res_name] = tc.resolve(ty);
            val_map[res_name] = emit1("fneg." + lir_ty_of(tc, ty) + " " + vref(a));
            return;
        }

        // ---- icmp ----
        if (op == "icmp") {
            skip_llvm_attrs(cur);
            auto pred = cur.read_word();
            auto ty = parse_type(cur);
            auto a_tok = read_operand_token(cur);
            cur.eat(',');
            auto b_tok = read_operand_token(cur);
            int a = materialize(ty, a_tok);
            int b = materialize(ty, b_tok);
            auto rt = tc.resolve(ty);
            if (rt->kind == TyKind::Vec) {
                std::string vt = lir_ty_of(tc, rt);
                auto res_ty = std::make_shared<LlType>();
                res_ty->kind = TyKind::Vec;
                res_ty->count = rt->count;
                res_ty->elem = std::make_shared<LlType>(LlType{TyKind::Int, 1});
                val_llty[res_name] = res_ty;
                // vcmp produces mask_type(vt), which has same width lanes as rt!
                int id = emit1("vcmp." + std::string(pred) + "." + vt + " " + vref(a) + ", " + vref(b));
                val_lir_ty[id] = vt;
                val_map[res_name] = id;
                return;
            }
            if (is_i1(tc, rt) && (pred == "slt" || pred == "sle" || pred == "sgt" || pred == "sge")) {
                a = emit1("neg.i8 " + vref(a));
                b = emit1("neg.i8 " + vref(b));
            }
            val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Int, 1});
            val_map[res_name] = emit1("icmp." + std::string(pred) + " " + vref(a) + ", " + vref(b));
            if (opts.emit_expect && (pred == "eq" || pred == "ne")) {
                auto parse_imm = [](std::string_view tok, int64_t& out) -> bool {
                    if (tok == "true") { out = 1; return true; }
                    if (tok == "false") { out = 0; return true; }
                    if (tok.empty()) return false;
                    size_t i = (tok[0] == '-') ? 1 : 0;
                    if (i >= tok.size()) return false;
                    for (; i < tok.size(); ++i) if (!std::isdigit((unsigned char)tok[i])) return false;
                    out = std::stoll(std::string(tok));
                    return true;
                };
                int64_t kv = 0;
                auto it_a = expect_val.find(std::string(a_tok));
                auto it_b = expect_val.find(std::string(b_tok));
                if (it_a != expect_val.end() && parse_imm(b_tok, kv)) {
                    bool eq = (it_a->second == kv);
                    expect_val[res_name] = (pred == "eq") ? (eq ? 1 : 0) : (eq ? 0 : 1);
                } else if (it_b != expect_val.end() && parse_imm(a_tok, kv)) {
                    bool eq = (it_b->second == kv);
                    expect_val[res_name] = (pred == "eq") ? (eq ? 1 : 0) : (eq ? 0 : 1);
                }
            }
            return;
        }

        // ---- fcmp ----
        if (op == "fcmp") {
            skip_llvm_attrs(cur);
            auto pred = cur.read_word();
            auto ty = parse_type(cur);
            auto a_tok = read_operand_token(cur);
            cur.eat(',');
            auto b_tok = read_operand_token(cur);
            int a = materialize(ty, a_tok);
            int b = materialize(ty, b_tok);
            auto rt = tc.resolve(ty);
            if (rt->kind == TyKind::Vec) {
                std::string vt = lir_ty_of(tc, rt);
                std::string mt = vec_mask_ty(vt);
                auto res_ty = std::make_shared<LlType>();
                res_ty->kind = TyKind::Vec;
                res_ty->count = rt->count;
                res_ty->elem = std::make_shared<LlType>(LlType{TyKind::Int, 1});
                val_llty[res_name] = res_ty;
                auto inv_vcmp = [&](const std::string& p) {
                    int u = emit1("vcmp." + p + "." + mt + " " + vref(a) + ", " + vref(b));
                    int ones = emit_vec_const_words(mt, ~uint64_t(0));
                    int r = emit1("xor." + mt + " " + vref(u) + ", " + vref(ones));
                    val_lir_ty[r] = mt;
                    return r;
                };
                int id = -1;
                if (pred == "true") id = emit_vec_const_words(mt, ~uint64_t(0));
                else if (pred == "false") id = emit_vec_const_words(mt, 0);
                else if (pred == "oeq" || pred == "olt" || pred == "ole" || pred == "ogt" || pred == "oge" || pred == "une") {
                    id = emit1("vcmp." + std::string(pred) + "." + mt + " " + vref(a) + ", " + vref(b));
                } else if (pred == "ult") id = inv_vcmp("oge");
                else if (pred == "ule") id = inv_vcmp("ogt");
                else if (pred == "ugt") id = inv_vcmp("ole");
                else if (pred == "uge") id = inv_vcmp("olt");
                else if (pred == "ueq") {
                    int lt = emit1("vcmp.olt." + mt + " " + vref(a) + ", " + vref(b));
                    int gt = emit1("vcmp.ogt." + mt + " " + vref(a) + ", " + vref(b));
                    int ne = emit1("or." + mt + " " + vref(lt) + ", " + vref(gt));
                    int ones = emit_vec_const_words(mt, ~uint64_t(0));
                    id = emit1("xor." + mt + " " + vref(ne) + ", " + vref(ones));
                } else if (pred == "one") {
                    int lt = emit1("vcmp.olt." + mt + " " + vref(a) + ", " + vref(b));
                    int gt = emit1("vcmp.ogt." + mt + " " + vref(a) + ", " + vref(b));
                    id = emit1("or." + mt + " " + vref(lt) + ", " + vref(gt));
                } else if (pred == "ord") {
                    int oa = emit1("vcmp.oeq." + mt + " " + vref(a) + ", " + vref(a));
                    int ob = emit1("vcmp.oeq." + mt + " " + vref(b) + ", " + vref(b));
                    id = emit1("and." + mt + " " + vref(oa) + ", " + vref(ob));
                } else if (pred == "uno") {
                    int ua = emit1("vcmp.une." + mt + " " + vref(a) + ", " + vref(a));
                    int ub = emit1("vcmp.une." + mt + " " + vref(b) + ", " + vref(b));
                    id = emit1("or." + mt + " " + vref(ua) + ", " + vref(ub));
                } else {
                    die("unhandled vector fcmp pred: " + std::string(pred));
                }
                val_lir_ty[id] = mt;
                val_map[res_name] = id;
                return;
            }
            val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Int, 1});
            if (pred == "true") { val_map[res_name] = emit1("iconst.i8 1"); return; }
            if (pred == "false") { val_map[res_name] = emit1("iconst.i8 0"); return; }
            if (pred == "ord") {
                int u = emit1("fcmp.uno " + vref(a) + ", " + vref(b));
                int o = emit1("iconst.i8 1");
                val_map[res_name] = emit1("xor.i8 " + vref(u) + ", " + vref(o));
                return;
            }
            if (pred == "ult" || pred == "ule" || pred == "ugt" || pred == "uge") {
                std::string inv = (pred == "ult") ? "oge" : (pred == "ule") ? "ogt" : (pred == "ugt") ? "ole" : "olt";
                int u = emit1("fcmp." + inv + " " + vref(a) + ", " + vref(b));
                int o = emit1("iconst.i8 1");
                val_map[res_name] = emit1("xor.i8 " + vref(u) + ", " + vref(o));
                return;
            }
            val_map[res_name] = emit1("fcmp." + std::string(pred) + " " + vref(a) + ", " + vref(b));
            return;
        }

        // ---- casts ----
        if (op == "trunc" || op == "zext" || op == "sext" || op == "fptrunc" || op == "fpext" ||
            op == "fptoui" || op == "fptosi" || op == "uitofp" || op == "sitofp" ||
            op == "ptrtoint" || op == "inttoptr" || op == "bitcast") {
            skip_llvm_attrs(cur);
            auto src_ty = parse_type(cur);
            auto a_tok = read_operand_token(cur);
            if (!cur.eat_kw("to")) die("expected 'to' in cast: " + line);
            auto dst_ty = parse_type(cur);
            int a = materialize(src_ty, a_tok);
            auto st = tc.resolve(src_ty);
            auto dt = tc.resolve(dst_ty);
            val_llty[res_name] = dt;
            std::string slt = lir_ty_of(tc, st);
            std::string dlt = lir_ty_of(tc, dt);

            if (op == "sext" && st->kind == TyKind::Vec && is_i1(tc, st->elem)) {
                auto it = val_lir_ty.find(a);
                if (it != val_lir_ty.end() && it->second == dlt) {
                    val_map[res_name] = a;
                    return;
                }
                int m = to_int_mask(a, st->count);
                int ones = emit_vec_const_words(dlt, ~uint64_t(0));
                int zero = emit_vec_const_words(dlt, 0);
                int id = emit1("vop.choose." + dlt + " (" + vref(m) + ", " + vref(ones) + ", " + vref(zero) + ")");
                val_lir_ty[id] = dlt;
                val_map[res_name] = id;
                return;
            }
            if (op == "zext" && st->kind == TyKind::Vec && is_i1(tc, st->elem)) {
                std::string lane = vec_lane_ty(dlt);
                int one_s = emit1("iconst." + lane + " 1");
                int one_v = emit1("splat." + dlt + " " + vref(one_s));
                auto it = val_lir_ty.find(a);
                if (it != val_lir_ty.end() && it->second == dlt) {
                    int id = emit1("and." + dlt + " " + vref(a) + ", " + vref(one_v));
                    val_lir_ty[id] = dlt;
                    val_map[res_name] = id;
                    return;
                }
                int m = to_int_mask(a, st->count);
                int zero = emit_vec_const_words(dlt, 0);
                int id = emit1("vop.choose." + dlt + " (" + vref(m) + ", " + vref(one_v) + ", " + vref(zero) + ")");
                val_lir_ty[id] = dlt;
                val_map[res_name] = id;
                return;
            }
            if (op == "trunc" && dt->kind == TyKind::Vec && is_i1(tc, dt->elem)) {
                std::string lane = vec_lane_ty(slt);
                int one_s = emit1("iconst." + lane + " 1");
                int one_v = emit1("splat." + slt + " " + vref(one_s));
                int zero = emit_vec_const_words(slt, 0);
                int masked = emit1("and." + slt + " " + vref(a) + ", " + vref(one_v));
                int id = emit1("vcmp.ne." + slt + " " + vref(masked) + ", " + vref(zero));
                val_lir_ty[id] = slt;
                val_map[res_name] = id;
                return;
            }
            if (op == "trunc" && dt->kind == TyKind::Int && dt->bits < 8) {
                int v = (slt == "i8") ? a : emit1("trunc.i8 " + vref(a));
                int mask = emit1("iconst.i8 " + std::to_string((1 << dt->bits) - 1));
                int id = emit1("and.i8 " + vref(v) + ", " + vref(mask));
                val_lir_ty[id] = "i8";
                val_map[res_name] = id;
                return;
            }
            if (op == "zext" && is_i1(tc, st)) {
                val_map[res_name] = (dlt == "i8") ? a : emit1("zext." + dlt + " " + vref(a));
                return;
            }
            if (op == "sext" && is_i1(tc, st)) {
                int neg = emit1("neg.i8 " + vref(a));
                val_map[res_name] = (dlt == "i8") ? neg : emit1("sext." + dlt + " " + vref(neg));
                return;
            }
            if (op == "ptrtoint") {
                std::string pt = tc.ptr_int_ty();
                int pv = emit1("ptrtoint." + pt + " " + vref(a));
                if (dlt == pt) { val_map[res_name] = pv; return; }
                int tr = (pt == "i32" && (dlt == "i64" || dlt == "i128"))
                             ? emit1("zext." + dlt + " " + vref(pv))
                             : emit1("trunc." + dlt + " " + vref(pv));
                if (is_i1(tc, dt)) {
                    int one = emit1("iconst.i8 1");
                    tr = emit1("and.i8 " + vref(tr) + ", " + vref(one));
                }
                val_map[res_name] = tr;
                return;
            }
            if (op == "inttoptr") {
                int pv = coerce_ptr_int(a, slt, false);
                val_map[res_name] = emit1("inttoptr.ptr " + vref(pv));
                return;
            }
            if (op == "fpext" && st->kind == TyKind::Half && dt->kind == TyKind::Float) {
                val_map[res_name] = emit1("htof.f32 " + vref(a));
                return;
            }
            if (op == "fptrunc" && st->kind == TyKind::Float && dt->kind == TyKind::Half) {
                val_map[res_name] = emit1("ftoh.i16 " + vref(a));
                return;
            }
            if (op == "bitcast") {
                if (st->kind == TyKind::Vec && is_i1(tc, st->elem) && dt->kind == TyKind::Int) {
                    int m = to_int_mask(a, st->count);
                    std::string mt = mask_int_ty(st->count);
                    int r = coerce_int_ty(m, mt, dlt);
                    if (dt->bits < 8) {
                        int km = emit1("iconst.i8 " + std::to_string((1 << dt->bits) - 1));
                        r = emit1("and.i8 " + vref(r) + ", " + vref(km));
                    }
                    val_lir_ty[r] = dlt;
                    val_map[res_name] = r;
                    return;
                }
                if (st->kind == TyKind::Int && dt->kind == TyKind::Vec && is_i1(tc, dt->elem)) {
                    std::string mt = mask_int_ty(dt->count);
                    int r = coerce_int_ty(a, slt, mt);
                    val_lir_ty[r] = mt;
                    val_map[res_name] = r;
                    return;
                }
                if (slt == dlt) { val_map[res_name] = a; return; }
                int id = emit1("bitcast." + dlt + " " + vref(a));
                val_lir_ty[id] = dlt;
                val_map[res_name] = id;
                return;
            }
            if (slt == dlt && (op == "trunc" || op == "zext" || op == "sext")) {
                val_map[res_name] = a;
                return;
            }
            val_map[res_name] = emit1(std::string(op) + "." + dlt + " " + vref(a));
            return;
        }

        // ---- select ----
        if (op == "select") {
            skip_llvm_attrs(cur);
            auto cty = parse_type(cur);
            auto ctok = read_operand_token(cur);
            cur.eat(',');
            auto tty = parse_type(cur);
            auto ttok = read_operand_token(cur);
            cur.eat(',');
            auto fty = parse_type(cur);
            auto ftok = read_operand_token(cur);
            int c = materialize(cty, ctok);
            int tv = materialize(tty, ttok);
            int fv = materialize(fty, ftok);
            auto rt = tc.resolve(tty);
            auto crt = tc.resolve(cty);
            val_llty[res_name] = rt;
            std::string lt = is_agg_type(tc, rt) ? "ptr" : lir_ty_of(tc, rt);
            if (crt->kind == TyKind::Vec) {
                std::string want_m = vec_mask_ty(lt);
                auto it = val_lir_ty.find(c);
                if (it != val_lir_ty.end() && it->second == want_m) {
                    int id = emit1("vsel." + lt + " " + vref(c) + ", " + vref(tv) + ", " + vref(fv));
                    val_lir_ty[id] = lt;
                    val_map[res_name] = id;
                    return;
                }
                int m = to_int_mask(c, crt->count);
                int id = emit1("vop.choose." + lt + " (" + vref(m) + ", " + vref(tv) + ", " + vref(fv) + ")");
                val_lir_ty[id] = lt;
                val_map[res_name] = id;
                return;
            }
            val_map[res_name] = emit1("select." + lt + " " + vref(c) + ", " + vref(tv) + ", " + vref(fv));
            return;
        }

        // ---- fence ----
        if (op == "fence") {
            if (cur.eat_kw("syncscope")) cur.skip_balanced('(', ')');
            auto ord = map_order(cur.read_word());
            emit0("fence " + ord);
            return;
        }

        // ---- atomicrmw ----
        if (op == "atomicrmw") {
            cur.eat_kw("volatile");
            auto rmw_op = cur.read_word();
            auto pty = parse_type(cur);
            auto ptok = read_operand_token(cur);
            cur.eat(',');
            auto vty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            if (cur.eat_kw("syncscope")) cur.skip_balanced('(', ')');
            auto ord = map_order(cur.read_word());
            int p = materialize(pty, ptok);
            int v = materialize(vty, vtok);
            std::string lt = lir_ty_of(tc, vty);
            val_llty[res_name] = tc.resolve(vty);
            val_map[res_name] = emit1("armw." + std::string(rmw_op) + "." + lt + " " + vref(v) + ", " + vref(p) + " " + ord);
            return;
        }

        // ---- cmpxchg ----
        if (op == "cmpxchg") {
            bool weak = cur.eat_kw("weak");
            cur.eat_kw("volatile");
            auto pty = parse_type(cur);
            auto ptok = read_operand_token(cur);
            cur.eat(',');
            auto ety = parse_type(cur);
            auto etok = read_operand_token(cur);
            cur.eat(',');
            auto dty = parse_type(cur);
            auto dtok = read_operand_token(cur);
            if (cur.eat_kw("syncscope")) cur.skip_balanced('(', ')');
            auto sord = map_order(cur.read_word());
            auto ford = map_order(cur.read_word());
            int p = materialize(pty, ptok);
            int e = materialize(ety, etok);
            int d = materialize(dty, dtok);
            int ok = emit1("acas " + vref(p) + ", " + vref(e) + ", " + vref(d) + " " + sord + " " + ford + (weak ? " weak" : ""));
            cas_map[res_name] = CasPair{ok, p, e, lir_ty_of(tc, ety)};
            return;
        }

        // ---- extractvalue ----
        if (op == "extractvalue") {
            auto aty = parse_type(cur);
            auto atok = read_operand_token(cur);
            cur.eat(',');
            uint32_t idx = (uint32_t)std::stoul(std::string(cur.read_word()));
            std::string akey(atok);
            if (auto it = ovf_map.find(akey); it != ovf_map.end()) {
                val_map[res_name] = (idx == 0) ? it->second.val_id : it->second.flag_id;
                val_llty[res_name] = (idx == 0) ? tc.resolve(aty)->fields[0] : std::make_shared<LlType>(LlType{TyKind::Int, 1});
                return;
            }
            if (auto it = cas_map.find(akey); it != cas_map.end()) {
                if (idx == 1) {
                    val_map[res_name] = it->second.ok_id;
                    val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Int, 1});
                } else {
                    int ld = emit1("aload." + it->second.ty + " " + vref(it->second.ptr_id) + " relaxed");
                    val_map[res_name] = emit1("select." + it->second.ty + " " + vref(it->second.ok_id) + ", " + vref(it->second.exp_id) + ", " + vref(ld));
                    val_llty[res_name] = tc.resolve(aty)->fields[0];
                }
                return;
            }
            if (unwrap_vec_wrapper(tc, aty)) {
                assert(idx == 0);
                val_map[res_name] = materialize(aty, atok);
                val_llty[res_name] = unwrap_vec_wrapper(tc, aty);
                return;
            }
            // Aggregate value in a stack slot.
            auto rt = tc.resolve(aty);
            tc.compute_layout(rt);
            int p = materialize(rt, atok);
            TypePtr fty;
            uint64_t foff = 0;
            if (rt->kind == TyKind::Struct) {
                fty = rt->fields[idx];
                foff = rt->field_offsets[idx];
            } else if (rt->kind == TyKind::Array) {
                fty = rt->elem;
                foff = idx * tc.alloc_size(fty);
            } else die("bad extractvalue agg: " + line);
            uint32_t al = clamp_align(p, align_to_log2(tc.abi_align(fty)), (int64_t)foff);
            std::string off_s = foff ? ("+" + std::to_string(foff)) : "";
            val_map[res_name] = emit1("load." + lir_ty_of(tc, fty) + " " + vref(p) + off_s + " align " + std::to_string(al));
            val_llty[res_name] = tc.resolve(fty);
            return;
        }

        // ---- insertelement / extractelement ----
        if (op == "insertelement") {
            auto vty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            cur.eat(',');
            auto ety = parse_type(cur);
            auto etok = read_operand_token(cur);
            cur.eat(',');
            auto ity = parse_type(cur);
            auto itok = read_operand_token(cur);
            int vec = materialize(vty, vtok);
            int elem = materialize(ety, etok);
            auto rv = tc.resolve(vty);
            val_llty[res_name] = rv;
            bool is_const = (!itok.empty() && std::isdigit((unsigned char)itok[0]));
            if (is_const) {
                val_map[res_name] = emit1("vinsert." + std::string(itok) + "." + lir_ty_of(tc, rv) + " " + vref(vec) + ", " + vref(elem));
            } else {
                tc.compute_layout(rv);
                int s = alloc_slot((uint32_t)rv->alloc_size, rv->abi_align);
                int sp = emit_slotaddr(s);
                uint32_t val_al = align_to_log2(rv->abi_align);
                std::string vt = lir_ty_of(tc, rv);
                std::string elt = lir_ty_of(tc, ety);
                uint64_t esz = tc.alloc_size(ety);
                emit0("store " + vref(vec) + ", " + vref(sp) + " align " + std::to_string(val_al));
                int iv = materialize(ity, itok);
                iv = coerce_ptr_int(iv, lir_ty_of(tc, ity), false);
                int ep = emit1("ptradd " + vref(sp) + ", " + vref(iv) + " * " + std::to_string(esz));
                emit0("store " + vref(elem) + ", " + vref(ep) + " align " + std::to_string(align_to_log2((uint32_t)esz)));
                val_map[res_name] = emit1("load." + vt + " " + vref(sp) + " align " + std::to_string(val_al));
            }
            return;
        }
        if (op == "extractelement") {
            auto vty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            cur.eat(',');
            auto ity = parse_type(cur);
            auto itok = read_operand_token(cur);
            int vec = materialize(vty, vtok);
            auto rv = tc.resolve(vty);
            auto ety = tc.resolve(rv->elem);
            val_llty[res_name] = ety;
            bool is_const = (!itok.empty() && std::isdigit((unsigned char)itok[0]));
            if (is_const) {
                val_map[res_name] = emit1("vextract." + std::string(itok) + "." + lir_ty_of(tc, ety) + " " + vref(vec));
            } else {
                tc.compute_layout(rv);
                int s = alloc_slot((uint32_t)rv->alloc_size, rv->abi_align);
                int sp = emit_slotaddr(s);
                uint32_t val_al = align_to_log2(rv->abi_align);
                std::string vt = lir_ty_of(tc, rv);
                std::string elt = lir_ty_of(tc, ety);
                uint64_t esz = tc.alloc_size(ety);
                emit0("store " + vref(vec) + ", " + vref(sp) + " align " + std::to_string(val_al));
                int iv = materialize(ity, itok);
                iv = coerce_ptr_int(iv, lir_ty_of(tc, ity), false);
                int ep = emit1("ptradd " + vref(sp) + ", " + vref(iv) + " * " + std::to_string(esz));
                val_map[res_name] = emit1("load." + elt + " " + vref(ep) + " align " + std::to_string(align_to_log2((uint32_t)esz)));
            }
            return;
        }
        if (op == "shufflevector") {
            auto vty1 = parse_type(cur);
            auto vtok1 = read_operand_token(cur);
            cur.eat(',');
            auto vty2 = parse_type(cur);
            auto vtok2 = read_operand_token(cur);
            cur.eat(',');
            auto mty = parse_type(cur);
            cur.ws();
            auto rm = tc.resolve(mty);
            std::vector<int> idxs;
            if (cur.eat_kw("zeroinitializer")) {
                idxs.assign(rm->count, 0);
            } else if (cur.eat('<')) {
                while (!cur.eof() && cur.peek() != '>') {
                    auto _ity = parse_type(cur);
                    (void)_ity;
                    cur.ws();
                    auto tok = read_operand_token(cur);
                    if (tok == "poison" || tok == "undef") idxs.push_back(0);
                    else idxs.push_back(std::stoi(std::string(tok)));
                    cur.eat(',');
                }
                cur.eat('>');
            } else {
                die("bad shufflevector mask: " + line);
            }
            auto rv1 = tc.resolve(vty1);
            int n_in = (int)rv1->count;
            auto ret_vty = std::make_shared<LlType>();
            ret_vty->kind = TyKind::Vec;
            ret_vty->elem = rv1->elem;
            ret_vty->count = (uint64_t)idxs.size();
            tc.compute_layout(ret_vty);
            std::string rvt = lir_ty_of(tc, ret_vty);
            val_llty[res_name] = ret_vty;

            bool all_first = true;
            for (int x : idxs) if (x >= n_in) { all_first = false; break; }
            bool is_concat = ((int)idxs.size() == 2 * n_in);
            if (is_concat) {
                for (int k = 0; k < (int)idxs.size(); ++k) if (idxs[k] != k) { is_concat = false; break; }
            }
            int v1 = materialize(vty1, vtok1);
            if (is_i1(tc, rv1->elem)) {
                std::string omt = mask_int_ty((uint64_t)idxs.size());
                int m1 = to_int_mask(v1, (uint64_t)n_in);
                std::string imt = mask_int_ty((uint64_t)n_in);
                bool is_prefix = all_first;
                if (is_prefix) {
                    for (size_t k = 0; k < idxs.size(); ++k) {
                        if (idxs[k] != (int)k) { is_prefix = false; break; }
                    }
                }
                if (is_prefix) {
                    int r = coerce_int_ty(m1, imt, omt);
                    if (idxs.size() < 8) {
                        int km = emit1("iconst.i8 " + std::to_string((1 << idxs.size()) - 1));
                        r = emit1("and.i8 " + vref(r) + ", " + vref(km));
                    }
                    val_lir_ty[r] = omt;
                    val_map[res_name] = r;
                    return;
                }
                int m2 = all_first ? m1 : to_int_mask(materialize(vty2, vtok2), (uint64_t)n_in);
                int m1w = coerce_int_ty(m1, imt, omt);
                int m2w = all_first ? m1w : coerce_int_ty(m2, imt, omt);
                int acc = emit1("iconst." + omt + " 0");
                int one = emit1("iconst." + omt + " 1");
                for (size_t k = 0; k < idxs.size(); ++k) {
                    int idx = idxs[k];
                    int src = (idx < n_in) ? m1w : m2w;
                    int bit_i = (idx < n_in) ? idx : (idx - n_in);
                    int b = src;
                    if (bit_i != 0) {
                        int sh = emit1("iconst." + omt + " " + std::to_string(bit_i));
                        b = emit1("lshr." + omt + " " + vref(src) + ", " + vref(sh));
                    }
                    b = emit1("and." + omt + " " + vref(b) + ", " + vref(one));
                    if (k != 0) {
                        int sh = emit1("iconst." + omt + " " + std::to_string((int)k));
                        b = emit1("shl." + omt + " " + vref(b) + ", " + vref(sh));
                    }
                    acc = emit1("or." + omt + " " + vref(acc) + ", " + vref(b));
                }
                val_lir_ty[acc] = omt;
                val_map[res_name] = acc;
                return;
            }
            if (all_first) {
                std::string ls;
                for (size_t k = 0; k < idxs.size(); ++k) {
                    if (k) ls += ", ";
                    ls += std::to_string(idxs[k]);
                }
                val_map[res_name] = emit1("vop.swizzle." + rvt + " (" + vref(v1) + ") lanes [" + ls + "]");
            } else if (is_concat) {
                int v2 = materialize(vty2, vtok2);
                val_map[res_name] = emit1("vop.concat." + rvt + " (" + vref(v1) + ", " + vref(v2) + ")");
            } else {
                int v2 = materialize(vty2, vtok2);
                std::string ls;
                for (size_t k = 0; k < idxs.size(); ++k) {
                    if (k) ls += ", ";
                    ls += std::to_string(idxs[k]);
                }
                val_map[res_name] = emit1("vop.shuffle." + rvt + " (" + vref(v1) + ", " + vref(v2) + ") lanes [" + ls + "]");
            }
            return;
        }

        // ---- call ----
        if (op == "call") {
            translate_call(cur, res_name, line);
            return;
        }

        die("unhandled LLVM instruction: " + line);
    }

    void translate_call(Cursor& cur, const std::string& res_name, const std::string& line) {
        ParamAttrs ret_pa;
        skip_llvm_attrs(cur, &ret_pa);
        auto ret_ty = parse_type(cur);

        // Optional explicit function signature for varargs: `(ptr, ptr, ...)`
        bool has_vararg_sig = false;
        size_t nfixed = 0;
        cur.ws();
        if (cur.peek() == '(') {
            cur.p++;
            size_t cnt = 0;
            if (!cur.eat(')')) {
                while (true) {
                    if (cur.starts_with("...")) {
                        cur.p += 3;
                        has_vararg_sig = true;
                        nfixed = cnt;
                        cur.eat(')');
                        break;
                    }
                    ParamAttrs dummy;
                    skip_llvm_attrs(cur, &dummy);
                    parse_type(cur);
                    skip_llvm_attrs(cur, &dummy);
                    cnt++;
                    if (cur.eat(')')) break;
                    cur.eat(',');
                }
            }
        }

        // Inline asm?
        if (cur.eat_kw("asm")) {
            while (cur.eat_kw("sideeffect") || cur.eat_kw("alignstack") || cur.eat_kw("inteldialect") || cur.eat_kw("unwind")) {}
            auto tpl_raw = cur.read_quoted_raw();
            cur.eat(',');
            auto con_raw = cur.read_quoted_raw();
            std::string tpl = unescape_llvm_str(tpl_raw);
            std::string con = unescape_llvm_str(con_raw);
            // Parse args (...)
            std::vector<int> args;
            if (cur.eat('(')) {
                if (!cur.eat(')')) {
                    do {
                        auto aty = parse_type(cur);
                        skip_llvm_attrs(cur);
                        auto atok = read_operand_token(cur);
                        args.push_back(materialize(aty, atok));
                    } while (cur.eat(','));
                    cur.eat(')');
                }
            }
            if (tpl.empty() && args.empty()) {
                emit0("sys.barrier");
            } else if (tpl.empty() && args.size() == 1) {
                emit0("sys.keep " + vref(args[0]));
            } else if (tpl == "isb" || tpl == "pause") {
                emit0("sys.spin");
            } else if (tpl.find("cntvct_el0") != std::string::npos) {
                val_map[res_name] = emit1("sys.cycles.i64");
                val_llty[res_name] = tc.resolve(ret_ty);
            } else if (tpl == "rdtsc") {
                int v = emit1("sys.cycles.i64");
                auto rt_r = tc.resolve(ret_ty);
                if (is_agg_type(tc, rt_r)) {
                    int s = alloc_slot(8, 4);
                    int sp = emit_slotaddr(s);
                    int lo = emit1("trunc.i32 " + vref(v));
                    int sh = emit1("iconst.i64 32");
                    int hi64 = emit1("lshr.i64 " + vref(v) + ", " + vref(sh));
                    int hi = emit1("trunc.i32 " + vref(hi64));
                    emit0("store " + vref(lo) + ", " + vref(sp) + " align 2");
                    emit0("store " + vref(hi) + ", " + vref(sp) + "+4 align 2");
                    val_map[res_name] = sp;
                } else {
                    val_map[res_name] = v;
                }
                val_llty[res_name] = rt_r;
            } else if (tpl.find("stmxcsr") != std::string::npos && args.size() >= 1) {
                emit0("sys.fpsave " + vref(args[0]));
            } else if (tpl.find("fpcr") != std::string::npos) {
                int s = alloc_slot(8, 8);
                int sp = emit_slotaddr(s);
                emit0("sys.fpsave " + vref(sp));
                val_map[res_name] = emit1("load.i64 " + vref(sp) + " align 3");
                val_llty[res_name] = tc.resolve(ret_ty);
            } else if (tpl.find("%%gs:") != std::string::npos || tpl.find("%gs:") != std::string::npos) {
                if (res_name.empty() && args.size() >= 2) {
                    // movq %0, %%gs:(%1) -> inputs (val, off), sys.gsstore takes (off, val)
                    emit0("sys.gsstore " + vref(args[1]) + ", " + vref(args[0]));
                } else if (args.size() >= 1) {
                    val_map[res_name] = emit1("sys.gsload.i64 " + vref(args[0]));
                    val_llty[res_name] = tc.resolve(ret_ty);
                }
            } else if (tpl == "cpuid" && args.size() >= 2) {
                int s = alloc_slot(16, 4);
                int sp = emit_slotaddr(s);
                emit0("sys.cpuid " + vref(sp) + ", " + vref(args[0]) + ", " + vref(args[1]));
                val_map[res_name] = sp;
                val_llty[res_name] = tc.resolve(ret_ty);
            } else if (tpl == "xgetbv" && args.size() >= 1) {
                int v = emit1("sys.xgetbv.i64 " + vref(args[0]));
                auto rt_r = tc.resolve(ret_ty);
                if (is_agg_type(tc, rt_r)) {
                    int s = alloc_slot(8, 4);
                    int sp = emit_slotaddr(s);
                    int lo = emit1("trunc.i32 " + vref(v));
                    int sh = emit1("iconst.i64 32");
                    int hi64 = emit1("lshr.i64 " + vref(v) + ", " + vref(sh));
                    int hi = emit1("trunc.i32 " + vref(hi64));
                    emit0("store " + vref(lo) + ", " + vref(sp) + " align 2");
                    emit0("store " + vref(hi) + ", " + vref(sp) + "+4 align 2");
                    val_map[res_name] = sp;
                } else {
                    val_map[res_name] = v;
                }
                val_llty[res_name] = rt_r;
            } else if (tpl.find("rdsvl") != std::string::npos) {
                val_map[res_name] = emit1("sys.svl.i64");
                val_llty[res_name] = tc.resolve(ret_ty);
            } else if (tpl.find("tpidrro_el0") != std::string::npos) {
                val_map[res_name] = emit1("sys.tpidrro.i64");
                val_llty[res_name] = tc.resolve(ret_ty);
            } else {
                die("unhandled inline asm '" + tpl + "' (" + con + ") in: " + line);
            }
            return;
        }

        // Callee: @sym or %val
        auto callee_tok = read_operand_token(cur);
        bool is_direct = (!callee_tok.empty() && callee_tok[0] == '@');
        std::string callee_name = is_direct ? clean_sym_name(callee_tok) : "";
        int callee_vid = is_direct ? -1 : materialize(std::make_shared<LlType>(LlType{TyKind::Ptr}), callee_tok);

        // Parse argument list
        struct CallArg {
            TypePtr ty;
            ParamAttrs pa;
            std::string_view raw;
            int vid = -1;
        };
        std::vector<CallArg> args;
        if (!cur.eat('(')) die("expected '(' in call: " + line);
        if (!cur.eat(')')) {
            while (true) {
                CallArg ca;
                ca.ty = parse_type(cur);
                skip_llvm_attrs(cur, &ca.pa);
                ca.raw = read_operand_token(cur);
                args.push_back(ca);
                if (cur.eat(')')) break;
                cur.eat(',');
            }
        }

        // ---- LLVM Intrinsics ----
        if (is_direct && callee_name.rfind("llvm.", 0) == 0) {
            if (callee_name == "llvm.experimental.noalias.scope.decl" || callee_name == "llvm.assume" ||
                callee_name.rfind("llvm.lifetime.", 0) == 0 || callee_name.rfind("llvm.dbg.", 0) == 0) {
                return;
            }
            if (callee_name.rfind("llvm.memcpy.", 0) == 0) {
                int dst = materialize(args[0].ty, args[0].raw);
                int src = materialize(args[1].ty, args[1].raw);
                int len = coerce_ptr_int(materialize(args[2].ty, args[2].raw), lir_ty_of(tc, args[2].ty), false);
                emit0("memcpy " + vref(dst) + ", " + vref(src) + ", " + vref(len));
                return;
            }
            if (callee_name.rfind("llvm.memmove.", 0) == 0) {
                int dst = materialize(args[0].ty, args[0].raw);
                int src = materialize(args[1].ty, args[1].raw);
                int len = coerce_ptr_int(materialize(args[2].ty, args[2].raw), lir_ty_of(tc, args[2].ty), false);
                emit0("memcpy.overlap " + vref(dst) + ", " + vref(src) + ", " + vref(len));
                return;
            }
            if (callee_name.rfind("llvm.memset.", 0) == 0) {
                int dst = materialize(args[0].ty, args[0].raw);
                int val = materialize(args[1].ty, args[1].raw);
                int len = coerce_ptr_int(materialize(args[2].ty, args[2].raw), lir_ty_of(tc, args[2].ty), false);
                emit0("memset " + vref(dst) + ", " + vref(val) + ", " + vref(len));
                return;
            }
            if (callee_name.rfind("llvm.prefetch.", 0) == 0 && args.size() >= 3) {
                int addr = materialize(args[0].ty, args[0].raw);
                int64_t rw = 0, loc = 3;
                std::string rws(trim(args[1].raw)), locs(trim(args[2].raw));
                if (!rws.empty() && (rws[0] == '-' || std::isdigit((unsigned char)rws[0]))) rw = std::stoll(rws);
                if (!locs.empty() && (locs[0] == '-' || std::isdigit((unsigned char)locs[0]))) loc = std::stoll(locs);
                const char* pf = "prefetch_r0";
                if (rw == 0) {
                    if (loc == 0) pf = "prefetch_rnta";
                    else if (loc == 1) pf = "prefetch_r2";
                    else if (loc == 2) pf = "prefetch_r1";
                    else pf = "prefetch_r0";
                } else {
                    if (loc == 0) pf = "prefetch_wnta";
                    else if (loc == 1) pf = "prefetch_w2";
                    else if (loc == 2) pf = "prefetch_w1";
                    else pf = "prefetch_w0";
                }
                emit0(std::string("sys.") + pf + " " + vref(addr));
                return;
            }
            if (callee_name.rfind("llvm.expect.", 0) == 0) {
                val_map[res_name] = materialize(args[0].ty, args[0].raw);
                val_llty[res_name] = tc.resolve(ret_ty);
                if (opts.emit_expect && args.size() >= 2) {
                    std::string ek(trim(args[1].raw));
                    if (ek == "true") expect_val[res_name] = 1;
                    else if (ek == "false") expect_val[res_name] = 0;
                    else if (!ek.empty() && (ek[0] == '-' || std::isdigit((unsigned char)ek[0]))) {
                        expect_val[res_name] = std::stoll(ek);
                    }
                }
                return;
            }
            if (callee_name.rfind("llvm.objectsize.", 0) == 0) {
                // arg1 = min (false -> unknown = -1, true -> unknown = 0)
                bool is_min = (args.size() > 1 && trim(args[1].raw) == "true");
                val_map[res_name] = emit1("iconst." + lir_ty_of(tc, ret_ty) + " " + std::string(is_min ? "0" : "-1"));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.threadlocal.address.", 0) == 0) {
                val_map[res_name] = materialize(args[0].ty, args[0].raw);
                val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Ptr});
                return;
            }
            if (callee_name.rfind("llvm.returnaddress.", 0) == 0) {
                val_map[res_name] = emit1("retaddr");
                val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Ptr});
                return;
            }
            if (callee_name.rfind("llvm.ptrmask.", 0) == 0 && args.size() >= 2) {
                int p = materialize(args[0].ty, args[0].raw);
                int mk = materialize(args[1].ty, args[1].raw);
                std::string pt = tc.ptr_int_ty();
                int pi = emit1("ptrtoint." + pt + " " + vref(p));
                mk = coerce_ptr_int(mk, lir_ty_of(tc, args[1].ty), false);
                int masked = emit1("and." + pt + " " + vref(pi) + ", " + vref(mk));
                val_map[res_name] = emit1("inttoptr.ptr " + vref(masked));
                val_llty[res_name] = std::make_shared<LlType>(LlType{TyKind::Ptr});
                return;
            }
            if (callee_name.rfind("llvm.sqrt.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                std::string ft = lir_ty_of(tc, ret_ty);
                val_map[res_name] = emit1("fsqrt." + ft + " " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.fma.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                int c = materialize(args[2].ty, args[2].raw);
                std::string ft = lir_ty_of(tc, ret_ty);
                val_map[res_name] = emit1("fma." + ft + " " + vref(a) + ", " + vref(b) + ", " + vref(c));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.fabs.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                bool f32 = (tc.resolve(ret_ty)->kind == TyKind::Float);
                std::string it = f32 ? "i32" : "i64";
                std::string ft = f32 ? "f32" : "f64";
                std::string mask = f32 ? "2147483647" : "9223372036854775807";
                int bi = emit1("bitcast." + it + " " + vref(a));
                int mk = emit1("iconst." + it + " " + mask);
                int an = emit1("and." + it + " " + vref(bi) + ", " + vref(mk));
                val_map[res_name] = emit1("bitcast." + ft + " " + vref(an));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.copysign.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                bool f32 = (tc.resolve(ret_ty)->kind == TyKind::Float);
                std::string fn = f32 ? "copysignf" : "copysign";
                std::string ft = f32 ? "f32" : "f64";
                needed_ext_fns.insert(fn);
                val_map[res_name] = emit1("call." + ft + " @" + fn + "(" + vref(a) + ", " + vref(b) + ") : (" + ft + ", " + ft + ") -> " + ft);
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            // libm 1-arg / 2-arg float intrinsics
            auto try_libm1 = [&](const char* pref, const char* c64, const char* c32) -> bool {
                if (callee_name.rfind(pref, 0) != 0) return false;
                int a = materialize(args[0].ty, args[0].raw);
                bool f32 = (tc.resolve(ret_ty)->kind == TyKind::Float);
                std::string fn = f32 ? c32 : c64;
                std::string ft = f32 ? "f32" : "f64";
                needed_ext_fns.insert(fn);
                val_map[res_name] = emit1("call." + ft + " @" + fn + "(" + vref(a) + ") : (" + ft + ") -> " + ft);
                val_llty[res_name] = tc.resolve(ret_ty);
                return true;
            };
            if (try_libm1("llvm.floor.", "floor", "floorf")) return;
            if (try_libm1("llvm.ceil.", "ceil", "ceilf")) return;
            if (try_libm1("llvm.round.", "round", "roundf")) return;
            if (try_libm1("llvm.trunc.", "trunc", "truncf")) return;
            if (try_libm1("llvm.nearbyint.", "nearbyint", "nearbyintf")) return;
            if (callee_name.rfind("llvm.minnum.", 0) == 0 || callee_name.rfind("llvm.maxnum.", 0) == 0) {
                bool is_min = callee_name.rfind("llvm.minnum.", 0) == 0;
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                bool f32 = (tc.resolve(ret_ty)->kind == TyKind::Float);
                std::string fn = is_min ? (f32 ? "fminf" : "fmin") : (f32 ? "fmaxf" : "fmax");
                std::string ft = f32 ? "f32" : "f64";
                needed_ext_fns.insert(fn);
                val_map[res_name] = emit1("call." + ft + " @" + fn + "(" + vref(a) + ", " + vref(b) + ") : (" + ft + ", " + ft + ") -> " + ft);
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.cttz.", 0) == 0 || callee_name.rfind("llvm.ctlz.", 0) == 0) {
                bool is_ctz = callee_name.rfind("llvm.cttz.", 0) == 0;
                int a = materialize(args[0].ty, args[0].raw);
                std::string it = lir_ty_of(tc, ret_ty);
                val_map[res_name] = emit1(std::string(is_ctz ? "ctz." : "clz.") + it + " " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.ctpop.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                std::string it = lir_ty_of(tc, ret_ty);
                val_map[res_name] = emit1("popcnt." + it + " " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.bitreverse.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                val_map[res_name] = emit1("bitrev." + lir_ty_of(tc, ret_ty) + " " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name == "llvm.x86.sse2.pause") {
                return;
            }
            if (callee_name.rfind("llvm.fshl.", 0) == 0 || callee_name.rfind("llvm.fshr.", 0) == 0) {
                bool is_left = callee_name.rfind("llvm.fshl.", 0) == 0;
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                int sh = materialize(args[2].ty, args[2].raw);
                std::string it = lir_ty_of(tc, ret_ty);
                auto rt_i = tc.resolve(ret_ty);
                uint32_t bits = rt_i->bits;
                int bm = emit1("iconst." + it + " " + std::to_string(bits - 1));
                int s1 = emit1("and." + it + " " + vref(sh) + ", " + vref(bm));
                int nb = emit1("iconst." + it + " " + std::to_string(bits));
                int s2 = emit1("sub." + it + " " + vref(nb) + ", " + vref(s1));
                int zero = emit1("iconst." + it + " 0");
                int isz = emit1("icmp.eq " + vref(s1) + ", " + vref(zero));
                int hi = emit1(std::string(is_left ? "shl." : "lshr.") + it + " " + vref(is_left ? a : b) + ", " + vref(s1));
                int lo = emit1(std::string(is_left ? "lshr." : "shl.") + it + " " + vref(is_left ? b : a) + ", " + vref(s2));
                int comb = emit1("or." + it + " " + vref(hi) + ", " + vref(lo));
                val_map[res_name] = emit1("select." + it + " " + vref(isz) + ", " + vref(is_left ? a : b) + ", " + vref(comb));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.abs.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                std::string it = lir_ty_of(tc, ret_ty);
                int z = emit1("iconst." + it + " 0");
                int neg = emit1("sub." + it + " " + vref(z) + ", " + vref(a));
                int lt = emit1("icmp.slt " + vref(a) + ", " + vref(z));
                val_map[res_name] = emit1("select." + it + " " + vref(lt) + ", " + vref(neg) + ", " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.smax.", 0) == 0 || callee_name.rfind("llvm.smin.", 0) == 0 ||
                callee_name.rfind("llvm.umax.", 0) == 0 || callee_name.rfind("llvm.umin.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                auto rt_r = tc.resolve(ret_ty);
                std::string it = lir_ty_of(tc, rt_r);
                if (rt_r->kind == TyKind::Vec) {
                    bool is_max = callee_name.rfind("llvm.smax.", 0) == 0 || callee_name.rfind("llvm.umax.", 0) == 0;
                    bool is_s = callee_name.rfind("llvm.s", 0) == 0;
                    val_map[res_name] = emit1(std::string("vop.") + (is_max ? "max" : "min") + (is_s ? ".s." : ".") + it + " (" + vref(a) + ", " + vref(b) + ")");
                } else {
                    std::string cc_op = callee_name.rfind("llvm.smax.", 0) == 0 ? "sgt" :
                                        callee_name.rfind("llvm.smin.", 0) == 0 ? "slt" :
                                        callee_name.rfind("llvm.umax.", 0) == 0 ? "ugt" : "ult";
                    int c = emit1("icmp." + cc_op + " " + vref(a) + ", " + vref(b));
                    val_map[res_name] = emit1("select." + it + " " + vref(c) + ", " + vref(a) + ", " + vref(b));
                }
                val_llty[res_name] = rt_r;
                return;
            }
            if (callee_name.rfind("llvm.is.constant.", 0) == 0) {
                val_map[res_name] = emit1("iconst.i8 0");
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.va_start", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                emit0("vastart " + vref(a));
                return;
            }
            if (callee_name.rfind("llvm.va_end", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                emit0("vaend " + vref(a));
                return;
            }
            if (callee_name.rfind("llvm.bswap.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                std::string it = lir_ty_of(tc, ret_ty);
                val_map[res_name] = emit1("bswap." + it + " " + vref(a));
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.returnaddress", 0) == 0) {
                val_map[res_name] = emit1("retaddr");
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.vector.reduce.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                std::string rt = lir_ty_of(tc, ret_ty);
                std::string suffix = callee_name.substr(19);
                std::string vop;
                if (suffix.rfind("add.", 0) == 0) vop = "vop.reduce_add";
                else if (suffix.rfind("umax.", 0) == 0) vop = "vop.reduce_max";
                else if (suffix.rfind("umin.", 0) == 0) vop = "vop.reduce_min";
                else if (suffix.rfind("smax.", 0) == 0) vop = "vop.reduce_max.s";
                else if (suffix.rfind("smin.", 0) == 0) vop = "vop.reduce_min.s";
                else if (suffix.rfind("and.", 0) == 0) vop = "vop.reduce_and";
                else if (suffix.rfind("or.", 0) == 0) vop = "vop.reduce_or";
                else if (suffix.rfind("xor.", 0) == 0) vop = "vop.reduce_xor";
                else die("unhandled vector reduce intrinsic: " + callee_name);
                val_map[res_name] = emit1(vop + "." + rt + " (" + vref(a) + ")");
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.rfind("llvm.uadd.sat.", 0) == 0 || callee_name.rfind("llvm.sadd.sat.", 0) == 0 ||
                callee_name.rfind("llvm.usub.sat.", 0) == 0 || callee_name.rfind("llvm.ssub.sat.", 0) == 0) {
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                auto rt_r = tc.resolve(ret_ty);
                std::string lt = lir_ty_of(tc, rt_r);
                bool is_add = callee_name.find("add.sat") != std::string::npos;
                bool is_s = callee_name.rfind("llvm.s", 0) == 0;
                if (rt_r->kind == TyKind::Vec) {
                    val_map[res_name] = emit1(
                        std::string("vop.") + (is_add ? "saturating_add" : "saturating_sub") +
                        (is_s ? ".s." : ".") + lt + " (" + vref(a) + ", " + vref(b) + ")");
                } else {
                    std::string kop = std::string(is_add ? "addo." : "subo.") + (is_s ? "s." : "u.") + lt;
                    auto [v, f] = emit2(kop + " " + vref(a) + ", " + vref(b));
                    int sat = 0;
                    if (!is_s) {
                        sat = emit1("iconst." + lt + (is_add ? " -1" : " 0"));
                    } else {
                        uint64_t hi = (rt_r->bits >= 64) ? 0x7FFFFFFFFFFFFFFFULL : ((1ULL << (rt_r->bits - 1)) - 1ULL);
                        int smax = emit1("iconst." + lt + " " + std::to_string((int64_t)hi));
                        int smin = emit1("iconst." + lt + " " + std::to_string((int64_t)(~hi)));
                        int z = emit1("iconst." + lt + " 0");
                        int neg = emit1("icmp.slt " + vref(a) + ", " + vref(z));
                        sat = emit1("select." + lt + " " + vref(neg) + ", " + vref(smin) + ", " + vref(smax));
                    }
                    val_map[res_name] = emit1("select." + lt + " " + vref(f) + ", " + vref(sat) + ", " + vref(v));
                }
                val_llty[res_name] = rt_r;
                return;
            }
            if (callee_name.rfind("llvm.x86.", 0) == 0) {
                std::string suffix = callee_name.substr(9);
                if (suffix == "sse2.pmovmskb.128") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int z = emit1("wconst.v16i8 0x0, 0x0");
                    int m = emit1("vop.lt.s.i16 (" + vref(a) + ", " + vref(z) + ")");
                    val_map[res_name] = emit1("zext.i32 " + vref(m));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "avx2.pmovmskb") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int z = emit1("wconst.v32i8 0x0, 0x0, 0x0, 0x0");
                    val_map[res_name] = emit1("vop.lt.s.i32 (" + vref(a) + ", " + vref(z) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "sse.movmsk.ps" || suffix == "sse2.movmsk.pd") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int m = emit1("vop.is_sign_negative.i8 (" + vref(a) + ")");
                    val_map[res_name] = emit1("zext.i32 " + vref(m));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "ssse3.pshuf.b.128") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    // x86 pshufb zeroes when bit 7 is set and ignores bits 4..6 (indexes by b & 0x0F).
                    // LIR vop.swizzle_or_zero zeroes when lane >= 16, so masking with 0x8F preserves
                    // bit 7 (>= 128 -> 0) and bits 0..3 (< 16 -> table[b & 15]) for all 256 byte values.
                    int m8f = emit1("wconst.v16i8 0x8f8f8f8f8f8f8f8f, 0x8f8f8f8f8f8f8f8f");
                    int bm = emit1("and.v16i8 " + vref(b) + ", " + vref(m8f));
                    val_map[res_name] = emit1("vop.swizzle_or_zero.v16i8 (" + vref(a) + ", " + vref(bm) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "sse41.pblendvb") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    int mk = materialize(args[2].ty, args[2].raw);
                    int z = emit1("wconst.v16i8 0x0, 0x0");
                    int m = emit1("vop.lt.s.i16 (" + vref(mk) + ", " + vref(z) + ")");
                    val_map[res_name] = emit1("vop.choose.v16i8 (" + vref(m) + ", " + vref(b) + ", " + vref(a) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "sse2.sqrt.pd" || suffix == "sse.sqrt.ps") {
                    int a = materialize(args[0].ty, args[0].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    val_map[res_name] = emit1("vop.sqrt." + vt + " (" + vref(a) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "sse2.pminu.b" || suffix == "sse2.pmaxu.b" ||
                    suffix == "sse2.pmins.w" || suffix == "sse2.pmaxs.w" ||
                    suffix == "sse41.pminsb" || suffix == "sse41.pmaxsb" ||
                    suffix == "sse41.pminuw" || suffix == "sse41.pmaxuw" ||
                    suffix == "sse41.pminsd" || suffix == "sse41.pmaxsd" ||
                    suffix == "sse41.pminud" || suffix == "sse41.pmaxud") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    bool is_min = suffix.find("min") != std::string::npos;
                    bool is_s = suffix.find("mins") != std::string::npos || suffix.find("maxs") != std::string::npos;
                    val_map[res_name] = emit1(std::string("vop.") + (is_min ? "min" : "max") + (is_s ? ".s." : ".") + vt + " (" + vref(a) + ", " + vref(b) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "avx2.psrav.d" || suffix == "avx2.psrlv.d" ||
                    suffix == "avx2.psrlv.q" || suffix == "avx2.psllv.d" || suffix == "avx2.psllv.q" ||
                    suffix == "avx512.psrav.q.128") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    const char* sop = (suffix.find("psra") != std::string::npos) ? "ashr." :
                                      (suffix.find("psrl") != std::string::npos) ? "lshr." : "shl.";
                    val_map[res_name] = emit1(std::string(sop) + vt + " " + vref(a) + ", " + vref(b));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "sse2.pslli.w" || suffix == "sse2.pslli.d" || suffix == "sse2.pslli.q" ||
                    suffix == "sse2.psrli.w" || suffix == "sse2.psrli.d" || suffix == "sse2.psrli.q" ||
                    suffix == "sse2.psrai.w" || suffix == "sse2.psrai.d") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int cnt = materialize(args[1].ty, args[1].raw);
                    auto rt_r = tc.resolve(ret_ty);
                    std::string vt = lir_ty_of(tc, rt_r);
                    std::string et = lir_ty_of(tc, rt_r->elem);
                    std::string ct = lir_ty_of(tc, args[1].ty);
                    if (ct != et) {
                        if (et == "i64") cnt = emit1("zext.i64 " + vref(cnt));
                        else if (et == "i16") cnt = emit1("trunc.i16 " + vref(cnt));
                    }
                    int sp = emit1("splat." + vt + " " + vref(cnt));
                    const char* sop = (suffix.find("psrai") != std::string::npos) ? "ashr." :
                                      (suffix.find("psrli") != std::string::npos) ? "lshr." : "shl.";
                    val_map[res_name] = emit1(std::string(sop) + vt + " " + vref(a) + ", " + vref(sp));
                    val_llty[res_name] = rt_r;
                    return;
                }
                die("unhandled x86 intrinsic: " + callee_name);
            }
            if (callee_name.rfind("llvm.wasm.", 0) == 0) {
                std::string suffix = callee_name.substr(10);
                if (suffix.rfind("bitmask.", 0) == 0) {
                    int a = materialize(args[0].ty, args[0].raw);
                    std::string vt = lir_ty_of(tc, args[0].ty);
                    std::string mt = (vt == "v16i8") ? "i16" : "i8";
                    int z = emit1("wconst." + vt + " 0x0, 0x0");
                    int m = emit1("vop.lt.s." + mt + " (" + vref(a) + ", " + vref(z) + ")");
                    val_map[res_name] = emit1("zext.i32 " + vref(m));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix.rfind("anytrue.", 0) == 0) {
                    int a = materialize(args[0].ty, args[0].raw);
                    auto vt_r = tc.resolve(args[0].ty);
                    std::string et = lir_ty_of(tc, vt_r->elem);
                    int r = emit1("vop.reduce_or." + et + " (" + vref(a) + ")");
                    int z = emit1("iconst." + et + " 0");
                    int ne = emit1("icmp.ne " + vref(r) + ", " + vref(z));
                    val_map[res_name] = emit1("zext.i32 " + vref(ne));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix.rfind("alltrue.", 0) == 0) {
                    int a = materialize(args[0].ty, args[0].raw);
                    auto vt_r = tc.resolve(args[0].ty);
                    std::string vt = lir_ty_of(tc, vt_r);
                    std::string mt = (vt_r->count == 16) ? "i16" : "i8";
                    int z = emit1("wconst." + vt + " 0x0, 0x0");
                    int m = emit1("vop.ne." + mt + " (" + vref(a) + ", " + vref(z) + ")");
                    int all_k = emit1("iconst." + mt + " " + std::to_string((1u << vt_r->count) - 1));
                    int eq = emit1("icmp.eq " + vref(m) + ", " + vref(all_k));
                    val_map[res_name] = emit1("zext.i32 " + vref(eq));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "shuffle") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    std::string ls = " lanes [";
                    for (size_t k = 2; k < args.size(); ++k) {
                        if (k > 2) ls += ", ";
                        ls += std::string(trim(args[k].raw));
                    }
                    ls += "]";
                    val_map[res_name] = emit1("vop.shuffle." + vt + " (" + vref(a) + ", " + vref(b) + ")" + ls);
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix == "swizzle") {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    val_map[res_name] = emit1("vop.swizzle_or_zero.v16i8 (" + vref(a) + ", " + vref(b) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix.rfind("bitselect.", 0) == 0) {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    int m = materialize(args[2].ty, args[2].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    int am = emit1("and." + vt + " " + vref(a) + ", " + vref(m));
                    int nm = emit1("not." + vt + " " + vref(m));
                    int bm = emit1("and." + vt + " " + vref(b) + ", " + vref(nm));
                    val_map[res_name] = emit1("or." + vt + " " + vref(am) + ", " + vref(bm));
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (suffix.rfind("pmin.", 0) == 0 || suffix.rfind("pmax.", 0) == 0) {
                    int a = materialize(args[0].ty, args[0].raw);
                    int b = materialize(args[1].ty, args[1].raw);
                    std::string vt = lir_ty_of(tc, ret_ty);
                    bool is_min = suffix.rfind("pmin.", 0) == 0;
                    val_map[res_name] = emit1(std::string("vop.") + (is_min ? "min." : "max.") + vt + " (" + vref(a) + ", " + vref(b) + ")");
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                die("unhandled wasm intrinsic: " + callee_name);
            }
            if (callee_name.rfind("llvm.aarch64.neon.", 0) == 0) {
                std::string vt = lir_ty_of(tc, ret_ty);
                std::string suffix = callee_name.substr(18);
                if (args.size() == 1) {
                    int a = materialize(args[0].ty, args[0].raw);
                    auto at_r = tc.resolve(args[0].ty);
                    std::string et = (at_r->kind == TyKind::Vec) ? lir_ty_of(tc, at_r->elem) : vt;
                    auto finish_red = [&](const std::string& vop_name) {
                        int rv = emit1(vop_name + "." + et + " (" + vref(a) + ")");
                        if (et != vt) {
                            bool is_s = vop_name.find(".s") != std::string::npos;
                            rv = emit1(std::string(is_s ? "sext." : "zext.") + vt + " " + vref(rv));
                        }
                        val_map[res_name] = rv;
                    };
                    if (suffix.rfind("abs.", 0) == 0) {
                        val_map[res_name] = emit1("vop.abs.s." + vt + " (" + vref(a) + ")");
                    } else if (suffix.rfind("cnt.", 0) == 0) {
                        val_map[res_name] = emit1("vop.popcnt." + vt + " (" + vref(a) + ")");
                    } else if (suffix.rfind("rbit.", 0) == 0) {
                        val_map[res_name] = emit1("vop.bitrev." + vt + " (" + vref(a) + ")");
                    } else if (suffix.rfind("addv.", 0) == 0 || suffix.rfind("uaddv.", 0) == 0 || suffix.rfind("saddv.", 0) == 0) {
                        finish_red("vop.reduce_add");
                    } else if (suffix.rfind("umaxv.", 0) == 0) {
                        finish_red("vop.reduce_max");
                    } else if (suffix.rfind("uminv.", 0) == 0) {
                        finish_red("vop.reduce_min");
                    } else if (suffix.rfind("smaxv.", 0) == 0) {
                        finish_red("vop.reduce_max.s");
                    } else if (suffix.rfind("sminv.", 0) == 0) {
                        finish_red("vop.reduce_min.s");
                    } else {
                        die("unhandled 1-arg aarch64 neon intrinsic: " + callee_name + " in: " + line);
                    }
                    val_llty[res_name] = tc.resolve(ret_ty);
                    return;
                }
                if (args.size() < 2) die("unhandled aarch64 neon intrinsic (args<2): " + callee_name);
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                if (suffix.rfind("smax.", 0) == 0) {
                    val_map[res_name] = emit1("vop.max.s." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("smin.", 0) == 0) {
                    val_map[res_name] = emit1("vop.min.s." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("umax.", 0) == 0) {
                    val_map[res_name] = emit1("vop.max." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("umin.", 0) == 0) {
                    val_map[res_name] = emit1("vop.min." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("sqadd.", 0) == 0) {
                    val_map[res_name] = emit1("vop.saturating_add.s." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("uqadd.", 0) == 0) {
                    val_map[res_name] = emit1("vop.saturating_add." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("sqsub.", 0) == 0) {
                    val_map[res_name] = emit1("vop.saturating_sub.s." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("uqsub.", 0) == 0) {
                    val_map[res_name] = emit1("vop.saturating_sub." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("sabd.", 0) == 0) {
                    val_map[res_name] = emit1("vop.abs_diff.s." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix.rfind("uabd.", 0) == 0) {
                    val_map[res_name] = emit1("vop.abs_diff." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else if (suffix == "tbl1.v16i8") {
                    val_map[res_name] = emit1("vop.swizzle_or_zero." + vt + " (" + vref(a) + ", " + vref(b) + ")");
                } else {
                    std::string intrin;
                    if (suffix == "addp.v16i8") intrin = "__sc_x_vpaddq_u8";
                    else if (suffix == "sshl.v4i32") intrin = "__sc_x_vshlq_s32";
                    else if (suffix == "ushl.v4i32") intrin = "__sc_x_vshlq_u32";
                    else if (suffix == "sshl.v2i64") intrin = "__sc_x_vshlq_s64";
                    else if (suffix == "ushl.v2i64") intrin = "__sc_x_vshlq_u64";
                    else die("unhandled aarch64 neon intrinsic: " + callee_name + " in: " + line);
                    needed_ext_fns.insert(intrin);
                    val_map[res_name] = emit1("call." + vt + " @" + intrin + "(" + vref(a) + ", " + vref(b) + ") : (" + vt + ", " + vt + ") -> " + vt);
                }
                val_llty[res_name] = tc.resolve(ret_ty);
                return;
            }
            if (callee_name.find(".with.overflow.") != std::string::npos) {
                int a = materialize(args[0].ty, args[0].raw);
                int b = materialize(args[1].ty, args[1].raw);
                std::string it = lir_ty_of(tc, args[0].ty);
                std::string kop;
                if (callee_name.find("sadd.") != std::string::npos) kop = "addo.s";
                else if (callee_name.find("uadd.") != std::string::npos) kop = "addo.u";
                else if (callee_name.find("ssub.") != std::string::npos) kop = "subo.s";
                else if (callee_name.find("usub.") != std::string::npos) kop = "subo.u";
                else if (callee_name.find("smul.") != std::string::npos) kop = "mulo.s";
                else if (callee_name.find("umul.") != std::string::npos) kop = "mulo.u";
                else die("unknown overflow intrinsic: " + callee_name);
                auto [v, f] = emit2(kop + "." + it + " " + vref(a) + ", " + vref(b));
                ovf_map[res_name] = OvfPair{v, f, it};
                return;
            }
            die("unhandled LLVM intrinsic: " + callee_name + " in: " + line);
        }

        // ---- Regular Call (direct or indirect) ----
        // Materialize all arguments first.
        // LIR's inliner and arg_copy==0 / >arg_copy backends assume every AGG
        // argument arrives in a fresh private caller slot (matching lower.spc);
        // opt.spc's copied_args folds this memcpy back away whenever safe.
        for (auto& ca : args) {
            ca.vid = materialize(ca.ty, ca.raw);
            TypePtr copy_ty = nullptr;
            if (ca.pa.byval_ty) {
                copy_ty = tc.resolve(ca.pa.byval_ty);
            } else if (is_agg_type(tc, ca.ty)) {
                copy_ty = tc.resolve(ca.ty);
            }
            if (copy_ty) {
                tc.compute_layout(copy_ty);
                int s = alloc_slot((uint32_t)copy_ty->alloc_size, std::max<uint64_t>(copy_ty->abi_align, 1));
                int sp = emit_slotaddr(s);
                if (copy_ty->alloc_size > 0) {
                    int szv = emit1(std::string("iconst.") + tc.ptr_int_ty() + " " + std::to_string((int64_t)copy_ty->alloc_size));
                    emit0("memcpy " + vref(sp) + ", " + vref(ca.vid) + ", " + vref(szv));
                }
                ca.vid = sp;
            }
        }

        // If direct call to a known variadic function without explicit vararg sig on call:
        if (!has_vararg_sig && is_direct) {
            auto it = funcs.find(callee_name);
            if (it != funcs.end() && it->second.variadic) {
                has_vararg_sig = true;
                nfixed = it->second.params.size();
            }
        }

        auto rt = tc.resolve(ret_ty);
        bool agg_ret = is_agg_type(tc, rt);
        int call_ret_slot_ptr = -1;
        if (agg_ret) {
            tc.compute_layout(rt);
            int s = alloc_slot((uint32_t)rt->alloc_size, rt->abi_align);
            call_ret_slot_ptr = emit_slotaddr(s);
        }

        // Build argument value list and signature string.
        std::string val_list = "(";
        for (size_t i = 0; i < args.size(); ++i) {
            if (i > 0) val_list += ", ";
            val_list += vref(args[i].vid);
        }
        if (agg_ret) {
            if (!args.empty()) val_list += ", ";
            val_list += vref(call_ret_slot_ptr);
        }
        val_list += ")";

        std::string sig = "(";
        for (size_t i = 0; i < args.size(); ++i) {
            if (i > 0) sig += ", ";
            if (has_vararg_sig && i == nfixed) sig += "... ";
            sig += sig_type_str(args[i].ty, args[i].pa);
        }
        if (has_vararg_sig && nfixed == args.size()) {
            if (!args.empty()) sig += ", ";
            sig += "...";
        }
        sig += ") -> " + sig_type_str(rt, ret_pa);

        std::string head = is_direct ? "call" : "call.ind";
        bool scalar_ret = (!agg_ret && rt->kind != TyKind::Void);
        if (scalar_ret) head += "." + lir_ty_of(tc, rt);
        std::string target = is_direct ? format_lir_name(callee_name) : vref(callee_vid);
        std::string full = head + " " + target + val_list + " : " + sig;

        if (scalar_ret) {
            int r = emit1(full);
            if (!res_name.empty()) {
                val_map[res_name] = r;
                val_llty[res_name] = rt;
            }
        } else {
            emit0(full);
            if (agg_ret && !res_name.empty()) {
                val_map[res_name] = call_ret_slot_ptr;
                val_llty[res_name] = rt;
            }
        }
    }

    // Build edge string `bK(vA, vB, ...)` materializing phi incoming values in current block.
    std::string build_edge(const ParsedLlBlock& from, const ParsedLlBlock& to) {
        std::string e = "b" + std::to_string(to.lir_idx);
        if (to.phis.empty()) return e;
        e += "(";
        for (size_t i = 0; i < to.phis.size(); ++i) {
            if (i > 0) e += ", ";
            const auto& phi = to.phis[i];
            std::string_view vraw;
            bool found = false;
            for (const auto& [vr, pl] : phi.incoming) {
                if (pl == from.label) { vraw = vr; found = true; break; }
            }
            if (!found) die("phi missing incoming edge from " + from.label + " to " + to.label);
            int vid = materialize(phi.type, vraw);
            e += vref(vid);
        }
        e += ")";
        return e;
    }

    void translate_terminator(const ParsedLlBlock& blk,
                              const std::vector<ParsedLlBlock>& all_blks,
                              const std::unordered_map<std::string, int>& label_to_idx) {
        const std::string& line = blk.lines.back();
        Cursor cur(line);
        auto op = cur.read_word();

        if (op == "unreachable") {
            emit0("unreachable");
            return;
        }
        if (op == "ret") {
            if (cur.eat_kw("void")) {
                emit0("ret");
                return;
            }
            auto ty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            int v = materialize(ty, vtok);
            auto rt = tc.resolve(ty);
            if (is_agg_type(tc, rt)) {
                copy_agg(rt, ret_slot_vid, align_to_log2(rt->abi_align), v, align_to_log2(rt->abi_align));
                emit0("ret");
            } else {
                emit0("ret " + vref(v));
            }
            return;
        }
        if (op == "br") {
            if (cur.eat_kw("label")) {
                auto lbl = std::string(cur.read_sigil_ident());
                int ti = label_to_idx.at(lbl);
                std::string e = build_edge(blk, all_blks[ti]);
                emit0("jmp " + e);
                return;
            }
            auto cty = parse_type(cur);
            auto ctok = read_operand_token(cur);
            cur.eat(',');
            cur.eat_kw("label");
            auto tlbl = std::string(cur.read_sigil_ident());
            cur.eat(',');
            cur.eat_kw("label");
            auto flbl = std::string(cur.read_sigil_ident());
            int c = materialize(cty, ctok);
            std::string et = build_edge(blk, all_blks[label_to_idx.at(tlbl)]);
            std::string ef = build_edge(blk, all_blks[label_to_idx.at(flbl)]);
            std::string odds_s;
            if (opts.emit_expect) {
                auto it = expect_val.find(std::string(ctok));
                if (it != expect_val.end()) {
                    // BR_ODDS = 65534: odds 1 = first edge very unlikely; odds 65533 = first edge very likely.
                    odds_s = (it->second == 0) ? " odds 1" : " odds 65533";
                }
            }
            emit0("br " + vref(c) + ", " + et + ", " + ef + odds_s);
            return;
        }
        if (op == "switch") {
            auto ty = parse_type(cur);
            auto vtok = read_operand_token(cur);
            cur.eat(',');
            cur.eat_kw("label");
            auto dlbl = std::string(cur.read_sigil_ident());
            int v = materialize(ty, vtok);
            std::vector<std::pair<int64_t, std::string>> cases;
            if (cur.eat('[')) {
                while (!cur.eat(']')) {
                    auto cty = parse_type(cur);
                    (void)cty;
                    auto ctok = read_operand_token(cur);
                    int64_t cv = 0;
                    if (ctok == "true") cv = 1;
                    else if (ctok == "false") cv = 0;
                    else cv = std::stoll(std::string(ctok));
                    cur.eat(',');
                    cur.eat_kw("label");
                    auto clbl = std::string(cur.read_sigil_ident());
                    cases.push_back({cv, clbl});
                }
            }
            std::unordered_map<std::string, std::string> edge_cache;
            auto get_edge = [&](const std::string& lbl) -> const std::string& {
                auto it = edge_cache.find(lbl);
                if (it != edge_cache.end()) return it->second;
                return edge_cache[lbl] = build_edge(blk, all_blks[label_to_idx.at(lbl)]);
            };
            std::string def_e = get_edge(dlbl);
            std::string sw = "switch " + vref(v) + " [";
            for (size_t i = 0; i < cases.size(); ++i) {
                if (i > 0) sw += ", ";
                sw += std::to_string(cases[i].first) + " -> " + get_edge(cases[i].second);
            }
            sw += "] else " + def_e;
            emit0(sw);
            return;
        }
        die("unhandled terminator: " + line);
    }

    // Assign sequential LIR v0, v1, ... numbers and emit the function text.
    void write_lir(const FuncInfo& fi, std::string& out) {
        // Assign sequential print numbers in exact block/param/inst order.
        std::vector<int> pnum(next_vid, -1);
        int cur_v = 0;
        for (const auto& b : blocks) {
            for (const auto& [vid, _] : b.params) {
                pnum[vid] = cur_v++;
            }
            for (const auto& ins : b.insts) {
                if (ins.res1 >= 0) pnum[ins.res1] = cur_v++;
                if (ins.res2 >= 0) pnum[ins.res2] = cur_v++;
            }
        }

        // Build signature FIRST so any aggregate param/return registers its layout before printing layouts!
        std::string sig_line = "  sig (";
        for (size_t i = 0; i < fi.params.size(); ++i) {
            if (i > 0) sig_line += ", ";
            sig_line += sig_type_str(fi.params[i].type, fi.params[i].attrs);
        }
        if (fi.variadic) {
            if (!fi.params.empty()) sig_line += ", ";
            sig_line += "...";
        }
        sig_line += ") -> " + sig_type_str(fi.ret_type, fi.ret_attrs) + "\n";

        out += "fn " + format_lir_name(fi.name) + "\n";
        for (size_t i = 0; i < layouts.size(); ++i) {
            const auto& l = layouts[i];
            out += "  layout l" + std::to_string(i) + " size " + std::to_string(l.size) +
                   " align " + std::to_string(l.align_log2) + " [";
            for (size_t j = 0; j < l.leaves.size(); ++j) {
                if (j > 0) out += ", ";
                out += std::to_string(l.leaves[j].first) + " " + l.leaves[j].second;
            }
            out += "]\n";
        }
        out += sig_line;
        // Emit ref noalias/readonly/nonnull and bool parameter facts from LLVM IR parameter attributes.
        for (size_t i = 0; i < fi.params.size(); ++i) {
            const auto& fp = fi.params[i];
            auto pt = tc.resolve(fp.type);
            if (opts.emit_ref && pt->kind == TyKind::Ptr && !fp.attrs.byval_ty && (fp.attrs.noalias || fp.attrs.readonly || fp.attrs.nonnull)) {
                out += "  ref p" + std::to_string(i) + " 0";
                if (fp.attrs.noalias) out += " noalias";
                if (fp.attrs.readonly) out += " readonly";
                if (fp.attrs.nonnull) out += " nonnull";
                out += "\n";
            } else if (opts.emit_bool && pt->kind == TyKind::Int && pt->bits == 1 && i < 64) {
                out += "  bool p" + std::to_string(i) + "\n";
            }
        }

        for (size_t i = 0; i < slots.size(); ++i) {
            out += "  slot s" + std::to_string(i) + " size " + std::to_string(slots[i].size) +
                   " align " + std::to_string(slots[i].align_log2) + "\n";
        }

        auto expand = [&](const std::string& tpl) {
            for (size_t i = 0; i < tpl.size(); ++i) {
                if (tpl[i] == '\x01') {
                    size_t j = tpl.find('\x02', i + 1);
                    int id = std::stoi(tpl.substr(i + 1, j - i - 1));
                    assert(id >= 0 && id < (int)pnum.size() && pnum[id] >= 0);
                    out.push_back('v');
                    out += std::to_string(pnum[id]);
                    i = j;
                } else {
                    out.push_back(tpl[i]);
                }
            }
        };

        for (size_t bi = 0; bi < blocks.size(); ++bi) {
            const auto& b = blocks[bi];
            out += "b" + std::to_string(bi);
            if (!b.params.empty()) {
                out.push_back('(');
                for (size_t j = 0; j < b.params.size(); ++j) {
                    if (j > 0) out += ", ";
                    out += "v" + std::to_string(pnum[b.params[j].first]) + ": " + b.params[j].second;
                }
                out.push_back(')');
            }
            out += ":\n";
            for (const auto& ins : b.insts) {
                out += "  ";
                if (ins.res1 >= 0) {
                    out += "v" + std::to_string(pnum[ins.res1]);
                    if (ins.res2 >= 0) {
                        out += ", v" + std::to_string(pnum[ins.res2]);
                    }
                    out += " = ";
                }
                expand(ins.text_template);
                out.push_back('\n');
            }
        }
    }
};

// Parse function header (both `define` and `declare`).
FuncInfo parse_func_header(std::string_view line, bool is_def,
                           const std::unordered_map<int, std::string>& attr_groups) {
    FuncInfo fi;
    fi.is_ext = !is_def;
    Cursor cur(line);
    cur.read_word(); // define or declare

    // Pre-return attributes & linkage
    while (true) {
        size_t save = cur.p;
        auto w = cur.read_word();
        if (w == "internal" || w == "private") { fi.is_local = true; continue; }
        if (w == "dso_local" || w == "unnamed_addr" || w == "local_unnamed_addr" || w == "hidden" ||
            w == "default" || w == "protected" || w == "external" || w == "linkonce_odr" ||
            w == "weak_odr" || w == "weak" || w == "available_externally" || w == "ccc" || w == "fastcc" ||
            w == "win64cc" || w == "x86_64_sysvcc" || w == "x86_stdcallcc" || w == "x86_fastcallcc" ||
            w == "x86_thiscallcc" || w == "aarch64_aapcscc" || w == "dllimport" || w == "dllexport") {
            continue;
        }
        cur.p = save;
        break;
    }

    skip_llvm_attrs(cur, &fi.ret_attrs);
    fi.ret_type = parse_type(cur);
    auto id = cur.read_sigil_ident();
    fi.name = clean_sym_name(id);
    if (!cur.eat('(')) die("expected '(' in func header: " + std::string(line));

    int next_param_no = 0;
    if (!cur.eat(')')) {
        while (true) {
            if (cur.starts_with("...")) {
                cur.p += 3;
                fi.variadic = true;
                cur.eat(')');
                break;
            }
            FuncParam fp;
            fp.type = parse_type(cur);
            skip_llvm_attrs(cur, &fp.attrs);
            if (cur.peek() == '%') {
                fp.name = std::string(cur.read_sigil_ident());
            } else {
                fp.name = "%" + std::to_string(next_param_no++);
            }
            fi.params.push_back(std::move(fp));
            if (cur.eat(')')) break;
            cur.eat(',');
        }
    }
    // Check trailing #attr group
    while (cur.p < cur.s.size()) {
        cur.ws();
        if (cur.p >= cur.s.size() || cur.s[cur.p] == '{') break;
        if (cur.s[cur.p] == '#') {
            cur.p++;
            auto nw = cur.read_word();
            int aid = std::stoi(std::string(nw));
            auto it = attr_groups.find(aid);
            if (it != attr_groups.end()) {
                if (it->second.find("noinline") != std::string::npos) fi.noinline = true;
                if (it->second.find("alwaysinline") != std::string::npos) fi.always = true;
                if (it->second.find("cold") != std::string::npos) fi.cold = true;
            }
        } else {
            cur.p++;
        }
    }
    return fi;
}

void convert_function(const FuncInfo& fi, std::string_view body_text,
                      const TypeCtx& tc, const std::unordered_map<std::string, FuncInfo>& funcs,
                      const std::unordered_set<int>& non_char_tbaa,
                      const ConvertOpts& opts,
                      std::unordered_set<std::string>& needed_ext_fns,
                      std::string& out) {
    // 1. Split body text into basic blocks.
    std::vector<ParsedLlBlock> blks;
    std::unordered_map<std::string, int> label_to_idx;

    int unnamed_entry = (int)fi.params.size();
    bool have_blk = false;
    size_t pos = 0;
    while (pos < body_text.size()) {
        size_t nl = body_text.find('\n', pos);
        if (nl == std::string_view::npos) nl = body_text.size();
        std::string_view line = body_text.substr(pos, nl - pos);
        pos = (nl < body_text.size()) ? nl + 1 : nl;
        if (!line.empty() && line.back() == '\r') line.remove_suffix(1);
        if (line.empty()) continue;
        // Strip trailing comments (not inside quotes!)
        auto strip_comment = [](std::string_view sv) -> std::string_view {
            bool in_q = false;
            for (size_t i = 0; i < sv.size(); ++i) {
                if (sv[i] == '"') in_q = !in_q;
                else if (sv[i] == ';' && !in_q) return sv.substr(0, i);
            }
            return sv;
        };
        std::string_view clean = strip_comment(line);
        std::string_view t = trim(clean);
        if (t.empty()) continue;

        // Label line (no leading space)
        if (line[0] != ' ' && line[0] != '\t') {
            auto colon = t.find(':');
            if (colon != std::string_view::npos) {
                std::string lbl = "%" + std::string(t.substr(0, colon));
                label_to_idx[lbl] = (int)blks.size();
                blks.push_back(ParsedLlBlock{lbl, {}, {}, {}, -1});
                have_blk = true;
                continue;
            }
        }

        if (!have_blk) {
            std::string lbl = "%" + std::to_string(unnamed_entry);
            label_to_idx[lbl] = (int)blks.size();
            blks.push_back(ParsedLlBlock{lbl, {}, {}, {}, -1});
            have_blk = true;
        }

        // Handle multiline switch
        if (t.rfind("switch ", 0) == 0 && t.find('[') != std::string_view::npos && t.find(']') == std::string_view::npos) {
            std::string joined(t);
            while (pos < body_text.size()) {
                size_t nl2 = body_text.find('\n', pos);
                if (nl2 == std::string_view::npos) nl2 = body_text.size();
                std::string_view l2 = trim(strip_comment(body_text.substr(pos, nl2 - pos)));
                pos = (nl2 < body_text.size()) ? nl2 + 1 : nl2;
                joined.push_back(' ');
                joined.append(l2.begin(), l2.end());
                if (l2.find(']') != std::string_view::npos) break;
            }
            blks.back().lines.push_back(std::move(joined));
        } else {
            blks.back().lines.push_back(std::string(t));
        }
    }

    if (blks.empty()) die("empty function body: " + fi.name);

    // 2. Parse phis & successor labels for reachability.
    for (auto& b : blks) {
        for (const auto& l : b.lines) {
            if (l.find(" = phi ") != std::string::npos) {
                Cursor cur(l);
                PhiEntry pe;
                pe.res_name = std::string(cur.read_sigil_ident());
                cur.eat('=');
                cur.eat_kw("phi");
                skip_llvm_attrs(cur);
                pe.type = parse_type(cur);
                while (cur.eat('[')) {
                    auto vr = FnBuilder::read_operand_token(cur);
                    cur.eat(',');
                    auto pl = cur.read_sigil_ident();
                    cur.eat(']');
                    pe.incoming.push_back({std::string(vr), std::string(pl)});
                    cur.eat(',');
                }
                b.phis.push_back(std::move(pe));
            }
        }
        // Parse terminator targets
        const std::string& term = b.lines.back();
        Cursor cur(term);
        auto op = cur.read_word();
        if (op == "br") {
            if (cur.eat_kw("label")) {
                b.succ_labels.push_back(std::string(cur.read_sigil_ident()));
            } else {
                parse_type(cur);
                FnBuilder::read_operand_token(cur);
                cur.eat(','); cur.eat_kw("label");
                b.succ_labels.push_back(std::string(cur.read_sigil_ident()));
                cur.eat(','); cur.eat_kw("label");
                b.succ_labels.push_back(std::string(cur.read_sigil_ident()));
            }
        } else if (op == "switch") {
            parse_type(cur);
            FnBuilder::read_operand_token(cur);
            cur.eat(','); cur.eat_kw("label");
            b.succ_labels.push_back(std::string(cur.read_sigil_ident()));
            if (cur.eat('[')) {
                while (!cur.eat(']')) {
                    parse_type(cur);
                    FnBuilder::read_operand_token(cur);
                    cur.eat(','); cur.eat_kw("label");
                    b.succ_labels.push_back(std::string(cur.read_sigil_ident()));
                }
            }
        }
    }

    // 3. BFS reachability from block 0 to drop dead blocks (LIR verifier requires all blocks reachable).
    std::vector<bool> reach(blks.size(), false);
    std::deque<int> q;
    reach[0] = true;
    q.push_back(0);
    while (!q.empty()) {
        int u = q.front(); q.pop_front();
        for (const auto& sl : blks[u].succ_labels) {
            int v = label_to_idx.at(sl);
            if (!reach[v]) { reach[v] = true; q.push_back(v); }
        }
    }
    int nreach = 0;
    for (size_t i = 0; i < blks.size(); ++i) {
        if (reach[i]) blks[i].lir_idx = nreach++;
    }

    // 4. Build LIR blocks.
    FnBuilder fb(tc, funcs, non_char_tbaa, opts, needed_ext_fns);
    fb.fn_ret_type = fi.ret_type;
    fb.blocks.resize(nreach);

    // Entry block parameters
    for (const auto& fp : fi.params) {
        int vid = fb.alloc_vid();
        std::string carrier = is_agg_type(tc, fp.type) ? "ptr" : lir_ty_of(tc, fp.type);
        fb.blocks[0].params.push_back({vid, carrier});
        fb.val_map[fp.name] = vid;
        fb.val_llty[fp.name] = tc.resolve(fp.type);
    }
    if (is_agg_type(tc, fi.ret_type)) {
        fb.ret_slot_vid = fb.alloc_vid();
        fb.blocks[0].params.push_back({fb.ret_slot_vid, "ptr"});
    }

    // Phi block parameters for all reachable blocks
    for (auto& b : blks) {
        if (!reach[&b - blks.data()]) continue;
        for (auto& pe : b.phis) {
            int vid = fb.alloc_vid();
            pe.param_val_id = vid;
            std::string carrier = is_agg_type(tc, pe.type) ? "ptr" : lir_ty_of(tc, pe.type);
            fb.blocks[b.lir_idx].params.push_back({vid, carrier});
            fb.val_map[pe.res_name] = vid;
            fb.val_llty[pe.res_name] = tc.resolve(pe.type);
        }
    }

    // Pre-pass: make sure any forward SSA value used by a phi in a later block or loop backedge
    //Wait: in LLVM IR, SSA values are defined in dominating blocks (except phis, whose params are ALREADY in val_map!).
    // What if blocks in LLVM text order aren't in topological/RPO order?
    // Let's visit blocks in RPO order from block 0 so EVERY dominating definition is translated BEFORE its uses!
    std::vector<int> postorder;
    std::vector<uint8_t> vis(blks.size(), 0);
    auto dfs = [&](auto&& self, int u) -> void {
        vis[u] = 1;
        for (const auto& sl : blks[u].succ_labels) {
            int v = label_to_idx.at(sl);
            if (!vis[v]) self(self, v);
        }
        postorder.push_back(u);
    };
    dfs(dfs, 0);
    std::reverse(postorder.begin(), postorder.end());
    // Reassign lir_idx to RPO order (keeps entry block = b0!).
    for (size_t i = 0; i < postorder.size(); ++i) {
        blks[postorder[i]].lir_idx = (int)i;
    }
    // Rebuild blocks params in new RPO order!
    fb.blocks.clear();
    fb.blocks.resize(postorder.size());
    for (const auto& fp : fi.params) {
        std::string carrier = is_agg_type(tc, fp.type) ? "ptr" : lir_ty_of(tc, fp.type);
        fb.blocks[0].params.push_back({fb.val_map[fp.name], carrier});
    }
    if (is_agg_type(tc, fi.ret_type)) {
        fb.blocks[0].params.push_back({fb.ret_slot_vid, "ptr"});
    }
    for (int bi : postorder) {
        for (const auto& pe : blks[bi].phis) {
            std::string carrier = is_agg_type(tc, pe.type) ? "ptr" : lir_ty_of(tc, pe.type);
            fb.blocks[blks[bi].lir_idx].params.push_back({pe.param_val_id, carrier});
        }
    }

    // Translate instructions in RPO order (so every dominating def precedes every use!).
    for (int bi : postorder) {
        const auto& b = blks[bi];
        fb.cur_blk = b.lir_idx;
        for (size_t li = 0; li + 1 < b.lines.size(); ++li) {
            if (b.lines[li].find(" = phi ") != std::string::npos) continue;
            fb.translate_inst(b.lines[li]);
        }
        fb.translate_terminator(b, blks, label_to_idx);
    }

    fb.write_lir(fi, out);
}

} // namespace

int main(int argc, char** argv) {
    ConvertOpts opts;
    uint32_t cli_ptr_bytes = 0;
    std::vector<std::string> pos_args;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--expect") opts.emit_expect = true;
        else if (a == "--no-tbaa") opts.emit_tbaa = false;
        else if (a == "--no-ref") opts.emit_ref = false;
        else if (a == "--no-bool") opts.emit_bool = false;
        else if (a == "--ptr=4") cli_ptr_bytes = 4;
        else if (a == "--ptr=8") cli_ptr_bytes = 8;
        else pos_args.push_back(a);
    }
    if (pos_args.size() != 2) {
        std::fprintf(stderr, "usage: %s [--expect] [--no-tbaa] [--no-ref] [--no-bool] <input.ll> <output.lir>\n", argv[0]);
        return 1;
    }
    FILE* fin = std::fopen(pos_args[0].c_str(), "rb");
    if (!fin) die("cannot open input: " + pos_args[0]);
    std::fseek(fin, 0, SEEK_END);
    long fsz = std::ftell(fin);
    std::fseek(fin, 0, SEEK_SET);
    std::string text((size_t)fsz, '\0');
    if (std::fread(text.data(), 1, (size_t)fsz, fin) != (size_t)fsz) die("short read");
    std::fclose(fin);

    // Pre-pass 0: collect attribute groups (#N = { ... }) and TBAA metadata nodes (!N = !{...}).
    std::unordered_map<int, std::string> attr_groups;
    std::unordered_set<int> char_tbaa_types;
    std::vector<std::pair<int, int>> tbaa_access_tags; // (tag_id, access_type_id)
    std::unordered_set<int> non_char_tbaa;
    TypeCtx tc;
    std::unordered_set<std::string> used_syms;
    std::vector<GlobalInfo> globals;
    std::vector<FuncInfo> decl_funcs;
    std::vector<FuncInfo> def_funcs;
    std::unordered_map<std::string, FuncInfo> func_map;

    size_t pos = 0;
    while (pos < text.size()) {
        size_t nl = text.find('\n', pos);
        if (nl == std::string::npos) nl = text.size();
        std::string_view line(text.data() + pos, nl - pos);
        size_t next_pos = (nl < text.size()) ? nl + 1 : nl;
        if (!line.empty() && line.back() == '\r') line.remove_suffix(1);

        if (line.rfind("target datalayout =", 0) == 0) {
            if (line.find("p:32:") != std::string_view::npos) {
                tc.ptr_bytes = 4;
            }
        } else if (line.rfind("attributes #", 0) == 0) {
            size_t eq = line.find('=');
            int id = std::stoi(std::string(line.substr(12, eq - 12)));
            attr_groups[id] = std::string(line.substr(eq + 1));
        } else if (!line.empty() && line[0] == '!') {
            size_t eq = line.find(" = !{");
            if (eq != std::string_view::npos && eq > 1 && std::isdigit((unsigned char)line[1])) {
                int id = std::atoi(line.data() + 1);
                std::string_view body = line.substr(eq + 5);
                if (body.rfind("!\"omnipotent char\"", 0) == 0) {
                    char_tbaa_types.insert(id);
                } else if (!body.empty() && body[0] == '!') {
                    // Access tag: !Base, !Access, i64 Off
                    size_t c1 = body.find(", !");
                    if (c1 != std::string_view::npos) {
                        size_t c2 = body.find(", i64 ", c1 + 3);
                        if (c2 != std::string_view::npos && std::isdigit((unsigned char)body[c1 + 3])) {
                            int access_id = std::atoi(body.data() + c1 + 3);
                            tbaa_access_tags.push_back({id, access_id});
                        }
                    }
                }
            }
        } else if (line.rfind("define ", 0) == 0) {
            // Skip body fast to closing "\n}"
            size_t end = text.find("\n}", next_pos);
            if (end == std::string::npos) die("unterminated define");
            size_t nl2 = text.find('\n', end + 1);
            next_pos = (nl2 == std::string::npos) ? text.size() : nl2 + 1;
        }
        pos = next_pos;
    }
    for (auto [tid, aid] : tbaa_access_tags) {
        if (!char_tbaa_types.count(aid)) non_char_tbaa.insert(tid);
    }

    if (cli_ptr_bytes != 0) tc.ptr_bytes = cli_ptr_bytes;

    // Pass 1: parse types, globals, declares, defines, and module asm.
    std::string mod_asm;
    pos = 0;
    while (pos < text.size()) {
        size_t nl = text.find('\n', pos);
        if (nl == std::string::npos) nl = text.size();
        std::string_view line(text.data() + pos, nl - pos);
        size_t next_pos = (nl < text.size()) ? nl + 1 : nl;
        if (!line.empty() && line.back() == '\r') line.remove_suffix(1);

        if (line.empty() || line[0] == ';') { pos = next_pos; continue; }

        if (line.rfind("module asm", 0) == 0 &&
            (line.size() == 10 || line[10] == ' ' || line[10] == '(')) {
            Cursor cur(line.substr(10));
            cur.ws();
            if (cur.peek() == '(') {
                cur.skip_balanced('(', ')');
                cur.ws();
            }
            if (cur.peek() == '"') {
                std::string s = unescape_llvm_str(cur.read_quoted_raw());
                mod_asm += s;
                if (mod_asm.empty() || mod_asm.back() != '\n') mod_asm.push_back('\n');
            } else {
                // LLVM 23 emits `module asm(target_features: ..., target_cpu: ...)\n    "..."\n    "..."`
                while (next_pos < text.size()) {
                    size_t nl2 = text.find('\n', next_pos);
                    if (nl2 == std::string::npos) nl2 = text.size();
                    std::string_view line2(text.data() + next_pos, nl2 - next_pos);
                    if (!line2.empty() && line2.back() == '\r') line2.remove_suffix(1);
                    Cursor cur2(line2);
                    cur2.ws();
                    if (cur2.peek() != '"') break;
                    std::string s = unescape_llvm_str(cur2.read_quoted_raw());
                    mod_asm += s;
                    if (mod_asm.empty() || mod_asm.back() != '\n') mod_asm.push_back('\n');
                    next_pos = (nl2 < text.size()) ? nl2 + 1 : nl2;
                }
            }
            pos = next_pos;
            continue;
        }

        if (line[0] == '%') {
            Cursor cur(line);
            auto id = cur.read_sigil_ident();
            if (cur.eat('=') && cur.eat_kw("type")) {
                tc.named[std::string(id)] = parse_type(cur);
            }
        } else if (line[0] == '@') {
            Cursor cur(line);
            auto id = cur.read_sigil_ident();
            std::string gname = clean_sym_name(id);
            if (!cur.eat('=')) { pos = next_pos; continue; }

            if (gname == "llvm.used" || gname == "llvm.compiler.used") {
                // Extract all @sym references inside [ ... ]
                size_t p = cur.p;
                while ((p = line.find('@', p)) != std::string_view::npos) {
                    Cursor cc(line.substr(p));
                    auto sid = cc.read_sigil_ident();
                    used_syms.insert(clean_sym_name(sid));
                    p += sid.size();
                }
                pos = next_pos;
                continue;
            }
            if (gname.rfind("llvm.", 0) == 0) { pos = next_pos; continue; }

            GlobalInfo gi;
            gi.name = gname;
            bool is_constant = false;
            while (true) {
                size_t save = cur.p;
                auto w = cur.read_word();
                if (w == "internal" || w == "private") { gi.is_local = true; continue; }
                if (w == "external") { gi.is_ext = true; continue; }
                if (w == "thread_local") {
                    gi.is_tls = true;
                    cur.ws();
                    if (cur.peek() == '(') cur.skip_balanced('(', ')');
                    continue;
                }
                if (w == "constant") { is_constant = true; break; }
                if (w == "global") { break; }
                if (w == "unnamed_addr" || w == "local_unnamed_addr" || w == "dso_local" || w == "hidden" ||
                    w == "default" || w == "protected" || w == "common" || w == "weak" || w == "linkonce_odr" ||
                    w == "weak_odr" || w == "appending" || w == "externally_initialized" ||
                    w == "dllimport" || w == "dllexport") {
                    continue;
                }
                if (w == "addrspace") {
                    cur.ws();
                    if (cur.peek() == '(') cur.skip_balanced('(', ')');
                    continue;
                }
                cur.p = save;
                break;
            }
            gi.is_ro = is_constant;
            gi.type = parse_type(cur);
            cur.ws();
            // Remaining text up to `, section`, `, align`, `, !` is initializer (unless external)
            size_t rest_start = cur.p;
            // Find trailing `, align` and `, section "..."` outside quotes/brackets
            int depth = 0;
            bool in_q = false;
            size_t init_end = line.size();
            for (size_t i = rest_start; i < line.size(); ++i) {
                char c = line[i];
                if (c == '"') in_q = !in_q;
                if (in_q) continue;
                if (c == '[' || c == '{' || c == '<' || c == '(') depth++;
                else if (c == ']' || c == '}' || c == '>' || c == ')') depth--;
                else if (c == ',' && depth == 0) {
                    if (init_end == line.size()) init_end = i;
                    Cursor cc(line.substr(i + 1));
                    if (cc.eat_kw("align")) {
                        gi.align = (uint32_t)std::stoul(std::string(cc.read_word()));
                    } else if (cc.eat_kw("section")) {
                        gi.section = unescape_llvm_str(cc.read_quoted_raw());
                    }
                }
            }
            if (!gi.is_ext) {
                gi.init_raw = trim(line.substr(rest_start, init_end - rest_start));
                if (gi.init_raw.empty()) gi.is_ext = true;
            }
            globals.push_back(std::move(gi));
        } else if (line.rfind("declare ", 0) == 0) {
            auto fi = parse_func_header(line, false, attr_groups);
            if (fi.name.rfind("llvm.", 0) != 0) {
                func_map[fi.name] = fi;
                decl_funcs.push_back(std::move(fi));
            }
        } else if (line.rfind("define ", 0) == 0) {
            auto fi = parse_func_header(line, true, attr_groups);
            fi.body_start = next_pos;
            size_t end = text.find("\n}", next_pos);
            if (end == std::string::npos) die("unterminated define: " + fi.name);
            fi.body_end = end + 1;
            size_t nl2 = text.find('\n', end + 1);
            next_pos = (nl2 == std::string::npos) ? text.size() : nl2 + 1;
            func_map[fi.name] = fi;
            def_funcs.push_back(std::move(fi));
        }
        pos = next_pos;
    }

    for (auto& g : globals) {
        if (used_syms.count(g.name)) g.is_used = true;
    }

    // Track all known symbols so we don't duplicate sym lines.
    std::unordered_set<std::string> emitted_syms;
    std::unordered_set<std::string> needed_ext_fns;
    std::unordered_set<std::string> extra_data_syms;

    // Pre-convert all data initializers and all function bodies into buffers so we know every extra helper symbol first!
    std::string data_out;
    data_out.reserve(64 * 1024 * 1024);
    static const char* hx = "0123456789abcdef";

    for (auto& g : globals) {
        if (g.is_ext && g.name == "__mingw_initcharmax") {
            g.is_ext = false;
            g.init_raw = "0";
        }
        if (g.is_ext) continue;
        tc.compute_layout(g.type);
        uint32_t align = g.align ? g.align : tc.abi_align(g.type);
        uint64_t sz = tc.alloc_size(g.type);
        if (sz == 0) sz = 1;
        std::vector<uint8_t> buf;
        std::vector<Reloc> relocs;
        Cursor cc(g.init_raw);
        serialize_const(tc, g.type, cc, buf, relocs, extra_data_syms);
        bool all_zero = true;
        for (uint8_t b : buf) if (b != 0) { all_zero = false; break; }

        data_out += "data " + format_lir_name(g.name) + " size " + std::to_string(sz) +
                    " align " + std::to_string(align_to_log2(align));
        if (g.is_ro && g.section.empty()) data_out += " ro";
        if (!all_zero) {
            data_out += " bytes ";
            size_t old = data_out.size();
            data_out.resize(old + buf.size() * 2);
            for (size_t i = 0; i < buf.size(); ++i) {
                data_out[old + 2 * i] = hx[buf[i] >> 4];
                data_out[old + 2 * i + 1] = hx[buf[i] & 15];
            }
        }
        for (const auto& r : relocs) {
            data_out += " reloc " + std::to_string(r.offset) + " " + format_lir_name(r.sym);
            if (r.addend > 0) data_out += "+" + std::to_string(r.addend);
            else if (r.addend < 0) data_out += std::to_string(r.addend);
        }
        data_out.push_back('\n');
    }

    std::string fn_out;
    fn_out.reserve(256 * 1024 * 1024);
    for (const auto& fi : def_funcs) {
        if (fi.name.rfind("sc_f128_", 0) == 0) {
            // Unused 128-bit software-float helpers from super_rt.h (dead in the compiler).
            fn_out += "fn " + format_lir_name(fi.name) + "\n  sig (";
            bool has_agg_ret = is_agg_type(tc, fi.ret_type);
            for (size_t i = 0; i < fi.params.size(); ++i) {
                if (i > 0) fn_out += ", ";
                fn_out += lir_ty_of(tc, fi.params[i].type);
            }
            fn_out += ") -> " + (fi.ret_type->kind == TyKind::Void ? std::string("void") : lir_ty_of(tc, fi.ret_type)) + "\nb0(";
            for (size_t i = 0; i < fi.params.size(); ++i) {
                if (i > 0) fn_out += ", ";
                fn_out += "v" + std::to_string(i) + ": " + lir_ty_of(tc, fi.params[i].type);
            }
            if (has_agg_ret) {
                if (!fi.params.empty()) fn_out += ", ";
                fn_out += "v" + std::to_string(fi.params.size()) + ": ptr";
            }
            fn_out += "):\n  unreachable\n";
            continue;
        }
        std::string_view btxt(text.data() + fi.body_start, fi.body_end - fi.body_start);
        convert_function(fi, btxt, tc, func_map, non_char_tbaa, opts, needed_ext_fns, fn_out);
    }

    // Add naked context-switch functions from module asm on 64-bit native targets.
    bool has_ctx_swap = (tc.ptr_bytes == 8) && func_map.count("sc_runtime__sc_ctx_swap") > 0;
    bool has_ctx_entry = (tc.ptr_bytes == 8) && func_map.count("sc_runtime__sc_ctx_entry") > 0;
    if (has_ctx_swap) {
        fn_out += "fn @sc_runtime__sc_ctx_swap\n  naked\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  sys.ctxswap v0, v1\n  ret\n";
    }
    if (has_ctx_entry) {
        fn_out += "fn @sc_runtime__sc_ctx_entry\n  naked\n  sig () -> void\nb0:\n  sys.ctxentry\n  ret\n";
    }

    // Emit header + sym table + data + functions.
    std::string sym_out;
    sym_out.reserve(8 * 1024 * 1024);
    sym_out += "lir ptr " + std::to_string(tc.ptr_bytes) + "\n";

    for (const auto& g : globals) {
        if (!emitted_syms.insert(g.name).second) continue;
        sym_out += "sym " + format_lir_name(g.name) + (g.is_tls ? " tls" : " data") +
                   (g.is_local ? " local" : " global");
        if (g.is_used) sym_out += " used";
        if (g.is_ext) sym_out += " ext";
        if (!g.section.empty()) sym_out += " section " + format_lir_quoted(g.section);
        sym_out.push_back('\n');
    }
    for (const auto& fi : def_funcs) {
        if (!emitted_syms.insert(fi.name).second) continue;
        sym_out += "sym " + format_lir_name(fi.name) + " fn" + (fi.is_local ? " local" : " global");
        if (fi.noinline) sym_out += " noinline";
        if (fi.always) sym_out += " always";
        if (fi.cold) sym_out += " cold";
        sym_out.push_back('\n');
    }
    for (const auto& fi : decl_funcs) {
        if (!emitted_syms.insert(fi.name).second) continue;
        bool is_ctx = (fi.name == "sc_runtime__sc_ctx_swap" || fi.name == "sc_runtime__sc_ctx_entry");
        sym_out += "sym " + format_lir_name(fi.name) + " fn global";
        if (!is_ctx) sym_out += " ext";
        sym_out.push_back('\n');
    }
    for (const auto& fn : needed_ext_fns) {
        if (!emitted_syms.insert(fn).second) continue;
        sym_out += "sym " + format_lir_name(fn) + " fn global ext\n";
    }

    FILE* fout = std::fopen(pos_args[1].c_str(), "wb");
    if (!fout) die("cannot open output: " + pos_args[1]);
    std::fwrite(sym_out.data(), 1, sym_out.size(), fout);
    std::fwrite(data_out.data(), 1, data_out.size(), fout);
    std::fwrite(fn_out.data(), 1, fn_out.size(), fout);
    std::fclose(fout);

    if (tc.ptr_bytes == 4 && !mod_asm.empty()) {
        std::string asm_path = pos_args[1] + ".asm";
        FILE* fasm = std::fopen(asm_path.c_str(), "wb");
        if (!fasm) die("cannot open asm output: " + asm_path);
        std::fwrite(mod_asm.data(), 1, mod_asm.size(), fasm);
        std::fclose(fasm);
    }

    std::fprintf(stderr, "llvm2lir: %zu globals, %zu defines, %zu declares -> %zu bytes\n",
                 globals.size(), def_funcs.size(), decl_funcs.size(),
                 sym_out.size() + data_out.size() + fn_out.size());
    return 0;
}
