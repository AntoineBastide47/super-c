/*
 * Independent reference certificate checker for Super-C's prover (`src/prove/kernel.spc`).
 *
 * Zero shared code with Super-C. Pure C11 + libc.
 * Verifies certificates dumped by `SC_PROVE_DUMP=<path>`:
 *   - `LRAT`     : full Reverse Unit Propagation (RUP) checking to the empty clause
 *   - `LRAT_INC` : incremental RUP checking with original-clause markers to empty or `want_unit`
 *   - `THEORY`   : full equality, congruence, aggregate/seq fold, branch-and-bound,
 *                  Farkas combination, Chvatal-Gomory cut, product-row, fixed-operand,
 *                  and independent term-bound verification in exact 576-bit signed arithmetic
 *
 * Optional `--export-lrat-dir <dir>` writes each `LRAT` record as standard DIMACS
 * `.cnf` + `.lrat` files for external `cake_lpr` / `lrat-check` verification.
 */

#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- Constants matching Super-C certificate schema ------------------------------------------- */

#define NONE_U32 0xFFFFFFFFu

/* Term widths */
#define W_OTHER 0u
#define W_BOOL  1u
#define W_NAT   0xFFFEu
#define W_INT   0xFFFFu

/* Term opcodes (`src/prove/terms.spc`) */
#define T_INT   0u
#define T_BOOL  1u
#define T_VAR   2u
#define T_ADD   3u
#define T_SUB   4u
#define T_MUL   5u
#define T_NEG   6u
#define T_DIV   7u
#define T_REM   8u
#define T_BAND  9u
#define T_BOR   10u
#define T_BXOR  11u
#define T_SHL   12u
#define T_SHR   13u
#define T_BNOT  14u
#define T_CAST  15u
#define T_CALL  16u
#define T_REF   17u
#define T_LT    18u
#define T_LE    19u
#define T_EQ    20u
#define T_NE    21u
#define T_NOT   22u
#define T_AND   23u
#define T_OR    24u
#define T_AGG   25u
#define T_UPD   26u
#define T_SEL   27u
#define T_LOAD  28u
#define T_MREF  29u
#define T_VIEW  30u
#define T_DOWN  31u
#define T_ORD   32u
#define T_TAG   33u
#define T_PREF  34u
#define T_FADD  35u
#define T_FMUL  36u
#define T_FDIV  37u
#define T_FSQRT 38u
#define T_FFMA  39u
#define T_ITOF  40u
#define T_FTOI  41u
#define T_FCVT  42u
#define T_FLT   43u
#define T_FLE   44u
#define T_FEQ   45u
#define T_FRINT 46u
#define T_FREM  47u
#define T_FKEY  48u
#define T_FMID  49u
#define T_CLZ   50u

/* RowRef kinds */
#define RW_IN       0u
#define RW_LO       1u
#define RW_HI       2u
#define RW_SPLIT_LO 3u
#define RW_SPLIT_HI 4u
#define RW_EQ_LE    5u
#define RW_EQ_GE    6u
#define RW_HYP      7u
#define RW_CUT      8u
#define RW_FIX_LE   9u
#define RW_FIX_GE   10u
#define RW_PROD     11u

/* Node kinds */
#define N_LEAF  0u
#define N_SPLIT 1u

/* Fact kinds */
#define F_IN    0u
#define F_TRANS 1u
#define F_CONG  2u
#define F_ARITH 3u
#define F_LIT   4u
#define F_SEL   5u
#define F_SEQ   6u

/* Proof ends */
#define X_LA    0u
#define X_NEQ   1u
#define X_LITS  2u
#define X_CONST 3u

/* Sequence function tags (`(1 << 72) + op`) */
#define SEQ_AT    3u
#define SEQ_VIEWA 10u

#define LIN_MAX 4096u

/* ---- Exact 576-bit signed integer (9 x uint64_t limbs, two's complement) --------------------- */

#define BIG_LIMBS 9

typedef struct {
    uint64_t l[BIG_LIMBS];
} Big;

static Big big_zero(void) {
    Big r;
    memset(&r, 0, sizeof(r));
    return r;
}

static Big big_i64(int64_t v) {
    Big r;
    uint64_t ext = (v < 0) ? UINT64_MAX : 0u;
    r.l[0] = (uint64_t)v;
    for (int i = 1; i < BIG_LIMBS; i++) {
        r.l[i] = ext;
    }
    return r;
}

static Big big_one(void) {
    return big_i64(1);
}

static bool big_is_zero(const Big *a) {
    uint64_t acc = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        acc |= a->l[i];
    }
    return acc == 0;
}

static bool big_is_neg(const Big *a) {
    return (a->l[BIG_LIMBS - 1] >> 63) != 0;
}

static bool big_is_pos(const Big *a) {
    return !big_is_neg(a) && !big_is_zero(a);
}

static bool big_eq(const Big *a, const Big *b) {
    return memcmp(a->l, b->l, sizeof(a->l)) == 0;
}

static int big_cmp(const Big *a, const Big *b) {
    int64_t sa = (int64_t)a->l[BIG_LIMBS - 1];
    int64_t sb = (int64_t)b->l[BIG_LIMBS - 1];
    if (sa != sb) {
        return (sa < sb) ? -1 : 1;
    }
    for (int i = BIG_LIMBS - 2; i >= 0; i--) {
        if (a->l[i] != b->l[i]) {
            return (a->l[i] < b->l[i]) ? -1 : 1;
        }
    }
    return 0;
}

static bool big_add(const Big *a, const Big *b, Big *out) {
    Big r;
    unsigned __int128 carry = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 s = (unsigned __int128)a->l[i] + b->l[i] + carry;
        r.l[i] = (uint64_t)s;
        carry = s >> 64;
    }
    bool na = big_is_neg(a);
    bool nb = big_is_neg(b);
    bool nr = big_is_neg(&r);
    if (na == nb && nr != na) {
        return false; /* signed 576-bit overflow */
    }
    *out = r;
    return true;
}

static bool big_sub(const Big *a, const Big *b, Big *out) {
    Big r;
    unsigned __int128 borrow = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 ai = a->l[i];
        unsigned __int128 bi = (unsigned __int128)b->l[i] + borrow;
        r.l[i] = (uint64_t)(ai - bi);
        borrow = (ai < bi) ? 1 : 0;
    }
    bool na = big_is_neg(a);
    bool nb = big_is_neg(b);
    bool nr = big_is_neg(&r);
    if (na != nb && nr != na) {
        return false; /* signed 576-bit overflow */
    }
    *out = r;
    return true;
}

static bool big_neg(const Big *a, Big *out) {
    Big z = big_zero();
    return big_sub(&z, a, out);
}

/* Unsigned magnitude of signed Big (fails only on -2^575, which cannot be negated in 576 signed bits). */
static void big_mag_u(const Big *a, uint64_t mag[BIG_LIMBS], bool *neg) {
    if (!big_is_neg(a)) {
        *neg = false;
        memcpy(mag, a->l, sizeof(a->l));
        return;
    }
    *neg = true;
    unsigned __int128 carry = 1;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 v = (unsigned __int128)(~a->l[i]) + carry;
        mag[i] = (uint64_t)v;
        carry = v >> 64;
    }
}

static bool big_from_mag(const uint64_t mag[BIG_LIMBS], bool neg, Big *out) {
    if (!neg) {
        if ((mag[BIG_LIMBS - 1] >> 63) != 0) {
            return false; /* >= 2^575 */
        }
        memcpy(out->l, mag, sizeof(out->l));
        return true;
    }
    /* Negative: allow up to 2^575 exactly (mag == 1 << 575). */
    bool is_min = (mag[BIG_LIMBS - 1] == (1ULL << 63));
    if (is_min) {
        for (int i = 0; i < BIG_LIMBS - 1; i++) {
            if (mag[i] != 0) {
                return false;
            }
        }
    } else if ((mag[BIG_LIMBS - 1] >> 63) != 0) {
        return false;
    }
    unsigned __int128 carry = 1;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 v = (unsigned __int128)(~mag[i]) + carry;
        out->l[i] = (uint64_t)v;
        carry = v >> 64;
    }
    return true;
}

static bool big_mul(const Big *a, const Big *b, Big *out) {
    uint64_t ma[BIG_LIMBS], mb[BIG_LIMBS];
    bool na = false, nb = false;
    big_mag_u(a, ma, &na);
    big_mag_u(b, mb, &nb);
    uint64_t prod[2 * BIG_LIMBS];
    memset(prod, 0, sizeof(prod));
    for (int i = 0; i < BIG_LIMBS; i++) {
        if (ma[i] == 0) {
            continue;
        }
        unsigned __int128 carry = 0;
        for (int j = 0; j < BIG_LIMBS; j++) {
            unsigned __int128 cur =
                (unsigned __int128)ma[i] * mb[j] + prod[i + j] + carry;
            prod[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        prod[i + BIG_LIMBS] += (uint64_t)carry;
    }
    for (int i = BIG_LIMBS; i < 2 * BIG_LIMBS; i++) {
        if (prod[i] != 0) {
            return false;
        }
    }
    bool neg = (na != nb);
    /* Zero is always non-negative. */
    uint64_t nz = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        nz |= prod[i];
    }
    if (nz == 0) {
        *out = big_zero();
        return true;
    }
    return big_from_mag(prod, neg, out);
}

static int u576_cmp(const uint64_t a[BIG_LIMBS], const uint64_t b[BIG_LIMBS]) {
    for (int i = BIG_LIMBS - 1; i >= 0; i--) {
        if (a[i] != b[i]) {
            return (a[i] < b[i]) ? -1 : 1;
        }
    }
    return 0;
}

static void u576_sub(uint64_t a[BIG_LIMBS], const uint64_t b[BIG_LIMBS]) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 ai = a[i];
        unsigned __int128 bi = (unsigned __int128)b[i] + borrow;
        a[i] = (uint64_t)(ai - bi);
        borrow = (ai < bi) ? 1 : 0;
    }
}

static bool u576_is_zero(const uint64_t a[BIG_LIMBS]) {
    uint64_t x = 0;
    for (int i = 0; i < BIG_LIMBS; i++) {
        x |= a[i];
    }
    return x == 0;
}

static int u576_bitlen(const uint64_t a[BIG_LIMBS]) {
    for (int i = BIG_LIMBS - 1; i >= 0; i--) {
        if (a[i] != 0) {
            return i * 64 + (64 - __builtin_clzll(a[i]));
        }
    }
    return 0;
}

static void u576_divmod(const uint64_t num[BIG_LIMBS],
                        const uint64_t den[BIG_LIMBS],
                        uint64_t q[BIG_LIMBS],
                        uint64_t r[BIG_LIMBS]) {
    memset(q, 0, BIG_LIMBS * sizeof(uint64_t));
    memset(r, 0, BIG_LIMBS * sizeof(uint64_t));
    int nbits = u576_bitlen(num);
    for (int bit = nbits - 1; bit >= 0; bit--) {
        /* r <<= 1 */
        uint64_t carry = (num[bit / 64] >> (bit % 64)) & 1ULL;
        for (int i = 0; i < BIG_LIMBS; i++) {
            uint64_t next = r[i] >> 63;
            r[i] = (r[i] << 1) | carry;
            carry = next;
        }
        if (u576_cmp(r, den) >= 0) {
            u576_sub(r, den);
            q[bit / 64] |= (1ULL << (bit % 64));
        }
    }
}

/* Euclidean division by strictly positive `d > 0`: a = q * d + r, 0 <= r < d. */
static bool big_div_euclid_pos(const Big *a, const Big *d, Big *q_out) {
    if (!big_is_pos(d)) {
        return false;
    }
    uint64_t ma[BIG_LIMBS], md[BIG_LIMBS], mq[BIG_LIMBS], mr[BIG_LIMBS];
    bool na = false, nd = false;
    big_mag_u(a, ma, &na);
    big_mag_u(d, md, &nd);
    u576_divmod(ma, md, mq, mr);
    if (!na) {
        return big_from_mag(mq, false, q_out);
    }
    if (u576_is_zero(mr)) {
        return big_from_mag(mq, !u576_is_zero(mq), q_out);
    }
    /* Negative with non-zero remainder: q = -(mq + 1). */
    unsigned __int128 carry = 1;
    for (int i = 0; i < BIG_LIMBS; i++) {
        unsigned __int128 s = (unsigned __int128)mq[i] + carry;
        mq[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry != 0) {
        return false;
    }
    return big_from_mag(mq, true, q_out);
}

/* GCD of magnitudes of a and b (returns >= 0; fails only if result >= 2^575). */
static bool big_gcd(const Big *a, const Big *b, Big *out) {
    uint64_t x[BIG_LIMBS], y[BIG_LIMBS], q[BIG_LIMBS], r[BIG_LIMBS];
    bool na = false, nb = false;
    big_mag_u(a, x, &na);
    big_mag_u(b, y, &nb);
    while (!u576_is_zero(y)) {
        u576_divmod(x, y, q, r);
        memcpy(x, y, sizeof(x));
        memcpy(y, r, sizeof(y));
    }
    return big_from_mag(x, false, out);
}

static bool big_parse(const char *s, Big *out) {
    if (!s || !*s) {
        return false;
    }
    bool neg = false;
    if (*s == '-') {
        neg = true;
        s++;
    } else if (*s == '+') {
        s++;
    }
    if (!isdigit((unsigned char)*s)) {
        return false;
    }
    uint64_t mag[BIG_LIMBS];
    memset(mag, 0, sizeof(mag));
    while (*s) {
        if (!isdigit((unsigned char)*s)) {
            return false;
        }
        uint64_t digit = (uint64_t)(*s - '0');
        unsigned __int128 carry = digit;
        for (int i = 0; i < BIG_LIMBS; i++) {
            unsigned __int128 v = (unsigned __int128)mag[i] * 10u + carry;
            mag[i] = (uint64_t)v;
            carry = v >> 64;
        }
        if (carry != 0) {
            return false;
        }
        s++;
    }
    if (u576_is_zero(mag)) {
        *out = big_zero();
        return true;
    }
    return big_from_mag(mag, neg, out);
}

static bool big_pow2(uint32_t k, Big *out) {
    if (k >= 575u) {
        return false;
    }
    *out = big_zero();
    out->l[k / 64u] = 1ULL << (k % 64u);
    return true;
}

static bool big_to_u32(const Big *a, uint32_t *out) {
    if (big_is_neg(a)) {
        return false;
    }
    for (int i = 1; i < BIG_LIMBS; i++) {
        if (a->l[i] != 0) {
            return false;
        }
    }
    if (a->l[0] > UINT32_MAX) {
        return false;
    }
    *out = (uint32_t)a->l[0];
    return true;
}

static bool big_is_seq_tag(const Big *a, uint64_t op) {
    /* `(1 << 72) + op`: limb 1 == (1 << 8) == 256, limb 0 == op, higher limbs 0. */
    if (a->l[0] != op || a->l[1] != (1ULL << 8)) {
        return false;
    }
    for (int i = 2; i < BIG_LIMBS; i++) {
        if (a->l[i] != 0) {
            return false;
        }
    }
    return true;
}

/* ---- Dynamic buffers & tokenizer ------------------------------------------------------------- */

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) {
        fprintf(stderr, "recheck: out of memory (%zu bytes)\n", n);
        exit(2);
    }
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) {
        fprintf(stderr, "recheck: out of memory\n");
        exit(2);
    }
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) {
        fprintf(stderr, "recheck: out of memory (%zu bytes)\n", n);
        exit(2);
    }
    return p;
}

typedef struct {
    FILE *fp;
    char *line;
    size_t cap;
    uint64_t lineno;
    bool eof;
} Reader;

static bool read_line(Reader *rd) {
    if (rd->eof) {
        return false;
    }
    if (!rd->line) {
        rd->cap = 4096;
        rd->line = (char *)xmalloc(rd->cap);
    }
    size_t len = 0;
    for (;;) {
        int ch = fgetc(rd->fp);
        if (ch == EOF) {
            if (len == 0) {
                rd->eof = true;
                return false;
            }
            break;
        }
        if (ch == '\n') {
            break;
        }
        if (len + 2 >= rd->cap) {
            rd->cap *= 2;
            rd->line = (char *)xrealloc(rd->line, rd->cap);
        }
        rd->line[len++] = (char)ch;
    }
    if (len > 0 && rd->line[len - 1] == '\r') {
        len--;
    }
    rd->line[len] = '\0';
    rd->lineno++;
    return true;
}

static const char *next_tok(const char **p, char *buf, size_t bufsz) {
    const char *s = *p;
    while (*s == ' ' || *s == '\t') {
        s++;
    }
    if (!*s) {
        *p = s;
        return NULL;
    }
    size_t i = 0;
    while (*s && *s != ' ' && *s != '\t') {
        if (i + 1 >= bufsz) {
            return NULL;
        }
        buf[i++] = *s++;
    }
    buf[i] = '\0';
    *p = s;
    return buf;
}

static bool parse_u32_tok(const char **p, uint32_t *out) {
    char tok[64];
    if (!next_tok(p, tok, sizeof(tok))) {
        return false;
    }
    if (!isdigit((unsigned char)tok[0])) {
        return false;
    }
    char *end = NULL;
    unsigned long long v = strtoull(tok, &end, 10);
    if (!end || *end != '\0' || v > UINT32_MAX) {
        return false;
    }
    *out = (uint32_t)v;
    return true;
}

static bool parse_big_tok(const char **p, Big *out) {
    char tok[256];
    if (!next_tok(p, tok, sizeof(tok))) {
        return false;
    }
    return big_parse(tok, out);
}

static bool expect_tok(const char **p, const char *want) {
    char tok[64];
    if (!next_tok(p, tok, sizeof(tok))) {
        return false;
    }
    return strcmp(tok, want) == 0;
}

static bool no_more_toks(const char **p) {
    const char *s = *p;
    while (*s == ' ' || *s == '\t') {
        s++;
    }
    return *s == '\0';
}

/* ---- LRAT & LRAT_INC verification ------------------------------------------------------------ */

typedef struct {
    uint32_t *lits;
    uint32_t len;
} Clause;

static void free_clauses(Clause *cs, size_t n) {
    if (!cs) {
        return;
    }
    for (size_t i = 0; i < n; i++) {
        free(cs[i].lits);
    }
    free(cs);
}

/* Scan a hint clause under assignment `val` (0=unset, 1=true, 2=false).
 * Returns:
 *   0 = falsified (conflict)
 *   1 = unit (sets `*unit_lit`)
 *  -1 = invalid (already satisfied, out-of-range literal, or >= 2 unassigned)
 */
static int scan_rup_hint(const Clause *c, const uint8_t *val, uint32_t nl, uint32_t *unit_lit) {
    uint32_t u = NONE_U32;
    for (uint32_t i = 0; i < c->len; i++) {
        uint32_t l = c->lits[i];
        if (l >= nl) {
            return -1;
        }
        uint8_t v = val[l];
        if (v == 1) {
            return -1;
        }
        if (v == 0) {
            if (u != NONE_U32 && l != u) {
                return -1;
            }
            u = l;
        }
    }
    if (u == NONE_U32) {
        return 0;
    }
    *unit_lit = u;
    return 1;
}

static void undo_assigns(uint8_t *val, const uint32_t *touched, uint32_t ntouched) {
    for (uint32_t i = 0; i < ntouched; i++) {
        uint32_t l = touched[i];
        val[l] = 0;
        val[l ^ 1u] = 0;
    }
}

typedef struct {
    uint32_t id;
    uint32_t *lits;
    uint32_t nlits;
    uint32_t *hints;
    uint32_t nhints;
} LratStepRec;

static void export_lrat_dimacs(const char *dir,
                               uint64_t idx,
                               uint32_t nv,
                               const Clause *orig,
                               uint32_t m,
                               const LratStepRec *steps,
                               size_t nsteps) {
    char cnf_path[1024];
    char lrat_path[1024];
    snprintf(cnf_path, sizeof(cnf_path), "%s/cert_%" PRIu64 ".cnf", dir, idx);
    snprintf(lrat_path, sizeof(lrat_path), "%s/cert_%" PRIu64 ".lrat", dir, idx);
    FILE *fc = fopen(cnf_path, "wb");
    FILE *fl = fopen(lrat_path, "wb");
    if (!fc || !fl) {
        if (fc) fclose(fc);
        if (fl) fclose(fl);
        return;
    }
    fprintf(fc, "p cnf %u %u\n", nv, m);
    for (uint32_t i = 0; i < m; i++) {
        for (uint32_t j = 0; j < orig[i].len; j++) {
            uint32_t l = orig[i].lits[j];
            int64_t d = (int64_t)(l >> 1) + 1;
            if (l & 1u) d = -d;
            fprintf(fc, "%" PRId64 " ", d);
        }
        fprintf(fc, "0\n");
    }
    for (size_t i = 0; i < nsteps; i++) {
        fprintf(fl, "%u ", steps[i].id);
        for (uint32_t j = 0; j < steps[i].nlits; j++) {
            uint32_t l = steps[i].lits[j];
            int64_t d = (int64_t)(l >> 1) + 1;
            if (l & 1u) d = -d;
            fprintf(fl, "%" PRId64 " ", d);
        }
        fprintf(fl, "0 ");
        for (uint32_t j = 0; j < steps[i].nhints; j++) {
            fprintf(fl, "%u ", steps[i].hints[j]);
        }
        fprintf(fl, "0\n");
    }
    fclose(fc);
    fclose(fl);
}

static bool check_lrat(Reader *rd,
                       uint32_t nv,
                       uint32_t m,
                       const char *export_dir,
                       uint64_t export_idx,
                       const char **err) {
    if (nv > 0x3FFFFFFFu) {
        *err = "LRAT nv overflow";
        return false;
    }
    uint32_t nl = 2u * nv;
    Clause *orig = (Clause *)xcalloc(m, sizeof(Clause));
    bool ok = true;
    for (uint32_t i = 0; i < m; i++) {
        if (!read_line(rd)) {
            *err = "LRAT unexpected EOF in clauses";
            free_clauses(orig, m);
            return false;
        }
        const char *p = rd->line;
        uint32_t len = 0;
        if (!expect_tok(&p, "C") || !parse_u32_tok(&p, &len)) {
            *err = "LRAT malformed C line";
            free_clauses(orig, m);
            return false;
        }
        orig[i].len = len;
        orig[i].lits = (uint32_t *)xmalloc((size_t)len * sizeof(uint32_t));
        for (uint32_t j = 0; j < len; j++) {
            if (!parse_u32_tok(&p, &orig[i].lits[j])) {
                *err = "LRAT truncated C literals";
                free_clauses(orig, m);
                return false;
            }
        }
        if (!no_more_toks(&p)) {
            *err = "LRAT trailing tokens on C line";
            free_clauses(orig, m);
            return false;
        }
    }

    uint8_t *val = (uint8_t *)xcalloc(nl ? nl : 1, 1);
    uint32_t *touched = NULL;
    size_t touched_cap = 0;
    Clause *derived = NULL;
    size_t nder = 0, der_cap = 0;
    LratStepRec *recs = NULL;
    size_t nrecs = 0, recs_cap = 0;
    bool derived_empty = false;

    for (;;) {
        if (!read_line(rd)) {
            *err = "LRAT unexpected EOF before END";
            ok = false;
            break;
        }
        const char *p = rd->line;
        char tag[16];
        if (!next_tok(&p, tag, sizeof(tag))) {
            *err = "LRAT empty line";
            ok = false;
            break;
        }
        if (strcmp(tag, "END") == 0) {
            if (!no_more_toks(&p)) {
                *err = "LRAT trailing tokens on END";
                ok = false;
            }
            break;
        }
        if (!ok) {
            continue; /* drain to END */
        }
        if (strcmp(tag, "S") != 0) {
            *err = "LRAT expected S or END";
            ok = false;
            continue;
        }
        uint32_t id = 0, n = 0, nh = 0;
        if (!parse_u32_tok(&p, &id) || !parse_u32_tok(&p, &n)) {
            *err = "LRAT malformed S header";
            ok = false;
            continue;
        }
        uint64_t expected_id = (uint64_t)m + (uint64_t)nder + 1u;
        if ((uint64_t)id != expected_id) {
            *err = "LRAT non-sequential step id";
            ok = false;
            continue;
        }
        uint32_t *lits = (uint32_t *)xmalloc((size_t)n * sizeof(uint32_t));
        for (uint32_t j = 0; j < n; j++) {
            if (!parse_u32_tok(&p, &lits[j])) {
                *err = "LRAT truncated S literals";
                free(lits);
                ok = false;
                break;
            }
        }
        if (!ok) {
            continue;
        }
        if (!expect_tok(&p, "|") || !parse_u32_tok(&p, &nh)) {
            *err = "LRAT missing | or hint count";
            free(lits);
            ok = false;
            continue;
        }
        uint32_t *hints = (uint32_t *)xmalloc((size_t)nh * sizeof(uint32_t));
        for (uint32_t j = 0; j < nh; j++) {
            if (!parse_u32_tok(&p, &hints[j])) {
                *err = "LRAT truncated hints";
                free(lits);
                free(hints);
                ok = false;
                break;
            }
        }
        if (!ok) {
            continue;
        }
        if (!no_more_toks(&p)) {
            *err = "LRAT trailing tokens on S line";
            free(lits);
            free(hints);
            ok = false;
            continue;
        }

        size_t need = (size_t)n + (size_t)nh + 1u;
        if (need > touched_cap) {
            touched_cap = need * 2u;
            touched = (uint32_t *)xrealloc(touched, touched_cap * sizeof(uint32_t));
        }
        uint32_t ntouched = 0;
        bool holds = false;

        for (uint32_t j = 0; j < n; j++) {
            uint32_t l = lits[j];
            if (l >= nl) {
                *err = "LRAT literal out of bounds";
                ok = false;
                break;
            }
            if (val[l] == 1) {
                holds = true; /* tautology */
            }
            uint32_t neg = l ^ 1u;
            if (val[neg] == 0) {
                val[neg] = 1;
                val[l] = 2;
                touched[ntouched++] = neg;
            }
        }

        if (ok && !holds) {
            for (uint32_t j = 0; j < nh; j++) {
                uint32_t h = hints[j];
                if (h == 0 || h >= id) {
                    *err = "LRAT hint id out of bounds";
                    ok = false;
                    break;
                }
                const Clause *hc = (h <= m) ? &orig[h - 1u] : &derived[h - m - 1u];
                uint32_t ulit = NONE_U32;
                int res = scan_rup_hint(hc, val, nl, &ulit);
                if (res < 0) {
                    *err = "LRAT hint not unit or conflict";
                    ok = false;
                    break;
                }
                if (res == 0) {
                    holds = true;
                    break;
                }
                if (val[ulit] == 0) {
                    val[ulit] = 1;
                    val[ulit ^ 1u] = 2;
                    touched[ntouched++] = ulit;
                }
            }
        }
        undo_assigns(val, touched, ntouched);

        if (!ok || !holds) {
            if (ok) {
                *err = "LRAT step failed RUP check";
                ok = false;
            }
            free(lits);
            free(hints);
            continue;
        }

        if (nder == der_cap) {
            der_cap = der_cap ? der_cap * 2u : 64u;
            derived = (Clause *)xrealloc(derived, der_cap * sizeof(Clause));
        }
        derived[nder].lits = lits;
        derived[nder].len = n;
        nder++;

        if (export_dir) {
            if (nrecs == recs_cap) {
                recs_cap = recs_cap ? recs_cap * 2u : 64u;
                recs = (LratStepRec *)xrealloc(recs, recs_cap * sizeof(LratStepRec));
            }
            recs[nrecs].id = id;
            recs[nrecs].lits = lits;
            recs[nrecs].nlits = n;
            recs[nrecs].hints = hints;
            recs[nrecs].nhints = nh;
            nrecs++;
        } else {
            free(hints);
        }

        if (n == 0) {
            derived_empty = true;
        }
    }

    if (ok && !derived_empty) {
        *err = "LRAT proof never derived empty clause";
        ok = false;
    }
    if (ok && export_dir) {
        export_lrat_dimacs(export_dir, export_idx, nv, orig, m, recs, nrecs);
    }
    for (size_t i = 0; i < nrecs; i++) {
        free(recs[i].hints);
    }
    free(recs);
    free(touched);
    free(val);
    free_clauses(derived, nder);
    free_clauses(orig, m);
    return ok;
}

typedef struct {
    bool is_orig;
    uint32_t orig_ci;
    Clause der;
} IncEntry;

static bool check_lrat_inc(Reader *rd,
                           uint32_t nv,
                           uint32_t m,
                           uint32_t want_unit,
                           const char **err) {
    if (nv > 0x3FFFFFFFu) {
        *err = "LRAT_INC nv overflow";
        return false;
    }
    uint32_t nl = 2u * nv;
    Clause *orig = (Clause *)xcalloc(m, sizeof(Clause));
    for (uint32_t i = 0; i < m; i++) {
        if (!read_line(rd)) {
            *err = "LRAT_INC unexpected EOF in clauses";
            free_clauses(orig, m);
            return false;
        }
        const char *p = rd->line;
        uint32_t len = 0;
        if (!expect_tok(&p, "C") || !parse_u32_tok(&p, &len)) {
            *err = "LRAT_INC malformed C line";
            free_clauses(orig, m);
            return false;
        }
        orig[i].len = len;
        orig[i].lits = (uint32_t *)xmalloc((size_t)len * sizeof(uint32_t));
        for (uint32_t j = 0; j < len; j++) {
            if (!parse_u32_tok(&p, &orig[i].lits[j])) {
                *err = "LRAT_INC truncated C literals";
                free_clauses(orig, m);
                return false;
            }
        }
        if (!no_more_toks(&p)) {
            *err = "LRAT_INC trailing tokens on C line";
            free_clauses(orig, m);
            return false;
        }
    }

    uint8_t *val = (uint8_t *)xcalloc(nl ? nl : 1, 1);
    uint32_t *touched = NULL;
    size_t touched_cap = 0;
    IncEntry *entries = NULL;
    size_t nent = 0, ent_cap = 0;
    bool ok = true;
    bool proved = false;

    for (;;) {
        if (!read_line(rd)) {
            *err = "LRAT_INC unexpected EOF before END";
            ok = false;
            break;
        }
        const char *p = rd->line;
        char tag[16];
        if (!next_tok(&p, tag, sizeof(tag))) {
            *err = "LRAT_INC empty line";
            ok = false;
            break;
        }
        if (strcmp(tag, "END") == 0) {
            if (!no_more_toks(&p)) {
                *err = "LRAT_INC trailing tokens on END";
                ok = false;
            }
            break;
        }
        if (!ok) {
            continue;
        }
        if (strcmp(tag, "O") == 0) {
            uint32_t id = 0, ci = 0;
            if (!parse_u32_tok(&p, &id) || !parse_u32_tok(&p, &ci) || !no_more_toks(&p)) {
                *err = "LRAT_INC malformed O line";
                ok = false;
                continue;
            }
            if ((uint64_t)id != (uint64_t)nent + 1u || ci >= m) {
                *err = "LRAT_INC bad O id or clause index";
                ok = false;
                continue;
            }
            if (want_unit != NONE_U32) {
                bool only_want = true;
                for (uint32_t j = 0; j < orig[ci].len; j++) {
                    if (orig[ci].lits[j] != want_unit) {
                        only_want = false;
                        break;
                    }
                }
                if (only_want) {
                    proved = true;
                }
            }
            if (nent == ent_cap) {
                ent_cap = ent_cap ? ent_cap * 2u : 64u;
                entries = (IncEntry *)xrealloc(entries, ent_cap * sizeof(IncEntry));
            }
            entries[nent].is_orig = true;
            entries[nent].orig_ci = ci;
            entries[nent].der.lits = NULL;
            entries[nent].der.len = 0;
            nent++;
            continue;
        }
        if (strcmp(tag, "S") != 0) {
            *err = "LRAT_INC expected O, S, or END";
            ok = false;
            continue;
        }
        uint32_t id = 0, n = 0, nh = 0;
        if (!parse_u32_tok(&p, &id) || !parse_u32_tok(&p, &n)) {
            *err = "LRAT_INC malformed S header";
            ok = false;
            continue;
        }
        if ((uint64_t)id != (uint64_t)nent + 1u) {
            *err = "LRAT_INC non-sequential S id";
            ok = false;
            continue;
        }
        uint32_t *lits = (uint32_t *)xmalloc((size_t)n * sizeof(uint32_t));
        for (uint32_t j = 0; j < n; j++) {
            if (!parse_u32_tok(&p, &lits[j])) {
                *err = "LRAT_INC truncated S literals";
                free(lits);
                ok = false;
                break;
            }
        }
        if (!ok) {
            continue;
        }
        if (!expect_tok(&p, "|") || !parse_u32_tok(&p, &nh)) {
            *err = "LRAT_INC missing | or hint count";
            free(lits);
            ok = false;
            continue;
        }
        uint32_t *hints = (uint32_t *)xmalloc((size_t)nh * sizeof(uint32_t));
        for (uint32_t j = 0; j < nh; j++) {
            if (!parse_u32_tok(&p, &hints[j])) {
                *err = "LRAT_INC truncated hints";
                free(lits);
                free(hints);
                ok = false;
                break;
            }
        }
        if (!ok) {
            continue;
        }
        if (!no_more_toks(&p)) {
            *err = "LRAT_INC trailing tokens on S line";
            free(lits);
            free(hints);
            ok = false;
            continue;
        }

        size_t need = (size_t)n + (size_t)nh + 1u;
        if (need > touched_cap) {
            touched_cap = need * 2u;
            touched = (uint32_t *)xrealloc(touched, touched_cap * sizeof(uint32_t));
        }
        uint32_t ntouched = 0;
        bool holds = false;

        for (uint32_t j = 0; j < n; j++) {
            uint32_t l = lits[j];
            if (l >= nl) {
                *err = "LRAT_INC literal out of bounds";
                ok = false;
                break;
            }
            if (val[l] == 1) {
                holds = true;
            }
            uint32_t neg = l ^ 1u;
            if (val[neg] == 0) {
                val[neg] = 1;
                val[l] = 2;
                touched[ntouched++] = neg;
            }
        }

        if (ok && !holds) {
            for (uint32_t j = 0; j < nh; j++) {
                uint32_t h = hints[j];
                if (h == 0 || h >= id) {
                    *err = "LRAT_INC hint id out of bounds";
                    ok = false;
                    break;
                }
                const IncEntry *he = &entries[h - 1u];
                const Clause *hc = he->is_orig ? &orig[he->orig_ci] : &he->der;
                uint32_t ulit = NONE_U32;
                int res = scan_rup_hint(hc, val, nl, &ulit);
                if (res < 0) {
                    *err = "LRAT_INC hint not unit or conflict";
                    ok = false;
                    break;
                }
                if (res == 0) {
                    holds = true;
                    break;
                }
                if (val[ulit] == 0) {
                    val[ulit] = 1;
                    val[ulit ^ 1u] = 2;
                    touched[ntouched++] = ulit;
                }
            }
        }
        undo_assigns(val, touched, ntouched);
        free(hints);

        if (!ok || !holds) {
            if (ok) {
                *err = "LRAT_INC step failed RUP check";
                ok = false;
            }
            free(lits);
            continue;
        }

        if (n == 0 || (want_unit != NONE_U32 && n == 1 && lits[0] == want_unit)) {
            proved = true;
        }
        if (nent == ent_cap) {
            ent_cap = ent_cap ? ent_cap * 2u : 64u;
            entries = (IncEntry *)xrealloc(entries, ent_cap * sizeof(IncEntry));
        }
        entries[nent].is_orig = false;
        entries[nent].orig_ci = 0;
        entries[nent].der.lits = lits;
        entries[nent].der.len = n;
        nent++;
    }

    if (ok && !proved) {
        *err = "LRAT_INC proof derived neither empty clause nor want_unit";
        ok = false;
    }
    for (size_t i = 0; i < nent; i++) {
        free(entries[i].der.lits);
    }
    free(entries);
    free(touched);
    free(val);
    free_clauses(orig, m);
    return ok;
}

/* ---- THEORY certificate structures & verification -------------------------------------------- */

typedef struct {
    bool present;
    uint32_t op;
    uint32_t w;
    bool sg;
    uint32_t a;
    uint32_t b;
    Big val;
    bool dump_has_lo;
    Big dump_lo;
    bool dump_has_hi;
    Big dump_hi;
    uint32_t *ops;
    uint32_t nops;
} Term;

typedef struct {
    Big c;
    uint32_t atom;
} LinTerm;

typedef struct {
    LinTerm *data;
    size_t len;
    size_t cap;
} LinVec;

static void lin_push(LinVec *v, Big c, uint32_t atom) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2u : 16u;
        v->data = (LinTerm *)xrealloc(v->data, v->cap * sizeof(LinTerm));
    }
    v->data[v->len].c = c;
    v->data[v->len].atom = atom;
    v->len++;
}

static void lin_free(LinVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

typedef struct {
    Big k;
    LinVec terms;
} Row;

typedef struct {
    uint32_t a;
    uint32_t b;
} Pair32;

typedef struct {
    uint32_t term;
    uint32_t pol;
} Lit32;

typedef struct {
    uint32_t kind;
    uint32_t a;
    uint32_t b;
    uint32_t p;
    uint32_t q;
} Fact;

typedef struct {
    uint32_t kind;
    uint32_t atom;
    Big v;
    uint32_t left;
    uint32_t right;
    uint32_t ms;
    uint32_t mn;
} TreeNode;

typedef struct {
    uint32_t kind;
    uint32_t i;
} RowRef;

typedef struct {
    Big m;
    RowRef r;
} Mult;

typedef struct {
    uint32_t root;
    uint32_t ha;
    uint32_t hb;
    uint32_t upto;
} Tree;

typedef struct {
    uint32_t ms;
    uint32_t mn;
    uint32_t upto;
} Cut;

typedef struct {
    RowRef a;
    RowRef b;
    uint32_t ms;
    uint32_t mn;
} Prod;

typedef struct {
    Term *terms;
    uint32_t nt;

    Row *rows;
    uint32_t nrows;
    Pair32 *eqs;
    uint32_t neqs_eq;
    Pair32 *neqs;
    uint32_t nneqs;
    Lit32 *lits;
    uint32_t nlits;

    Fact *facts;
    uint32_t nfacts;
    uint32_t *cargs;
    uint32_t ncargs;
    TreeNode *nodes;
    uint32_t nnodes;
    Mult *mults;
    uint32_t nmults;
    Tree *trees;
    uint32_t ntrees;
    Cut *cuts;
    uint32_t ncuts;
    Prod *prods;
    uint32_t nprods;
    uint32_t *monos;
    uint32_t nmonos;

    uint32_t end_kind;
    uint32_t end_p;
    uint32_t end_q;

    /* Verified cuts cache */
    Row *cut_rows;
    bool *cut_ok;
    uint32_t ncut_built;

    /* Active branch-and-bound path (`node << 1 | side`) */
    uint64_t *path;
    size_t path_len;
    size_t path_cap;
} TheoryCtx;

static void theory_free(TheoryCtx *ctx) {
    if (ctx->terms) {
        for (uint32_t i = 0; i < ctx->nt; i++) {
            free(ctx->terms[i].ops);
        }
        free(ctx->terms);
    }
    if (ctx->rows) {
        for (uint32_t i = 0; i < ctx->nrows; i++) {
            lin_free(&ctx->rows[i].terms);
        }
        free(ctx->rows);
    }
    if (ctx->cut_rows) {
        for (uint32_t i = 0; i < ctx->ncut_built; i++) {
            lin_free(&ctx->cut_rows[i].terms);
        }
        free(ctx->cut_rows);
    }
    free(ctx->cut_ok);
    free(ctx->eqs);
    free(ctx->neqs);
    free(ctx->lits);
    free(ctx->facts);
    free(ctx->cargs);
    free(ctx->nodes);
    free(ctx->mults);
    free(ctx->trees);
    free(ctx->cuts);
    free(ctx->prods);
    free(ctx->monos);
    free(ctx->path);
}

static const Term *get_term(const TheoryCtx *ctx, uint32_t id) {
    if (id >= ctx->nt || !ctx->terms[id].present) {
        return NULL;
    }
    return &ctx->terms[id];
}

static bool exact_w(uint32_t w) {
    return w == W_NAT || w == W_INT;
}

static bool term_is_int(const TheoryCtx *ctx, uint32_t id) {
    const Term *t = get_term(ctx, id);
    return t && t->w > W_BOOL;
}

static bool term_is_bool(const TheoryCtx *ctx, uint32_t id) {
    const Term *t = get_term(ctx, id);
    return t && t->w == W_BOOL;
}

static bool op_exact(uint32_t op) {
    return op >= T_ADD && op <= T_REM;
}

static bool op_commutes(uint32_t op) {
    switch (op) {
        case T_ADD: case T_MUL: case T_BAND: case T_BOR: case T_BXOR:
        case T_EQ: case T_NE: case T_AND: case T_OR:
            return true;
        default:
            return false;
    }
}

static bool op_pooled(uint32_t op) {
    return op == T_CALL || op == T_AGG || op == T_UPD || op == T_FFMA;
}

static bool same_op(const Term *x, const Term *y) {
    if (x->op != y->op) {
        return false;
    }
    if (!big_eq(&x->val, &y->val)) {
        return false;
    }
    return op_exact(x->op) || x->op == T_INT || (x->w == y->w && x->sg == y->sg);
}

static bool same_pair(uint32_t a1, uint32_t b1, uint32_t a2, uint32_t b2) {
    return (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2);
}

/* Independent computation of fixed-width integer range [lo, hi]. */
static bool type_range(uint32_t w, bool sg, Big *lo, Big *hi) {
    if (w <= W_BOOL || exact_w(w) || w > 512u) {
        return false;
    }
    Big one = big_one();
    if (!sg) {
        *lo = big_zero();
        Big p;
        if (!big_pow2(w, &p) || !big_sub(&p, &one, hi)) {
            return false;
        }
        return true;
    }
    Big p;
    if (!big_pow2(w - 1u, &p) || !big_neg(&p, lo) || !big_sub(&p, &one, hi)) {
        return false;
    }
    return true;
}

static bool nat_valued(const TheoryCtx *ctx, uint32_t id, uint32_t depth) {
    const Term *x = get_term(ctx, id);
    if (!x) {
        return false;
    }
    if (x->op == T_INT) {
        return !big_is_neg(&x->val);
    }
    if (x->w == W_NAT &&
        (x->op == T_VAR || x->op == T_CALL || x->op == T_SEL || x->op == T_LOAD)) {
        return true;
    }
    if (depth >= 4u || (x->op != T_MUL && x->op != T_DIV && x->op != T_REM)) {
        return false;
    }
    for (int side = 0; side < 2; side++) {
        uint32_t u = (side == 0) ? x->a : x->b;
        const Term *ut = get_term(ctx, u);
        if (!ut) {
            return false;
        }
        bool fixed = !exact_w(ut->w) && ut->w > W_BOOL && !ut->sg;
        if (!fixed && !(ut->w == W_NAT && nat_valued(ctx, u, depth + 1u)) &&
            !(ut->op == T_INT && !big_is_neg(&ut->val))) {
            return false;
        }
    }
    return true;
}

static bool compute_bounds(const TheoryCtx *ctx, uint32_t id, Big *lo, Big *hi) {
    const Term *x = get_term(ctx, id);
    if (!x || x->w <= W_BOOL) {
        return false;
    }
    if (x->op == T_CLZ) {
        const Term *a = get_term(ctx, x->a);
        if (!a || a->w <= W_BOOL || exact_w(a->w)) {
            return false;
        }
        *lo = big_zero();
        *hi = big_i64((int64_t)a->w);
        return true;
    }
    if (x->op == T_ORD) {
        *lo = big_i64(-1);
        *hi = big_one();
        return true;
    }
    if (x->op == T_MUL) {
        const Term *p = get_term(ctx, x->a);
        const Term *q = get_term(ctx, x->b);
        if (!p || !q || p->w <= W_BOOL || q->w <= W_BOOL ||
            exact_w(p->w) || exact_w(q->w) || p->op == T_MUL || q->op == T_MUL) {
            return false;
        }
        Big ends[4];
        if (!type_range(p->w, p->sg, &ends[0], &ends[1]) ||
            !type_range(q->w, q->sg, &ends[2], &ends[3])) {
            return false;
        }
        Big mn = big_zero(), mx = big_zero();
        for (int j = 0; j < 4; j++) {
            Big v;
            if (!big_mul(&ends[j / 2], &ends[2 + (j % 2)], &v)) {
                return false;
            }
            if (j == 0 || big_cmp(&v, &mn) < 0) mn = v;
            if (j == 0 || big_cmp(&mx, &v) < 0) mx = v;
        }
        *lo = mn;
        *hi = mx;
        return true;
    }
    if (exact_w(x->w)) {
        return false;
    }
    if (!type_range(x->w, x->sg, lo, hi)) {
        return false;
    }
    if (!x->sg && (x->op == T_REM || x->op == T_BAND)) {
        const Term *y = get_term(ctx, x->b);
        if (y && y->op == T_INT && !big_is_zero(&y->val) && !big_is_neg(&y->val)) {
            if (x->op == T_REM) {
                Big one = big_one();
                if (!big_sub(&y->val, &one, hi)) {
                    return false;
                }
            } else {
                *hi = y->val;
            }
        }
    }
    return true;
}

static bool compute_low(const TheoryCtx *ctx, uint32_t id, Big *lo_out) {
    const Term *x = get_term(ctx, id);
    if (!x) {
        return false;
    }
    if (x->w == W_NAT && nat_valued(ctx, id, 0)) {
        *lo_out = big_zero();
        return true;
    }
    Big hi;
    return compute_bounds(ctx, id, lo_out, &hi);
}

static bool compute_high(const TheoryCtx *ctx, uint32_t id, Big *hi_out) {
    Big lo;
    return compute_bounds(ctx, id, &lo, hi_out);
}

static bool sum_up(LinVec *v) {
    size_t n = v->len;
    for (size_t j = 1; j < n; j++) {
        LinTerm x = v->data[j];
        size_t q = j;
        while (q > 0 && v->data[q - 1].atom > x.atom) {
            v->data[q] = v->data[q - 1];
            q--;
        }
        v->data[q] = x;
    }
    size_t o = 0;
    size_t j = 0;
    while (j < n) {
        LinTerm x = v->data[j++];
        while (j < n && v->data[j].atom == x.atom) {
            if (!big_add(&x.c, &v->data[j].c, &x.c)) {
                return false;
            }
            j++;
        }
        if (!big_is_zero(&x.c)) {
            v->data[o++] = x;
        }
    }
    v->len = o;
    return true;
}

static bool tighten(LinVec *v, Big *k) {
    if (!sum_up(v)) {
        return false;
    }
    if (v->len == 0) {
        return true;
    }
    Big g = big_zero();
    for (size_t j = 0; j < v->len; j++) {
        if (!big_gcd(&g, &v->data[j].c, &g)) {
            return false;
        }
        Big one = big_one();
        if (big_eq(&g, &one)) {
            return true;
        }
    }
    if (big_is_zero(&g)) {
        return true;
    }
    for (size_t j = 0; j < v->len; j++) {
        if (!big_div_euclid_pos(&v->data[j].c, &g, &v->data[j].c)) {
            return false;
        }
    }
    /* ceil(k / g) = -floor(-k / g) */
    Big neg_k, q;
    if (!big_neg(k, &neg_k) || !big_div_euclid_pos(&neg_k, &g, &q) || !big_neg(&q, k)) {
        return false;
    }
    return true;
}

static bool lin_form(const TheoryCtx *ctx, uint32_t t, Big c, Big *k, LinVec *out) {
    LinVec stack = {0};
    lin_push(&stack, c, t);
    bool ok = false;
    for (uint32_t step = 0; step < LIN_MAX; step++) {
        if (stack.len == 0) {
            ok = true;
            break;
        }
        LinTerm e = stack.data[--stack.len];
        const Term *x = get_term(ctx, e.atom);
        if (!x) {
            break;
        }
        if (x->op == T_INT) {
            Big p;
            if (!big_mul(&e.c, &x->val, &p) || !big_add(k, &p, k)) {
                break;
            }
        } else if (x->op == T_ADD) {
            lin_push(&stack, e.c, x->a);
            lin_push(&stack, e.c, x->b);
        } else if (x->op == T_SUB) {
            Big nc;
            if (!big_neg(&e.c, &nc)) {
                break;
            }
            lin_push(&stack, e.c, x->a);
            lin_push(&stack, nc, x->b);
        } else if (x->op == T_NEG) {
            Big nc;
            if (!big_neg(&e.c, &nc)) {
                break;
            }
            lin_push(&stack, nc, x->a);
        } else if (x->op == T_MUL) {
            const Term *ta = get_term(ctx, x->a);
            const Term *tb = get_term(ctx, x->b);
            if (!ta || !tb) {
                break;
            }
            if (ta->op == T_INT) {
                Big nc;
                if (!big_mul(&e.c, &ta->val, &nc)) {
                    break;
                }
                lin_push(&stack, nc, x->b);
            } else if (tb->op == T_INT) {
                Big nc;
                if (!big_mul(&e.c, &tb->val, &nc)) {
                    break;
                }
                lin_push(&stack, nc, x->a);
            } else {
                lin_push(out, e.c, e.atom);
            }
        } else {
            lin_push(out, e.c, e.atom);
        }
    }
    lin_free(&stack);
    return ok;
}

static bool prod_base(uint32_t kind) {
    return kind == RW_IN || kind == RW_LO || kind == RW_HI ||
           kind == RW_EQ_LE || kind == RW_EQ_GE ||
           kind == RW_SPLIT_LO || kind == RW_SPLIT_HI;
}

static bool product_row(const TheoryCtx *ctx,
                        const LinVec *a,
                        Big ka,
                        const LinVec *b,
                        Big kb,
                        uint32_t ms,
                        uint32_t mn,
                        LinVec *out,
                        Big *k) {
    out->len = 0;
    for (size_t i = 0; i < a->len; i++) {
        for (size_t j = 0; j < b->len; j++) {
            uint32_t x = a->data[i].atom;
            uint32_t y = b->data[j].atom;
            uint32_t p = NONE_U32;
            for (uint32_t q = ms; q < ms + mn; q++) {
                const Term *m = get_term(ctx, ctx->monos[q]);
                if (m && m->op == T_MUL &&
                    ((m->a == x && m->b == y) || (m->a == y && m->b == x))) {
                    p = ctx->monos[q];
                    break;
                }
            }
            if (p == NONE_U32) {
                return false;
            }
            Big v, nv;
            if (!big_mul(&a->data[i].c, &b->data[j].c, &v) || !big_neg(&v, &nv)) {
                return false;
            }
            lin_push(out, nv, p);
        }
    }
    for (size_t i = 0; i < a->len; i++) {
        Big v, nv;
        if (!big_mul(&a->data[i].c, &kb, &v) || !big_neg(&v, &nv)) {
            return false;
        }
        lin_push(out, nv, a->data[i].atom);
    }
    for (size_t j = 0; j < b->len; j++) {
        Big v, nv;
        if (!big_mul(&b->data[j].c, &ka, &v) || !big_neg(&v, &nv)) {
            return false;
        }
        lin_push(out, nv, b->data[j].atom);
    }
    Big v;
    if (!big_mul(&ka, &kb, &v) || !big_neg(&v, k)) {
        return false;
    }
    return sum_up(out);
}

static bool fixed_val(const TheoryCtx *ctx, uint32_t y, size_t depth, Big *out) {
    Big lo = big_zero(), hi = big_zero();
    bool hl = compute_low(ctx, y, &lo);
    bool hh = compute_high(ctx, y, &hi);
    Big one = big_one();
    for (size_t j = 0; j < depth; j++) {
        uint64_t m = ctx->path[j];
        const TreeNode *nd = &ctx->nodes[m >> 1];
        if (nd->atom != y) {
            continue;
        }
        if ((m & 1u) == 0) {
            if (!hh || big_cmp(&nd->v, &hi) < 0) {
                hi = nd->v;
                hh = true;
            }
            continue;
        }
        Big v1;
        if (!big_add(&nd->v, &one, &v1)) {
            return false;
        }
        if (!hl || big_cmp(&lo, &v1) < 0) {
            lo = v1;
            hl = true;
        }
    }
    if (hl && hh && big_eq(&lo, &hi)) {
        *out = lo;
        return true;
    }
    return false;
}

static bool cuts_to(TheoryCtx *ctx, uint32_t c);

static bool row_of(TheoryCtx *ctx,
                   const Tree *t,
                   RowRef r,
                   size_t depth,
                   LinVec *out,
                   Big *k) {
    out->len = 0;
    if (r.kind == RW_IN) {
        if (r.i >= ctx->nrows) {
            return false;
        }
        const Row *x = &ctx->rows[r.i];
        for (size_t j = 0; j < x->terms.len; j++) {
            lin_push(out, x->terms.data[j].c, x->terms.data[j].atom);
        }
        *k = x->k;
        return true;
    }
    if (r.kind == RW_LO || r.kind == RW_HI) {
        if (!term_is_int(ctx, r.i)) {
            return false;
        }
        Big b;
        if (r.kind == RW_LO) {
            if (!compute_low(ctx, r.i, &b)) {
                return false;
            }
            lin_push(out, big_i64(-1), r.i);
            *k = b;
            return true;
        } else {
            if (!compute_high(ctx, r.i, &b)) {
                return false;
            }
            lin_push(out, big_one(), r.i);
            return big_neg(&b, k);
        }
    }
    if (r.kind == RW_PROD) {
        if (r.i >= ctx->nprods) {
            return false;
        }
        const Prod *x = &ctx->prods[r.i];
        if (!prod_base(x->a.kind) || !prod_base(x->b.kind) ||
            (uint64_t)x->ms + x->mn > ctx->nmonos) {
            return false;
        }
        LinVec ra = {0}, rb = {0};
        Big ka = big_zero(), kb = big_zero();
        bool ok = row_of(ctx, t, x->a, depth, &ra, &ka) &&
                  row_of(ctx, t, x->b, depth, &rb, &kb) &&
                  product_row(ctx, &ra, ka, &rb, kb, x->ms, x->mn, out, k);
        lin_free(&ra);
        lin_free(&rb);
        return ok;
    }
    if (r.kind == RW_CUT) {
        if (r.i >= ctx->ncuts || ctx->cuts[r.i].upto > t->upto || !cuts_to(ctx, r.i)) {
            return false;
        }
        const Row *x = &ctx->cut_rows[r.i];
        for (size_t j = 0; j < x->terms.len; j++) {
            lin_push(out, x->terms.data[j].c, x->terms.data[j].atom);
        }
        *k = x->k;
        return true;
    }
    if (r.kind == RW_SPLIT_LO || r.kind == RW_SPLIT_HI) {
        uint64_t want = ((uint64_t)r.i << 1) | (uint64_t)(r.kind == RW_SPLIT_HI);
        bool on = false;
        for (size_t j = 0; j < depth; j++) {
            if (ctx->path[j] == want) {
                on = true;
                break;
            }
        }
        if (!on) {
            return false;
        }
        const TreeNode *nd = &ctx->nodes[r.i];
        if (r.kind == RW_SPLIT_LO) {
            lin_push(out, big_one(), nd->atom);
            return big_neg(&nd->v, k);
        }
        lin_push(out, big_i64(-1), nd->atom);
        Big one = big_one();
        return big_add(&nd->v, &one, k);
    }
    if (r.kind == RW_FIX_LE || r.kind == RW_FIX_GE) {
        uint32_t p = r.i >> 1;
        const Term *x = get_term(ctx, p);
        if (!x || !term_is_int(ctx, p) || x->op != T_MUL) {
            return false;
        }
        uint32_t y = (r.i & 1u) ? x->b : x->a;
        uint32_t o = (r.i & 1u) ? x->a : x->b;
        if (!term_is_int(ctx, y) || !term_is_int(ctx, o)) {
            return false;
        }
        Big c;
        if (!fixed_val(ctx, y, depth, &c)) {
            return false;
        }
        bool le = (r.kind == RW_FIX_LE);
        Big cp = le ? big_one() : big_i64(-1);
        Big co;
        if (le) {
            if (!big_neg(&c, &co)) return false;
        } else {
            co = c;
        }
        *k = big_zero();
        return lin_form(ctx, p, cp, k, out) &&
               lin_form(ctx, o, co, k, out) &&
               sum_up(out);
    }
    uint32_t a = NONE_U32, b = NONE_U32;
    int64_t off = 0;
    if (r.kind == RW_EQ_LE || r.kind == RW_EQ_GE) {
        if (r.i >= t->upto || r.i >= ctx->nfacts) {
            return false;
        }
        const Fact *f = &ctx->facts[r.i];
        a = (r.kind == RW_EQ_LE) ? f->a : f->b;
        b = (r.kind == RW_EQ_LE) ? f->b : f->a;
        off = 0;
    } else if (r.kind == RW_HYP && t->ha != NONE_U32) {
        a = t->ha;
        b = t->hb;
        off = 1;
    } else {
        return false;
    }
    if (!term_is_int(ctx, a) || !term_is_int(ctx, b)) {
        return false;
    }
    *k = big_i64(off);
    return lin_form(ctx, a, big_one(), k, out) &&
           lin_form(ctx, b, big_i64(-1), k, out) &&
           sum_up(out);
}

static bool cuts_to(TheoryCtx *ctx, uint32_t c) {
    for (uint32_t x = ctx->ncut_built; x <= c; x++) {
        const Cut *cut = &ctx->cuts[x];
        Tree t = {NONE_U32, NONE_U32, NONE_U32, cut->upto};
        bool ok = cut->mn != 0 && (uint64_t)cut->ms + cut->mn <= ctx->nmults;
        LinVec acc = {0};
        Big total = big_zero();
        if (ok) {
            LinVec row = {0};
            for (uint32_t j = cut->ms; j < cut->ms + cut->mn; j++) {
                const Mult *m = &ctx->mults[j];
                Big k = big_zero();
                if (!big_is_pos(&m->m) ||
                    (m->r.kind == RW_CUT && m->r.i >= x) ||
                    !row_of(ctx, &t, m->r, 0, &row, &k) ||
                    !tighten(&row, &k)) {
                    ok = false;
                    break;
                }
                for (size_t q = 0; q < row.len; q++) {
                    Big v;
                    if (!big_mul(&row.data[q].c, &m->m, &v)) {
                        ok = false;
                        break;
                    }
                    lin_push(&acc, v, row.data[q].atom);
                }
                Big kv;
                if (!ok || !big_mul(&k, &m->m, &kv) || !big_add(&total, &kv, &total)) {
                    ok = false;
                    break;
                }
            }
            lin_free(&row);
        }
        ok = ok && tighten(&acc, &total);
        ctx->cut_rows[x].k = total;
        ctx->cut_rows[x].terms = acc;
        ctx->cut_ok[x] = ok;
        ctx->ncut_built = x + 1u;
    }
    return ctx->cut_ok[c];
}

static bool check_leaf(TheoryCtx *ctx, const Tree *t, const TreeNode *nd, size_t depth) {
    if (nd->mn == 0 || (uint64_t)nd->ms + nd->mn > ctx->nmults) {
        return false;
    }
    LinVec acc = {0};
    LinVec row = {0};
    Big total = big_zero();
    bool ok = true;
    for (uint32_t j = nd->ms; j < nd->ms + nd->mn; j++) {
        const Mult *m = &ctx->mults[j];
        if (!big_is_pos(&m->m)) {
            ok = false;
            break;
        }
        Big k = big_zero();
        if (!row_of(ctx, t, m->r, depth, &row, &k) || !tighten(&row, &k)) {
            ok = false;
            break;
        }
        for (size_t q = 0; q < row.len; q++) {
            Big v;
            if (!big_mul(&row.data[q].c, &m->m, &v)) {
                ok = false;
                break;
            }
            lin_push(&acc, v, row.data[q].atom);
        }
        Big kv;
        if (!ok || !big_mul(&k, &m->m, &kv) || !big_add(&total, &kv, &total)) {
            ok = false;
            break;
        }
    }
    if (ok) {
        ok = sum_up(&acc) && acc.len == 0 && big_is_pos(&total);
    }
    lin_free(&row);
    lin_free(&acc);
    return ok;
}

typedef struct {
    uint32_t node;
    uint32_t depth;
    uint64_t mark;
} Visit;

static bool check_tree(TheoryCtx *ctx, uint32_t ti) {
    if (ti >= ctx->ntrees) {
        return false;
    }
    const Tree *t = &ctx->trees[ti];
    if (t->root >= ctx->nnodes) {
        return false;
    }
    const uint64_t NO_MARK = UINT64_MAX;
    size_t todo_cap = ctx->nnodes + 2u;
    Visit *todo = (Visit *)xmalloc(todo_cap * sizeof(Visit));
    size_t todo_len = 0;
    ctx->path_len = 0;
    todo[todo_len++] = (Visit){t->root, 0, NO_MARK};
    bool ok = false;
    for (uint32_t s = 0; s <= ctx->nnodes; s++) {
        if (todo_len == 0) {
            ok = true;
            break;
        }
        Visit e = todo[--todo_len];
        ctx->path_len = e.depth;
        if (e.mark != NO_MARK) {
            if (ctx->path_len == ctx->path_cap) {
                ctx->path_cap = ctx->path_cap ? ctx->path_cap * 2u : 32u;
                ctx->path = (uint64_t *)xrealloc(ctx->path, ctx->path_cap * sizeof(uint64_t));
            }
            ctx->path[ctx->path_len++] = e.mark;
        }
        uint32_t depth = (uint32_t)ctx->path_len;
        const TreeNode *nd = &ctx->nodes[e.node];
        if (nd->kind == N_SPLIT) {
            if (nd->left <= e.node || nd->right <= e.node ||
                nd->left >= ctx->nnodes || nd->right >= ctx->nnodes ||
                !term_is_int(ctx, nd->atom)) {
                break;
            }
            if (todo_len + 2u > todo_cap) {
                todo_cap *= 2u;
                todo = (Visit *)xrealloc(todo, todo_cap * sizeof(Visit));
            }
            todo[todo_len++] = (Visit){nd->right, depth, ((uint64_t)e.node << 1) | 1u};
            todo[todo_len++] = (Visit){nd->left, depth, ((uint64_t)e.node << 1)};
            continue;
        }
        if (nd->kind != N_LEAF || !check_leaf(ctx, t, nd, depth)) {
            break;
        }
    }
    free(todo);
    return ok;
}

static void sel_walk(const TheoryCtx *ctx, uint32_t u0, uint32_t k, uint32_t *hit, uint32_t *base) {
    *hit = NONE_U32;
    *base = NONE_U32;
    const Term *kx = get_term(ctx, k);
    if (!kx) {
        return;
    }
    uint32_t u = u0;
    for (uint32_t s = 0; s < LIN_MAX; s++) {
        const Term *x = get_term(ctx, u);
        if (!x) {
            return;
        }
        if (x->op == T_AGG) {
            uint32_t idx = 0;
            if (kx->op == T_INT && big_to_u32(&kx->val, &idx) && idx < x->nops) {
                *hit = x->ops[idx];
            }
            return;
        }
        if (x->op != T_UPD) {
            *base = u;
            return;
        }
        if (x->nops < 3u) {
            return;
        }
        uint32_t k2 = x->ops[1];
        const Term *k2x = get_term(ctx, k2);
        if (!k2x) {
            return;
        }
        if (k2 == k || (kx->op == T_INT && k2x->op == T_INT && big_eq(&k2x->val, &kx->val))) {
            *hit = x->ops[2];
            return;
        }
        if (kx->op != T_INT || k2x->op != T_INT) {
            return;
        }
        u = x->ops[0];
    }
}

static bool seq_term(const TheoryCtx *ctx, uint32_t tid, uint64_t op) {
    const Term *x = get_term(ctx, tid);
    return x && x->op == T_CALL && big_is_seq_tag(&x->val, op);
}

static bool check_fact(TheoryCtx *ctx, uint32_t i) {
    const Fact *f = &ctx->facts[i];
    const Term *ta = get_term(ctx, f->a);
    const Term *tb = get_term(ctx, f->b);
    if (!ta || !tb) {
        return false;
    }
    if (f->kind == F_IN) {
        return f->p < ctx->neqs_eq &&
               same_pair(ctx->eqs[f->p].a, ctx->eqs[f->p].b, f->a, f->b);
    }
    if (f->kind == F_LIT) {
        if (f->p >= ctx->nlits) {
            return false;
        }
        Lit32 l = ctx->lits[f->p];
        Big pv = big_i64((int64_t)l.pol);
        return l.term == f->a && term_is_bool(ctx, f->a) &&
               tb->op == T_BOOL && big_eq(&tb->val, &pv);
    }
    if (f->kind == F_TRANS) {
        if (f->p >= i || f->q >= i) {
            return false;
        }
        const Fact *x = &ctx->facts[f->p];
        const Fact *y = &ctx->facts[f->q];
        uint32_t s;
        if (x->a == f->a) s = x->b;
        else if (x->b == f->a) s = x->a;
        else return false;
        return same_pair(y->a, y->b, s, f->b);
    }
    if (f->kind == F_CONG) {
        if (!same_op(ta, tb) || (op_pooled(ta->op) && ta->b != tb->b)) {
            return false;
        }
        if (ta->op == T_INT) {
            return f->q == 0;
        }
        if (ta->nops == 0 || ta->nops != tb->nops || f->q != ta->nops) {
            return false;
        }
        if ((uint64_t)f->p + f->q > ctx->ncargs) {
            return false;
        }
        uint32_t n = ta->nops;
        for (uint32_t swap = 0; swap < 2u; swap++) {
            if (swap == 1u && (n != 2u || !op_commutes(ta->op))) {
                return false;
            }
            bool ok = true;
            for (uint32_t j = 0; j < n; j++) {
                uint32_t oa = ta->ops[j];
                uint32_t ob = tb->ops[swap ? (n - 1u - j) : j];
                uint32_t g = ctx->cargs[f->p + j];
                if (g == NONE_U32) {
                    ok = ok && (oa == ob);
                } else {
                    ok = ok && g < i &&
                         same_pair(ctx->facts[g].a, ctx->facts[g].b, oa, ob);
                }
            }
            if (ok) {
                return true;
            }
        }
        return false;
    }
    if (f->kind == F_SEL) {
        if (ta->op != T_SEL) {
            return false;
        }
        const Term *bx = get_term(ctx, ta->a);
        const Term *qx = get_term(ctx, f->q);
        if (!bx || !qx) {
            return false;
        }
        Big one = big_one(), b1;
        uint32_t base = ta->a;
        if (bx->op == T_DOWN && qx->op == T_AGG &&
            big_add(&bx->val, &one, &b1) && big_eq(&qx->val, &b1)) {
            base = bx->a;
        }
        bool joined = (f->p == NONE_U32)
                          ? (base == f->q)
                          : (f->p < i && same_pair(ctx->facts[f->p].a, ctx->facts[f->p].b, base, f->q));
        if (!joined) {
            return false;
        }
        uint32_t hit = NONE_U32, wbase = NONE_U32;
        sel_walk(ctx, f->q, ta->b, &hit, &wbase);
        if (hit != NONE_U32) {
            return hit == f->b;
        }
        const Term *kx = get_term(ctx, ta->b);
        if (wbase == NONE_U32 || wbase == f->q || !kx || kx->op != T_INT) {
            return false;
        }
        /* Match `find_sel(wbase, ta->b, ta->w, ta->sg)` directly against `f->b`. */
        if (tb->op != T_SEL || tb->a != wbase || tb->w != ta->w || tb->sg != ta->sg) {
            return false;
        }
        const Term *bkx = get_term(ctx, tb->b);
        return tb->b == ta->b || (bkx && bkx->op == T_INT && big_eq(&bkx->val, &kx->val));
    }
    if (f->kind == F_SEQ) {
        if (!seq_term(ctx, f->a, SEQ_AT) || ta->nops < 2u || !seq_term(ctx, f->q, SEQ_VIEWA)) {
            return false;
        }
        const Term *vq = get_term(ctx, f->q);
        if (!vq || vq->nops < 1u) {
            return false;
        }
        uint32_t s = ta->ops[0];
        bool joined = (f->p == NONE_U32)
                          ? (s == f->q)
                          : (f->p < i && same_pair(ctx->facts[f->p].a, ctx->facts[f->p].b, s, f->q));
        if (!joined) {
            return false;
        }
        uint32_t idx_t = ta->ops[1];
        uint32_t arr_t = vq->ops[0];
        const Term *ax = get_term(ctx, arr_t);
        if (!ax) {
            return false;
        }
        if (ax->op == T_AGG || ax->op == T_UPD) {
            uint32_t hit = NONE_U32, wbase = NONE_U32;
            sel_walk(ctx, arr_t, idx_t, &hit, &wbase);
            return hit != NONE_U32 && hit == f->b;
        }
        if (tb->op != T_SEL || tb->a != arr_t) {
            return false;
        }
        const Term *ix = get_term(ctx, idx_t);
        const Term *kx = get_term(ctx, tb->b);
        return tb->b == idx_t || (ix && kx && ix->op == T_INT && kx->op == T_INT && big_eq(&ix->val, &kx->val));
    }
    if (f->kind == F_ARITH) {
        if (f->p >= ctx->ntrees || f->q >= ctx->ntrees) {
            return false;
        }
        const Tree *t1 = &ctx->trees[f->p];
        const Tree *t2 = &ctx->trees[f->q];
        if (!term_is_int(ctx, f->a) || !term_is_int(ctx, f->b) ||
            t1->ha != f->a || t1->hb != f->b || t2->ha != f->b || t2->hb != f->a) {
            return false;
        }
        return t1->upto <= i && t2->upto <= i &&
               check_tree(ctx, f->p) && check_tree(ctx, f->q);
    }
    return false;
}

static bool parse_section_count(Reader *rd, const char *name, uint32_t *out) {
    if (!read_line(rd)) {
        return false;
    }
    const char *p = rd->line;
    return expect_tok(&p, name) && parse_u32_tok(&p, out) && no_more_toks(&p);
}

static bool check_theory(Reader *rd, uint32_t nt, uint32_t ndumped, const char **err) {
    TheoryCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.nt = nt;
    ctx.terms = (Term *)xcalloc(nt ? nt : 1, sizeof(Term));

    for (uint32_t i = 0; i < ndumped; i++) {
        if (!read_line(rd)) {
            *err = "THEORY unexpected EOF in terms";
            theory_free(&ctx);
            return false;
        }
        const char *p = rd->line;
        uint32_t id = 0, op = 0, w = 0, sg = 0, a = 0, b = 0, hlo = 0, hhi = 0, nops = 0;
        Big val, lo, hi;
        if (!expect_tok(&p, "T") ||
            !parse_u32_tok(&p, &id) ||
            !parse_u32_tok(&p, &op) ||
            !parse_u32_tok(&p, &w) ||
            !parse_u32_tok(&p, &sg) ||
            !parse_u32_tok(&p, &a) ||
            !parse_u32_tok(&p, &b) ||
            !parse_big_tok(&p, &val) ||
            !parse_u32_tok(&p, &hlo) ||
            !parse_big_tok(&p, &lo) ||
            !parse_u32_tok(&p, &hhi) ||
            !parse_big_tok(&p, &hi) ||
            !parse_u32_tok(&p, &nops) ||
            id >= nt) {
            *err = "THEORY malformed T line";
            theory_free(&ctx);
            return false;
        }
        Term *t = &ctx.terms[id];
        t->present = true;
        t->op = op;
        t->w = w;
        t->sg = (sg != 0);
        t->a = a;
        t->b = b;
        t->val = val;
        t->dump_has_lo = (hlo != 0);
        t->dump_lo = lo;
        t->dump_has_hi = (hhi != 0);
        t->dump_hi = hi;
        t->nops = nops;
        t->ops = (uint32_t *)xmalloc((size_t)nops * sizeof(uint32_t));
        for (uint32_t j = 0; j < nops; j++) {
            if (!parse_u32_tok(&p, &t->ops[j])) {
                *err = "THEORY truncated T operands";
                theory_free(&ctx);
                return false;
            }
        }
        if (!no_more_toks(&p)) {
            *err = "THEORY trailing tokens on T line";
            theory_free(&ctx);
            return false;
        }
    }

    /* Cross-check independently computed bounds against dumped bounds for every dumped term. */
    for (uint32_t i = 0; i < nt; i++) {
        const Term *t = &ctx.terms[i];
        if (!t->present) {
            continue;
        }
        Big clo, chi;
        bool has_lo = compute_low(&ctx, i, &clo);
        bool has_hi = compute_high(&ctx, i, &chi);
        if (has_lo != t->dump_has_lo || (has_lo && !big_eq(&clo, &t->dump_lo))) {
            *err = "THEORY independent lower bound disagrees with dumped term";
            theory_free(&ctx);
            return false;
        }
        if (has_hi != t->dump_has_hi || (has_hi && !big_eq(&chi, &t->dump_hi))) {
            *err = "THEORY independent upper bound disagrees with dumped term";
            theory_free(&ctx);
            return false;
        }
    }

    if (!parse_section_count(rd, "ROWS", &ctx.nrows)) {
        *err = "THEORY missing ROWS";
        theory_free(&ctx);
        return false;
    }
    ctx.rows = (Row *)xcalloc(ctx.nrows ? ctx.nrows : 1, sizeof(Row));
    for (uint32_t i = 0; i < ctx.nrows; i++) {
        if (!read_line(rd)) {
            *err = "THEORY EOF in ROWS";
            theory_free(&ctx);
            return false;
        }
        const char *p = rd->line;
        uint32_t len = 0;
        if (!expect_tok(&p, "R") || !parse_big_tok(&p, &ctx.rows[i].k) || !parse_u32_tok(&p, &len)) {
            *err = "THEORY malformed R line";
            theory_free(&ctx);
            return false;
        }
        for (uint32_t j = 0; j < len; j++) {
            char tok[256];
            if (!next_tok(&p, tok, sizeof(tok))) {
                *err = "THEORY truncated R terms";
                theory_free(&ctx);
                return false;
            }
            char *colon = strchr(tok, ':');
            if (!colon) {
                *err = "THEORY missing ':' in R term";
                theory_free(&ctx);
                return false;
            }
            *colon = '\0';
            Big c;
            const char *ap = colon + 1;
            uint32_t atom = 0;
            if (!big_parse(tok, &c) || !parse_u32_tok(&ap, &atom) || *ap != '\0') {
                *err = "THEORY bad coef:atom in R line";
                theory_free(&ctx);
                return false;
            }
            lin_push(&ctx.rows[i].terms, c, atom);
        }
        if (!no_more_toks(&p)) {
            *err = "THEORY trailing tokens on R line";
            theory_free(&ctx);
            return false;
        }
    }

    if (!parse_section_count(rd, "EQS", &ctx.neqs_eq)) {
        *err = "THEORY missing EQS";
        theory_free(&ctx);
        return false;
    }
    ctx.eqs = (Pair32 *)xcalloc(ctx.neqs_eq ? ctx.neqs_eq : 1, sizeof(Pair32));
    for (uint32_t i = 0; i < ctx.neqs_eq; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in EQS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "E") || !parse_u32_tok(&p, &ctx.eqs[i].a) ||
            !parse_u32_tok(&p, &ctx.eqs[i].b) || !no_more_toks(&p)) {
            *err = "THEORY malformed E line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "NEQS", &ctx.nneqs)) {
        *err = "THEORY missing NEQS"; theory_free(&ctx); return false;
    }
    ctx.neqs = (Pair32 *)xcalloc(ctx.nneqs ? ctx.nneqs : 1, sizeof(Pair32));
    for (uint32_t i = 0; i < ctx.nneqs; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in NEQS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "N") || !parse_u32_tok(&p, &ctx.neqs[i].a) ||
            !parse_u32_tok(&p, &ctx.neqs[i].b) || !no_more_toks(&p)) {
            *err = "THEORY malformed N line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "LITS", &ctx.nlits)) {
        *err = "THEORY missing LITS"; theory_free(&ctx); return false;
    }
    ctx.lits = (Lit32 *)xcalloc(ctx.nlits ? ctx.nlits : 1, sizeof(Lit32));
    for (uint32_t i = 0; i < ctx.nlits; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in LITS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "L") || !parse_u32_tok(&p, &ctx.lits[i].term) ||
            !parse_u32_tok(&p, &ctx.lits[i].pol) || !no_more_toks(&p)) {
            *err = "THEORY malformed L line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "FACTS", &ctx.nfacts)) {
        *err = "THEORY missing FACTS"; theory_free(&ctx); return false;
    }
    ctx.facts = (Fact *)xcalloc(ctx.nfacts ? ctx.nfacts : 1, sizeof(Fact));
    for (uint32_t i = 0; i < ctx.nfacts; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in FACTS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "F") ||
            !parse_u32_tok(&p, &ctx.facts[i].kind) ||
            !parse_u32_tok(&p, &ctx.facts[i].a) ||
            !parse_u32_tok(&p, &ctx.facts[i].b) ||
            !parse_u32_tok(&p, &ctx.facts[i].p) ||
            !parse_u32_tok(&p, &ctx.facts[i].q) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed F line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "CARGS", &ctx.ncargs)) {
        *err = "THEORY missing CARGS"; theory_free(&ctx); return false;
    }
    if (ctx.ncargs != 0) {
        if (!read_line(rd)) { *err = "THEORY EOF in CARGS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        ctx.cargs = (uint32_t *)xmalloc((size_t)ctx.ncargs * sizeof(uint32_t));
        if (!expect_tok(&p, "CA")) { *err = "THEORY malformed CA line"; theory_free(&ctx); return false; }
        for (uint32_t i = 0; i < ctx.ncargs; i++) {
            if (!parse_u32_tok(&p, &ctx.cargs[i])) {
                *err = "THEORY truncated CA"; theory_free(&ctx); return false;
            }
        }
        if (!no_more_toks(&p)) { *err = "THEORY trailing CA"; theory_free(&ctx); return false; }
    }

    if (!parse_section_count(rd, "NODES", &ctx.nnodes)) {
        *err = "THEORY missing NODES"; theory_free(&ctx); return false;
    }
    ctx.nodes = (TreeNode *)xcalloc(ctx.nnodes ? ctx.nnodes : 1, sizeof(TreeNode));
    for (uint32_t i = 0; i < ctx.nnodes; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in NODES"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "ND") ||
            !parse_u32_tok(&p, &ctx.nodes[i].kind) ||
            !parse_u32_tok(&p, &ctx.nodes[i].atom) ||
            !parse_big_tok(&p, &ctx.nodes[i].v) ||
            !parse_u32_tok(&p, &ctx.nodes[i].left) ||
            !parse_u32_tok(&p, &ctx.nodes[i].right) ||
            !parse_u32_tok(&p, &ctx.nodes[i].ms) ||
            !parse_u32_tok(&p, &ctx.nodes[i].mn) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed ND line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "MULTS", &ctx.nmults)) {
        *err = "THEORY missing MULTS"; theory_free(&ctx); return false;
    }
    ctx.mults = (Mult *)xcalloc(ctx.nmults ? ctx.nmults : 1, sizeof(Mult));
    for (uint32_t i = 0; i < ctx.nmults; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in MULTS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "M") ||
            !parse_big_tok(&p, &ctx.mults[i].m) ||
            !parse_u32_tok(&p, &ctx.mults[i].r.kind) ||
            !parse_u32_tok(&p, &ctx.mults[i].r.i) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed M line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "TREES", &ctx.ntrees)) {
        *err = "THEORY missing TREES"; theory_free(&ctx); return false;
    }
    ctx.trees = (Tree *)xcalloc(ctx.ntrees ? ctx.ntrees : 1, sizeof(Tree));
    for (uint32_t i = 0; i < ctx.ntrees; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in TREES"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "TR") ||
            !parse_u32_tok(&p, &ctx.trees[i].root) ||
            !parse_u32_tok(&p, &ctx.trees[i].ha) ||
            !parse_u32_tok(&p, &ctx.trees[i].hb) ||
            !parse_u32_tok(&p, &ctx.trees[i].upto) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed TR line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "CUTS", &ctx.ncuts)) {
        *err = "THEORY missing CUTS"; theory_free(&ctx); return false;
    }
    ctx.cuts = (Cut *)xcalloc(ctx.ncuts ? ctx.ncuts : 1, sizeof(Cut));
    ctx.cut_rows = (Row *)xcalloc(ctx.ncuts ? ctx.ncuts : 1, sizeof(Row));
    ctx.cut_ok = (bool *)xcalloc(ctx.ncuts ? ctx.ncuts : 1, sizeof(bool));
    for (uint32_t i = 0; i < ctx.ncuts; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in CUTS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "CU") ||
            !parse_u32_tok(&p, &ctx.cuts[i].ms) ||
            !parse_u32_tok(&p, &ctx.cuts[i].mn) ||
            !parse_u32_tok(&p, &ctx.cuts[i].upto) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed CU line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "PRODS", &ctx.nprods)) {
        *err = "THEORY missing PRODS"; theory_free(&ctx); return false;
    }
    ctx.prods = (Prod *)xcalloc(ctx.nprods ? ctx.nprods : 1, sizeof(Prod));
    for (uint32_t i = 0; i < ctx.nprods; i++) {
        if (!read_line(rd)) { *err = "THEORY EOF in PRODS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        if (!expect_tok(&p, "PR") ||
            !parse_u32_tok(&p, &ctx.prods[i].a.kind) ||
            !parse_u32_tok(&p, &ctx.prods[i].a.i) ||
            !parse_u32_tok(&p, &ctx.prods[i].b.kind) ||
            !parse_u32_tok(&p, &ctx.prods[i].b.i) ||
            !parse_u32_tok(&p, &ctx.prods[i].ms) ||
            !parse_u32_tok(&p, &ctx.prods[i].mn) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed PR line"; theory_free(&ctx); return false;
        }
    }

    if (!parse_section_count(rd, "MONOS", &ctx.nmonos)) {
        *err = "THEORY missing MONOS"; theory_free(&ctx); return false;
    }
    if (ctx.nmonos != 0) {
        if (!read_line(rd)) { *err = "THEORY EOF in MONOS"; theory_free(&ctx); return false; }
        const char *p = rd->line;
        ctx.monos = (uint32_t *)xmalloc((size_t)ctx.nmonos * sizeof(uint32_t));
        if (!expect_tok(&p, "MO")) { *err = "THEORY malformed MO line"; theory_free(&ctx); return false; }
        for (uint32_t i = 0; i < ctx.nmonos; i++) {
            if (!parse_u32_tok(&p, &ctx.monos[i])) {
                *err = "THEORY truncated MO"; theory_free(&ctx); return false;
            }
        }
        if (!no_more_toks(&p)) { *err = "THEORY trailing MO"; theory_free(&ctx); return false; }
    }

    if (!read_line(rd)) {
        *err = "THEORY missing END"; theory_free(&ctx); return false;
    }
    {
        const char *p = rd->line;
        if (!expect_tok(&p, "END") ||
            !parse_u32_tok(&p, &ctx.end_kind) ||
            !parse_u32_tok(&p, &ctx.end_p) ||
            !parse_u32_tok(&p, &ctx.end_q) ||
            !no_more_toks(&p)) {
            *err = "THEORY malformed END line"; theory_free(&ctx); return false;
        }
    }

    /* Verify all facts in order. */
    for (uint32_t i = 0; i < ctx.nfacts; i++) {
        if (!check_fact(&ctx, i)) {
            *err = "THEORY fact verification failed";
            theory_free(&ctx);
            return false;
        }
    }

    /* Verify conflict end. */
    bool ok = false;
    if (ctx.end_kind == X_LA) {
        if (ctx.end_p < ctx.ntrees) {
            const Tree *t = &ctx.trees[ctx.end_p];
            ok = (t->ha == NONE_U32) && (t->upto <= ctx.nfacts) && check_tree(&ctx, ctx.end_p);
        }
        if (!ok) *err = "THEORY X_LA tree check failed";
    } else if (ctx.end_p < ctx.nfacts) {
        const Fact *f = &ctx.facts[ctx.end_p];
        if (ctx.end_kind == X_NEQ) {
            ok = (ctx.end_q < ctx.nneqs) &&
                 same_pair(ctx.neqs[ctx.end_q].a, ctx.neqs[ctx.end_q].b, f->a, f->b);
            if (!ok) *err = "THEORY X_NEQ mismatch";
        } else if (ctx.end_kind == X_LITS) {
            bool ap = false, an = false, bp = false, bn = false;
            for (uint32_t j = 0; j < ctx.nlits; j++) {
                if (ctx.lits[j].term == f->a) {
                    if (ctx.lits[j].pol == 1u) ap = true;
                    if (ctx.lits[j].pol == 0u) an = true;
                }
                if (ctx.lits[j].term == f->b) {
                    if (ctx.lits[j].pol == 1u) bp = true;
                    if (ctx.lits[j].pol == 0u) bn = true;
                }
            }
            ok = (ap && bn) || (an && bp);
            if (!ok) *err = "THEORY X_LITS missing opposite polarities";
        } else if (ctx.end_kind == X_CONST) {
            const Term *x = get_term(&ctx, f->a);
            const Term *y = get_term(&ctx, f->b);
            ok = x && y &&
                 ((x->op == T_INT && y->op == T_INT) || (x->op == T_BOOL && y->op == T_BOOL)) &&
                 !big_eq(&x->val, &y->val);
            if (!ok) *err = "THEORY X_CONST values not distinct constants";
        } else {
            *err = "THEORY unknown end kind";
        }
    } else {
        *err = "THEORY end fact index out of bounds";
    }

    theory_free(&ctx);
    return ok;
}

/* ---- Main driver ----------------------------------------------------------------------------- */

static void usage(void) {
    fprintf(stderr, "usage: recheck [--export-lrat-dir <dir>] [--quiet] <cert-dump-file>\n");
}

int main(int argc, char **argv) {
    const char *path = NULL;
    const char *export_dir = NULL;
    bool quiet = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--export-lrat-dir") == 0 && i + 1 < argc) {
            export_dir = argv[++i];
        } else if (strcmp(argv[i], "--quiet") == 0) {
            quiet = true;
        } else if (argv[i][0] == '-') {
            usage();
            return 2;
        } else {
            path = argv[i];
        }
    }
    if (!path) {
        usage();
        return 2;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        perror(path);
        return 2;
    }

    Reader rd = {fp, NULL, 0, 0, false};
    uint64_t lrat_ok = 0, lrat_inc_ok = 0, theory_ok = 0, failed = 0;

    while (read_line(&rd)) {
        const char *p = rd.line;
        char kind[32];
        if (!next_tok(&p, kind, sizeof(kind))) {
            continue;
        }
        uint64_t start_line = rd.lineno;
        const char *err = "unknown error";
        if (strcmp(kind, "LRAT") == 0) {
            uint32_t nv = 0, m = 0;
            if (!parse_u32_tok(&p, &nv) || !parse_u32_tok(&p, &m) || !no_more_toks(&p)) {
                fprintf(stderr, "FAIL line %" PRIu64 ": malformed LRAT header\n", start_line);
                failed++;
                break;
            }
            if (check_lrat(&rd, nv, m, export_dir, lrat_ok, &err)) {
                lrat_ok++;
            } else {
                fprintf(stderr, "FAIL line %" PRIu64 " (LRAT): %s\n", start_line, err);
                failed++;
            }
        } else if (strcmp(kind, "LRAT_INC") == 0) {
            uint32_t nv = 0, m = 0, want = 0;
            if (!parse_u32_tok(&p, &nv) || !parse_u32_tok(&p, &m) ||
                !parse_u32_tok(&p, &want) || !no_more_toks(&p)) {
                fprintf(stderr, "FAIL line %" PRIu64 ": malformed LRAT_INC header\n", start_line);
                failed++;
                break;
            }
            if (check_lrat_inc(&rd, nv, m, want, &err)) {
                lrat_inc_ok++;
            } else {
                fprintf(stderr, "FAIL line %" PRIu64 " (LRAT_INC): %s\n", start_line, err);
                failed++;
            }
        } else if (strcmp(kind, "THEORY") == 0) {
            uint32_t nt = 0, ndumped = 0;
            if (!parse_u32_tok(&p, &nt) || !parse_u32_tok(&p, &ndumped) || !no_more_toks(&p)) {
                fprintf(stderr, "FAIL line %" PRIu64 ": malformed THEORY header\n", start_line);
                failed++;
                break;
            }
            if (check_theory(&rd, nt, ndumped, &err)) {
                theory_ok++;
            } else {
                fprintf(stderr, "FAIL line %" PRIu64 " (THEORY): %s\n", start_line, err);
                failed++;
            }
        } else {
            fprintf(stderr, "FAIL line %" PRIu64 ": unexpected record kind '%s'\n", start_line, kind);
            failed++;
            break;
        }
    }

    free(rd.line);
    fclose(fp);

    uint64_t total = lrat_ok + lrat_inc_ok + theory_ok;
    if (!quiet || failed != 0) {
        printf("recheck: lrat=%" PRIu64 " lrat_inc=%" PRIu64 " theory=%" PRIu64 " total=%" PRIu64 " failed=%" PRIu64 "\n",
               lrat_ok, lrat_inc_ok, theory_ok, total, failed);
    }
    return (failed == 0 && total > 0) ? 0 : 1;
}
