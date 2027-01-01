// Head-to-head compression benchmark (C baseline): liblz4 (block, HC -9, frame) and system zlib (DEFLATE/zlib/gzip).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <zlib.h>
#ifdef HAS_LZ4
#include <lz4.h>
#include <lz4hc.h>
#include <lz4frame.h>
#endif
#ifdef HAS_ZSTD
#include <zstd.h>
#endif

static inline uint64_t rotl64(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static uint64_t c_xxh64(uint64_t seed, const uint8_t *p, size_t len) {
    const uint64_t P1 = 11400714785074694791ULL;
    const uint64_t P2 = 14029467366897019727ULL;
    const uint64_t P3 = 1609587929392839161ULL;
    const uint64_t P4 = 9650029242287828579ULL;
    const uint64_t P5 = 2870177450012600261ULL;
    const uint8_t *end = p + len;
    uint64_t h;
    if (len >= 32) {
        const uint8_t *lim = end - 32;
        uint64_t v1 = seed + P1 + P2, v2 = seed + P2, v3 = seed, v4 = seed - P1;
        do {
            v1 = rotl64(v1 + rd64(p) * P2, 31) * P1; p += 8;
            v2 = rotl64(v2 + rd64(p) * P2, 31) * P1; p += 8;
            v3 = rotl64(v3 + rd64(p) * P2, 31) * P1; p += 8;
            v4 = rotl64(v4 + rd64(p) * P2, 31) * P1; p += 8;
        } while (p <= lim);
        h = rotl64(v1, 1) + rotl64(v2, 7) + rotl64(v3, 12) + rotl64(v4, 18);
        h = (h ^ (rotl64(v1 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v2 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v3 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v4 * P2, 31) * P1)) * P1 + P4;
    } else {
        h = seed + P5;
    }
    h += (uint64_t)len;
    while (p + 8 <= end) { h ^= rotl64(rd64(p) * P2, 31) * P1; h = rotl64(h, 27) * P1 + P4; p += 8; }
    if (p + 4 <= end) { h ^= (uint64_t)rd32(p) * P1; h = rotl64(h, 23) * P2 + P3; p += 4; }
    while (p < end) { h ^= (uint64_t)(*p++) * P5; h = rotl64(h, 11) * P1; }
    h ^= h >> 33; h *= P2; h ^= h >> 29; h *= P3; h ^= h >> 32;
    return h;
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint64_t fnv64(const uint8_t *p, size_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= p[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

static uint8_t *read_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) exit(1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(1);
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static void report(const char *lang, const char *algo, size_t raw_len, size_t comp_len, double *times, int iters, uint64_t cksum) {
    qsort(times, (size_t)iters, sizeof(double), cmp_double);
    double med_ns = times[iters / 2];
    double min_ns = times[0];
    double med_mbs = ((double)raw_len / (1024.0 * 1024.0)) / (med_ns * 1e-9);
    double peak_mbs = ((double)raw_len / (1024.0 * 1024.0)) / (min_ns * 1e-9);
    double ratio = comp_len ? ((double)raw_len / (double)comp_len) : 0.0;
    printf("%-12s %-28s %8.1f MB/s  (peak %8.1f)  ratio %6.3fx  ck=%016llx\n",
           lang, algo, med_mbs, peak_mbs, ratio, (unsigned long long)cksum);
}

static size_t zlib_deflate_raw(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int level, int wbits) {
    z_stream s;
    memset(&s, 0, sizeof(s));
    if (deflateInit2(&s, level, Z_DEFLATED, wbits, 8, Z_DEFAULT_STRATEGY) != Z_OK) exit(2);
    s.next_in = (Bytef *)src;
    s.avail_in = (uInt)n;
    s.next_out = dst;
    s.avail_out = (uInt)cap;
    int rc = deflate(&s, Z_FINISH);
    size_t out = s.total_out;
    deflateEnd(&s);
    if (rc != Z_STREAM_END) exit(3);
    return out;
}

static size_t zlib_inflate_raw(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int wbits) {
    z_stream s;
    memset(&s, 0, sizeof(s));
    if (inflateInit2(&s, wbits) != Z_OK) exit(4);
    s.next_in = (Bytef *)src;
    s.avail_in = (uInt)n;
    s.next_out = dst;
    s.avail_out = (uInt)cap;
    int rc = inflate(&s, Z_FINISH);
    size_t out = s.total_out;
    inflateEnd(&s);
    if (rc != Z_STREAM_END) exit(5);
    return out;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    size_t n = 0;
    uint8_t *raw = read_file(argv[1], &n);
    uint64_t want_ck = fnv64(raw, n);
    int iters = argc >= 3 ? atoi(argv[2]) : 15;
    int slow_iters = iters > 5 ? 5 : iters;
    double *times = (double *)malloc((size_t)iters * sizeof(double));
    size_t cap = n + n / 8 + 65536;
    uint8_t *comp = (uint8_t *)malloc(cap);
    uint8_t *dec = (uint8_t *)malloc(n + 64);

    // Checksums
    volatile uint32_t sink = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        uint32_t c = (uint32_t)crc32(0, raw, (uInt)n);
        double t1 = now_ns();
        sink ^= c;
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-zlib", "crc32", n, n, times, iters, (uint64_t)sink);

    sink = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        uint32_t a = (uint32_t)adler32(1, raw, (uInt)n);
        double t1 = now_ns();
        sink ^= a;
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-zlib", "adler32", n, n, times, iters, (uint64_t)sink);

    volatile uint64_t sink64 = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        uint64_t x = c_xxh64(0, raw, n);
        double t1 = now_ns();
        sink64 ^= x;
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-ref", "xxh64", n, n, times, iters, sink64);

#ifdef HAS_LZ4
    int lz4_sz = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        lz4_sz = LZ4_compress_default((const char *)raw, (char *)comp, (int)n, (int)cap);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    int dsz = LZ4_decompress_safe((const char *)comp, (char *)dec, lz4_sz, (int)n);
    if (dsz != (int)n || fnv64(dec, n) != want_ck) { fprintf(stderr, "C lz4 mismatch\n"); return 1; }
    report("C-lz4", "lz4-block-fast comp", n, (size_t)lz4_sz, times, iters, want_ck);

    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        dsz = LZ4_decompress_safe((const char *)comp, (char *)dec, lz4_sz, (int)n);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-lz4", "lz4-block-fast decomp", n, (size_t)lz4_sz, times, iters, fnv64(dec, (size_t)dsz));

    int hc9_sz = 0;
    for (int i = -1; i < slow_iters; i++) {
        double t0 = now_ns();
        hc9_sz = LZ4_compress_HC((const char *)raw, (char *)comp, (int)n, (int)cap, 9);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    dsz = LZ4_decompress_safe((const char *)comp, (char *)dec, hc9_sz, (int)n);
    report("C-lz4", "lz4-block-hc9 comp", n, (size_t)hc9_sz, times, slow_iters, fnv64(dec, (size_t)dsz));

    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        dsz = LZ4_decompress_safe((const char *)comp, (char *)dec, hc9_sz, (int)n);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-lz4", "lz4-block-hc9 decomp", n, (size_t)hc9_sz, times, iters, fnv64(dec, (size_t)dsz));

    size_t fcap = LZ4F_compressFrameBound(n, NULL);
    uint8_t *fbuf = (uint8_t *)malloc(fcap);
    size_t fsz = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        fsz = LZ4F_compressFrame(fbuf, fcap, raw, n, NULL);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-lz4", "lz4-frame comp", n, fsz, times, iters, want_ck);
    free(fbuf);
#endif

    // zlib DEFLATE L1, L6, L9
    int levels[3] = {1, 6, 9};
    const char *names[3] = {"deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp"};
    size_t d6_sz = 0;
    uint8_t *d6_buf = (uint8_t *)malloc(cap);
    for (int li = 0; li < 3; li++) {
        int cnt = levels[li] >= 6 ? slow_iters : iters;
        size_t csz = 0;
        for (int i = -1; i < cnt; i++) {
            double t0 = now_ns();
            csz = zlib_deflate_raw(raw, n, comp, cap, levels[li], -15);
            double t1 = now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        size_t osz = zlib_inflate_raw(comp, csz, dec, n, -15);
        report("C-zlib", names[li], n, csz, times, cnt, fnv64(dec, osz));
        if (levels[li] == 6) {
            d6_sz = csz;
            memcpy(d6_buf, comp, csz);
        }
    }
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        size_t osz = zlib_inflate_raw(d6_buf, d6_sz, dec, n, -15);
        double t1 = now_ns();
        if (osz != n) exit(6);
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-zlib", "deflate-L6 inflate", n, d6_sz, times, iters, fnv64(dec, n));

    // gzip L6
    size_t gz_sz = 0;
    for (int i = -1; i < slow_iters; i++) {
        double t0 = now_ns();
        gz_sz = zlib_deflate_raw(raw, n, comp, cap, 6, 15 + 16);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    size_t gz_out = zlib_inflate_raw(comp, gz_sz, dec, n, 15 + 16);
    report("C-zlib", "gzip-L6 comp", n, gz_sz, times, slow_iters, fnv64(dec, gz_out));

    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        size_t osz = zlib_inflate_raw(comp, gz_sz, dec, n, 15 + 16);
        double t1 = now_ns();
        if (osz != n) exit(7);
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-zlib", "gzip-L6 decomp", n, gz_sz, times, iters, fnv64(dec, n));

    // zlib L6
    size_t zl_sz = 0;
    for (int i = -1; i < slow_iters; i++) {
        double t0 = now_ns();
        zl_sz = zlib_deflate_raw(raw, n, comp, cap, 6, 15);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    size_t zl_out = zlib_inflate_raw(comp, zl_sz, dec, n, 15);
    report("C-zlib", "zlib-L6 comp", n, zl_sz, times, slow_iters, fnv64(dec, zl_out));

    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        size_t osz = zlib_inflate_raw(comp, zl_sz, dec, n, 15);
        double t1 = now_ns();
        if (osz != n) exit(8);
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-zlib", "zlib-L6 decomp", n, zl_sz, times, iters, fnv64(dec, n));

#ifdef HAS_ZSTD
    {
        ZSTD_CCtx *cctx = ZSTD_createCCtx();
        ZSTD_DCtx *dctx = ZSTD_createDCtx();
        size_t zcap = ZSTD_compressBound(n);
        uint8_t *zbuf = (uint8_t *)malloc(zcap);
        int zlevels[5] = {1, 3, 6, 9, 19};
        const char *zcnames[5] = {
            "zstd-L1 comp", "zstd-L3 comp", "zstd-L6 comp", "zstd-L9 comp", "zstd-L19 comp"
        };
        const char *zdnames[5] = {
            "zstd-L1 decomp", "zstd-L3 decomp", "zstd-L6 decomp", "zstd-L9 decomp", "zstd-L19 decomp"
        };
        for (int li = 0; li < 5; li++) {
            int lv = zlevels[li];
            int cnt = (lv >= 19) ? 1 : (lv >= 6 ? slow_iters : iters);
            int warm = (lv >= 19) ? 0 : (lv >= 6 ? 1 : 2);
            size_t zsz = 0;
            for (int i = -warm; i < cnt; i++) {
                double t0 = now_ns();
                zsz = ZSTD_compressCCtx(cctx, zbuf, zcap, raw, n, lv);
                double t1 = now_ns();
                if (ZSTD_isError(zsz)) { fprintf(stderr, "C zstd comp err\n"); exit(9); }
                if (i >= 0) times[i] = t1 - t0;
            }
            size_t dsz = ZSTD_decompressDCtx(dctx, dec, n, zbuf, zsz);
            if (ZSTD_isError(dsz) || dsz != n || fnv64(dec, n) != want_ck) {
                fprintf(stderr, "C zstd mismatch\n"); exit(10);
            }
            report("C-zstd", zcnames[li], n, zsz, times, cnt, want_ck);

            for (int i = -2; i < iters; i++) {
                double t0 = now_ns();
                dsz = ZSTD_decompressDCtx(dctx, dec, n, zbuf, zsz);
                double t1 = now_ns();
                if (ZSTD_isError(dsz) || dsz != n) exit(11);
                if (i >= 0) times[i] = t1 - t0;
            }
            report("C-zstd", zdnames[li], n, zsz, times, iters, fnv64(dec, n));
        }

        // Parallel Zstd (8 workers) L1 & L3
        int plevels[2] = {1, 3};
        const char *pnames[2] = {"zstd-parallel-L1 comp", "zstd-parallel-L3 comp"};
        for (int pi = 0; pi < 2; pi++) {
            ZSTD_CCtx_reset(cctx, ZSTD_reset_session_and_parameters);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_compressionLevel, plevels[pi]);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_nbWorkers, 8);
            size_t zsz = 0;
            for (int i = -2; i < iters; i++) {
                double t0 = now_ns();
                zsz = ZSTD_compress2(cctx, zbuf, zcap, raw, n);
                double t1 = now_ns();
                if (ZSTD_isError(zsz)) exit(12);
                if (i >= 0) times[i] = t1 - t0;
            }
            size_t dsz = ZSTD_decompressDCtx(dctx, dec, n, zbuf, zsz);
            if (ZSTD_isError(dsz) || dsz != n || fnv64(dec, n) != want_ck) exit(13);
            report("C-zstd", pnames[pi], n, zsz, times, iters, want_ck);
        }
        free(zbuf);
        ZSTD_freeCCtx(cctx);
        ZSTD_freeDCtx(dctx);
    }
#endif

    free(d6_buf); free(dec); free(comp); free(times); free(raw);
    return 0;
}
