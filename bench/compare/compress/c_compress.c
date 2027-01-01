// Head-to-head compression benchmark (C baselines):
// liblz4, libzstd, libdeflate, zlib-ng, and system zlib.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include <zlib.h>
#ifdef HAS_ZLIB_NG
extern void run_zlib_ng_bench(const uint8_t *raw, size_t n, int iters, int slow_iters, double *times, uint8_t *comp, size_t cap, uint8_t *dec);
#endif
#ifdef HAS_LIBDEFLATE
#include <libdeflate.h>
#endif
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
    printf("ROW\t%s\t%s\t%.3f\t%.3f\t%.4f\t%016llx\n",
           lang, algo, med_mbs, peak_mbs, ratio, (unsigned long long)cksum);
}

static int want_lane(const char *mem_lane, const char *lang, const char *algo) {
    if (!mem_lane || !*mem_lane) return 1;
    char key[128];
    snprintf(key, sizeof(key), "%s:%s", lang, algo);
    return strcmp(mem_lane, key) == 0;
}

// Reusable z_stream helpers (fair comparison: state allocated once, reset per round)
static size_t zlib_deflate_reuse(z_stream *s, const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
    if (deflateReset(s) != Z_OK) exit(2);
    s->next_in = (Bytef *)src;
    s->avail_in = (uInt)n;
    s->next_out = dst;
    s->avail_out = (uInt)cap;
    int rc = deflate(s, Z_FINISH);
    if (rc != Z_STREAM_END) exit(3);
    return (size_t)s->total_out;
}

static size_t zlib_inflate_reuse(z_stream *s, const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
    if (inflateReset(s) != Z_OK) exit(4);
    s->next_in = (Bytef *)src;
    s->avail_in = (uInt)n;
    s->next_out = dst;
    s->avail_out = (uInt)cap;
    int rc = inflate(s, Z_FINISH);
    if (rc != Z_STREAM_END) exit(5);
    return (size_t)s->total_out;
}

static int run_mem_lane(const char *mem_lane, const uint8_t *raw, size_t n, uint64_t want_ck) {
    size_t cap = n + n / 8 + 65536;
#ifdef HAS_LZ4
    if (strcmp(mem_lane, "C-lz4:lz4-block-fast comp") == 0 ||
        strcmp(mem_lane, "C-lz4:lz4-block-fast decomp") == 0) {
        uint8_t *comp = (uint8_t *)malloc(cap);
        int sz = LZ4_compress_default((const char *)raw, (char *)comp, (int)n, (int)cap);
        if (strcmp(mem_lane, "C-lz4:lz4-block-fast decomp") == 0) {
            uint8_t *dec = (uint8_t *)malloc(n + 64);
            int d = LZ4_decompress_safe((const char *)comp, (char *)dec, sz, (int)n);
            if (d != (int)n || fnv64(dec, n) != want_ck) return 1;
            free(dec);
        }
        free(comp);
        return 0;
    }
    if (strcmp(mem_lane, "C-lz4:lz4-frame comp") == 0 ||
        strcmp(mem_lane, "C-lz4:lz4-frame decomp") == 0) {
        LZ4F_preferences_t prefs = LZ4F_INIT_PREFERENCES;
        prefs.frameInfo.contentChecksumFlag = LZ4F_contentChecksumEnabled;
        size_t fcap = LZ4F_compressFrameBound(n, &prefs);
        uint8_t *fbuf = (uint8_t *)malloc(fcap);
        size_t fsz = LZ4F_compressFrame(fbuf, fcap, raw, n, &prefs);
        if (strcmp(mem_lane, "C-lz4:lz4-frame decomp") == 0) {
            uint8_t *dec = (uint8_t *)malloc(n + 64);
            LZ4F_dctx *dctx = NULL;
            LZ4F_createDecompressionContext(&dctx, LZ4F_VERSION);
            size_t dst_sz = n, src_sz = fsz;
            LZ4F_decompress(dctx, dec, &dst_sz, fbuf, &src_sz, NULL);
            if (dst_sz != n || fnv64(dec, n) != want_ck) return 1;
            LZ4F_freeDecompressionContext(dctx);
            free(dec);
        }
        free(fbuf);
        return 0;
    }
#endif
#ifdef HAS_LIBDEFLATE
    if (strncmp(mem_lane, "C-libdeflate:", 13) == 0) {
        const char *sub = mem_lane + 13;
        int lv = strstr(sub, "L1 ") ? 1 : (strstr(sub, "L9") ? 9 : (strstr(sub, "L12") ? 12 : 6));
        struct libdeflate_compressor *c = libdeflate_alloc_compressor(lv);
        uint8_t *comp = (uint8_t *)malloc(cap);
        size_t csz = 0;
        if (strncmp(sub, "gzip-", 5) == 0) csz = libdeflate_gzip_compress(c, raw, n, comp, cap);
        else if (strncmp(sub, "zlib-", 5) == 0) csz = libdeflate_zlib_compress(c, raw, n, comp, cap);
        else csz = libdeflate_deflate_compress(c, raw, n, comp, cap);
        if (strstr(sub, "decomp") || strstr(sub, "inflate")) {
            struct libdeflate_decompressor *d = libdeflate_alloc_decompressor();
            uint8_t *dec = (uint8_t *)malloc(n + 64);
            size_t actual = 0;
            enum libdeflate_result r;
            if (strncmp(sub, "gzip-", 5) == 0) r = libdeflate_gzip_decompress(d, comp, csz, dec, n, &actual);
            else if (strncmp(sub, "zlib-", 5) == 0) r = libdeflate_zlib_decompress(d, comp, csz, dec, n, &actual);
            else r = libdeflate_deflate_decompress(d, comp, csz, dec, n, &actual);
            if (r != LIBDEFLATE_SUCCESS || actual != n || fnv64(dec, n) != want_ck) return 1;
            libdeflate_free_decompressor(d);
            free(dec);
        }
        libdeflate_free_compressor(c);
        free(comp);
        return 0;
    }
#endif
#ifdef HAS_ZSTD
    if (strncmp(mem_lane, "C-zstd:", 7) == 0) {
        const char *sub = mem_lane + 7;
        ZSTD_CCtx *cctx = ZSTD_createCCtx();
        size_t zcap = ZSTD_compressBound(n);
        uint8_t *zbuf = (uint8_t *)malloc(zcap);
        int lv = strstr(sub, "L1 ") ? 1 : (strstr(sub, "L6") ? 6 : (strstr(sub, "L9") ? 9 : 3));
        size_t zsz = 0;
        if (strstr(sub, "parallel")) {
            long ncores = sysconf(_SC_NPROCESSORS_ONLN);
            if (ncores < 1) ncores = 8;
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_compressionLevel, lv);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_nbWorkers, (int)ncores);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_jobSize, 512 * 1024);
            zsz = ZSTD_compress2(cctx, zbuf, zcap, raw, n);
        } else {
            zsz = ZSTD_compressCCtx(cctx, zbuf, zcap, raw, n, lv);
        }
        if (strstr(sub, "decomp")) {
            ZSTD_DCtx *dctx = ZSTD_createDCtx();
            uint8_t *dec = (uint8_t *)malloc(n + 64);
            size_t dsz = ZSTD_decompressDCtx(dctx, dec, n, zbuf, zsz);
            if (ZSTD_isError(dsz) || dsz != n || fnv64(dec, n) != want_ck) return 1;
            ZSTD_freeDCtx(dctx);
            free(dec);
        }
        ZSTD_freeCCtx(cctx);
        free(zbuf);
        return 0;
    }
#endif
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    size_t n = 0;
    uint8_t *raw = read_file(argv[1], &n);
    uint64_t want_ck = fnv64(raw, n);
    const char *mem_lane = getenv("SC_MEM_LANE");
    if (mem_lane && *mem_lane) {
        int rc = run_mem_lane(mem_lane, raw, n, want_ck);
        free(raw);
        return rc;
    }

    int iters = argc >= 3 ? atoi(argv[2]) : 15;
    int slow_iters = iters > 5 ? 5 : iters;
    double *times = (double *)malloc((size_t)iters * sizeof(double));
    size_t cap = n + n / 8 + 65536;
    uint8_t *comp = (uint8_t *)malloc(cap);
    uint8_t *dec = (uint8_t *)malloc(n + 64);
    (void)want_lane;

    // Checksums: system zlib + C ref xxh64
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

    LZ4F_preferences_t lz4_prefs = LZ4F_INIT_PREFERENCES;
    lz4_prefs.frameInfo.contentChecksumFlag = LZ4F_contentChecksumEnabled;
    size_t fcap = LZ4F_compressFrameBound(n, &lz4_prefs);
    uint8_t *fbuf = (uint8_t *)malloc(fcap);
    size_t fsz = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = now_ns();
        fsz = LZ4F_compressFrame(fbuf, fcap, raw, n, &lz4_prefs);
        double t1 = now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    LZ4F_dctx *lz4_dctx = NULL;
    if (LZ4F_isError(LZ4F_createDecompressionContext(&lz4_dctx, LZ4F_VERSION))) return 1;
    size_t fdst = n, fsrc = fsz;
    if (LZ4F_decompress(lz4_dctx, dec, &fdst, fbuf, &fsrc, NULL) != 0 || fdst != n) return 1;
    report("C-lz4", "lz4-frame comp", n, fsz, times, iters, fnv64(dec, n));

    for (int i = -2; i < iters; i++) {
        fdst = n;
        fsrc = fsz;
        double t0 = now_ns();
        size_t rc = LZ4F_decompress(lz4_dctx, dec, &fdst, fbuf, &fsrc, NULL);
        double t1 = now_ns();
        if (rc != 0 || fdst != n) return 1;
        if (i >= 0) times[i] = t1 - t0;
    }
    report("C-lz4", "lz4-frame decomp", n, fsz, times, iters, fnv64(dec, n));
    LZ4F_freeDecompressionContext(lz4_dctx);
    free(fbuf);
#endif

    // System zlib (reusable z_stream)
    {
        int levels[3] = {1, 6, 9};
        const char *names[3] = {"deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp"};
        size_t d6_sz = 0;
        uint8_t *d6_buf = (uint8_t *)malloc(cap);
        z_stream inf_raw;
        memset(&inf_raw, 0, sizeof(inf_raw));
        if (inflateInit2(&inf_raw, -15) != Z_OK) return 1;
        for (int li = 0; li < 3; li++) {
            int cnt = levels[li] >= 6 ? slow_iters : iters;
            z_stream def;
            memset(&def, 0, sizeof(def));
            if (deflateInit2(&def, levels[li], Z_DEFLATED, -15, 8, Z_DEFAULT_STRATEGY) != Z_OK) return 1;
            size_t csz = 0;
            for (int i = -1; i < cnt; i++) {
                double t0 = now_ns();
                csz = zlib_deflate_reuse(&def, raw, n, comp, cap);
                double t1 = now_ns();
                if (i >= 0) times[i] = t1 - t0;
            }
            deflateEnd(&def);
            size_t osz = zlib_inflate_reuse(&inf_raw, comp, csz, dec, n);
            report("C-zlib", names[li], n, csz, times, cnt, fnv64(dec, osz));
            if (levels[li] == 6) { d6_sz = csz; memcpy(d6_buf, comp, csz); }
        }
        for (int i = -2; i < iters; i++) {
            double t0 = now_ns();
            size_t osz = zlib_inflate_reuse(&inf_raw, d6_buf, d6_sz, dec, n);
            double t1 = now_ns();
            if (osz != n) return 6;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-zlib", "deflate-L6 inflate", n, d6_sz, times, iters, fnv64(dec, n));
        inflateEnd(&inf_raw);
        free(d6_buf);

        // gzip L6
        z_stream def_gz, inf_gz;
        memset(&def_gz, 0, sizeof(def_gz));
        memset(&inf_gz, 0, sizeof(inf_gz));
        if (deflateInit2(&def_gz, 6, Z_DEFLATED, 15 + 16, 8, Z_DEFAULT_STRATEGY) != Z_OK) return 1;
        if (inflateInit2(&inf_gz, 15 + 16) != Z_OK) return 1;
        size_t gz_sz = 0;
        for (int i = -1; i < slow_iters; i++) {
            double t0 = now_ns();
            gz_sz = zlib_deflate_reuse(&def_gz, raw, n, comp, cap);
            double t1 = now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        size_t gz_out = zlib_inflate_reuse(&inf_gz, comp, gz_sz, dec, n);
        report("C-zlib", "gzip-L6 comp", n, gz_sz, times, slow_iters, fnv64(dec, gz_out));
        for (int i = -2; i < iters; i++) {
            double t0 = now_ns();
            size_t osz = zlib_inflate_reuse(&inf_gz, comp, gz_sz, dec, n);
            double t1 = now_ns();
            if (osz != n) return 7;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-zlib", "gzip-L6 decomp", n, gz_sz, times, iters, fnv64(dec, n));
        deflateEnd(&def_gz);
        inflateEnd(&inf_gz);

        // zlib L6
        z_stream def_zl, inf_zl;
        memset(&def_zl, 0, sizeof(def_zl));
        memset(&inf_zl, 0, sizeof(inf_zl));
        if (deflateInit2(&def_zl, 6, Z_DEFLATED, 15, 8, Z_DEFAULT_STRATEGY) != Z_OK) return 1;
        if (inflateInit2(&inf_zl, 15) != Z_OK) return 1;
        size_t zl_sz = 0;
        for (int i = -1; i < slow_iters; i++) {
            double t0 = now_ns();
            zl_sz = zlib_deflate_reuse(&def_zl, raw, n, comp, cap);
            double t1 = now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        size_t zl_out = zlib_inflate_reuse(&inf_zl, comp, zl_sz, dec, n);
        report("C-zlib", "zlib-L6 comp", n, zl_sz, times, slow_iters, fnv64(dec, zl_out));
        for (int i = -2; i < iters; i++) {
            double t0 = now_ns();
            size_t osz = zlib_inflate_reuse(&inf_zl, comp, zl_sz, dec, n);
            double t1 = now_ns();
            if (osz != n) return 8;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-zlib", "zlib-L6 decomp", n, zl_sz, times, iters, fnv64(dec, n));
        deflateEnd(&def_zl);
        inflateEnd(&inf_zl);
    }

#ifdef HAS_ZLIB_NG
    run_zlib_ng_bench(raw, n, iters, slow_iters, times, comp, cap, dec);
#endif

#ifdef HAS_LIBDEFLATE
    {
        sink = 0;
        for (int i = -2; i < iters; i++) {
            double t0 = now_ns();
            uint32_t c = libdeflate_crc32(0, raw, n);
            double t1 = now_ns();
            sink ^= c;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-libdeflate", "crc32", n, n, times, iters, (uint64_t)sink);

        sink = 0;
        for (int i = -2; i < iters; i++) {
            double t0 = now_ns();
            uint32_t a = libdeflate_adler32(1, raw, n);
            double t1 = now_ns();
            sink ^= a;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-libdeflate", "adler32", n, n, times, iters, (uint64_t)sink);

        struct libdeflate_decompressor *ld = libdeflate_alloc_decompressor();
        int levels[4] = {1, 6, 9, 12};
        const char *names[4] = {"deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp", "deflate-L12 comp"};
        size_t d6_sz = 0;
        uint8_t *d6_buf = (uint8_t *)malloc(cap);
        for (int li = 0; li < 4; li++) {
            int lv = levels[li];
            int cnt = lv >= 12 ? 3 : (lv >= 6 ? slow_iters : iters);
            struct libdeflate_compressor *lc = libdeflate_alloc_compressor(lv);
            size_t csz = 0;
            for (int i = -1; i < cnt; i++) {
                double t0 = now_ns();
                csz = libdeflate_deflate_compress(lc, raw, n, comp, cap);
                double t1 = now_ns();
                if (i >= 0) times[i] = t1 - t0;
            }
            libdeflate_free_compressor(lc);
            size_t actual = 0;
            if (libdeflate_deflate_decompress(ld, comp, csz, dec, n, &actual) != LIBDEFLATE_SUCCESS || actual != n) return 1;
            report("C-libdeflate", names[li], n, csz, times, cnt, fnv64(dec, n));
            if (lv == 6) { d6_sz = csz; memcpy(d6_buf, comp, csz); }
        }
        for (int i = -2; i < iters; i++) {
            size_t actual = 0;
            double t0 = now_ns();
            enum libdeflate_result r = libdeflate_deflate_decompress(ld, d6_buf, d6_sz, dec, n, &actual);
            double t1 = now_ns();
            if (r != LIBDEFLATE_SUCCESS || actual != n) return 1;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-libdeflate", "deflate-L6 inflate", n, d6_sz, times, iters, fnv64(dec, n));
        free(d6_buf);

        struct libdeflate_compressor *lc6 = libdeflate_alloc_compressor(6);
        size_t gz_sz = 0;
        for (int i = -1; i < slow_iters; i++) {
            double t0 = now_ns();
            gz_sz = libdeflate_gzip_compress(lc6, raw, n, comp, cap);
            double t1 = now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        size_t actual = 0;
        if (libdeflate_gzip_decompress(ld, comp, gz_sz, dec, n, &actual) != LIBDEFLATE_SUCCESS || actual != n) return 1;
        report("C-libdeflate", "gzip-L6 comp", n, gz_sz, times, slow_iters, fnv64(dec, n));
        for (int i = -2; i < iters; i++) {
            actual = 0;
            double t0 = now_ns();
            enum libdeflate_result r = libdeflate_gzip_decompress(ld, comp, gz_sz, dec, n, &actual);
            double t1 = now_ns();
            if (r != LIBDEFLATE_SUCCESS || actual != n) return 1;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-libdeflate", "gzip-L6 decomp", n, gz_sz, times, iters, fnv64(dec, n));

        size_t zl_sz = 0;
        for (int i = -1; i < slow_iters; i++) {
            double t0 = now_ns();
            zl_sz = libdeflate_zlib_compress(lc6, raw, n, comp, cap);
            double t1 = now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        actual = 0;
        if (libdeflate_zlib_decompress(ld, comp, zl_sz, dec, n, &actual) != LIBDEFLATE_SUCCESS || actual != n) return 1;
        report("C-libdeflate", "zlib-L6 comp", n, zl_sz, times, slow_iters, fnv64(dec, n));
        for (int i = -2; i < iters; i++) {
            actual = 0;
            double t0 = now_ns();
            enum libdeflate_result r = libdeflate_zlib_decompress(ld, comp, zl_sz, dec, n, &actual);
            double t1 = now_ns();
            if (r != LIBDEFLATE_SUCCESS || actual != n) return 1;
            if (i >= 0) times[i] = t1 - t0;
        }
        report("C-libdeflate", "zlib-L6 decomp", n, zl_sz, times, iters, fnv64(dec, n));

        libdeflate_free_compressor(lc6);
        libdeflate_free_decompressor(ld);
    }
#endif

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

        // Parallel Zstd (all online cores, 512 KiB jobSize so 8 MiB splits across workers)
        long ncores = sysconf(_SC_NPROCESSORS_ONLN);
        if (ncores < 1) ncores = 8;
        int plevels[2] = {1, 3};
        const char *pnames[2] = {"zstd-parallel-L1 comp", "zstd-parallel-L3 comp"};
        for (int pi = 0; pi < 2; pi++) {
            ZSTD_CCtx_reset(cctx, ZSTD_reset_session_and_parameters);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_compressionLevel, plevels[pi]);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_nbWorkers, (int)ncores);
            ZSTD_CCtx_setParameter(cctx, ZSTD_c_jobSize, 512 * 1024);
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

    free(dec); free(comp); free(times); free(raw);
    return 0;
}
