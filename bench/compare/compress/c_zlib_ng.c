// Isolated TU for zlib-ng so <zlib-ng.h> does not collide with system <zlib.h> typedefs.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib-ng.h>

static double zng_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint64_t zng_fnv64(const uint8_t *p, size_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= p[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int zng_cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static void zng_report(const char *algo, size_t raw_len, size_t comp_len, double *times, int iters, uint64_t cksum) {
    qsort(times, (size_t)iters, sizeof(double), zng_cmp_double);
    double med_ns = times[iters / 2];
    double min_ns = times[0];
    double med_mbs = ((double)raw_len / (1024.0 * 1024.0)) / (med_ns * 1e-9);
    double peak_mbs = ((double)raw_len / (1024.0 * 1024.0)) / (min_ns * 1e-9);
    double ratio = comp_len ? ((double)raw_len / (double)comp_len) : 0.0;
    printf("ROW\tC-zlib-ng\t%s\t%.3f\t%.3f\t%.4f\t%016llx\n",
           algo, med_mbs, peak_mbs, ratio, (unsigned long long)cksum);
}

static size_t zng_deflate_reuse(zng_stream *s, const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
    if (zng_deflateReset(s) != Z_OK) exit(22);
    s->next_in = src;
    s->avail_in = (uint32_t)n;
    s->next_out = dst;
    s->avail_out = (uint32_t)cap;
    int rc = zng_deflate(s, Z_FINISH);
    if (rc != Z_STREAM_END) exit(23);
    return (size_t)s->total_out;
}

static size_t zng_inflate_reuse(zng_stream *s, const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
    if (zng_inflateReset(s) != Z_OK) exit(24);
    s->next_in = src;
    s->avail_in = (uint32_t)n;
    s->next_out = dst;
    s->avail_out = (uint32_t)cap;
    int rc = zng_inflate(s, Z_FINISH);
    if (rc != Z_STREAM_END) exit(25);
    return (size_t)s->total_out;
}

void run_zlib_ng_bench(const uint8_t *raw, size_t n, int iters, int slow_iters, double *times, uint8_t *comp, size_t cap, uint8_t *dec) {
    volatile uint32_t sink = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = zng_now_ns();
        uint32_t c = zng_crc32_z(0, raw, n);
        double t1 = zng_now_ns();
        sink ^= c;
        if (i >= 0) times[i] = t1 - t0;
    }
    zng_report("crc32", n, n, times, iters, (uint64_t)sink);

    sink = 0;
    for (int i = -2; i < iters; i++) {
        double t0 = zng_now_ns();
        uint32_t a = zng_adler32_z(1, raw, n);
        double t1 = zng_now_ns();
        sink ^= a;
        if (i >= 0) times[i] = t1 - t0;
    }
    zng_report("adler32", n, n, times, iters, (uint64_t)sink);

    int levels[3] = {1, 6, 9};
    const char *names[3] = {"deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp"};
    size_t d6_sz = 0;
    uint8_t *d6_buf = (uint8_t *)malloc(cap);
    zng_stream inf_raw;
    memset(&inf_raw, 0, sizeof(inf_raw));
    if (zng_inflateInit2(&inf_raw, -15) != Z_OK) exit(1);
    for (int li = 0; li < 3; li++) {
        int cnt = levels[li] >= 6 ? slow_iters : iters;
        zng_stream def;
        memset(&def, 0, sizeof(def));
        if (zng_deflateInit2(&def, levels[li], Z_DEFLATED, -15, 8, Z_DEFAULT_STRATEGY) != Z_OK) exit(1);
        size_t csz = 0;
        for (int i = -1; i < cnt; i++) {
            double t0 = zng_now_ns();
            csz = zng_deflate_reuse(&def, raw, n, comp, cap);
            double t1 = zng_now_ns();
            if (i >= 0) times[i] = t1 - t0;
        }
        zng_deflateEnd(&def);
        size_t osz = zng_inflate_reuse(&inf_raw, comp, csz, dec, n);
        zng_report(names[li], n, csz, times, cnt, zng_fnv64(dec, osz));
        if (levels[li] == 6) { d6_sz = csz; memcpy(d6_buf, comp, csz); }
    }
    for (int i = -2; i < iters; i++) {
        double t0 = zng_now_ns();
        size_t osz = zng_inflate_reuse(&inf_raw, d6_buf, d6_sz, dec, n);
        double t1 = zng_now_ns();
        if (osz != n) exit(1);
        if (i >= 0) times[i] = t1 - t0;
    }
    zng_report("deflate-L6 inflate", n, d6_sz, times, iters, zng_fnv64(dec, n));
    zng_inflateEnd(&inf_raw);
    free(d6_buf);

    zng_stream def_gz, inf_gz;
    memset(&def_gz, 0, sizeof(def_gz));
    memset(&inf_gz, 0, sizeof(inf_gz));
    if (zng_deflateInit2(&def_gz, 6, Z_DEFLATED, 15 + 16, 8, Z_DEFAULT_STRATEGY) != Z_OK) exit(1);
    if (zng_inflateInit2(&inf_gz, 15 + 16) != Z_OK) exit(1);
    size_t gz_sz = 0;
    for (int i = -1; i < slow_iters; i++) {
        double t0 = zng_now_ns();
        gz_sz = zng_deflate_reuse(&def_gz, raw, n, comp, cap);
        double t1 = zng_now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    size_t gz_out = zng_inflate_reuse(&inf_gz, comp, gz_sz, dec, n);
    zng_report("gzip-L6 comp", n, gz_sz, times, slow_iters, zng_fnv64(dec, gz_out));
    for (int i = -2; i < iters; i++) {
        double t0 = zng_now_ns();
        size_t osz = zng_inflate_reuse(&inf_gz, comp, gz_sz, dec, n);
        double t1 = zng_now_ns();
        if (osz != n) exit(1);
        if (i >= 0) times[i] = t1 - t0;
    }
    zng_report("gzip-L6 decomp", n, gz_sz, times, iters, zng_fnv64(dec, n));
    zng_deflateEnd(&def_gz);
    zng_inflateEnd(&inf_gz);

    zng_stream def_zl, inf_zl;
    memset(&def_zl, 0, sizeof(def_zl));
    memset(&inf_zl, 0, sizeof(inf_zl));
    if (zng_deflateInit2(&def_zl, 6, Z_DEFLATED, 15, 8, Z_DEFAULT_STRATEGY) != Z_OK) exit(1);
    if (zng_inflateInit2(&inf_zl, 15) != Z_OK) exit(1);
    size_t zl_sz = 0;
    for (int i = -1; i < slow_iters; i++) {
        double t0 = zng_now_ns();
        zl_sz = zng_deflate_reuse(&def_zl, raw, n, comp, cap);
        double t1 = zng_now_ns();
        if (i >= 0) times[i] = t1 - t0;
    }
    size_t zl_out = zng_inflate_reuse(&inf_zl, comp, zl_sz, dec, n);
    zng_report("zlib-L6 comp", n, zl_sz, times, slow_iters, zng_fnv64(dec, zl_out));
    for (int i = -2; i < iters; i++) {
        double t0 = zng_now_ns();
        size_t osz = zng_inflate_reuse(&inf_zl, comp, zl_sz, dec, n);
        double t1 = zng_now_ns();
        if (osz != n) exit(1);
        if (i >= 0) times[i] = t1 - t0;
    }
    zng_report("zlib-L6 decomp", n, zl_sz, times, iters, zng_fnv64(dec, n));
    zng_deflateEnd(&def_zl);
    zng_inflateEnd(&inf_zl);
}
