#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <ucontext.h>

#include <unistd.h>

#define MAX_SAMPLES (1 << 20)
static uintptr_t g_base = 0;
static uintptr_t g_end = 0;
static int g_raw = 0;
static uintptr_t g_samples[MAX_SAMPLES];
static volatile uint32_t g_nsamples = 0;
static volatile uint32_t g_total = 0;

static int phdr_cb(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size; (void)data;
    if (info->dlpi_name && info->dlpi_name[0] != '\0') return 0;
    g_base = (uintptr_t)info->dlpi_addr;
    uintptr_t hi = 0;
    for (int i = 0; i < info->dlpi_phnum; i++) {
        if (info->dlpi_phdr[i].p_type == PT_LOAD && (info->dlpi_phdr[i].p_flags & PF_X)) {
            uintptr_t e = g_base + info->dlpi_phdr[i].p_vaddr + info->dlpi_phdr[i].p_memsz;
            if (e > hi) hi = e;
        }
    }
    g_end = hi;
    return 1;
}

static void on_prof(int sig, siginfo_t *si, void *uctx) {
    (void)sig; (void)si;
    ucontext_t *uc = (ucontext_t *)uctx;
    uintptr_t pc = 0;
#if defined(__x86_64__)
    pc = (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
#elif defined(__aarch64__)
    pc = (uintptr_t)uc->uc_mcontext.pc;
#endif
    __atomic_fetch_add(&g_total, 1, __ATOMIC_RELAXED);
    if (g_raw) {
        uint32_t idx = __atomic_fetch_add(&g_nsamples, 1, __ATOMIC_RELAXED);
        if (idx < MAX_SAMPLES) {
            g_samples[idx] = pc;
        }
    } else if (pc >= g_base && pc < g_end) {
        uint32_t idx = __atomic_fetch_add(&g_nsamples, 1, __ATOMIC_RELAXED);
        if (idx < MAX_SAMPLES) {
            g_samples[idx] = pc - g_base;
        }
    }
}

__attribute__((constructor))
static void prof_init(void) {
    const char *out = getenv("SC_PROF_OUT");
    if (!out || !out[0]) return;
    g_raw = (getenv("SC_PROF_RAW") != NULL);
    dl_iterate_phdr(phdr_cb, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = on_prof;
    sa.sa_flags = SA_SIGINFO | SA_RESTART;
    sigaction(SIGPROF, &sa, NULL);
    struct itimerval it;
    it.it_interval.tv_sec = 0;
    it.it_interval.tv_usec = 1000;
    it.it_value.tv_sec = 0;
    it.it_value.tv_usec = 1000;
    setitimer(ITIMER_PROF, &it, NULL);
}

__attribute__((destructor))
static void prof_fini(void) {
    const char *out = getenv("SC_PROF_OUT");
    if (!out || !out[0]) return;
    struct itimerval it;
    memset(&it, 0, sizeof(it));
    setitimer(ITIMER_PROF, &it, NULL);
    FILE *f = fopen(out, "w");
    if (!f) return;
    uint32_t n = g_nsamples;
    if (n > MAX_SAMPLES) n = MAX_SAMPLES;
    fprintf(f, "TOTAL %u %u\n", g_total, n);
    if (g_raw) fprintf(f, "PID %d\n", (int)getpid());
    for (uint32_t i = 0; i < n; i++) {
        fprintf(f, "%llx\n", (unsigned long long)g_samples[i]);
    }
    fclose(f);
}
