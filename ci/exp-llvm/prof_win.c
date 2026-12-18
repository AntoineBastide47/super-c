#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <psapi.h>
#include <tlhelp32.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_SAMPLES (1 << 19)
static uint64_t g_samples[MAX_SAMPLES];
static uint32_t g_nsamples = 0;
static uint32_t g_total = 0;

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: prof_win <out.txt> <cmdline...>\n");
        return 1;
    }
    const char *out_path = argv[1];
    char cmdline[32768];
    cmdline[0] = 0;
    for (int i = 2; i < argc; i++) {
        if (i > 2) strcat(cmdline, " ");
        int need_q = (strchr(argv[i], ' ') != NULL || argv[i][0] == 0);
        if (need_q) strcat(cmdline, "\"");
        strcat(cmdline, argv[i]);
        if (need_q) strcat(cmdline, "\"");
    }
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    ZeroMemory(&si, sizeof(si));
    si.cb = sizeof(si);
    ZeroMemory(&pi, sizeof(pi));
    if (!CreateProcessA(NULL, cmdline, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) {
        fprintf(stderr, "CreateProcess failed: %lu\n", GetLastError());
        return 1;
    }
    uintptr_t base = 0, size = 0;
    while (WaitForSingleObject(pi.hProcess, 1) == WAIT_TIMEOUT) {
        if (base == 0) {
            HMODULE hm = NULL;
            DWORD cb = 0;
            if (EnumProcessModules(pi.hProcess, &hm, sizeof(hm), &cb) && cb >= sizeof(hm)) {
                MODULEINFO mi;
                if (GetModuleInformation(pi.hProcess, hm, &mi, sizeof(mi))) {
                    base = (uintptr_t)mi.lpBaseOfDll;
                    size = (uintptr_t)mi.SizeOfImage;
                }
            }
        }
        if (base == 0) continue;
        HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
        if (snap == INVALID_HANDLE_VALUE) continue;
        THREADENTRY32 te;
        te.dwSize = sizeof(te);
        if (Thread32First(snap, &te)) {
            do {
                if (te.th32OwnerProcessID != pi.dwProcessId) continue;
                HANDLE th = OpenThread(THREAD_SUSPEND_RESUME | THREAD_GET_CONTEXT, FALSE, te.th32ThreadID);
                if (!th) continue;
                if (SuspendThread(th) != (DWORD)-1) {
                    CONTEXT ctx;
                    ZeroMemory(&ctx, sizeof(ctx));
                    ctx.ContextFlags = CONTEXT_CONTROL;
                    if (GetThreadContext(th, &ctx)) {
                        g_total++;
                        uintptr_t pc = (uintptr_t)ctx.Rip;
                        if (pc >= base && pc < base + size && g_nsamples < MAX_SAMPLES) {
                            g_samples[g_nsamples++] = (uint64_t)(pc - base);
                        }
                    }
                    ResumeThread(th);
                }
                CloseHandle(th);
            } while (Thread32Next(snap, &te));
        }
        CloseHandle(snap);
    }
    DWORD ec = 0;
    GetExitCodeProcess(pi.hProcess, &ec);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    FILE *f = fopen(out_path, "w");
    if (f) {
        fprintf(f, "TOTAL %u %u\n", g_total, g_nsamples);
        for (uint32_t i = 0; i < g_nsamples; i++) {
            fprintf(f, "%llx\n", (unsigned long long)g_samples[i]);
        }
        fclose(f);
    }
    return (int)ec;
}
