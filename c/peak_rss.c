#include <lean/lean.h>
#include <stdint.h>

#if defined(_WIN32)
#include <windows.h>
#include <psapi.h>
#elif defined(__APPLE__)
#include <sys/resource.h>
#else
#include <stdio.h>
#endif

/*
 * Peak resident set size of the current process, in KiB.
 * Linux: VmHWM from /proc/self/status.
 * Windows: PeakWorkingSetSize from GetProcessMemoryInfo.
 * macOS: ru_maxrss (bytes) / 1024.
 */
LEAN_EXPORT lean_object* lean_playlist_peak_rss_kib(lean_object* unit) {
  (void)unit;
  uint64_t kib = 0;
#if defined(_WIN32)
  PROCESS_MEMORY_COUNTERS pmc;
  if (GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof pmc)) {
    kib = (uint64_t)pmc.PeakWorkingSetSize / 1024u;
  }
#elif defined(__APPLE__)
  struct rusage ru;
  if (getrusage(RUSAGE_SELF, &ru) == 0) {
    kib = (uint64_t)ru.ru_maxrss / 1024u;
  }
#else
  FILE* f = fopen("/proc/self/status", "r");
  if (f != NULL) {
    char line[256];
    while (fgets(line, sizeof line, f) != NULL) {
      unsigned long long k;
      if (sscanf(line, "VmHWM: %llu kB", &k) == 1) { kib = (uint64_t)k; break; }
    }
    fclose(f);
  }
#endif
  return lean_io_result_mk_ok(lean_box_uint64(kib));
}
