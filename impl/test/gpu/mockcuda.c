// mockcuda.c: a stand-in for the driver's library (libcuda.so.1), for a
// machine with no card. It has the calls bendbis's runtime makes
// (rt/runtime.c) and keeps the driver's rules that the runtime could
// break here: a call needs the context current on its own thread, the
// file loaded must be a fat binary whole, the kernel asked for must be
// named in it, a launch must have a lane for every task, and nothing
// may be read or written past what was allocated. The "device's memory"
// is malloc's. A launch runs the tasks by the binary's own bb_gpu_sim
// (the device's code built for this machine), on the device's copies
// of the arguments and arrays: so the binary must export it (-rdynamic).
// No number it gives is a GPU's.
//   MOCK_FAIL=<call>: that call fails (cuInit: with 100, no device);
//   MOCK_AFTER=<k>: once it has been made k times
//   MOCK_LOG=1: each call is said on stderr
//   MOCK_SLOW=<ms>: cuInit takes that long (the card's start, begun when
//     the program starts, is then not over at its first `!`)
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
typedef unsigned long long CUptr;
static int ctx0;
static __thread void* cur = 0;
static unsigned char* img = 0; static size_t imgn = 0;
static struct { void* p; size_t n; } blk[4096]; static int nblk = 0;
static int made = 0;
static int fails(const char* c) {
  const char* f = getenv("MOCK_FAIL"); const char* a = getenv("MOCK_AFTER");
  if (getenv("MOCK_LOG")) fprintf(stderr, "mock: %s\n", c);
  return f && !strcmp(f, c) && made++ >= (a ? atoi(a) : 0);
}
#define NEED_CTX if (cur != &ctx0) return 201
// the block an address is in, with n bytes from it: else 0
static int within(CUptr a, size_t n) {
  for (int i = 0; i < nblk; i++) if (blk[i].p && (uintptr_t)a >= (uintptr_t)blk[i].p && (uintptr_t)a + n <= (uintptr_t)blk[i].p + blk[i].n) return 1;
  return 0;
}
int cuInit(unsigned f) { const char* s = getenv("MOCK_SLOW"); if (s) usleep((unsigned)atoi(s) * 1000); if (fails("cuInit")) return 100; return f ? 1 : 0; }
int cuDeviceGet(int* d, int ord) { if (fails("cuDeviceGet")) return 101; if (ord) return 101; *d = 0; return 0; }
int cuDeviceGetName(char* s, int n, int d) { if (fails("cuDeviceGetName") || d) return 101; snprintf(s, (size_t)n, "mock (no card: the tasks are run here, by the device's code built for this machine)"); return 0; }
int cuDevicePrimaryCtxRetain(void** c, int d) { if (fails("cuDevicePrimaryCtxRetain")) return 2; if (d) return 101; *c = &ctx0; return 0; }
int cuCtxSetCurrent(void* c) { if (fails("cuCtxSetCurrent")) return 201; if (c != &ctx0) return 201; cur = c; return 0; }
int cuCtxSetLimit(int l, size_t v) { if (fails("cuCtxSetLimit")) return 1; NEED_CTX; return l == 0 && v >= 1024 ? 0 : 1; }
int cuCtxSynchronize(void) { if (fails("cuCtxSynchronize")) return 700; NEED_CTX; return 0; }
// a fat binary: 0xBA55ED50, a version, its header's size, the size of the rest
int cuModuleLoadData(void** m, const void* image) {
  if (fails("cuModuleLoadData")) return 209;
  NEED_CTX;
  const uint32_t* w = (const uint32_t*)image;
  if (w[0] != 0xBA55ED50u) return 200;
  size_t hs = ((const uint16_t*)image)[3], n = hs + (size_t)*(const uint64_t*)(w + 2);
  free(img); img = (unsigned char*)malloc(n); memcpy(img, image, n); imgn = n;
  *m = img;
  return 0;
}
int cuModuleGetFunction(void** f, void* m, const char* name) {
  if (fails("cuModuleGetFunction")) return 500;
  NEED_CTX;
  if (m != img || !memmem(img, imgn, name, strlen(name) + 1)) return 500;   // (the name, to its end: it is a symbol of each family's code)
  *f = img;
  return 0;
}
int cuMemAlloc_v2(CUptr* p, size_t n) {
  if (fails("cuMemAlloc")) return 2;
  NEED_CTX;
  if (!n || nblk >= 4096) return 1;
  void* q = malloc(n); if (!q) return 2;
  memset(q, 0xA5, n);           // what was not written there is not zero
  blk[nblk].p = q; blk[nblk].n = n; nblk++;
  *p = (CUptr)(uintptr_t)q;
  return 0;
}
int cuMemFree_v2(CUptr p) {
  NEED_CTX;
  for (int i = 0; i < nblk; i++) if (blk[i].p == (void*)(uintptr_t)p) { free(blk[i].p); blk[i].p = 0; return 0; }
  return 1;
}
int cuMemcpyHtoD_v2(CUptr d, const void* s, size_t n) { if (fails("cuMemcpyHtoD")) return 999; NEED_CTX; if (!within(d, n)) return 1; memcpy((void*)(uintptr_t)d, s, n); return 0; }
int cuMemcpyDtoD_v2(CUptr d, CUptr s, size_t n) { if (fails("cuMemcpyDtoD")) return 999; NEED_CTX; if (!within(d, n) || !within(s, n)) return 1; memmove((void*)(uintptr_t)d, (void*)(uintptr_t)s, n); return 0; }
int cuMemcpyDtoH_v2(void* d, CUptr s, size_t n) { if (fails("cuMemcpyDtoH")) return 999; NEED_CTX; if (!within(s, n)) return 1; memcpy(d, (void*)(uintptr_t)s, n); return 0; }
// the kernel's arguments as the runtime gives them: n, the tasks' three numbers each (def, where its arguments start, where its answer does),
// their arguments, their answers (addresses on the device), the arrays' cells (16 addresses)
int cuLaunchKernel(void* f, unsigned gx, unsigned gy, unsigned gz, unsigned bx, unsigned by, unsigned bz, unsigned shared, void* stream, void** kp, void** extra) {
  if (fails("cuLaunchKernel")) return 719;
  NEED_CTX;
  if (f != img || gy != 1 || gz != 1 || by != 1 || bz != 1 || shared || stream || extra || bx < 1 || bx > 1024) return 1;
  uint32_t n = *(uint32_t*)kp[0];
  if ((uint64_t)gx * bx < n) return 1;
  CUptr fid = *(CUptr*)kp[1], args = *(CUptr*)kp[2], res = *(CUptr*)kp[3];
  CUptr* bk = (CUptr*)kp[4];
  if (!within(fid, (size_t)n * 12)) return 1;
  // each task's words start in what was allocated, and no task's before the one's before it
  for (uint32_t i = 0; i < n; i++) {
    const uint32_t* h = (const uint32_t*)(uintptr_t)fid + 3 * (size_t)i;
    if (!within(args, (size_t)h[1] * 8) || !within(res, (size_t)h[2] * 8 + 8)) return 700;
    if (i && (h[1] < h[-2] || h[2] < h[-1])) return 1;
  }
  for (int i = 0; i < 16; i++) if (bk[i] && !within(bk[i], 4)) return 1;
  void (*sim)(uint32_t, const uint32_t*, const uint64_t*, uint64_t*, void* const*) =
    (void (*)(uint32_t, const uint32_t*, const uint64_t*, uint64_t*, void* const*))dlsym(RTLD_DEFAULT, "bb_gpu_sim");
  if (!sim) { fprintf(stderr, "mock: the binary does not export bb_gpu_sim\n"); return 500; }
  void* b[16]; for (int i = 0; i < 16; i++) b[i] = (void*)(uintptr_t)bk[i];
  sim(n, (const uint32_t*)(uintptr_t)fid, (const uint64_t*)(uintptr_t)args, (uint64_t*)(uintptr_t)res, b);
  return 0;
}
int cuGetErrorName(int e, const char** s) {
  *s = e == 1 ? "CUDA_ERROR_INVALID_VALUE" : e == 2 ? "CUDA_ERROR_OUT_OF_MEMORY" : e == 100 ? "CUDA_ERROR_NO_DEVICE" : e == 101 ? "CUDA_ERROR_INVALID_DEVICE" : e == 200 ? "CUDA_ERROR_INVALID_IMAGE"
    : e == 201 ? "CUDA_ERROR_INVALID_CONTEXT" : e == 209 ? "CUDA_ERROR_NO_BINARY_FOR_GPU" : e == 500 ? "CUDA_ERROR_NOT_FOUND" : e == 700 ? "CUDA_ERROR_ILLEGAL_ADDRESS" : e == 719 ? "CUDA_ERROR_LAUNCH_FAILED" : "CUDA_ERROR_UNKNOWN";
  return 0;
}
