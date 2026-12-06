// The tail: the lanes. A round's tasks are n; task i has three numbers in
// hd: its def, where its arguments' words start in args, and where its
// answer's words start in res (each task has the words of its def's
// type, no more).
#ifdef __CUDACC__
// For the device (nvcc -fatbin: OUT.gpu.fatbin, the file the binary
// loads by the driver's calls, rt/runtime.c). One task a lane; the
// kernel's name carries the key of this source (BB_KEY), which the
// binary asks for.
#define BB_K2(k) bb_kernel_##k
#define BB_K1(k) BB_K2(k)
typedef struct BBlks { void* p[BB_MAXB]; } BBlks;
extern "C" __global__ void BB_K1(BB_KEY)(uint32_t n, const uint32_t* hd, const V* args, V* res, BBlks bk) {
  uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) bb_dispatch(hd[3 * (size_t)i], args + hd[3 * (size_t)i + 1], res + hd[3 * (size_t)i + 2], bk.p);
}
#else
// For this machine (clang, in the binary). --gpu sim: the tasks one
// after another on this core, by the device's code, on the host's own
// cells (bk: each array's)
void bb_gpu_sim(uint32_t n, const uint32_t* hd, const V* args, V* res, void* const* bk) {
  for (uint32_t i = 0; i < n; i++) bb_dispatch(hd[3 * (size_t)i], args + hd[3 * (size_t)i + 1], res + hd[3 * (size_t)i + 2], bk);
}
#endif
