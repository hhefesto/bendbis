// The tail: the lanes.
#ifdef __CUDACC__
// For the device (nvcc -fatbin: OUT.gpu.fatbin, the file the binary
// loads by the driver's calls, rt/runtime.c). One task a lane; the
// kernel's name carries the key of this source (BB_KEY), which the
// binary asks for.
#define BB_K2(k) bb_kernel_##k
#define BB_K1(k) BB_K2(k)
typedef struct BBlks { void* p[BB_MAXB]; } BBlks;
extern "C" __global__ void BB_K1(BB_KEY)(uint32_t n, const uint32_t* fid, const V* args, V* res, BBlks bk) {
  uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) bb_dispatch(fid[i], args + (size_t)i * BB_MAXA, res + (size_t)i * BB_MAXR, bk.p);
}
#else
// For this machine (clang, in the binary). --gpu sim: the tasks one
// after another on this core, by the device's code, on the host's own
// cells (bk: each array's)
void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res, void* const* bk) {
  for (uint32_t i = 0; i < n; i++) bb_dispatch(fid[i], args + (size_t)i * BB_MAXA, res + (size_t)i * BB_MAXR, bk);
}
#endif
