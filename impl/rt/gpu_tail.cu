// The tail: the lanes.
#ifdef __cplusplus
extern "C" {
#endif
int bb_gpu_init(void);
const char* bb_gpu_name(void);
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res);
void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res);
#ifdef __cplusplus
}
#endif

// --gpu sim: the tasks one after another on this core, by the device's code
void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res) {
  for (uint32_t i = 0; i < n; i++) res[i] = BB_OUT(bb_dispatch(fid[i], args + (size_t)i * BB_MAXA));
}

#ifdef __CUDACC__
// one task a lane
__global__ void bb_kernel(uint32_t n, const uint32_t* fid, const V* args, V* res) {
  uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) res[i] = BB_OUT(bb_dispatch(fid[i], args + (size_t)i * BB_MAXA));
}
static int bb_ready = -1;
static char bb_name[256] = "none";
static uint32_t* bb_dfid = 0; static V* bb_dargs = 0; static V* bb_dres = 0; static uint32_t bb_dcap = 0;
// is there a device: 1, and it is started; 0, none
int bb_gpu_init(void) {
  if (bb_ready >= 0) return bb_ready;
  int n = 0;
  if (cudaGetDeviceCount(&n) != cudaSuccess || n < 1) { bb_ready = 0; return 0; }
  if (cudaSetDevice(0) != cudaSuccess || cudaFree(0) != cudaSuccess) { bb_ready = 0; return 0; }
  cudaDeviceProp p;
  if (cudaGetDeviceProperties(&p, 0) == cudaSuccess) { strncpy(bb_name, p.name, sizeof bb_name - 1); bb_name[sizeof bb_name - 1] = 0; }
  { const char* s = getenv("BENDBIS_GPU_STACK"); size_t st = s ? (size_t)strtoull(s, 0, 10) : (size_t)BB_STACK; cudaDeviceSetLimit(cudaLimitStackSize, st); }
  bb_ready = 1;
  return 1;
}
const char* bb_gpu_name(void) { return bb_name; }
// n tasks, one a lane; 0 when all are answered
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res) {
  if (!bb_gpu_init()) return 1;
  if (n > bb_dcap) {
    if (bb_dcap) { cudaFree(bb_dfid); cudaFree(bb_dargs); cudaFree(bb_dres); }
    bb_dcap = n < 16384 ? 16384 : n;
    if (cudaMalloc((void**)&bb_dfid, (size_t)bb_dcap * sizeof(uint32_t)) != cudaSuccess) { bb_dcap = 0; return 2; }
    if (cudaMalloc((void**)&bb_dargs, (size_t)bb_dcap * BB_MAXA * sizeof(V)) != cudaSuccess) { bb_dcap = 0; return 2; }
    if (cudaMalloc((void**)&bb_dres, (size_t)bb_dcap * sizeof(V)) != cudaSuccess) { bb_dcap = 0; return 2; }
  }
  if (cudaMemcpy(bb_dfid, fid, (size_t)n * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess) return 3;
  if (cudaMemcpy(bb_dargs, args, (size_t)n * BB_MAXA * sizeof(V), cudaMemcpyHostToDevice) != cudaSuccess) return 3;
  bb_kernel<<<(n + 255) / 256, 256>>>(n, bb_dfid, bb_dargs, bb_dres);
  if (cudaGetLastError() != cudaSuccess) return 4;
  if (cudaDeviceSynchronize() != cudaSuccess) return 5;
  if (cudaMemcpy(res, bb_dres, (size_t)n * sizeof(V), cudaMemcpyDeviceToHost) != cudaSuccess) return 6;
  return 0;
}
#else
// built with no CUDA compiler: there is no device in this binary
int bb_gpu_init(void) { return 0; }
const char* bb_gpu_name(void) { return "none"; }
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res) { (void)n; (void)fid; (void)args; (void)res; return 1; }
#endif
