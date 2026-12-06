// The tail: the lanes.
#ifdef __cplusplus
extern "C" {
#endif
int bb_gpu_init(void);
const char* bb_gpu_name(void);
int bb_gpu_up(uint32_t nb, void* const* host, const size_t* bytes);
int bb_gpu_down(uint32_t nb, void* const* host, const size_t* bytes);
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res);
void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res, void* const* bk);
#ifdef __cplusplus
}
#endif

// --gpu sim: the tasks one after another on this core, by the device's
// code, on the host's own cells (bk: each array's)
void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res, void* const* bk) {
  for (uint32_t i = 0; i < n; i++) bb_dispatch(fid[i], args + (size_t)i * BB_MAXA, res + (size_t)i * BB_MAXR, bk);
}

#ifdef __CUDACC__
typedef struct BBlks { void* p[BB_MAXB]; } BBlks;
// one task a lane
__global__ void bb_kernel(uint32_t n, const uint32_t* fid, const V* args, V* res, BBlks bk) {
  uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) bb_dispatch(fid[i], args + (size_t)i * BB_MAXA, res + (size_t)i * BB_MAXR, bk.p);
}
static int bb_ready = -1;
static char bb_name[256] = "none";
static uint32_t* bb_dfid = 0; static V* bb_dargs = 0; static V* bb_dres = 0; static uint32_t bb_dcap = 0;
static BBlks bb_dblk; static size_t bb_dblkcap[BB_MAXB];   // the device's copies of a `!`'s arrays, kept from one `!` to the next
// is there a device: 1, and it is started; 0, none
int bb_gpu_init(void) {
  if (bb_ready >= 0) return bb_ready;
  int n = 0;
  if (cudaGetDeviceCount(&n) != cudaSuccess || n < 1) { bb_ready = 0; return 0; }
  if (cudaSetDevice(0) != cudaSuccess || cudaFree(0) != cudaSuccess) { bb_ready = 0; return 0; }
  cudaDeviceProp p;
  if (cudaGetDeviceProperties(&p, 0) == cudaSuccess) { strncpy(bb_name, p.name, sizeof bb_name - 1); bb_name[sizeof bb_name - 1] = 0; }
  { const char* s = getenv("BENDBIS_GPU_STACK"); size_t st = s ? (size_t)strtoull(s, 0, 10) : (size_t)BB_STACK; cudaDeviceSetLimit(cudaLimitStackSize, st); }
  for (int i = 0; i < BB_MAXB; i++) { bb_dblk.p[i] = 0; bb_dblkcap[i] = 0; }
  bb_ready = 1;
  return 1;
}
const char* bb_gpu_name(void) { return bb_name; }
// a `!`'s arrays to the device: 0 when all are there
int bb_gpu_up(uint32_t nb, void* const* host, const size_t* bytes) {
  if (!bb_gpu_init()) return 1;
  for (uint32_t i = 0; i < nb && i < BB_MAXB; i++) {
    if (bytes[i] > bb_dblkcap[i]) {
      if (bb_dblkcap[i]) { cudaFree(bb_dblk.p[i]); bb_dblk.p[i] = 0; bb_dblkcap[i] = 0; }
      if (cudaMalloc(&bb_dblk.p[i], bytes[i]) != cudaSuccess) return 7;
      bb_dblkcap[i] = bytes[i];
    }
    if (cudaMemcpy(bb_dblk.p[i], host[i], bytes[i], cudaMemcpyHostToDevice) != cudaSuccess) return 8;
  }
  return 0;
}
// and back: 0 when the host has every cell as the device left it
int bb_gpu_down(uint32_t nb, void* const* host, const size_t* bytes) {
  for (uint32_t i = 0; i < nb && i < BB_MAXB; i++)
    if (cudaMemcpy(host[i], bb_dblk.p[i], bytes[i], cudaMemcpyDeviceToHost) != cudaSuccess) return 9;
  return 0;
}
// n tasks, one a lane; 0 when all are answered
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res) {
  if (!bb_gpu_init()) return 1;
  if (n > bb_dcap) {
    if (bb_dcap) { cudaFree(bb_dfid); cudaFree(bb_dargs); cudaFree(bb_dres); }
    bb_dcap = n < 16384 ? 16384 : n;
    if (cudaMalloc((void**)&bb_dfid, (size_t)bb_dcap * sizeof(uint32_t)) != cudaSuccess) { bb_dcap = 0; return 2; }
    if (cudaMalloc((void**)&bb_dargs, (size_t)bb_dcap * BB_MAXA * sizeof(V)) != cudaSuccess) { bb_dcap = 0; return 2; }
    if (cudaMalloc((void**)&bb_dres, (size_t)bb_dcap * BB_MAXR * sizeof(V)) != cudaSuccess) { bb_dcap = 0; return 2; }
  }
  if (cudaMemcpy(bb_dfid, fid, (size_t)n * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess) return 3;
  if (cudaMemcpy(bb_dargs, args, (size_t)n * BB_MAXA * sizeof(V), cudaMemcpyHostToDevice) != cudaSuccess) return 3;
  bb_kernel<<<(n + 255) / 256, 256>>>(n, bb_dfid, bb_dargs, bb_dres, bb_dblk);
  if (cudaGetLastError() != cudaSuccess) return 4;
  if (cudaDeviceSynchronize() != cudaSuccess) return 5;
  if (cudaMemcpy(res, bb_dres, (size_t)n * BB_MAXR * sizeof(V), cudaMemcpyDeviceToHost) != cudaSuccess) return 6;
  return 0;
}
#else
// built with no CUDA compiler: there is no device in this binary
int bb_gpu_init(void) { return 0; }
const char* bb_gpu_name(void) { return "none"; }
int bb_gpu_up(uint32_t nb, void* const* host, const size_t* bytes) { (void)nb; (void)host; (void)bytes; return 1; }
int bb_gpu_down(uint32_t nb, void* const* host, const size_t* bytes) { (void)nb; (void)host; (void)bytes; return 1; }
int bb_gpu_run(uint32_t n, const uint32_t* fid, const V* args, V* res) { (void)n; (void)fid; (void)args; (void)res; return 1; }
#endif
