// bendbis, the GPU lane: the device's file of a program (OUT.gpu.cu).
// What the compiler emits: this head, the defs a `!` call may run (d<k>,
// each a function of words), their table (bb_dispatch), and the tail:
// the kernel that runs one task on each lane, and what the host calls.
// nvcc builds it for the device (CUDA); any C compiler builds it for the
// CPU, with no device in it: then --gpu sim runs the same d<k> here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __CUDACC__
#include <cuda_runtime.h>
#define BB_DEV __host__ __device__ static
#else
#define BB_DEV static
#endif
#ifndef BB_STACK
#define BB_STACK 16384          // bytes of stack a lane has for its calls (BENDBIS_GPU_STACK changes it)
#endif
// On the device a value is its number as it is, in 63 bits: nothing there
// is a pointer, so nothing is marked. BB_IN and BB_OUT turn the host's
// word (the number in its upper 63 bits, the lowest set) into it and back.
typedef uint64_t V;
#define BB_M63 0x7FFFFFFFFFFFFFFFull
#define BB_IN(v) ((v) >> 1)
#define BB_OUT(x) ((((V)(x)) << 1) | 1)
#define IMM(x) (((V)(x)) & BB_M63)
#define NUM(v) (v)
#define U(v) ((uint32_t)(v))
#define SUCC(a) ((a) + 1)
#define PRED(a) ((a) - 1)
#define NAT_ADD(a, b) IMM((a) + (b))
#define NAT_DBL(a) IMM((a) << 1)
#define U32_XOR(a, b) ((a) ^ (b))
BB_DEV V nat_sub(V a, V b) { return a > b ? a - b : 0; }
BB_DEV V nat_div(V a, V b) { return b == 0 ? 0 : a / b; }
BB_DEV V nat_mod(V a, V b) { return b == 0 ? a : a % b; }
BB_DEV V cmp3(V a, V b) { return a < b ? 0 : a == b ? 1 : 2; }
BB_DEV V u32_div(V a, V b) { return U(b) == 0 ? 0 : (V)(U(a) / U(b)); }
BB_DEV V u32_mod(V a, V b) { return U(b) == 0 ? a : (V)(U(a) % U(b)); }
BB_DEV V u32_shln(V a, V n) { return n >= 32 ? 0 : (V)(uint32_t)(U(a) << n); }
BB_DEV V u32_shrn(V a, V n) { return n >= 32 ? 0 : (V)(U(a) >> n); }
