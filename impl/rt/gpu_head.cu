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
// On the device a value is a number as it is, of its C type: a U32 a
// uint32_t, a Nat a uint64_t of 63 bits, a constructor with no live field
// its number (the number lane, as on the CPU: rt/runtime.c). Nothing there
// is a pointer. A task's arguments come as the host's words and its
// answer goes back as one: IMM, IMMU, NUM and U are the host's.
typedef uint64_t V;
#define IMM(x) ((((V)(x)) << 1) | 1)
#define NUM(v) ((v) >> 1)
#define IMMU(x) ((((V)(uint32_t)(x)) << 32) | 1)
#define U(v) ((uint32_t)((v) >> 32))
#define N_M63 0x7FFFFFFFFFFFFFFFull
#define N_SUCC(a) (((uint64_t)(a) + 1) & N_M63)
#define N_PRED(a) ((uint64_t)(a) - 1)
#ifdef __cplusplus
#define LET auto
#else
#define LET __auto_type
#endif
#define BB_NEVER return 0
