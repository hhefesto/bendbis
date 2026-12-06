// bendbis, the GPU lane: the device's file of a program (OUT.gpu.cu).
// What the compiler emits: this head, the records and pairs of the
// program (structs), the defs a `!` call may run (d<k>, each a function
// of numbers), their table (bb_dispatch), and the tail: the kernel that
// runs one task on each lane, and what the host calls.
// nvcc builds it for the device (CUDA); any C compiler with clang's
// overloadable builds it for the CPU, with no device in it: then
// --gpu sim runs the same d<k> here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#ifdef __CUDACC__
#include <cuda_runtime.h>
#define BB_DEV __host__ __device__ static
#else
#define BB_DEV static
#endif
#ifdef __cplusplus
#define OVL
#else
#define OVL __attribute__((overloadable))
#endif
#define BB_FN BB_DEV OVL
#ifndef BB_STACK
#define BB_STACK 16384          // bytes of stack a lane has for its calls (BENDBIS_GPU_STACK changes it)
#endif
#define BB_MAXB 16              // the arrays one `!` may be given
// On the device a value is a number as it is, of its C type: a U32 a
// uint32_t, a Nat a uint64_t of 63 bits, an F32 a float, a constructor
// with no live field its number, a record and a pair a struct of those
// (the number lane, as on the CPU: rt/runtime.c). An array is the
// device's copy of its cells and its token (AF, AU). A task's arguments
// come as the host's words and its answer goes back as words: IMM, IMMU,
// NUM and U are the host's, wput and wget write and read a value's words.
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
#define BB_NEVER __builtin_unreachable()
BB_DEV float FB(uint32_t u) { union { uint32_t u; float f; } p; p.u = u; return p.f; }
BB_DEV uint32_t FBITS(float x) { union { float f; uint32_t u; } p; p.f = x; return p.u; }
BB_DEV uint32_t f_to_u32(float v) { return v >= 0.0f && v < 4294967296.0f ? (uint32_t)v : 0; }
// An array on the device: its cells there, and its token (the host's
// word for the handle: the depth in 5 bits from bit 1, its place among
// the `!`'s arrays in 4 bits from bit 6, a version from bit 10:
// rt/runtime.c). An index is taken modulo the size. Array.fork's two
// handles are the same cells; a join, and an array that is a task's
// answer, are one version on.
typedef struct AF { float* c; uint64_t t; } AF;
typedef struct AU { uint32_t* c; uint64_t t; } AU;
#define A_MASK(a) ((uint32_t)((((uint64_t)1) << (((a).t >> 1) & 31)) - 1))
BB_DEV uint64_t tok_join(uint64_t a, uint64_t b) { uint64_t x = a >> 10, y = b >> 10; return (a & 1023) | (((x > y ? x : y) + 1) << 10); }
BB_FN V* wput(V* w, uint32_t x) { *w = IMMU(x); return w + 1; }
BB_FN V* wput(V* w, uint64_t x) { *w = IMM(x); return w + 1; }
BB_FN V* wput(V* w, float x) { *w = IMMU(FBITS(x)); return w + 1; }
BB_FN V* wput(V* w, AF a) { *w = a.t + ((uint64_t)1 << 10); return w + 1; }
BB_FN V* wput(V* w, AU a) { *w = a.t + ((uint64_t)1 << 10); return w + 1; }
BB_FN const V* wget(const V* w, uint32_t* x, void* const* bk) { *x = U(*w); return w + 1; }
BB_FN const V* wget(const V* w, uint64_t* x, void* const* bk) { *x = NUM(*w); return w + 1; }
BB_FN const V* wget(const V* w, float* x, void* const* bk) { *x = FB(U(*w)); return w + 1; }
BB_FN const V* wget(const V* w, AF* a, void* const* bk) { a->t = *w; a->c = (float*)bk[(*w >> 6) & 15]; return w + 1; }
BB_FN const V* wget(const V* w, AU* a, void* const* bk) { a->t = *w; a->c = (uint32_t*)bk[(*w >> 6) & 15]; return w + 1; }
// the array operations for a kind of cells (mkp: the pair of two values, which the compiler writes for each pair's type)
#define A_DEV(AX, CT, PXC, PXU, PXX) \
  BB_FN PXC aget(AX a, uint32_t i) { return mkp(a, a.c[i & A_MASK(a)]); } \
  BB_FN AX aset(AX a, uint32_t i, CT v) { a.c[i & A_MASK(a)] = v; return a; } \
  BB_FN PXC aswap(AX a, uint32_t i, CT v) { CT* c = &a.c[i & A_MASK(a)]; CT o = *c; *c = v; return mkp(a, o); } \
  BB_FN PXU asize(AX a) { return mkp(a, (uint32_t)(A_MASK(a) + 1)); } \
  BB_FN PXX afork(AX a) { return mkp(a, a); } \
  BB_FN AX ajoin(AX a, AX b) { a.t = tok_join(a.t, b.t); return a; }
