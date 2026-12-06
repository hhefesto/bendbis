// bendbis runtime: what the compiler emits before a program's own code.
//
// A value is one 64-bit word: odd, a number (a Nat, a constructor with no
// live field, anything erased: in its upper 63 bits; a U32, a Char: in its
// upper 32 bits, the lower 32 being 1, so that U32 arithmetic is the
// word's own, with nothing to mask: x*a+c on a U32 is one multiply and
// one add of words, which the C compiler folds along a loop); even,
// a pointer to a node: a header (count, tag, fields) and its fields.
// Nothing is collected: a value has one owner; a match frees the node it
// opens; only a value used twice (+) is counted, atomically when there is
// more than one thread. A parallel let forks: its later calls become
// tasks another core may steal, and are joined after the first.
// OUT --threads N | --cells | --gpu off|sim | --gpu-lanes N | --gpu-stats
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <math.h>

typedef uint64_t V;
typedef struct N { _Atomic uint32_t rc; uint16_t tag; uint16_t n; V f[]; } N;
#define IMM(x) ((((V)(x)) << 1) | 1)
#define NUM(v) ((v) >> 1)
#define ISI(v) ((v) & 1)
#define P(v) ((N*)(v))
#define TAG(v) (ISI(v) ? (uint32_t)NUM(v) : (uint32_t)P(v)->tag)
#define CLO 0xFFFF
// a Nat is its number: its successor, its predecessor, a sum, a double; a U32 xor
#define SUCC(a) ((a) + 2)
#define PRED(a) ((a) - 2)
#define NAT_ADD(a, b) ((a) + (b) - 1)
#define NAT_DBL(a) (((a) << 1) - 1)
#define NAT_MUL(a, b) (((a) >> 1) * ((b) - 1) + 1)
// a U32 is its number in the word's upper half, over a lower half of 1
#define HI32 0xFFFFFFFF00000000ull
#define IMMU(x) ((((V)(uint32_t)(x)) << 32) | 1)
#define U(v) ((uint32_t)((v) >> 32))
#define U32_ADD(a, b) ((a) + (b) - 1)
#define U32_SUB(a, b) ((a) - (b) + 1)
#define U32_MUL(a, b) (__builtin_constant_p(a) ? ((b) - 1) * ((a) >> 32) + 1 : ((a) - 1) * ((b) >> 32) + 1)
#define U32_XOR(a, b) (((a) ^ (b)) | 1)
#define U32_NOT(a) ((a) ^ HI32)
#define U32_SHL(a) ((((a) - 1) << 1) | 1)
#define U32_SHR(a) ((((a) >> 1) & HI32) | 1)
#define U32_INC(a) ((a) + 0x100000000ull)
#define U32_NAT(a) (((a) >> 31) | 1)
#define NAT_U32(a) ((((a) >> 1) << 32) | 1)
// what the compiler knows of a value from its type: it is a number, no pointer
#define NUM_(v) __builtin_assume(((v) & 1) != 0)
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

static int rt_mt = 0;       // more than one thread
static int rt_threads = 1;
static int rt_cells = 0;
static const char* rt_argv0 = 0;   // what the binary was called with
static int rt_stats = 0;    // --gpu-stats: say, to stderr, what the GPU lane did

// The heap: one per thread, free lists by size, a chunk to bump from.
#define MAXN 64
typedef struct Heap { N* fl[MAXN + 1]; char* bump; char* end; uint64_t taken, freed; } Heap;
static __thread Heap H;
static _Atomic uint64_t rt_taken = 0, rt_freed = 0;


static void heap_end(void) { atomic_fetch_add(&rt_taken, H.taken); atomic_fetch_add(&rt_freed, H.freed); }

// Memory for the heap and for the main stack, in huge pages where the
// kernel gives them on request (transparent huge pages, madvise): a
// program that builds much, or recurs deep, then takes a page fault
// every 2 MB and not every 4 KB. Not the 2 MB a thread uses first, of
// its stack and of its heap (small: 1 the first 2 MB, 2 the last, 0
// none): a program of a millisecond touches a few KB of each, and a
// huge page asked for costs it more than all it does (calc_add on two
// cores here, the median of 300 runs: 1.77 ms before, 1.49 now,
// upstream's 1.42; MEASURED.md).
#define HUGE ((size_t)1 << 21)
static char* big_map(size_t len, int small) {
  char* p = (char*)mmap(0, len + HUGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) return 0;
  p = (char*)(((uintptr_t)p + HUGE - 1) & ~(uintptr_t)(HUGE - 1));
#ifdef MADV_HUGEPAGE
  if (!small) madvise(p, len, MADV_HUGEPAGE);
  else if (len > HUGE) madvise(small == 1 ? p + HUGE : p, len - HUGE, MADV_HUGEPAGE);
#endif
  return p;
}

static __attribute__((noinline)) N* heap_more(size_t size) {
  size_t chunk = (size_t)1 << 24;
  if (size > chunk) chunk = (size + HUGE - 1) & ~(HUGE - 1);
  char* p = big_map(chunk, H.end ? 0 : 1);   // (H.end is 0 before a thread's first chunk)
  if (!p) { fprintf(stderr, "bendbis: out of memory\n"); exit(1); }
  H.bump = p + size; H.end = p + chunk;
  return (N*)p;
}

static inline N* node(uint16_t tag, uint16_t n) {
  N* p;
  H.taken += (uint64_t)n + 1;
  if (likely(n <= MAXN) && (p = H.fl[n])) { H.fl[n] = (N*)p->f[0]; }
  else {
    size_t size = 8 * ((size_t)n + 1);
    if (likely(H.bump + size <= H.end)) { p = (N*)H.bump; H.bump += size; } else p = heap_more(size);
  }
  atomic_store_explicit(&p->rc, 1, memory_order_relaxed); p->tag = tag; p->n = n;
  return p;
}

static inline void node_free(N* p) {
  uint16_t n = p->n;
  H.freed += (uint64_t)n + 1;
  if (likely(n <= MAXN)) { p->f[0] = (V)H.fl[n]; H.fl[n] = p; }
}

static inline int uniq(V v) { return atomic_load_explicit(&P(v)->rc, memory_order_relaxed) == 1; }

// k more owners
static inline V dupn(V v, uint32_t k) {
  if (!ISI(v)) {
    if (unlikely(rt_mt)) atomic_fetch_add_explicit(&P(v)->rc, k, memory_order_relaxed);
    else atomic_store_explicit(&P(v)->rc, atomic_load_explicit(&P(v)->rc, memory_order_relaxed) + k, memory_order_relaxed);
  }
  return v;
}
static inline V rdup(V v) { return dupn(v, 1); }

// one owner less: true when it was the last
static inline int rc_dec(N* p) {
  if (unlikely(rt_mt)) return atomic_fetch_sub_explicit(&p->rc, 1, memory_order_acq_rel) == 1;
  uint32_t c = atomic_load_explicit(&p->rc, memory_order_relaxed) - 1;
  atomic_store_explicit(&p->rc, c, memory_order_relaxed);
  return c == 0;
}

static void arr_free(N* p);   // an array's block and handle (Arrays, below)
static void drop_slow(V v);
static inline void drop(V v) { if (!ISI(v)) drop_slow(v); }
static __attribute__((noinline)) void drop_slow(V v) {
  for (;;) {
    N* p = P(v);
    if (!rc_dec(p)) return;
    if (unlikely(p->tag == 0xFFFE)) { arr_free(p); return; }
    uint16_t n = p->n, i = (p->tag == CLO) ? 1 : 0;
    V last = IMM(0);
    if (n > i) { for (; i + 1 < n; i++) drop(p->f[i]); last = p->f[n - 1]; }
    node_free(p);
    if (ISI(last)) return;
    v = last;
  }
}

// a shared node, opened: its fields were taken with dup; let go of it
static inline void unshare(V v) { if (unlikely(rc_dec(P(v)))) { N* p = P(v); atomic_store_explicit(&p->rc, 1, memory_order_relaxed); drop_slow(v); } }

static inline V mk1(uint16_t t, V a) { N* p = node(t, 1); p->f[0] = a; return (V)p; }
static inline V mk2(uint16_t t, V a, V b) { N* p = node(t, 2); p->f[0] = a; p->f[1] = b; return (V)p; }
static inline V mk3(uint16_t t, V a, V b, V c) { N* p = node(t, 3); p->f[0] = a; p->f[1] = b; p->f[2] = c; return (V)p; }

// Closures: f[0] is the code, the rest what it holds.
typedef V (*Fn)(V, V);
static inline V ap(V f, V x) { return ((Fn)P(f)->f[0])(f, x); }

// A def on some of its arguments: f[1] its code (odd, so it is no
// pointer to drop), f[2] how many it takes, then the arguments so far.
static V callv(void* fn, V* a, uint32_t n) {
  switch (n) {
    case 1: return ((V(*)(V))fn)(a[0]);
    case 2: return ((V(*)(V,V))fn)(a[0], a[1]);
    case 3: return ((V(*)(V,V,V))fn)(a[0], a[1], a[2]);
    case 4: return ((V(*)(V,V,V,V))fn)(a[0], a[1], a[2], a[3]);
    case 5: return ((V(*)(V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4]);
    case 6: return ((V(*)(V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5]);
    case 7: return ((V(*)(V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
    case 8: return ((V(*)(V,V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    case 9: return ((V(*)(V,V,V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]);
    case 10: return ((V(*)(V,V,V,V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
    case 11: return ((V(*)(V,V,V,V,V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
    case 12: return ((V(*)(V,V,V,V,V,V,V,V,V,V,V,V))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
    default: fprintf(stderr, "bendbis: a def of %u arguments as a value\n", n); exit(1);
  }
}
static V pap_ap(V c, V x) {
  N* p = P(c);
  uint32_t ar = (uint32_t)NUM(p->f[2]), have = p->n - 3;
  void* fn = (void*)(p->f[1] & ~(V)1);
  if (have + 1 == ar) {
    V a[16];
    if (uniq(c)) { for (uint32_t i = 0; i < have; i++) a[i] = p->f[3 + i]; node_free(p); }
    else { for (uint32_t i = 0; i < have; i++) a[i] = rdup(p->f[3 + i]); unshare(c); }
    a[have] = x;
    return callv(fn, a, ar);
  }
  N* q = node(CLO, p->n + 1);
  q->f[0] = p->f[0]; q->f[1] = p->f[1]; q->f[2] = p->f[2];
  if (uniq(c)) { for (uint32_t i = 0; i < have; i++) q->f[3 + i] = p->f[3 + i]; node_free(p); }
  else { for (uint32_t i = 0; i < have; i++) q->f[3 + i] = rdup(p->f[3 + i]); unshare(c); }
  q->f[3 + have] = x;
  return (V)q;
}
static V pap(void* fn, uint32_t ar, uint32_t have, ...);
#include <stdarg.h>
static V pap(void* fn, uint32_t ar, uint32_t have, ...) {
  N* q = node(CLO, 3 + have);
  q->f[0] = (V)pap_ap; q->f[1] = (V)fn | 1; q->f[2] = IMM(ar);
  va_list ap_; va_start(ap_, have);
  for (uint32_t i = 0; i < have; i++) q->f[3 + i] = va_arg(ap_, V);
  va_end(ap_);
  return (V)q;
}

// The number lane (Gpu.bend): defs of numbers only, as C of numbers: a U32
// is a uint32_t, a Nat a uint64_t of 63 bits, a constructor with no live
// field its number; nothing there is a word, nothing is counted. n<k> is
// def k so; f<k>, the general code's name for it, turns words into
// numbers and back; F<k> is the frame of a forked call of n<k>, r<k> runs it.
#define N_M63 0x7FFFFFFFFFFFFFFFull
#define N_SUCC(a) (((uint64_t)(a) + 1) & N_M63)
#define N_PRED(a) ((uint64_t)(a) - 1)
#define LET __auto_type
#define TYPEOF(e) __typeof__(e)
#define BB_NEVER __builtin_unreachable()


// Numbers
// -------
static inline V nat_sub(V a, V b) { return a > b ? a - b + 1 : IMM(0); }
static inline V nat_div(V a, V b) { return NUM(b) == 0 ? IMM(0) : IMM(NUM(a) / NUM(b)); }
static inline V nat_mod(V a, V b) { return NUM(b) == 0 ? a : IMM(NUM(a) % NUM(b)); }
static inline V cmp3(uint64_t a, uint64_t b) { return IMM(a < b ? 0 : a == b ? 1 : 2); }
static inline V u32_div(V a, V b) { return U(b) == 0 ? IMMU(0) : IMMU(U(a) / U(b)); }
static inline V u32_mod(V a, V b) { return U(b) == 0 ? a : IMMU(U(a) % U(b)); }
static inline V u32_shln(V a, V n) { return NUM(n) >= 32 ? IMMU(0) : (((a - 1) << NUM(n)) | 1); }
static inline V u32_shrn(V a, V n) { return NUM(n) >= 32 ? IMMU(0) : (((a >> NUM(n)) & HI32) | 1); }

// A U32 as Base spells it, a Word of 32 bits (lowest first): only for a
// program that opens one. Bits are False 0, True 1; WNil has no field.
static V u32_word(V a) {
  V w = IMM(0);
  for (int i = 31; i >= 0; i--) w = mk2(0, IMM((U(a) >> i) & 1), w);
  return w;
}
static V word_u32(V w) {
  uint32_t r = 0; int i = 0; V c = w;
  while (!ISI(c) && i < 32) { r |= (uint32_t)(NUM(P(c)->f[0]) & 1) << i; i++; c = P(c)->f[1]; }
  drop(w);
  return IMMU(r);
}

// Text out: a String is SNil (no field) or SCon{head, tail}, a Char its code.
static void io_put(FILE* o, V s) {
  char buf[4096]; size_t n = 0;
  for (V c = s; !ISI(c); c = P(c)->f[1]) {
    uint32_t x = U(P(c)->f[0]);
    if (n + 4 > sizeof buf) { fwrite(buf, 1, n, o); n = 0; }
    if (x < 0x80) buf[n++] = (char)x;
    else if (x < 0x800) { buf[n++] = (char)(0xC0 | (x >> 6)); buf[n++] = (char)(0x80 | (x & 0x3F)); }
    else if (x < 0x10000) { buf[n++] = (char)(0xE0 | (x >> 12)); buf[n++] = (char)(0x80 | ((x >> 6) & 0x3F)); buf[n++] = (char)(0x80 | (x & 0x3F)); }
    else { buf[n++] = (char)(0xF0 | (x >> 18)); buf[n++] = (char)(0x80 | ((x >> 12) & 0x3F)); buf[n++] = (char)(0x80 | ((x >> 6) & 0x3F)); buf[n++] = (char)(0x80 | (x & 0x3F)); }
  }
  buf[n++] = '\n';
  fwrite(buf, 1, n, o);
  drop(s);
}
static inline void io_print(V s) { io_put(stdout, s); }

// F32
// ---
// An F32 is its 32 bits where a U32's are: the word's upper half, over a
// lower half of 1. Its operations are C's on float, each alone (built
// with -ffp-contract=off: no multiply joins an add); the ones libm has
// are the double's, rounded, and F32.show's text and F32.read's reading
// are as upstream's C has them, so a program answers bit for bit what
// upstream's binary answers.
static inline float F(V v) { union { uint32_t u; float f; } p = { U(v) }; return p.f; }
static inline V FV(float x) { union { float f; uint32_t u; } p = { x }; return IMMU(p.u); }
static inline uint32_t f_to_u32(float v) { return v >= 0.0f && v < 4294967296.0f ? (uint32_t)v : 0; }
static inline V f32_to_u32(V a) { return IMMU(f_to_u32(F(a))); }

static int f32_text(char* buf, float v) {
  int n = 0, p = 0;
  if (v != v) return sprintf(buf, "nan");
  for (; p < 9; p += 1) {
    n = snprintf(buf, 40, "%.*e", p, (double)v);
    if (strtof(buf, 0) == v) break;
  }
  char* ep = strchr(buf, 'e');
  if (!ep) return n;
  int ex = atoi(ep + 1);
  if (ex >= 21 || ex <= -7) return (int)(ep - buf) + sprintf(ep, "e%+d", ex);
  if (ex <= p) return snprintf(buf, 40, "%.*f", p - ex, (double)v);
  int s = *buf == '-';
  memmove(buf + s + 1, buf + s + 2, (size_t)p);
  memset(buf + s + 1 + p, '0', (size_t)(ex - p));
  buf[s + 1 + ex] = 0;
  return s + 1 + ex;
}
// a C text of n bytes as a String
static V str_of(const char* s, int n) {
  V r = IMM(0);
  for (int i = n - 1; i >= 0; i--) r = mk2(1, IMMU((uint8_t)s[i]), r);
  return r;
}
static V f32_show(V a) { char buf[48]; int n = f32_text(buf, F(a)); return str_of(buf, n); }
// Some{x} where the whole text is a number as strtof reads one, with no
// x, X or ( in it; else None
static V f32_read(V s) {
  size_t n = 0, cap = 64; char* t = (char*)malloc(cap);
  for (V c = s; !ISI(c); c = P(c)->f[1]) {
    uint32_t x = U(P(c)->f[0]);
    if (n + 2 > cap) { cap *= 2; t = (char*)realloc(t, cap); }
    t[n++] = x < 0x80 ? (char)x : '?';
  }
  t[n] = 0; drop(s);
  char* end; float v = strtof(t, &end);
  V out = n > 0 && (size_t)(end - t) == n && !strpbrk(t, "xX(") ? mk1(1, FV(v)) : IMM(0);
  free(t);
  return out;
}

// Arrays
// ------
// An Array<T> of depth d is a block of 2^d cells behind a counted handle
// (tag ARR; f[0] the depth, f[1] the cells' kind, f[2] the block): Base's
// tree of ALeaf and ANode is its meaning, the block is how it is kept.
// Cells are 32 bits each while every value put in them is a U32's or an
// F32's word (kind 1), else words (kind 0). An index is taken modulo the
// size, as Base's Array.get takes it. Array.fork's two handles are one
// block counted twice: both read and write the same cells, as upstream's
// do (@unsafe: the calculus's own Array.fork copies). A def that opens
// an array itself (a match on ALeaf or ANode) is not compiled for one.
#define ARR 0xFFFE
#define A_D(p) ((p)->f[0])
#define A_K(p) ((p)->f[1])
#define A_32(p) ((uint32_t*)(p)->f[2])
#define A_W(p) ((V*)(p)->f[2])
#define IS32(v) (ISI(v) && (uint32_t)(v) == 1)
static void* arr_mem(size_t bytes) {
  void* m = bytes >= HUGE ? (void*)big_map(bytes, 0) : aligned_alloc(64, (bytes + 63) & ~(size_t)63);
  if (!m) { fprintf(stderr, "bendbis: out of memory\n"); exit(1); }
  return m;
}
static void arr_unmem(void* m, size_t bytes) { if (bytes >= HUGE) munmap(m, bytes); else free(m); }
static V arr_new(V d, V v) {
  uint64_t dep = NUM(d);
  if (dep > 31) { fprintf(stderr, "bendbis: an Array of depth %llu\n", (unsigned long long)dep); exit(1); }
  size_t n = (size_t)1 << dep;
  N* p = node(ARR, 3);
  A_D(p) = dep; A_K(p) = IS32(v) ? 1 : 0;
  if (A_K(p)) {
    uint32_t* c = (uint32_t*)arr_mem(n * 4); uint32_t x = U(v);
    p->f[2] = (V)c;
    if (x == 0 && n * 4 >= HUGE) { /* a fresh map is zero */ } else for (size_t i = 0; i < n; i++) c[i] = x;
  } else {
    V* c = (V*)arr_mem(n * 8);
    p->f[2] = (V)c;
    if (n > 1) dupn(v, (uint32_t)(n - 1));
    for (size_t i = 0; i < n; i++) c[i] = v;
  }
  return (V)p;
}
static void arr_free(N* p) {
  size_t n = (size_t)1 << A_D(p);
  if (A_K(p)) arr_unmem((void*)p->f[2], n * 4);
  else { V* c = A_W(p); for (size_t i = 0; i < n; i++) drop(c[i]); arr_unmem(c, n * 8); }
  node_free(p);
}
// 32-bit cells to words: a value that is no U32's word was put in
static void arr_wide(N* p) {
  size_t n = (size_t)1 << A_D(p);
  uint32_t* o = A_32(p); V* c = (V*)arr_mem(n * 8);
  for (size_t i = 0; i < n; i++) c[i] = IMMU(o[i]);
  arr_unmem(o, n * 4);
  p->f[2] = (V)c; A_K(p) = 0;
}
#define A_IX(p, i) ((size_t)U(i) & (((size_t)1 << A_D(p)) - 1))
static inline V arr_at(N* p, size_t j) { return A_K(p) ? IMMU(A_32(p)[j]) : rdup(A_W(p)[j]); }
static inline V arr_get(V a, V i) { N* p = P(a); return mk2(0, a, arr_at(p, A_IX(p, i))); }
static inline V arr_size(V a) { return mk2(0, a, IMMU((uint32_t)1 << A_D(P(a)))); }
static inline V arr_set(V a, V i, V v) {
  N* p = P(a); size_t j = A_IX(p, i);
  if (A_K(p) && !IS32(v)) arr_wide(p);
  if (A_K(p)) A_32(p)[j] = U(v); else { V o = A_W(p)[j]; A_W(p)[j] = v; drop(o); }
  return a;
}
static inline V arr_swap(V a, V i, V v) {
  N* p = P(a); size_t j = A_IX(p, i); V o;
  if (A_K(p) && !IS32(v)) arr_wide(p);
  if (A_K(p)) { o = IMMU(A_32(p)[j]); A_32(p)[j] = U(v); } else { o = A_W(p)[j]; A_W(p)[j] = v; }
  return mk2(0, a, o);
}
static V arr_clone(V a) {
  N* p = P(a); size_t n = (size_t)1 << A_D(p);
  N* q = node(ARR, 3);
  A_D(q) = A_D(p); A_K(q) = A_K(p);
  if (A_K(p)) { uint32_t* c = (uint32_t*)arr_mem(n * 4); memcpy(c, A_32(p), n * 4); q->f[2] = (V)c; }
  else { V* c = (V*)arr_mem(n * 8); for (size_t i = 0; i < n; i++) c[i] = rdup(A_W(p)[i]); q->f[2] = (V)c; }
  return mk2(0, a, (V)q);
}
// The atomics, on an Array<U32> (fadd: an Array<F32>): the array, and the
// cell's old value.
#define A_ATOM(name, expr) static inline V arr_atomic_##name(V a, V i, V v) { \
  N* p = P(a); uint32_t* c = &A_32(p)[A_IX(p, i)]; uint32_t x = U(v), o = __atomic_load_n(c, __ATOMIC_RELAXED), w; \
  do { w = (expr); } while (!__atomic_compare_exchange_n(c, &o, w, 1, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)); \
  return mk2(0, a, IMMU(o)); }
A_ATOM(add, o + x) A_ATOM(min, o < x ? o : x) A_ATOM(max, o > x ? o : x) A_ATOM(and, o & x) A_ATOM(or, o | x) A_ATOM(xor, o ^ x) A_ATOM(exch, x)
A_ATOM(fadd, U(FV(F(IMMU(o)) + F(IMMU(x)))))
static inline V arr_atomic_cas(V a, V i, V x, V v) {
  N* p = P(a); uint32_t* c = &A_32(p)[A_IX(p, i)]; uint32_t o = U(x);
  __atomic_compare_exchange_n(c, &o, U(v), 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  return mk2(0, a, IMMU(o));
}

// The number lane's F32, arrays and pairs (Gpu.bend). An F32 is a float;
// an Array<F32> or an Array<U32> is its handle (AF, AU: its block is of
// 32-bit cells, as every array of F32s or U32s is); a pair is a struct
// the compiler writes (P<a>_<b>), made by mkp. C picks mkp and the array
// operations by the types of their arguments (clang's overloadable), so
// the compiler writes a call and no type. A handle is not counted here
// but where Array.fork makes a second one and Array.join lets one go.
#define OVL __attribute__((overloadable))
#define BB_FN static inline OVL
typedef struct AF { N* h; } AF;
typedef struct AU { N* h; } AU;
static inline AF af_in(V v) { return (AF){P(v)}; }
static inline V af_out(AF a) { return (V)a.h; }
static inline AU au_in(V v) { return (AU){P(v)}; }
static inline V au_out(AU a) { return (V)a.h; }
static inline float FB(uint32_t u) { union { uint32_t u; float f; } p = { u }; return p.f; }
static inline uint32_t FBITS(float x) { union { float f; uint32_t u; } p = { x }; return p.u; }
#define A_CELLS(a, CT) ((CT*)(a).h->f[2])
#define A_MASK(a) ((((uint32_t)1) << (a).h->f[0]) - 1)
#define A_HELPERS(AX, CT, PXC, PXU, PXX, OUT) \
  static inline OVL PXC aget(AX a, uint32_t i) { return (PXC){a, A_CELLS(a, CT)[i & A_MASK(a)]}; } \
  static inline OVL AX aset(AX a, uint32_t i, CT v) { A_CELLS(a, CT)[i & A_MASK(a)] = v; return a; } \
  static inline OVL PXC aswap(AX a, uint32_t i, CT v) { CT* c = &A_CELLS(a, CT)[i & A_MASK(a)]; CT o = *c; *c = v; return (PXC){a, o}; } \
  static inline OVL PXU asize(AX a) { return (PXU){a, A_MASK(a) + 1}; } \
  static inline OVL PXX afork(AX a) { rdup((V)a.h); return (PXX){a, a}; } \
  static inline OVL AX ajoin(AX a, AX b) { drop((V)b.h); return a; } \
  static inline OVL PXX aclone(AX a) { N* p = P(arr_clone((V)a.h)); AX b = { P(p->f[1]) }; node_free(p); return (PXX){a, b}; } \
  static inline OVL AX anew(uint64_t d, CT v) { return (AX){P(arr_new(IMM(d), OUT(v)))}; }

// Forks
// -----
// A task is on its owner's stack; the owner's deque holds it until the
// owner takes it back (it runs it itself) or a thief takes it.
typedef struct Task { V thunk; V res; _Atomic int state; void (*run)(struct Task*); } Task;   // 0 waiting, 1 taken, 2 done; run: a task of the number lane (its frame holds the call and its answer), else thunk is a closure
static inline void task_run(Task* t) { if (t->run) t->run(t); else t->res = ap(t->thunk, IMM(0)); }
#define DQ 4096
typedef struct Worker { _Atomic int lock; _Atomic int top; int bot; Task* q[DQ]; char pad[64]; } Worker;
static Worker* rt_w;
static __thread int rt_me = 0;
static __thread Worker* rt_self = 0;
// A parallel let asks this first: true, and its calls run one after the
// other, as plain calls (nothing is made, nothing is locked). It is true
// on one thread, and where this thread's deque already holds RT_KEEP
// tasks nobody has taken: the others have work to take, the oldest (the
// largest) first, so one more task would only cost. A deque a thief has
// emptied makes the next parallel let fork again.
#define RT_KEEP 4
static _Atomic int rt_done = 0;   // the program has ended: no more threads are made for it
static inline int rt_seq(void) {
  if (!rt_mt) return 1;
  Worker* w = rt_self;
  return w->bot - atomic_load_explicit(&w->top, memory_order_relaxed) >= RT_KEEP;
}
static _Atomic int rt_stop = 0;

static inline void wlock(Worker* w) { int z = 0; while (!atomic_compare_exchange_weak_explicit(&w->lock, &z, 1, memory_order_acquire, memory_order_relaxed)) { z = 0; __builtin_ia32_pause(); } }
static inline void wunlock(Worker* w) { atomic_store_explicit(&w->lock, 0, memory_order_release); }

static __attribute__((noinline, cold)) void fork_(Task* t, V thunk) {
  t->thunk = thunk; t->run = 0;
  if (!rt_mt) { atomic_store_explicit(&t->state, 3, memory_order_relaxed); return; }
  Worker* w = &rt_w[rt_me];
  wlock(w);
  if (w->bot - w->top < DQ) { atomic_store_explicit(&t->state, 0, memory_order_relaxed); w->q[w->bot++ % DQ] = t; }
  else atomic_store_explicit(&t->state, 3, memory_order_relaxed);
  wunlock(w);
}
static int steal(void) {
  static __thread uint32_t seed = 0x9E3779B9;
  for (int k = 0; k < rt_threads; k++) {
    seed = seed * 1664525 + 1013904223;
    Worker* w = &rt_w[(seed >> 8) % (uint32_t)rt_threads];
    if (w == &rt_w[rt_me] || w->bot == w->top) continue;
    wlock(w);
    Task* t = 0;
    if (w->bot > w->top) { t = w->q[w->top++ % DQ]; atomic_store_explicit(&t->state, 1, memory_order_relaxed); }
    wunlock(w);
    if (t) { task_run(t); atomic_store_explicit(&t->state, 2, memory_order_release); return 1; }
  }
  return 0;
}
static __attribute__((noinline, cold)) V join_(Task* t) {
  if (atomic_load_explicit(&t->state, memory_order_relaxed) == 3) return ap(t->thunk, IMM(0));
  Worker* w = &rt_w[rt_me];
  wlock(w);
  int mine = (w->bot > w->top && w->q[(w->bot - 1) % DQ] == t);
  if (mine) w->bot--;
  wunlock(w);
  if (mine) return ap(t->thunk, IMM(0));
  while (atomic_load_explicit(&t->state, memory_order_acquire) != 2) { if (!steal()) __builtin_ia32_pause(); }
  return t->res;
}
// The number lane's fork and join: the task is a frame on its owner's
// stack (F<k>: the call's arguments, typed, and its answer); nothing is
// made on the heap. run answers into the frame.
static __attribute__((noinline, cold)) void forkf_(Task* t, void (*run)(Task*)) {
  t->run = run;
  Worker* w = rt_self;
  wlock(w);
  if (w->bot - w->top < DQ) { atomic_store_explicit(&t->state, 0, memory_order_relaxed); w->q[w->bot++ % DQ] = t; }
  else atomic_store_explicit(&t->state, 3, memory_order_relaxed);
  wunlock(w);
}
static __attribute__((noinline, cold)) void joinf_(Task* t) {
  if (atomic_load_explicit(&t->state, memory_order_relaxed) == 3) { t->run(t); return; }
  Worker* w = rt_self;
  wlock(w);
  int mine = (w->bot > w->top && w->q[(w->bot - 1) % DQ] == t);
  if (mine) w->bot--;
  wunlock(w);
  if (mine) { t->run(t); return; }
  while (atomic_load_explicit(&t->state, memory_order_acquire) != 2) { if (!steal()) __builtin_ia32_pause(); }
}
static void* worker(void* arg) {
  rt_me = (int)(intptr_t)arg; rt_self = &rt_w[rt_me];
  int idle = 0;
  while (!atomic_load_explicit(&rt_stop, memory_order_relaxed)) {
    if (steal()) idle = 0;
    else if (++idle < 2000) __builtin_ia32_pause();
    else { usleep(200); }
  }
  heap_end();
  return 0;
}

// The GPU lane
// ------------
// f!(xs), f a def the GPU lane takes (Gpu.bend says which): the call is
// expanded here, each parallel let's calls in turn, until g_lanes of them
// are side by side; those are the tasks, and so is every call of a def
// that loops and does not fork. A round's tasks are run together on the
// GPU, one lane each, by the same def compiled for the device
// (OUT.gpu.cu). A task with no answer yet sets g_pend, and the expansion
// goes up at once; it then starts again, until it meets no task without
// an answer. An answer is kept by its task, the def and its arguments'
// words: a def is a function, so the same task has the same answer.
// (Two equal tasks of one round are both run.) One `!` at a time is on
// the GPU: one started meanwhile, or inside it, runs on the CPU.
#ifdef BB_GPU
#include <time.h>
#define BB_MAXB 16              // the arrays one `!` may be given
// --gpu sim: the device's code built for this machine (OUT.gpu.cu, by clang, in the binary)
extern void bb_gpu_sim(uint32_t n, const uint32_t* fid, const V* args, V* res, void* const* bk);
#ifndef BB_STACK
#define BB_STACK 16384          // bytes of stack a lane has for its calls (BENDBIS_GPU_STACK changes it)
#endif
static int rt_gpu = 1;          // 0 off; 1 on, where there is a device; 2 sim: the device's code, on one core here
static uint64_t g_lanes = 16384, g_width = 1;
static int g_pend = 0;          // the expansion met a task with no answer yet: what it computes from there on is not used
static _Atomic int g_busy = 0;
// A round's tasks. Each has the words its def's type gives it, no more (a program's widest def may have tens of
// times a common one's): g_hd has three numbers a task, its def, where its arguments' words start in g_args and
// where its answer's start in g_res.
static uint32_t g_n = 0, g_cap = 0;
static uint32_t* g_hd = 0; static V* g_args = 0; static V* g_res = 0;
static uint32_t g_an = 0, g_acap = 0, g_rn = 0, g_rcap = 0;   // words
// the answers so far: a table by task, open, a power of two wide; a task's words are in g_tw, its arguments', then its answer's
typedef struct GT { uint32_t fid, off, na, nr; } GT;   // fid: 0 where the slot is free, else 1 + the task's def
static uint32_t g_tcap = 0, g_tn = 0;
static GT* g_t = 0; static V* g_tw = 0; static uint32_t g_twn = 0, g_twcap = 0;
static _Atomic uint64_t gs_cpu = 0;
static uint64_t gs_bangs = 0, gs_rounds = 0, gs_tasks = 0, gs_most = 0, gs_fail = 0;
static double gs_dev_ms = 0, gs_init_ms = 0, gs_copy_ms = 0, gs_first_ms = 0, gs_x_ms = 0, gs_put_ms = 0;
static uint64_t gs_runs = 0, gs_wa = 0, gs_wr = 0;
static void bb_in(uint32_t fid, V* a, V* w);
static void bb_x(uint32_t fid, const V* w, V* r);
static V bb_out(uint32_t fid, const V* r);
static V bb_f(uint32_t fid, V* a);
static double now_ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static void* g_alloc(void* p, size_t n) { p = realloc(p, n); if (!p) { fprintf(stderr, "bendbis: out of memory\n"); exit(1); } return p; }
static void g_over(void) { fprintf(stderr, "bendbis: a ! call's tasks have more than 2^32 words\n"); exit(1); }
// room for n more words after the m there are (of cap): the new cap
static uint32_t g_room(V** p, uint32_t cap, uint32_t m, uint32_t n) {
  if ((uint64_t)m + n <= cap) return cap;
  uint64_t c = cap ? (uint64_t)cap * 2 : 1u << 12;
  while (c < (uint64_t)m + n) c *= 2;
  if (c > 0xFFFFFFFFull) g_over();
  *p = (V*)g_alloc(*p, (size_t)c * sizeof(V));
  return (uint32_t)c;
}
static uint64_t g_hash(uint32_t fid, const V* a, uint32_t na) {
  uint64_t h = 0x9E3779B97F4A7C15ull ^ fid;
  for (uint32_t k = 0; k < na; k++) { h ^= a[k]; h *= 0xFF51AFD7ED558CCDull; h ^= h >> 32; }
  return h;
}
// (a def's tasks all have its type's words: na is the same where fid is)
static int g_same(uint32_t i, uint32_t fid, const V* a, uint32_t na) {
  return g_t[i].fid == fid + 1 && !memcmp(g_tw + g_t[i].off, a, na * sizeof(V));
}
static void g_grow(void) {
  uint32_t oc = g_tcap; GT* o = g_t;
  g_tcap = oc ? oc * 2 : 1u << 12;
  g_t = (GT*)g_alloc(0, (size_t)g_tcap * sizeof(GT));
  memset(g_t, 0, (size_t)g_tcap * sizeof(GT));
  for (uint32_t i = 0; i < oc; i++) if (o[i].fid) {
    uint32_t j = (uint32_t)g_hash(o[i].fid - 1, g_tw + o[i].off, o[i].na) & (g_tcap - 1);
    while (g_t[j].fid) j = (j + 1) & (g_tcap - 1);
    g_t[j] = o[i];
  }
  free(o);
}
static void g_put(uint32_t fid, const V* a, uint32_t na, const V* res, uint32_t nr) {
  if (2 * (g_tn + 1) > g_tcap) g_grow();
  uint32_t i = (uint32_t)g_hash(fid, a, na) & (g_tcap - 1);
  while (g_t[i].fid) { if (g_same(i, fid, a, na)) return; i = (i + 1) & (g_tcap - 1); }
  g_twcap = g_room(&g_tw, g_twcap, g_twn, na + nr);
  g_t[i] = (GT){ fid + 1, g_twn, na, nr }; g_tn++;
  memcpy(g_tw + g_twn, a, na * sizeof(V));
  memcpy(g_tw + g_twn + na, res, nr * sizeof(V));
  g_twn += na + nr;
}
// a task met by the expansion (a: its na words; its answer has nr): its
// answer's words if it has one, else 0, and it is one of this round's
static const V* bb_task(uint32_t fid, const V* a, uint32_t na, uint32_t nr) {
  if (g_tcap) {
    uint32_t i = (uint32_t)g_hash(fid, a, na) & (g_tcap - 1);
    while (g_t[i].fid) { if (g_same(i, fid, a, na)) return g_tw + g_t[i].off + na; i = (i + 1) & (g_tcap - 1); }
  }
  if (g_n >= g_cap) {
    g_cap = g_cap ? g_cap * 2 : 1u << 12;
    g_hd = (uint32_t*)g_alloc(g_hd, (size_t)g_cap * 3 * sizeof(uint32_t));
  }
  g_acap = g_room(&g_args, g_acap, g_an, na);
  if ((uint64_t)g_rn + nr > 0xFFFFFFFFull) g_over();
  uint32_t* h = g_hd + (size_t)g_n * 3;
  h[0] = fid; h[1] = g_an; h[2] = g_rn;
  memcpy(g_args + g_an, a, na * sizeof(V));
  g_an += na; g_rn += nr; g_n++;
  return 0;
}
// Arrays. While a `!` is on the GPU lane its arrays' cells are the
// device's: the expansion, here, has no cell of them. It has a token for
// each handle: a word of the array's depth (5 bits from bit 1), its place
// among this `!`'s arrays (4 bits from bit 6) and a version (from bit
// 10). A task that answers an array answers it one version on, and a
// join answers one version past both, so a task that comes after another
// on the same array never has the other's words and is run itself. (Two
// tasks with the same words are then side by side, on two handles of one
// fork: one run answers both.)
typedef struct BBlk { N* h; int in, out; } BBlk;
static BBlk g_blk[BB_MAXB]; static uint32_t g_nblk = 0;
static V g_tok(N* h) {
  uint32_t i = 0;
  while (i < g_nblk && g_blk[i].h != h) i++;
  if (i == g_nblk) {
    if (i == BB_MAXB) { fprintf(stderr, "bendbis: a ! call on more than %d arrays\n", BB_MAXB); exit(1); }
    if (!A_K(h)) { fprintf(stderr, "bendbis: a ! call on an array whose cells are not 32 bits\n"); exit(1); }
    g_blk[i].h = h; g_blk[i].in = 0; g_blk[i].out = 0; g_nblk++;
  }
  g_blk[i].in++;
  return (V)1 | ((V)A_D(h) << 1) | ((V)i << 6);
}
static N* g_untok(V t) { BBlk* b = &g_blk[(t >> 6) & 15]; b->out++; return b->h; }
static inline V tok_join(V a, V b) { V x = a >> 10, y = b >> 10; return (a & 1023) | (((x > y ? x : y) + 1) << 10); }
// a `!`'s argument as the expansion has it (an array's handle its token), and its answer back
static inline OVL uint32_t xtok(uint32_t x) { return x; }
static inline OVL uint64_t xtok(uint64_t x) { return x; }
static inline OVL float xtok(float x) { return x; }
static inline OVL AF xtok(AF a) { return (AF){(N*)g_tok(a.h)}; }
static inline OVL AU xtok(AU a) { return (AU){(N*)g_tok(a.h)}; }
static inline OVL uint32_t xuntok(uint32_t x) { return x; }
static inline OVL uint64_t xuntok(uint64_t x) { return x; }
static inline OVL float xuntok(float x) { return x; }
static inline OVL AF xuntok(AF a) { return (AF){g_untok((V)a.h)}; }
static inline OVL AU xuntok(AU a) { return (AU){g_untok((V)a.h)}; }
// Array.fork and Array.join in the expansion, on tokens
#define X_HELPERS(AX, PXX) \
  static inline OVL PXX xfork(AX a) { return (PXX){a, a}; } \
  static inline OVL AX xjoin(AX a, AX b) { return (AX){(N*)tok_join((V)a.h, (V)b.h)}; }
// A task's arguments and its answer go to the device and come back as
// words, a number a word (a record and a pair field by field: Gpu.bend
// writes theirs), an array its token.
static inline OVL V* wput(V* w, uint32_t x) { *w = IMMU(x); return w + 1; }
static inline OVL V* wput(V* w, uint64_t x) { *w = IMM(x); return w + 1; }
static inline OVL V* wput(V* w, float x) { *w = IMMU(FBITS(x)); return w + 1; }
static inline OVL V* wput(V* w, AF a) { *w = (V)a.h; return w + 1; }
static inline OVL V* wput(V* w, AU a) { *w = (V)a.h; return w + 1; }
static inline OVL const V* wget(const V* w, uint32_t* x, void* const* bk) { *x = U(*w); return w + 1; }
static inline OVL const V* wget(const V* w, uint64_t* x, void* const* bk) { *x = NUM(*w); return w + 1; }
static inline OVL const V* wget(const V* w, float* x, void* const* bk) { *x = FB(U(*w)); return w + 1; }
static inline OVL const V* wget(const V* w, AF* a, void* const* bk) { a->h = (N*)*w; return w + 1; }
static inline OVL const V* wget(const V* w, AU* a, void* const* bk) { a->h = (N*)*w; return w + 1; }
// The device. Its code is a file beside the binary, OUT.gpu.fatbin: the
// defs a `!` may run and the kernel that runs one task on each lane,
// compiled by nvcc when the binary was built, for each family of cards
// (Main.bend, ccg). The binary is clang's alone and is linked with
// nothing of CUDA's. At the first `!` the lane takes it opens the
// driver's own library (libcuda.so.1) and, by the driver's calls,
// starts the card, loads that file and asks it for this program's
// kernel (bb_kernel_<BB_KEY>: the key is of the device's source, so a
// file left by another build is not taken). No such file, no driver, no
// card, or a call that fails: every `!` runs on the CPU, --gpu-stats
// says why, and where there is a card stderr says it once.
#include <dlfcn.h>
#include <fcntl.h>
#include <sys/stat.h>
#define BB_S2(x) #x
#define BB_S1(x) BB_S2(x)
typedef unsigned long long CUptr;   // an address on the device
static int (*cu_init)(unsigned);
static int (*cu_dev)(int*, int);
static int (*cu_name)(char*, int, int);
static int (*cu_ctx)(void**, int);
static int (*cu_cur)(void*);
static int (*cu_limit)(int, size_t);
static int (*cu_sync)(void);
static int (*cu_load)(void**, const void*);
static int (*cu_fn)(void**, void*, const char*);
static int (*cu_alloc)(CUptr*, size_t);
static int (*cu_free)(CUptr);
static int (*cu_up)(CUptr, const void*, size_t);
static int (*cu_down)(void*, CUptr, size_t);
static int (*cu_launch)(void*, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**);
static int (*cu_err)(int, const char**);
static int bb_ready = -1;       // -1 not asked yet; 1 the card is started; 0 there is none (asked under g_busy: one thread at a time)
static char bb_name[256] = "none";
static char bb_why[400] = "";   // why there is none
static void* bb_ctx = 0; static void* bb_kern = 0;
// the start's parts, ms: opening the device's file and the driver's library; cuInit and the card's name; the context; loading the device's file; a lane's stack
static double gs_ph[5] = {0, 0, 0, 0, 0};
static CUptr bb_dhd = 0, bb_dargs = 0, bb_dres = 0; static size_t bb_dcap = 0, bb_dacap = 0, bb_drcap = 0;   // a round's tasks on the device (bytes each has room for)
static CUptr bb_dblk[BB_MAXB]; static size_t bb_dblkcap[BB_MAXB];   // the device's copies of a `!`'s arrays, kept from one `!` to the next
// there is none: what failed (e: the driver's error, 0 where it is not the driver's); said on stderr where say
static int bb_no(const char* what, int e, int say) {
  const char* s = 0;
  if (e && cu_err && cu_err(e, &s) == 0 && s) snprintf(bb_why, sizeof bb_why, "%s failed, %s", what, s);
  else if (e) snprintf(bb_why, sizeof bb_why, "%s failed, error %d", what, e);
  else snprintf(bb_why, sizeof bb_why, "%s", what);
  if (say) fprintf(stderr, "bendbis: no GPU lane (%s): every ! runs on the CPU\n", bb_why);
  bb_ready = 0;
  return 0;
}
// is there a device: 1, and it is started; 0, none
static int bb_gpu_init(void) {
  if (bb_ready >= 0) return bb_ready;
  double t = now_ms(), u;
#define BB_PH(k) (u = now_ms(), gs_ph[k] = u - t, t = u)
  for (int i = 0; i < BB_MAXB; i++) { bb_dblk[i] = 0; bb_dblkcap[i] = 0; }
  // beside the binary: by the path the system has of this process's file or, where that has none (the binary run by
  // a loader named on the command line is the loader's process), by the path it was called with
  char p[4200]; ssize_t n = readlink("/proc/self/exe", p, 4096);
  int fd = -1;
  if (n > 0) { memcpy(p + n, ".gpu.fatbin", 12); fd = open(p, O_RDONLY); }
  if (fd < 0 && rt_argv0 && strchr(rt_argv0, '/') && strlen(rt_argv0) < 4096) { strcpy(p, rt_argv0); strcat(p, ".gpu.fatbin"); fd = open(p, O_RDONLY); }
  if (fd < 0) return bb_no("no device file beside the binary", 0, 0);
  struct stat st;
  void* img = fstat(fd, &st) || st.st_size < 16 ? MAP_FAILED : mmap(0, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  close(fd);
  if (img == MAP_FAILED) return bb_no("the device file beside the binary could not be read", 0, 0);
  void* h = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
  if (!h) h = dlopen("libcuda.so", RTLD_NOW | RTLD_LOCAL);
  if (!h) { munmap(img, (size_t)st.st_size); return bb_no("no CUDA driver here: libcuda.so.1 did not open", 0, 0); }
  cu_init = (int (*)(unsigned))dlsym(h, "cuInit");
  cu_dev = (int (*)(int*, int))dlsym(h, "cuDeviceGet");
  cu_name = (int (*)(char*, int, int))dlsym(h, "cuDeviceGetName");
  cu_ctx = (int (*)(void**, int))dlsym(h, "cuDevicePrimaryCtxRetain");
  cu_cur = (int (*)(void*))dlsym(h, "cuCtxSetCurrent");
  cu_limit = (int (*)(int, size_t))dlsym(h, "cuCtxSetLimit");
  cu_sync = (int (*)(void))dlsym(h, "cuCtxSynchronize");
  cu_load = (int (*)(void**, const void*))dlsym(h, "cuModuleLoadData");
  cu_fn = (int (*)(void**, void*, const char*))dlsym(h, "cuModuleGetFunction");
  cu_alloc = (int (*)(CUptr*, size_t))dlsym(h, "cuMemAlloc_v2");
  cu_free = (int (*)(CUptr))dlsym(h, "cuMemFree_v2");
  cu_up = (int (*)(CUptr, const void*, size_t))dlsym(h, "cuMemcpyHtoD_v2");
  cu_down = (int (*)(void*, CUptr, size_t))dlsym(h, "cuMemcpyDtoH_v2");
  cu_launch = (int (*)(void*, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**))dlsym(h, "cuLaunchKernel");
  cu_err = (int (*)(int, const char**))dlsym(h, "cuGetErrorName");
  if (!cu_init || !cu_dev || !cu_name || !cu_ctx || !cu_cur || !cu_limit || !cu_sync || !cu_load || !cu_fn || !cu_alloc || !cu_free || !cu_up || !cu_down || !cu_launch) {
    munmap(img, (size_t)st.st_size);
    return bb_no("the CUDA driver here (libcuda.so.1) lacks a call the lane needs", 0, 1);
  }
  BB_PH(0);
  setenv("CUDA_DEVICE_MAX_CONNECTIONS", "1", 0);   // one queue to the card, as upstream's runtime asks: the lane sends it one thing at a time (kept where the environment already says)
  int e, dev = 0;
  // (100: the driver is here and no card is: as with no driver, not said)
  if ((e = cu_init(0))) { munmap(img, (size_t)st.st_size); return bb_no("cuInit", e, e != 100); }
  if ((e = cu_dev(&dev, 0))) { munmap(img, (size_t)st.st_size); return bb_no("cuDeviceGet", e, e != 100); }
  if (cu_name(bb_name, (int)sizeof bb_name - 1, dev)) strcpy(bb_name, "a CUDA device");
  bb_name[sizeof bb_name - 1] = 0;
  BB_PH(1);
  if ((e = cu_ctx(&bb_ctx, dev))) { munmap(img, (size_t)st.st_size); return bb_no("cuDevicePrimaryCtxRetain", e, 1); }
  if ((e = cu_cur(bb_ctx))) { munmap(img, (size_t)st.st_size); return bb_no("cuCtxSetCurrent", e, 1); }
  BB_PH(2);
  void* mod = 0;
  e = cu_load(&mod, img);
  munmap(img, (size_t)st.st_size);
  if (e) return bb_no("loading the device file beside the binary (cuModuleLoadData)", e, 1);
  if ((e = cu_fn(&bb_kern, mod, "bb_kernel_" BB_S1(BB_KEY)))) return bb_no("the device file beside the binary is not this binary's: asking it for bb_kernel_" BB_S1(BB_KEY), e, 1);
  BB_PH(3);
  { const char* s = getenv("BENDBIS_GPU_STACK"); size_t sz = s ? (size_t)strtoull(s, 0, 10) : (size_t)BB_STACK; if ((e = cu_limit(0, sz))) return bb_no("a lane's stack (cuCtxSetLimit)", e, 1); }
  BB_PH(4);
#undef BB_PH
  bb_ready = 1;
  return 1;
}
// the card is started and this thread may call it (a context is a thread's)
static int bb_gpu_on(void) { return bb_gpu_init() && cu_cur(bb_ctx) == 0; }
// a `!`'s arrays to the device: 0 when all are there
static int bb_gpu_up(uint32_t nb, void* const* host, const size_t* bytes) {
  for (uint32_t i = 0; i < nb && i < BB_MAXB; i++) {
    if (bytes[i] > bb_dblkcap[i]) {
      if (bb_dblkcap[i]) { cu_free(bb_dblk[i]); bb_dblk[i] = 0; bb_dblkcap[i] = 0; }
      if (cu_alloc(&bb_dblk[i], bytes[i])) return 7;
      bb_dblkcap[i] = bytes[i];
    }
    if (cu_up(bb_dblk[i], host[i], bytes[i])) return 8;
  }
  return 0;
}
// and back: 0 when the host has every cell as the device left it
static int bb_gpu_down(uint32_t nb, void* const* host, const size_t* bytes) {
  for (uint32_t i = 0; i < nb && i < BB_MAXB; i++)
    if (cu_down(host[i], bb_dblk[i], bytes[i])) return 9;
  return 0;
}
// room on the device for `need` bytes at *p (it has *cap): 0 when it is there
static int bb_droom(CUptr* p, size_t* cap, size_t need) {
  if (*cap && need <= *cap) return 0;   // (a round with no word of arguments still has an address for them)
  if (*cap) { cu_free(*p); *p = 0; *cap = 0; }
  size_t c = need < 65536 ? 65536 : need + need / 2;
  if (cu_alloc(p, c)) return 2;
  *cap = c;
  return 0;
}
// n tasks, one a lane (hd: three numbers each; an words of arguments, rn of answers); 0 when all are answered
static int bb_gpu_run(uint32_t n, const uint32_t* hd, const V* args, uint32_t an, V* res, uint32_t rn) {
  if (bb_droom(&bb_dhd, &bb_dcap, (size_t)n * 3 * sizeof(uint32_t)) || bb_droom(&bb_dargs, &bb_dacap, (size_t)an * sizeof(V))
    || bb_droom(&bb_dres, &bb_drcap, (size_t)rn * sizeof(V))) return 2;
  if (cu_up(bb_dhd, hd, (size_t)n * 3 * sizeof(uint32_t))) return 3;
  if (an && cu_up(bb_dargs, args, (size_t)an * sizeof(V))) return 3;
  // the kernel's arguments, each by its address: how many tasks, where they and their answers are, the arrays' cells (gpu_tail.cu)
  void* kp[5] = { &n, &bb_dhd, &bb_dargs, &bb_dres, bb_dblk };
  if (cu_launch(bb_kern, (n + 255) / 256, 1, 1, 256, 1, 1, 0, 0, kp, 0)) return 4;
  if (cu_sync()) return 5;
  if (rn && cu_down(res, bb_dres, (size_t)rn * sizeof(V))) return 6;
  return 0;
}
static void g_die(const char* what, int e) { fprintf(stderr, "bendbis: the device failed (%d) and %s\n", e, what); exit(1); }
static V rt_bang(uint32_t fid, uint32_t n, V* a) {
  int mode = rt_gpu, z = 0;
  (void)n;
  if (mode && !atomic_compare_exchange_strong(&g_busy, &z, 1)) mode = 0;
  if (mode == 1) {              // (the first time, this is the card's start: gs_ph has its parts)
    double t0 = now_ms(); int ok = bb_gpu_on(); gs_init_ms += now_ms() - t0;
    if (!ok) { mode = 0; atomic_store(&g_busy, 0); }
  }
  if (!mode) { atomic_fetch_add(&gs_cpu, 1); return bb_f(fid, a); }
  gs_bangs++;
  if (g_tn) { memset(g_t, 0, (size_t)g_tcap * sizeof(GT)); g_tn = 0; }
  g_twn = 0;
  g_nblk = 0;
  V w[BB_MAXA], rw[BB_MAXR];
  memset(w, 0, sizeof w); memset(rw, 0, sizeof rw);
  bb_in(fid, a, w);             // the call's words taken apart: from here on it is the lane's
  void* bk[BB_MAXB]; size_t bb[BB_MAXB];
  for (uint32_t i = 0; i < BB_MAXB; i++) { bk[i] = 0; bb[i] = 0; }
  for (uint32_t i = 0; i < g_nblk; i++) { bk[i] = (void*)g_blk[i].h->f[2]; bb[i] = (size_t)4 << A_D(g_blk[i].h); }
  int up = 0;                   // the arrays' cells are on the device
  for (;;) {
    g_n = 0; g_an = 0; g_rn = 0; g_width = 1; g_pend = 0;
    double tx = now_ms(); bb_x(fid, w, rw); gs_x_ms += now_ms() - tx;
    if (!g_pend) break;
    if (!g_n) { fprintf(stderr, "bendbis: a ! call waits for no task\n"); exit(1); }
    g_rcap = g_room(&g_res, g_rcap, 0, g_rn);
    if (mode == 1) {
      int e = 0;
      if (!up && g_nblk) { double t0 = now_ms(); e = bb_gpu_up(g_nblk, bk, bb); gs_copy_ms += now_ms() - t0; up = !e; }
      if (!e) { double t0 = now_ms(); e = bb_gpu_run(g_n, g_hd, g_args, g_an, g_res, g_rn); double d = now_ms() - t0; gs_dev_ms += d; if (!gs_runs++) gs_first_ms = d; }
      if (e) {                  // the device did not run them: its code here, then
        gs_fail++; mode = 2;
        // Its copies of the arrays are as the rounds before left them, or as a part of this one did: they are not
        // read back. The host's cells are still as the call found them (no round was run on them), so the call
        // starts again here with no answer kept: an answer with an array in it is of the device's cells.
        if (up) { up = 0; if (g_tn) { memset(g_t, 0, (size_t)g_tcap * sizeof(GT)); g_tn = 0; } g_twn = 0; continue; }
      }
    }
    if (mode == 2) { double t0 = now_ms(); bb_gpu_sim(g_n, g_hd, g_args, g_res, bk); gs_dev_ms += now_ms() - t0; }
    gs_rounds++; gs_tasks += g_n; if (g_n > gs_most) gs_most = g_n; gs_wa += g_an; gs_wr += g_rn;
    double tp = now_ms();
    for (uint32_t i = 0; i < g_n; i++) {      // each answer kept by its task (a task's words end where the next one's start)
      const uint32_t* h = g_hd + (size_t)i * 3;
      uint32_t ae = i + 1 < g_n ? h[4] : g_an, re = i + 1 < g_n ? h[5] : g_rn;
      g_put(h[0], g_args + h[1], ae - h[1], g_res + h[2], re - h[2]);
    }
    gs_put_ms += now_ms() - tp;
  }
  if (up) { double t0 = now_ms(); int e = bb_gpu_down(g_nblk, bk, bb); gs_copy_ms += now_ms() - t0; if (e) g_die("its arrays could not be read back", e); }
  V r = bb_out(fid, rw);
  // each array has as many handles as the answer holds of it
  for (uint32_t i = 0; i < g_nblk; i++) {
    BBlk* b = &g_blk[i];
    if (b->out > b->in) dupn((V)b->h, (uint32_t)(b->out - b->in));
    else for (int k = b->out; k < b->in; k++) drop((V)b->h);
  }
  atomic_store(&g_busy, 0);
  return r;
}
static void rt_gpu_report(void) {
  char none[440]; snprintf(none, sizeof none, bb_why[0] ? "none (%s)" : "none", bb_why);
  const char* what = rt_gpu == 0 ? "off" : rt_gpu == 2 ? "sim (the device's code, on one core here)" : bb_ready == 1 ? bb_name : none;
  fprintf(stderr, "gpu: %s; ! calls on it %llu, on the CPU %llu; rounds %llu, tasks %llu, most in a round %llu, rounds the device failed %llu; device %.3f ms, its start %.3f ms, arrays to it and back %.3f ms\n",
    what, (unsigned long long)gs_bangs, (unsigned long long)atomic_load(&gs_cpu), (unsigned long long)gs_rounds, (unsigned long long)gs_tasks,
    (unsigned long long)gs_most, (unsigned long long)gs_fail, gs_dev_ms, gs_init_ms, gs_copy_ms);
  // where the card was started: what its start was made of, and how much of the device's time was its first round's
  if (bb_ready == 1) fprintf(stderr, "gpu start: the device's file and the driver's library opened %.3f ms, cuInit %.3f ms, the context %.3f ms, the device's file loaded %.3f ms, a lane's stack %.3f ms; first round on the device %.3f ms\n",
    gs_ph[0], gs_ph[1], gs_ph[2], gs_ph[3], gs_ph[4], gs_first_ms);
  // the host's part of the lane: the calls expanded into tasks (each ! once a round and once more), the answers kept
  if (gs_bangs) fprintf(stderr, "gpu host: the expansions %.3f ms, the answers kept %.3f ms; the tasks' words: %llu of arguments, %llu of answers\n", gs_x_ms, gs_put_ms, (unsigned long long)gs_wa, (unsigned long long)gs_wr);
}
#endif

// The program
// -----------
static V rt_main(void);            // the compiled main, its answer handled
static int rt_code = 0;
static void* rt_run(void* a) { (void)a; rt_self = &rt_w[0]; rt_main(); heap_end(); atomic_store(&rt_done, 1); return 0; }

static void rt_args(int argc, char** argv) {
  // a thread a core this process may run on (taskset, a container's set: fewer than the machine's, then)
  long n = sysconf(_SC_NPROCESSORS_ONLN);
  // (the kernel's call itself: glibc's name for it comes with others this file has its own of)
  unsigned long cs[128]; long got = syscall(SYS_sched_getaffinity, 0, sizeof cs, cs);
  if (got > 0) { long k = 0; for (long i = 0; i < got / (long)sizeof cs[0]; i++) k += __builtin_popcountl(cs[i]); if (k > 0 && (n <= 0 || k < n)) n = k; }
  rt_threads = n > 0 ? (int)n : 1;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--threads") && i + 1 < argc) rt_threads = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--gpu") && i + 1 < argc) {            // off: ! on the CPU; sim: the device's code, on one core here
      i++;
#ifdef BB_GPU
      rt_gpu = !strcmp(argv[i], "off") ? 0 : !strcmp(argv[i], "sim") ? 2 : 1;
#endif
    }
    else if (!strcmp(argv[i], "--gpu-lanes") && i + 1 < argc) {      // how many tasks side by side a ! is expanded to
      i++;
#ifdef BB_GPU
      g_lanes = strtoull(argv[i], 0, 10);
#endif
    }
    else if (!strcmp(argv[i], "--gpu-stats")) rt_stats = 1;
    else if (!strcmp(argv[i], "--cells")) rt_cells = 1;
  }
  if (rt_threads < 1) rt_threads = 1;
  if (rt_threads > 1000) rt_threads = 1000;
}

int main(int argc, char** argv) {
  rt_argv0 = argc > 0 ? argv[0] : 0;
  rt_args(argc, argv);
  rt_mt = rt_threads > 1;
  rt_w = (Worker*)calloc((size_t)rt_threads, sizeof(Worker));
  pthread_attr_t at, aw; pthread_attr_init(&at);
  { char* st = big_map((size_t)1 << 30, 2); if (st) pthread_attr_setstack(&at, st, (size_t)1 << 30); else pthread_attr_setstacksize(&at, (size_t)1 << 30); }
  pthread_attr_init(&aw); pthread_attr_setstacksize(&aw, (size_t)1 << 28);
  pthread_t th[1024];
  // the program starts at once, on a thread of its own stack; the other
  // threads are made while it runs, none once it has ended (a program
  // of a few hundred microseconds does not wait for threads it has no
  // use for), and are not waited for at the end (but to count their
  // cells). Making them only at the first parallel let was tried and
  // costs the programs that fork about 0.3 ms: MEASURED.md.
  if (pthread_create(&th[0], &at, rt_run, 0)) { fprintf(stderr, "bendbis: no thread\n"); return 1; }
  int made = 1;
  for (int i = 1; i < rt_threads && !atomic_load(&rt_done); i++) { if (pthread_create(&th[i], &aw, worker, (void*)(intptr_t)i)) break; made = i + 1; }
  pthread_join(th[0], 0);
  atomic_store(&rt_stop, 1);
  if (rt_cells) for (int i = 1; i < made; i++) pthread_join(th[i], 0);
  fflush(stdout);
  if (rt_cells) {


    fprintf(stderr, "cells: taken %llu, freed %llu\n", (unsigned long long)atomic_load(&rt_taken), (unsigned long long)atomic_load(&rt_freed));
  }
  if (rt_stats) {
#ifdef BB_GPU
    rt_gpu_report();
#else
    fprintf(stderr, "gpu: this program has no ! call the GPU lane takes; all of it ran on the CPU\n");
#endif
  }
  return rt_code;
}

// what an IO main answers: Emit 0, Halt 1, Exit 2 (Print is printed where it is built)
static V rt_k0_fn(V c, V u) { (void)c; return mk1(0, u); }
static N rt_k0 = { 1u << 30, CLO, 1, { (V)rt_k0_fn } };
static void rt_io(V m) {
  V r = ap(m, (V)&rt_k0);
  uint32_t t = TAG(r);
  if (t == 1) { rt_code = (int)U(P(r)->f[0]); fflush(stdout); io_put(stderr, rdup(P(r)->f[1])); }
  else if (t == 2) rt_code = (int)U(P(r)->f[0]);
  drop(r);
}
