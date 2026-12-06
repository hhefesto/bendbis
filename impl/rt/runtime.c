// bendbis runtime: what the compiler emits before a program's own code.
//
// A value is one 64-bit word: odd, a number in its upper 63 bits (a U32,
// a Nat, a Char, a constructor with no live field, anything erased); even,
// a pointer to a node: a header (count, tag, fields) and its fields.
// Nothing is collected: a value has one owner; a match frees the node it
// opens; only a value used twice (+) is counted, atomically when there is
// more than one thread. A parallel let forks: its second call becomes a
// task another core may steal, and is joined after the first.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
#include <sched.h>
#include <sys/mman.h>

typedef uint64_t V;
typedef struct N { _Atomic uint32_t rc; uint16_t tag; uint16_t n; V f[]; } N;
#define IMM(x) ((((V)(x)) << 1) | 1)
#define NUM(v) ((v) >> 1)
#define ISI(v) ((v) & 1)
#define P(v) ((N*)(v))
#define TAG(v) (ISI(v) ? (uint32_t)NUM(v) : (uint32_t)P(v)->tag)
#define CLO 0xFFFF
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

static int rt_mt = 0;       // more than one thread
static int rt_threads = 1;
static int rt_cells = 0;

// The heap: one per thread, free lists by size, a chunk to bump from.
#define MAXN 64
typedef struct Heap { N* fl[MAXN + 1]; char* bump; char* end; uint64_t taken, freed; } Heap;
static __thread Heap H;
static _Atomic uint64_t rt_taken = 0, rt_freed = 0;


static void heap_end(void) { atomic_fetch_add(&rt_taken, H.taken); atomic_fetch_add(&rt_freed, H.freed); }

static __attribute__((noinline)) N* heap_more(size_t size) {
  size_t chunk = 1 << 22;
  if (size > chunk) chunk = size;
  char* p = (char*)mmap(0, chunk, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { fprintf(stderr, "bendbis: out of memory\n"); exit(1); }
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

static void drop_slow(V v);
static inline void drop(V v) { if (!ISI(v)) drop_slow(v); }
static __attribute__((noinline)) void drop_slow(V v) {
  for (;;) {
    N* p = P(v);
    if (!rc_dec(p)) return;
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

// Numbers
// -------
#define U(v) ((uint32_t)NUM(v))
static inline V nat_sub(V a, V b) { return a > b ? a - b + 1 : IMM(0); }
static inline V nat_div(V a, V b) { return NUM(b) == 0 ? IMM(0) : IMM(NUM(a) / NUM(b)); }
static inline V nat_mod(V a, V b) { return NUM(b) == 0 ? a : IMM(NUM(a) % NUM(b)); }
static inline V cmp3(uint64_t a, uint64_t b) { return IMM(a < b ? 0 : a == b ? 1 : 2); }
static inline V u32_div(V a, V b) { return U(b) == 0 ? IMM(0) : IMM(U(a) / U(b)); }
static inline V u32_mod(V a, V b) { return U(b) == 0 ? a : IMM(U(a) % U(b)); }
static inline V u32_shln(V a, V n) { return NUM(n) >= 32 ? IMM(0) : IMM((uint32_t)(U(a) << NUM(n))); }
static inline V u32_shrn(V a, V n) { return NUM(n) >= 32 ? IMM(0) : IMM(U(a) >> NUM(n)); }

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
  return IMM(r);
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

// Forks
// -----
// A task is on its owner's stack; the owner's deque holds it until the
// owner takes it back (it runs it itself) or a thief takes it.
typedef struct Task { V thunk; V res; _Atomic int state; } Task;   // 0 waiting, 1 taken, 2 done
#define DQ 4096
typedef struct Worker { _Atomic int lock; int top, bot; Task* q[DQ]; char pad[64]; } Worker;
static Worker* rt_w;
static __thread int rt_me = 0;
static _Atomic int rt_stop = 0;

static inline void wlock(Worker* w) { int z = 0; while (!atomic_compare_exchange_weak_explicit(&w->lock, &z, 1, memory_order_acquire, memory_order_relaxed)) { z = 0; __builtin_ia32_pause(); } }
static inline void wunlock(Worker* w) { atomic_store_explicit(&w->lock, 0, memory_order_release); }

static inline void fork_(Task* t, V thunk) {
  t->thunk = thunk;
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
    if (t) { t->res = ap(t->thunk, IMM(0)); atomic_store_explicit(&t->state, 2, memory_order_release); return 1; }
  }
  return 0;
}
static inline V join_(Task* t) {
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
static void* worker(void* arg) {
  rt_me = (int)(intptr_t)arg;
  int idle = 0;
  while (!atomic_load_explicit(&rt_stop, memory_order_relaxed)) {
    if (steal()) idle = 0;
    else if (++idle < 2000) __builtin_ia32_pause();
    else { usleep(200); }
  }
  heap_end();
  return 0;
}

// The program
// -----------
static V rt_main(void);            // the compiled main, its answer handled
static int rt_code = 0;
static void* rt_run(void* a) { (void)a; rt_main(); heap_end(); return 0; }

static void rt_args(int argc, char** argv) {
  long n = sysconf(_SC_NPROCESSORS_ONLN);
  rt_threads = n > 0 ? (int)n : 1;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--threads") && i + 1 < argc) rt_threads = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--gpu") && i + 1 < argc) i++;       // no GPU lane in this build: ! runs on the CPU
    else if (!strcmp(argv[i], "--cells")) rt_cells = 1;
  }
  if (rt_threads < 1) rt_threads = 1;
  if (rt_threads > 1000) rt_threads = 1000;
}

int main(int argc, char** argv) {
  rt_args(argc, argv);
  rt_mt = rt_threads > 1;
  rt_w = (Worker*)calloc((size_t)rt_threads, sizeof(Worker));
  pthread_attr_t at, aw; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)1 << 30);
  pthread_attr_init(&aw); pthread_attr_setstacksize(&aw, (size_t)1 << 28);
  pthread_t th[1024];
  for (int i = 1; i < rt_threads; i++) if (pthread_create(&th[i], &aw, worker, (void*)(intptr_t)i)) { rt_threads = i; break; }
  if (pthread_create(&th[0], &at, rt_run, 0)) { fprintf(stderr, "bendbis: no thread\n"); return 1; }
  pthread_join(th[0], 0);
  atomic_store(&rt_stop, 1);
  for (int i = 1; i < rt_threads; i++) pthread_join(th[i], 0);
  fflush(stdout);
  if (rt_cells) {


    fprintf(stderr, "cells: taken %llu, freed %llu\n", (unsigned long long)atomic_load(&rt_taken), (unsigned long long)atomic_load(&rt_freed));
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
