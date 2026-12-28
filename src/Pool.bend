import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Pool: the host's thread pool kept on the core that is warm, in the C
# lane and only with the natives on (BENDBIS_NATIVE=off: upstream's C,
# byte for byte). RuntimeC.bend's text is upstream's and stays so: what
# follows is a list of edits by line, each line named whole and found
# exactly once, or the build fails.
#
# What it is for. A program that forks now and then runs, between its
# forks, as one stream of work. Upstream's pool wakes every thread at
# each turn and lets them race for the turn's units, and the thread that
# ends a join goes on with what follows it: so the stream moves to
# another core at every fork. That core was asleep, at its lowest clock
# (Linux's schedutil), and the stream runs there at two thirds of the
# speed until the clock is up, by when the next fork has moved it again.
# Measured on AASpectra's fits (a Ryzen 3700X, 8 threads, 2026-12-27;
# perf/README.md there): the same instructions took 1.03 s where one
# thread took 0.65 and eight threads held to one core 0.78.
#
# The edits:
#
# 1. The main thread takes a turn's first unit, the others race for the
#    rest as before (pool_rows' own).
# 2. A worker that ends a join when no other thread is in the turn
#    (pool_busy is 1: itself) does not go on with the continuation: it
#    leaves it in pool_hand, and the main thread, once the turn is over,
#    runs it as monk_step would have (not sequential: its forks fork).
#    While another thread is still at work the worker goes on as
#    upstream's does, so nothing that can run side by side waits.
# 3. `+RTS --spin N`: a waiting thread spins N microseconds before it
#    yields and sleeps (0, the default: upstream's wait). A pool whose
#    turns come every few milliseconds keeps its cores awake with it, at
#    the price of their time.
#
# The answers are the same: which thread runs a task is not part of
# them.

type Edit is Data:
  Edit{at: String, keep: Bool, pre: List<&2, String>, post: List<&2, String>}

def EDITS() -> List<&2, Edit>:
  [
    Edit{"static u32             pool_done;", True{}, [], [
      "static u32             pool_busy;",
      "static u64             pool_hand;",
      "static u64             pool_spin;"]},
    Edit{"      t      = r;", True{}, [
      "#if !DEVICE",
      "      // bendbis (src/Pool.bend): the last thread of a turn leaves a",
      "      // join's continuation to the main thread",
      "      if (stride == 0 && cur == NULL && stk != io_stk",
      "        && a32_load(&pool_busy) == 1) {",
      "        u64 none = 0;",
      "        if (__atomic_compare_exchange_n(&pool_hand, &none, r, 0,",
      "          __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {",
      "          return 2;",
      "        }",
      "      }",
      "#endif"], []},
    Edit{"#define POOL_WAIT(c, cv) \\", True{}, [
      "// bendbis (src/Pool.bend): --spin's microseconds before the yields",
      "#if defined(__x86_64__) || defined(__i386__)",
      "#define POOL_PAUSE() __builtin_ia32_pause()",
      "#elif defined(__aarch64__)",
      "#define POOL_PAUSE() __asm__ __volatile__(\"yield\")",
      "#else",
      "#define POOL_PAUSE() ((void)0)",
      "#endif",
      ""], [
      "  if (pool_spin != 0) { \\",
      "    u64 end_ = io_tick() + pool_spin; \\",
      "    while (c) { \\",
      "      for (u32 s_ = 0; s_ < 32 && (c); s_ += 1) { \\",
      "        POOL_PAUSE(); \\",
      "      } \\",
      "      if (io_tick() > end_) { \\",
      "        break; \\",
      "      } \\",
      "    } \\",
      "  } \\"]},
    Edit{"static u32 pool_rows(Env e, DEV Term* stk) {", False{}, [
      "// bendbis (src/Pool.bend): own is the main thread's first unit (its",
      "// counter's value plus 1), 0 for a worker",
      "static u32 pool_rows(Env e, DEV Term* stk, u32 own) {",
      "  a32_add(&pool_busy, 1);"], []},
    Edit{"    u32 c    = a32_add(&pool_row, 1);", False{}, [
      "    u32 c    = own != 0 ? own - 1 : a32_add(&pool_row, 1);",
      "    own      = 0;"], []},
    Edit{"      return c >> 24;", True{}, [
      "      a32_sub(&pool_busy, 1);"], []},
    Edit{"    seen = pool_rows((Env){ CORPUS, ALC[(uintptr_t)arg] }, stk);", False{}, [
      "    seen = pool_rows((Env){ CORPUS, ALC[(uintptr_t)arg] }, stk, 0);"], []},
    Edit{"  a32_store_rel(&pool_row, turn << 24 | grow << 23 | n << 15);", False{}, [
      "  a32_store_rel(&pool_row, (turn << 24 | grow << 23 | n << 15) + 1);"], []},
    Edit{"  pool_rows((Env){ CORPUS, ALC[0] }, io_stk);", False{}, [
      "  pool_rows((Env){ CORPUS, ALC[0] }, io_stk,",
      "    (turn << 24 | grow << 23 | n << 15) + 1);"], []},
    Edit{"      pool_turn(false, rows);", True{}, [], [
      "      // bendbis (src/Pool.bend): the continuation a worker left",
      "      for (Term ht; (ht = __atomic_exchange_n(&pool_hand, 0,",
      "        __ATOMIC_ACQUIRE)) != 0;) {",
      "        for (;;) {",
      "          Term hr = work_loop((Env){ H, ALC[0] }, io_stk, ht, false);",
      "          if (hr == 0 || err_seen(H)) {",
      "            break;",
      "          }",
      "          if ((u32)H[task_tail(hr) + 1] == 0) {",
      "            ht = hr;",
      "            continue;",
      "          }",
      "          task_deal(H, hr, 0, 0, NULL);",
      "          break;",
      "        }",
      "      }"]},
    Edit{"    } else if (!strcmp(a, \"--gpu\")) {", True{}, [
      "    } else if (!strcmp(a, \"--spin\")) {",
      "      if (v[0] == 0 || v[strspn(v, \"0123456789\")] != 0) {",
      "        err_fail(\"expected a count of microseconds after --spin\");",
      "      }",
      "      pool_spin = 1000 * strtoull(v, NULL, 10);",
      "      i += 1;"], []}]

def edit.at(+e: Edit) -> String:
  match e:
    case Edit{at, keep, pre, post}:
      at

def edit.or(hit: Bool, e: Edit, rest: Maybe<&2, Edit>) -> Maybe<&2, Edit>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      rest

# the edit whose line l is (the list is short: every edit is tried)
def edit.find(es: List<&2, Edit>, +l: String) -> Maybe<&2, Edit>:
  match es:
    case Nil{}:
      None{}
    case Con{+e, r}:
      edit.or(String.eq(edit.at(e), l), e, edit.find(r, l))

def line.kept(keep: Bool, l: String, post: List<&2, String>) -> List<&2, String>:
  match keep:
    case True{}:
      l <> post
    case False{}:
      post

# what a line becomes: itself, or its edit's lines around it
def edit.out(m: Maybe<&2, Edit>, l: String) -> List<&2, String>:
  match m:
    case None{}:
      [l]
    case Some{Edit{at, keep, pre, post}}:
      List.append(&2, String, pre, line.kept(keep, l, post))

def edit.n(m: Maybe<&2, Edit>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{e}:
      1n

def rev.onto(xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case Con{x, t}:
      rev.onto(t, x <> acc)

type Acc is Data:
  Acc{out: List<&2, String>, n: Nat}

# the lines edited (the last first in acc), and how many edits were made
def lines.go(ls: List<&2, String>, +es: List<&2, Edit>, acc: List<&2, String>, n: Nat) -> Acc:
  match ls:
    case Nil{}:
      Acc{List.reverse(&2, String, acc), n}
    case Con{+l, r}:
      +m = edit.find(es, l)
      lines.go(r, es, rev.onto(edit.out(m, l), acc), Nat.add(n, edit.n(m)))

def patch.end(a: Acc, want: Nat) -> Maybe<&2, String>:
  match a:
    case Acc{out, n}:
      Bool.pick(Maybe<&2, String>, Nat.is_eq(n, want), Some{String.join(out, "\n")}, None{})

# the runtime's text with the edits made: None when a line an edit names
# is not there (or a line is there twice: then the edits made are not as
# many as the list's)
def patch(rt: String) -> Maybe<&2, String>:
  +es = EDITS()
  patch.end(lines.go(String.split(rt, Chr{10}), es, Nil{}, 0n), List.length(&2, Edit, es))
