# The measured laws, on this branch's own programs

Two machines:

- **here** (olimpo): AMD Ryzen 7 3700X, 8 cores / 16 threads, Linux;
  clang 21.1.8; upstream `bend` 2.0.40 (the flake's). Its GPU is an AMD
  RX 580: nothing was run on it.
- **the box**: a rented machine with an NVIDIA GeForce GTX 1080 (8 GB,
  driver 580.196.07), three times, all 12-06 (`GPU-RENT.md`): 14.1
  minutes at `706112d` and 17.4 at `ee08ad7`, on boxes alike (Xeon
  E5-2620 v3 at 2.4 GHz, 6 threads' worth for the container; nvcc 12.4
  and clang 14 built the programs there); 15.5 minutes at `4c8aefe`,
  on a box with the same card and a Core i3-4130 at 3.4 GHz (2 cores,
  4 threads, of which the container could use 2), where nothing was
  compiled: bendbis's binaries and device files, like upstream's
  binaries, were built here (clang 21.1.8 for any x86-64, nvcc 12.9)
  and run there under the bundle's libc. The GPU lane was run there
  and nowhere else. Every number of the box below is the third
  rental's unless it says otherwise.

Commands (from the root of the branch, `clang` on `PATH`, e.g. inside
`nix develop`). Every process they start is under `impl/lim.sh` (a
memory cap and a time limit), which costs about 15 ms a run:

    impl/build.sh                 # builds impl/bin/bendbis
    impl/test/run.sh              # Same as Bend, 45 cases
    impl/test/measure.sh          # checking, building, cells (best wall time of 5)
    impl/test/lanes.sh OUT.tsv    # the CPU lanes here against upstream's, 17 programs
    impl/test/f32.sh              # F32 and arrays: upstream's bytes, 7 programs
    impl/test/gate.sh             # the proof gate for the laws proved
    impl/test/calc.sh             # the compiled lanes against Spec.bend's eval, 5 small programs
    impl/test/model.sh            # the calculus's step count against wall time, 1 program
    impl/test/gpu/bundle.sh DIR   # what goes to a machine with a card (nix develop .#cuda)
    DIR/box.sh > report.txt       # there: run, compare, time (it compiles nothing)
    impl/test/gpu/mock.sh         # the lane's host side against a stand-in for the driver, 12 programs (nix develop .#cuda)

Programs: `impl/test/cases/*.bend` (45, small); `impl/test/bench/`:
`loop` (30M-step Nat loop, a 3M-cell list built and counted), `pow2`
(the guide's `pow2(26n)`: 2^26 forks, no other work), `tree` (65536
leaves of 4096 U32 steps each, under 16 levels of parallel lets);
`impl/test/gpu/` (each called with a `!`): `tree` (2^d leaves of 4096
steps of `x * a + c`), `collatz` (the 3n+1 steps of each of 2^d
numbers, summed by halves: lanes of unequal work), `pow2`, `mix` (every
operation the device has, in a tree of threes whose joins are tasks
too), `two` (several `!`, one on a def of lists); `impl/test/calc/`
(five programs small enough for the calculus's own machine).

## Constants

- **Seconds per step of `S.time`: 10 ns, stated as a bound; measured on
  one program only.** `impl/test/model.sh`: for `test/calc/forks.bend`,
  a tree of 2^n forks, `S.took` counts 6·2^n − 4 steps on one lane and
  5n + 2 rounds on every lane (counted by `Spec.bend`'s own machine for
  n = 1..6: 8, 20, 44, 92, 188, 380 and 7, 12, 17, 22, 27, 32). At n = 26
  that is 402653180 steps of work and a span of 132. The compiled
  program there takes, here: 0.438 s on one core, 1.09 ns for each step
  of `S.time(0)`; 0.094 s on 16 threads, 3.74 ns for each of the
  25165947 steps of `S.time(15)`. No other program's steps were counted:
  `S.eval` is too slow to count them (pow2 at n = 3 takes it a minute),
  and their steps do not grow by a formula I checked. A U32 or Nat
  operation that Base spells out in hundreds of steps is one machine
  instruction here, so such programs are far under the bound.
- **The size past which every core beats one core**: between 2^8 and
  2^12 leaves of `tree` (1e6 to 1.7e7 loop steps): at 2^8 both take the
  process's floor (0.004 s here), at 2^12 it is 0.005 s against 0.024 s.
  Not narrowed further. (Numbers of 12-05, before the CPU lanes were
  rewritten; not measured again.)
- **The size past which the GPU beats every core, on the box**: where
  every core needs more than about 0.07 s. The GPU lane takes 0.058 to
  0.080 s for anything small, 0.044 to 0.110 s of it the card's start.
  With the third rental's two cores that is: on `tree` between 2^16
  leaves (GPU 0.064 s, every core 0.007 s) and 2^20 (0.066, 0.073); on
  `collatz` between 2^18 numbers (0.079, 0.029) and 2^22 (0.080,
  0.498); on `pow2` between n = 22 (0.060, 0.011) and 26 (0.058,
  0.133); on ana's matrix product between 512 x 512 (0.107, 0.072) and
  1024 (0.230, 1.101). Sizes in between were not run. (In the second
  rental the lane took 0.24 to 0.47 s, 0.21 to 0.27 s of it start, and
  "every core" was six slower ones: the GPU won from `tree` 2^24,
  `collatz` 2^26, `pow2` 30 and the product at 1024.)

## Each measured law

**Same as Bend.** `impl/test/run.sh`: of 45 cases, 45 agree: 19 give
upstream's answer byte for byte, 26 are refused by both (a type error, an
unknown name, a hole, a number with no type, a match out of order or
after a let, a helper calling an unfilled law, a recursion that does not
shrink (`no_loop` and `no_sh1` to `no_sh8`, one a proof of `Empty`: NOTES.md, "The shrink
rule is upstream's"), a plain variable used twice; an import whose path has a name
that is not plain, goes up past its head, does not end in `.bend`, has
no name after it, or names no file). Refusals agree only in their first
line (`SOME PROOFS FAIL`); the rest of the message differs. A lowered
program: one case (`impl/test/f64.bend`): `bendbis lower` of it is
accepted by upstream and answers there what the original answers here.
The 26 programs sent to the box: upstream's own binary, here and on
the box, in each of its three lanes, answers on each what bendbis's
one-core binary answers. F32 and arrays (`impl/test/f32.sh`): 7
programs, among them ana's matrix product and `test/f32/bang.bend`,
give upstream's bytes on one thread, on every thread and with the
device's code on one core. Not covered: anything in
`NOTES.md`'s "Known wrong or missing".

**Checks itself.** `bendbis impl/Bend.bend --check-only`: `ALL PROOFS
CHECK` (the reader, the elaborator, the checker and all they import);
so for `impl/Gpu.bend` (with `Compile.bend`). `bendbis PROOF.bend
--check-only`: `SOME PROOFS FAIL`, `14 TODOs found`, which is what
upstream says of it (14 laws are open); no def of it is refused.
`impl/Main.bend` is not checked by bendbis: it uses effects that are out.

**F64 is the machine's double.** Not measured. Only `neg abs is_nan`, the
comparisons and `from_u32` exist; six values were compared by eye with
their IEEE bit patterns (`impl/test/f64.bend`). No arithmetic.

**No leak.** `OUT --cells` on `loop`, `pow2`, `tree`, at 1 and 16
threads: cells taken = cells freed every time (9000168, 201326620,
262177 words). These mains are `IO(Unit)`: nothing is left. The GPU
lane takes no cell: its tables are outside the count. Not so for
arrays: an array's handle is never given back (`NOTES.md`, "Known
wrong or missing"), so the law fails on any program with an array.

**A def answers what the calculus says, wherever it runs** (the laws
`one`, `many`, `gpu`, as far as a run can show them). `impl/test/calc.sh`,
here: on `add`, `sum`, `walk`, `pow2` and `forks` (`impl/test/calc/`),
`Spec.bend`'s `eval` answers 5, 16, 28, 8 and True on one lane and on
every lane, and bendbis's binary prints the same on one core, on every
core and with the device's code. On the box `sum`, `walk` and `pow2`
gave the same on the GTX 1080 (4, 2 and 4 tasks on the device; the two
trees were run with `--gpu-lanes 4`, since with the default the host
expands all of so small a tree); `add` gave the same with no task on
the device (in the first rental it had 1); the third rental gave the
same. For the 23 larger programs
the calculus's answer is not known (too slow): there the GPU lane,
every core and one core of the box, one core here and upstream's
binary in its three lanes on the box all agree.

**GPU, then every core, then one core.** On the box, third rental
(12-06, `4c8aefe`), wall seconds, best of 5 runs (of 3 where the first
run takes over 3 s, one run over 10 s); from
`impl/test/gpu/REPORT-gtx1080-3.txt`. "Every core" is 2 threads, the
container's share. The second rental's table (`REPORT-gtx1080-2.txt`,
`ee08ad7`, six threads of a slower Xeon) had GPU times of 0.24 to 0.47 s
on the same card: its lane started the card through CUDA's runtime
library; this one does by the driver's own calls.

| program | GPU lane | every core (2) | one core | in that order? |
|---|---|---|---|---|
| `tree`, 2^8 leaves | 0.064 | 0.002 | 0.003 | no |
| `tree`, 2^12 | 0.059 | 0.003 | 0.003 | no |
| `tree`, 2^16 | 0.064 | 0.007 | 0.011 | no |
| `tree`, 2^20 | 0.066 | 0.073 | 0.143 | yes, by 10% |
| `tree`, 2^22 | 0.068 | 0.293 | 0.565 | yes |
| `tree`, 2^24 | 0.067 | 1.174 | 2.253 | yes |
| `collatz`, 2^14 numbers | 0.075 | 0.006 | 0.007 | no |
| `collatz`, 2^18 | 0.079 | 0.029 | 0.050 | no |
| `collatz`, 2^22 | 0.080 | 0.498 | 0.845 | yes |
| `collatz`, 2^26 | 0.154 | 8.101 | 16.384 | yes |
| `pow2`, n = 22 | 0.060 | 0.011 | 0.020 | no |
| `pow2`, n = 26 | 0.058 | 0.133 | 0.280 | yes |
| `pow2`, n = 30 | 0.075 | 2.159 | 4.447 | yes |
| `mix`, 3^7 leaves | 0.062 | 0.004 | 0.005 | no |
| `mix`, 3^10 | 0.077 | 0.043 | 0.083 | no |
| `two` | 0.064 | 0.003 | 0.002 | no |
| `threads` (a `!` from a second thread) | 0.095 | 0.032 | 0.032 | no |
| `bang` (F32, records, pairs, arrays; 4 `!`) | 0.077 | 0.004 | 0.004 | no |
| `gemm_cases` (ana's product, 10 small cases) | 0.064 | 0.003 | 0.003 | no |
| `gemmf`, 256 x 256 (ana's product, F32) | 0.076 | 0.011 | 0.018 | no |
| `gemmf`, 512 | 0.107 | 0.072 | 0.137 | no |
| `gemmf`, 1024 | 0.230 | 1.101 | 1.971 | yes |
| `gemmf`, 2048 | 0.211 | 2.908 | 5.499 | yes |

So: the order holds on this box where every core needs more than about
0.07 s; under that the GPU is last. What these numbers are, and are
not:

- The GPU lane's time on a small program is nearly all the card's
  start: 44 to 110 ms in each process at a program's first run, 46 to
  75 ms at a later one (the lane's own count, `--gpu-stats`). Its
  parts, over the 26 programs' later runs: opening the device's file
  and the driver's library 1.2 to 1.8 ms, `cuInit` 7 to 15 ms, the
  context 35 to 62 ms, loading the device's file 0.1 to 0.7 ms, a
  lane's stack 1.9 to 3.0 ms. The context is the part to shorten, and
  the one thing found that shortens it is asked for already: one queue
  to the card (`CUDA_DEVICE_MAX_CONNECTIONS=1`, as upstream's runtime
  sets it). With 8 the context took 88 to 98 ms and the whole run
  0.131 to 0.146 s; with 32, 266 to 270 ms and 0.34 to 0.37 s (the
  report's "the card's start", on `pow2` 22, `tree` 2^16 and `gemmf`
  256). A stack of 1 KB or 64 KB a lane, or the driver loading the
  code eagerly, changed the run by 22 ms at most and not the same way
  on the three programs (64 KB: +22, +12 and -5 ms): within what
  two runs of the same thing differ by on this box.
- The second rental's lane spent 0.21 to 0.27 s on its start, on the
  same model of card under the same driver, through CUDA's runtime
  library. The two were not run on one box: the old lane's files were
  not in the third bundle. So "the start went from 0.21-0.27 s to
  0.05-0.11 s" compares two boxes; upstream's own GPU lane, which
  was on both, took 0.11 to 0.14 s for a small program on the second
  and 0.069 to 0.082 s on the third.
- A first run compiles nothing now. In the second rental the first run
  on the box of each program with arrays took 2.8 to 2.9 s on the
  device. I take that to have been the driver compiling CUDA's portable
  code (that lane's file had no machine code for this card's family):
  with the family's machine code in the file there is no such wait,
  loading it took 0.6 to
  0.8 ms at those programs' first runs and their first rounds 0.1 to
  16 ms (61 ms for `gemmf` 2048, whose one round that is).
- The device's own time: 0.2 to 0.8 ms for the small programs, 0.7 ms
  for `tree` at 2^22 leaves, 4.6 to 6.3 ms for `collatz` at 2^22
  numbers, 76 to 97 ms at 2^26, 3 to 61 ms for `gemmf` 256 to 2048.
  (In the second rental the small programs' device time was 18 to 30
  ms: CUDA's runtime library loading the code at the first launch, I
  take it; not checked.)
- On `tree` the device does not do 4096 steps a leaf (its compiler folds
  them), and on `pow2` the two equal calls become one: on those two the
  GPU's time is not for the work the CPU lanes did. `collatz` and
  `gemmf` are the fair ones.
- Two threads of a 2013 i3 is a very small "every core": a machine
  with more cores moves every threshold up.
- `mix` loses at both sizes: its joins are tasks, a round a level.
- `threads` is a `!` taken by a second thread of the program after the
  first thread started the card: all three of its `!` calls ran on the
  card, no round failed.
- On the card all 26 programs with a task give the answers of one core
  here and of upstream's binary, as in the second rental.
- `calc_add` is not on the device: its `!` expands to no task (the
  box's line says NO GPU; with the first rental it was 1 task). Not
  looked into.

Lanes, on the box: wall seconds (and the device's own milliseconds) by
`--gpu-lanes`:

| lanes | `tree`, 2^22 | `collatz`, 2^22 |
|---|---|---|
| 256 | 0.068 (6.5 ms) | 0.226 (167.0 ms) |
| 1024 | 0.067 (1.8 ms) | 0.111 (42.2 ms) |
| 4096 | 0.063 (0.6 ms) | 0.076 (10.9 ms) |
| 16384 | 0.062 (0.6 ms) | 0.068 (4.6 ms) |
| 65536 | 0.075 (1.2 ms) | 0.079 (4.8 ms) |
| 262144 | 0.108 (2.5 ms) | 0.135 (6.3 ms) |
| 1048576 | 0.255 (8.2 ms) | 0.358 (13.3 ms) |

16384, the default, is the best on both, as on the second rental's box.


**Faster than what there was.** Against upstream `bend` 2.0.40 (bendbis
`master` was not available to this build, so nothing is said of it).
The answer is: **on the CPU here, yes on 32 rows of 34; on the box's
CPU, on 35 rows of 54, level on 18 and over on one; on the GPU, on 23
rows of 26, and not on ana's matrix product past 256** (the fourth
rental, below; the paragraphs between are the third's, as they were
written).

Here (olimpo), `impl/test/lanes.sh`: each program built by
both, same bytes of output required, best wall time of 20 runs under
50 ms, 5 under 3 s; no wrapper around the timed process. "x" is
upstream's time over bendbis's. The table is `ee08ad7`'s; at `4c8aefe`
(the CPU lanes' code is the same) the script gave 32 won, 2 lost
(`mix` 3^7 on both, ties), wrong 0; at `3db3f6f`, 32 won, 2 lost (`collatz` 2^22 on 16 threads, 0.0564 against 0.0535; `mix` 3^7 on one thread, a tie), wrong 0.

| program | 1 thread: bendbis, upstream, x | 16 threads: bendbis, upstream, x |
|---|---|---|
| `loop` | 0.142, 0.169, 1.19 | 0.145, 0.167, 1.15 |
| `pow2` 22 | 0.0156, 0.0230, 1.47 | 0.0048, 0.0054, 1.13 |
| `pow2` 26 | 0.208, 0.332, 1.60 | 0.0229, 0.0395, 1.72 |
| `tree` 2^16 | 0.0103, 0.0346, 3.36 | 0.0036, 0.0051, 1.42 |
| `tree` 2^20 | 0.124, 0.520, 4.19 | 0.0128, 0.0398, 3.11 |
| `collatz` 2^18 | 0.0278, 0.0302, 1.09 | 0.0056, 0.0054, **0.96** |
| `collatz` 2^22 | 0.497, 0.532, 1.07 | 0.0502, 0.0541, 1.08 |
| `mix` 3^7 | 0.0046, 0.0046, **1.00** | 0.0030, 0.0030, **1.00** |
| `mix` 3^10 | 0.0593, 0.0611, 1.03 | 0.0086, 0.0087, 1.01 |
| `gemm` 7 (U32 records) | 0.0175, 0.0440, 2.51 | 0.0050, 0.0080, 1.60 |
| `gemm` 8 | 0.123, 0.338, 2.75 | 0.0174, 0.0435, 2.50 |
| `gemm8` 7 | 0.0143, 0.0353, 2.47 | 0.0045, 0.0072, 1.60 |
| `gemm8` 8 | 0.0951, 0.264, 2.78 | 0.0149, 0.0381, 2.56 |
| `scan` 14 | 0.0151, 0.0353, 2.34 | 0.0047, 0.0073, 1.55 |
| `scan` 18 | 0.209, 0.528, 2.53 | 0.0288, 0.0735, 2.55 |
| `gemmf` 512 (ana's product, F32) | 0.0568, 0.0725, 1.28 | 0.0129, 0.0133, 1.03 |
| `gemmf` 1024 | 0.417, 0.628, 1.51 | 0.0793, 0.1008, 1.27 |

Won 31, lost 3 (bold), wrong 0. The three lost rows are ties to the
digits kept or 4% (a row is won only if strictly under); an earlier
run of the same script the same day gave 33 to 3: rows within 5% of 1
are not settled by these runs. The rows of `gemmf` are with
`-march=native`, which bendbis gives clang and upstream does not;
with `BENDBIS_PORTABLE=1` bendbis loses them by 4 to 13% (`NOTES.md`).

On the box, `box.sh` at `4c8aefe` (third rental), 27 programs, each
lane against upstream's own binary of the same program run there;
answers the same in all 80 rows (and no GPU row for `calc_add`, which
gives the lane no task):

| lane | bendbis under upstream | over or equal |
|---|---|---|
| one core | 13 | 14 |
| every core (2) | 14 | 13 |
| GPU | 20 | 6 |

- One core and every core: won on `tree` 2^16 to 2^24 (upstream takes
  3.1 to 4.6 times as long), `pow2` (1.4 to 1.6 times), `threads`
  (3.7), `gemmf` 512 to 2048 (1.04 to 1.15), and narrowly (2 to 5%) on
  one row each of `collatz` 2^22, 2^26 and `mix` 3^10. Lost on the ten
  programs that take under 10 ms, on both lanes (mostly 0.003 to 0.004
  s against upstream's 0.002); on `collatz` 2^18 (4 to 6%); on one row
  each of `collatz` 2^22 (10%), 2^26 (1%) and `mix` 3^10 (5%); and, as
  ties, on `tree` 2^12 and `gemmf` 256.
- This time the comparison is even-handed: both compilers' binaries
  were built here by the same clang for any x86-64 and run there under
  the same libc. `gemmf`, which the second rental's box lost by 1.6 to
  2.5 times (its clang 14 had built bendbis's binary there), is won.
- The millisecond or two that every short program loses is bendbis's
  start on that box (here the same binary's start is under upstream's:
  0.76 ms against 1.23 ms for `bang`, `NOTES.md`). What it is was not
  looked into there. Looked into here since, on two of this machine's
  cores (`taskset -c 0,1`), the bundle's binaries under the bundle's
  loader, 300 runs each in turn, least and median, ms:

  | | upstream | bendbis then, `--threads 2` | bendbis then, as it started | bendbis now |
  |---|---|---|---|---|
  | `calc_add` | 1.22, 1.42 | 1.52, 1.77 | 1.52, 2.13 | 1.29, 1.49 |
  | `calc_walk` | 1.25, 1.46 | 1.50, 1.79 | 1.50, 2.19 | 1.30, 1.51 |
  | `tree` 2^8 | 1.35, 1.56 | 1.48, 1.80 | 1.53, 2.36 | 1.31, 1.53 |
  | `two` | 1.37, 1.58 | 1.53, 1.79 | 1.57, 2.82 | 1.31, 1.54 |
  | `bang` | 1.38, 1.55 | 1.46, 1.73 | 1.48, 2.41 | 1.36, 1.52 |
  | `collatz` 2^14 | 2.03, 2.16 | 2.13, 2.32 | 2.21, 3.26 | 1.95, 2.14 |
  | `mix` 3^7 | 2.45, 2.68 | 2.55, 2.83 | 2.66, 3.70 | 2.38, 2.60 |

  (1.2 ms of each is the run of any program: `true` under the same
  loader.) Two things, each measured apart on `calc_add`: the huge
  pages asked for under the stack and the heap, which a short program
  pays for at its first touch of each (the median 2.6 ms with them,
  1.7 without, there with 16 threads on the 2 cores), and a thread
  made for every core of the machine where the process is given two
  (with one thread and no huge page asked for: upstream's time). Now
  the 2 MB a thread uses first of its stack and of its heap are in
  small pages, and the threads are as many as the cores the process
  may run on (`rt/runtime.c`, `big_map`, `rt_args`). What is left
  over upstream on a program that does nothing, 0.05 to 0.08 ms here,
  is the program's own thread and the other core's (upstream makes
  none until it forks); on every core of this machine the same
  binaries: `calc_add` 0.81, 0.91 against upstream's 0.74, 0.81, the
  six others under upstream's least time by 0.3 to 0.7 ms. Longer programs (the
  bundle's `tree` to 2^24, `collatz` to 2^22, `gemmf` 512, `mix`
  3^10) are not slower than they were, on one core or on all. Not run
  on the box.
- GPU: for a small program bendbis's lane takes 0.059 to 0.079 s and
  upstream's 0.069 to 0.082 s; bendbis is under on 20 rows, by 3 to
  24% on the small ones and by up to 12 times where there is work
  (`tree` 2^24: 0.067 against 0.858; `pow2` 30: 0.075 against 0.373;
  `collatz` 2^26: 0.154 against 0.447). In the second rental it was
  under on 4 rows of 25.
- The 6 rows lost: `calc_walk` (0.074 against 0.069), `collatz` 2^18
  (0.079, 0.075) and `mix` 3^10 (0.077, 0.071), all within what the
  start varies by from run to run; and ana's matrix product, which is
  not: 512 (0.107 against 0.089), 1024 (0.230 against 0.110) and 2048
  (0.211 against 0.165). At 1024 the lane's own count gives the card's
  start 60 ms, the device 39 ms, the array to the card and back 26 ms:
  about 105 ms of the 230 are the host's, not split further (the
  program making its matrices, the expansion of 65536 tasks in 4
  rounds, their answers kept in a table). Upstream keeps its heap in
  memory the card shares (its guide says so; `cuMemAllocManaged` in
  the C it emits) and copies nothing. Not acted on. Since then (not
  run on a card): the host's 105 ms were mostly each task's room, the
  widest def's 81 words of arguments and 65 of answer for every task;
  with each task at its own def's words, here, on the device's code on
  one core, the host's part is 24 ms at 1024 (it was 105), 8 at 512
  (35), 21 at 2048 (72). `NOTES.md` says how.

Checking and building, here, `impl/test/measure.sh` (under the wrapper,
15 to 25 ms in every number):

| | bendbis | upstream |
|---|---|---|
| check `cases/ok_d.bend` (hello) | 0.118 | 0.304 |
| check `Spec.bend` | 0.152 | 0.349 |
| check `impl/Bend.bend` | 1.379 | 0.456 |
| check `PROOF.bend` | 1.472 | 0.416 |
| build `pow2` (`-o`) | 0.400 | 0.843 |

Checking is faster on small files (the start-up) and 3 to 3.5 times
slower on large ones. Building is faster.

So the law ("faster than upstream") holds for none of the three lanes
on every row: one core and every core hold here on all but ties, and
on the box on every program long enough to time but a few within 10%,
and fail on the box by a millisecond or two on every short one; the
GPU lane holds on 20 rows of 26 and fails on ana's matrix product from
512 up. What would have to change is in `NOTES.md` ("What the box
said, 12-06").

**The fourth rental** (12-06, `3db3f6f`: the same kind of box as the
third, a GTX 1080 with two cores of a Core i3-4130;
`impl/test/gpu/REPORT-gtx1080-4.txt`): the two changes made here after
the third rental, on the card and on the box. All 27 programs give one
answer on every lane, upstream's binaries the same; no round failed.
Rows where bendbis's time is under upstream's, level with it to the
millisecond the script keeps, and over it:

| lane | third rental: under, over or level | fourth: under, level, over |
|---|---|---|
| one core | 13, 14 | 15, 11, 1 |
| every core (2 threads) | 14, 13 | 20, 7, 0 |
| GPU | 20, 6 | 23, 0, 3 |

- The short programs: the 11 and 7 level rows are programs of 2 to 5
  ms (and, on one core, `gemmf` 256 at 18 ms), where the third rental
  had bendbis a millisecond or two over
  (`calc_add` 0.004 against 0.002 on one core then; 0.002 and 0.002
  now). The script's times have three decimals, so "level" is all it
  can say of them. The one row over is `mix` 3^10 on one core, 0.083
  against 0.079, as in the third rental.
- The GPU lane on ana's matrix product, bendbis against upstream, and
  the third rental's in brackets: 512, 0.080 against 0.076 (0.107,
  0.089); 1024, 0.154 against 0.103 (0.230, 0.110); 2048, 0.181 against
  0.164 (0.211, 0.165). Still behind at each, by 1.05, 1.5 and 1.1
  times (it was 1.2, 2.1 and 1.3). At 1024 the lane's own count now
  says: the card's start 52 ms, the device 25 to 26 ms (it was 39), the
  arrays to the card and back 44 ms, the expansions 17 to 18 ms and
  the answers kept 11 ms. The arrays' 44 ms were 26 in the third
  rental's count: why is not known.
- The other 23 GPU rows are under upstream's: the small programs at
  0.057 to 0.064 s against 0.065 to 0.077, and where there is work
  `tree` 2^24 0.064 against 0.843, `pow2` 30 0.058 against 0.358,
  `collatz` 2^26 0.334 against 0.436, `collatz` 2^22 0.079 against
  0.096. The three rows lost last time within the start's noise
  (`calc_walk`, `collatz` 2^18, `mix` 3^10) are under now, by 5 to 12%;
  the start is 43 to 63 ms, 33 to 49 of it the context.
- GPU, then every core, then one core holds on 9 programs of 26
  (`tree` 2^20 to 2^24, `pow2` 26 and 30, `collatz` 2^22 and 2^26,
  `gemmf` 1024 and 2048); on the others the GPU lane's 0.06 s start is
  more than the work.

So "faster than upstream" still holds for no lane on every row: it
fails on the GPU for ana's matrix product from 512 up, on one core for
`mix` 3^10, and is not shown for the programs of a few milliseconds,
which the script cannot tell apart on the box.

**The fifth rental** (12-06, `b555cf0`, `47a9577` and the commit after
it: a GTX 1080 again, with 14 cores of a Xeon E5-2680 v4, so its times
do not stand beside the fourth's;
`impl/test/gpu/REPORT-gtx1080-5.txt`, `-5-first.txt`, `-5-ab.txt`):
the device keeping big arrays, answers found by their place, the card
started when the program starts. All 28 programs (the 27 and
`keep`) give one answer on every lane, upstream's binaries the same;
no round failed. On this box the card's start is 85 to 125 ms of every
GPU run, both compilers', and it varies by 20 ms from one run to the
next: `box.sh`'s best of 5 does not settle a row within 10%. So each
program was also run 15 or 21 times, bendbis's binary and upstream's in
turn, and the medians compared (`test/gpu/ab2.sh`, three series, one a
bundle).

| GPU lane, upstream's median over bendbis's | `b555cf0` | `47a9577` | the last bundle |
|---|---|---|---|
| 1.05 or more | 21 | 25 | 17 |
| 0.96 to 1.04 | 6 | 2 | 8 |
| 0.95 or less | 1 (`calc_pow2`) | 1 (`keep`) | 3 (`calc_add`, `calc_walk`, `keep`) |

- Ana's matrix product, upstream's median over bendbis's in the three
  series: 256, 1.04, 1.06, 1.06; 512, 0.99, 1.12, 1.05; 1024, 1.00,
  1.01, 1.00; 2048, 1.14, 1.07, 1.17. Level at 1024, ahead at 2048,
  level or ahead at 256 and 512: behind at none, where the fourth
  rental (another box) had it behind at 512, 1024 and 2048. By
  `box.sh`'s best of 5 (`47a9577`): 0.117 against 0.142, 0.130 against
  0.138, 0.163 against 0.181, 0.216 against 0.231.
- What the arrays kept on the device are worth, by the same binary with
  `BENDBIS_GPU_KEEP=0` (`ab.sh`, medians of 15, four series): at 1024,
  19 to 43 ms of 172 to 196 (the lane's count: the arrays 36 ms
  copied whole at each call, 9 kept, of which 3.5 to 4.9 are the two
  chunks the host reads back); at 2048, 32 to 35 ms of 215 to 224 in
  three series and 2 in the one of `47a9577`, which read back 28 MB
  where the program touches 16 (four chunks at most a touch since); at
  512, 1 to 8.
- The card started when the program starts: at 2048, where the program
  fills its matrices for 30 ms first, 13 to 24 ms under the same binary
  with `BENDBIS_GPU_EARLY=0` in each of the four series; at 1024, from
  5 ms under to 10 over; at 512, 8 to 16 ms over while it was begun
  before the threads were made (three series), 2 over once it was begun
  after them (one series). So it is shown to help at 2048 only.
- A chunk read back at a touch costs 1.3 to 2.4 ms on this box (0.3 on
  olimpo): the device's copy to the host, 2 MB at about 1.3 GB/s. So
  `keep`, which goes between the host and the device five times, is
  behind upstream's, whose memory the card shares: 0.98 in the first
  series (its array was 8 MB then), 0.85 and 0.81 in the others (16
  MB): bendbis's median 1.18 and 1.23 times upstream's.
- The rows of 0.95 or less other than `keep` are short programs (0.11
  to 0.12 s, all of it the card's start) and are 1.03 to 1.12 in the
  other series: not told apart from upstream's on this box.
- The CPU lanes (`box.sh`, `47a9577`), bendbis's time under upstream's,
  level to the millisecond, over: one core 19, 7, 2; every core (14
  threads) 24, 3, 1. Over: `mix` 3^10, on one core 0.115 against 0.082
  (it was 0.083 against 0.079 on the fourth rental's Core i3, and is
  level on olimpo: not looked into) and on every core 0.011 against
  0.010; `bang` on one core, 0.003 against 0.002.

So "faster than upstream" still holds for no lane on every row: on the
GPU, ana's product at 1024 is level, `keep` is behind, and the short
programs are within the start's noise; on one core `mix` 3^10 is 1.4
times behind on this box.

**The model is real.** See the first constant: 1.09 ns and 3.74 ns a
step on the one program whose steps were counted; 10 ns stated. (Those
two are of 12-05, before the CPU lanes were rewritten; not measured
again. `pow2` 26, which is that program's shape, now takes 0.208 s on
one thread here and 0.023 s on 16.)
