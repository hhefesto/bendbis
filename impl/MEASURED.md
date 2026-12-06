# The measured laws, on this branch's own programs

Two machines:

- **here** (olimpo): AMD Ryzen 7 3700X, 8 cores / 16 threads, Linux;
  clang 21.1.8; upstream `bend` 2.0.40 (the flake's). Its GPU is an AMD
  RX 580: nothing was run on it.
- **the box**: a rented machine, twice (`GPU-RENT.md`: 14.1 minutes
  at `706112d`, 17.4 minutes at `ee08ad7`, both 12-06; two offers, the boxes
  alike, whether one machine is not known):
  NVIDIA GeForce GTX 1080 (8 GB, driver 580.196.07), Xeon E5-2620 v3 at
  2.4 GHz of which the container could use 6 threads' worth, nvcc 12.4,
  clang 14. The GPU lane was run there and nowhere else. Every number
  of the box below is the second rental's unless it says otherwise.

Commands (from the root of the branch, `clang` on `PATH`, e.g. inside
`nix develop`). Every process they start is under `impl/lim.sh` (a
memory cap and a time limit), which costs about 15 ms a run:

    impl/build.sh                 # builds impl/bin/bendbis
    impl/test/run.sh              # Same as Bend, 24 cases
    impl/test/measure.sh          # checking, building, cells (best wall time of 5)
    impl/test/lanes.sh OUT.tsv    # the CPU lanes here against upstream's, 17 programs
    impl/test/f32.sh              # F32 and arrays: upstream's bytes, 7 programs
    impl/test/gate.sh             # the proof gate for the laws proved
    impl/test/calc.sh             # the compiled lanes against Spec.bend's eval, 5 small programs
    impl/test/model.sh            # the calculus's step count against wall time, 1 program
    impl/test/gpu/bundle.sh DIR   # what goes to a machine with a card
    DIR/box.sh > report.txt       # there: build, run, compare, time

Programs: `impl/test/cases/*.bend` (24, small); `impl/test/bench/`:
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
  every core needs more than about 0.3 to 0.5 s. The GPU lane takes
  0.24 to 0.47 s whatever the size measured, 0.21 to 0.27 s of it
  CUDA's start. On `tree` that is between 2^22 leaves (GPU 0.252 s,
  every core 0.129 s) and 2^24 (0.258, 0.472); on `collatz` between
  2^22 numbers (0.252, 0.179) and 2^26 (0.354, 3.318); on `pow2`
  between n = 26 (0.241, 0.071) and 30 (0.260, 0.990); on ana's matrix
  product at about 1024 x 1024 (0.463, 0.485). Sizes in between were
  not run. (With the first rental's slower CPU lanes the sizes were a
  step of the table lower.)

## Each measured law

**Same as Bend.** `impl/test/run.sh`: of 24 cases, 24 agree: 13 give
upstream's answer byte for byte, 11 are refused by both (a type error, an
unknown name, a hole, a number with no type, a match out of order or
after a let, a helper calling an unfilled law, a recursion that does not
shrink, a plain variable used twice). Refusals agree only in their first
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
the device (in the first rental it had 1). For the 22 larger programs
the calculus's answer is not known (too slow): there the GPU lane,
every core and one core of the box, one core here and upstream's
binary in its three lanes on the box all agree.

**GPU, then every core, then one core.** On the box, second rental
(12-06, `ee08ad7`), wall seconds, best of 5 runs (of 3 where the first
run takes over 3 s, one run over 10 s); from
`impl/test/gpu/REPORT-gtx1080-2.txt`. "Every core" is 6 threads, the
container's share. The first rental's table (`REPORT-gtx1080.txt`,
`706112d`) had about the same GPU times (0.22 to 0.32 s) and CPU lanes 2 to 50
times slower: those were the CPU lanes before `02ed574` and `08eedb7`.

| program | GPU lane | every core (6) | one core | in that order? |
|---|---|---|---|---|
| `tree`, 2^8 leaves | 0.255 | 0.005 | 0.005 | no |
| `tree`, 2^12 | 0.244 | 0.005 | 0.006 | no |
| `tree`, 2^16 | 0.251 | 0.007 | 0.017 | no |
| `tree`, 2^20 | 0.259 | 0.036 | 0.203 | no |
| `tree`, 2^22 | 0.252 | 0.129 | 0.620 | no |
| `tree`, 2^24 | 0.258 | 0.472 | 2.443 | yes |
| `collatz`, 2^14 numbers | 0.252 | 0.005 | 0.007 | no |
| `collatz`, 2^18 | 0.259 | 0.016 | 0.060 | no |
| `collatz`, 2^22 | 0.252 | 0.179 | 0.928 | no |
| `collatz`, 2^26 | 0.354 | 3.318 | 17.345 | yes |
| `pow2`, n = 22 | 0.244 | 0.010 | 0.031 | no |
| `pow2`, n = 26 | 0.241 | 0.071 | 0.337 | no |
| `pow2`, n = 30 | 0.260 | 0.990 | 4.958 | yes |
| `mix`, 3^7 leaves | 0.254 | 0.006 | 0.008 | no |
| `mix`, 3^10 | 0.270 | 0.026 | 0.127 | no |
| `two` | 0.251 | 0.005 | 0.005 | no |
| `bang` (F32, records, pairs, arrays; 4 `!`) | 0.239 | 0.005 | 0.005 | no |
| `gemm_cases` (ana's product, 10 small cases) | 0.255 | 0.006 | 0.006 | no |
| `gemmf`, 256 x 256 (ana's product, F32) | 0.291 | 0.016 | 0.054 | no |
| `gemmf`, 512 | 0.320 | 0.074 | 0.334 | no |
| `gemmf`, 1024 | 0.463 | 0.485 | 2.543 | yes, by 5% |
| `gemmf`, 2048 | 0.465 | 1.834 | 8.538 | yes |

So: the order holds on this box only where every core needs more than
about 0.3 to 0.5 s; under that the GPU is last. What these numbers are,
and are not:

- The GPU lane's time is nearly all start: 0.21 to 0.27 s for CUDA in
  each process (the lane's own count; opening `OUT.gpu.so` is in it).
  The device's own time in a later run is 1.0 ms for `tree` at 2^22
  leaves and 4.9 ms for `collatz` at 2^22 numbers (below).
- The first run on the box of each of the five programs with arrays
  (`gemm_cases`, `gemmf_*`) took 2.8 to 2.9 s on the device; their
  later runs are the times in the table (best of 3). I take this to be
  the driver compiling the device's code once and keeping it; not
  checked. A first run costs that.
- On `tree` the device does not do 4096 steps a leaf (its compiler folds
  them), and on `pow2` the two equal calls become one: on those two the
  GPU's time is not for the work the CPU lanes did. `collatz` and
  `gemmf` are the fair ones.
- Six threads of a 2015 Xeon is a small "every core".
- `mix` loses at both sizes: its joins are tasks, a round a level.
- F32, records, pairs and arrays had only been run with the device's
  code on a CPU core before this rental. On the card all 26 programs
  give the answers of one core here and of upstream's binary.
- `calc_add` is not on the device: its `!` expands to no task (the
  box's line says NO GPU; with the first rental it was 1 task). Not
  looked into.

Lanes, on the box: wall seconds (and the device's own milliseconds) by
`--gpu-lanes`:

| lanes | `tree`, 2^22 | `collatz`, 2^22 |
|---|---|---|
| 256 | 0.249 (8.1 ms) | 0.410 (198.5 ms) |
| 1024 | 0.259 (2.3 ms) | 0.287 (43.3 ms) |
| 4096 | 0.253 (1.1 ms) | 0.253 (11.4 ms) |
| 16384 | 0.249 (1.0 ms) | 0.257 (4.9 ms) |
| 65536 | 0.255 (1.4 ms) | 0.264 (6.0 ms) |
| 262144 | 0.300 (2.9 ms) | 0.333 (9.4 ms) |
| 1048576 | 0.543 (13.5 ms) | 0.679 (20.0 ms) |

16384, the default, is the device's best on both.

**Faster than what there was.** Against upstream `bend` 2.0.40 (bendbis
`master` was not available to this build, so nothing is said of it).
The answer is: **on the CPU here, yes on 31 rows of 34; on the box, no
on most rows; on the GPU, no, except on the four largest programs.**

Here (olimpo), `impl/test/lanes.sh` at `ee08ad7`: each program built by
both, same bytes of output required, best wall time of 20 runs under
50 ms, 5 under 3 s; no wrapper around the timed process. "x" is
upstream's time over bendbis's.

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

On the box, `box.sh` at `ee08ad7`, 26 programs, each lane against
upstream's own binary of the same program run there; answers the same
in all 77 rows:

| lane | bendbis under upstream | over or equal |
|---|---|---|
| one core | 11 | 15 |
| every core (6) | 9 | 17 |
| GPU | 4 | 21 |

- One core and every core: won on `tree` 2^16 to 2^24 (upstream takes
  2.0 to 4.5 times as long), `pow2` (1.1 to 1.4 times), `collatz` 2^22
  and 2^26 (1.01 to 1.06). Lost on the programs that take under 10 ms
  (0.005 s against 0.004 s: a millisecond of start, see below), on `mix`
  and `collatz` 2^18 (7 to 13%), and on `gemmf`: bendbis takes 1.6 to
  2.5 times upstream's time there, where here it wins.
- That comparison is not even-handed, and I do not know which way it
  leans: bendbis's binaries were built on the box by its clang 14 with
  `-march=native` (a Haswell), upstream's were built here by clang
  21.1.8 and carried over. `gemmf`'s loss may be clang 14's code for
  the inner loop; not checked. The millisecond of start may be the
  box's libc against the bundle's; not checked either.
- GPU: upstream's GPU lane takes 0.11 to 0.14 s for every small
  program, bendbis's 0.24 to 0.29 s: upstream starts CUDA in about half
  the time. Bendbis wins only where the work outgrows the start:
  `tree` 2^22 (0.252 against 0.309) and 2^24 (0.258 against 0.916),
  `pow2` 30 (0.260 against 0.412), `collatz` 2^26 (0.354 against
  0.496). On `gemmf` upstream's GPU lane is 2.1 to 3.1 times faster at
  every size (2048: 0.213 against 0.465).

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

So the law holds for none of the three lanes as stated ("faster than
upstream"): one core and every core hold here on all but ties and fail
on the box's `gemmf`, `mix` and short programs; the GPU lane fails
wherever CUDA's start is most of the run. What would have to change is
in `NOTES.md` ("What the box said, 12-06").

**The model is real.** See the first constant: 1.09 ns and 3.74 ns a
step on the one program whose steps were counted; 10 ns stated. (Those
two are of 12-05, before the CPU lanes were rewritten; not measured
again. `pow2` 26, which is that program's shape, now takes 0.208 s on
one thread here and 0.023 s on 16.)
