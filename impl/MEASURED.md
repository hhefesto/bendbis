# The measured laws, on this branch's own programs

Two machines:

- **here** (olimpo): AMD Ryzen 7 3700X, 8 cores / 16 threads, Linux;
  clang 21.1.8; upstream `bend` 2.0.40 (the flake's). Its GPU is an AMD
  RX 580: nothing was run on it.
- **the box**: one rented machine, for 14.1 minutes (`GPU-RENT.md`):
  NVIDIA GeForce GTX 1080 (8 GB, driver 580.196.07), Xeon E5-2620 v3 at
  2.4 GHz of which the container could use 6 threads' worth, nvcc 12.4,
  clang 14. The GPU lane was run there and nowhere else.

Commands (from the root of the branch, `clang` on `PATH`, e.g. inside
`nix develop`). Every process they start is under `impl/lim.sh` (a
memory cap and a time limit), which costs about 15 ms a run:

    impl/build.sh                 # builds impl/bin/bendbis
    impl/test/run.sh              # Same as Bend, 24 cases
    impl/test/measure.sh          # the CPU timings here (best wall time of 5)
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
  Not narrowed further.
- **The size past which the GPU beats every core, on the box**: where
  every core needs more than about a quarter of a second. The GPU lane
  takes 0.22 to 0.32 s whatever the size measured, 0.2 s of it CUDA's
  start. On `tree` that is between 2^16 leaves (GPU 0.229 s, every core
  0.096 s) and 2^20 (0.241 s, 1.437 s); on `collatz` between 2^18
  numbers (0.258, 0.027) and 2^22 (0.216, 0.385); on `pow2` between n =
  22 (0.224, 0.029) and 26 (0.216, 0.351). Sizes in between were not
  run.

## Each measured law

**Same as Bend.** `impl/test/run.sh`: of 24 cases, 24 agree: 13 give
upstream's answer byte for byte, 11 are refused by both (a type error, an
unknown name, a hole, a number with no type, a match out of order or
after a let, a helper calling an unfilled law, a recursion that does not
shrink, a plain variable used twice). Refusals agree only in their first
line (`SOME PROOFS FAIL`); the rest of the message differs. A lowered
program: one case (`impl/test/f64.bend`): `bendbis lower` of it is
accepted by upstream and answers there what the original answers here.
The 20 programs sent to the box: upstream's own binary, here, answers
on each what bendbis's one-core binary answers. Not covered: anything in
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
lane takes no cell: its values are numbers, and its tables are outside
the count.

**A def answers what the calculus says, wherever it runs** (the laws
`one`, `many`, `gpu`, as far as a run can show them). `impl/test/calc.sh`,
here: on `add`, `sum`, `walk`, `pow2` and `forks` (`impl/test/calc/`),
`Spec.bend`'s `eval` answers 5, 16, 28, 8 and True on one lane and on
every lane, and bendbis's binary prints the same on one core, on every
core and with the device's code. On the box the first four gave the
same on the GTX 1080 (1, 4, 2 and 4 tasks on the device; the two trees
were run with `--gpu-lanes 4`, since with the default the host expands
all of so small a tree). For the 16 larger programs the calculus's
answer is not known (too slow): there the GPU lane, every core and one
core of the box, one core here and upstream's binary here all agree.

**GPU, then every core, then one core.** On the box, wall seconds, best
of 5 runs (of 3 where a run takes over 3 s, one run over 10 s); from
`impl/test/gpu/REPORT-gtx1080.txt`. "Every core" is 6 threads, the
container's share.

| program | GPU lane | every core (6) | one core | in that order? |
|---|---|---|---|---|
| `tree`, 2^8 leaves | 0.238 | 0.004 | 0.006 | no |
| `tree`, 2^12 | 0.215 | 0.010 | 0.035 | no |
| `tree`, 2^16 | 0.229 | 0.096 | 0.477 | no |
| `tree`, 2^20 | 0.241 | 1.437 | 7.468 | yes |
| `tree`, 2^22 | 0.225 | 5.781 | 30.213 | yes |
| `tree`, 2^24 | 0.232 | 23.074 | 120.136 | yes |
| `collatz`, 2^14 numbers | 0.234 | 0.005 | 0.009 | no |
| `collatz`, 2^18 | 0.258 | 0.027 | 0.136 | no |
| `collatz`, 2^22 | 0.216 | 0.385 | 1.958 | yes |
| `collatz`, 2^26 | 0.315 | 7.156 | 36.216 | yes |
| `pow2`, n = 22 | 0.224 | 0.029 | 0.050 | no |
| `pow2`, n = 26 | 0.216 | 0.351 | 0.627 | yes |
| `pow2`, n = 30 | 0.221 | 5.433 | 10.622 | yes |
| `mix`, 3^7 leaves | 0.234 | 0.004 | 0.009 | no |
| `mix`, 3^10 | 0.226 | 0.031 | 0.144 | no |
| `two` | 0.239 | 0.004 | 0.006 | no |

So: past the size stated above the order holds, on this box; under it
the GPU is last, behind one core too. What these numbers are, and are
not:

- The GPU lane's time is nearly all start: about 0.2 s for CUDA in each
  process, and about 40 ms more on the device in a program's first run
  on the box than in its later ones. The device's own time in a later
  run is 1.6 ms for `tree` at 2^22 leaves and 5.3 ms for `collatz` at
  2^22 numbers (below).
- On `tree` the device does not do 4096 steps a leaf: its compiler folds
  `x * a + c` 32 steps into one multiplication and one addition (so the
  PTX reads that nvcc 12.9 writes for it here; the box's nvcc was 12.4,
  and its output was not read; the times say the same), which it can
  because the device's words are untagged. On `pow2` the two equal calls
  become one (the device's code on one core of the box runs n = 30 in
  0.071 s; on the device the three sizes take the same 17 to 21 ms). So
  on those two the GPU's time is not for the work the CPU lanes did.
  `collatz` is the fair one: its lanes do every step, and there the
  device takes about 0.1 s for what one core of the box takes 36 s.
- The CPU lanes are this implementation's, which keep numbers tagged and
  are slower than upstream's (below). A better CPU lane would move the
  size, not the order at 2^24.
- Six threads of a 2015 Xeon is a small "every core". Here, on 16
  threads, every core takes 1.5 s for `tree` at 2^22 and 6.0 s at 2^24;
  that is another machine, so it says nothing of the order, only that
  the box's CPU is the slow side.
- `mix` loses at both sizes: its joins are tasks, so it takes a round a
  level (8 and 10 rounds, each a kernel start and two copies).
- Upstream's GPU lane was not run: nothing of upstream went to the box.

Lanes, on the box: wall seconds (and, of a later run, the device's own
milliseconds) by `--gpu-lanes`:

| lanes | `tree`, 2^22 | `collatz`, 2^22 |
|---|---|---|
| 256 | 0.273 (33.0 ms) | 0.399 (206.0 ms) |
| 1024 | 0.256 (8.7 ms) | 0.267 (44.7 ms) |
| 4096 | 0.235 (2.6 ms) | 0.253 (11.8 ms) |
| 16384 | 0.224 (1.6 ms) | 0.244 (5.3 ms) |
| 65536 | 0.254 (1.8 ms) | 0.254 (6.5 ms) |
| 262144 | 0.268 (3.9 ms) | 0.343 (9.1 ms) |
| 1048576 | 0.530 (14.6 ms) | 0.659 (19.9 ms) |

16384, the default, is the best of these on both; past it the host's
expansion and the copies cost more than the lanes give.

Every core against one core, here, seconds (`impl/test/measure.sh`):

| program | 1 thread | 16 threads |
|---|---|---|
| `tree` | 0.346 | 0.040 |
| `pow2` | 0.471 | 0.109 |
| `loop` (no fork) | 0.303 | 0.302 |

**Faster than what there was.** Against upstream `bend`, here (bendbis
`master` was not available to this build, so nothing is said of it; the
GPU lanes were not compared, see above):

| | bendbis | upstream |
|---|---|---|
| check `cases/ok_d.bend` (hello) | 0.099 | 0.296 |
| check `Spec.bend` | 0.136 | 0.317 |
| check `impl/Bend.bend` | 0.995 | 0.441 |
| check `PROOF.bend` | 1.100 | 0.414 |
| build `pow2` (`-o`) | 0.319 | 0.804 |
| run `loop`, 1 thread | 0.303 | 0.182 |
| run `pow2`, 1 thread | 0.471 | 0.335 |
| run `pow2`, 16 threads | 0.109 | 0.057 |
| run `tree`, 1 thread | 0.346 | 0.056 |
| run `tree`, 16 threads | 0.040 | 0.012 |

So: **running on the CPU is slower than upstream on every program
measured** (1.4 to 6 times by this table). The wrapper's 15 to 25 ms is
in every number of it, which flatters the short runs: the same script
before the wrapper (commit `9108c9e`) gave `tree` 0.331 s against 0.033 s
on one thread and 0.024 s against 0.004 s on sixteen, 10 and 6 times.
Checking is faster on small files (the start-up) and slower on large
ones. Building is faster. The law does not hold for the CPU lanes; for
the GPU lane it was not measured.

**The model is real.** See the first constant: 1.09 ns and 3.74 ns a
step on the one program whose steps were counted; 10 ns stated.
