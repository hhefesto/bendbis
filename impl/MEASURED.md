# The measured laws, on this branch's own programs

Machine: AMD Ryzen 7 3700X, 8 cores / 16 threads, Linux; clang 21.1.8;
upstream `bend` 2.0.40 (the flake's). Its GPU is an AMD RX 580: **no GPU
lane was built and nothing was run on a GPU.**

Commands (from the root of the branch, `clang` on `PATH`, e.g. inside
`nix develop`):

    impl/build.sh            # builds impl/bin/bendbis
    impl/test/run.sh         # Same as Bend, 24 cases
    impl/test/measure.sh     # the timings below (best wall time of 5)
    impl/test/gate.sh        # the proof gate for the laws proved

Programs: `impl/test/cases/*.bend` (24, small), `impl/test/bench/`:
`loop` (30M-step Nat loop, a 3M-cell list built and counted), `pow2`
(the guide's `pow2(26n)`: 2^26 forks, no other work), `tree` (65536
leaves of 4096 U32 steps each, under 16 levels of parallel lets).

## Constants

- **Seconds per step of `S.time`: 10 ns, one core, this machine. Stated,
  not measured against `S.time`**: `S.eval` cannot run these programs in
  feasible time (it is unary and re-walks the term each step), so no run
  was counted in the calculus's steps. What supports the number: `pow2`
  makes 2^27 calls, each at least one step, in 0.458 s on one core
  (3.4 ns a call); a U32 or Nat operation that Base spells out in
  hundreds of steps is one machine instruction here.
- **The size past which more lanes win: not determined.** What was
  measured: with leaves of 4096 steps (about 5 µs) 16 threads are 13.8
  times one; with no work at a leaf (`pow2`) 16 threads are 5.3 times
  one; a fork costs about 7 ns when nothing steals it.

## Each measured law

**Same as Bend.** `impl/test/run.sh`: of 24 cases, 24 agree: 13 give
upstream's answer byte for byte, 11 are refused by both (a type error, an
unknown name, a hole, a number with no type, a match out of order or
after a let, a helper calling an unfilled law, a recursion that does not
shrink, a plain variable used twice). Refusals agree only in their first
line (`SOME PROOFS FAIL`); the rest of the message differs. A lowered
program: one case (`impl/test/f64.bend`): `bendbis lower` of it is
accepted by upstream and answers there what the original answers here.
Not covered: anything in `NOTES.md`'s "Known wrong or missing".

**Checks itself.** `bendbis impl/Bend.bend --check-only`: `ALL PROOFS
CHECK` (the reader, the elaborator, the checker and all they import).
`bendbis PROOF.bend --check-only`: `SOME PROOFS FAIL`, `14 TODOs found`,
which is what upstream says of it (14 laws are open); no def of it is
refused. `impl/Main.bend`, `impl/Compile.bend`'s user, is not checked by
bendbis: it uses effects that are out.

**F64 is the machine's double.** Not measured. Only `neg abs is_nan`, the
comparisons and `from_u32` exist; six values were compared by eye with
their IEEE bit patterns (`impl/test/f64.bend`). No arithmetic.

**No leak.** `OUT --cells` on `loop`, `pow2`, `tree`, at 1 and 16
threads: cells taken = cells freed every time (9000168, 201326620,
262177 words). These mains are `IO(Unit)`: nothing is left.

**GPU, then every core, then one core.** GPU: not built, not run.
Every core against one, seconds:

| program | 1 thread | 16 threads |
|---|---|---|
| `tree` | 0.331 | 0.024 |
| `pow2` | 0.458 | 0.086 |
| `loop` (no fork) | 0.296 | 0.294 |

**Faster than what there was.** Against upstream `bend` (bendbis
`master` was not available to this build, so nothing is said of it):

| | bendbis | upstream |
|---|---|---|
| check `cases/ok_d.bend` (hello) | 0.078 | 0.277 |
| check `Spec.bend` | 0.115 | 0.305 |
| check `impl/Bend.bend` | 0.986 | 0.423 |
| check `PROOF.bend` | 1.097 | 0.403 |
| build `pow2` (`-o`) | 0.292 | 0.797 |
| run `loop`, 1 thread | 0.296 | 0.161 |
| run `pow2`, 1 thread | 0.458 | 0.320 |
| run `pow2`, 16 threads | 0.086 | 0.038 |
| run `tree`, 1 thread | 0.331 | 0.033 |
| run `tree`, 16 threads | 0.024 | 0.004 |

So: **running is slower than upstream on every program measured** (1.4
to 10 times; `tree`'s leaf loop keeps its U32 tagged in a 64-bit word,
and clang does not reduce it as it does upstream's). Checking is faster
on small files (the start-up) and slower on large ones. Building is
faster. The law does not hold.

**The model is real.** See the first constant: stated, not measured.
