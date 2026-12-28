# bendbis: design

bendbis is Bend whose implementation is Bend programs: a port of upstream
Bend's `bend2/bend.ts` (the language: parser, theory, checker), then of
`bend2/comp.ts` (the compiler and runtimes) and `bend2/main.ts` (the CLI),
with upstream `bend` as the oracle. It is built to be a good fit for ana,
the user's denotationally specified transformer written in Bend.

Upstream is read-only: `~/src/bend2-upstream` (bendlang/bend at 0e2f38f7,
2026-11-18) on delfos, its tags v2.0.39 and v2.0.40 with it. ana pins the
release 2.0.39 (ana's flake.lock: bendlang/bend 0ba4e5ec, whose flake names
2.0.39), so for ana's files the oracle is 2.0.39, and for upstream's tests it
is HEAD. On all 253 of ana's files the two print the same `--check-only`
output (measured, olimpo, 2026-11-20).

## The order (the user's answer, 2026-11-21: "Both, the checker first")

1. **The checker, exact.** `bendbis FILE --check-only` prints upstream's
   verdict and messages byte for byte, on upstream's tests and on ana's
   tree. Parser first (milestone 1), then the checker (milestone 2).
2. **Then ana's training fast, all in Bend, with no `bulk.c`.** The dense
   trainer's bulk ops become Bend programs that bendbis compiles to the CPU
   and the GPU fast enough to replace `bulk.c` and cuBLAS (milestones 3-6).

## Strictly better than upstream (the user's goal, 2026-11-29)

The user (2026-11-29), of what bendbis did not claim: "All of these
should be tackled", and "I want bendbis to be strictly better than vanilla
bend". Strictly better: everything `bend` does, bendbis does with the same
answer, byte for byte (F stays exact), and some of it better (faster, or
proven), none of it worse. What was missing, and the gate each closes by:

| item | what | the gate |
|---|---|---|
| R | `bendbis FILE [args]`: check, then run `main` (milestone 4). A pure `main` in normal form (bend.ts's `term_snf`, which bendbis already has), then IO: an interpreter of Base's effects over bendbis's own evaluator (`src/Io.bend`), the same scheduler as comp.ts's `io_run` | `gate/runfile.sh`: stdout, stderr and exit code of `bendbis FILE` against `bend FILE`, byte for byte, on upstream's tests |
| V | `--verdict` and `-o X.bendtt`: the elaborated term, safe.ts in Bend, the kernel through `Process.run` (below, "`--verdict` in bendbis") | `-o X.bendtt` byte for byte on every test and law file, then `--verdict`'s output |
| C | `-o X.c`, `-o BIN`: comp.ts's C emitter and its runtime (milestone 5); runs through it, as fast as upstream's binaries | `-o X.c` byte for byte on upstream's tests; the binary's runs against the `#|` lines |
| G | the GPU lane (milestone 6): comp.ts's device dialects | the emitted text byte for byte; runs only on a GPU the user rents |
| S | speed: SimDrive (one def, 3.5M term nodes: 1.40x upstream) and the biggest file on one thread (1.68x) | both at or under upstream's time, same output |
| F | F64's 8 delimiting laws proven (lib/OPEN.bend to lib/LAWS.bend); F32's transcendental functions given laws | `bend --verdict`: ALL PROOFS CHECK, no TODO |
| T | BendTT's port to Bend past its first lemmas: its theorems, as far as Godel's second theorem allows ("No proof of False", below) | `bend src/BendTT.bend --verdict` |

The order: R first (a pure `main` costs least, and runs are what the C
lane is checked against), then V, then C and G; S, F and T between them.

The user, 2026-11-30, fixed the order and each item's bar: (1) R, C and G,
first; (2) V: "I don't mind it being the same as upstream if it does what
it is intended to (including with the additions to bendbis). So the whole
of bendbis should be as 'veridicted' as vanilla bend"; (3) S: "at least
as fast as vanilla bend. Parallel computing in bendbis should beat
parallel computing in vanilla bend. Parallel computing should be the
default"; (4) T: "Should include theorems too"; (5) F, last. "Correctness
above all. Use Conal Elliott's denotational design."

R so far (2026-11-30, `gate/runfile.sh` on upstream's 1,879 tests): 1,752
as upstream. The meaning of an IO program is its fold applied to a rigid
continuation (src/Io.bend: Done, Halt, Exit, a foreign effect, or
stuck), so running is the one interpretation of that free structure that
answers each effect as the JS lane does, in its scheduler's order; the
natives Base declares without a body have their meaning in src/Rt.bend
(F32 to the bit, f32_show to the byte), and the checker's evaluation never
uses them (its gate stays 1,880/1,880). Sockets are the host's own: a
parked operation sits in the waits beside the timers, and io_wait's end
asks it again (the host's try_ form at 0 ms) in the waits' order; a
connect runs in a host computation and answers on a host channel. Left:
the tests' own .js/.c FFI (about 110; they need the C lane, C), Array's
depth wall, open element types and @unsafe aliasing (the runtime's arrays
are mutable, Base's meaning is not), the stack-fault trap, and the speed
of long loops and long strings (S: 6 timeouts).

## ana-fit: the bendbis ana can pin (the user, 2026-12-08)

The user, 2026-12-08: "on a subagent work on bendbis. I want a bendbis
version that would be a good fit for ana. I also want correctness: use
Conal Elliott's Denotational Design."

The version is the branch `ana-fit`. What "a good fit" means, made
precise below: ana pins bendbis ana-fit instead of bend 2.0.39 and loses
nothing (every command ana runs gives the same bytes, none slower, none
using more memory), and gets what ana needs that 2.0.39 cannot give, each
addition given its meaning in plain Bend before it is built. Denotational
design, as applied here: for each thing ana relies on, (1) a simple
semantic model written in plain Bend (this is G, the reference); (2) the
meaning function from the implementation to it; (3) the implementation a
homomorphism of it (the meaning of an operation is the operation on
meanings), its laws in Bend files; (4) the implementation proven against
the laws where the checker can (`--verdict`: upstream 0e2f38f7's, and
2.0.39's for ana's files) and tested where it cannot, with mutants that
must fail. `ALL PROOFS CHECK` from `--check-only` is not a proof.

**What ana does with bend** (ana b52eebe: flake.nix's packages and checks,
bend/Box, run/ and tools/), the commands C_ana:

1. check: `bend --check-only FILE` (the check `bend-spec` on
   Everything.bend; Dense/Zero.bend and Dense/Live.bend in their checks;
   each of the 264 files, ana's own practice);
2. verdict: `bend Dense/Kern.bend --verdict` (the check `bend-kern`);
3. build: `bend ENTRY -o BIN` (about 35 packages, the trainer
   TrainDense.bend among them, and the checks' tests), and `bend
   Box/BoxMain.bend -o box.c` (C carried to a rented box, built there);
4. run: `bend FILE [ARGS]`, IO programs under upstream's io_run
   (`Checks.bend suite`, `tests/train.bend`, `Checks.bend dense-run` and
   `train-run`);
5. the binaries' runs: the trainer and the golden tests (12: kern, zero,
   live, batch, seq, small, bulk-cpu, dense, dualgrad, decode-dense,
   prefill-dense, bradley), the dense-identity checkpoints.

**(a) The toolchain, a refinement.** The model of a command c (its argv,
the tree it reads, its environment and stdin) is what it shows: Obs =
(stdout bytes, stderr bytes, exit code, the files it writes). A toolchain
T means ⟦T⟧ : Cmd → Obs, and ana-fit must refine the reference on C_ana:

    for every c in C_ana:  ⟦bendbis ana-fit⟧(c) = ⟦ref⟧(c)

ref is bend 2.0.39 for checks, verdicts and runs. For a C text (`-o X.c`,
and the C inside `-o BIN`) ref is upstream 0e2f38f7, the commit bendbis's
emitter ports and is gated against: 2.0.39's C is not 0e2f38f7's
(TrainDense.bend: 7,630,279 against 7,551,227 bytes, 177,100 diff lines,
nearly all the runtime's text and its allocation calls), so under the pin
ana's binaries are 0e2f38f7's binaries, and their runs are held to
2.0.39's (the goldens' outputs, the dense-identity checkpoints). That is
the one place the pin changes bytes ana ships: the user's call. Cost is
part of the refinement: for each c, bendbis's wall time at most ref's
(median of interleaved runs, the same machine and inputs) and its peak
memory at most ref's. The meaning of upstream's bend is a JS program, not
a Bend term, so (a) is tested by gates (tools/*.zsh, thin shims that run
both and compare bytes), never proven.

**(b) The store.** ana keeps its model, gradients and optimizer state in
one Array<F32> and reads it by U32 offsets. Model (lib/ana/STORE.bend):
an array means the total function from paths (the directions from the
root, high half True) to cells, `at`; `put` updates it at one path; Base's
index i at depth d is the path of i's d low bits, high bit first (`bits`),
so indices wrap mod 2^d. Laws: `at(put(a, p, v), q)` is v where p and q
reach the same cell and `at(a, q)` elsewhere; `at(new(d, v), p) = v`;
`get(a, i) = (a, at(a, bits(d, i)))`; `set(a, i, v) = put(a, bits(d, i),
v)`. The last two say Base's Array is a homomorphism into the model.

**The wall** (the same file): at depth 32 Base's `Array.size` answers 0 (a
U32 holds 2^32 as 0) and Base's get and set then walk the high half at
every node, so a write to index 0 is read at index 5. So Base's own
definition, the reference G, is not the model past 2^31 cells, and the
runtime's cap (depth + log2 words a cell ≤ 31) cannot be lifted to 32 as
a refinement: a compiled depth-32 array would disagree with G. A store
past 2^31 F32 cells needs an addition with its own definition (an array
whose size is not a U32, or a store of two arrays), specified before it
is built; it is not a lifted cap.

**(c) ana's bulk ops.** The meaning of each of the 9 foreign defs in
ana's bend/BulkIo.bend (bk.gemm, bk.mm, bk.mm.q, bk.einsum, bk.einsum.q,
bk.einsum.seq.q, bk.sync, bk.read_f32be, bk.write_f32be) is its plain-Bend
definition in bend/Bulk.bend (B.gemm, B.mm, B.einsum.prim, ...): the law
is `bk.op(x) = IO.pure(B.op(x))`, cell for cell, bit for bit. A foreign
body is opaque to the checker, so the law is a promise, tested by ana's
tests/bulk-cpu.bend (both lanes, every output's bits) on each executor.
The float semantics it rests on: Bulk.bend's sums are an F32 add after an
F32 multiply (two roundings), so no executor may contract them into an
FMA (clang's default for C on x86-64 has no FMA to contract into; NVRTC
contracts unless given `--fmad=false`, which one of bulk.c's two NVRTC
programs is not given); exp and log are the double's rounded to F32 on
the CPU and `expf`/`logf` on the GPU, so the GPU's bits differ until one
definition (in the emitted source) serves both.

**(d) Compiling ana's programs.** ana's Kern.bend states and proves that
its compiler keeps the meaning: `run ∘ C = ⟦·⟧` (run.C, with run.app,
low.app, low.C, C.hom, join.low). Any fusion ana-fit adds must be a `C`
there, so the same laws hold; bendbis's own compile step (C text) is held
by (a).

**What ana-fit lacks today** (each a gap in "loses nothing"): `--verdict`
(milestone V, not started; the check `bend-kern` needs it); `-o BIN`
(bendbis writes C, not a binary: upstream's cli_build, clang -std=c11 -O3
X.c -lpthread -lm, is not ported); C emission's speed (TrainDense.bend
about 23 times upstream's time); the run lane on ana's IO programs
(neither timed nor gated on them).

**Status, 2026-12-08 (olimpo).**

| item | status | what was run |
|---|---|---|
| (b) at.put, same.refl, at.put.same, at.new | proved | `bend lib/ana/STORE.bend --verdict`: ALL PROOFS CHECK under 0e2f38f7 (4.9 s) and 2.0.39 |
| (b) get and set as the model, depths 0-2, every index and a wrapped one, symbolic cells | proved by computation | the same run (17 laws) |
| (b) get and set as the model, depths 3-27 | tested | lib/ana/tests/store.bend (3,000 writes, 6,000 reads a depth, 10 depths at once): 0 differ, built by 2.0.39 and by bendbis (bendbis's C = 0e2f38f7's), the same output; a mutant model that ignores the wrap differs at every depth up to 20 |
| (b) the wall: Base past depth 31 is not the model | proved by computation | wall.size, wall.model, wall.base in the same run |
| (b) mutants | refused | put writing the high half low; bits low bit first; the wall claiming the model's answer; same true for parted paths; set at index 5 claimed at bits(4): each SOME PROOFS FAIL at its law |
| (c) bk.op = B.op | tested | ana's tests/bulk-cpu.bend built by 2.0.39 and by bendbis: the same reference and effect outputs (2026-12-07) |
| (d) run ∘ C = ⟦·⟧ | proved | `bend Dense/Kern.bend --verdict` under 2.0.39 and 0e2f38f7: ALL PROOFS CHECK |
| (a) checks, C text, runs | tested | the gates of 2026-12-07 (56308a7): 264/264 checks as 2.0.39; 12 goldens and TrainDense's C as 0e2f38f7's; goldens' runs and dense-identity as 2.0.39's |

**Speed and the pin, 2026-12-08 (olimpo, mugen-ho.slice: 11 cores, 18 GB).**

C emission. Counted (every work-loop entry of the C, by function) on
TrainDense.bend -o X.c: substitution (High's sb.go, a ClO binder applied)
was 3.95G of 5.32G entries, almost all of it rebuilding closures' whole
environments. A closure means λx. ⟦b⟧(ev[i ↦ x]) and the machine reads ev
only at b's variables, so a closure whose environment keeps only those
means the same: h.keep cuts them once, when the compiler builds a ClO body
(Cb's let.open, rebind.lam, rebind.let), and h.sub walks what is left
(commits 0d1ed0f, c3da9b1). TrainDense.bend -o X.c: about 105 s → 65.8 s
(8 threads; 2.0.39 9.2 s, 0e2f38f7 3.8 s, both measured the same minutes),
the C byte for byte; the 12 goldens and m5's 1,037 C-lane tests byte for
byte (1,037 same before and after). What is left, by entries (2.80G):
sb.go 1.42G (the cut environments' tries: keys are binder tags past 2^31,
so each is a 32-node path), String.append 0.38G (term keys: comp.ts keys
FL.folds and FL.keys by object identity, bendbis by the lowered term's
JSON, Check's tkey and Cb's same.key, 0.49M of them), Map's updates and
diffs (string-keyed FL tables) about 0.2G. Not closed: emitting stays about
7 times 2.0.39's time. Next, in order: environments as short lists where
they hold few entries (the sb.go walk), term keys memoized by binder tag,
the emitter's state held to the exit as the checker's is.

`-o BIN` (Build.bend, commit d610031): the C written to a fresh directory,
then clang -std=c11 -O3 ... as main.ts's cli_build does for a CPU build;
TrainDense.bend, tests/seq.bend and tests/bulk-cpu.bend give upstream
0e2f38f7's binary byte for byte (same clang, same output name), the same
stderr (the CUDA warning) and exit code. The GPU build is refused, not
ported.

Where bendbis is still slower than 2.0.39, measured (the same minutes,
interleaved): ana's three biggest checks, tests/chain.bend 33.4-33.6 s
against 25.2-26.8 s, tests/Sim.bend 28.3-29.9 s against 25.3-25.6 s,
CorpusV2.bend 39.3 s against 31.7 s (with a quarter or less of the
memory: 1.4-1.8 GB against 5.7-8.1 GB); runs: tests/train.bend (`bend
FILE`, the flake check bend-train) gave no output in 600 s against 2.0.39's
2.8 s (the run lane interprets in Bend; upstream compiles to JS under
bun); emission (above). Faster or even: Everything.bend --check-only 1.05
s against 1.24 s; the trainer's step on the CPU, 74-86 ms against 78-90 ms
(the same checkpoint; bendbis's binary is 0e2f38f7's).

The pin (commit 4e0efca): this flake's default package, a `bend` laid out
as bend's own package, taken by ana with `--override-input bend2` (ana's
flake.nix unchanged, no nixpkgs update); bendbis for checks, runs and -o,
each with the reference's Base; --verdict to 2.0.39. Built with nix (`nix
build .#ana-pin --max-jobs 4 --cores 2`; clang -O3 on bendbis's 44 MB C peaks at
6.3 GB, measured): its bend gives Everything.bend --check-only as 2.0.39
byte for byte, Dense/Kern.bend --verdict ALL PROOFS CHECK, and TrainDense.bend
-o BIN a trainer whose dense-identity run (6 steps, AdamW and Muon) writes
2.0.39's checkpoints and logs byte for byte (abc795e1..., 072d8c35...);
the same wrapper over this tree's local build: ana's 264 files --check-only as
2.0.39 byte for byte. So the pin loses nothing in bytes on what was run,
but is slower on runs, emission and the three biggest checks: not yet a
pin to ship.

**Item 4, the store past 2^31 cells: specified, refused as a lift.** The
wall laws above (proven) show Base's own Array is not the store model at
depth 32, so a lifted runtime cap is not a refinement of G. What would be:
(i) in ana, a store of two arrays, its meaning the concatenation of two
models (plain Bend, no bendbis change; ana's bulk effects would take two
arrays); (ii) in bendbis, an addition (a type whose size is a Nat or a
U64, with its own Bend definition, laws and gates), which the user would
have to ask for. Neither is built. ana's own estimate (not measured):
keeping the backward's recomputed activations needs about 3.4G more floats
on 1.77G in use, past even 2^32.

**Item 5, the GPU lane: planned, nothing rented.** The build: bendbis's C
for the trainer is 0e2f38f7's byte for byte, so a box builds it as
upstream's cli_build builds a GPU program (`clang -DBEND_CUDA=1
-I$CUDA/include -L$CUDA/lib64 -std=c11 -O3 X.c -lpthread -lm -lcuda
-lnvrtc`, then `BIN +RTS --gpu-build`). The dry run, gate/gpu_dryrun.sh:
emits TrainDense.bend's C with bendbis, 0e2f38f7 and 2.0.39, checks the
first two agree (they do: af23e148...), writes box.sh (the box's build of
both trainers); it rents and contacts nothing. The measurement: run 9's
step (fp100m, batch 16, micro 4, ctx 2048, Muon, tf32) timed with ana's
own harness (run/v9/speed), steps 12-18, the 2.0.39 build and the bendbis
build interleaved in one session, the first 18 losses compared. Expected:
the two binaries differ only by the runtime's 2.0.39 → 0e2f38f7 changes,
so the same step time within noise; the 2x goal is ana's K4 and K5 (fusion,
BF16 operands), not the toolchain. Before any GPU gate: bulk.c's first
NVRTC program (bulk.c:273) is compiled without --fmad=false, so its kernels
may contract a·b + c into an FMA and leave Bulk.bend's two roundings.
Cost: one RTX 5090 on vast.ai, $0.34-0.45 an hour at the cheapest, $0.60-
0.86 median (trackers, December 2026); the session under an hour, under
$1. Renting waits on the user's OK.

### The array type, Arr (the user, 2026-12-08)

The user, 12-08, asked how ana should store more than 2^31 floats: "A new
bendbis array type with its own meaning. Bendbis should have simple
denotationa that naturally fit to ana. The array type of bendbis should be
able to handle ana's use cases and still be as fast (and correct) as
vanilla bend." And of the pin: "Improve bendbis until it is strictly
dominant in all pertaining to ana".

**What ana does with its store** (ana b52eebe, grep of bend/): one
Array<F32> holds the model, gradients and optimizer state. It is made once
(Array.new(F32, Lay.depth(ly), 0.0), TrainDense.bend; Lay.cap() = 2^31,
checked in Nat by Lay.fits), read and written cell by cell by U32 offset
(Dense/Io.bend's put and get, Decode, Dual, Kern; 46 Array.get and 26
Array.set calls), copied (Array.clone, Dense/Dual.bend), listed in tests
(Array.to_list), and handed whole to the bulk effects (bk.gemm, bk.mm,
bk.einsum, ..., bk.read_f32be, bk.write_f32be), each working on regions
given by U32 offsets. Array.fork and join appear only in Bang/ (GPU
experiments, @unsafe).

**The meaning.** An Arr<T> of n = 2^d cells, any depth d, means the list
of its cells; an index i, a Nat of any size, names cell i mod n:

    get.n(x, i)           = (x, cell i mod n of list(x))        List.get
    list(set.n(x, i, v))  = list(x), cell i mod n now v          List.set
    list(new(d, l, v))    = 2^d copies of v
    clone(x)              = two Arrs, each list(x)

and get(x, u), set(x, u, v) take a U32, as ana's offsets are: get.n and
set.n at U32.to_nat(u). Base's Array<T> of depth d <= 31 means the same
list with U32 indices mod 2^d, so the two agree wherever both exist: an
Arr that fits one leaf is a Base array, One{a}, and its get and set are
Array.get and Array.set themselves. Past 2^31 cells Base's Array has no
meaning to keep (its size is a U32: at depth 32 Array.size is 0 and index
0 aliases index 5, lib/ana/STORE.bend's wall laws); an Arr's size is a
Nat. ana's bulk ops are homomorphisms in the leaf: Arr.on.io(x, i, f)
runs f on the leaf holding cell i, and an op whose cells lie in one leaf
leaves the Arr's list what it leaves in one Base array of the same
cells. Since a leaf's size is a power of two at most 2^31, it divides
2^32, so the op can even keep its global U32 offsets: the leaf's own
wrap makes them local (tested below).

**Representation** (lib/Arr.bend, plain Bend: it runs on upstream bend as
it is, so G is the identity and no runtime changes). One{a}; or Big{n,
hs, t}: a perfect binary tree t of Br nodes over leaves Lf{a} of one
depth, hs each Br level's half size. A read or write past one leaf goes
down to its leaf (down: the low half when the index is below the half
size, else the high half at the index minus it), keeping the way back
(Up), and rebuilds on the way up (up); both are a tail call a level, so
the compiled descent is a loop and Arr.get on One stays Array.get,
inlined. The operations are templates (~T): the compiler needs a closed
element type for an Array ("an open Array element type" otherwise).

**Laws** (lib/ana/ARR.bend; `bend lib/ana/ARR.bend --verdict`: ALL PROOFS
CHECK under 0e2f38f7 and 2.0.39; 12 laws). Proven for every input:
get.app and set.app (an append's cell i is the left list's when i is below
its length, else the right list's at i minus it: what down decides at
each level), two.get and two.set (the same for a Br node whose low half has
h cells), down.up (going down to a leaf and back up rebuilds the tree,
whatever the index: a read leaves the store as it found it, a write
changes only its leaf), one.get, one.set and one.new (one leaf is Base's
Array, read, write and allocation), with helpers pick.con, snd.one,
min.self, sub.self. Not proven: that hs holds the halves' true sizes (it
is built so by new and never changed; tested), and the leaves' own law
(Base's Array.get as the list's cell: lib/ana/STORE.bend proves it at
depths 0-2 and tests it to 27).

**Tests** (compiled; each the same output built by 2.0.39 and by
bendbis, whose C is 0e2f38f7's). lib/tests/arr.bend: 16 configurations
(depths 0-26, leaves from 1 cell to the whole array), 1,500 writes each
(by Nat index up to 2^40 and by U32), 4,500 reads against a log of the
writes (the list meaning), half through a clone; where the Arr is one
leaf, a Base Array beside it, bit for bit: 0 differ everywhere. ana's
tests/arrstore.bend (in ana's branch bendbis-pin): 24 cases, an einsum and
a product in a random leaf of a 4-leaf Arr of 2^16 cells against a Base
array of the same cells: 0 cells differ, with Bulk.bend's definitions and
with bulk.c's effects; the ops run on the wrong leaf differ (3,274 cells);
the ops run on the leaf at their global offsets: 0 differ. Mutants
(tools/arrmut.zsh in the scratch dir): 8 changed laws or helpers, each
refused by --verdict at its law; 8 changed implementations (the compare
<= for <, the high half without the shift, the half sizes reversed, one
leaf read one off, no mod, the halves swapped going up or down, a clone
whose copy has its halves swapped), each caught by arr.bend.

**Speed** (lib/tests/arrbench.bend: 2^24 cells set one after another, then
read and summed, one thread; built by 2.0.39; median of 9, interleaved,
olimpo): Base's Array 0.093 s; Arr of one leaf 0.099 s (+6%); by Nat index
0.107 s; Arr of four leaves 0.433 s (4.7 times: the descent, a Nat mod and
the rebuild a cell). An earlier shape with the counts in a record around
every leaf was 2.2 times Base's on one leaf; One{a} as its own constructor
and the descent as tail calls brought it here. So at ana's sizes today (one
leaf) the Arr costs a few percent on cell-by-cell loops and nothing on the
bulk ops (one unwrap an op); past one leaf, cell-by-cell loops (ana's
initial Io.put of the weights) pay the descent.

**Not done.** ana does not use Arr yet: its store type, Io's put and get,
Dual's clone, Run's effect calls (through on.io) and Ckpt would move to it,
with Lay.cap raised; and ana's offsets past 2^32 would need Nat (or a
second U32) all the way to bulk.c. A native Arr (one runtime block past
2^31 cells) is not needed for the leaf-by-leaf design and is not planned.

### The lanes, and what dominating them takes (2026-12-08/09)

The user, 12-08: "Improve bendbis until it is strictly dominant in all
pertaining to ana": on every lane ana uses bend for, the same answers as
2.0.39, faster, no higher memory peak; the pin sends a lane to bendbis
only once bendbis dominates it. Measured on olimpo (mugen-ho.slice, 10
cores), one process at a time, bendbis and 2.0.39 interleaved, unless said:

| lane | bend 2.0.39 | bendbis | dominates? | how known |
|---|---|---|---|---|
| --check-only, ana's 264 files (bendbis-check, a36d1ff, 12-10, 16 threads, the pin's) | sum 213.2 s (load 1-4.5) | sum 137.8 s; faster on all 264, 0.14-0.88 of 2.0.39's time (the closest Box/RunCfg 0.425 -> 0.373 s, tests/ratio 1.180 -> 1.035, tests/collect 0.571 -> 0.501, tests/SimDrive 9.22 -> 7.94, Box/Watch 0.399 -> 0.344) | yes: the pin's check lane is bendbis-check's (12-10) | tested: median of 3, one at a time, interleaved; outputs 264/264 byte for byte, memory lower on all 264 (peaks' sum 64.5 -> 15.5 GB) |
| --check-only, ana's 264 files (bendbis-check, the lexer as steps, 12-09) | sum 220.7 s (load 2-5: another task's evaluation) | sum 144.0 s (4f638a1's 146.8 s, the same series); faster on all 264 in that series, but so was 4f638a1's; paired, 15 rounds, load about 2: Box/Chain +11 ms (faster in 4 of 15), Box/RunCfg +1 ms (7 of 15), the other four 11-14 ms faster | no: Box/Chain short, Box/RunCfg even | tested: outputs 264/264 byte for byte (every run), memory lower on 264 |
| --check-only, ana's 264 files (bendbis-check, eec4914, 12-09) | sum 212.1 s | sum 144.9 s; faster on 258 files, not on 6 (Box/Chain 1.07x, tests/collect 1.06x, Box/RunCfg 1.02x, Box/Watch 1.02x, tests/planwin 1.02x, Box/Evals 1.00x) | no, 6 files short | tested: outputs 264/264 byte for byte, median of 3 |
| (the biggest) | CorpusV2 35.3, chain 24.4, Sim 24.2, SimDrive 9.4 s (12-09) | 26.2 (0.74x), 20.5 (0.84x), 16.0 (0.66x), 8.4 (0.89x) | yes | tested |
| --check-only (e2ac63e, 12-08) | sum 212.0 s | sum 223.1 s; faster on 167 files, slower on 97 | no | tested |
| check memory peak | e.g. CorpusV2 9.2 GB, chain 7.5 GB | 1.8 GB, 1.4 GB; lower on all 264 | yes | tested |
| --verdict (Kern.bend) | 0.33 s, ALL PROOFS CHECK | none (milestone V not started) | no | |
| -o X.c, TrainDense.bend | 9.0 s, 651 MB | 46.4 s, 1,188 MB; its C is 0e2f38f7's, not 2.0.39's | no | tested: C byte for byte 0e2f38f7's |
| -o BIN | 2.0.39's emission + clang | bendbis's emission + clang; the binary 0e2f38f7's byte for byte | no | tested |
| the binaries (trainer step, small4, CPU) | 78-90 ms | 74-86 ms (0e2f38f7's runtime) | not shown | 3 runs each: noise-sized |
| runs, tests/train.bend | 2.74 s, 356 MB | no output in 7,200 s | no | tested (timeout) |

Earlier claims of a faster check lane (Everything.bend 1.029 s against
1.265 s; ana's 264 files' sums with 12 files at a time) were true for
those measurements, but not file by file: with 12 processes at once, bun's
own threads compete and 2.0.39 slows more. One file at a time, the first
measurement of this round (bendbis at f390840) had bendbis slower on 254 of
264 files. Most of a small file's cost was reading base.bend; with Base's
read in the binary (src/Img.bend, src/BaseImg.bend, commit e2ac63e) a file
importing only Base takes 0.06 s against 2.0.39's 0.13-0.17 s, and the
picture is the table's.

So the pin (flake.nix, packages.ana-pin) sent every lane to 2.0.39 until
12-10, when the check lane became bendbis-check's (faster on all 264, the
first row; the user: "switch ana checks once all faster"); its lane table
says so, lane by lane.

**Where each lane's time goes, and the next steps** (counted with the
work-loop entry counters of diag/, per function and inclusive per caller;
estimates marked):

- Check, mid-size and big files. PHelp's P.norm.by, the parser's normal
  form of each def body (bend.ts's term_lower(term_higher(t))), is 21% of
  Box/Guard's work and 35% of tests/ops's, and High's environment (em.set's
  path copies in a trie keyed by binder number, about 17 levels for big
  defs) 24% of tests/chain's. bend.ts keeps the same environment as a
  linked list (O(1) to extend). Next: an environment for the normal-form
  walk that extends in O(1) (the walk is top-down and binder numbers are a
  def's own, so an entry is never needed after its binder's scope);
  expected (estimate) chain and ops at or under 2.0.39's time (done
  12-09, below: chain 0.84x, ops 0.87x). Then the
  checker's rules (Check's ck.go, rs.put, ctr.find: 20-30%).
- Check, small files: Base's check (about 40 ms of a 60 ms file) could
  go in the image too (its checked book holds closures, H terms and their
  environments; a bigger printer). A file that fails its check is checked
  again one event after another (tests/planwin.bend 0.44 s against 0.25 s).
- Emission: 67.0 -> 47 s this round (commit f390840, below); what is left
  is spread (term keys, about a quarter of the work, comp.ts memoizes them
  by object; uses; tables). Five times faster needs the units emitted in
  parallel: each unit of a pass tried at once from the pass's start, then
  kept in order when the facts, names and slots it read were not changed
  by an earlier unit, else emitted again (the parallel check's way, R3).
  Not started; a large change.
- Runs: bendbis interprets a run (src/Io.bend over its own evaluator);
  2.0.39 compiles the book to JavaScript (comp.ts's js_lib) and runs it
  under bun's JIT. No interpreter closes that; a run needs a compiled
  lane: comp.ts's JS emitter (about 310 lines and its 490-line runtime
  text) ported to Bend and its output run by bun, then the emitter's speed
  (above), since a run pays for emission. Not started.
- Verdict: milestone V (safe.ts, 1,733 lines, and the elaborated term).
  Not started.

**The check lane, 12-09** (commits 0b6ba79, ec7b29b, e0343b2, eec4914;
the user, 12-08: the check lane first, faster on every one of ana's 264
files with the same output and no higher memory):

- The parser's normal form (High's nf, 39% + 20% of a parse of
  tests/Sim.bend in em.get and em.set on a shared persistent trie) now
  walks one environment that one job holds at a time (nu.go): a binder or
  a Sub sets its entry and puts the old one back after its body, a Sub's
  pattern is read once where it stands (a template), and the environment
  is an Array of a def's own keys (one cell a set or a lookup). The same
  normal form: LAWS.bend's nf.nu.* (H.nf.at == H.nf.old on a Sub over a
  Lam's index, a Sub's pattern under a later Sub, a Let put back,
  neighbouring keys, an Array that grows) and the six nf laws, under
  --verdict; five mutants refused; the gates.
- bendbis-check (flake.nix): upstream's comp.ts counted every type of
  bendbis as shared (the "open" fact) because Io.bend kept a host Chan in
  its scheduler's data and asked it again; a Chan is a law it cannot read
  through. Conn.bend now holds that connect, and bendbis-check is the tree
  with ConnOff.bend (no TCP.connect in a run) and CompOff.bend (no C
  emission) in Conn.bend's and Comp.bend's places: 119 types counted as
  shared instead of 415, no shared-block reads (BLK_SHR 0), half the C.
  A check runs and emits nothing, so its answers are bendbis's (the
  gates, both binaries). About a fifth of every check.
- A book that fails its parallel check (tests/planwin.bend) is checked
  again in order taking each try that minted no instance (bv.re.go),
  not from its start; rs.put skips a name it already has (a lent walk).

What is left: the six files are small (0.39-0.59 s), most of their time
the parse of their imports, and the parse is slower with threads than
without (Box/Chain: 205-230 ms on 1 thread, 274-301 ms on 8; its check
184 ms on 1, 101-111 on 8). comp.ts's runtime runs a function that may
fork ("forky") with its continuations as heap tasks once there is more
than one thread, and every function that applies a closure is forky,
since Clo~apply reaches every closure and IO's continuations are
closures that reach the checker's forks. The parser applies closures at
every step (Lex's P monad). A parser with no closures (its monad
defunctionalized into jobs, as nf.go and ck.go are) would run its
continuations on the stack at any thread count: about 70-90 ms of
Box/Chain's 0.43 s (estimate, from the 1-thread parse). It is Lex.bend,
Parse.bend, PHelp.bend and Res.bend (4,763 lines); the lexer is done
(below), the rest not started.

**The lexer as steps, 12-09** (the user, 12-09: "Rewrite only the lexer
first and measure Box/Chain, to test the estimated 70-90 ms saving
before doing the other ~4,800 lines"). Lex.bend's parse_eat,
parse_at_word, parse_word and parse_name were do-blocks in the P monad,
two or three binds each, so each a forky function applying closures;
they are now steps on the state passed by hand (P.eat.go, P.at_word.go,
P.word.go, P.name.go), as the cursor's readers (peek, take, lexeme, ..)
already were, and P.eat, P.at_word, P.word and P.name hand the parser's
do-blocks one closure whose body is the step. The lexer runs no do-block
now; what is left of the monad in Lex.bend (P.bind, P.mod_cur,
P.mod_env) is the parser's, unchanged, as are Parse.bend, PHelp.bend
(its literal readers P.char and str.go too) and Res.bend. comp.ts's
forky set: 2,590 -> 2,503 functions (Lex 22 -> 3, Parse 1,068 -> 980).
Laws (LAWS.bend, under --verdict, ALL PROOFS CHECK, 0e2f38f7): lex.*,
18, each step against its do-block form (P.eat.old, P.at_word.old,
P.word.old, P.name.old, kept for the laws only) on the same state, its
position, column, newline flag, previous unit and Env any: blanks and a
comment skipped, a hit, a miss, half a token, the end of the input, a
name unit after a word, a keyword (its error's span, at a symbolic and
at a given position), no name, a bad dot. Seven mutants, each refused by
a lex law: eat with no skip and eat with no advance (lex.eat.hit), the
word's boundary by is_head (lex.at_word.longer), word taking with no
boundary (lex.word.longer), at_word with no skip (lex.at_word.hit), a
keyword's span one off and no keyword check (lex.name.kw). Gates:
bendbis-check (bb_lx1): ana's 264 files byte for byte 2.0.39's,
upstream's 1,880 as 0e2f38f7, both Base images the same (the read of
both base.bend files by the new lexer is the image the old one made);
bendbis (bb_lxf): the same three, m5's 1,037, the 12 goldens' and
TrainDense.bend's C as 0e2f38f7's, 118 sampled runs as fb7f39c's (one,
tests/io/tcp_try.bend, about 50 s a run, had fb7f39c's run over the
60 s limit under load; three runs again of fb7f39c, bb_lxf and bb_nu5:
the same output, exit 0).

What it bought (olimpo, 12-09; another task's evaluation ran during
part of it, load 2-5; one process at a time, interleaved): about a
fifth of the estimate. Box/Chain's --check-only cut in phases by perf
samples (10 kHz, 5 runs; the parse from the first to the last sample in
Parse, Lex, Res or PHelp): on 8 threads the parse 299 -> 279 ms (read
56 -> 51, after it 99 -> 105), on 1 thread 214 -> 208 ms; the threads'
cost to the parse 85 -> 71 ms, and in it WL_FID_EXIT is 16% of the
samples (none on 1 thread). `bendbis parse Box/Chain.bend` (median of
11): 0.345 -> 0.329 s on 8 threads, 0.260 -> 0.253 s on 1; its
instructions (perf stat, user, all threads) 3.01G -> 2.87G and 2.29G
-> 2.23G. The six files' --check-only, 8 threads, 2.0.39 -> 4f638a1 ->
this (median of 3): Box/Chain 0.427 -> 0.463 -> 0.426, tests/collect
0.561 -> 0.593 -> 0.574, Box/RunCfg 0.428 -> 0.436 -> 0.418, Box/Watch
0.385 -> 0.400 -> 0.372, tests/planwin 0.253 -> 0.247 -> 0.244,
Box/Evals 0.406 -> 0.432 -> 0.404; on 1 thread this build is slower
on five, even on tests/planwin (0.255 -> 0.261 -> 0.255; Box/Chain
0.426 -> 0.460 -> 0.455). Paired
(15 rounds, each file's three runs side by side, load about 2): this
build against 2.0.39, Box/Chain +11 ms (faster in 4 of 15), Box/RunCfg
+1 ms (7 of 15), tests/collect -13 ms (12), Box/Watch -11 ms (14),
tests/planwin -12 ms (13), Box/Evals -14 ms (11); 4f638a1 +24, +16, -8,
-6, +1, -2 ms. ana's 264 files (median of 3): 2.0.39 220.7 s, 4f638a1
146.8 s, this 144.0 s, outputs byte for byte, memory lower on all 264;
that series had both bendbis builds faster on every file, 4f638a1 too,
which the quieter series of the morning did not (2.0.39's sum then
212.1 s): the load slowed 2.0.39 more, so it does not decide. The
pin's check lane stays 2.0.39's: Box/Chain is still about 11 ms short
and Box/RunCfg even.

What is left of the threads' cost is the parser's own do-blocks: about
70 ms of Box/Chain's parse on 8 threads (279 against 208 ms on 1),
which a parser with no closures (Parse.bend's cold jobs as frames, as
ps.go's hot ones are, and PHelp's and Res's helpers) would take, Box/Chain
then about 0.37 s against 2.0.39's 0.43 (estimate). Begun 12-10, below.

**The parser's cold jobs as frames, first part, 12-10** (the user, 12-10:
"the goal isn't satisfied yet: keep working"; the rewrite MintyBear and
SlowSnail had begun stopped on API errors, so this is the main session's).
Where the binds are, counted (callgrind, `bendbis-check +RTS --threads 1
-RTS Box/Chain.bend --check-only`, calls into Lex's P.bind): 342,015 a
check, 227,239 of them ps.run's cold jobs' do-blocks, 41,000 the string
literals' reader (PHelp's str.go, P.char, chr.pair: a bind or more per
unit of every string), 22,972 Flat's fl.go, the rest Res's and PHelp's
helpers; 1,154,744 closures applied, 1,026,046 of them inside P.bind.
Cut by job (the cold jobs' continuations counted, each do-block's
statements run as often as its job): the telescope's cells (PjTeleCell,
15 binds, 2,669 of them) and heads, the defs (PjDef 18, 1,157), the lets
(PjLocal and after, 12, 2,235), the terms of a match or case (PjTerms 8,
3,087), the rows (PjRow 9, 1,299), the bodies (PjBody 5, 2,022).

This part: the string and character literals, and the telescope.
- PHelp's str.go, P.char, char.go, chr.pair, esc.go as steps on the state
  (str.st, P.char.go, char.st, chr.pair.st, esc.st): str.go was a loop
  through a closure (str.step's k), so one loop, str.st.go, reads each
  round's answer (str.st.one: None at the closing quote, Some unit) and
  asks for the next (Bend has no mutual recursion). Parse's chr.lit and
  str.lit as steps (chr.lit.go, str.lit.q.go with the string loop's fuel
  q, 4294967295n in the parser), and PjChr and PjStr ps.go's jobs.
- PjTele and PjTeleCell ps.go's jobs: each do-block's statements before
  a sub-parse a step (tele.head.st: the close, or the next cell's ~ mark
  and quantity as X.PvCq; tele.cell.st: the cell's name, span and
  bareness as X.PvCell; tele.cell.i: its index, the comma, the cell joined
  to the telescope as X.PvTe), the type a nested ps.go (a bare cell's is
  TQnt at its span), the frames PjTeleH, PjTeleA, PjTeleB, PjTeleN reading
  each step's answer (a cold job in the type waits, X.ps.wait). Res's
  P.quant as a step (P.quant.go). ps.run's PjChr, PjStr, PjTele and
  PjTeleCell cases are gone; ParseOld.bend (untracked until now, kept for
  the laws only) is the parser as it was at 55b2d0d.
- Laws (LAWS.bend, under --verdict, ALL PROOFS CHECK, 0e2f38f7): str.*,
  chr.*, tele.*, quant.*, 32, each step against the do-block it replaces
  (X.str.go, ParseOld's str.lit.q, Parse's chr.lit, and PjTele's and
  PjTeleCell's statements as they were, written out in LAWS.bend as
  tele.head.old, tele.cell.old, tele.cell.i.old; R.P.quant) on the same
  state: plain units, the empty string, the escapes, a \u{..} escape, a
  bad escape, a surrogate pair, no closing quote, the fuel spent; a
  character, an escaped one, no closing ', the end of the input; the
  close (with one cell and two: the order), a ~ cell first and after a
  plain one, a ~ under a brace, each quantity under each close, a typed
  cell, a bare one, no colon, a duplicate field, a keyword for a name, a
  cell's end with its comma and without. A law whose steps read the
  Env's fields (a span's file id, the next index) builds the Env of its
  eleven fields, each any (lx.ste). Eleven mutants (mb/psmut.zsh), each
  refused: the string unreversed (str.st.plain), an escape not bumped
  (str.st.esc), a surrogate pair advanced one (str.st.pair), an open
  string accepted (str.st.open), a character's message (chr.lit.open),
  the telescope unreversed (tele.head.close2), ~ taken under any close
  (tele.head.tilde.brace), a duplicate's span from its end
  (tele.cell.dup), the ~ count not grown (tele.cell.i.comma), + and none
  swapped (tele.head.plus), the colon not eaten (tele.cell.typed).
  Gated: bendbis-check (bb_ps2): ana's 264 files byte for byte 2.0.39's,
  upstream's 1,880 as 0e2f38f7, both Base images the same; bendbis
  (bb_ps2f): the same, m5's 1,037, the 12 goldens' and TrainDense.bend's
  C as 0e2f38f7's, 118 sampled runs as fb7f39c's (all 118 this time).
- What it bought (olimpo, mugen-ho.slice, one process at a time,
  interleaved, 16 threads, the pin's): P.bind's calls in a check of
  Box/Chain 342,015 -> 241,770; its parse (perf samples, first to last in
  the parser's modules) 322 -> 290 ms on 16 threads, 250 -> 233 on 1. The
  six files short on 12-09, --check-only, median of 11, 2.0.39 / bb_lx1
  (55b2d0d) / this: Box/Chain 0.397 / 0.407 / 0.366 s, tests/collect
  0.530 / 0.528 / 0.484, Box/RunCfg 0.385 / 0.380 / 0.357, Box/Watch
  0.360 / 0.349 / 0.320, tests/planwin 0.220 / 0.211 / 0.192, Box/Evals
  0.385 / 0.359 / 0.353: each faster than 2.0.39 by 7-13%. Left in
  ps.run's do-blocks (calls x binds): the lets' chain 2,235 x 12, the
  terms 3,087 x 8, the defs 1,157 x 18, the rows 1,299 x 9, the bodies
  2,022 x 5, the patterns about 13K, the book about 6K; Flat's fl.go 23K
  and Res's about 15K besides.

**The parser's cold jobs as frames, second part, 12-10.** The most
frequent cold jobs left: the terms, a body, a match and its rows, a let.
- PjTerms (a match's scrutinees, a row's patterns' terms), PjBody,
  PjMatch, PjRows and PjRow are ps.go's: PjBody's reads before its match
  or let a step (body.head.st: the start, the column, whether `match`,
  X.PvBh), then PjMatch or PjLocal; PjMatch's scrutinees a nested ps.go
  (PjTerms: each term, then a : ends them, else a comma), the case column
  read after them (PjMatchE, PjRowsC); rows.cond a step (rows.cond.st);
  a row's head a step (row.head.st: its column, `case`, its patterns'
  start, X.PvRh), its terms nested, their count a step (row.qs.st: as many
  as the scrutinees, the depth to close to, X.PvQs; else the terms alone,
  X.PvTs, and the error rows.count.fail's, still a do-block, the cold job
  PjRowFail), its patterns and body nested, R.P.close a step (st.close),
  the rows' end a step (rows.end.sp). Frames: PjTermsX, PjTermsE, PjBodyH,
  PjMatchE, PjRowsC, PjRowsZ, PjRowH, PjRowQ, PjRowN, PjRowP, PjRowB.
- PjLocal's chain (PjLocal, PjLocalTs, PjLocalT, PjLocalU, PjLocalW,
  PjLocalV: a let's binders, its type, its = or a write, its values, its
  patterns and body) is ps.go's: a -name (local.neg.st), another binder
  (local.more.at), the typed let's colon, position, holes and annotations
  (local.t.st, X.PvLt) and after its type the = or the cursor, holes and
  annotations put back (local.tt.st, X.PvMt), the choice between a
  statement with no = and a let (local.u.st, X.PvZ2), a write and what
  follows it (local.w.st), the + check and the = (local.let.st), a typed
  value's annotation (local.typed.sp), the ; and the depth
  (local.v.end.st); a choice that needs no read picks the next job
  (local.ts.job, local.e.job, local.v.job). Frames: PjLocalN, PjLocalA,
  PjLocalTM, PjLocalTH, PjLocalTT, PjLocalUM, PjLocalUZ, PjLocalWZ,
  PjLocalAT, PjLocalAV, PjLocalVS, PjLocalVT, PjLocalVA, PjLocalVE,
  PjLocalVP, PjLocalVB, PjLocalVF. ps.run's cases for all of them are
  gone (ParseOld.bend keeps them, for the laws).
- Laws (LAWS.bend, --verdict ALL PROOFS CHECK, 0e2f38f7, 53 s): body.*,
  rows.*, row.*, close.st (14) and local.* (29), each step against the
  statements it replaces as they were (written out in LAWS.bend:
  body.head.old, rows.end.old, row.head.old, row.qs.old, local.neg.old,
  local.more.old, local.t.old, local.tt.old, local.u.old, local.w.old,
  local.let.old, local.typed.old, local.v.end.old; Parse's rows.cond,
  local.more, local.plus, local.write.more; R.P.close) on the same state;
  where names must resolve (a write's Array.set) the Env has no namespace
  and an empty book, and where the + check reads the text, the text is
  given. Fifteen mutants (mb/psmut3.zsh, mb/psmut4.zsh), each refused:
  body.atword (body.head.match), rows.gt (rows.cond.case), rows.norev
  (rows.end), row.noskip (row.head.case), row.dep0 (row.qs.eq), close.none
  (close.st), local.neg.nosp (local.neg), local.more.minus
  (local.more.plus), local.t.noseen (local.t.typed), local.tt.nohols
  (local.tt.back), local.u.swap (local.u.let), local.w.nomore
  (local.w.more), local.let.noplus (local.let.plus), local.typed.swap
  (local.typed), local.v.nosemi (local.v.end). A first local.more.minus
  changed Parse's local.more too, the law's own reference, and passed; the
  mutant now changes local.more.at alone. The frames' order (a row added
  to the rows, the terms reversed at their end, a let's values reversed)
  is no step's: the gates see it (every body and match of the 264 files
  and the 1,880).
- Gated: bendbis-check (bb_ps4): ana's 264 files byte for byte 2.0.39's,
  upstream's 1,880 as 0e2f38f7, both Base images the same; bendbis
  (bb_ps4f): the same, m5's 1,037, the 12 goldens' and TrainDense.bend's
  C as 0e2f38f7's, 118 sampled runs as fb7f39c's.
- What it bought (olimpo, slice, one process at a time, interleaved, 16
  threads): P.bind's calls in Box/Chain's check 241,770 -> 160,051, its
  instructions on 1 thread (callgrind) 3.73G -> 3.62G; the six files,
  median of 11, 2.0.39 / a36d1ff / the pin's nix-built bendbis-check
  (1ba5622, a36d1ff's tree) / this: Box/Chain 0.434 / 0.403 / 0.399 /
  0.389 s, tests/collect 0.570 / 0.512 / 0.506 / 0.484, Box/RunCfg 0.412
  / 0.366 / 0.376 / 0.351, Box/Watch 0.398 / 0.335 / 0.334 / 0.318,
  tests/planwin 0.246 / 0.213 / 0.215 / 0.218, Box/Evals 0.412 / 0.368
  / 0.359 / 0.357: 10-28 ms more on five, tests/planwin even.

**Emission, this round** (commit f390840): all 112,073 substitutions
(h.sub, 1.39G of 2.80G work-loop entries on TrainDense.bend) came from
term_open under term_uses meeting pre-opened binders (ClO) with no os
entry; such a binder now opens to its own probes and body, as comp.ts's
FL.opens answers it. TrainDense.bend -o X.c 67.0 -> 47.0 s, the C byte for
byte as before; m5 1,037/1,037; the goldens.

## bend and bendbis: the adjunction (the user's goal, 2026-11-27)

The user, 11-27: "apply what you've learned in cata to ~/src/bendbis. I
want you to apply the adjunction and all the levels of functor (meaning
homomorphism et al). The functor should go from regular bend to bendbis
(our bend version implemented in bend) and the other functor should go
from bendbis to bend. This should be useful to get a good implementation
of bend in bend. I want correctness and more speed than regular bend. I
would like bendbis to be a good fit for ~/src/ana, so things like 64 bit
floats (the one that's missing)." And, the same day: "Any addition to
regular bend, like U64 should be very well delimited by laws."

**The two categories.** `Bend`: upstream's programs (books) and functions,
with the meaning upstream gives them (its checker's verdict, its run).
`Bendbis`: bend's programs plus bendbis's additions (F64 first), with the
meaning bendbis gives them.

**F : Bend -> Bendbis, the inclusion.** A program of upstream's is a
program of bendbis's, unchanged. What F claims is bendbis's correctness:
bendbis gives F(p) the meaning upstream gives p. The gates (milestones 1
and 2: 1,880 + 28 + 253 files, byte for byte) are F at the level of the
checker's verdicts; milestone 4 adds runs. F is compositional over a
book's files (a file's check is fixed by it and its imports' checks),
which is what lets bendbis keep checks under the digest of a file and its
imports, as cata's cache does (`CATA_CACHE`): a speed lead, planned.

**G : Bendbis -> Bend, the lowering.** Every addition is replaced by its
definition in plain Bend: an F64 by `lib/F64.bend` (Base only, no
@unsafe), so a bendbis program runs on upstream bend before bendbis runs
anything itself, and every addition has a meaning in Bend that a law can
name. The levels, as in cata:

1. *Homomorphism.* G is a fold over the term algebra: the identity on
   every form upstream has, an addition's leaf (an F64 literal, an `F64.op`
   reference, the type) to the library's term. So G commutes with every
   constructor, and with substitution.
2. *Functor.* G keeps identities and composition (G(g . f) = G(g) . G(f)),
   from 1; and files: G of an import is the import of G.
3. *Naturality.* For F64, phi: native F64 -> library F64 is the identity on
   the bits (both are `F64{hi: U32, lo: U32}`), so a square is a law:
   native `op(x)` == library `op(x)`, for each operation.
4. *Adjunction F -| G.* The unit eta: P -> G(F(P)) is the identity (an
   upstream program has no addition; gate: G leaves every one of the
   2,161 files unchanged, byte for byte). The counit eps: F(G(Q)) -> Q is
   the squares of 3: Q's native additions agree with their definitions.
   The triangles: G(eps) . eta(G) = id (G is idempotent: G(G(Q)) = G(Q),
   a gate) and eps(F) . F(eta) = id (eps is the identity on an upstream
   program).

Since eps is an isomorphism (F64's definition is exact, not an
approximation), the adjunction is an equivalence of meanings: what the
additions change is cost (a native F64 is the machine's double; its
definition is big-natural arithmetic) and convenience (literals, names).

**Every addition, delimited by laws** (the user, 11-27). An addition comes
with four things, F64's the first:

1. its definition in plain Bend: `lib/F64.bend` (IEEE 754 binary64, round
   to nearest ties to even; add, sub, mul, div, sqrt, neg, abs, the
   comparisons, from_u32, from_f32, to_f32; a NaN result is the quiet NaN
   0x7FF8000000000000);
2. its specification as its standard states it, written to be read:
   `lib/SPEC.bend` (a finite value is its exact dyadic; a result is the
   exact real rounded by a binary search over the positive bit patterns,
   the midpoint compared exactly, ties to even, past the greatest finite
   value plus half its ulp infinity; zeros, infinities and NaN by IEEE
   754's tables). It shares only the big naturals with F64.bend; its
   rounding is another algorithm (search and compare, not shift, round
   bit and sticky bit);
3. laws: `lib/LAWS.bend`, proven (`bend lib/LAWS.bend --verdict`: ALL
   PROOFS CHECK, 21 s): for every input sub = add of the negation, is_ne =
   not is_eq, neg(neg(x)) = x, abs(abs(x)) = abs(x) (with Word and U32
   lemmas: xor twice, and idempotent), and IEEE 754's rule table at 23
   named inputs, each proven by computing it (signed zeros, ties to even
   both ways, overflow, gradual underflow, an underflow tie, division by
   zero, NaN's cases, -0 = +0, sqrt's). `lib/OPEN.bend`: the laws that
   delimit each operation, op(a, b) == SPEC's op(a, b) for every input,
   stated and not yet proven (8 TODOs);
4. gates against outside oracles, each with mutants:
   `lib/tests/run.zsh BEND N OUT` holds F64.bend against the machine's
   double (lib/tests/Oracle.hs: GHC's Double, x86-64 SSE2) on IEEE's
   special values (every pair of 30) and N pseudo-random cases in three
   sections (random bits; exponents near each other, for cancellation and
   every alignment; exponents at the range's ends, for overflow,
   underflow and subnormals, and F32's range for to_f32);
   `lib/tests/spec.bend N` holds OPEN.bend's laws on the same kinds of
   inputs.

Measured 2026-11-27 (olimpo, upstream bend 0e2f38f7):

| gate | cases | differ |
|---|---|---|
| F64.bend against the double, N = 200,000 | 5,606,360 lines | 0 |
| OPEN.bend's laws (F64.bend against SPEC.bend), N = 20,000 | 488,192 checks | 0 |
| mutant: ties away from zero, not to even | 62,360 lines; 12,992 checks | 122; 78 |
| mutant: the far operand stood in for from 52 bits apart, not 60 | 62,360 lines | 106 |
| mutant: the quotient one bit short | 62,360 lines | 4,993 |
| mutant law: add.tie_down claims 1 + 2^-52 | `--check-only` | refused |

F32 (2026-11-28, olimpo, upstream bend 0e2f38f7): `lib/tests/f32.zsh
BEND N OUT` holds Base's F32 natives (add, sub, mul, div, sqrt, neg,
is_lt, is_eq) against SPEC.bend's s32 operations (`lib/NATIVE32.bend`'s
laws), on the C and the JS upstream builds from `lib/tests/f32.bend`:
F32's 28 specials (every pair) and N pseudo-random pairs in three
sections (random bits; exponents near each other; at the range's ends,
for overflow, underflow and subnormals). A result is the spec's when its
bits are, or both are NaN.

| gate | checks | differ |
|---|---|---|
| C, N = 20,000 | 486,272 | 0 |
| JS (node), N = 20,000 | 486,272 | 0 |
| mutant: ties away from zero, not to even (SPEC's near.mid), C, N = 2,000 | 54,272 | 212 |
| mutant: a product's exponent one too big, C, N = 200 | 11,072 | 843 |
| mutant: x + -x is -0, C, N = 200 | 11,072 | 27 |
| mutant: sqrt(-0) is +0, C, N = 200 | 11,072 | 28 |
| mutant: -0 < +0, C, N = 200 | 11,072 | 5 |

**What ana needs that upstream Bend has but does not delimit** (11-27,
ana d4cafc4, bend 2.0.39):

1. *F32.* Base's F32 operations are laws with a type and nothing else
   (`law F32.add: for a: F32, for b: F32, F32`: "base's are native"),
   and ana calls them about a thousand times (F32.add 170, mul 141, div
   101, show 88, from_nat 69, sub 63, is_eq 52, neg 37, max 29, abs 27,
   exp 25, sqrt 19, log 16, is_le 16, is_lt 12, pow 7, ...). The checker
   does not compute them (a native is opaque to it); the compiler does
   (comp.ts 170-200): add, sub, mul and div as C float arithmetic, or in
   JS as the double's result rounded to F32 (`Math.fround`), both the
   correctly rounded F32 result (53 >= 2 * 24 + 2), and sqrt as the
   double's sqrt rounded to F32, correctly rounded too; so SPEC.bend's
   rounding at F32's format (already there for to_f32) states those five
   exactly (done 11-28: SPEC.bend's s32 operations, NATIVE32.bend's
   laws, tests/f32.zsh, the F32 table above). exp, log, pow, sin, cos, tanh and the rest are the double libm
   of the executor (C's, the JS engine's, CUDA's on the GPU, where ana's
   gate already saw expf differ) rounded to F32: no law holds for them
   today; delimiting them needs a definition (correctly rounded, through
   F64) that every executor computes.
2. *Foreign effects.* ana's `bend/effs/bulk.c` (2,822 lines) behind 9
   foreign defs in `bend/BulkIo.bend` (bk.gemm, bk.mm, bk.mm.q, bk.einsum,
   bk.einsum.q, bk.einsum.seq.q, bk.sync, bk.read_f32be,
   bk.write_f32be), and `wall.c` (the clock). upstream counts each as a
   promise (SOME PROOFS FAIL), and ana's tests hold the products and
   einsums bit for bit against Bend references (Bulk.bend's gemm,
   einsum.ref) on cases. The law to state for each: bk.op(x) ==
   ref.op(x), with the reference in plain Bend.
3. *The fork.* `~/src/bend2` ft-kernels (977a2d98) adds 501 lines of
   Base (File.read_f32be and write_f32be, ArrayView, Array.gemm, the
   einsum machinery Ex, Ix, View, Es with Array.einsum.ref and .prim,
   Array.mm) and 2,365 lines of comp.ts kernels. ana no longer pins it
   (upstream 2.0.39 and bulk.c instead); its content lives on in bulk.c.
4. *Upstream's own unchecked parts* ana leans on: Base's @unsafe
   Array.fork (Bang/Gemm.bend and Bang/GlaScan.bend) and `!`.

The user, 11-27, on these two readings of the functors: "F includes
upstream programs; G translates bendbis's additions back to plain Bend"
(confirmed); and on additions: "I said U64, but might be F64 what I was
referring to. Whatever ana needs should be what gets implemented extra to
what regular bend has." So the additions are what ana needs, each with
the four things above: F64 first; U64 only if ana comes to need it (it
does not today: ana's clock is a Nat, its counters U32).

**(a) F64 in bendbis: done 2026-11-27.** What a bendbis program writes:

    import Base
    import F64                     # the bare import upstream refuses

    def area(+r: F64.F64) -> F64.F64:
      (3.141592653589793d * r * r : F64.F64)

The type is `F64.F64`, the operations `F64.add`, `F64.sqrt`, ...
(`lib/F64.bend` under the alias F64), the operators `+ - * / < <= > >=`
through `(.. : F64.F64)` (the library's `F64.add` .. `F64.is_ge`, each
the operation itself), and a literal is F32's with a `d` after it and no
name character after the `d`: `1.5d`, `1.0e-3d`, `0.1d`, the nearest F64
to the decimal, ties to even (`F64.of_dec`: the exact rational rounded
once; a literal past the greatest finite F64 is left as written, and
upstream then refuses it as an F32 literal out of range).

- *G is `src/Lower.bend`*, on a file's text: a header line `import F64`
  (spaces and a comment after it at most) becomes `import REL as F64`,
  REL the path from the file's directory to `$BENDBIS_LIB/F64.bend`
  (default `$HOME/src/bendbis/lib`; upstream's import rule needs REL's
  segments to be plain names, so the lib may not sit under a dot-directory
  or the nix store); past the header, each `d` literal in code (not in a
  comment, a string or a char, not inside a name) becomes
  `F64.lit(HI, LO)`. A file with no bare `import F64` comes back as it
  is: that is eta. `bendbis lower FILE` prints G(FILE).
- *bendbis reads Q as G(Q)*: the loader lowers every file it reads, so
  bendbis's checks of Q are its checks of G(Q), by construction, and the
  messages quote G(Q)'s lines. In the checker an F64 is its definition
  (eps is the identity); a native F64, the machine's double, comes with
  bendbis's compiler (milestone 5), and then eps's squares are laws to
  prove or gate.
- *Homomorphism, at the text*: G moves no token but an addition's leaves
  (the bare import, a `d` literal), so the term bendbis parses from G(Q)
  is Q's with each leaf replaced: the fold over the term algebra of 1.
- *Gates*, `gate/adj.sh` (one machine, upstream at the pin for every
  set), measured below: F again (milestone 2's gate, byte for byte, with
  the loader lowering); eta (G the identity on every file, byte for
  byte); and on bendbis's own programs (`lib/tests/native/`: laws by
  computation, a failing law, the operators, a literal out of range, no
  import, the import twice, the lexer's corners): G(Q) has no bare import
  left, G(G(Q)) = G(Q), bendbis on Q prints what upstream prints on G(Q),
  byte for byte, exit codes too, and upstream refuses Q itself.
- *F64.of_dec's gate*: `lib/tests/dec.bend` against Oracle.hs's reading
  of the same decimal text (GHC's `read :: Double`: the exact rational,
  rounded to nearest, ties to even), on chosen decimals (the range's
  ends, the halfway point to the least subnormal and its neighbours,
  1e100000 and 1e-100000),
  random ones over the whole exponent range and past it, the exact
  midpoints between neighbouring doubles (normal and subnormal: up to
  770 digits) with the decimals one unit below and above each, and long
  ones: N = 50,000, 250,025 lines, 0 differ; two mutants (the sticky bit
  dropped; 50 bits of quotient, not 57) differ on 643 and 1,498 of
  10,025.

`gate/adj.sh`, olimpo (16 threads, 12 files at a time), 2026-11-27,
upstream at the pin (0e2f38f7, HEAD for ana's files too), ana at d4cafc4:

| gate | files | as required | otherwise |
|---|---|---|---|
| F: bendbis --check-only as upstream, byte for byte (tests and base.bend) | 1,880 | 1,880 | 0 |
| F: the guide's examples | 28 | 28 | 0 |
| F: ana's bend/ (slowest: CorpusV2.bend, 118.8 s) | 253 | 253 | 0 |
| eta: `bendbis lower FILE` is FILE, byte for byte | 2,161 | 2,161 | 0 |
| G on lib/tests/native: bendbis on Q as upstream on G(Q); no bare import in G(Q); G(G(Q)) = G(Q); upstream refuses Q | 7 | 7 | 0 |

On the way, a speed bug: bendbis's term_snf (what an error prints) shared
nothing, so printing the failing side of an F64 law reduced each shared
value once per path to it: `lib/tests/native/fail.bend` took about 550 s
(by difference, in a run of all seven; a twin whose sides are U32s did
not finish in 120 s), upstream 0.4 s. term_snf now keeps one store of cells, as term_compare
does, dropped when the normal form is done: 0.98 s, the same bytes.
Still slower than upstream on F64's heavy laws by computation (`F64.div`
6.9 s against 1.2 s, `F64.sqrt` 38.7 s against 4.5 s, each one law in
its own file): the store is a trie (`ct.get` 16% of the samples) and the
runtime's reference counting (`span_fade` and `term_drop`, 52%); R2 and
R4 below.

**Next, in order.** (b) F32 delimited: SPEC's F32 operations, and laws stating
Base's natives equal them: axioms to upstream (its natives are opaque),
held by running its C and JS targets against SPEC on inputs (done
11-28 for add, sub, mul, div, sqrt, neg, is_lt, is_eq: NATIVE32.bend, 8
axioms, and tests/f32.zsh), and theorems in bendbis once its F32 natives
are F64.bend's code (to come). (c) The proofs of
OPEN.bend, through the exact value: big naturals' arithmetic against
Nat's, then rounding. (d) Speed: DESIGN's
R1-R4 and the per-file cache that F's compositionality allows.

(c), started 2026-11-28 (the user, 11-28, to "Should I add 32-bit
integer operations as axioms, each checked by tests, so I can try to
prove the 8 F64 laws from them?": "Yes"). No axiom is needed after all:
Base defines U32 as `U32{Word(32n)}` and every U32 operation as Word's,
bit by bit, so what F64.bend's U32 arithmetic computes is provable from
Base's own definitions (Base's `U32.add_comm` is proven that way).
`lib/NUM.bend` holds those proofs (`bend lib/NUM.bend --verdict`: ALL
PROOFS CHECK), each stated as "the Nat side == the Word side": so far
`w.cmp` and `u32.cmp` (Word.cmp and U32.cmp are Nat.cmp of Word.to_nat's
values; a mutant that swaps the operands is refused), and Nat's algebra
the next steps use (add's zero, successor, commutativity, associativity,
swap; double as a sum; mul's zero, successor, commutativity,
distributivity, associativity; Nat.cmp kept by adding on the left). The
order from here: the values of Word's add, sub, and, or and shifts, and
of U32's at F64.bend's masks; then big naturals (big.of2, big.cmp,
big.shl) against Nat; then is_lt and is_eq (key's order is the order of
the values), to_f32, and last the rounding laws (add, sub, mul, div,
sqrt). Big Nat literals cannot be computed by the checker (Nat is unary:
65535n overflows its stack), so the proofs stay symbolic.

`lib/ORD.bend` (11-28, `bend lib/ORD.bend --verdict`: ALL PROOFS CHECK;
five mutants refused) starts is_lt and is_eq. It reads a U32 as fields,
`hi.of(f, e, s)`: 20 bits of fraction, 11 of exponent, the sign, joined
by `w.app`. Proven: comparing two appends (`cmp.app`); and, or and not
part by part; and with zeros or ones, or with zeros; `flip` (Word.cmp's
other order, and not reverses it); U32 and, or, not and cmp on fields
(`hi.and`, `hi.or`, `hi.not`, `hi.cmp`); F64.bend's literal masks as
fields; and `dec.sign`, `dec.abs`, `dec.frac`, `dec.setsign`, `dec.sh20`,
`dec.ex`, each of F64.bend's mask operations as an operation on fields.
First law between the two files: `nan.same`, SPEC's `cls.nan` is
F64.bend's `is_nan`. Next: the classes (zero, infinity, finite) on
fields, key's order on fields, then is_lt and is_eq up to one lemma
about SPEC's exact arithmetic (finite magnitudes compare as their bit
patterns), which needs big naturals against Nat.

### Natives: the machine's double where the def is known (2026-12-24)

The user, 12-24: "I want this for bendbis. I also want to keep
correctness even if we have to use vanilla bend2 for it. Pause work on
AAS and work on bendbis to get our correct F64. Any improvements already
in bendbis over vanilla bend2 should be kept (if correctness is kept
too)." ("this": bendbis turning AASpectra's D.F64, F3 and Sse operations
into C double and float.) Then, on the plan: "run plan with your
recommendations to a finish": F64 in bendbis, vanilla bend2 the reference
to test against; exact answers by default (a margin only where an
answer is changed on purpose, with its own spec and tests); one NaN
where the tests have to treat NaNs.

*What changed in the plan, and why.* The plan said AASpectra would move
from bend-collections' f64 to `import F64`. It does not need to: the
natives are tied to the library, not to a type of bendbis's own, so
AASpectra keeps its source and its libraries, and vanilla bend still
builds it unchanged (the rule: extend the library we have, do not copy
it). `lib/F64.bend` gets natives too, so `import F64` is native as well.
And the natives keep every library's NaN rule bit for bit (bend-collections'
and lib/F64's canonical quiet NaN, Sse's x86 NaNs, Float32's cvtsd2ss),
so nothing needs "one NaN" or a margin: AASpectra's answers stay the
same bytes as vanilla's, and as Borland's where they were.

*How* (`src/Native.bend`, about 330 lines; Em4's unit.spin and Ca's
flat.go, a few lines each; Comp's emit.io one). A def the emitter calls
with its numbers unboxed is a spin: a C function on words, an F64 its two
U32s (`spin_X(e, o, r0, r1, r2, r3)`, the answer in o[0], o[1]). For a def
in the table, the spin's body is a native's few lines of C on a double
(the words joined into a u64, read as a double, the operation, the
library's NaN rule, the words out) instead of the def's body, and the
def counts as flat whatever its body (Float32.add's calls a def with a
closure; its callers now spin too). Nothing else in the C changes: no
runtime addition, no other def, no lay.

*Known by its bytes.* A library is its files' bytes: each file a
fingerprint (FNV-1a and djb2 over the bytes, and the length), the
library the fingerprints of the files its meaning rests on (f64.bend and
num, u64, w64, natural, pow2; Sse.bend and those; Float32.bend, Sse.bend
and those; lib/F64.bend). If one byte differs, the library gets no
natives and its Bend code runs: an edit can make a build slower, never
wrong. BENDBIS_NATIVE=off gives the C as before natives (gate: the same
bytes as before this change, Gate.bend and AASpectra's folder shape);
BENDBIS_NATIVE=show prints the fingerprints and the libraries matched.

*The squares.* DESIGN's adjunction asks native op(x) == library op(x)
for each operation. `gate/native/gate.sh` (Gate.bend: 36 natives on a
pair, as bits): vanilla bend 2.0.39, bendbis with natives off and with
them on, on the 32 x 32 chosen pairs (zeros, infinities, quiet and
signaling NaNs of both signs and payloads, the subnormal and normal
ends, ties of rint and of rounding to binary32, binary32's ends) and 16
seeds x 100,000 drawn ones (whole exponent range, near 1, tiny, huge and
NaN, binary32 values and their ties, near whole numbers, x itself and
near -x): 1,601,024 pairs, the three outputs the same bytes. Nine
mutants of the natives' C (a NaN answer not canonical; Sse's source NaN
not quieted; lt as le; rint as round; div as a product by the
reciprocal; lib/F64's words swapped; Float32.to_bits's last bit lost;
Float32.add not rounded to binary32; lib/F64's last bit flipped) each
differ. These are tests, not proofs: the natives trust the machine's
IEEE arithmetic as the C lane trusts its F32 (NATIVE32.bend's axioms);
lib/OPEN.bend's laws, once proven, make the Bend side exact, and the
square stays a gate.

*AASpectra* (wt79 at 6267efa8, shapes 85-107's sweeps: every request of
each shape's all.txt and crossed.txt): each shape's function built by
vanilla bend 2.0.39 and by bendbis with the natives, 2,734 requests,
every output, message and exit code the same bytes.

### Huge pages, and a double in one piece (2026-12-27)

The user, 12-27, on AASpectra's speed against its C++ (4 to 10 times
slower on a fit, one thread): "One-word doubles in bendbis: same
answers, C-like loops, fewer list nodes".

*Huge pages (done).* With the natives on, the C asks the kernel for
2 MB pages for the runtime's anonymous mappings (its heap, its stack):
`madvise(MADV_HUGEPAGE)` in a shim in the runtime's first hole (after its
includes; `#define mmap bendbis_mmap`), Linux only, off the GPU's
compilers. The runtime's text stays upstream's and BENDBIS_NATIVE=off
still gives upstream's C. AASpectra's project 11 (a fit of lists): 383
million address-cache misses in 19 s; 19.8 s -> 15.6 s with the shim,
the same bytes, 80 -> 96 MB at most. The natives' gate passes with it.

*What a double is today, measured.* In a def's registers: its two U32
words (clang joins them). In a cell of a datatype with no type
parameter: the two words in the cell itself (`DCon{h: F64, t}` is one
node of three words: upstream's lays do this already). In a cell of
`List<&2, F64>`: a pointer to a node of its own (`Bits{lo, hi}`), since
the list's cell is laid out once for every element type; and where the
list is shared, each of the two nodes has a count cell, so a number is
four things in memory and a read is four loads, each waiting for the one
before. In an array: `Array<F64>` is an array of such pointers, so the
libraries keep two `Array<U32>` (the low words, the high words).

*What cannot be done.* A double inline in a generic cell as one word. A
term is 64 bits: bit 63 the shared flag, 7 bits of tag, 16 of aux, 40 of
place; the runtime's walks (drop, keep, seal) leave a word alone only
when its tag is 0 or 1. That is 57 bits a word may carry untouched, and
a double has 64 that all matter (every bit pattern is a value of
`Bits{lo, hi}`). Changing the term is changing upstream's runtime, which
bendbis does not edit.

*What can: the number in the cell.* A cell of `List<&2, F64>` laid out
as `[lo, hi, tail]`, as a monomorphic list's is. Measured on
`ow/Ds.bend` (a + b on lists of 4000 numbers, then summed, 20,000
rounds, natives on): 0.65 s the generic list, 0.57 s the monomorphic
one; with the sum list shared (summed twice), 2.44 s against 1.91 s.
So 1.15 to 1.3 times on list work, one node a number instead of two.
The work: a datatype's lay taken at its type arguments (a field of a
parameter's type gets the argument's lay when that is a few words), and
every def with an erased type parameter compiled once per lay it is
called at, as a template's copies are; where a value passes into code
that knows no element type (a closure's argument, a def not
specialized), the cell's old form, made at the border. Gate: the
natives' gate, upstream's tests the same bytes with the natives on and
off, AASpectra's 13 projects.

*Then the array.* A double in an `Array<U32>` as two words side by side
(2i, 2i + 1) read and written by a library def with a native (one
8-byte load): one array a vector instead of two, and the loop's C is a
C loop on doubles. Today's butterfly: 12.7 ns on two arrays of words,
2.4 ns on Bend's F32, 1.8 ns in C.

*What this does not reach.* A fit on lists runs 7 times the C++'s
instructions (perf stat, project 11: 104 billion against 15.4, and 81.6
billion cycles against 6.5; 383 million address-cache misses against
225 thousand): a number in a list is made, counted and freed a cell at
a time. The cell with the number in it takes a part of that; C's speed
takes the fit's inner work on arrays, in AASpectra's code.

### The pool on a warm core, and leaves (2026-12-27)

The user's goal: AASpectra's fits as fast as the C++, on all cores. Two
things in the host's thread pool cost a program that forks now and then
and runs as one stream in between; both are in the C lane only.

*The pool on a warm core* (`src/Pool.bend`; with the natives on, as the
huge pages: `BENDBIS_NATIVE=off` is upstream's C byte for byte). The
runtime's text stays upstream's; Pool.bend is a list of edits by line,
each line named whole and found exactly once, or the build fails.
Upstream's pool wakes every thread at each turn and the thread that ends
a join goes on with what follows it, so the stream moves to another core
at every fork, one that was asleep at its lowest clock. Measured on
AASpectra's project 7 (Ryzen 3700X, schedutil): one thread 0.65 s; eight
threads 1.05 s; eight threads held to one core 0.78 s. The edits: the
main thread takes a turn's first unit; a worker that ends a join when no
other thread is in the turn leaves the continuation to the main thread
(`pool_hand`), which runs it once the turn is over as monk_step would
have; `+RTS --spin N`, a waiting thread spins N microseconds before it
yields and sleeps (0 by default: upstream's wait). Eight threads after
them: 0.77 s. The answers are the same: which thread runs a task is not
part of them.

*Leaves* (`src/Leaf.bend`, `BENDBIS_LEAF`). The runtime runs a def that
can reach a fork, or apply a closure when some lambda can, as tasks with
frames on the heap (so its forks can fork), and the others on the stack.
That split is by reachability alone and is only a choice of how to run:
a def run on the stack takes none of the forks under it and answers the
same. `BENDBIS_LEAF` names defs to run on the stack whatever they reach
(a def's key, whole or from a "/" on: `Levenberg:lanes.seq`,
`bend-json/Double:db.if`), separated by commas: a leaf's segments are
fork-free in FID_T, and reaching a leaf makes no def forking. A name
that is no def's fails the build; unset, the C is as without it. Two
uses, both measured on AASpectra:

- A lazy choice given two thunks (`db.if`, `js.if`) applies a closure,
  and with one lambda in the program that forks (an IO continuation)
  every def over it was a forking one: 470 defs, the checks, the number
  texts and the files among them, ran in heap frames between the real
  forks. With the three such defs leaves: 144. Eight threads now take
  what one takes on the fits that have nothing to run side by side
  (project 7: 0.74 -> 0.63 s; 12: 0.27 -> 0.23).
- A fork's branches that are each long and as many as the threads (a
  gradient's stretches). Left to the pool, a branch that forks further
  down is first run up to that fork by the one thread that grows the
  turn, branch after branch, and then goes on in heap frames, stopping
  at every turn's end; which branches went that way depended on a
  millisecond's budget. With the branch a leaf each runs whole on its
  thread (project 6: 1.13 to 1.66 s -> 0.95; 1: 1.26 to 1.78 -> 1.10).

Gate: the natives' gate (PASS); `gate/native/Gate.bend`'s C the same
bytes as before with the natives off, and with them on and no leaf the
same as with Pool.bend alone; AASpectra's 13 projects the same bytes at
1 and 8 threads.

## Architecture: bendbis's modules over bend.ts

bend.ts holds terms in two forms: an `LTerm` (first order, de Bruijn-ish
indices) and an `HTerm` (higher order: a binder's body is a JS closure).
Bend has closures but no mutable cells and no `typeof`, so bendbis keeps
one first-order term type, `Tm` (Core.bend), and an `HTerm` whose binders
are closures as data: an environment and the `Tm` body to read in it
(High.bend). The share cells bend.ts's checker mutates (`Var.v`, `Var.c`)
will be explicit maps threaded through the checker (milestone 2).

| bendbis module | bend.ts / main.ts | what |
|---|---|---|
| `src/Text.bend` | (JS strings) | a file as JS holds it: UTF-8 bytes decoded as WHATWG does, then UTF-16 code units, one `U32` each, so every offset, span and column counts what bend.ts counts |
| `src/Core.bend` | Core, Constructors (245-500) | `Tm` (bend.ts's 24 term forms; a span is `NoSp` or `Sp{file, beg, end}`), `Pat`, `Body`, `Row`, the declarations the parser leaves (`Dcl`), errors (`Er`), quantities |
| `src/Num.bend` | F32, `f32_round`, `f32_show` (1160-1240) | exact decimal to F32 (ties to even) and the shortest round-trip decimal, as JS's `String(Number(..))` spells it, over 16-bit-limb big naturals |
| `src/Show.bend` | Show: `name_key`, `name_show`, `term_show` (1199-1500) | names through a file's aliases; every sugar (Exists, Nat, lists, tuples, arrays, chars, strings, words) |
| `src/High.bend` | `term_higher`, `term_lower` (666-850) | one recursive machine (`hm.go`) over jobs; the environment is an index-keyed trie (see "What bendbis does differently") |
| `src/Lex.bend` | Parse: state, `parse_skip` .. `parse_name` (1540-1680) | the parser's state (`St`: cursor and environment) and monad `P(A) = St -> R<A>` (a value and the next state, or bend.ts's thrown `Err`) |
| `src/Res.bend` | Binders, Quant, `parse_reso`/`own`/`fresh`/`fill`, `INFIX` (1681-1760, 2050-2090) | names and binders, the operator table |
| `src/PHelp.bend` | literals, `parse_char`, NUMBER, `lit_of`, `lit_step`, `term_write`, `parse_bind`, `tele_bind` | the parser's parts that need no recursion into it |
| `src/Flat.bend` | Flatten: `body_sub`, `match_flatten`, `body_flatten` (2694-2880) | nested patterns to lambda-matches, one recursive def over jobs |
| `src/Parse.bend` | Term, Body, Tele, Book: `parse_term` .. `parse_book` (1807-2690) | one recursive def, `ps.go`, whose jobs are bend.ts's mutually recursive functions (Bend refuses mutual recursion) |
| `src/Err.bend` | `err_show`, `err_lost_type` (1500-1538) | errors as bend.ts prints them, the caret in UTF-16 columns |
| `src/Path.bend` | node's `path.posix` | normalize, resolve, relative; the import path rule |
| `src/Load.bend` | `book_load` (940-1040) | import lines, one load per real path, cycles; Base parsed once a process and shared as a layer |
| `src/Wnf.bend` | WNF, SNF, Compare (2880-3330), `term_apply`, `lhs_ext`, `lit_step` | the checker's book (`Td`), the whnf machine (frames, the stuck call it rebuilds), `term_snf` lowered (what errors print), `term_compare` as a work list (the rigid pass, then the book) |
| `src/Check.bend` | Check (3330-3917): `term_infer`, `term_check`, `tele_check`, `term_check_kind`, `uses_close`, `term_descend`, `book_adt`, `ctx_dead`, `def_check`, `def_inst`, `term_key` | one recursive def, `ck.go`, whose jobs are the rules' premises, in a state monad `K` (the book as it grows, template instances, the names a def refers to) |
| `src/Valid.bend` | `book_valid` (3917-4021); main.ts's `book_read` TODO count, `cli_verdict`, `book_promises`; `err_show` with a context | the book from the loader's files, its events, the verdict and its flood |
| `src/Gate2.bend` | main.ts `--check-only` | `bendbis FILE --check-only`, and `bendbis gate2` |
| `src/Main.bend` | main.ts | the command line |
| `src/LAWS.bend` | | laws about bendbis's own functions, proven in Bend |

To come, in this order:

| milestone | bend.ts / comp.ts | bendbis |
|---|---|---|
| 4 | `term_snf` run of `main`, IO's interpreter | `src/Run.bend` |
| 5 | comp.ts: layouts, ANF, Emit, the C emitter and the C runtime it carries as text (3132-6454) | `src/Comp*.bend` |
| 6 | comp.ts's device dialects (CUDA through NVRTC) | `src/Cuda*.bend` |

Each recursive pass is one def over a job type (bend.ts's mutually
recursive functions are its jobs), on fuel: `4294967295n` steps, a bound no
input reaches, so a pass ends only by answering (an exhausted fuel is a
`bendbis:` error, never a silent result). No `@unsafe` anywhere.

## The gates

Every gate compares against upstream's own output; nothing is a golden
written by hand. Gates run on delfos.

**Milestone 1, the front end.** The files: upstream's `bend2/base.bend`,
every `.bend` under `tests/` (1,879), the Bend code blocks of `guide/*.md`
(the guide holds no `.bend` file), and ana's `bend/` tree (253 files, at
d4cafc4).

1. N/N: every file upstream gets past parsing, bendbis parses.
2. The printer round trip: for every file bendbis parses, every term of its
   own declarations (each type, value and constructor type, normalized:
   `term_lower(term_higher(t))`), printed by `src/Print.bend` as Bend
   source and parsed again as the file, where the file is, under the
   file's own import lines, comes back the same term (spans and binder
   names aside; a datatype applied to no arguments, which has no spelling,
   comes back as a reference to it). The printer uses no sugar that reads
   back as another tree, names every binder by its depth, and spells a
   Base name an alias shadows through the sugar that reaches it. A term
   over the size cap (`BENDBIS_RT_CAP`, 2,000,000 nodes) is counted, not
   printed.
3. Every file upstream rejects at parse time, bendbis rejects with
   upstream's output byte for byte (`SOME PROOFS FAIL`, the message, the
   location and caret, the notes). Upstream's output marks a parse-time
   rejection: an error with no context and no def at its location (every
   error the loader, the parser and the flattener throw, and no error the
   checker throws but "a fresh ~ binder name", which is excluded by name),
   or main.ts's "PROOF.bend must import ./LAWS.bend". A file bendbis
   parses whose upstream output is such an error fails the gate.

The gate is `gate/m1.sh`: it builds bendbis, saves upstream's
`--check-only` output for every file (HEAD for upstream's, 2.0.39 for
ana's), and runs `bendbis gate1` over each set; bendbis decides every
verdict.

Status, 2026-11-21 (delfos, `gate/m1.sh`, 29.5 min): passed.

| set | files | rejected at parse time, as upstream (byte for byte) | parsed | of those, rejected by upstream at parse time | terms round-tripped | round trips failed |
|---|---|---|---|---|---|---|
| upstream's tests and base.bend (HEAD) | 1,880 | 214 | 1,666 | 0 | 21,496 | 0 |
| the guide's examples (HEAD) | 28 | 7 | 21 | 0 | 73 | 0 |
| ana's bend/ (2.0.39) | 253 | 0 | 253 | 0 | 30,062 | 0 |

Three of ana's terms are over the cap and were not printed: CorpusV2.bend's
`c2.args` (11,402,874 nodes) and one each in tests/Sim.bend and
tests/SimDrive.bend. Printing and reading `c2.args` back passed 9 GB in 3.5
min and was stopped (delfos has 15 GB); those three wait for milestone 3,
whose shared expansions should make them fit.

**Milestone 2, the checker.** `bendbis FILE --check-only` prints what
upstream prints, byte for byte (stdout and stderr, the exit code), on all
1,879 tests and ana's 253 files (2.0.39 for ana).

The gate is `gate/m2file.sh` over each set, 8 files at a time on delfos (one
bendbis process a file, as upstream is run): bendbis's output and exit
code against upstream's saved ones (milestone 1's), byte for byte.

Status, 2026-11-21 (delfos): passed. Every file gives upstream's output
and exit code, byte for byte, within its timeout (60 s a test, 300 s an
ana file).

| set | files | as upstream, byte for byte | otherwise | timed out | slowest |
|---|---|---|---|---|---|
| upstream's tests and base.bend (HEAD) | 1,880 | 1,880 | 0 | 0 | 6.2 s |
| the guide's examples (HEAD) | 28 | 28 | 0 | 0 | |
| ana's bend/ (2.0.39) | 253 | 253 | 0 | 0 | 152.8 s (CorpusV2.bend) |

Before share cells, 8 files gave no output in time (2 tests at 60 s, 6 of
ana's at 300 s); with them, `u32_native_model` takes 5.7 s and
`conversion_shared_cells_three_way` 0.5 s. Those two needed bend.ts's
share cells: in
`tests/base/u32_native_model.bend` Base's U32 ops run bit by bit on 32-bit
words and each carry is read twice; `conversion_shared_cells_three_way`
compares 18-deep chains of `+a(n) = m(a(n-1), a(n-1))`, which bend.ts
walks once by linking cells it found equal. ana's six are
CorpusV2.bend and the five files that import it (`c2.args`, milestone 1's
11,402,874-node expansion). bendbis's share cells are scoped to one
comparison (term_compare) and dropped when it answers, so no cell reaches
the checker's terms (below, "What bendbis does differently").

**Speed: bendbis against upstream.** The goal (2026-11-21): bendbis's wall
time under upstream bend's on the same inputs, every gate still exact.
Measured on delfos, both run one process a file (`gate/time.sh`, 4 files
at a time for a corpus; a single file three times, the middle run), upstream
at HEAD under bun (2.0.39 for ana):

| input | upstream | bendbis | bendbis / upstream |
|---|---|---|---|
| upstream's tests and base.bend (1,880 files) | 223.6 s, 263.5 s | 187.7 s, 193.6 s | 0.71 to 0.87 |
| the guide's examples (28) | 1.44 s | 1.40 s | 0.97 |
| base.bend | 0.126 s | 0.219 s | 1.74 |
| a file with no `import Base` (10 defs) | 0.030 s | 0.003 s | 0.10 |
| ana's bend/Everything.bend | 1.01 s | 4.10 s | 4.1 |

(2026-11-21, b612125, after share cells; the tests twice each, back to
back, bendbis first then upstream first; the no-Base row is from before.
Before share cells the tests took 272.3 s against upstream's 209.4 s, one
file out at 120 s.)

2026-11-21, daa5541 (lookups that stop where they answer), delfos quiet,
the single files five times each, the median:

| input | upstream | bendbis | bendbis / upstream |
|---|---|---|---|
| upstream's tests and base.bend (1,880 files, 4 at a time) | 250.8 s | 171.2 s | 0.68 |
| the guide's examples (28, 4 at a time) | 2.85 s | 2.74 s | 0.96 |
| base.bend | 0.118 s | 0.213 s | 1.81 |
| ana's bend/Everything.bend | 1.064 s | 3.879 s | 3.65 |

Everything.bend went from 4.030 s (d88b5bb, the same session) to 3.879 s.
Still faster on the tests and the guide; still slower on base.bend and
ana, the goal's two inputs.

**Where the time goes** (delfos, 2026-11-21, d88b5bb: perf on a build with
frame pointers (`$CC` a clang with `-fno-omit-frame-pointer`; bend honors
`$CC`), and a scratch build that prints `IO.now`
between phases):

| phase | base.bend | Everything.bend |
|---|---|---|
| reading Base (base.bend: reading the entry) | 149 ms | 144 ms |
| checking Base | about 70 ms | 75 ms |
| reading the entry's 63 other files | | 1,340 ms |
| the book's terms to HTerms, and the verdict | | 120 ms |
| book_valid, the checks themselves | | 2,330 ms |
| upstream's whole run | 118 ms | 1,064 ms |

By module (samples charged to the first Bend def on the stack), reading:
Lex 24%, Core 19% (map reads and their string compares), Load 9%, closure
calls 8%, Parse 7%, Text 6%, Res 6%, List 6%, String 5%. Checking: Wnf 44%
(the share-cell store about 17%, `ct.get` alone 11%; book reads, `td.get`
and its compares, about 14%), Check 15%, High 13% (term_higher, each time
a binder is opened, as bend.ts's closures do), Core 8%, Map 5%, String 5%.
Under all of it is the runtime: `term_drop` 37% and `span_fade` 18% of all
samples, freeing and reference counting (reading a shared cons cell costs
an atomic increment and decrement), so every name compare costs that per
character. There is no single hot spot left: the gap is spread over the
representation (names as cons-list Strings, in tries keyed by the
string's bits; HTerms rebuilt at each binder opened) and the runtime's
memory traffic. Upstream runs the same algorithms JIT-compiled with hashed
strings, and uses about 14 s of CPU on 8 threads for its 1.06 s (bun's
collector and compiler); bendbis uses 3.9 s on one.

**Parallel checking, tried and not kept.** Bend's parallel let (`a b =
f(x) g(y)`) runs on every thread: on delfos a pure loop split 16 ways ran
4.5x faster on 8 threads, reads of one shared map 3x. A parallel
book_valid was built (each event first tried, all at once, on the state it
would see if no earlier event had minted a template instance; then the
events in order, a try that minted nothing reused, any other checked
again): the tries took 1.05 s against 2.7 s on one thread. But 328 of
Everything's 2,196 bodies mint instances and were checked again, in order
(about 1.0 s); and once a fork is reachable from any closure, the runtime
runs every closure call (`Clo~apply` reaches every closure) as code that
may fork, which on 2 or more threads made the parser's and checker's
closure-heavy code about 30% slower (a closure loop alone: 45 ms on one
thread, 74 ms on eight; 42 ms on both with no fork in the program). Net:
4.04 s, no gain. Parallelism pays only once the monads (the parser's P,
the checker's K) carry no closures, or with a runtime that keeps closure
calls off the fork path.

**What closing the gap takes** (from the profile; estimates, not
measured), each touching most modules:

1. Names interned to U32 once, when read: the book, constructor and scope
   maps keyed by number, names spelled out only for messages. That removes
   the string compares and most map walking: about a fifth of reading and
   of checking.
2. The share-cell store and the scope maps as Base's Arrays (blocks the
   runtime updates in place when unshared) instead of tries.
3. The parser's and checker's monads without closures (the state passed
   and returned), which also lets parallel checking pay, and parallel
   reading of imports that do not depend on each other.
4. Base read once a build (its checked book in the binary), for files that
   import Base; not for base.bend itself, whose reading is the benchmark.

**The redesign, in order (the user, 2026-11-21: "names as numbers, the
parser and checker without closures, then parallel checking"; planned
here, not started in code).** base.bend's reading alone (149 ms) is over
upstream's whole run (118 ms), so the parser needs about 2x on its own,
and Everything's checking (2.33 s) about 3x.

R1. Names as numbers. Measured shares (Everything, d88b5bb, of all
samples): the checker's book reads (`td.get`: the trie walk, its
`String.drop`s and the leaf's string compare) about 9.6%; the parser's
table reads (`bk.tld`, `bk.ctr` from name resolution and the fresh-name
checks) about 7%. Giving refs an id alone is not enough, for two reasons
found while planning it (estimates from the profile, not measured):

- The id has to come out of a lookup the parser already does. A separate
  name-to-id read at each ref would add a third or so to the parser's
  map reads (P.reso already reads up to three tables a ref), which would
  eat most of what the checker saves. So the id lives in the table entry (`Tld`)
  and `P.reso` answers the name and its id together.
- The checker's book changes while it checks (a def's body becomes
  visible at its last event, Base joins at its place, instances are
  minted), so an id-keyed copy beside the string map needs every write
  mirrored, or reads go stale. One store instead: the book as an id trie,
  with a name-to-id map only for the string-keyed paths (errors, the
  verdict, minted names). Ids: Base's parse first, the entry's after;
  names minted while checking take ids from a counter above the parser's
  range, Base's minted range carried in `Bc`, so no two names share one.
  A ref the parser made before its name was declared, or made up itself
  (sugar), carries `NONE()` and is read by name.

Then the lexer interns every name it reads (the scope, the alias table
and the parser's tables by id; names spelled out only to print), which is
where most of the parser's 7% is. A first edit (not built, set aside)
that added an id to every `TRef`/`HRef` by sed showed one trap: a site that matches a ref and
builds it again with a literal flag (`call.bang`) must keep the id, not
reset it.

R1's first step, tried 2026-11-28 and not kept (the patch: olimpo
`~/.mugen/work/main/bendbis-r1a.patch`, not in the repo). Refs carried a number (`TRef`,
`TVr` and `HRef` got an `x: U32`); Valid numbered every declared name in
load order, Base's first (`ix`, a name-to-number map), and numbered each
declaration's Refs in one walk before term_higher; the book kept its
entries by name and, mirrored on every write, by number (a trie on the
number's binary digits, as High's `Em`); Wnf's unfold, `cmp.ref` and
Check's infer-ref read by number, and two Refs compared numbers. Output
the same on Everything, SimDrive and Box/Act. 385k of Everything's 443k
unfold reads went by number, and the string work they did went (`mp_go`
718M to 496M instructions, `String.eq` 684M to 498M), but the run got
slower: 25.47G to 25.92G instructions, 2.47 to 2.56 s; SimDrive 15.0 to
15.9 s. Why: a read of a shared trie costs the same per level whatever its
key is (the runtime bumps every field of each node it opens and drops the
ones not taken: three per level here, a `Td` at every node since the
numbers are dense), and 4,000 names are 12 levels either way, so the walk
cost what the crit-bit walk did and only the key's string compares were
saved; and numbering the Refs before term_higher walks every declaration,
SimDrive's 3.5M-node `sdf.part` included (about 0.9 s). Numbering in the
parser would remove the walk but not the trie's cost. So names as numbers
pays only where a string compare is the whole cost (two Refs or two
constructors compared by name, the scope's list), not for the book.

Where the time goes at b1fa62e (2026-11-28, olimpo, callgrind and a
copy of the emitted C whose `term_drop` counts its roots): Everything's
check, 25.5G instructions, 2.45 s; the runtime's reference counting
(`term_drop` 28%, `span_fade` 13%) is most of it, and of its 82M drops
35M are string cells and 20M Base Map nodes (name reads: the crit-bit
walks of `C.mp.find`, 917k of them, about 4,500 instructions each, 17% of
the run; Wnf's unfold 528k, the parser's tables 290k), then closures
(`Clo~apply` 7%, the binds about 5%: R2). SimDrive's parse: 80G
instructions for 3.7M output nodes, 21,700 a node (p3's cut: 19,800, so
linear), `term_drop` half the cycles; the roots it drops are Em nodes
(p3: 9.25M drops, 4.9M nodes freed, for 245k output nodes): every em.set
copies a path of about log2(key) nodes (keys are binder numbers, 10 to 12
bits) and the last read of an env frees it again, and `ev.find` (484k
reads, about 2,000 instructions each, 20%) walks the same paths.

Where the shared reads come from (2026-11-28, olimpo; copies of the
emitted C under /tmp/bb-sp/dbg that count, by the C function the call is
written in, each match on a shared value and each drop, and Clo~apply's
calls by closure). Everything's check matches 75.0M shared values, 54.8M
still shared when read (146M fields bumped), and drops 27.6M. String.eq
is 21.7M of the 54.8M, and 15.4M of those are the leaf's compare in
`C.mp.find` (712k reads of the book and the tables, about 11 characters
each, a character two shared matches); the crit-bit walk itself 7.7M, the
key's cursor (`String.drop`, `Map.get.bit`) 7.0M; then Wnf's conversion
(`cmp.whnf`'s name compares 2.6M, `same.ref` 1.0M), High's machine 1.8M,
wnf 1.5M. So the book's string keys are over half of the shared reads,
and only names as numbers removes the compare: the walk is a walk by
any key. Closures: 10.95M applied, the parser's 5.24M (`ps.go`'s), the
checker's 3.94M (`ck.go`'s do blocks, each a chain of `st => ..` over
the 7-field `Ks`), Lex 0.50M, Flat 0.26M, Res 0.11M, Wnf 30k.

What R3 needs of R2, from upstream's comp.ts (`graph_close` over the
segments' refs): a function is forky if it forks or calls one that is;
if any closure is, so is Clo~apply, then every function that applies a
closure and every caller of one. Code in a forky function runs off the
sequential path, each call it makes to a fork-free function a task. main's
IO blocks are closures and must reach the checker, so Clo~apply will be
forky; what has to stay fork-free is the checker's whole call graph: no
closure applied in Check, Wnf (`cmp.or`'s continuations), High, Flat or
Valid on the way to a body's check, not only the K monad's.

The book's reads by Map.bit (Core's `mp.find`, 2026-11-28): each step reads
its bit with Base's `Map.bit`, which the C target does in place
(`map_bit`), so the key's cursor is gone. Everything 25.47G -> 24.98G
instructions (2.51 -> 2.49 s), SimDrive 15.15 -> 15.01 s, Box/Act 1.32 ->
1.30 s; gates F 1,880/28/253, eta and G 7 the same. Its fuel is 65536n:
with 4294967295n every law that reaches the walk runs out of fuel under
`--verdict`, even a one-step walk, and with 65536n none does (measured;
the likely cause, from comp.ts, is that a Nat literal over Bend's cap is
read as `U32.to_nat` of its word, which the kernel counts out). A
crit-bit path is far shorter (its positions grow down it), and were the
fuel spent, `mp.side` reads on with no fuel.
The walk with no fuel at all (each side rebuilt as a node, as Base's
Map.get.go) was tried: 26.84G, 2.62 s, slower than before. Laws:
`mp.find.*` and `mp.go.spent_*` in src/LAWS.bend, each against Base's
Map.get, all under `--verdict`.

R2. The parser's and checker's monads (`L.P`, `K.K`) without closures: a
do-block's continuation as a frame on an explicit job stack, as `ck.go`'s
jobs already are for a rule's premises (defunctionalized). It removes
the closure calls (`Clo~apply`: 4% of all samples, 8% of reading's) and,
above all, the runtime's fork penalty ("Parallel checking, tried and not
kept", above), which R3 needs.

R2, the checker's half (2026-11-28, olimpo): done. `ck.go` takes the
value before it as a third argument, a `KR<KV>`, and a rule's rest after
a premise is a frame, a constructor of `KJ` like the jobs, on that value:
infer-min is `ck.go(p, FMin2{ac, s}, ck.go(p, JChk{..b..}, KOk{VN{}, st}))`.
A job ignores the value but for its state, a frame reads the premise's
answer, and an error passes every frame but term_check_kind's catch
(`FKindC`, which keeps the state before it, as K.catch did); K.quiet is a
frame that puts the names before back (`FQuiet`). The state is passed by
hand (`Ks{+tl, ..}` matched in the case and built again), and a branch on
a computed value is a frame whose field is that value, matched in the
case (`FLit{True{}, ..}`, `FApp3{Some{H.HAll{..}}, ..}`), or a def that
matches it when no premise follows (`ck.any.at`, `uses.close.go`). Bend's
match rules set the shape: a job's term is matched in the case's own
pattern (a match on it after the third argument's would be on an earlier
binder), no `let` comes before a match, and a value read whole after it
is matched rides twice (`FMat1{tw, tw, ..}`). The cold rules (check-rfl,
check-hol, check-rwt, check-ctr's error path, def_inst, JDefT's ~
binders) keep their do blocks, run on the state given. A micro-benchmark
of the two shapes set it going (a tree's sum over a state, 2^20 leaves 20
times: closures 1.77 s, frames 0.72 s). Same output: gate16, F 1,880 /
28 / 253, eta and G 7 the same. Everything 24.98G -> 23.30G instructions
(2.47 -> 2.30 s), SimDrive 161.2G -> 144.9G (14.98 -> 13.50 s), Box/Act
1.33 -> 1.18 s; ana's 253 files, 12 at a time, 55.4 -> 50.5 s (upstream
115.1 s, the same hour: 0.48 -> 0.44 of its time). Left of R2: the parser's P (153 do blocks in
Parse.bend; Everything's cycles after this step: `Clo_apply` 4.7%,
`Lex.P.bind`'s 3.0%), the cold rules above, and Valid's K.

R3. Parallel book_valid: the prototype (a scratch copy on olimpo,
`/tmp/bendbis-scratch/spm/keep/`, not in the repo) checks each event on
the state it would see if no earlier event minted an instance, then
replays in order. Its tries took 1.05 s
against 2.7 s on one thread; it pays once R2 has removed the closures.

R3, kept (2026-11-28, olimpo): Valid's `book.valid` is now the parallel
pass, `book.valid.seq` the old one (bv.go). `pj.go` lists each event with
the state it would see if no event before it had minted an instance (the
book with each def's entry set at its last event, Base's entries and
instances at Base's place); `pt.run` tries them all over a balanced tree of
parallel lets; `bv.par.go` then goes in book order on the real state and
keeps a try (`K.took`: its entry at its last event, its kind tags, its
TODOs, the instances it minted and their entries) when each key it minted
is new to the real state or was minted there before with the same body,
and it found no TODO; any other event is checked again as bv.go checks
it. The instances the parallel pass mints are named by their keys
(Check's `inst.name`: `k~~key` where the instances hold the mark `~`,
bend.ts's `k~N` otherwise), so their names do not depend on the order
the events ran in. A book that fails is checked again one event after
another (`book.valid.seq`), so its error, and its instances' names in
it, are bend.ts's; Base too is checked that way (`base.check`). Two
earlier shapes were slower: keeping only the tries that minted nothing
(1.97-2.12 s, 26.9G instructions) and keeping
those whose instances no earlier event had minted (1.69-1.75 s). Same
output: gate21, F 1,880 / 28 / 253, eta and G 7 the same. Everything
`--check-only` 2.01-2.05 -> 1.44-1.49 s wall (3.1-3.2 s CPU) on 16
threads; on `--threads 1` 2.17-2.19 s (the tries' cost when nothing runs
at once); by threads 2: 1.83-1.89, 4: 1.56-1.58, 6: 1.48-1.52, 8:
1.47-1.51, 12: 1.44-1.47, 16: 1.44 s. Upstream: 1.34-1.35 s. What is
left is mostly reading: `parse` is 0.73-0.78 s on one thread (r6) but
0.93-0.98 s once the runtime has 2 or more (the same for any thread
count): 7.24G -> 9.26G instructions, nearly all of it `WL_FID_EXIT`,
`FID_ENTER` and `task_node`. With a fork in the program, every function
that applies a closure, and every caller of one, is forky (main's IO
blocks reach the check, so
`Clo~apply` is), 2,187 of p4's 6,070 functions (Parse 1,126, Check 232,
Valid 120, Flat 103, Load 73, Wnf 71, Res 35, PHelp 35, Lex 28), and on
2 or more threads each call a forky function makes to a fork-free one
is a task. ana's 253 files, 12 at a time (the machine full, so the tries
run on no idle thread): 52.1 s -> 54.8 s (53.3 s on `--threads 1`).
So the parser's and the checker's cold rules without closures (R2's
rest) are what is left to make the reading pay no tax.

R2's rest, kept (2026-11-28, olimpo): the closures out of the parser's
and the checker's cold paths. Parse.bend's `ps.go` threads its state by
hand in the cold rules too (PJ job classes, `PjDrive` split, `ps.esc` for
`!` and `~`, PHelp.bend's `ps.ret.on`, `ps.fail.on`, `ps.throw.on`,
`pj.snoc`, `pj.cat`, `ps.wait`); Check.bend's cold rules run on a frame
(`VCold`, `JDrive`, `ck.run`), `ci.ins` and `ci.lt` fork-free,
`ierr`, `kadt` and `kind.fix` to `KR<KV>`, `iref3.fail` split out; Show's
`chain` and `arr.of`, Wnf's `arm.find` and `cmp.or` and Res and Lex the
same. Forky functions (any that applies a closure, or calls one that
does): 2,187 -> 1,886. Same output: gate23, F 1,880 / 28 / 253, eta and
G 7 the same; LAWS.bend and BendTT.bend `--verdict` ALL PROOFS CHECK.
Everything `--check-only`, the same minutes: 1.42-1.46 -> 1.32-1.33 s on
16 threads (upstream 1.30-1.42 s: even, not faster), 2.15-2.20 ->
2.18-2.21 s on `--threads 1`. ana's 253 files, 12 at a time: 48.9-49.2 s,
upstream 70.2 s (0.70 of its time; R2's step above measured upstream at
115.1 s, why it differs is not known). What is left is the reading on one thread (parse about
0.7 s of the 2.2 s) and the runtime's reference counting (R4).

The files parsed in parallel, kept (2026-11-28, olimpo): Load's
`load.par`, which Gate2's check and build call, loads in two passes. The
first is load.entry with the loader's `lazy` on: every file is read and
its header cut (imports, aliases, namespace), its body not parsed
(`parse.later`: the file's Fr with no declarations yet). The second
(`par.parse`) gives each file a level, one more than its imports'
greatest (`jb.go`, `lv.of`; Base's mark at its place, the files after it
with Base on), and parses a level's files at once over the tables the
levels below left (`mg.level`: `jt.run` over a balanced tree of parallel
lets, `jt.up` of `jt.ones`), then joins their answers in book order
(`mg.go`): each file's TODOs counted, its names set as its parse left
them. A file imports only files of lower levels, and Res resolves a name
to its file's own namespace, an alias's (an import's) or Base's
(`reso.pick`), so a file's parse reads the same entries it read one file
after another. When anything does not fit, a parse failing or a name set
by two files of one level (`mg.clash`), the second pass answers None and
the load runs again one file after another (load.entry), so errors are
bend.ts's. Laws (src/LAWS.bend, under --verdict, ALL PROOFS CHECK):
`jt.ones.flat`, `jt.pair.flat`, `jt.chain.flat`, `jt.up.flat` (the
tree's leaves, left to right, are the level's files in book order),
`jt.run.list` and `jt.level.order` (jr.list of jt.run is each file's
parse in that order, `jbs.run`); a mutant that reads the tree's halves
right to left fails jt.run.list. gate24 the same: F 1,880 / 28 / 253,
eta and G 7. Everything `--check-only`, the same minutes: 1.31-1.34 ->
0.91-0.99 s on 16 threads (upstream 1.29-1.36 s: 0.70 of its time, the
first change that makes it clearly faster), `--threads 1` 2.17-2.20 s
(no change); its output byte for byte p9's. ana's 253 files, 12 at a
time (the machine full, so no idle thread for a level's parses):
48.8 -> 47.6-48.8 s, upstream 71.5 s (0.67 of its time).

R4. The runtime's traffic (term_drop and span_fade, 55% of samples):
fewer `+` (shared) values read many times, maps and stores updated where
they are not shared, so a read does not bump and drop every field it
passes.

R4's first step, names compared lent (2026-11-28, olimpo): Core's `nm.eq`,
String.eq as one def over the verdict so far (`nm.eq.go(a, b, same)`), its
strings only matched, so the compiler lends them: each read is
`term_peek`, no count. comp.ts lends a parameter only when no call owns
it, and a call owns one when it passes a computed value (a literal, a
call's answer) or, as a jump, a dead one it owns; so nm.eq is called only
where both arguments are variables and the call is not the arm's answer
(Check, Flat, Gate, Lex, Load, Parse, PHelp, Print, Res, Show, Valid, Wnf:
47 calls; the rest stay String.eq), and the book's leaf read hands the key
and the leaf's name past it (`mp.leaf` -> `mp.hit(V, nm.eq(key, k), v,
key, k)`, the lend asked). Before, Base's String.eq owned both: each
character of a shared name was a match that bumped the rest and dropped
the cell (21.7M of the run's 54.8M shared matches on Everything). Laws
(LAWS.bend, under --verdict): `nm.eq.go.base` (nm.eq.go is String.eq.go
at either verdict, by induction), `nm.eq.base`, `mp.hit.pick`,
`mp.leaf.base` (mp.leaf answers what Bool.pick on String.eq did). gate17
the same: F 1,880/28/253, eta, G 7. Everything 23.30G -> 20.80G
instructions (2.36-2.42 -> 2.09-2.23 s; upstream 1.33-1.45 s, the same
minutes), shared matches 47.4M -> 26.1M; SimDrive 144.9G -> 138.5G
(13.66 -> 13.05 s), Box/Act 11.91G -> 11.24G (1.18 -> 1.12 s). What is
left of the shared reads (by the counters of /tmp/bb-sp/dbg/rcsite.awk):
the book's walk (`mp.go`, 7.7M matches, 22.4M fields bumped: a lookup
that answers a value owns the map, since the value leaves it), High's
machine 1.8M, Wnf's 1.5M, the lexer's walk of the shared text (Text.prefix
1.4M, line.split 0.8M, Text.at 0.7M, cur.skip 0.5M), List.length 0.9M;
and of the frees, four drops at the ends of loading and checking (7.2M of
the 20.8M cells freed: Load.ld.go's lines, Valid's book).

R4's second step, the parser's table reads lent (2026-11-28, olimpo):
the lexer asks the book's tables whether a name is a def or a
constructor, and how many fields a constructor has, and both answers are
small (a Bool, a U32), so the map need not be owned: Core's `mp.mem`
(membership) and `mp.num` (a U32 value, NONE when absent) walk a lent map
by `Map.bit` and compare the leaf's name with `nm.eq`, where `mp.get`
owned the map to hand its value out. Lex's `bk.has_tld`/`bk.has_ctr` no
longer read the value and test it for NONE; Valid's `last.of` takes
`mp.num`. A trap, written in Core.bend at `mp.mem`: one generic helper
(a type parameter on a lent map read through an owned one) made comp.ts
mark `Array` hot, which turns `BLK_SHR` on for the whole program (every
boxed read a `term_peek`, 690 functions grew queue parameters): Everything
2.15 -> 2.45 s. So there is one def a table's type (`bk.has.tld.or`,
`bk.has.ctr.or`) and the owned reads keep `mp.has`. Laws (LAWS.bend,
under --verdict, ALL PROOFS CHECK): `mp.mem.*` and `mp.num.*`, seven each
(the first character's both sides, the miss, a shorter and a longer key,
the empty map) against Base's `Map.has` and `Map.get`. gate18 the same: F
1,880/28/253, eta, G 7. Everything's parse 9.33G -> 8.82G instructions;
check 2.26-2.28 -> 2.14-2.15 s (the same minutes; upstream 1.33-1.45 s).
What parsing spends now (callgrind, 8.82G): term_drop 23.7%, Clo_apply
11.9%, span_fade 10.0%, rfc_wrap 6.8%, the P monad's binds 9.6%; of the
6.91M closures applied, ps.go's do blocks are 5.13M: R2's parser half.

R2, the parser's half, first step (2026-11-28, olimpo): `ps.go` takes the
value before it, an `L.R<PV>`, as `ck.go` does, and every job runs on
the state that value holds. The hot jobs (by a count of the jobs run on
Everything: PjOpsGo and PjOps 112,536 each, PjTerm, PjBaseC and PjBase
90,887, PjName 80,613, PjArgs 71,562, PjTpl, PjPats, PjCall, ...) are
steps with no do block: a rest after a premise is a frame (`PjTerm1`,
`PjTerm2`, `PjTermT`, `PjBaseV`, `PjBaseK`, `PjNameZ`, `PjCtr2`,
`PjOpsT`, `PjCallZ`, `PjCallX`, `PjTplZ`, `PjTplA`, `PjArgsZ`,
`PjArgsX`) that reads the premise's answer, a small one in PHelp's new
`PvN` (a U32), `PvZ` (a Bool), `PvS` (a String) or `PvOp` (what
parse_term_ops does next); the other jobs keep their do blocks, run on
the state given (PHelp's `ps.on`). Same output: gate19, F 1,880/28/253,
eta, G 7 the same. Everything's parse 8.82G -> 7.74G instructions; the
same minutes, parse 0.86-0.90 -> 0.75-0.87 s, check 2.14-2.23 ->
2.01-2.11 s (upstream 1.34-1.35 s). Left of the parser's closures (the
check's callgrind, 20.62G): `Lex.P.bind`'s 1.03M (Lex's and Res's
helpers, `P.at_word`, `P.eat`, `P.word`, `P.name`, `var.at`,
`var.free`, `take_if`, and the cold jobs: PjLocal's ten binds 8,336
each), `ps.on` 151k; the checker's: `K.bind` 38.6k, Wnf's `arm.find`
29.9k, Flat's `fl.go` about 20k, `K.quiet` 5k. Those are what R3 needs
gone ("What R3 needs of R2", above).

Where the check's time goes now (callgrind of the same build,
Everything, 20.62G instructions; a module's own instructions plus the
runtime's it calls, term_drop and span_fade charged to the caller): Wnf
21%, Core 13.5%, High 12.6%, Map 8.2%, Check 8.0%, Load 6.5%, Lex 4.7%,
Text 4.3%, Parse 3.5%, List 2.9%, Clo~apply 2.8%, Valid 2.2%. Core's is
mostly `td.get`: 528k book reads at about 3,500 instructions each, 1.84G
(8.9%), 390k of them Wnf's unfold of a Ref; each owns the book (the Td
leaves it), so each step of the walk is a span_fade. The loader's line
round trip (`line.split` of the whole text, then `join.lines` of it, to
blank the import lines at its head) and the drops at the ends of loading
and checking (Load.ld.go's 0.26G, Valid's 0.38G) are the next cheap
ones. A build aside, not adopted: the same C under clang's PGO (trained
on CorpusV2.bend and Json.bend) checks Everything in 1.90-1.95 s against
2.02-2.04 s. Upstream on olimpo, the same minutes: Everything 1.34-1.35
s, base.bend 0.26-0.29 s (bendbis 0.13-0.15 s).

The loader's header a line at a time (2026-11-28, olimpo): Load cut the
whole text into lines (`line.split`) to read the import lines at its
head, then joined every line back (`join.lines`); now `line.next` cuts
one line at a time, and the text the parser reads is the header's lines
(blanked or kept) joined onto the text from the first line past the
header (`join.on`), which is the rest of the file's own cells. Laws
(src/LAWS.bend, under --verdict, ALL PROOFS CHECK): `ld.join.on` (for
every ls and rest, join.on(ls, rest) is join.lines with rest one more
line, by induction), `ld.cut.*` (on texts: the body is what line.split
and join.lines made), `ld.next.*`. gate20 the same: F 1,880/28/253, eta,
G 7. Everything's parse 7.74G -> 7.24G instructions, check 20.62G ->
20.11G (2.02-2.04 -> 1.98-2.01 s).

Tried, not kept yet: a book-read cache in Wnf's store (the last Td read,
by name: 77% of the unfold's 390k reads hit it, 88k walks left). As a
fourth field of `Cm` holding the Td it cost more than it saved (20.83G:
the Td rides unboxed in every step's arguments); as a one-element list,
19.80G against 20.11G, but no wall time to measure (2.01-2.03 s both);
the patch is kept out of the tree.


Where the time goes after gate9 (2026-11-28, olimpo, callgrind and
counters patched into the emitted C under /tmp/bb-sp/dbg): ana's
`tests/SimDrive.bend` spends it on one def, `sdf.part`, a match on two
string columns that flattens to 3.5M term nodes (upstream builds the same
term; Sim.bend and chain.bend import it and pay it again). A cut of it
(`/tmp/bb-sp/sp/p3.bend`, 245,621 nodes, 1.30 s against upstream's 1.03
s): parsing is 6.3M term_higher steps (26 a node of output), 2.5M
`tm.has` steps and 2.8M `em.set` steps (the live Subs); checking is
119,326 check-ctr steps at about 13k cycles each (the datatype's entry by
name, the constructor by name, its telescope filled, then 240,905 JTele
steps) and the `K` binds' closures. span_fade alone is 26.7M calls there,
the biggest single sources `em.get`'s walk (4.7M) and `String.eq` (5.1M:
names compared a character a time, each one a shared cell): R1 and R4.
`Box/Act.bend`: `Clo_apply` 11.8% and `Lex.P.bind` 7.6% of instructions
(the parser's monad, R2).

Each of R1 to R3 touches most modules (Check.bend alone is 2,087 lines)
and is a session's work or more; the gates (1,880 + 28 + 253, byte for
byte) run after each, and the speed table above gets a row each time.

Fixed so far, each the `Bool.pick` kind of trap (both arms run, so a
recursive arm walks to the end): `Show.chain` and `Show.arr.of` walked a
whole term at every node they printed (the 3,000-deep error page took
minutes), five of Valid's list walks were 2^n (the verdict's own defs),
the parser measured the rest of the file at each string literal and each
block line (`T.len` of the cursor: quadratic), and (daa5541) the parser's
scope lookup, constructor lists, Base table reads, infer-ref's read of its
own def and a share cell's root walked on after the answer.

**Milestone 3, ana checked fast.** Milestone 2's outputs, with bendbis
checking ana's tree faster than upstream: `bend/Everything.bend` under
upstream's 1.08 s (delfos), and the 253 files' sum under upstream's (olimpo:
688.6 s, 2.0.39).

**Milestone 4, running.** For every test whose `main` returns a value,
bendbis's interpreted run prints its `#|` lines, as upstream's does.

**Milestone 5, C.** bendbis emits C for each runnable test; built with
clang and run, it prints the test's `#|` lines (upstream's `c` lane).

Milestone 5's gate (2026-12-01): `gate/cfile.sh` on the 1,037 tests of
upstream's C lane (gates/test.ts's: `import Base`, a `main`, no `.js`-only
effect, not a failing test; `gate/clane.sh` lists them), against `bend
FILE -o X.c` saved by `gate/cup1.sh`: the C text, stdout, stderr and exit
code, byte for byte. Upstream emits C for most and refuses the rest (exit
1: main's type cannot be printed, and the like), which bendbis must refuse
with the same message. The smallest C file is 75,920 bytes, nearly all of
it comp.ts's runtime (`runtime_c`, 2,827 lines): a constant text with four
holes (the tables, the spins, the segments, the effect sources) and 31
`CID(k)`/`FID(k)` names that `c_ids` resolves per file. `lib/runtime_c.txt`
holds it, NUL at each hole, as upstream's `runtime_c("\0", "\0", "\0",
"\0")` evaluates it (the flake's `runtime-c` package rebuilds it from the
pinned sources, and `gate/runtime_c.sh` checks the two agree).

The port of comp.ts's C half (lines 1-2818 but the JS lane), its design:

- **Terms.** comp.ts works on bend.ts's HTerms, types and terms alike;
  bendbis's are High.bend's H, the same shapes. comp.ts keys some caches
  by an object's identity: a binder's opening (FL.opens: each Lam or Let
  opened once, its parameters fresh probes numbered in the order opened),
  and a call's fold (FL.folds). In bendbis a term the compiler opens
  carries its identity in HLam's `i` (and the first binding's `i` of an
  HLet), which term_lower never reads: each H the compiler makes or gets
  from opening a closure is tagged, every binder in it outside a closure
  getting a fresh id, as each JS object made there is new. Probes are
  numbered as comp.ts's PROBES (1 up, DUMMY 0), in the same lazy order,
  so the one place a probe's number is read as a parameter's position
  (facts_hot's `doms[w.i]`) answers as upstream. A binder the compiler
  builds already open (arm_self, let_open) is High's ClO{p, b}: its
  probe and body; applied to a term it substitutes.
- **State.** comp.ts's FL (38 tables) and Scope are records threaded
  through every step; its closures (fact_when's callbacks, unit bodies)
  are data, run by one dispatcher.
- **Recursion.** Bend has no mutual recursion: each group of comp.ts's
  mutually recursive functions is one def over a job type, as Check.bend
  does bend.ts's checker.
- **Order.** Names (`name_local`, `name_id`), static image slots, tables
  and facts depend on the order comp.ts does things in, so the port keeps
  that order, call for call.
- **Layers.** comp.ts's functions fall in layers that call only downward,
  so each layer is its own module and only a layer's own mutual recursion
  needs a job type: (1) types: ty_wnf, tele_*, ctr_doms, ty_holds with
  ty_value (one def), ty_srcs; (2) lays: lay_of, lay_node, lay_pack,
  lay_holds, lay_eq; (3) defs: fun_of, def_raise, brw_of; (4) terms:
  term_spine, term_kids, term_any, term_uses, loop_of, flat_of, call_eta;
  (5) the file: file_book, effect_src, facts_hot with facts_ctr; (6) Show
  (main_pure) and ANF; (7) the emitter (Emit to Compile), one job machine
  as Check.bend's ck.go; (8) c_ids and the runtime's text.

Status (2026-11-30, milestone 5b): `bendbis FILE -o X.c` reads and checks
the file as `bend` does (a check's failure, byte for byte), then
compile_book's start (src/Comp.bend): file_owned, IO and main, and
main_pure's refusal of a main whose type cannot be printed. Gate: 124 of
1,037 as upstream (every refusal); the 913 programs upstream compiles wait
for layers 1-8.

Layer gates. The C text is one string at the end of everything, so each
layer is also gated on its own: `gate/obook.sh` copies upstream's bend2
and has its compile_book write its FL tables after a step (`BEND_DUMP`;
`gate/obook.ts`, inserted after file_book), and `gate/m5book.sh` (per file
`gate/bbook.sh`) compares bendbis's same tables, written by `bendbis FILE
-o OUT.book` (an OUT ending in .book; a development output, not upstream's),
byte for byte.

Status (2026-11-30, milestone 5c): file_book (src/Cb.bend: the book, types
and telescopes, probes, term_force/strip/const/spine/kids/uses, fun_of and
def_raise, ty_srcs, effect_src with c_ids's scan, the walk): FL.srcs in
order (a flat def's deps), FL.bangs and FL.sites as upstream on 706 of the
913 (every C-lane program whose main is IO); the other 207 need main_pure's
printing main (layer 6). Binder identity: comp.ts opens each Lam and Let
object once (FL.opens), numbering probes in that order; bendbis tags each
binder the compiler meets outside a closure (HLam's i, an HLet's first
binding's i, from 2^31 up) when term_higher or an opening makes it, and
keeps each tagged binder's opening, so probes are numbered as upstream's.
The C path checks the book in order (book.valid.seq), so a template's
instances are named k~0, k~1, ... as bend.ts names them (the parallel
pass names them by key). Effect sources are read before the pure compile
(Comp.emit.io: each foreign def's first .c import, from its file's
directory; Base's frames are kept in V.Bc for that).

Status (2026-11-30, milestone 5d): lays (layer 2, src/Cb.bend: lay_of
memoized per instance key, lay_node, lay_pack, lay_pad, the WIDE cap and
fun_of's lays and ret). Gate: `KIND=lays gate/m5book.sh` against
upstream's `BEND_DUMP2` tables (obook.ts: each src datatype's
constructors' nodes and each done def's fun_of lays, ret and count): as
upstream on 706 of 913, the same 706 as file_book's tables; the other 207
still wait for main_pure's printing main. Check gate 1,880/1,880.

Status (2026-11-30, milestone 5e): main_pure (layer 6's Show,
src/Pure.bend): a main that is not IO is walked into show defs, written
as Bend source, parsed into the book (main renamed main.showmain), each
show def given its real type and checked after the book (V.bv.go from
the book's end, as book_valid(b, done)). Gate: `KIND=src gate/m5book.sh`
against upstream's main_pure source (`BEND_DUMP3`, gate/opure.ts, inserted
by gate/obook.sh before its parse_book): 207 of 207 as upstream, byte for
byte. With it file_book's tables are as upstream on 913 of 913, and the
lays on 911 (the other two, tests/reg/{const,show}_shared_layout.bend,
are a 24-deep Choice whose lay is a DAG: the gate's text expands it to
1.5 GB, so bendbis's dump times out; their file_book tables agree).

Cells. What main_pure sees depends on bend.ts's call-by-need sharing:
term_wnf puts each argument and let value in a cell (a Var whose value
it overwrites with the whnf when forced, the whnf's parts in cells
again), and term_higher reduces an App only when its head is a Lam, not a
cell. So a field whose type is a cell lowers to its whnf once its piece
has forced it (the show def's key changes, exists_witness gets a second
Nat show), and a Lam taken from a forced whnf is a cell, so a Sigma's
B(fst) stays an App reading fst (the show def takes fst erased). bendbis's
checker runs term_wnf without cells (none of its answers depends on
them); Pure runs ty_wnf, tele_fill and tele_open with one store (Wnf's,
made for term_compare) from main_pure's start to its end, and reads each
term through the store before lowering it (term_lower follows a cell to
its value). The import aliases (_ns0, ...) are numbered by the files'
load order with a slot for no namespace, as comp.ts's Set of the keys'
namespaces in insertion order numbers them on these tests.

**Milestone 6, GPU, then ana's training.** The CUDA lane, gated like 5 on
the `!` tests; then ana's dense step with its bulk ops in Bend, gated on
ana's own checks (tests/dense.bend against the tree trainer, the
dense-identity losses) and timed against run 9's 858 ms a step.

**Laws, and BendTT in Bend (asked 2026-11-21).** bendbis's own functions
get laws proven in Bend (`src/LAWS.bend` and per module), each passing
`bend --verdict`; and BendTT, upstream's kernel proven in Lean
(`bend2/bendtt.lean`: confluence, halting, consistency, adequacy), is
ported to Bend, its terms, evaluator and checker as Bend data and defs and
its claims as Bend theorems, in bendtt.lean's lemma order: the milestone
after 2. Status: `src/LAWS.bend` holds 34 laws: the quantity algebra
the checker's usage rides on (`q.add`, `q.join`, `q.dem`, `q.show` and
the `q.is_*` predicates: units, absorption, commutativity, associativity,
idempotence, join below add), spans (`sp.or`, `sp.has`), application
spines (`tm.app`, `tm.unapp`, `tm.head`: splitting an applied term gives
its head and arguments back) and Flat's pattern and row helpers (by
induction over lists: `rows.tails` and `patt.terms` keep the length).
All 34 pass `bend src/LAWS.bend --verdict` (upstream at 0e2f38f7, its
kernel BendTT built from that commit's bendtt.lean; delfos, 2026-11-21,
7 s), and bendbis's own `--check-only` gives upstream's output on it.

The BendTT port is `src/BendTT.bend`, started: bendtt.lean's Quan, Term
(constructors prefixed K, as Base has a constructor `App`), Ren,
Term.ren, Term.spine and Term.unspine, and its first two lemmas,
`up_ren` and `ren_ren`, with `unspine_spine` (bendtt.lean's 18th, taken
early as it needs no substitution): 7 laws with their helpers,
passing `bend src/BendTT.bend --verdict`. One change of form: bendtt.lean's
Ren is a function, and a Bend function can't be duplicated (a + binder
needs Data, which holds no lambda), nor can a pointwise hypothesis be
shared by a term's two halves (a rewrite uses its proof live). So a
renaming is Data (the identity, Nat.succ, Ren.up, Ren.pick and
composition, read by `ren.at`), a lemma stated with funext is stated at
every index, and `ren_ren` is proven under n binders at once (`ren.ups`),
which needs no extensionality. Next in bendtt.lean's order is `subk_sub`,
where a substitution (Nat -> Term) is composed with `sub` itself
(`sub τ ∘ σ`): as Data, reading it calls `sub`, which reads it, and
BendTT (so `--verdict`) lets a def call only itself and earlier defs, so
that representation is the open design question.

**The devShell (the user, 2026-11-21: "Install in the devshell").**
`flake.nix`: `nix develop` gives `bend` (upstream at the commit bendbis is
gated against, 0e2f38f7, from its sources under bun) with `$BENDTT` set to
BendTT built from that commit's `bend2/bendtt.lean` as safe.ts's
`kernel_bin` builds it, and Lean v4.34.0 (`nix/lean4.nix`, from ana, on
ana's nixpkgs, so it is the store path ana's devShell built). Nothing goes
in `~/.elan` or `~/.bend/bendtt`. On 60 of upstream's tests its
`--check-only` output is bend-head's, byte for byte (bun 1.3.13 there,
1.4.2 in bend-head).

## No proof of False: what is proven, and about what

The user (2026-11-21): "make sure that there is a proof that bendbis cannot
demonstrate Falsely-hood."

**The Lean proof holds.** `gate/axioms.sh`, inside `nix develop` (Lean
v4.34.0), has Lean check upstream's `bend2/bendtt.lean` at 0e2f38f7 (3,861
lines, sha256 3e9b678d...) and print the axioms of its three theorems:

    'halts' depends on axioms: [propext, Classical.choice, Quot.sound]
    'consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
    'adequate' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Book.check' depends on axioms: [propext, Classical.choice, Quot.sound]

(delfos, 2026-11-21, 21 s, no error, warning or `sorry`). Those three are
Lean's standard axioms: no `sorryAx`, no axiom of the file's own (it
declares none), no `native_decide` (which would add `Lean.ofReduceBool`),
no `implemented_by` or `extern`.

**What it says.** `Claim.consistent`: for every book `bk` and every def
`d` of it, if `Book.check bk` answers ok, then `d`'s type does not convert
to `Empty` (`<>`). `Book.check` is exactly what the kernel's command line
runs on the book it reads, and what upstream's `--verdict` runs. So no def
of a book the kernel accepts proves False, not even up to conversion. The
proof goes through `halts` (closed live code terminates, by a measure
that ignores types), progress and subject reduction, and `Claim.empty` (no
value has type `<>`). BendTT has `Type : Type`, so its types (the dead
part) may be inconsistent as a logic; consistency comes from the live
part, which is affine and calls only earlier defs or itself on smaller
arguments. `adequate`: a closed live proof of `{a == b}` makes `a` and `b`
convert (opaque defs unfolded to the models the kernel checked).

**What it covers for bendbis today.** bendbis has no `--verdict` yet.
`bendbis FILE --check-only` is a port of upstream's checker (bend.ts),
which upstream does not claim sound ("Use --verdict for mathematical
validity"); it is exact against upstream on the gated files, nothing more.
bendbis's own laws (`src/LAWS.bend`, 34; `src/BendTT.bend`, 7) pass
upstream's `bend --verdict`: bend2's check, then safe.ts's translation to
BendTT, then the kernel. For them, the kernel accepted their translation,
and by `consistent` nothing it accepts proves False.

**What is trusted, not proven:** safe.ts's translation (a wrong one would
have the kernel check another statement: the kernel's acceptance is
proven safe, not the meaning given to it); the kernel's text parser
(`Book.parse`, a `partial def`, outside the claims); Lean's compiler
(`lean -c`, `leanc`), which makes the binary from the proven definitions;
Lean's kernel and its three axioms.

**The limit.** By Gödel's second incompleteness theorem, BendTT, if it is
consistent and can express its own `Book.check` (it has Nat and recursion
over data), cannot prove its own consistency. So porting `consistent` to
Bend and checking it with `--verdict` cannot succeed, and is not tried.
`halts` also rests on a Dershowitz-Manna multiset order (`dm_wf`), not on
the structural descent BendTT's live check accepts. Two results in Bend
that are possible (proposals, not built; both would extend
`src/BendTT.bend`, whose porting waits on the user's answer):

1. `Claim.empty`: no value has type `<>`, by structural induction over
   the typing rules restricted to values. It is an inversion lemma, not a
   consistency proof, so Gödel's theorem does not stand in the way.
2. The consistency of a weaker fragment: books whose live code has no
   self-calls (each def calls only earlier ones). Their evaluation ends
   by a plain Nat measure (the calls left to unfold), so the fragment is a
   weaker system than BendTT, whose consistency BendTT can state and prove,
   as Peano arithmetic proves that of weaker systems.

## `--verdict` in bendbis (milestone V, planned, not started)

Upstream's `--verdict` (main.ts `cli_verdict`): book_promises (bendbis has
it: `--check-only` prints it), then `Safe.safe_check`: safe.ts (1,733
lines, about 1,280 of code) translates the checked book to BendTT text
(`safe_book`); if no def is out of scope, the text is written to a fresh
directory and `$BENDTT` checks it (`kernel_check`): exit 0 with exactly
`ALL PROOFS CHECK` passes, else the lines after `SOME PROOFS FAIL` are the
reason. `bend FILE -o X.bendtt` writes the same text.

What bendbis needs for it:

1. The elaborated term. bend.ts's def_check answers an LTerm whose every
   node is wrapped in its type (`Def.e`), and safe.ts reads it for every
   def; bendbis's checker keeps only its names ("The elaborated term",
   below). Its rules would build the whole term, only when `--verdict`
   asks, so `--check-only` pays nothing.
2. safe.ts in Bend: the items (roots; instances, one per tuple of finite
   `~` values; groups, found by regrouping and repeated passes), the model
   search under its fuel (2^22 steps, counted as safe.ts counts them), the
   lowering of λ-matches to case trees with convoys, η-long arguments
   where `eta_finite` holds, the undo trail, and the printer. Its WeakMap
   and Map memos keyed by object identity change the output where the
   memoized call has effects (`col` in `root_emit` runs `term` once per
   object), so the port has to track which values are the same object.
3. The kernel call: Base's `Process.run` (an argv run, no shell) on
   `$BENDTT`, the text through a file in a fresh directory, as
   `kernel_check` does.

The gates: first `bendbis FILE -o X.bendtt` byte for byte against
upstream's on every file upstream's own `--verdict` gate reads (gates/safe.ts:
every test), ana's files with laws, `src/LAWS.bend` and `src/BendTT.bend`;
then `bendbis FILE --verdict`, output and exit code. The same text given
to the same kernel gives the same answer, so the first gate is the work.
Its size is that of milestone 2's checker (Check.bend, 2,087 lines): more
than one session.

## What bendbis does differently (same output, other cost)

- **Share cells, inside one comparison.** bend.ts's machine wraps each
  argument in a cell it overwrites with the argument's whnf, and its
  comparison links two cells it found equal. bendbis makes cells only
  inside one term_compare (and check-rfl's whnf of its goal with the
  comparison after it), in a store (Wnf's Cm: a trie of cells, each a
  filled whnf and its class's link) made there and dropped when the
  comparison answers; a cell is an HVal whose index is 2^31 plus its
  number, and anywhere the store is not (term_lower, h.force, the error
  printer) it reads as its raw term, as bend.ts's term_force reads one.
  So no cell reaches the checker's terms, and every other whnf passes the
  argument itself (a value read twice there is evaluated twice). Every
  verdict and message is the same; what can differ is cost, and the
  identity shortcuts bend.ts's comparison takes (`a === b` before and
  after the whnfs): bendbis takes them on two cells of one class, and on
  two refs of one name before either is unfolded (`F() -> Type: @-x: F ->
  Empty` unfolds forever otherwise), which changes no answer the walk
  would give.
- **Map reads.** Base's `Map.get`/`Map.has` answer the map too (the path
  they walked, rebuilt); a caller that keeps its own map only drops it.
  Core's `mp.find`/`mp.get`/`mp.has` walk the same trie and answer the
  value alone; Check, Lex, Valid and Wnf read their maps through them.
- **Base, once a process, and only when imported.** Base names nothing of
  an entry's, and nothing before it in book.order names a def of Base's, so
  its check is the same in every book: bendbis checks it once (when a file
  imports it) and, at Base's place in book.order, joins its checked defs,
  instances and names to the book, as bend.ts's own events would have left
  them. An entry with no `import Base` reads no Base at all.
- **The elaborated term.** bend.ts's def_check returns an Ann-wrapped
  LTerm, read later only by book_promises (its names); bendbis keeps the
  names it would walk (each node's own name, and the first-order part of
  each node's type), counted only for premises whose term bend.ts keeps.

- **The environment of term_higher.** bend.ts walks a list of binders for
  each variable. A flattened match wraps each row's body in one `Sub` per
  split it passes, and every node a Sub-bound variable expands into walks
  that list again; in CorpusV2.bend's `c2.args` (31 string-literal cases
  and a catch-all that reads the scrutinee) that is quadratic in pattern
  depth for each of tens of thousands of leaves. bendbis keys the
  environment by binder index (a trie, as bend.ts's PMap): measured on that
  def alone, 56 s became 1.9 s for 3 cases, and the whole def parses in
  20.6 s (upstream, delfos: 4.1 s for the same def, parse and check to its
  first error). The normalized term itself has 11,402,874 nodes, as
  upstream's does: the catch-all's `c` is rebuilt from the string's bits
  at every leaf. Milestone 3 keeps those rebuilds shared instead (lazy
  Sub-bound variables, as bend.ts's closures are), which changes no output.
- **U32 natives** (Wnf.bend, "U32 natives"; the user, 11-27: "correctness
  and more speed than regular bend"). bend.ts evaluates Base's U32
  operations as Base defines them, through Word's constructors: one
  `U32.add` on two literals turns both into 32 `WCon` cells and runs
  Word.add's ripple carry over them, hundreds of machine steps. bendbis
  answers Base's U32.add, sub, mul, div, mod, and, or, xor, min, max, cmp,
  not, inc, to_nat, shl, shr and from_nat on literals in one step, with
  comp.ts's natives (the values the compiled program computes); the rest
  of Base's U32 ops (is_eq and the other comparisons, is_zero, is_even,
  shln, shrn, ...) are made of these and reach them by Base's own
  unfolding. Only defs whose Base body matches its arguments first are
  natives, and a native reads them as that match does: the first to its
  whnf, the second only when the first is a literal. A literal answers the
  value. A whnf the match is stuck on answers the call stuck, the
  arguments read so far in their whnfs, as Base's def does (its first
  match stuck rebuilds the call); the argument is not read twice, since a
  stuck call read again runs again (in bend.ts too): an earlier version
  that ran Base's def after a failed native read doubled the work at each
  level of a chain of natives, and four of upstream's tests
  (`conversion_shared_cells_*`, `shift_*_mask`) timed out. Anything else
  (a constructor) runs Base's def on that whnf. So every verdict and every
  printed term is Base's; a whnf differs from Base's only inside its
  arguments (stuck on b after matching a literal a, Base's def rebuilds a
  as `U32{w}`, here a stays the literal). `gate/u32n.sh` holds it to that:
  1,392 laws at edge and pseudo-random literals, their right sides
  computed by the compiled program, which upstream proves through Base's
  bit-level defs (ALL PROOFS CHECK, so Base's def and the native agree at
  each input) and bendbis checks with the same output; 12 wrong laws, one
  per op, and 12 wrong laws over a variable whose reports print stuck
  calls, all byte for byte upstream's; and the adjunction's gates
  (gate7: 1,880 + 28 + 253 files the same). Measured on olimpo (Ryzen 7
  3700X, nothing else running, two runs each), before / now / upstream:
  summing 8,000 U32s in a law, 14.0 / 0.30 / 4.7 s; the 1,392 laws, 4.5 /
  0.48 / 1.4 s; ana's `CorpusV2/ExlawText.bend`, 7.9 / 1.6 / 2.7 s; ana's
  `Walk.bend`, 8.7 / 2.4 / 2.4 s; ana's `Everything.bend` (mostly
  parsing), 3.4 / 3.0 / 1.3 s. ana's 253 files in the gate (12 at a
  time): 1.14 of upstream's time before, 0.99 now.
- **Dead Subs** (Flat.bend, `sub.live`; Core.bend, `tm.has`). Match
  flattening puts a Sub on a row's body for each variable a split binds,
  and a catch-all row goes into every split's both sides, so its body
  collects two Subs a split, and the copies share their tails: a
  16-case match on string literals made 36,820 Subs, and term_higher
  walked 2,255,658 Sub steps (a chain per leaf), each an `em.set`: an
  EmBin path of about 13 nodes, built and later freed (`term_drop` was
  56% of the parse). bend.ts's list_set is one cell, so the same walk
  costs it little. term_higher reads a Sub's entry only at a Var, a Var
  Ref or a pattern var of the Sub's index under it, so bendbis makes no
  Sub over a term its index occurs nowhere in (`tm.has`: any Var, Var
  Ref, Sub index or Sub pattern var of that index; out of fuel, yes):
  term_higher's answer is the same term. Laws: `tm.has.u32`,
  `sub.live.u32`, `tms.has.out` (LAWS.bend, --verdict); the gates: gate8,
  1,880 + 28 + 253 files, eta and G, all the same. Measured on olimpo,
  before / now / upstream, `--check-only`: the 16-case match, 1.72 / 0.40
  / 0.50 s; ana's `Box/OnBox.bend`, 2.91 / 1.32 / 0.86 s;
  `Box/Act.bend`, 4.03 / 1.70 / 1.05 s. ana's 253 files in the gate: 0.99
  of upstream's time before, 0.89 now; upstream's tests and base.bend:
  0.54 before, 0.48 now.
- **Error arms built only when taken** (Check.bend). `K.if(A, z, a, b)`
  takes both arms as values, so an arm written `K.err(.., ExS{x ++ y},
  ..)` built its message on every check that passed and then freed it:
  check-ctr spelled `S.name.key(k) ++ " with " ++ U32.show(..)` and a
  datatype's whole constructor list (`cr.names(cs)`) for every
  constructor it checked. Such an arm is now `st => K.err(..)(st)`, built
  when run: iret, uses_close, infer-adt, check-ctr (three arms) and
  check-mat (two). The messages are the same strings, built at the same
  point of the run that prints them. gate9: 1,880 + 28 + 253 the same,
  eta and G too; ana's 253 files 0.89 -> 0.76 of upstream's time,
  upstream's tests 0.48 -> 0.44 (CorpusV2.bend 82 -> 66 s, upstream 73
  s); ana's `tests/SimDrive.bend` alone 23.3 -> 19.3 s.
- **A def body's normal form in one walk** (High.bend's `nf`, PHelp's
  `P.norm.by`). `term_lower(term_higher(t))` made every node twice: a
  higher node and, a binder, a closure, which term_lower then opened. Its
  one error is a bare operator's, so on a body that names none
  (`body.ops`, a walk of the parsed body before flattening, which adds
  no Ref) the machine answers a term, and `nf` reads each node's normal
  form at once in the machine's own environment, its entries made by the
  same `em.set` calls: a Var at its entry, a Lam's or an All's body under
  Var(k, d) at d + 1, a Let's body under its bindings' Vars at d + n, a
  Sub's body under its pattern. An App whose head may become a Lam (the
  beta step, the one place term_higher puts a term for a variable) is
  the machine's, whole, at the same environment and depth; a body with
  an operator is the machine's, whole, so its error is the one in its
  order. Laws (LAWS.bend, `--verdict`): `nf.u32`, `nf.free`, `nf.lam`,
  `nf.sub`, `nf.let`, `nf.beta`, instances, one a kind of step, where
  both sides compute and meet; a wrong one (the occurrence's name for the
  binder's) fails. gate10: 1,880 + 28 + 253 the same, eta and G too.
  SimDrive's parse 9.07 -> 7.92 s; the rest of a normal form's cost is
  the environment's trie (an `em.set` copies a path of about ten nodes,
  freed again after the subtree; an `em.get` walks one, every node
  shared).
- **check-ctr's success path in one read** (Check.bend's `ctr.find`;
  `K.w`, `khead` and `kfill` pass the state by hand, no bind). check-ctr
  read the book three times through the monad, rebuilt the datatype's
  constructor list without the refined-away names (`cr.drop`) and walked
  it twice (`cr.has`, `cr.get`), for every constructor it checked (a U32
  literal in a pattern is 32 `WCon`s and 32 Bools). `ctr.find` reads the
  type's whnf, the datatype's entry and the constructor in one pure walk:
  the first constructor of that name, not in r, which is the entry
  `cr.get` finds in `cr.drop`'s list (it keeps the order and drops only
  names in r). When a read fails, the rule's own reads run again and make
  its error. gate11: 1,880 + 28 + 253 the same, eta and G too; ana's 253
  files 0.76 -> 0.70 of upstream's time, upstream's tests 0.44 -> 0.42;
  SimDrive 19.7 -> 15.2 s (upstream 9.4), its 245,621-node cut 1.31 ->
  1.05 s (upstream 1.03).
- **The parser's hot readers pass the state by hand** (Lex.bend: `P.peek`,
  `P.pos`, `P.col`, `P.nl`, `P.ahead`, `P.at`, `P.take`, `P.skip`,
  `P.bump`, `P.lexeme`, `P.skip_pos`; Res.bend: `P.span`, `P.span2`,
  `P.var`, `P.reso`, `P.own`, `P.open`, `P.fresh_index`, `P.tld`,
  `P.ctr_n`; Parse.bend: `name.var`). Each was a do block over
  `L.P.cur()` or `L.P.env()`: a bind (two closures) and a shared copy of
  the cursor or the Env, whose field reads then bumped and dropped every
  other field (an Env has eleven). Now each matches the state's own Cur
  and Env and builds them again. Three reads branched with `Bool.pick`,
  which builds both arms: `tab.has` read both tables, `qual` built
  `ns:k` for an empty ns, `P.reso` looked an undotted name's prefix up in
  the aliases; each is a match now. gate12, gate13, gate14: 1,880 + 28 +
  253 the same, eta and G too. ana's `Everything.bend` parse 1.37 ->
  0.97 s (its check 2.89 -> 2.51 s, upstream 1.3); ana's 253 files 0.70
  -> 0.59 of upstream's time, upstream's tests 0.42 -> 0.34. What is left
  in the parser is R2's: the jobs' own do blocks (a term's job is five
  binds) and the closures they make.
- **Strictness.** A Bend def's arguments are evaluated before the call, so
  `Bool.pick(T, c, a, b)` evaluates both `a` and `b`. With a recursive call
  in each arm that is 2^n calls: bendbis's first `rows.other` (match
  flattening) did that, and CorpusV2.bend's 32-case `c2.run` took 4 h 39
  min to parse. bendbis branches on a computed value through a def that
  matches on it, never through `Bool.pick` with recursive arms. ana uses
  `Bool.pick` 3,393 times (grep count), so the same trap is open there:
  milestone 3's profile of ana's checking will show whether it bites.

## A good fit for ana: what ana is, measured

**The tree** (d4cafc4, 2026-11-18; counts of source lines by grep, an
estimate until bendbis's own census replaces it): 253 files, 112,829 lines,
4.67 MB; 13,954 `def` lines, 232 laws, 871 types, 15 `@unsafe`, 20 foreign
`import "x.c"` lines, 8 `!` calls, 1,453 template (`~`) lines, 2,560 `do`
blocks, 314 rewrites, 7,739 `match` and 15,128 `case` lines, 425 `{==}`, 4
`?TODO`, 38 parallel lets, 761 lines with F32 literals. 234 distinct
Base-style names; the most used: `Bool.pick` 3,393, `Bool.and` 2,030,
`IO.pure` 1,476, `Nat.show` 1,228, `Nat.is_eq` 1,158, `Bool.or` 1,114,
`U32.is_eq` 1,095, `Nat.add` 1,063, `List.append` 855, `Bool.not` 791,
`List.length` 664, `IO.print` 574, `String.eq` 548.

**Checking it with upstream** (olimpo, Ryzen 7 3700X, bun 1.4.2):
`bend bend/Everything.bend` (64 files, 2,522 declarations) 1.42 s wall,
2.40 s CPU, 299 MB, ALL PROOFS CHECK (delfos, i7-1160G7: 1.08 s wall). Each
of the 253 files alone with `--check-only`: 147 ALL PROOFS CHECK, 105 SOME
PROOFS FAIL on promises only (@unsafe or foreign effects: the verdict, not
a check error), 1 check error (tests/planwin.bend: `P.sp.path` is not
defined). Sum 688.6 s (2.0.39) and 892.8 s (HEAD); median 0.72 s, p90 2.6
s; the slowest: CorpusV2.bend 194.6 s (HEAD 249.6), tests/chain.bend 83.4,
tests/Sim.bend 75.4, tests/SimDrive.bend 32.7, Box/Main.bend 18.9,
Box/Lint.bend 11.8. On delfos (2.0.39, 6 at a time, 2026-11-21) the same
253 outputs, byte for byte; sum 1,219 s, CorpusV2.bend 180.2 s,
tests/chain.bend 144.6, tests/Sim.bend 115.5, tests/SimDrive.bend 101.9. A
Bend process checks on one thread, so ana's checks fan out as processes.

**Parsing it with bendbis** (delfos, one thread a file, 8 at once): all 253
parse; the files' sum is 920 s (each file re-parses Base and its imports);
CorpusV2.bend 87.6 s, tests/chain.bend 80.1, tests/Sim.bend 64.2,
tests/SimDrive.bend 39.9, Box/Main.bend 29.6; Everything.bend 1.97 s, 30
MB. So bendbis's parser alone is slower than upstream's whole check today
(milestone 3's work): the big files pay for `c2.args`'s expansion and
Base's re-parse.

**Where ana's run time goes** (docs/r9/PLAN.md, run 9 on rented RTX 5090s
at 400 W): 858 ms a step, 38,200 tok/s (from 2,352 ms before the run's
speed work). A step issues 9,747 bulk ops through `bulk.c` (Bend's foreign
effects: cuBLAS for products, NVRTC kernels for einsums): products 507 ms
(near TF32's peak, ~90 TFLOP/s on the big ones), einsums 358 ms; the GPU is
busy only 51-80% of the step, so Bend's host loop issuing ~9,700 effects a
step bounds it as much as the GPU. Its honest ceiling at TF32 is ~0.65-0.7
s a step. ana's own Bend GPU kernels (`bend/Bang/`, upstream's `!`) on the
same 5090: a `!` with no work costs 1.30-1.48 ms; the GEMM 1.6-3.5 ms
against cuBLAS's 0.12-0.40 (9-25x slower); the GLA scan 1.16 ms against
`bulk.c`'s 0.28-0.52 (2.5-4x). Upstream's `!` runs one persistent grid of
128 x 2^CUBE_LOG lanes (at most 16,384; a 5090 holds 348,160 resident
threads), scalar F32 with no tensor cores and no FMA, and its F32.exp is the
host's double `exp` on the CPU but `expf` on the GPU.

**What ana needs from its Bend that upstream does not give:**

1. Checking ana's tree fast: upstream spends 194.6 s on CorpusV2.bend (one
   of its defs, `c2.args`, normalizes to 11.4 M nodes; how much of the
   194.6 s that costs is not measured yet); Base is re-read and re-checked
   by every process.
2. GPU code with no per-op launch: one `!` costs more than `bulk.c` takes
   for a whole op, so the dense step's ops must compile into few launches
   (a layer, a step) or a replayed graph, not one launch each.
3. Matrix products on tensor cores (TF32 or BF16) written in Bend, not
   cuBLAS: 507 ms of the 858 with every op timed alone.
4. Flat data-parallel kernels (einsums, scans, reductions) over every lane
   a card has, not a fork tree capped at 16,384 lanes.
5. One F32 semantics on every executor (exp, FMA), so a GPU run equals the
   CPU's bit for bit, as ana's tests demand.
6. Less strictness tax: `Bool.pick`'s both-arms evaluation (above).

The direction among these is the user's: the checker first (1), then
training fast all in Bend with no `bulk.c` (2-5). Milestones 3-6 are their
gates.

## ana's training twice as fast: the design (the user's goal, 2026-11-28)

The user, 11-28: "/goal ana's training with bendbis should be twice as
fast as training with vanilla bend. Use the functor adjunction approach
for insight and denotational design."

**The target.** Run 9's trainer (fp100m, batch 16, micro-batch 4, ctx
2048, Muon, tf32; ana d4cafc4) built by vanilla bend takes 858 ms a step
on a 400 W RTX 5090 (1,040 ms on another box). Twice as fast is 429 ms
or less a step, on the same box with the same settings, steady state
over steps 12-18, both builds timed in one session.

**The budget, from run 9's profile (ana docs/r9/PLAN.md §5).** A step
does 33.9 TFLOP of matrix products and 93 G einsum terms in 9,747 ops,
one launch each. Timed one op at a time: products 507 ms (the big ones
at ~90 TFLOP/s, near TF32's peak), einsums 358 ms. The GPU is busy only
51-80% of the step: the host, Bend's loop issuing the 9,747 effects,
bounds the step as much as the GPU. So:

- At TF32 the products alone take ~0.45-0.5 s, more than 429 ms:
  **twice as fast cannot be reached at TF32.** It needs BF16 products
  (FP32 accumulation; tensor cores run BF16 at about twice TF32's rate):
  ~0.2-0.25 s.
- The einsums: ~0.2 s at memory speed as they are; fusing maps (310 GB
  of n·d passes a step) and the 3 softmax layers' t×t maps (151 GB)
  brings them to ~0.1-0.15 s.
- The host: ~0 once a whole program is a few launches.
- Sum: ~0.35-0.4 s a step, 2.1-2.4x. Without BF16: ~0.6-0.65 s, 1.3-1.4x.

**The denotation (already in ana).** ana's dense model is a program: a
list of ops (Dense/Op.bend: Mm, a product; Ein, an einsum; Seq, an einsum
run slice by slice) over one store, an Array<F32>. Each op means a
function from the store to the store (Bulk.bend's definitions), and
reverse mode is a transformation of programs (Elliott). Write `Prog` for
programs, `Fun` for functions from stores to stores. The meaning
`⟦·⟧ : Prog → Fun` is a monoid homomorphism: ⟦[]⟧ = id, ⟦p ++ q⟧ = ⟦q⟧ ∘
⟦p⟧. That is the homomorphism level, and it is the specification of
every faster executor.

**The adjunction (insight).** `Prog` is the free monoid on `Op`: lists
under ++. The free-forgetful adjunction (Free ⊣ U, monoids over sets)
says a function from ops into any monoid M extends to exactly one
homomorphism from programs into M. So a compiler is not a set of ad hoc
passes. It is a choice of target monoid, `Kern` (programs of fused GPU
launches, composed by ⊗, which fuses when it can), plus what one op
becomes. Correctness then comes from the denotational design:
- give `Kern` its meaning `run : Kern → Fun`;
- require `run` to be a homomorphism: run(k ⊗ l) = run(l) ∘ run(k);
- require each op to compile to its meaning: run(C [op]) = ⟦op⟧.

Then run ∘ C = ⟦·⟧ on every program. The two functors between bend and
bendbis are the two directions:
- **F** embeds vanilla programs: an op becomes a kernel alone, and ⊗
  only sequences. That is today's trainer, one launch an op, the
  no-regression floor.
- **G** lowers a `Kern` to plain Bend: its ops, run by Bulk.bend's
  definitions. That is the reference every kernel is tested against.

The unit and counit say that lifting and then lowering keeps every
program's meaning (G ∘ C ≅ id on ⟦·⟧).

**Where ⊗ and the executor find the speed** (the five items, 11-28):
1. **A compiler and runtime of its own.** bendbis emits each `Kern`'s
   kernels as C text, the CUDA dialect and a C dialect from the same
   source, compiled at start (NVRTC on a GPU). The host glue is
   bendbis's runtime, emitted like comp.ts's, not bulk.c.
2. **Few launches.** One `Kern` launches once a program (a persistent
   kernel, or one replayed graph), not 9,747 times.
3. **Products on tensor cores, written in Bend.** The kernel generator
   tiles a product for mma (TF32, then BF16), law-delimited: its meaning
   is Bulk.bend's gemm up to the stated rounding.
4. **The whole card.** Grids sized to the card (a 5090 holds 348,160
   resident threads), not a fork tree capped at 16,384 lanes.
5. **One float semantics.** exp and log defined in the emitted source
   itself, and fused multiply-add explicit (fmaf on both), so the C and
   CUDA dialects compute the same bits.

ana's `Op` is the input language, and each fusion is a law of ⊗ over
Bulk.bend's meaning: map after map is one map of the composed
expression; a product's epilogue (α, β, a following map) joins the
product; same-shape independent ops batch (Muon's 2,926 ops a step); a
softmax's max, exp, sum and divide over a t×t map is one pass.

**Milestones and gates** (each gate against G's reference, never a
golden written by hand):
- K0: `Kern`, `⊗`, `run` and G in Bend; fusion laws over Bulk.bend's Ex
  (substitution) proven where the checker can, tested on inputs where
  it cannot.
- K1: C : Prog → Kern with F's ⊗ (no fusion). Gate on the CPU: run(C p)
  equals P.run p bit for bit on ana's tests (dense, seq, dualgrad).
- K2: the C dialect emitter and runner. Gate: the same bits as K1 on
  the CPU.
- K3: the CUDA dialect and one launch a program. Gate on a rented 5090:
  the same bits as the C dialect; then a step's time (expected ~0.65-0.7
  s at TF32, the host gone).
- K4: fusion and batching. Gate: as K3; einsums ~0.1-0.15 s.
- K5: tensor-core products, TF32 then BF16. Gate: rounding within the
  stated law; losses track the TF32 run; a step ≤ 429 ms.

**Honest risks.** K5's generated products must reach cuBLAS's ~85% of
peak, which is the hardest part. 2x needs BF16, which is the user's call
on numerics. Every GPU gate needs rented time, rented only on the
user's OK.

### K0, done (2026-11-28)

In ana, since `Op` is ana's: `bend/Dense/Kern.bend`, its test
`bend/tests/kern.bend`, the count `bend/KernPerf.bend` (`kern-perf`), the
flake check `bend-kern` (ana 55d87eb).

- **Kern.** A launch is `LOne{op}` (one op, by its definition) or
  `LMap{ops}` (a group of pointwise maps run point by point). G is `low`, a
  kernel program's ops in order; `run = P.run ∘ low` is the reference. C is
  foldr of `push`, which fuses an op into the launch after it when `fuse`
  allows; ⊗ is `join k l = C(low k ++ low l)`.
- **Proven by `--verdict`** (no floats needed): `run.app` (⟦·⟧ is a monoid
  homomorphism), `low.app` (G is one), `low.C` (G ∘ C = id: compiling keeps
  every op, in order), `C.hom` (C(p ++ q) = C p ⊗ C q), `join.low`, `run.C`
  (run ∘ C = ⟦·⟧). Four mutants of the compiler fail the laws.
- **Tested bit for bit** (what `fuse` must guarantee, on the CPU): a group
  run point by point leaves the store its ops leave. Rule 1: the group's
  ops share one loop with no reduced index, each writes a lane (row-major
  strides), and every written cell is outside every region the group
  touches or in a lane at the very same offset. Checked on maps that fuse,
  maps that must not (a lane one cell off, a fixed cell inside a written
  lane, an op reading its own lane one back), and a small4 step (zero,
  forward, backward, update; Muon and AdamW), all 8,388,608 cells. Three
  mutants (no hazard check, no accumulate, no self check) fail it.
- **What rule 1 buys on run 9's step: little.** Launches 9,747 → 9,319
  (−4.4%): forward 443 → 434, backward 1,262 → 1,253 (each 4 times a
  step), update 2,926 → 2,570. The forward's maps mostly sit between a
  row reduction and a product (RMSnorm's sum of squares then its scale,
  the per-head norms, the activation after a product, the residual add
  after one), so they have nothing pointwise to join.

**What that changes.** Run 9's own numbers say the step is bound by
launches more than by arithmetic: the GPU is busy only 51-80% of a step,
and `BEND_GEMM_NUMERICS=bf16` on the second box took the step from 1,040
to 1,025 ms, 1.5%, so faster products alone do little until the host's
9,700 launches are gone. The next rules, by the launches they remove:
1. **Same-shape products batched** (the update: 1,395 products, 750 of
   them 768×768×768; Muon's Newton-Schulz runs the same 5 steps on 57
   same-shape matrices one after another). Needs the commutation law
   (ops with apart footprints commute) and Muon's scratch per matrix.
   Expected: the update's ~2,570 launches to ~200.
2. **Row kernels**: a row's reduction with the maps before and after it
   (RMSnorm, the head norms, softmax), the rule-1 argument one level up
   (rows instead of cells).
3. **Product epilogues**: the map after a product, the residual add.
4. Then one replayable launch a program (K3), where the rest of the host
   time goes.

### K1 and graphs on a 5090 (2026-11-28): a correction

Two items timed on one rented RTX 5090 for 9.2 minutes (the user: "Once you
have enough items to be tested on a gpu, you have permission to rent a gpu
box, but keep the rent time below an hour"; ana docs/r9/PLAN.md §7, logs in
ana run/v9/speed/s7):

- **K1, Muon batched** (ana `bend/Dense/Batch.bend`, `tests/batch.bend`):
  the update's 2,926 ops are 325, bit for bit on the CPU.
- **Graphs** (ana `bulk.c` bk.graph.open/close, `Dense/Run.bend` run.k):
  the trainer's four programs captured once each as a CUDA graph and
  replayed, Bend issuing nothing.

Run 9's step: 846 ms vanilla, 850 ms with K1, 849 ms with K1 and graphs,
840 ms with BEND_GEMM_NUMERICS=bf16 too. **The paragraph "What that changes"
above was wrong**: the step is not bound by launches. Profiled op by op, the
new step's 7,146 kernels take 886 ms against 849 ms unprofiled: products
506 ms (434 in the big ones at ~75 TFLOP/s on average, TF32's peak for the
8192-row ones), einsums 380 ms (fills 44, the rest a long tail of maps,
copies and softmax pieces). So K3's "one launch a program" buys nothing by
itself, and the milestones that matter are:

- **BF16 operands** (K5): the products' A and B stored in BF16, F32
  accumulation. cuBLAS's bf16 compute type on F32 operands, as measured,
  gains 1%. The user's call on numerics.
- **Fusion** (K4), in Kern's ⊗: the einsums are memory-bound passes, and
  only fewer passes shorten them (maps into a product's epilogue, row
  kernels, a fused attention for the 3 softmax layers, GLA's chunk as one
  kernel).

Estimate: both, ~0.44 s a step (1.9x); fusion alone, ~0.65 s (1.3x).

### K4, first rules: deferred zeros, and a measured miss (2026-11-28)

In ana (`bend/Dense/Zero.bend`, `bend/Dense/Small.bend`; ana docs/r9/PLAN.md §8). The user: "The goal isn't
satisfied yet: keep working"; BF16 operands are still the user's call, so these change no numerics.

- **Where the step goes.** ana's census, in run order, matches the profiled step op for op, so each millisecond has
  its op: the maps and reductions already run at the memory's speed, and the backward recomputes the forward (162 ms
  of the step; the store is one array of at most 2^31 floats, 1.77G in use, so keeping every layer's workspace,
  3.4G more, does not fit until a fused attention drops the t×t maps).
- **Deferred zeros**, a rewrite of programs by four laws of their meaning (a zero commutes with an op apart from its
  cells; zeros split; zero then an op adding into exactly those cells = that op overwriting; zero then an op
  overwriting them = that op). A backward's zeros 4.56G floats → 1.50G, its accumulating reads 5.82G → 3.32G; every
  cell bit for bit on the CPU (8 mutants fail the test). Run 9's step on one 5090: 878 ms vanilla → **826 ms**
  (1.06x), losses the same to 1e-6.
- **Small products as einsums** (the law: an α = 1, β ∈ {0, 1} product is the einsum of its terms in the same
  order, bit for bit on the CPU): measured slower, 1,313 ms, since bulk.c's einsum kernels do not tile. Not used.

Twice as fast is ≤ 439 ms on that box. Left: BF16 operands (~450 → ~230 ms of products), the recomputation (162),
a fused attention for the softmax layers (~125), GLA's chunk einsums (~35). Without BF16 about 1.5x at best.
