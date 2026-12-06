# bendbis, from the laws: notes

Built blind, from `README.md`, `LAWS.bend`, `Spec.bend` and what the
pinned `bend` prints and answers. Nothing here rounds up.

## What is here

| Path | What |
|---|---|
| `Bend.bend` | the laws' names: `Program read show lower plain core check one many gpu` |
| `Lex.bend`, `Parse.bend`, `Ast.bend` | the reader: text → tokens (layout) → bracket trees → declarations |
| `Elab.bend`, `Map.bend` | declarations → a book of the calculus (`S.Book`) |
| `Eval.bend`, `Check.bend` | the checker: values, quoting, conversion, fitting; the typing rules |
| `Term.bend` | affine on every path; a def's calls of itself shrink |
| `Compile.bend`, `rt/runtime.c` | a checked book → C; the runtime emitted with it |
| `Gpu.bend`, `rt/gpu_head.cu`, `rt/gpu_tail.cu` | the GPU lane: which defs, their device code, their expansion; the CUDA side |
| `Lower.bend`, `lib/F64.bend` | lowering (the import line); F64 in plain Bend (a part) |
| `lib/Base.bend` | Bend 2's Base, the part that is in, as `bend base` prints it |
| `Show.bend`, `Dump.bend`, `Main.bend` | answers in Bend's notation; the command |
| `proof/*.bend`, `../PROOF.bend` | the proofs |
| `build.sh`, `lim.sh` | build; the memory cap and time limit every bendbis process runs under |
| `test/gate.sh`, `test/run.sh`, `test/measure.sh` | the proof gate; cases against upstream; timings |
| `test/Calc.bend`, `test/calc.sh`, `test/model.sh` | the calculus's own machine on small programs, against the compiled lanes; its step counts against wall time |
| `test/gpu/` | the GPU lane's programs, `bundle.sh` (what goes to a box), `box.sh` (what runs there), `REPORT-gtx1080.txt` (what came back) |
| `GPU-RENT.md` | the one GPU rental: 14.1 minutes, about one cent |

`build.sh` compiles `Main.bend` with the pinned upstream `bend` into
`bin/bendbis.bin`; `bin/bendbis` is a shim that sets `BENDBIS_HOME` and
runs it through `lim.sh` (a systemd scope: 4G, no swap, 600 s;
`BENDBIS_MEM`, `BENDBIS_TIME`). bendbis does not build itself (its
`Main.bend` uses file and process effects, which are out).

## Design, in short

- **A Program is a text that reads**: `Program{text, ok}`, `ok` a proof
  that the reader takes `text` whole. `show` is the text, `read` runs the
  reader's check. `lower` works on the text, then checks its own output
  (it reads, and is plain) and returns `p` unchanged where it does not;
  `core(p)` is the book of `lower(p)`'s text. So the four notation laws
  hold by construction, with one lemma (two proofs of a Bool equality are
  one).
- **A datatype** is a def: `Sig` of a label and, by a `Mat` on it, its
  constructor's fields, a chain of `Sig` ending in `Enu{[0n]}`. `K{x, y}`
  is `(K, (x, (y, 0n)))`. Labels are global, from `10n`.
- **A match** on a variable is its case tree applied to the variables in
  scope: `Ap(..Ap(tree, v1).., vn)`, `tree = Lam.. Prj{Mat{..}}`. Every
  variable that runs is bound again, the ones before the scrutinee above
  the `Prj`, the ones after it inside each branch. In a branch the
  matched variable stands for its pattern. This is the shape `S.walk`
  walks.
- **The checker** is bidirectional over values (closures, levels), by
  value, with def calls kept folded where their tree cannot go on, and
  arguments put off until a match needs them. It returns the term with
  the quantities the types ask for (calls, pairs, erased lambdas);
  `B.check` asks that nothing had to be set. A match on variables is
  checked against the goal abstracted over them.
- **IO is its trace**: `lib/Base.bend`'s `IO.OP` has a fourth constructor,
  `Print{text, rest}`, and `IO.print` is a def. A main of type `IO(Unit)`
  is an ordinary term; natively a `Print` prints where it is built.
- **Native code**: a def is a C function of its live parameters; values
  are one word (odd: a number; even: a node with a count); `Nat` and
  `U32` are machine numbers with Base's arithmetic replaced by C's; a
  match frees the node it opens; a binder used n times is counted n-1
  times where bound, so every use is a move; lambdas are lifted; a
  parallel let forks tasks onto per-thread deques (work stealing).
- **`f!(x)`** is read as the call under an erased let of the label `3n`
  (`-! = &3; f(x)`): a dead part, so the book means what it meant, and
  the compiler finds the mark.
- **The GPU lane** (`Gpu.bend`). A def is fit for the device when its
  live parameters and its answer are numbers (`U32`, `Nat`, a datatype
  with no live field) and its body is variables, such numbers, lets,
  matches on those, calls of fit defs on all their arguments, and
  parallel lets. For a `f!(x)` whose `f` is fit with every def it may
  call, three things are emitted: the device's code (`OUT.gpu.cu`: each
  def a function of untagged words, statements only, a call of itself as
  a loop, a parallel let's calls one after the other on the lane's
  stack); the expansion, on the host (a parallel let's calls expanded in
  turn until `--gpu-lanes` are side by side, 16384 by default: those are
  tasks, and so is any call met of a def that loops and does not fork);
  and the tables. At run time a round's tasks are run by one CUDA kernel,
  one task a lane; a task with no answer yet stops the expansion, which
  starts again with the answers so far (kept by def and arguments), until
  none is missing. With no nvcc the device's file builds for the CPU and
  the binary has no device in it; with no device at run time, or with
  `--gpu off`, the `!` runs on the CPU pool. `--gpu sim` runs the
  device's code on one core here; `--gpu-stats` says what happened.

## The laws

`bend PROOF.bend --verdict` says **SOME PROOFS FAIL: 14 TODOs** (14 laws
are open). `test/gate.sh` copies `LAWS.bend` keeping only the laws
`PROOF.bend` fills, unchanged, and there `bend PROOF.bend --verdict` says
**ALL PROOFS CHECK**. Each `proof/X.bend` also passes `--verdict` alone.

Proved (18): `beta split hit miss unfold cast` (one `Par` step, with
`Par.refl`), `dependent`, `one_universe`, `fuel`, `lanes.span`, `affine`,
`one many gpu`, `read_show lower_same lower_idem lower_plain`.

What these proofs do **not** say:

- `one`, `many`, `gpu` hold by `{==}`: `B.one/many/gpu` *are* `S.eval`.
  The compiled lanes are another thing (`Compile.bend`, `Gpu.bend`, C,
  CUDA); nothing proves them equal to `S.eval`. They are tested: against
  each other, against upstream's binary, and, on five small programs,
  against `S.eval` itself (below).
- `affine` is a theorem about `B.check`, which runs `S.affine`. But
  `S.affine` adds a variable's uses over a match's branches, and my
  elaboration binds the variables before a scrutinee once, above the
  branches: so `B.check` refuses the books of most real programs
  (`Nat.sub` already). The command therefore does not call `B.check`: it
  runs the same typing function (`C.book`) and `Term.bend`'s path-wise
  affine check. To make `B.check` usable the elaboration must pass those
  variables through the match instead; not done.
- `lower_*`: `lower` only replaces the `import F64` line (no literals).

Open (14), none found false:

- `joins` (confluence), `equal` (needs `joins`: a `Typed.conv` chain must
  be joined), `preserved`, `data`, `empty`, `progress`, `erased`: the
  calculus's theory; not attempted.
- `sound`: not attempted. The checker is by evaluation with closures;
  its soundness needs that evaluator related to `Par`.
- `run`: needs the substitution algebra (`walk`'s environment against
  iterated `inst`); not attempted.
- `par_answers`, `par_sound`, `lanes.one` (needs span ≤ work, i.e.
  `par_answers` with a count), `fork`: not attempted. `fork`'s second half
  looks provable without its hypotheses (per round, a pair moves iff a
  field moves, given that a value does not step).
- `lanes.more`: needs `Nat.div(x, 2n+k) ≤ Nat.div(x, 1n+k)` over Base's
  `divmod.go`; not done.

## Tested, not proved

- `test/run.sh`: 24 small programs, upstream and bendbis side by side:
  24 agree (13 same answer, 11 both refuse).
- bendbis checks `Spec.bend`, `impl/Bend.bend` with all it imports,
  `impl/Gpu.bend`, and `PROOF.bend` (it says 14 TODOs, as upstream does).
- **Against the calculus itself** (`test/calc.sh`, `test/model.sh`):
  `test/Calc.bend`, built by upstream, runs `S.eval` on the book bendbis
  makes of a program. On five small programs (a `!` on `Nat.add`; a tree
  of 16 sums; two forked loops with a match on a computed Bool;
  `pow2!(3n)` on U32; a tree of forks) `S.eval` answers, on one lane and
  on every lane, what bendbis's binary prints on one core, on every
  core, and with the device's code; four of them were also run on the
  rented GPU, same answers. This is the first time the books this
  elaboration makes were run by the Spec's own machine: they do run
  there, and are not stuck. `S.eval` is far too slow for anything larger
  (`pow2!(3n)`: 1193 steps, minutes).
- **The GPU lane, on a GPU**: 20 programs on a rented GTX 1080
  (`test/gpu/REPORT-gtx1080.txt`): on each the GPU lane answered what one
  core answered here, what every core and one core of the box answered,
  and what upstream's binary answered here; no round failed on the
  device. Here, with no device: the same programs with `--gpu off` on 1
  and 16 threads and `--gpu sim` at 3, 64, 16384 and 1000000 lanes.
- Native runs of three more programs give upstream's answers on 1 to 16
  threads, with cells taken = freed.

## Known wrong or missing

- **The GPU lane takes numbers only.** A `!` on a def that makes a node,
  a closure, or matches a U32's bits runs on the CPU (the build says
  which). Upstream's shares its heap with the device; this one does not.
- **The GPU lane's limits.** One `!` at a time is on the device (one
  started meanwhile runs on the CPU). The expansion is one thread on the
  host. A small tree with cheap leaves is expanded whole on the host and
  gives the device nothing (`pow2!(13n)`). A join that is itself a task
  costs a round a level (`test/gpu/mix`: the GPU loses). A lane's stack
  is 16 KB (`BENDBIS_GPU_STACK`): a deep recursion that is not a loop
  would overrun it; a round the device fails is run again on the CPU and
  counted, but an overrun that does not fault would not be seen. CUDA
  takes 0.2 s to start, once a process. The answers of a `!` are kept
  until it ends: memory grows with its distinct tasks.
- **What the device's compiler does to the test programs**: once the
  words are untagged, `tree`'s leaf (`x * a + c`, 4096 times) is folded
  32 steps at a time (read in the PTX nvcc 12.9 writes here), and
  `pow2`'s two equal calls into one. So the device's time on those two
  is not their step count; `collatz` is the one of the three whose lanes
  do all their steps.
- **`bendbis FILE -o OUT` with nvcc**: it runs `nvcc -O2 -w -o OUT OUT.c
  OUT.gpu.cu -lpthread`. That line was run here (nvcc 12.9 from nixpkgs
  behind a shim that adds its headers; no device) and not on the box,
  where bendbis itself cannot run (it is linked against this machine's
  libc): there `box.sh` built the emitted files with clang and nvcc.
- **F64**: only `lit neg abs is_nan is_eq is_ne is_lt is_le is_gt is_ge
  from_u32`. No `add sub mul div sqrt from_f32 to_f32`, no decimal
  literals, no `+ - * /` through `(.. : F64.F64)` (they would call the
  missing defs).
- `bendbis FILE.bend` runs main with the checker's evaluator, not
  compiled: right for small programs, slow for heavy ones. A native
  binary of a main that is not `IO` prints nothing.
- Shrinking: only a def's calls of itself are checked; a written
  constant argument is taken to shrink (upstream refuses `f(0n)` inside
  `f`'s `0n` case); cycles through Base's forward laws are not checked.
- A `+` on a scrutinee is not checked to be on a `Data` type. A def's
  body may name a later def only if it is a type (as upstream) — but Base
  is trusted and not order-checked.
- Error messages are one line a def, not upstream's.
- Out, as the README says: arrays, templates (`~`), `Map`, `F32`, other
  effects, `@unsafe` running, apps. Also not done: a lambda with a block
  body, a parenthesized multi-line match.
- Speed: see `MEASURED.md`. The CPU lanes are slower than upstream's.
  They keep every number tagged; the device's code, which does not, runs
  `tree` on one core here in a quarter of the one-core lane's time when
  clang builds it. The CPU lanes were not given that code.

## Guessed, or found by trial

- The encoding of datatypes and matches above (the Spec fixes the
  calculus, not the reading of Bend 2 into it).
- That an effect may be given a pure meaning (the `Print` trace).
- That `core` is for one self-contained file (the command links files
  itself, with the same `Elab.elab`).
- That `f!(x)` may be a mark in the book (an erased let) rather than
  nothing: the Spec has no word for it.
- That "the GPU" of the measured laws may be a lane for numeric defs
  only, with every other `!` on the CPU, as upstream does where there is
  no GPU.
- The rewrite that names its proof is `%E@e : P` (the guide prints
  `%e@E`). A let's value must be inferable; a match takes only a
  parameter or a field, in order, before any let; a law cannot be called
  by a helper before it is filled (only Base does); `is` is a keyword;
  a line ending in an operator goes on; a `+` on a scrutinee's pattern
  makes its fields `+`: all learnt from upstream's answers.
- `F64`'s path in a lowered program: the absolute path of
  `impl/lib/F64.bend` (the command), `./impl/lib/F64.bend` (`B.lower`).
