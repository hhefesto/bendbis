# Bend, from its laws

Bend is a fast, dependently typed, affine lambda calculus. This branch
holds the laws that say so, in Bend 2, and an implementation of Bend built
from them and from nothing else: bendbis, Bend in Bend.

- `Spec.bend`: the words the laws use. The calculus (nineteen term forms),
  what terms compute to, which have which types, how they run on one lane
  and on many, and what a run costs.
- `LAWS.bend`: the laws, over the Spec's words and the implementation's
  names.
- `impl/`: the implementation. `PROOF.bend`, beside the laws: its proofs.
- `flake.nix`: the Bend the laws are checked with (`nix build .#bend`;
  `nix develop` puts `bend` on the path, with the kernel `--verdict` needs).

`Spec.bend`, `LAWS.bend`, `flake.nix`, `nix/` and this file are the
human's. Nothing else may change them.

## What Bend is

- **A lambda calculus.** Functions, pairs, labels and matches on them,
  equality and rewriting, kinds. A datatype is a pair over a label, and
  `Type : Type`.
- **Dependently typed.** A type is a term, so a type may name a value, and
  a law is a type whose proof is a def.
- **Affine.** A variable runs at most once (`x`), never (`-x`), or freely
  (`+x`, only for data). So nothing is collected: a value is freed where
  it is used, and only `+` values are counted.
- **Fast.** The part that runs is the live part; types and `-` parts are
  never run. A parallel let forks, and the same code runs on one core, on
  every core and on the GPU.
- **Written in Bend 2's notation**, as upstream's guide gives it
  (`bend guide`).

## The laws

Proved in Bend (`bend PROOF.bend --verdict` is the gate; a check without
`--verdict` is not a proof):

| Law | What it says |
|---|---|
| `beta` | `(x => f)(v)` is `f` with `v` for `x`. |
| `split` | A match on a pair hands over its two fields. |
| `hit`, `miss` | A match on a label takes its case, or goes on to the next. |
| `unfold` | A def's name is its body. |
| `cast` | A rewrite by `{==}` changes nothing. |
| `joins` | However a term is computed, the results meet. |
| `dependent` | The type of a call may name its argument. |
| `one_universe` | `Type` is a type, and so is `Data`. |
| `equal` | `{==}` proves `{a == b : T}` only where `a` and `b` compute to one term. |
| `preserved` | Computing keeps the type. |
| `data` | A value of a `Data` type holds no function and no call. |
| `empty` | No value has the type with no label. |
| `run` | A run takes only the calculus's steps. |
| `fuel` | More steps never change an answer. |
| `par_answers`, `par_sound` | One lane and every lane answer the same. |
| `fork` | A pair's work is the sum of its fields', its span the longer. |
| `lanes.one`, `lanes.more`, `lanes.span` | On one lane a run takes its work; a lane more never takes longer; none beats the span. |
| `sound` | The checker accepts only well typed books. |
| `progress` | A checked term is a value or it steps: it is never stuck. |
| `affine` | In a checked def a plain variable runs at most once, a `-` one never. |
| `erased` | Forget every dead part, but for a dead argument that is a variable, and a def answers the same in the same steps. |
| `one`, `many`, `gpu` | A def answers what the calculus says, on one core, on every core and on the GPU. |
| `read_show` | A program printed reads back the same. |
| `lower_same`, `lower_idem`, `lower_plain` | An addition (F64) means its definition in plain Bend; lowering twice is lowering once; a plain program is left as it is. |

Measured, because Bend cannot say them. The judge runs them, on programs
the implementation has not seen (upstream's own tests and benchmarks among
them):

- **Same as Bend.** The command accepts and refuses what upstream `bend`
  does (the Bend of `flake.nix`), with the same answers. A lowered program
  is one upstream accepts, and it answers there what the original answers
  here.
- **Checks itself.** It accepts its own source, and `PROOF.bend`.
- **F64 is the machine's double.** Every operation, bit for bit, against
  the CPU's.
- **No leak.** A run frees every cell it takes but its answer's.
- **GPU, then every core, then one core.** On work that splits evenly,
  past a stated size, wall time is in that order.
- **Faster than what there was.** Each lane beats upstream `bend` and
  bendbis branch `port` (`b38a712`, `master` until 12-06) on the same
  programs, the GPU first, then every core, then one. Checking beats
  upstream's too.
- **The model is real.** A run takes no more than a stated number of
  seconds for each step of `S.time`.

## What the laws leave out, and why

- **That live code always ends, and that no checked def proves a
  falsehood.** Bend cannot prove these of its own theory. Upstream proves
  them in Lean (`bend2/bendtt.lean`: `halts`, `consistent`), of a checker
  that accepts what upstream's accepts. So they are held here by *Same as
  Bend*, which is why the checker must refuse what upstream refuses: a
  recursion that does not shrink above all.
- **Everything of Bend 2 past its core.** In: imports, datatypes, defs,
  `match`, laws and proofs, quantities and kinds, parallel lets and `!`,
  `Unit`, `Bool`, `Nat`, `U32`, `Maybe`, `List`, `String` and `Char` as
  Base has them, the `Equal` lemmas, `IO.print` and a `do` block over it,
  and F64; since 12-06 (not part of the blind build: `impl/NOTES.md`,
  "F32 and arrays") also `F32` and `Array` as Base has them. Out, for
  now: templates, `Map`, every other
  effect, apps, the JS target, `--publish`. The judge's programs keep to
  what is in.

## F64, the one addition

A bendbis program may say what upstream refuses:

    import Base
    import F64

    def area(+r: F64.F64) -> F64.F64:
      (3.141592653589793d * r * r : F64.F64)

- The type is `F64.F64`: IEEE 754 binary64, its 64 bits as two `U32`,
  `F64{hi, lo}`, the sign and exponent in `hi`.
- The operations are `F64.add sub mul div sqrt neg abs`, `F64.is_eq is_ne
  is_lt is_le is_gt is_ge`, `F64.is_nan`, `F64.from_u32`, `F64.from_f32`
  and `F64.to_f32` (an F32 given and taken as its 32 bits, a `U32`), and
  `+ - * / < <= > >=` through `(.. : F64.F64)`.
- Each rounds to nearest, ties to even. A NaN result is the quiet NaN
  `0x7FF8000000000000`.
- A literal is a decimal with a `d` after it and no name character after
  the `d`: `1.5d`, `1.0e-3d`, `0.1d`. It is the F64 nearest the decimal,
  ties to even.
- Its definition in plain Bend is `impl/lib/F64.bend`, which imports Base
  alone. Lowering a file replaces a header line `import F64` by an import
  of that file under the name `F64`, and each literal by
  `F64.lit(HI, LO)`, its two words; it moves nothing else. A file with no
  bare `import F64` is plain, and comes back as it is.

## For the implementer

You are given the laws and Bend, and you build Bend.

Deliver, all under `impl/` except the proofs:

1. `impl/Bend.bend`, with the names `LAWS.bend` asks for, at these types:

       type Program is Data
       read(s: String) -> Maybe<&2, Program>
       show(p: Program) -> String
       lower(p: Program) -> Program
       plain(p: Program) -> Bool
       core(p: Program) -> Maybe<&2, S.Book>
       check(bk: S.Book) -> Bool
       one(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>
       many(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>
       gpu(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>

   It may import other files of `impl/`.
2. `PROOF.bend` at the root, importing `LAWS.bend`: a proof of each law.
   It may import proof modules from `impl/proof/`. A law you could not
   prove stays open; say which, and what you tested instead. The eight
   laws that are one step from the Spec (`beta` to `cast`, `dependent`,
   `one_universe`) are where to start; `sound`, `one`, `many`, `gpu` and
   the notation laws are the ones about your code, and matter most; `joins`,
   `preserved`, `progress`, `data`, `empty` and `erased` are the calculus's
   own theory, the hardest, and may well stay open.
3. The command. `impl/build.sh` builds `impl/bin/bendbis`, which takes
   upstream's command line for what is in:

       bendbis FILE.bend               check; run main and print its answer
       bendbis FILE.bend --check-only  check only: ALL PROOFS CHECK or SOME PROOFS FAIL
       bendbis FILE.bend -o OUT        build a native binary
       bendbis lower FILE.bend         print the file lowered to plain Bend
       OUT --threads N                 run on N cores
       OUT --gpu off                   run `!` calls on the CPU
       OUT --cells                     also print, to stderr, the cells taken and freed

   Its reader, checker and compiler are the functions of `impl/Bend.bend`,
   or ones proved equal to them. Keep shell thin: the logic is in Bend.
   The C a compiler emits, and the runtime it emits with it, are its
   output, not foreign code; `clang` builds them.
4. `impl/lib/F64.bend`: F64 in plain Bend.
5. `impl/MEASURED.md`: the constants the measured laws need (seconds per
   step, the size past which more lanes win), how you measured them, and
   your own run of each measured law on programs of yours.
6. `impl/NOTES.md`: the design, what is proved, what is only tested, and
   what failed, as it is.

Order: the checker first, then running on one core, then every core, then
the GPU. Speed counts: three measured laws are judged against two existing
implementations. Make your own work parallel too: proofs split over
modules that check at once on every core, tests that run at once.

Rules:

- Work only in `impl/` and `PROOF.bend`. Read nothing outside this
  branch's files except what the pinned `bend` prints: `bend guide`,
  `bend guide shaders`, `bend guide effects`, `bend base`, `bend --help`.
  No other directory of this machine, no other branch, no earlier commit
  of this repository (`git log`, `git show` and `git diff` only on this
  branch), no network.
- No `@unsafe` and no foreign code behind anything a law names.
- Bend first. Shell where a thin shim is needed. No Python, no Perl, no
  GHC.
- No push, no rented machine, nothing deleted outside `impl/`. Commit to
  this branch as you go.
- This machine has no NVIDIA card. Build the GPU lane, run its `!` calls
  on the CPU here, and say plainly that the GPU itself was not run. The
  judge runs it later on a rented one.
- Report what is proved, what is only tested and what failed, as it is.

## After the build: the adjunction

`impl/adj/` (2026-12-06, a sighted addition, as F32 and arrays are): Bend
and bendbis as two categories, the inclusion and the lowering as functors
between them, adjoint both ways, 38 laws proved under `--verdict`, and a
gate that runs the two commands. `impl/adj/README.md` has what is proved,
what is only measured, and what neither says.

## Credits

Bend is by [HigherOrderCO](https://github.com/HigherOrderCO), created by
Victor Taelin and built by its team and contributors. `Spec.bend` restates
the declarative theory of Bend's kernel, `bend2/bendtt.lean` (the part it
calls CLAIMS), from bendlang/bend at commit `0e2f38f7`; the F64 notation is
bendbis's. Bend is shared under the Apache License 2.0, and so is this:
see `LICENSE` and `NOTICE`.
