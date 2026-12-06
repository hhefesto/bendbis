# Bend and bendbis: the adjunction

Added 2026-12-06, after the build, by the sighted hand that wrote the CPU
and GPU lanes (not the blind implementer; not the human's laws). It is
what cata did for Haskell and Bend, done for upstream Bend and this
branch's bendbis: two categories, a functor each way, and the levels
between "it is a functor" and "it is an adjunction", each a law with a
proof `bend --verdict` accepts, and beside them a gate that runs the two
commands.

## The words (`Cat.bend`)

- **Bend**: upstream's programs, the ones with no addition (`B.plain`).
- **Bendbis**: bendbis's programs, the ones whose lowering has no
  addition.
- A program **means** its book of the calculus, `B.core`. Programs are
  ordered by meaning: p is below q when q is the book p is, wherever p is
  one. Each category is a preorder: at most one arrow between two
  programs.
- **F : Bend -> Bendbis**, the inclusion: an upstream program is a bendbis
  program, unchanged.
- **G : Bendbis -> Bend**, the lowering, `B.lower`: `import F64` becomes
  the import of F64's definition in plain Bend.

## What is proved

`impl/adj/LAWS.bend` states 38 laws; `impl/adj/PROOF.bend` proves each.
`bash impl/adj/check.sh` checks every module with `--verdict`, all at
once: 9 of 9 ALL PROOFS CHECK, 59 s (2026-12-06, olimpo; Ex, Witness and
PROOF take 45 to 58 s each, the rest 3 to 6 s).

| level | laws | module |
|---|---|---|
| 0. the categories | `id`, `comp` | `Cat.bend` |
| 1. functors | `F.map`, `G.map`: each keeps arrows | `Functor.bend` |
| 1. G on a text | `lines.app`, `lines.plain`: the same map of every line; a line that is not `import F64` is left as it is | `Functor.bend` |
| 1. G on syntax | `fold.app`, `fold.plain`, `fold.idem`, `fold.out`, `fold.link`: a fold over a file's declarations; lowered declarations have no addition; the command's linker (`Main.imps`) links the same files under the same names for a file's declarations and for their lowering | `Fold.bend` |
| 2. the squares | `sq.F`, `sq.G`: each functor keeps the meaning; so the checker's verdict (`sq.F.verdict`, `sq.G.verdict`) and every def's answer in every lane at every fuel (`sq.F.answer`, `sq.G.answer`) | `Square.bend` |
| 3. the way back | `back.GF`: G(F(p)) is p, on the nose; `back.FG.prog`, `back.FG`: F(G(q)) is q's lowering and means what q means; `FG.not`: it is not always q; `F.inj`, `G.onto`; `out`: a program outside Bendbis's objects is one lowering leaves as it is | `Back.bend`, `Witness.bend` |
| 4. the adjunction | `FG.l`, `FG.r`: F is left adjoint to G; `GF.l`, `GF.r`: and right adjoint; `unit`, `counit`, `unit.inv`, `counit.inv`; `tri.G`, `tri.F`: the triangles, as equalities of objects | `Adj.bend` |
| 5. at one program | `far`, `abs`: `fold.link`'s two hypotheses, computed for one home; `two.fold`: the reader takes the lowered text of `two` to its lowered declarations; `two.link` | `Witness.bend`, `Ex.bend` |

`bash impl/adj/mutants.sh`: five mutants (a law left open; a lowering
that rewrites every line; a linker that names F64's file by the file's
own `as`; a fold that lowers every import; a law that F(G(q)) is q), each
in its own copy of the tree, all at once: 5 of 5 refused, 2 s.

## What the proofs do not say

1. **The model's meaning is for one self-contained file.** `B.core` reads
   one file and gives a book only where it names nothing another file
   defines. A program that uses F64 (`Ex.bend`'s `two`: `F64.from_u32(2)`)
   has no book, and neither has its lowering: the squares at it say None
   is None. A program that imports F64 and uses nothing of it (`kept`)
   has a book, the same before and after. `impl/test/adj/core.bend`
   computes both under upstream bend; the kernel of `--verdict` runs out
   of fuel on the elaborator, so these two facts are not among the laws.
2. **G's square is how `B.core` is defined.** `B.core(p)` is the book of
   `B.lower(p)`'s text, so `sq.G` is `lower_idem` and one line. bendbis
   gives a program with the addition the meaning of its lowering by
   definition, in the model and in the command (`Main.imp.mk` reads
   `import F64` as the import of `lib/F64.bend`). What is not by
   definition is `fold.link` (a fact of the command's linker), `back.GF`,
   `FG.not`, and the fold's laws.
3. **The text's lowering and the fold are tied at one file.** That the
   reader takes `Lower.text(s)` to `Fold.decls(parse(s))` is computed for
   `two` (`two.fold`), not proved for every text. That the elaborator
   reads nothing of an import's declaration is not proved either
   (`Elab.bend` does not name `DImp`).
4. **Bendbis's objects carry a hypothesis.** A program is one when its
   lowering is plain. That every program that reads lowers to a plain one
   would need the reader on a lowered text; it is not proved. `out` says
   what the others are.
5. **No square for an operation.** On bendbis master the counit was a law
   an operation: the native F64 `op` is its definition's `op`. This
   branch has no native F64: it runs as its definition, so there is
   nothing to compare. And F64 here is the type, `lit`, `neg`, `abs`,
   `is_nan`, the six comparisons and `from_u32`: no `add`, `sub`, `mul`,
   `div`, `sqrt`, and no decimal literal (`1.5d` is refused by bendbis
   itself, though `README.md` describes it and its lowering).
6. **The commands.** That upstream's command and bendbis's say the same
   is measured, below, not proved.

## What is measured (`impl/test/adj.sh`)

`nix develop -c bash impl/test/adj.sh`, every file at once: 105 rows agree,
0 differ, 10 s (2026-12-06, olimpo, bend 2.0.40).

- 7 programs with the addition (`impl/test/adj/`: 4 accepted, 3
  refused). For each: upstream refuses the program itself; upstream on
  its lowering says what bendbis says on it (G's square: both refuse, or
  the same answer; a refusal's reason is not compared); bendbis on the
  lowering says what upstream says (F's square there); lowering twice is
  lowering once, byte for byte; and for the 4 accepted, the binary
  bendbis builds prints upstream's answer on one core and on every core.
- The same 7 lowered with `--lib ./F64.bend` into a directory whose
  names are not plain (`d.x/2e`), what `bendbis lib` prints beside them
  as `F64.bend`: upstream on each says what bendbis says on the program,
  and lowering twice is lowering once (`G-lib`, `idem-lib`). `bendbis
  lib` prints `impl/lib/F64.bend`, byte for byte; `--lib ./a.b/F64.bend`
  writes nothing and fails.
- 52 upstream programs (`cases/`, `bench/`, `calc/`, `ana/`, `f32/`):
  lowering leaves each as it is, byte for byte (the unit).
- `core.bend`'s output is `core.want` (limit 1 above).
- Mutants: `ADJ_MUT=neg` (the definition's `neg` flips no bit) 16 rows
  differ; `ADJ_MUT=lt` (`is_lt` compares the other way round) 12 differ.

F's square on upstream programs at large is the judge's: `impl/test/run.sh`
(32 cases agree) and 567 of upstream's tests the build had not seen, run
2026-12-06 at `706112d`, before the sighted commits, and not since: 337
agree; bendbis refuses 205 that upstream accepts, accepts 11 it refuses
and answers 7 differently. So F is not yet the inclusion the model takes
it to be.

## Found on the way

- **An import path upstream refuses and bendbis accepted: now refused,
  on its spelling.** Upstream wants "an import path of plain names
  (each starts with a letter or _, then letters, digits, _ and -)":
  `import /tmp/nix-shell.kVdqh6/x/F64.bend as F64` was refused by
  upstream and taken by bendbis. Upstream's rule (`bend2/bend.ts`,
  `book_load`): the path ends in `.bend` and, after one `./` at its
  head, is `/` or any number of `../` and then plain names; and an
  import has a name after it unless it is `Base`. Bendbis's reader now
  has the same (`Parse.bend`, `imp.ok`; `import F64` is its own), and
  refuses, as upstream does, an import of a file that is not there (it
  stopped with the system's error). 8 cases in `impl/test/cases/`
  (`no_imp_*`, `ok_imp`) and `adj/no_path.bend`; before the change
  bendbis answered `1` on five of the seven refused ones and stopped,
  with the system's error, on the other two. Not the same yet: upstream reads the file's real path
  and refuses one that a link takes to names that are not plain;
  bendbis does not read the real path (a link `lnk` to `d.x`, `import
  ./lnk/a.bend as A`: upstream refuses, bendbis answers).
- **G's output depends on where bendbis is.** `bendbis lower` writes the
  absolute path of `impl/lib/F64.bend`. Where a directory above it has a
  dot in its name, or one that starts with a digit (the nix store, a
  temporary directory under `nix develop`), upstream refuses the lowered
  file for the reason above, and now bendbis does too. `adj.sh` keeps
  its files under `/tmp/adjXXXXXX` for that. It is a change of what G
  is, so of `lower_same`, `lower_idem` and `lower_plain` (`LAWS.bend`),
  and the user's to choose. **Chosen 2026-12-06: the first, and done**
  (`Main.bend`: `lower.at`, `lib`, `cmd4`): `bendbis lower FILE.bend
  --lib PATH` writes `import PATH as F64`, and refuses a PATH upstream
  would not read as an import (the reader's own rule, `Parse.imp.ok`);
  `bendbis lib` prints `F64.bend`; without `--lib` the command is as it
  was. `LAWS.bend` and the model's `B.lower` are not changed: the model
  still writes `./impl/lib/F64.bend`, one value of the path, and nothing
  proved says the three laws at another. The ways seen:
  1. `lower` takes the import's spelling from who calls it (a flag,
     `--lib PATH`; as now without it), and `bendbis lib` prints
     `F64.bend` to put beside the lowered file. G becomes a function of
     the file and a path; the three laws keep their shape.
  2. `lower` writes the definitions it needs into the file (their names
     are already `F64.x`) and no import: the lowered file is whole and
     runs anywhere. The laws change: G's text is no longer the file's
     with one line replaced, and lowering twice must not add them twice.
  3. A path relative to the file lowered. It helps only where no name
     that is not plain lies between the two (not the nix store).

## Not done

- F64's arithmetic and literals, and with them a square for each
  operation against a specification (bendbis master has `lib/SPEC.bend`).
- A meaning that links files, so that the squares say something at a
  program that uses F64.
- The cache cata drew from compositionality (a file's check kept under
  the digest of the file and its imports).
