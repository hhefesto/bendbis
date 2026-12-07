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
| `Kernel.bend` | the kernel: upstream's, on the calculus's own terms; small and slow; what `sound` is proved of, and what `--verdict` asks |
| `Term.bend` | affine on every path; a def's calls of itself shrink |
| `Compile.bend`, `rt/runtime.c` | a checked book → C; the runtime emitted with it |
| `Gpu.bend`, `rt/gpu_head.cu`, `rt/gpu_tail.cu` | the GPU lane: which defs, their device code, their expansion; the CUDA side |
| `Lower.bend`, `lib/F64.bend` | lowering (the import line); F64 in plain Bend (a part) |
| `lib/Base.bend` | Bend 2's Base, the part that is in, as `bend base` prints it |
| `Show.bend`, `Dump.bend`, `Main.bend` | answers in Bend's notation; the command |
| `proof/*.bend`, `../PROOF.bend` | the proofs |
| `build.sh`, `lim.sh` | build; the memory cap and time limit every bendbis process runs under |
| `test/gate.sh`, `test/run.sh`, `test/measure.sh` | the proof gate; cases against upstream; timings |
| `test/verdict.sh` | the kernel against the rules, on programs |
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
  live parameters and its answer are the number lane's values (`U32`,
  `Nat`, `F32`, a datatype with no live field, a record of those, an
  `Array<F32>` or `Array<U32>`, a pair of two of these) and its body is
  variables, such values, lets, matches on those, calls of fit defs on
  all their arguments, and parallel lets; the array operations it may
  use are get, set, swap, size, fork and join (no array is made on the
  device). For a `f!(x)` whose `f` is fit with every def it may call,
  three things are emitted: the device's code (`OUT.gpu.cu`: each def a
  function of numbers and structs, statements only, a call of itself as
  a loop, a parallel let's calls one after the other on the lane's
  stack); the expansion, on the host (`x<k>`, typed as the device's: a
  parallel let's calls expanded in turn until `--gpu-lanes` are side by
  side, 16384 by default: those are tasks, and so is any call met of a
  def that loops and does not fork, or that reads or writes a cell);
  and the tables. A task's arguments and its answer cross as words, a
  number a word, a record and a pair field by field (`wput`, `wget`).
  At run time a round's tasks are run by one CUDA kernel, one task a
  lane; a task with no answer yet sets a flag that stops the expansion,
  which starts again with the answers so far (kept by def and
  arguments' words), until none is missing. **Arrays**: when a `!`
  starts, each array it is given is copied to the device, once, and
  copied back when the `!` ends; meanwhile the expansion has no cell,
  only a token for each handle (the array's place, its depth, a
  version). A task that answers an array answers it one version on and
  a join one version past both, so two tasks one after the other on an
  array never have the same words. With no nvcc the device's file
  builds for the CPU and the binary has no device in it; with no device
  at run time, or with `--gpu off`, the `!` runs on the CPU pool.
  `--gpu sim` runs the device's code on one core here, on the host's
  own cells; `--gpu-stats` says what happened.

## The laws

`bend PROOF.bend --verdict` says **ALL PROOFS CHECK**: every one of the 32
laws of `LAWS.bend` has its proof (`test/gate.sh` copies `LAWS.bend`
keeping only the laws `PROOF.bend` fills, unchanged: now all of them, so
the copy is the file). Each `proof/X.bend` also passes `--verdict` alone:
`proof/check.sh` runs the 45 of them at once, then the gate (about 20 s
on 16 cores).

Proved (32): `beta split hit miss unfold cast` (one `Par` step, with
`Par.refl`), `joins`, `dependent`, `one_universe`, `equal`, `preserved`,
`empty`, `data`, `run`, `fuel`, `par_answers`, `par_sound`, `fork`,
`lanes.one`, `lanes.more`, `lanes.span`, `sound`, `progress`, `affine`,
`erased`, `one many gpu`, `read_show lower_same lower_idem lower_plain`.
`erased` is proved of `Spec.bend` as the human mended it on 2026-12-07
(its section below): as the law stood before, it was false.

### `joins` (confluence), proved 2026-12-06

The first of upstream's eight theorems (its `confluent`) proved here, of
`Spec.bend`'s own `Par` and `Pars`, by upstream's route (Takahashi's
complete development), written out without tactics:

| module | what it proves |
|---|---|
| `Nat`, `Tm` | sums; a term's form and parts, equal parts make equal wholes |
| `Shift` | where a shift sends a variable; two shifts by one commute (`s1`) |
| `Sub` | a shift then a substitution is the substitution then the shift (`ss`); the composition of two substitutions as one (`comp`), and `sub(t, comp(s1, s2))` is `sub(sub(t, s1), s2)` (`cc`) |
| `Inst` | a substitution and a shift go inside an instantiation (`inst.sub`, `shift.inst`); a shift is a substitution (`rs`); a closed term is fixed by every substitution and shift (`closed.sub`, `closed.shift`) |
| `Inv` | what a step from a lambda, a match, a pair, a label or `{==}` can be (`inv`) |
| `Qmin` | a step on each side of a meet is a step of the meet (`qmin.par`) |
| `Closed` | closedness as a check: `cl(t, d)` is true exactly where `shift(t, d, 1n)` is `t` (`yes`, `no`) |
| `ParSub` | a step stays a step under a shift (`ps`), a substitution (`psub`) and an instantiation (`inst`) |
| `Dev` | the complete development `dev`, and the triangle: `Par<bk, t, u>` gives `Par<bk, u, dev(bk, t)>` (`tri`) |
| `Joins` | a step and a path close (`strip`); two paths close (`joins`) |

About 2,300 lines of Bend in these eleven modules, against about 210 of
Lean with tactics in upstream's two parts for the same (its S1 and S2).
Three scripts write the repetitive cases and prove nothing:
`hom.sh` and `forms.sh` print the one-case-a-form inductions, pasted into
the modules; `par.sh` prints `ParSub.bend` and `dev.sh` prints `Dev.bend`
whole (`check.sh` holds the two files to what the scripts print).
`proof/mutants.sh`: six definitions made wrong, one at a time (the
development keeps a lambda's quantity; it unfolds a def that is not
closed; the closed check passes every variable; the composition counts
one too many; a shift enters an instantiation at the wrong depth; a
substitution under a binder is not lifted): all six refused.

What it took that upstream's proof does not:

- `Spec.bend` has a substitution as a list and an offset, not a
  function, so two substitutions are equal only as data: `comp` is a
  third list, and "composition goes under a binder" (`comp.up`) is an
  equation between lists.
- upstream's `dev` asks "is this def's body closed?" classically; here
  it is the check `cl`, proved to say so both ways.
- a function that matches with a catch-all case does not compute on a
  term whose form is not known, so `q.of`, and `dev` on an application
  and on a rewrite, are met through views (`Qmin.QV`, `Dev.ApV`,
  `Dev.RwV`) that name every form once.
- a def may call itself only with the arguments before the shrinking one
  passed as they are, so the terms a path runs between stay erased in
  `strip` and `joins`, and what is needed of them comes after the path,
  with an equation.

What it does **not** say: nothing about typing. `joins` is about
`Spec.bend`'s reduction alone, for any book, typed or not, and nothing
here ties the command's checker to `Spec.bend`.

### `equal`, proved 2026-12-06

`{==}` has the type `{a == b : T}` only where `a` and `b` convert
(inside upstream's `adequate`; its `rfl_conv`). Two modules on top of
`joins`:

| module | what it proves |
|---|---|
| `Conv` | conversion is an equivalence (`refl`, `sym`, and `trans` by `joins`); a form with no rule of its own keeps its form along a path (`par.tag`, `pars.tag`), so two such terms of different forms do not convert (`clash`); a path from an equality type ends at one, side by side (`pars.eql`), so equality types that convert have sides that convert (`conv.eql`) |
| `Equal` | what fits an equality type converts with it (`fits.eql`: the three other ways to fit are between kinds, sets of labels and function types, and `clash` rules each out); `{==}` at a type that converts with `{a == b : A}` gives `Conv<bk, a, b>` (`rfl.conv`, by induction on the typing: `Typed.rfl` holds the conversion, `Typed.conv` goes through `fits.eql`, and the other eighteen rules are not about `{==}`) |

It holds for any book, well typed or not: the law asks no `WellTyped`,
and the proof needs none.

### `preserved` (subject reduction), proved 2026-12-07

The second of upstream's eight theorems (its `sr`) proved here: in a well
typed book, a step from a typed term, anywhere in it, ends at a term of
the same type. Of `Spec.bend`'s own `Typed`, `Fits` and `Par`, by
upstream's route (induction on the typing, the redex inverted by
generation), on top of `joins` and `equal`:

| module | what it proves |
|---|---|
| `Subs` | a shift by k and then by one is a shift by k + 1 (`sa`); the substitution of nothing changes nothing (`sid`); the motive of a pair match goes under a substitution (`tup.sub`) and, at a pair, is the motive of the match at its two fields (`split.inst`) |
| `TSub` | a step, a path, a conversion and a fit survive a substitution (`par.sub`, `conv.sub`, `fits.sub`); typing survives a renaming (`ren`), so weakening (`wk`); typing survives a substitution (`sub`, upstream's `typed_sub`), so an instantiation (`inst`), a change of a context's first type for one that converts (`ctx`), and a closed term's move under any context (`closed`) |
| `Fit` | what U fits T says where T converts with a type whose form stays (`fits.at`, the first half of upstream's `fits_at`; `At` is fitting part by part, transitive by `at.trans`); so what fits a function type is one at the same quantity, domains fitting one way and codomains the other (`fits.all`), and what fits a pair type converts with it (`fits.sig`); function types and pair types that convert do so part by part (`conv.all`, `conv.sig`); sets of labels that convert are one set (`conv.enu`); a label of a set is a label of any set it is within (`mem.in`), and of the set without another label (`mem.del`) |
| `Gen` | generation: what the typing of a lambda, a pair, a pair match, a label match and a label says (`lam`, `tup`, `prj`, `mat`, `lab`) |
| `Preserved` | a def of a well typed book has a typed body (`lookup`); the meet of two typed quantities is typed (`qmin.typed`); a label typed at a set of labels is one of them (`lab.in`); a lemma for each step that computes (`c.delta`, `c.beta`, `c.split`, `c.hit`, `c.miss`, `c.cast`) and for each step inside that changes a type (`c.ann`, `c.ap`, `c.tup`, `c.eql`, `c.rwt`); and the induction (`sr`) |

About 2,900 lines of Bend in these five modules (and three cases more in
`Inv`), against about 180 of Lean with tactics in upstream's parts for
the same. Three more scripts write the repetitive cases and prove
nothing: `tsub.sh` prints `TSub.bend` (the twenty rules of `Typed` are
gone through twice the same way, for renamings and for substitutions),
`gen.sh` prints `Gen.bend` (five inductions whose eighteen cases of
other forms say the same thing), and `sr.sh` prints `Preserved.bend`
(the induction has a case for each of Typed's nineteen rules of a form
and each of Par's twenty-eight: 532, of which 504 are a step from
another form than the typed term's). `check.sh` holds the three files to
what the scripts print.

`proof/mutants.sh` has seven mutants more (fourteen in all, all
refused): weakening that does not move the variables up; an
instantiation that moves the ones past its own; a binder's type not
substituted under the binder; a set of labels fitting a smaller one;
function types fitting with their domains the same way round as their
codomains; a lambda's body typed without its variable; beta using the
argument at the lambda's domain without the fit. `proof/specmut.sh` is
new: six mutants of `Spec.bend` itself (conversion sees a `+` lambda as
a `-` one; a set of labels fits a smaller one; a pair match hands over
its fields in the other order; a label match on its own label takes the
other case; beta drops the argument; a variable's type is moved up one
too few), each of which the proofs refuse: they are proofs of this
`Spec.bend` and of no other.

What it took that upstream's proof does not:

- upstream says "the substitution is well typed" as a function of the
  variable. A Bend function is called once, and the induction needs it
  at every premise of a rule, so here it is data: how the substitution
  was made (`RenOk`: one up, or under a binder; `SubOk`: an
  instantiation, a change of the first type, nothing into the empty
  context, or under a binder), from which a variable's typing is
  computed. The contexts a binder adds to are fields the data keeps
  erased.
- a def may not call another that calls it back, and a match is on a
  parameter, so the induction reads the step itself (a match on the
  typing, and inside each rule a match on the step), and each case's
  work is a lemma that is handed what the induction gives.
- `Spec.bend`'s kinds fit by the checker's own rule (`Qge`), not by a
  claim about every substitution, so "fitting part by part" keeps a fit
  between two kinds as it is.

It holds for one step of `Par`, which may be any number of redexes at
once, anywhere in the term, under binders too. It asks the book to be
well typed (`S.WellTyped`) only for a def's unfolding. What it does not
say: nothing about the checker (that a book the checker accepts is
`S.WellTyped` is `sound`, below), and nothing about a run
(that `S.step` takes only `Par`'s steps is `run`, below).

### `run`, proved 2026-12-07

A lemma of upstream's (`eval_pars`, with `walk_pars'`), a law here: one
step of the evaluator `S.step`, on one lane or on many, is a path of the
calculus (`S.Pars`). With `preserved` it says a run keeps the type, and
with `joins` that two runs of one term meet.

| module | what it proves |
|---|---|
| `Walk` | a step in the hole of a term is a step of the term, and so is a path (`par.plug`, `pars.plug`; `Ctx` is the eight places a run steps into and the head of a spine); the values a case tree's lambdas took are one substitution (`env.inst`); the walk of a tree `t` on arguments `xs` under values `vs`, where it leaves at a leaf, is a path from `t` under `vs` on `xs` to the leaf (`wp`: a lambda takes its argument by beta, a pair match by split, a label match by hit or miss, and a node on a variable of the tree takes no step); a term is its head on its arguments (`head.spine`); a def of a well typed book has a closed body (`closed.at`); so a call that leaves its def's tree computes to the leaf, by delta in its head and then the walk (`call`) |
| `Run` | a value on its argument (`fire`), and each form that steps (`ap`, `let`, `tup`, `rwt`, `min`, `meet`), given the paths of the parts; and the induction on the term (`step`), which is the law (`run`) |

About 900 lines of Bend, against about 40 of Lean upstream. Most are
cases that say nothing: a Bend match does not learn from a catch-all
case which form it is not, so where `Spec.bend` says `case u:` the proof
names every form (69 of the walk's 77 cases, 50 of `fire`'s 55). No script
prints these two modules.

What a step's outcome says is a type computed from the outcome (`SP`:
a path where it is `Some{u}`, nothing where it is `None{}`; `WP` the
same for a walk), so the induction never carries the equation
`S.step(t, p, bk) == Some{u}`: the law rewrites by it once, at the end.

`proof/mutants.sh` has three mutants more (seventeen, all refused): a
step into an argument taken for one into its function; a leaf said to
compute to the call; the tree's values as a substitution in the other
order. `proof/specmut.sh` has eight more (fourteen, all refused), the
evaluator made wrong: an annotation steps to its type; the walk forgets
a lambda's value, takes the other case on a label, or leaves without the
arguments left; a pair match, run, swaps the two fields; a pair on many
lanes swaps them; a let drops its value; a meet is its first quantity.

It asks the book to be well typed only for a def's body to be closed
(the delta rule's condition). What it does not say: nothing about the
compiled lanes (they are not `S.step`; see `one`, `many`, `gpu` below),
and not that a typed term steps at all (`progress`, open).

### `empty`, proved 2026-12-07

The third of upstream's eight theorems proved here: in a well typed
book, no value has the type with no label. By upstream's route (its
`value_fits`, `value_form`, `canon_enu`), in `proof/Canon.bend` (400
lines; upstream's part is about 25 of Lean):

- `gen`: the typing of a term of a form with a typing rule of its own (a
  type, a lambda, a match, a pair, a label, `{==}`) ends with that rule
  and then any number of `Typed.conv`, so its type is fitted by a type of
  the rule's form (`vt` says which: a kind, a function type, a pair type,
  a set of labels, an equality).
- `vfit`: so of a closed value. A value that is a call needing more
  arguments is no such form: `Walk.bend` now says where such a walk
  stopped (`Took`: the call computes to a node of the def's case tree, a
  term that takes an argument), the node has the call's type by
  `preserved` along the path (`pars.sr`), and a node is a lambda or a
  match (`vnode`).
- `vform`: where the value's type converts with a type X of a form that
  stays, the fitting type has X's form (`Fit.fits.at`, `at.tag`,
  `conv.tag`), so the value's form is the one X asks for.
- `empty`: at a set of labels the value is a label (every other form
  asks for another number), and a label typed at a set of labels is one
  of them (`Preserved.lab.in`): of the set with none, it is none.

It is a law about `S.value`, which is `S.val` as `Spec.bend` writes it:
a term of the calculus, closed, in a book that is `S.WellTyped`. Mutants:
two more in `proof/mutants.sh` (nineteen, all refused: a label's type
said to have a function type's form; a walk that needs more arguments
said to stop at any term) and two more in `proof/specmut.sh` (sixteen,
all refused: every other form a value; a call that left its tree said to
need more arguments).

### `data`, proved 2026-12-07

A lemma of upstream's (`canon_data`), a law here: in a well typed book,
a value of a type of kind Data is data, so it holds no function and no
call. In `proof/Kinds.bend` and `proof/Data.bend` (590 lines; upstream's
part is about 40 of Lean), on `Canon.vfit`:

- **Only Data fits Data** (`Kinds.fits.data`): what fits a type that
  converts with Data converts with Data. Upstream has it of its rule for
  kinds, a claim about every substitution (`fits2`). Here a kind fits a
  kind by `S.Qge`, the checker's own rule, so it is an induction on `Qge`
  (`top`: what is at least a quantity that converts with 2n converts
  with 2n), and its two rules for a meet on the right need that a meet
  computes to 2n only where both its sides do (`min.two`, by induction
  on the path: its first step goes into the two sides or is their meet,
  and `qm` says what a meet of two terms is). `Inv.bend` now says what a
  step from a kind and from a meet is.
- **A kind or a function type fits no type of kind Data** (`nokind`):
  what such a type fits converts with a type of its form (`fits.tag`,
  the other half of upstream's `fits_at`, as far as the form); that type
  has kind Data too (`preserved`, along the path), but its own rule gives
  it the kind Type (`kind.gen`), and Type does not fit Data: 1n is not
  2n.
- **The law** (`data`), by induction on the value: a label and `{==}`
  are data; a type, a lambda, a match and a call that needs more
  arguments have a type fitted by a kind or a function type, which
  `nokind` refutes; a pair's type converts with the pair type its rule
  gave it (`sig.fits`), which so has kind Data as far as both compute,
  and the rule of a pair type (`Gen.sig`, new) gives its first field's
  type that kind where the field is plain and Data where it is `+`, and
  its second field's type that kind at the first field (`kb`). So the
  live fields are data, by induction. The induction is handed to the
  lemmas as a function (`IH`), since a def may not call back.

Mutants: two more in `proof/mutants.sh` (twenty-one, all refused: a pair
type counted with the kinds and the function types; the meet of 2n and d
said to be 2n) and two more in `proof/specmut.sh` (eighteen, all
refused: a label said not to be data; a `+` field's type needing the
kind Type only).

What it does not say: that a `+` variable's value is data in a run. That
needs the value to be typed at the binder's type, in a book the checker
accepts (`sound`, below), and `progress` to say the run gets there.

### `sound`, proved 2026-12-07

Upstream's second claim (`Claim.sound`, without its half on live code,
which the law does not ask): a book the checker accepts is well typed.
Not built blind. The rules bendbis runs (`Check.bend`: values, closures,
levels) are its own, and their soundness was not tried. Instead the
checker has a kernel, as upstream's has, and the law is proved of the
kernel:

- **`Kernel.bend`** (730 lines) is upstream's kernel (`bend2/bendtt.lean`:
  `wnf`, `run`, `fire`; `conv`, `qge`, `fits`; `infer`, `check`) on the
  calculus's own terms, substitutions and spines, a def's place for its
  name. A def cannot match on what it computed and both sides of a
  `Bool.and` run, so each of its three defs is a machine: `ev` (weak head
  normal forms), `cv` (conversion, the quantity order, fitting), `tc`
  (the rules), an operation being a first call or the rest of one.
- **`B.check`** now asks three things: the live parts affine, the rules
  accept the book as it stands, and `Kn.book` (every body closed, every
  def's type a type and its body of it, by the kernel). `sound` follows
  from the third alone (`proof/Checked.bend`).

The proof, in four modules (2,900 lines; upstream's part is about 400 of
Lean), each printed by a script beside it because a match in a proof
must name every form of a term:

- `proof/KEq.bend`: the kernel's test that two terms are one text says
  they are equal (`teq.ok`: a term is its parts put together by its
  form, `re`), and the bodies of a book that tests closed are closed.
- `proof/Wnf.bend` (upstream's `wnf_pars`): what an operation of the
  machine answers, the term it is about computes to (`ev.ok`, by
  induction on the steps it may take; the term an operation is about is
  `src`). A def unfolds by `delta`, which asks a closed body: hence the
  closed test. So a term converts with its weak head normal form
  (`wnf.ok`).
- `proof/KConv.bend` (upstream's `parts_conv`, `conv_sound`, `qge_sound`,
  `fits_sound`): where an operation of `cv` answers True, what it claims
  holds (`cv.ok`): two terms convert, a quantity is at least another
  (the Spec's `Qge`, rule for rule), a type fits another. Two weak heads
  whose parts convert, convert (`parts.ok`, with a context for each part
  of each form); a `+` lambda converts with a plain one, as it steps to
  it.
- `proof/Sound.bend` (upstream's `chk` and `book_check`): what an
  operation of `tc` answers holds (`tc.ok`): each rule is one of
  `S.Typed`'s, with a type's weak head normal form for the type. A def
  the kernel accepts is typed in any book whose bodies are closed
  (`def.ty`, `def.tm`), and so a book it accepts is well typed
  (`kernel`).

Where the kernel is not upstream's:

- **Fuel bounds depth, not work** (65,536): every call of itself is on
  one unit less, since a def may call itself only on a smaller part of
  an argument. Upstream hands back the fuel left. (With 4,000,000 the
  kernel answered the same on every file below; but bendbis's own rules
  bring a number in a type to its value, and gave up on that one where
  a proof names the kernel's fuel.)
- **A let** is checked with its variable as any variable of the value's
  type, the type asked not naming it (`leta.ok`, by typing under a
  substitution), and where that fails with the value put for the
  variable (the Spec's own rule). Upstream keeps the value in the
  context. A let whose body matches on its variable and also needs its
  value is refused here.
- **Three rules more**, each derivable in the Spec, that bendbis's
  elaboration needs: a label's type is inferred (the set of it), a
  pair's (the pair type of its fields' types) and a let's; and a tree on
  a term that is no variable is checked at the function type from the
  term's type.
- **A tree on a variable**: the kernel draws the variable out of the
  type asked, and tests that putting it back gives the type (`teq`),
  where upstream proves it does (`pick_inst`).
- **Two calls of one def that is a type** (a datatype, a function type)
  are compared argument by argument first, with no unfolding. A datatype
  here is a def with its constructors inside it, so one that names
  itself would unfold for ever; upstream's keeps them in a def of their
  own, which stays folded. A def that computes is not tried this way
  (found by `tests/stats`: two calls of one def on other arguments, tried
  first and then unfolded, cost twice at every level).
- **No def is opaque**, and a closed `+` value is not brought to normal
  form before it is bound (upstream's `val`: its copies then share the
  work). So a proof by a long computation on `+` values can take the
  kernel far longer than the rules.

Mutants: ten more in `proof/mutants.sh`, the kernel made wrong
(thirty-one, all refused: a lambda that fires drops its argument; two
lambdas of two quantities taken for one text; calls compared with no
look at their arguments' quantities; a meet on the left at least h where
one side is; a set of labels fitting a smaller one; a lambda checked at
a function type of any liveness; a label match's other cases checked at
the whole set; `{==}` checked at any equation; every body taken for
closed; a `+` let's value of any type), and four more in
`proof/specmut.sh`, the typing rules made wrong (twenty-two, all
refused; three of them by typing under a substitution, `TSub.bend`,
before `Sound.bend` is reached).

**The command**: `bendbis FILE --verdict` runs the rules and, where they
accept, asks the kernel: every body of the book closed, and each def not
taken on trust (below: the machine's operations and `@unsafe` defs)
through the kernel's rules. So where it says ALL PROOFS CHECK, each of
those defs is typed in the book (`def.ty`, `def.tm`). Measured
(`test/verdict.sh`, each file under 60 s, 12 at once on olimpo):

- Upstream's tests at the pinned commit (24 directories, 1,866 files):
  the rules refuse 1,125. Of the other 741 the kernel accepts 738 and
  refuses none (half of them in 0.34 s or less, rules and kernel
  together; 95 in 100 under 0.42 s). On 2 it runs out of time
  (`base/u32_native_model`, a model of U32's arithmetic proved by
  computation, where the rules take 2 s; and
  `check/conversion_shared_cells_three_way`, where they take 20); on 1
  (`check/conversion_shared_cells_le`) the rules run out too. (One of
  the 738, `compile/string_match_sparse`, took the rules alone more than
  the 60 s that time, and 49 s with the kernel after.)
- `test/cases`: the 24 files the rules accept, the kernel accepts.
- bendbis's own proofs, `impl/proof/*.bend` with all they import, each
  named from the root (`bendbis impl/proof/X.bend --verdict`): the rules
  and then the kernel accept all 33 there were then (and the three of
  `progress` since), the proof of the kernel's own soundness among them
  (`Sound.bend`, 15 s, of which the rules take 11; upstream takes
  1.6 s), and `impl/Kernel.bend` itself (0.7 s).
  (Named from inside `impl/proof/`, five are refused by the rules: the
  command takes `../proof/Tm.bend` and `Tm.bend` for two files. A slip
  of its loader, not mended.)

What it does not say:

- **Nothing of the rules the command runs by default** (`Check.bend`):
  without `--verdict` nothing proved stands behind ALL PROOFS CHECK.
- **`B.check` accepts few real books.** It asks `S.affine` of every body
  (which refuses most real programs: see below) and trusts nothing, and
  every program has Base's 47 machine operations in its book, which no
  rule types. The theorem that reaches a real program is the one of a
  def (`def.ty`, `def.tm`), in a book whose bodies are closed: the defs
  on trust are then assumptions.
- **Only typing.** Upstream's `sound` also says the live code is affine
  and its calls shrink; the law here does not, `affine` is a law of its
  own, and that calls shrink is not a law (`Term.bend` tests it,
  unproved). So no law yet says a checked def halts, or that no def has
  the type with no label.
- **The binary is upstream's work**: `Kernel.bend` runs compiled by the
  pinned Bend, which is not proved; and the book it is given is what the
  reader and the elaboration made of the text, which no law covers
  beyond the notation laws.

### `progress`, proved 2026-12-07

Upstream's `progress`: in a book the checker accepts, a closed typed
term is a value or it steps (on one lane; the Spec's `step` and
`value`). The book is well typed (`sound`) and its bodies are affine
(the checker's first test), and of such a book it is a theorem of the
calculus. Not built blind. In three modules (1,550 lines; upstream's
part is about 130 of Lean):

- `proof/Gen2.bend`: generation for three forms more (an application, a
  def's name, the match on no label); no variable is typed where none is
  in scope (`novar`); and a typed term on arguments has its first
  argument typed at the domain of a function type its function has
  (`sarg`, upstream's `spine_arg`).
- `proof/Fire.bend` (upstream's `fire_ok`): what a closed typed function
  asks of its argument. A lambda's argument runs as the lambda's
  variable does, and is data where the lambda is `+` (`data`); a pair
  match's runs, and is a pair where it is a value (the form of a value's
  type, `Canon.vform`); a label match's runs, and is a label; the match
  on no label has no argument that is a value (`empty`).
- `proof/Progress.bend`:
  - **The walk is not stuck** (`walk.go`, upstream's `walk_go`): the walk
    of an affine case tree on arguments, under the terms its lambdas
    took, where the term the tree stands for is typed, the arguments'
    live ones are values, and each term taken is a value or its variable
    does not run in the tree (`eok`: the Spec's `uses`). By induction on
    the tree. A node meets its argument as its typing says (`Fire`), and
    the typing goes along the walk by `preserved`, a step at a time
    (`beta`, `split`, `hit`, `miss`, in the head of the spine). A node on
    a variable hands the variable's term on: where that runs the term is
    a value, for else the variable would not run in the tree, and it
    does, once, right there; and a variable no lambda bound is no typed
    term (`novar`).
  - **A call is a value or it steps** (`call.ok`, upstream's `call_ok`):
    a typed def's name on arguments whose live ones are values names a
    def, unfolds by `delta`, and walks its body's tree.
  - **The law** (`prog`), by induction on the typing: an annotation, a
    let, a meet and a rewrite step or their part does (a `+` let's value
    is data; two quantities meet; a rewrite's proof that is a value is
    `{==}`); a pair is a value where its live fields are; an application
    steps where its function or its live argument does, and else the
    function, a value at a function type, is a lambda or a match, which
    fires, or a call, which with one more argument is a call again.

Mutants: three more in `proof/mutants.sh` (thirty-four, all refused: a
stuck walk counted as not stuck; a term a lambda took allowed to be no
value though its variable runs; every body taken for affine) and three
more in `proof/specmut.sh` (twenty-five, all refused: a call's walk
letting a lambda take data only; the match on no label no value; a pair
match firing where the pair's quantity runs, not its own).

What it does not say:

- **Of the Spec's evaluator, not the compiled lanes**: `S.step` on one
  lane (`p` false). That the binary takes those steps is not a law
  (`one`, `many`, `gpu` hold by definition).
- **Of a book `B.check` accepts**, so of few real books, as `sound`: the
  theorem with a use is `Progress.progress`, of any well typed book whose
  bodies are affine by the Spec's `affine`, which this build's reading
  of a match does not meet on most programs.
- **Not that the steps end**: upstream's `halts` is not a law here.

### `par_answers`, `par_sound`, `fork`, `lanes.one`, `lanes.more`, proved 2026-12-07

The five laws of section 3 that were open: what one lane answers every
lane answers, and back; a pair's work and span; a finished run's time on
one lane; a lane more. Upstream claims none of them. Not built blind. In
four modules (1,568 lines, 1,009 of them printed by two scripts):

- `proof/Frame.bend` (by `frame.sh`): a *frame* is a term with one place
  left open where the evaluator steps while what is there is no value:
  the function of a call, its live argument once the function is a value,
  a live let's value, a live pair's first field (on one lane only), its
  second once the first is a value or dead, a rewrite's proof, the two
  sides of a meet. With no value in its place a frame is no value
  (`fr.nv`), its step is its part's step (`fr.step`: a rewrite's proof
  that is no value is not `{==}`; two quantities meet only where both are
  labels), and so its next term is the frame on its part's next
  (`fr.next`). Then, on one lane: a run of the part to `w` in `k` steps
  and of the frame on `w` in `j` is a run of the frame on the part in
  `k + j` (`comp`), and every run of a frame on a part is such a pair of
  runs, `n = k + j` (`dec`).
- `proof/Lanes.bend` (by `lanes.sh`): a round is a step, but in a live
  pair whose first field is no value, where both fields step (`tup.pn`).
  By induction on the term: where one lane answers `t` in `1 + m` steps
  it answers `t`'s next term by a round in `m` (`par.one`: in a frame the
  run comes apart, the part's run is a step shorter by induction, and it
  goes together again; in the pair the second field's run is no longer,
  `weak`); and where it answers the next term by a round it answers `t`
  (`back`). Each law is then an induction on the rounds.
- `proof/Cost.bend`: a term that does not move, a value or a stuck one,
  stays as it is and takes no step again (`stay`). On every lane a pair
  of quantity 1 moves where a field moves, to the pair of its fields'
  next terms (`fork.mv`, `fork.nx`), so its steps are the longer count
  (`fork.span`: `fork`'s second half needs neither hypothesis). On one
  lane it is a frame on its first field and then on its second, and a
  frame's run takes its part's steps and then its own (`took.fr`,
  `fork.work`). `lanes.one`: a run that answers within `n` steps answers
  in its work exactly (`exact`), every lane then answers in as many
  rounds (`par_answers`), and a run that answers in `k` takes no more
  than `k` (`bound`): so the span is at most the work, and
  `span + (work - span) / 1` is the work (`sub.add`, `div.one` over
  Base's `Nat.sub` and `Nat.divmod.go`).
- `proof/Div.bend`: `lanes.more` is that Base's division gives no more by
  a divisor one larger (`div.mono`). `Nat.divmod.go` counts: `m` steps
  are left to the quotient's next turn and `r` were taken since the last;
  said with the turn's length kept apart that is `dv` (`dv.eq`). Of two
  such counts on one number, the second with the longer turn, one of two
  things holds at every step (`Inv`): the quotients are the same and the
  second has as far to go, or the second's quotient is behind (`mono`).

`proof/Val.bend` (by `val.sh`), which these stand on: a value does not
step, on one lane or on every lane (`val.stop`), and a function on an
argument is a value only where the function is (`val.fn`), by the walk of
a case tree: one that needs more arguments needed more before its last
(`need.cut`). Of any term of any book: no typing is asked, here or in the
five laws.

Mutants: three more in `proof/mutants.sh` (thirty-seven, all refused: a
live pair's first field taken for a frame on every lane too; a call's
argument taken for a frame whatever its function is; two counts with the
same quotient not asked to have the second as far to go) and five more in
`proof/specmut.sh` (thirty, all refused: on every lane a pair steps its
first field only when its second steps too; a pair whose fields are both
stuck forgets its first; a pair whose first field is stuck holds its
second; the time on `1 + k` lanes shares the rest of the work among `k`;
the rest is multiplied by the lanes, not shared).

What they do not say:

- **Of the Spec's evaluator and its counts** (`S.step`, `S.eval`,
  `S.took`, `S.time`), not of the compiled lanes: that the binary's
  cores and the GPU take those rounds is measured, not proved (below).
- **`par_sound` gives a number of steps, not a bound**: the proof's count
  is the sum of the parts' counts; it is not said to be the least.
- **`fork` is of a pair of quantity 1**, as the law is; `lanes.one` asks
  the run to finish within `n`, as the law does.

### `erased`: false as it stood, mended in `Spec.bend`, proved (2026-12-07)

**As it stood, false.** `S.erase` forgot every dead argument, and two
books the checker accepts refuted the law (the refutation, which
`bend --verdict` accepted, is `proof/Erased.bend` at commit `62cb577`):

- `k = x => (-y => z => z)(-x)`, `main = k(.5, .5)`: in 2 steps `main`
  answered `.5`; in the erased book it had no answer yet (it had one in 4).
- `main = k(.5)`: from 1 step on `main` is the call `k(.5)`, a value
  that waits for an argument; in the erased book, from 3 steps on, it was
  the function `z => z`: the two never answered the same again.

Why: a def's leading lambdas and matches are its case tree, and the tree
goes on through a function met with a variable (`S.walk`, its case
`Ap{q, f, Var{v}}`): in `k` it is three lambdas deep. Erased, the body
became `(-y => z => z)(-{==})`, the tree stopped at the first lambda, and
the rest was a leaf that takes two steps more.

**The mend, the human's** (asked how `erased` should be mended, the
answer was: "Change S.erase in Spec.bend to keep a dead argument that is
a variable, then I prove the law"). `Spec.bend`, in `erase`:

    case Ap{+q, f, +x}:
      Ap{q, erase(f), erase.arg(q.live(q), erase(x), erase.dead(x))}

with `erase.dead` a variable as it is and anything else `{==}`. Nothing
else of `Spec.bend` changed, and no law's text in `LAWS.bend`; a dead
field of a pair and a dead value of a let are still forgotten whole. The
sentence above the law in `LAWS.bend` and its row in `README.md` said
"forget every one"; asked, the human said to reword them (2026-12-07),
and they now say "but for a dead argument that is a variable". They are
comments: the law, and what is proved, are as they were.

**Proved**, of every book the checker accepts (`L.erased`, by
`proof/Checked.bend: erased`), in four modules, each printed by a script
of its name (`check.sh` holds them to it) and passing `--verdict`:

| module | what it proves |
|---|---|
| `Uses` | the live uses of a variable under a shift (`gone`, `same`) and under a substitution (`us`); `quiet`: the variables a list of flags is about each have their flag or no live use in a term, and so in each of its parts (`q.ap.l` and fourteen more) |
| `Keep` | a step keeps a term closed and affine (`next.k`), in any book whose bodies are: closed and affine go through a substitution (`cl.sub`, `af.sub`), the walk of a case tree (`wk`), a function on its argument (`fire.k`) and a step (`step.k`). No typing is asked, so it holds of the erased book too |
| `Ers` | erasing twice is erasing once (`idem`); erasure goes through a shift (`es`) and leaves a term as closed, its variables as used, the term as affine and as much data as it was (`cl.e`, `ue`, `ae`, `de`); and through a substitution (`subl`): a term and its erasure, their variables given values that agree where the variable runs, agree once their dead parts are forgotten |
| `Erased` | the walk of a tree's erasure goes as the tree's (`wsim`); a term is a value where its erasure is (`vl`); a function fires alike (`fire.e`); a term and its erasure step to terms that agree, erased, or neither steps (`st`); so they answer the same within `n` steps (`run`), and a def does (`erased`) |

How it goes. A term and its erasure run side by side, the erasure in the
erased book. What stands for a value or an argument in the erasure is the
value's erasure, or nothing (`{==}`) where it was a dead argument: each
carries a flag saying which. With no flag the variable must not run
(`quiet`: that is what affine gives, for a `-` binder allows no live use)
and the value must be no variable (that is what closed gives): then what
it is does not matter, for erasure forgets it wherever it lands, and the
tree's walk meets a variable in the erasure exactly where it does in the
term. After a step the erased book's term is the erasure of no term, so
the run is taken up from that term's own erasure: the law again, of the
erased book (which is its own erasure), a step shorter (`run`).

About 4,400 lines of Bend in the four modules (262 defs), printed by
about 2,900 lines of script; `check.sh`: 45 of 45 modules, the eighteen
scripts print their modules, the gate says ALL PROOFS CHECK (32 laws of
32). bendbis's own command says ALL PROOFS CHECK of the four too, with
`--check-only` and with `--verdict` (`Erased` 3 s, `Checked` 27 s).

Made wrong, the proofs refuse: `specmut.sh` has four mutants of
`Spec.bend` more (34, all refused): erasure forgets a dead argument that
is a variable too (the law as it stood); erasure forgets a pair's first
field live or dead; a `-` binder allows its variable to run; a lambda
takes an argument whatever runs of the two. `mutants.sh` has four of the
proof's own definitions more (41, all refused): an argument that stands
as nothing may be live; a variable is quiet whether it runs or not; a
good term need not be affine; under a binder the values are not shifted.

Tested too (`test/erased.sh`, not a proof): the two books above answer
as their erasures at every number of steps the script prints (six each);
and of the books made from 2,000,000 numbers (`test/ErasedRun.bend`:
three defs each, any form of term, no typing asked), the 460,874 that
are closed and affine answer as their erasures within every number of
steps up to 12 (30 of them only until a def grew past 4,000 nodes: a
dead part may be copied at every step, and the first form of this test,
which followed every book to the end, took 16.7 GB for one of them; it
runs under `lim.sh`'s cap now, in 29 s). On 16,000,000 numbers
(5,932,173 such books) erasure as it stood made 5 books differ, and the
mended one none; the five are found again by the test as it is now.

What it does not say: nothing of types (the erased book's defs have the
type `{==}`, and it is not well typed); and `B.check`, the hypothesis,
is the checker the command does not call (see `affine`, below).

### What the proofs do not say, and what is open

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
  affine check, and with `--verdict` the kernel. To make `B.check`
  usable the elaboration must pass those variables through the match
  instead; not done.
- `sound` is of the kernel, which the command runs only with
  `--verdict`; see its section.
- `lower_*`: `lower` only replaces the `import F64` line (no literals).

Open: none. False: none (`erased` was, as it stood: above).

## Tested, not proved

- `test/run.sh`: 50 small programs, upstream and bendbis side by side:
  50 agree (24 same answer, 26 both refuse).
- bendbis checks `Spec.bend`, `impl/Bend.bend` with all it imports,
  `impl/Gpu.bend`, and `PROOF.bend` (it says 6 TODOs, as upstream does,
  in 15 s), and each of the 36 modules of `impl/proof/` (ALL PROOFS
  CHECK, as upstream says; `Preserved.bend`, `Canon.bend` and
  `Data.bend` take it 2.2 to 2.4 s each against upstream's 0.8 to 0.9,
  `Sound.bend` 11 s against 1.6).
- **Found and mended 2026-12-06: two slips of the reader, on a type
  with a binder in brackets.** bendbis refused `proof/Conv.bend` and
  `proof/Equal.bend`, which upstream accepts (code 9: its typing
  function reached a state it has no rule for), at a rewrite whose
  motive has `_` under a binder. Two causes, both in `Parse.bend`:
  - `(@x:A -> B)` and `(&x:A -> B)`, in brackets, were read as
    operators at a type, `(.. : T)`, for the binder's colon; so was a
    def's type `{..} & (@x:Nat -> ..)` (code 109). `fm.par` now knows a
    binder (`par.bind`).
  - `A & B` and `A -> B` named their hidden binder `"_"`, which hid a
    motive's own `_` inside `B` (`cx.bind` blanks an older binder of the
    same name). The hidden binder now has the empty name, which no
    program can say.

  `test/cases/ok_rw1` to `ok_rw5` hold the five shapes; `test/run.sh`:
  50 of 50 agree, and `test/calc.sh`: 5 of 5 all the same. On upstream's
  567 tests one file moved, `proof/generic_constructor_dependent_function`,
  from refused to upstream's answer: 340 agree (118 same answer, 222
  both refuse), 168 refused that upstream accepts, the same 14 accepted
  that upstream refuses, 36 other answers, 9 past 20 s. Not found by a
  test: the proof of `equal` used the two shapes.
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
- **The GPU lane, on a GPU**: 26 programs on a rented GTX 1080
  (`test/gpu/REPORT-gtx1080-2.txt`, at `ee08ad7`; the first rental,
  `REPORT-gtx1080.txt`, had 20 programs of numbers only): on each the
  GPU lane answered what one core answered here, what every core and
  one core of the box answered, and what upstream's binary answered
  here and, in its three lanes, on the box; no round failed on the
  device. Among the 26: F32, records, pairs and arrays (`bang`,
  `gemm_cases`, ana's matrix product at 256 to 2048). One of them,
  `calc_add`, had no task on the device.
  Here, with no device: the same programs with `--gpu off` on 1
  and 16 threads and `--gpu sim` at 3, 64, 16384 and 1000000 lanes.
- Native runs of three more programs give upstream's answers on 1 to 16
  threads, with cells taken = freed.

## Known wrong or missing

- **What the GPU lane does not take.** A `!` on a def that makes a node
  or a closure, makes an array (`Array.new`, `Array.clone`), matches a
  U32's bits, or names a pair of pairs runs on the CPU (the build says
  which defs are not fit). So does every `!` of a program where a def
  that forks reads or writes a cell itself: the expansion has no cell.
  Upstream's shares its heap with the device; this one copies a `!`'s
  arrays there and back, whole, each `!`.
- **Two equal tasks on two handles of one fork are run once.** Tasks
  are kept by their words, and an array's word is its token; two calls
  of one def on the same arguments and the same version of an array are
  side by side (neither is before the other), and the lane runs one and
  gives both its answer. Where each would have written (two lanes
  adding to one cell without `Array.atomic`), the other's write is
  missing: an answer the two racing writes could also give, but the
  CPU's lanes would mostly give the other.
- **A `!` is given 16 arrays at most**, each of 32-bit cells; more, or
  an array of wider cells, ends the program with a message.
- **The GPU lane's limits.** One `!` at a time is on the device (one
  started meanwhile runs on the CPU). The expansion is one thread on the
  host. A small tree with cheap leaves is expanded whole on the host and
  gives the device nothing (`pow2!(13n)`). A join that is itself a task
  costs a round a level (`test/gpu/mix`: the GPU loses). A lane's stack
  is 16 KB (`BENDBIS_GPU_STACK`): a deep recursion that is not a loop
  would overrun it; a round the device fails is run again here by the
  device's code (with arrays, the whole call is, on the cells as it
  found them: the device's copies may be part of the way through a
  round) and
  counted, but an overrun that does not fault would not be seen. The card
  takes 0.05 to 0.11 s to start, once a process. The answers of a `!` are kept
  until it ends: memory grows with its distinct tasks.
- **What the device's compiler does to the test programs**: once the
  words are untagged, `tree`'s leaf (`x * a + c`, 4096 times) is folded
  32 steps at a time (read in the PTX nvcc 12.9 writes here), and
  `pow2`'s two equal calls into one. So the device's time on those two
  is not their step count; `collatz` is the one of the three whose lanes
  do all their steps.
- **`bendbis FILE -o OUT` with nvcc**: nvcc builds the device's code
  alone, as `OUT.gpu.fatbin` (`-fatbin -O3 --fmad=false`: the machine's
  code for the card families 61, 75, 86 and 89, so the driver compiles
  nothing at a first run on those, and CUDA's portable code, PTX 52,
  for any other card; the families at once, `--threads 0`), and clang
  the binary alone, with the device's file in it built for the CPU
  (`--gpu sim`) and nothing of CUDA's linked (`-ldl`). At the first `!`
  the lane takes, the binary opens the driver's own library
  (`libcuda.so.1`) and by its calls (`cuInit`, the primary context,
  `cuModuleLoadData`, `cuLaunchKernel`) starts the card and loads that
  file: what upstream's runtime does. From `ee08ad7` until then the
  device's side was nvcc's C++ over CUDA's runtime library, in
  `OUT.gpu.so`. The kernel's name carries a key of the device's source
  (FNV-1a, 32 bits), so a device file left by another build is not
  taken. With no such file, no driver, no card, or a call of the start
  that fails, every `!` runs on the CPU; `--gpu-stats` says why, and
  where there is a card stderr says it once. So OUT is two files where
  there is nvcc (`nix develop .#cuda` has nvcc 12.9). The device file's
  bytes depend on the directory it is built in (nvcc puts a hash of the
  source's path in a name): the same source in the same place gives the
  same bytes. bendbis itself cannot run on a rented box (it is linked
  against this machine's libc), so the bundle carries the binaries and
  device files built here, and the libc they run under.
- **The driver's place taken by a mock** (`test/gpu/mock.sh`,
  `mockcuda.c`): with no card here, the host's side of the lane (the
  start, the device file, the copies to the card and back, the launch,
  every failure) is run against a library that has the driver's calls
  and keeps its rules (the context current on the calling thread, a
  whole fat binary, the kernel named in it, a lane for every task,
  nothing past what was allocated), and runs a launch by the device's
  code built for this machine. 12 programs agree in 34 runs each, and
  four wrong runtimes are refused (`MOCK_MUT`). It showed a fault that
  had been there since the lane took arrays: after a round that failed
  on the device once it had started, the arrays were read back and the
  round run again here, on cells some of its tasks had already
  written. Now the device's copies are dropped and the whole call
  starts again on the host's cells, which no round has touched. What
  the mock cannot show: anything of a card (the device's code there,
  the times).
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
- Out, as the README says: templates (`~`), `Map`, other
  effects, `@unsafe` running, apps. Also not done: a lambda with a block
  body, a parenthesized multi-line match.
- Speed: see `MEASURED.md`. Since `02ed574` and `08eedb7` the CPU
  lanes have the number lane's code (untagged numbers, records as C
  structs, typed fork frames) for the defs that fit it, and are faster
  than upstream's here on 32 rows of 34; on the rented box they win
  half the rows (the long ones), and the GPU lane is under upstream's
  on 20 of 26 since the third rental
  ("What the box said", at the end).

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
  Since 2026-12-06 (the user's choice, not blind) the command also takes
  it from who calls: `bendbis lower FILE.bend --lib PATH`, with `bendbis
  lib` printing `F64.bend` to put there.

## F32 and arrays (2026-12-06, not built blind)

Added after the blind build, by the user's word ("Should I add F32 and
arrays to this bendbis, so ana's own kernels can be the benchmark
instead of stand-ins?" "Yes"), reading upstream's `bend base` and the C
it emits. `README.md` still lists them as out: it is the human's.

- **Base** (`lib/Base.bend`, at the end): `F32`, its operations and
  `Array`, as `bend base` prints them. `Array.new` is written out
  (`[v : T^p]` is not read); `Array.to_list`, `Array.write` and
  `Array.show` are out (templates, effects).
- **A float literal** (`1.5`, `1.0e-3`) is an `F32` of its bits. The
  bits are what Base's `F32.read` answers in the binary upstream builds
  of `Main.bend`, so a literal is upstream's; one with no finite F32 is
  refused, as upstream refuses it. (`Parse.bend`: `flt.ex`. A proof that
  runs the reader on a text with a float literal in it would find
  `F32.read` has no step.)
- **The machine's operations** (`Elab.bend`: `prims`): the 47 laws of
  Base no def fills (`F32.add`, `U32.to_f32`, `Array.atomic.add`, ..).
  Each is a def of the book whose body is, under its parameters, a match
  on nothing (`Efq`): the calculus has no step for it, so where a
  program is only checked a call of one stays as it is, as upstream's
  does. They, and every `@unsafe` def (`Array.fork`, `Array.join`,
  `Array.get_unchecked`), are taken on trust: the command does not ask
  the checker, the affine check or the shrinking check of them
  (`Elab.Out.tr`). `Bend.check`, the law's checker, is as it was and
  trusts nothing: a book with one of them in it is not `sound`'s.
- **Built** (`Compile.bend`, `rt/runtime.c`): an F32 is its 32 bits
  where a U32's are; its operations are C's on `float`, each alone
  (`-ffp-contract=off`), the ones libm has are the double's, rounded,
  and `F32.show` and `F32.read` follow upstream's C. An array is a block
  of 2^d cells behind a counted handle; cells are 32 bits each for U32s
  and F32s. `Array.fork`'s two handles are one block, as upstream's are.
- **The number lane** (`Gpu.bend`) takes F32 (a `float`), `Array<F32>`
  and `Array<U32>` (a handle), pairs of the lane's types (a struct) and
  records with F32 fields; the array operations and `Bool.pick` are C
  macros there. So ana's matrix product (`test/ana/Gemm.bend`, ana's
  file as it is) is C of floats in registers from its `!` down.
- **Tested, not proved** (`test/f32.sh`): six programs, upstream's
  binary against bendbis's, on one thread and on every thread: each
  operation's bits on 12 pairs of numbers, `F32.show`'s text, literals,
  an array filled and summed, and ana's matrix product on ten shapes
  (tiles of 8, of 4, cells; k a multiple of 4 and not; transposed;
  alpha and beta; batches). All the same bytes.
- **Measured** (`test/lanes.sh`, rows `gemmf_*`; olimpo, Ryzen 3700X):
  ana's matrix product, 4 products of 1024 by 1024 by 1024: 0.416 s
  against upstream's 0.636 on one thread (1.53 times), 0.074 against
  0.096 on 16 (1.30); of 512: 1.29 and 1.09 times. That is with the
  binary built for this processor (AVX2). Built for any x86-64, as
  upstream's is (`BENDBIS_PORTABLE=1`), bendbis loses three of the four
  rows by 4 to 13%.

Known wrong or missing here:

- **A NaN's sign.** Where the two C compilers fold different operations
  before the program runs, a NaN can come out with the other sign (seen:
  `0x7FC00000` against upstream's `0xFFC00000` on a program that is NaN
  throughout). Every other bit pattern tested is the same.
- **A def that opens an array itself** (a match on `ALeaf` or `ANode`,
  or one of the two written out) is compiled as for a tree, and an array
  is a block: such a program is wrong when built. Base's own (`Array.get`
  and the rest) are replaced whole. Not refused yet.
- **In the number lane an array's handle is never let go** but by
  `Array.join`: a handle a def drops stays counted, so its block is not
  freed (a leak, no wrong answer). `--cells` shows it.
- **A pair of pairs**, and a pair made where no def's type names it,
  are not the number lane's: the first keeps its def in the general
  code, the second does not build (C has no `mkp` for it).
- **`bendbis FILE`, with no `-o`,** prints `<function>` for a stuck F32
  call where upstream prints the call (`F32.add(1.5, 22.5)`).
- **Upstream says of a checked file that it relies on `@unsafe`**
  ("5 defs rely on unsafe or foreign code"); bendbis says ALL PROOFS
  CHECK there.
- **The GPU lane** takes all of this since 12-06 (the design, above;
  what it does not take, under "Known wrong or missing"). Tested here
  with no device, by the device's code on one core (`--gpu sim`), built
  both as C by clang and as C++ by nvcc 12.9: `test/f32.sh` (ana's
  matrix product on its ten shapes and at 256; `test/f32/bang.bend`:
  the same task twice in a row on one array, a task after a join, tasks
  that answer a pair and a record) gives upstream's bytes at the default
  lanes and at 4, where the forks themselves are tasks. On a GTX 1080
  (12-06, second and third rentals): `bang`, `gemm_cases` and the product at 256,
  512, 1024 and 2048 gave the same answers on the device.

## What the box said, 12-06 (second rental), and what it asks for

`test/gpu/REPORT-gtx1080-2.txt`; its tables were in `MEASURED.md` until
the third rental's took their place. The first two were acted on at
`4c8aefe` and the fourth answered (the next section); not
the others.

- **CUDA's start is twice upstream's.** A bendbis process that sends a
  `!` to the card spends 0.21 to 0.27 s before the device does anything
  (the lane's own count, `start ms`); upstream's whole run of a small
  program on its GPU lane is 0.11 to 0.14 s. So bendbis's GPU lane is
  behind upstream's on 21 rows of 25, and ahead only where the work is
  large (`tree` 2^22 and 2^24, `pow2` 30, `collatz` 2^26). Why upstream
  starts faster I have not read out of its runtime. A guess to try
  first: bendbis's device file is nvcc's C++ over CUDA's runtime
  library, whose first call sets up more than the driver's own calls
  (`cuInit`, a context, a module loaded from code compiled at build
  time) would.
- **A first run with arrays takes 2.8 s on the device**, later runs
  milliseconds (five programs, each on its first run). Probably the
  driver compiling the device's code once; not checked. Upstream's
  binaries were given `--gpu-build` before they were timed, so their
  first runs are not in the report: nothing is known of how the two
  compare there.
- **Ana's matrix product on the card**: 0.29 to 0.47 s against
  upstream's 0.14 to 0.21; at 2048 the start is 0.21 of bendbis's 0.465,
  so even with no start it would only tie. The array is copied to the
  device and back once a `!`; what else the 0.25 s is was not measured.
- **The CPU lanes on the box**: ahead on `tree`, `pow2`, the large
  `collatz`; behind on ana's product (1.6 to 2.5 times upstream's time,
  where here it is ahead by 1.03 to 1.5), on `mix`, and by a millisecond
  on everything short. The two binaries were not built alike there
  (bendbis's by the box's clang 14 for its Haswell; upstream's by clang
  21 here), so the next bundle should carry bendbis's binaries built
  here too, to tell the compiler from the machine.
- **`calc_add`** was sent no task (the host expanded all of it); in the
  first rental it had one. Not looked into.
- **Watchdogs**: `GPU-RENT.md` (a destroy with no `-y` aborts).

## What the box said the third time, 12-06, and what is left

`test/gpu/REPORT-gtx1080-3.txt` (`4c8aefe`; a GTX 1080 again, with a
two-core i3); the tables are in `MEASURED.md`.

- **The card's start: done.** The lane now starts the card by the
  driver's own calls (above, "`bendbis FILE -o OUT` with nvcc"), read
  out of the C upstream emits (`bend FILE -o OUT.c`): `cuInit`, the
  primary context, a module loaded from code compiled when the binary
  was built, and one queue to the card. A small program's whole run on
  the GPU lane is 0.059 to 0.079 s against upstream's 0.069 to 0.082
  on that box, the start 46 to 75 ms of it, the context 35 to 62 ms of
  that. The lane is under upstream's on 20 rows of 26 (it was 4 of
  25). What made the difference was not measured apart on one box, but
  one part was: with the driver's 8 queues the context takes 88 to 98
  ms, with 32 it takes 0.27 s (the old lane's whole start was 0.21 to
  0.27 s).
- **A first run with arrays: done.** The device file has the machine's
  code for the card's family, so the driver compiles nothing: those
  programs' first runs loaded it in under a millisecond.
- **Ana's matrix product on the card: still behind**, by 1.2 times at
  512, 2.1 at 1024 and 1.3 at 2048 (0.211 s against 0.165), and ahead
  at 256 by 3%. At 1024, of 230 ms: the start 60, the device 39, the
  matrices to the card and back 26, the host about 105. To look at
  next, in this order: what the host does in those 105 ms (65536 tasks
  expanded in 4 rounds on one thread, each answer kept in the table;
  the matrices made on one core); then the copies (memory the card can
  read at once, as upstream has it, or pinned).
- **The host's 105 ms: found here, cut here, not run on a card since.**
  Every task had the room of the program's widest def: in ana's
  product one def takes an 8 by 8 block of floats in a record, so each
  task was 81 words of arguments and 65 of answer (648 and 520 bytes)
  where the product's own task has 23 words of arguments and one
  of answer. At 1024 that is 16384 tasks a round: 19 MB to the
  card and back each round, each task's 81 words hashed, compared and
  copied twice on the host, and 143 MB touched. Now a task has the
  words of its def's type (`rt/runtime.c`, "A round's tasks";
  `gpu_tail.cu`). Here, the device's code on one core (`--gpu sim`,
  whole run less the device's time): 512, 35 ms before and 8 now;
  1024, 105 and 24; 2048, 72 and 21; the most memory at 1024, under
  the stand-in for the driver (`test/gpu/mock.sh`), 143 MB
  and 53. `--gpu-stats` now says the host's two parts (at 1024: the
  expansions 8 ms, the answers kept 7 ms, 3 MB of tasks to the card
  in a round where there were 10.6, and 0.13 back where there were
  8.5). The card's own time (39 ms
  at 1024) had those copies in it: how much less it is now is not
  known. Left: the matrices' copies (26 ms).
- **The CPU lanes on the box, built alike this time**: ahead on `tree`
  (3 to 4.6 times), `pow2` (1.4 to 1.6), ana's product from 512 (4 to
  15%); within 10% either way on `collatz` and `mix`; behind by a
  millisecond or two on every program that takes under 10 ms (0.003 to
  0.004 s against 0.002), which here it is not. So the second box's
  loss on ana's product was its clang 14, and the millisecond is the
  machine or its two cores, not the libc (the same under both now):
  the next point.
- **The millisecond of a short program: found here, cut here, not run
  on the box since.** On two of this machine's cores the bundle's
  binaries lost it too (`MEASURED.md` has the table). It was the huge
  pages the runtime asked for under the program's stack and each
  thread's heap, which a program pays for at its first touch (and a
  short one touches a few KB), and, where a process is given fewer
  cores than the machine has, a thread for each of the machine's. Now
  the first 2 MB of a stack and of a thread's heap are small pages
  (what is past them is still asked for huge), and the threads are as
  many as the cores the process may run on (a container's quota of
  time is not read: `box.sh` gives `--threads` there). Left: 0.05 to
  0.08 ms on a program that does nothing, the program's own thread and
  the first other one. Running the program on the first thread, on the
  big stack (swapcontext), would take the first away; it was not done:
  the driver's calls would then come from a stack that is not the
  thread's own, and no card is here to try that on. Waiting 20 or 60
  microseconds before the other threads are made was tried: nothing
  for a program that does nothing, 0.03 to 0.04 ms lost on those that
  fork.
- **`calc_add`** is still sent no task.
- **What is known to be weak in the new start**: the arrays read back
  at the end of a call are written over the host's cells as they come,
  so if that copy fails the program stops (it says so) where a round's
  failure is made up for; the device file's bytes depend on the
  directory it was built in; a card of a family the file has no
  machine code for (older than 2016's, or newer than 89) makes the
  driver compile at the first run, which was not seen on a card; and
  nothing but a GTX 1080 under driver 580 has run any of it.

## What the box said the fourth time, 12-06, and what is left

`test/gpu/REPORT-gtx1080-4.txt` (`3db3f6f`, the same kind of box as the
third time: GTX 1080, two cores of a Core i3-4130). `MEASURED.md` ("The
fourth rental") has the rows.

- **The host's 105 ms: gone on the card too.** Ana's matrix product on
  the GPU lane went from 0.107, 0.230 and 0.211 s (512, 1024, 2048) to
  0.080, 0.154 and 0.181. Upstream's are 0.076, 0.103 and 0.164: still
  ahead at each, by 5%, 1.5 times and 10%.
- **What is left at 1024**, by the lane's own count (`--gpu-stats`, two
  runs by hand): the card's start 52 ms, the arrays to the card and
  back 44 ms, the device 25 to 26, the expansions 17 to 18, the answers
  kept 11. Upstream's whole run is 103 ms and it copies no array (its
  heap is memory the card shares). So what would close the row is the
  arrays' 44 ms: not copying them (shared memory, as upstream) or
  copying once for the 4 calls of the program, which now each send the
  matrices and read them back (`rt_bang`: `bb_gpu_up` at a call's first
  round, `bb_gpu_down` at its end). Not started. The third rental's count
  gave the arrays 26 ms at 1024; why it is 44 now is not known.
- **The millisecond of a short program: gone on the box.** The ten
  programs of 2 to 5 ms (and `gemmf` 256, 18 ms) are level with
  upstream's on one core to the millisecond `box.sh` keeps, 7 of the 11
  level and 4 under on the two cores; the third time each of the ten
  was a millisecond or two over. To say more
  the script would have to time them as `bestof` does here (hundreds of
  runs, microseconds).
- **Every GPU row but ana's three is under upstream's now** (23 of 26):
  the start, 43 to 63 ms, is under upstream's by 5 to 12 ms on each
  small program, where the third time three rows fell within its noise.
- **`calc_add`** is still sent no task.
- **`mix` 3^10 on one core** is the one CPU row over upstream's (0.083
  against 0.079), as it was; here it is level (0.0619 against 0.0632).

## What the box said the fifth time, 12-06, and what is left

`test/gpu/REPORT-gtx1080-5.txt` and `-5-ab.txt` (another box: GTX 1080,
14 cores of a Xeon E5-2680 v4, kernel 5.15). `MEASURED.md` ("The fifth
rental") has the rows.

- **The arrays' copies: mostly gone.** An array of 2 MB or more stays
  on the device from one `!` to the next (`rt/runtime.c`, "Arrays the
  device keeps"): a call sends the chunks the host touched since, and
  the host reads a chunk back when it touches it (its pages are closed
  meanwhile, and the touch faults). Ana's product at 1024 sent 64 MB
  and read back 64 before, 16 and 4 now: 36 ms to 9 by the lane's
  count. `BENDBIS_GPU_KEEP=0` is the old way.
- **The answers kept: gone.** An expansion finds an answer by its place
  in the expansion before (its words compared), and the table by words
  is filled only if it is asked. At 1024 on that box: 0.3 ms where the
  fourth rental's had 11; the expansions 10 ms (17 to 18 there, on
  another CPU; on olimpo 8.5 to 4.7).
- **Ana's product on the card is behind upstream at no size** on that
  box: level at 1024, 7 to 17% ahead at 2048, level to 12% ahead at
  256 and 512, by the medians of 15 or 21 runs taken in turn. Its best
  of 5 is not enough there: the card's start, 85 to 125 ms, varies by
  20 from run to run.
- **Left at 1024**, by the lane's count on that box: the start 94 to
  114 ms, the device 21 to 24, the expansions 10, the arrays 9. What
  would move it is the expansions (each `!` is expanded twice, 16384
  tasks of 23 words each time).
- **What reading back costs**: 1.3 to 2.4 ms a chunk there, the
  device's copy to the host at about 1.3 GB/s. A program that goes
  back and forth (`test/gpu/keep.bend`, 16 MB) takes 1.18 to 1.23
  times upstream's time, whose heap the card shares. Memory the driver has pinned would copy
  faster; not tried.
- **The card started with the program** is worth 13 to 24 ms where the
  program works 30 ms before its first `!` (the product at 2048); at
  1024 it was 5 ms under to 10 over, at 512 2 over (8 to 16 while the
  start was begun before the threads were made). Shown to help at 2048
  only; `BENDBIS_GPU_EARLY=0` turns it off.
- **`mix` 3^10 on one core** is 1.4 times behind upstream on that Xeon
  (0.115 s against 0.082), 5% on the fourth rental's Core i3, level on
  olimpo. Not looked into.
- **What is known to be weak in the new parts**: the handler is the
  process's SIGSEGV handler from the first array kept on (a fault that
  is no array's gets the disposition there was before, and is made
  again); the driver is called from it; a read-back that fails at a
  touch stops the program (it says so), where a round's failure is made
  up for; the device holds a second block as big as each array it keeps
  once a second `!` has been on it; 64 arrays at most are kept at a
  time; three of these changes were made during the rental, each run
  through `mock.sh` first, and only a GTX 1080 under driver 580 and
  kernel 5.15 has run any of it.

## The adjunction (2026-12-06, not built blind)

`impl/adj/`: upstream Bend and bendbis as two categories, the inclusion F
and the lowering G between them, and cata's levels (functor, squares of
meaning, the way back, adjunction), 38 laws in `impl/adj/LAWS.bend`, each
proved (`bash impl/adj/check.sh`: 9 modules, `--verdict`, all at once, 59
s; `bash impl/adj/mutants.sh`: 5 of 5 mutants refused). Measured at the two
commands by `impl/test/adj.sh` (105 rows agree; `ADJ_MUT=neg` 16 differ,
`ADJ_MUT=lt` 12). `impl/adj/README.md` says what the proofs do not say:
above all that the model's meaning, `B.core`, has no book for a program
that uses F64 (it is for one self-contained file), and that G's square is
how `B.core` is defined.

Found there: bendbis took an import path with a dot in a directory's
name, which upstream refuses (fixed, `8e565c6`); and `bendbis lower`
writes an absolute path, which upstream refuses where bendbis sits under
such a directory (the nix store): `bendbis lower FILE.bend --lib PATH`
now writes the path its caller gives, and `bendbis lib` prints the
library to put there (`adj.sh`: `G-lib`, `idem-lib` in `d.x/2e`). F64 has
no arithmetic and no literal here (`1.5d` is refused), though `README.md`
describes both; `README.md`'s list of the command's forms does not have
`--lib` and `lib` (it is the human's file).

## The shrink rule is upstream's (2026-12-06, not built blind)

**What was wrong.** `bendbis` accepted a proof of `Empty`
(`test/cases/no_sh1.bend`): `bad(n) -> Empty` calls `bad(0n)` in its own
`0n` case, and a law `Empty` is proved by `bad(0n)`. Upstream refuses it
(`a call smaller than bad(0n)`). The cause was in `Term.bend`: what a
term is to the def's parameters was a number (a part of parameter j, d
matches deep; or "a constant"), and a call on a constant was taken to
shrink whatever parameter it stood for. So was a call on any closed
constructor term, under a match or not, and a constructor on a constant
and a part counted as the parameter unchanged. Seven of the thirty small
programs written to find the rule's edge were accepted and are refused by
upstream; three were refused and are accepted by upstream.

**What it is now.** Upstream's rule, as `bend.ts` has it at 0e2f38f7
(`infer-ref`, `term_descend`): the def's own equation is kept while its
tree is walked, a pattern for each parameter; a match on a parameter or a
field puts the constructor matched, on new variables, where the variable
was. A call of the def by itself is read left to right against the
patterns: each argument the same until one is smaller. Smaller is the
same constructor on fields each the same or smaller, or no greater than
one of the pattern's fields. An erased column is passed over, and a
let's binder is its value. A match's arms and a pair's match that are
not on variables are now walked too (they were passed over, so a call
inside one was not looked at); what they bind is nothing known.

**Tested, not proved.** The thirty programs (bendbis-site,
`judge/2026-12-06-shrink/`): bendbis and upstream give
the same first line on all thirty (twenty before). Thirteen of them are
now cases (`test/cases/no_sh1` to `no_sh8`, `ok_sh1` to `ok_sh5`):
`test/run.sh`, 45 of 45 agree. Upstream's 567 tests (`tests/check`,
`run`, `halt`, `proof`, each under 20 s and 4 GB, this build and the one
before it at once on olimpo): 339 agree, where 337 did; the two more are
`run/list_string_lookups` and `run/string_algorithms`, refused before and
answered as upstream answers now. No other file changed its class. The
14 files that bendbis accepts and upstream refuses are the same 14: none
of them is refused for a recursion.

**Not done.** The rule is not proved to be upstream's, nor sound: no law
says a def's calls of itself shrink (`sound`, proved 2026-12-07, is of
typing only, and of `B.check`, which the command does not call).
A literal past 256n is a call here (`U32.to_nat`), so it is neither the
same nor smaller; upstream unfolds it one step at a time. (Since
2026-12-07 the command has a `--verdict`: the kernel of `Kernel.bend`,
which rechecks typing and not this rule.)
