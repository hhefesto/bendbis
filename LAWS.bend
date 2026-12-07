# Bend's laws.
#
# Bend is a fast, dependently typed, affine lambda calculus, written in
# Bend 2's notation. These laws say what that calculus is (Spec.bend holds
# the words) and what an implementation of it owes. They come in four
# parts: what terms compute to, which terms have which types, how terms
# run and what a run costs, and the implementation itself.
#
# The implementation, impl/Bend.bend, gives:
#   B.Program          a program as written: one file's syntax, in Bend 2's
#                      notation and bendbis's one addition (F64).
#   B.read(s)          the program the text s spells, if it spells one.
#   B.show(p)          p as text.
#   B.lower(p)         p with every addition replaced by its definition in
#                      plain Bend.
#   B.plain(p)         p uses no addition.
#   B.core(p)          p as a book of the calculus, if it names only what
#                      it defines.
#   B.check(bk)        the checker: bk's defs are well typed, their live
#                      parts affine, and their calls shrink.
#   B.one(n, bk, k)    the answer of def k of bk within n steps, on one
#                      core.
#   B.many(n, bk, k)   the same within n rounds, on every core.
#   B.gpu(n, bk, k)    the same on the GPU.
#
# The human owns this file and Spec.bend. PROOF.bend proves the laws; a law
# that turns out false is reported, not reworded.

import Base
import ./Spec.bend as S
import ./impl/Bend.bend as B

# 1. What terms compute to
# ------------------------

# LAW (beta): a function on an argument is its body, with the argument for
# its variable.
law beta:
  for +bk: S.Book
  for +q: S.Q
  for +p: S.Q
  for +f: S.Tm
  for +x: S.Tm
  S.Conv<bk, S.Ap{q, S.Lam{p, f}, x}, S.inst(f, x)>

# LAW (split): a match on a pair hands over its two fields.
law split:
  for +bk: S.Book
  for +q: S.Q
  for +r: S.Q
  for +h: S.Tm
  for +a: S.Tm
  for +b: S.Tm
  S.Conv<bk, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b}>

# LAW (hit): a match on its own label takes its case.
law hit:
  for +bk: S.Book
  for +q: S.Q
  for +k: Nat
  for +h: S.Tm
  for +m: S.Tm
  S.Conv<bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, h>

# LAW (miss): on another label it goes on to the next.
law miss:
  for +bk: S.Book
  for +q: S.Q
  for +j: Nat
  for +k: Nat
  for +h: S.Tm
  for +m: S.Tm
  for +ne: {Nat.is_eq(j, k) == False{} : Bool}
  S.Conv<bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, S.Ap{q, m, S.Lab{j}}>

# LAW (unfold): a def's name is its body.
law unfold:
  for +bk: S.Book
  for +k: Nat
  for +T: S.Tm
  for +v: S.Tm
  for +at: {List.get(&2, S.Def, bk, k) == Some{S.Def{T, v}} : Maybe<&2, S.Def>}
  for +closed: {S.shift(v, 0n, 1n) == v : S.Tm}
  S.Conv<bk, S.Ref{k}, v>

# LAW (cast): a rewrite by {==} changes nothing.
law cast:
  for +bk: S.Book
  for +P: S.Tm
  for +f: S.Tm
  S.Conv<bk, S.Rwt{S.Rfl{}, P, f}, f>

# LAW (joins): however a term is computed, the results meet. So "computes
# to the same term" means one thing, whatever the order.
law joins:
  for +bk: S.Book
  for +a: S.Tm
  for +b: S.Tm
  for +c: S.Tm
  for +l: S.Pars<bk, a, b>
  for +r: S.Pars<bk, a, c>
  exs d: S.Tm
  S.Pars<bk, b, d> & S.Pars<bk, c, d>

# 2. Which terms have which types
# -------------------------------

# LAW (dependent): the type of a call may name its argument.
law dependent:
  for +bk: S.Book
  for +g: List<&2, S.Tm>
  for +q: S.Q
  for +f: S.Tm
  for +x: S.Tm
  for +A: S.Tm
  for +B: S.Tm
  for +df: S.Typed<bk, g, f, S.All{q, A, B}>
  for +dx: S.Typed<bk, g, x, A>
  S.Typed<bk, g, S.Ap{q, f, x}, S.inst(B, x)>

# LAW (one universe): Type is a type, and so is Data. There are no levels.
law one_universe:
  for +bk: S.Book
  for +g: List<&2, S.Tm>
  S.Typed<bk, g, S.T1(), S.T1()> & S.Typed<bk, g, S.T2(), S.T1()>

# LAW (equal): {==} proves {a == b : T} only where a and b compute to one
# term. (Where they do, it proves it: that is the rule Typed.rfl.)
law equal:
  for +bk: S.Book
  for +g: List<&2, S.Tm>
  for +a: S.Tm
  for +b: S.Tm
  for +T: S.Tm
  for +d: S.Typed<bk, g, S.Rfl{}, S.Eql{a, b, T}>
  S.Conv<bk, a, b>

# LAW (preserved): computing keeps the type, anywhere in a term.
law preserved:
  for +bk: S.Book
  for +w: S.WellTyped(bk)
  for +g: List<&2, S.Tm>
  for +t: S.Tm
  for +u: S.Tm
  for +T: S.Tm
  for +d: S.Typed<bk, g, t, T>
  for +p: S.Par<bk, t, u>
  S.Typed<bk, g, u, T>

# LAW (data): a value of a Data type is data: it holds no function and no
# call. So a + variable, whose type must be Data, copies only that.
law data:
  for +bk: S.Book
  for +w: S.WellTyped(bk)
  for +t: S.Tm
  for +T: S.Tm
  for +v: {S.value(bk, t) == True{} : Bool}
  for +d: S.Typed<bk, [], t, T>
  for +k: S.Typed<bk, [], T, S.T2()>
  {S.data(t) == True{} : Bool}

# LAW (empty): no value has the type with no label.
law empty:
  for +bk: S.Book
  for +w: S.WellTyped(bk)
  for +t: S.Tm
  for +v: {S.value(bk, t) == True{} : Bool}
  for +d: S.Typed<bk, [], t, S.Enu{[]}>
  Empty

# 3. How terms run, and what a run costs
# --------------------------------------

# LAW (run): a run takes only the calculus's steps, on one lane or many.
law run:
  for +bk: S.Book
  for +w: S.WellTyped(bk)
  for +p: Bool
  for +t: S.Tm
  for +u: S.Tm
  for +s: {S.step(t, p, bk) == Some{u} : Maybe<&2, S.Tm>}
  S.Pars<bk, t, u>

# LAW (fuel): more steps never change an answer.
law fuel:
  for +p: Bool
  for +n: Nat
  for +m: Nat
  for +bk: S.Book
  for +t: S.Tm
  for +v: S.Tm
  for +h: {S.eval(p, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}
  {S.eval(p, Nat.add(m, n), bk, t) == Some{v} : Maybe<&2, S.Tm>}

# LAW (par answers): what one lane answers in n steps, every lane answers
# in n rounds.
law par_answers:
  for +n: Nat
  for +bk: S.Book
  for +t: S.Tm
  for +v: S.Tm
  for +h: {S.eval(False{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}
  {S.eval(True{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}

# LAW (par sound): and what every lane answers, one lane answers, given
# steps enough.
law par_sound:
  for +n: Nat
  for +bk: S.Book
  for +t: S.Tm
  for +v: S.Tm
  for +h: {S.eval(True{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}
  exs m: Nat
  {S.eval(False{}, m, bk, t) == Some{v} : Maybe<&2, S.Tm>}

# LAW (fork): a pair forks. Its work is the sum of its two fields' and its
# span the longer of the two. A parallel let `a b = f(x) g(y)` is this
# pair.
law fork:
  for +n: Nat
  for +bk: S.Book
  for +a: S.Tm
  for +b: S.Tm
  for +va: S.Tm
  for +vb: S.Tm
  for +ha: {S.eval(False{}, n, bk, a) == Some{va} : Maybe<&2, S.Tm>}
  for +hb: {S.eval(False{}, n, bk, b) == Some{vb} : Maybe<&2, S.Tm>}
  {S.took(False{}, Nat.add(n, n), bk, S.Tup{S.Q1{}, a, b}) == Nat.add(S.took(False{}, n, bk, a), S.took(False{}, n, bk, b)) : Nat} & {S.took(True{}, n, bk, S.Tup{S.Q1{}, a, b}) == Nat.max(S.took(True{}, n, bk, a), S.took(True{}, n, bk, b)) : Nat}

# LAW (lanes): on one lane a finished run takes its work; a lane more
# never takes longer; and no number of lanes beats the span. This is the
# order the measured laws below are held to: the GPU has the most lanes,
# then every core, then one.
law lanes.one:
  for +n: Nat
  for +bk: S.Book
  for +t: S.Tm
  for +v: S.Tm
  for +h: {S.eval(False{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}
  {S.time(0n, S.run(n, bk, t)) == S.work(S.run(n, bk, t)) : Nat}

law lanes.more:
  for +k: Nat
  for +r: S.Run
  {Nat.is_le(S.time(1n+k, r), S.time(k, r)) == True{} : Bool}

law lanes.span:
  for +k: Nat
  for +r: S.Run
  {Nat.is_le(S.span(r), S.time(k, r)) == True{} : Bool}

# 4. The implementation
# ---------------------

# LAW (sound): the checker accepts only well typed books.
law sound:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  S.WellTyped(bk)

# LAW (progress): in a book the checker accepts, a closed typed term is a
# value or it steps. It is never stuck.
law progress:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +t: S.Tm
  for +T: S.Tm
  for +d: S.Typed<bk, [], t, T>
  {Bool.or(S.value(bk, t), Maybe.is_some(&2, S.Tm, S.step(t, False{}, bk))) == True{} : Bool}

# LAW (affine): in a def the checker accepts, a plain variable runs at
# most once and a - one never.
law affine:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +k: Nat
  for +T: S.Tm
  for +v: S.Tm
  for +at: {List.get(&2, S.Def, bk, k) == Some{S.Def{T, v}} : Maybe<&2, S.Def>}
  {S.affine(v) == True{} : Bool}

# LAW (erased): a dead part never runs: forget every one, but for a dead
# argument that is a variable (S.erase.dead), and a def answers the same,
# in the same steps.
law erased:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +n: Nat
  for +k: Nat
  {S.erase.out(S.eval(False{}, n, bk, S.Ref{k})) == S.erase.out(S.eval(False{}, n, S.erase.book(bk), S.Ref{k})) : Maybe<&2, S.Tm>}

# LAW (one core, every core, the GPU): a def of a checked book answers
# what the calculus says, wherever it runs.
law one:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +n: Nat
  for +k: Nat
  {B.one(n, bk, k) == S.eval(False{}, n, bk, S.Ref{k}) : Maybe<&2, S.Tm>}

law many:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +n: Nat
  for +k: Nat
  {B.many(n, bk, k) == S.eval(True{}, n, bk, S.Ref{k}) : Maybe<&2, S.Tm>}

law gpu:
  for +bk: S.Book
  for +ok: {B.check(bk) == True{} : Bool}
  for +n: Nat
  for +k: Nat
  {B.gpu(n, bk, k) == S.eval(True{}, n, bk, S.Ref{k}) : Maybe<&2, S.Tm>}

# LAW (read show): a program printed in Bend 2's notation reads back the
# same.
law read_show:
  for +p: B.Program
  {B.read(B.show(p)) == Some{p} : Maybe<&2, B.Program>}

# LAW (lower same): a program with an addition means what its lowering to
# plain Bend means: they are one book.
law lower_same:
  for +p: B.Program
  {B.core(B.lower(p)) == B.core(p) : Maybe<&2, S.Book>}

# LAW (lower idem): lowering twice is lowering once.
law lower_idem:
  for +p: B.Program
  {B.lower(B.lower(p)) == B.lower(p) : B.Program}

# LAW (lower plain): lowering a program with no addition leaves it as it
# is.
law lower_plain:
  for +p: B.Program
  for +h: {B.plain(p) == True{} : Bool}
  {B.lower(p) == p : B.Program}

# MEASURED (Bend cannot say these; the judge runs them, on programs the
# implementation has not seen; README.md has the detail):
# - Same as Bend: the command accepts and refuses what upstream bend does,
#   and answers the same; a lowered program is one upstream accepts.
# - Checks itself: it accepts its own source.
# - F64 is the machine's double: every operation, bit for bit.
# - No leak: a run frees every cell it takes but its answer's.
# - GPU, then every core, then one core: on work that splits evenly, past
#   a stated size, wall time is in that order.
# - Faster than what there was: each lane beats upstream bend and bendbis
#   master on the same programs, and so does checking.
# - The model is real: a run takes no more than a stated number of seconds
#   for each step of S.time.
