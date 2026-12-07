import Base
import ../Spec.bend as S
import ./proof/Tm.bend as T

# The kernel: Spec.bend's typing rules as a procedure on terms. It is
# upstream's kernel (bend2/bendtt.lean: wnf, run, fire; conv, qge, fits;
# infer, check), with a def's place for its name and the calculus's own
# terms, substitutions and spines. It is small and slow, and it is what
# the law `sound` is proved of (proof/Sound.bend): where it accepts a
# book, the book is well typed.
#
# What differs from upstream's:
# - Fuel bounds depth, not work: every call of itself is on one unit
#   less, and nothing is handed back. (A def may call itself only on a
#   smaller part of an argument.)
# - A let is checked with its variable as any variable of the value's
#   type, and where that fails with the value put for the variable.
#   Upstream keeps the value in the context instead.
# - No def is opaque, and a closed + value is not brought to normal form
#   before it is bound (upstream's val: a saving, not a rule).
#
# A def cannot match on what it computed, and both sides of a Bool.and
# run. So each def here is a machine: an operation is a first call or
# the rest of one, holding what was computed so far.

# Terms that are one text
# -----------------------

def nats.eq(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, s}:
      Bool.and(Nat.is_eq(x, y), nats.eq(r, s))
    case u v:
      False{}

# the labels of a set of labels
def ce(t: S.Tm) -> List<&2, Nat>:
  match t:
    case S.Enu{ks}:
      ks
    case o:
      []

# a and b are one term: b has a's form, and its parts are a's
def teq(a: S.Tm, +b: S.Tm) -> Bool:
  match a:
    case S.Var{i}:
      Bool.and(Nat.is_eq(T.tag(b), 0n), Nat.is_eq(i, T.cn(b)))
    case S.Ref{k}:
      Bool.and(Nat.is_eq(T.tag(b), 1n), Nat.is_eq(k, T.cn(b)))
    case S.Ann{x, A}:
      Bool.and(Nat.is_eq(T.tag(b), 2n), Bool.and(teq(x, T.c1(b)), teq(A, T.c2(b))))
    case S.Let{q, v, f}:
      Bool.and(Nat.is_eq(T.tag(b), 3n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(teq(v, T.c1(b)), teq(f, T.c2(b)))))
    case S.Typ{q}:
      Bool.and(Nat.is_eq(T.tag(b), 4n), teq(q, T.c1(b)))
    case S.Min{x, y}:
      Bool.and(Nat.is_eq(T.tag(b), 5n), Bool.and(teq(x, T.c1(b)), teq(y, T.c2(b))))
    case S.All{q, A, B}:
      Bool.and(Nat.is_eq(T.tag(b), 6n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(teq(A, T.c1(b)), teq(B, T.c2(b)))))
    case S.Lam{q, f}:
      Bool.and(Nat.is_eq(T.tag(b), 7n), Bool.and(S.q.eq(q, T.cq(b)), teq(f, T.c1(b))))
    case S.Ap{q, f, x}:
      Bool.and(Nat.is_eq(T.tag(b), 8n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(teq(f, T.c1(b)), teq(x, T.c2(b)))))
    case S.Sig{q, A, B}:
      Bool.and(Nat.is_eq(T.tag(b), 9n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(teq(A, T.c1(b)), teq(B, T.c2(b)))))
    case S.Tup{q, x, y}:
      Bool.and(Nat.is_eq(T.tag(b), 10n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(teq(x, T.c1(b)), teq(y, T.c2(b)))))
    case S.Prj{h}:
      Bool.and(Nat.is_eq(T.tag(b), 11n), teq(h, T.c1(b)))
    case S.Enu{ks}:
      Bool.and(Nat.is_eq(T.tag(b), 12n), nats.eq(ks, ce(b)))
    case S.Lab{k}:
      Bool.and(Nat.is_eq(T.tag(b), 13n), Nat.is_eq(k, T.cn(b)))
    case S.Mat{k, h, m}:
      Bool.and(Nat.is_eq(T.tag(b), 14n), Bool.and(Nat.is_eq(k, T.cn(b)), Bool.and(teq(h, T.c1(b)), teq(m, T.c2(b)))))
    case S.Efq{}:
      Nat.is_eq(T.tag(b), 15n)
    case S.Eql{x, y, A}:
      Bool.and(Nat.is_eq(T.tag(b), 16n), Bool.and(teq(x, T.c1(b)), Bool.and(teq(y, T.c2(b)), teq(A, T.c3(b)))))
    case S.Rfl{}:
      Nat.is_eq(T.tag(b), 17n)
    case S.Rwt{e, P, f}:
      Bool.and(Nat.is_eq(T.tag(b), 18n), Bool.and(teq(e, T.c1(b)), Bool.and(teq(P, T.c2(b)), teq(f, T.c3(b)))))

# The machine: weak head normal forms
# -----------------------------------

# What an operation of the machine answers: a term; or a step of a case
# tree (the tree left, the values its lambdas bound, the arguments left);
# or nothing.
type ER is Data:
  ET{+t: S.Tm}
  ES{+u: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>}
  EN{}

# W: the weak head normal form of t on the arguments xs. A lambda or a
# match fires on its next argument; a def unfolds only where its case
# tree takes the whole walk (RD, R), else the call stays as it is.
# R: the walk of the case tree t on xs, under the values e: the leaf it
# leaves at, or nothing where it is stuck or needs more.
# F: one firing of the node t on its next argument.
# WRw, WRf, WFi, RAp, RFi: the rest of a W or an R, after what it asked.
type EO is Data:
  W{+t: S.Tm, +xs: List<&2, S.Arg>}
  WRw{+r: ER, +e: S.Tm, +P: S.Tm, +b: S.Tm, +xs: List<&2, S.Arg>}
  WRf{+r: ER, +k: Nat, +xs: List<&2, S.Arg>}
  WFi{+r: ER, +t: S.Tm, +xs: List<&2, S.Arg>}
  RD{+k: Nat, +d: Maybe<&2, S.Def>, +xs: List<&2, S.Arg>}
  R{+t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>}
  RAp{+c: Bool, +q: S.Q, +a: S.Tm, +v: Nat, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>}
  RFi{+r: ER, +tk: Bool, +t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>}
  F{+t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>}

# the term an answer is, or d
def tm(r: ER, d: S.Tm) -> S.Tm:
  match r:
    case ET{t}:
      t
    case ES{u, e, xs}:
      d
    case EN{}:
      d

def f.pick(c: Bool, j: Nat, h: S.Tm, m: S.Tm, e: List<&2, S.Tm>, q: S.Q, xs: List<&2, S.Arg>) -> ER:
  match c:
    case True{}:
      ES{h, e, xs}
    case False{}:
      ES{m, e, S.Arg{q, S.Lab{j}} <> xs}

# a label match fires on a label
def f.mat(r: ER, +k: Nat, h: S.Tm, m: S.Tm, e: List<&2, S.Tm>, q: S.Q, xs: List<&2, S.Arg>) -> ER:
  match r:
    case ET{S.Lab{+j}}:
      f.pick(Nat.is_eq(j, k), j, h, m, e, q, xs)
    case o:
      EN{}

# a pair match fires on a pair
def f.prj(r: ER, h: S.Tm, e: List<&2, S.Tm>, +q: S.Q, xs: List<&2, S.Arg>) -> ER:
  match r:
    case ET{S.Tup{p, a, b}}:
      ES{h, e, S.Arg{S.q.fld(p, q), a} <> S.Arg{q, b} <> xs}
    case o:
      EN{}

# a tree that takes no argument where it stops is a leaf
def r.leaf(tk: Bool, t: S.Tm, e: List<&2, S.Tm>, xs: List<&2, S.Arg>) -> ER:
  match tk:
    case True{}:
      EN{}
    case False{}:
      ET{S.spine(xs, S.sub(t, S.Sb{e, 0n}))}

def ev(+f: Nat, +bk: S.Book, +op: EO) -> ER:
  match f op:
    case 0n o:
      EN{}
    case 1n+g W{S.Ann{x, A}, xs}:
      ev(g, bk, W{x, xs})
    case 1n+g W{S.Let{q, v, b}, xs}:
      ev(g, bk, W{S.inst(b, v), xs})
    case 1n+g W{S.Ap{q, a, x}, xs}:
      ev(g, bk, W{a, S.Arg{q, x} <> xs})
    case 1n+g W{S.Rwt{e, P, b}, xs}:
      ev(g, bk, WRw{ev(g, bk, W{e, []}), e, P, b, xs})
    case 1n+g W{S.Min{a, b}, xs}:
      ET{S.spine(xs, S.qmin(tm(ev(g, bk, W{a, []}), a), tm(ev(g, bk, W{b, []}), b)))}
    case 1n+g W{S.Ref{k}, xs}:
      ev(g, bk, WRf{ev(g, bk, RD{k, List.get(&2, S.Def, bk, k), xs}), k, xs})
    case 1n+g W{S.Lam{p, b}, xs}:
      ev(g, bk, WFi{ev(g, bk, F{S.Lam{p, b}, [], xs}), S.Lam{p, b}, xs})
    case 1n+g W{S.Prj{h}, xs}:
      ev(g, bk, WFi{ev(g, bk, F{S.Prj{h}, [], xs}), S.Prj{h}, xs})
    case 1n+g W{S.Mat{k, h, m}, xs}:
      ev(g, bk, WFi{ev(g, bk, F{S.Mat{k, h, m}, [], xs}), S.Mat{k, h, m}, xs})
    case 1n+g W{t, xs}:
      ET{S.spine(xs, t)}
    case 1n+g WRw{ET{S.Rfl{}}, e, P, b, xs}:
      ev(g, bk, W{b, xs})
    case 1n+g WRw{r, e, P, b, xs}:
      ET{S.spine(xs, S.Rwt{tm(r, e), P, b})}
    case 1n+g WRf{ET{t}, k, xs}:
      ev(g, bk, W{t, []})
    case 1n+g WRf{r, k, xs}:
      ET{S.spine(xs, S.Ref{k})}
    case 1n+g WFi{ES{u, e, ys}, t, xs}:
      ev(g, bk, W{S.sub(u, S.Sb{e, 0n}), ys})
    case 1n+g WFi{r, t, xs}:
      ET{S.spine(xs, t)}
    case 1n+g RD{k, Some{S.Def{A, v}}, xs}:
      ev(g, bk, R{v, [], xs})
    case 1n+g RD{k, None{}, xs}:
      EN{}
    case 1n+g R{S.Ap{q, a, S.Var{v}}, e, xs}:
      ev(g, bk, RAp{S.takes(S.head(a)), q, a, v, e, xs})
    case 1n+g R{t, e, xs}:
      ev(g, bk, RFi{ev(g, bk, F{t, e, xs}), S.takes(t), t, e, xs})
    case 1n+g RAp{True{}, q, a, v, e, xs}:
      ev(g, bk, R{a, e, S.Arg{q, S.sb.at(e, v, 0n)} <> xs})
    case 1n+g RAp{False{}, q, a, v, e, xs}:
      ET{S.spine(xs, S.sub(S.Ap{q, a, S.Var{v}}, S.Sb{e, 0n}))}
    case 1n+g RFi{ES{u, e2, ys}, tk, t, e, xs}:
      ev(g, bk, R{u, e2, ys})
    case 1n+g RFi{ET{u}, tk, t, e, xs}:
      r.leaf(tk, t, e, xs)
    case 1n+g RFi{EN{}, tk, t, e, xs}:
      r.leaf(tk, t, e, xs)
    case 1n+g F{S.Lam{p, b}, e, Con{S.Arg{q, x}, xs}}:
      ES{b, x <> e, xs}
    case 1n+g F{S.Prj{h}, e, Con{S.Arg{q, x}, xs}}:
      f.prj(ev(g, bk, W{x, []}), h, e, q, xs)
    case 1n+g F{S.Mat{k, h, m}, e, Con{S.Arg{q, x}, xs}}:
      f.mat(ev(g, bk, W{x, []}), k, h, m, e, q, xs)
    case 1n+g F{t, e, xs}:
      EN{}

# t's weak head normal form, as far as n steps go
def wnf(+n: Nat, +bk: S.Book, +t: S.Tm) -> S.Tm:
  tm(ev(n, bk, W{t, []}), t)

# Conversion and fitting
# ----------------------

# two terms to compare
type TP is Data:
  TP{+a: S.Tm, +b: S.Tm}

def yes.if(c: Bool, ps: List<&2, TP>) -> Maybe<&2, List<&2, TP>>:
  match c:
    case True{}:
      Some{ps}
    case False{}:
      None{}

# The parts two weak heads must agree on: the parts of one form, in
# pairs; nothing where the forms differ. A + lambda agrees with a plain
# one.
def parts(a: S.Tm, +b: S.Tm) -> Maybe<&2, List<&2, TP>>:
  match a:
    case S.Var{i}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 0n), Nat.is_eq(i, T.cn(b))), [])
    case S.Ref{k}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 1n), Nat.is_eq(k, T.cn(b))), [])
    case S.Ann{x, A}:
      None{}
    case S.Let{q, v, f}:
      None{}
    case S.Typ{q}:
      yes.if(Nat.is_eq(T.tag(b), 4n), [TP{q, T.c1(b)}])
    case S.Min{x, y}:
      yes.if(Nat.is_eq(T.tag(b), 5n), [TP{x, T.c1(b)}, TP{y, T.c2(b)}])
    case S.All{q, A, B}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 6n), S.q.eq(q, T.cq(b))), [TP{A, T.c1(b)}, TP{B, T.c2(b)}])
    case S.Lam{q, f}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 7n), S.q.eq(S.q.lin(q), S.q.lin(T.cq(b)))), [TP{f, T.c1(b)}])
    case S.Ap{q, f, x}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))), [TP{f, T.c1(b)}, TP{x, T.c2(b)}])
    case S.Sig{q, A, B}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 9n), S.q.eq(q, T.cq(b))), [TP{A, T.c1(b)}, TP{B, T.c2(b)}])
    case S.Tup{q, x, y}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 10n), S.q.eq(q, T.cq(b))), [TP{x, T.c1(b)}, TP{y, T.c2(b)}])
    case S.Prj{h}:
      yes.if(Nat.is_eq(T.tag(b), 11n), [TP{h, T.c1(b)}])
    case S.Enu{ks}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 12n), nats.eq(ks, ce(b))), [])
    case S.Lab{k}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 13n), Nat.is_eq(k, T.cn(b))), [])
    case S.Mat{k, h, m}:
      yes.if(Bool.and(Nat.is_eq(T.tag(b), 14n), Nat.is_eq(k, T.cn(b))), [TP{h, T.c1(b)}, TP{m, T.c2(b)}])
    case S.Efq{}:
      yes.if(Nat.is_eq(T.tag(b), 15n), [])
    case S.Eql{x, y, A}:
      yes.if(Nat.is_eq(T.tag(b), 16n), [TP{x, T.c1(b)}, TP{y, T.c2(b)}, TP{A, T.c3(b)}])
    case S.Rfl{}:
      yes.if(Nat.is_eq(T.tag(b), 17n), [])
    case S.Rwt{e, P, f}:
      yes.if(Nat.is_eq(T.tag(b), 18n), [TP{e, T.c1(b)}, TP{P, T.c2(b)}, TP{f, T.c3(b)}])

def calls.go(c: Bool, r: Maybe<&2, List<&2, TP>>, x: S.Tm, y: S.Tm) -> Maybe<&2, List<&2, TP>>:
  match c r:
    case True{} Some{ps}:
      Some{TP{x, y} <> ps}
    case True{} None{}:
      None{}
    case False{} o:
      None{}

# a type former under lambdas: a datatype's body, or a function type's
def fm(v: S.Tm) -> Bool:
  match v:
    case S.Lam{q, f}:
      fm(f)
    case S.Typ{q}:
      True{}
    case S.All{q, A, B}:
      True{}
    case S.Sig{q, A, B}:
      True{}
    case S.Enu{ks}:
      True{}
    case S.Eql{x, y, A}:
      True{}
    case o:
      False{}

# the def is a type: its body is a type former
def tyd(d: Maybe<&2, S.Def>) -> Bool:
  match d:
    case Some{S.Def{A, v}}:
      fm(v)
    case None{}:
      False{}

# Two calls of one def that is a type, on as many arguments at the same
# quantities: their arguments, in pairs. Where each pair converts the
# calls do, with no unfolding. (A datatype is a def, and one that names
# itself would unfold for ever. A def that computes is not tried this
# way: where its arguments differ it is unfolded, once.)
def calls(+bk: S.Book, a: S.Tm, +b: S.Tm) -> Maybe<&2, List<&2, TP>>:
  match a:
    case S.Ap{q, f, x}:
      calls.go(Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))), calls(bk, f, T.c1(b)), x, T.c2(b))
    case S.Ref{k}:
      yes.if(Bool.and(tyd(List.get(&2, S.Def, bk, k)), Bool.and(Nat.is_eq(T.tag(b), 1n), Nat.is_eq(k, T.cn(b)))), [])
    case o:
      None{}

# t is the label k
def lab.is(t: S.Tm, k: Nat) -> Bool:
  match t:
    case S.Lab{j}:
      Nat.is_eq(j, k)
    case o:
      False{}

# CV: a and b convert: they are one text, or calls of one def on
# arguments that convert, or their weak heads agree and
# each pair of parts converts (CL).
# QG: the quantity g is at least h: 2n is the top, 0n and 1n the bottom,
# a meet on the left needs both sides, on the right either.
# FT: U fits T: both kinds, U's quantity at least T's; both sets of
# labels, U's among T's; both function types at one quantity, T's domain
# fitting U's and U's codomain T's; else they convert.
# CV1, CV2, CLk, QA, QB, FA, FTy, FEn, FAl: the rest of one of those.
type CO is Data:
  CV{+a: S.Tm, +b: S.Tm}
  CV1{+c: Bool, +a: S.Tm, +b: S.Tm}
  CV2{+c: Bool, +a: S.Tm, +b: S.Tm}
  CL{+m: Maybe<&2, List<&2, TP>>}
  CLk{+c: Bool, +r: List<&2, TP>}
  QG{+g: S.Tm, +h: S.Tm}
  QA{+g: S.Tm, +h: S.Tm}
  QB{+g: S.Tm, +h: S.Tm}
  FT{+U: S.Tm, +A: S.Tm}
  FA{+U: S.Tm, +A: S.Tm}
  FTy{+q: S.Tm, +A: S.Tm}
  FEn{+ks: List<&2, Nat>, +A: S.Tm}
  FAl{+q: S.Q, +D: S.Tm, +B: S.Tm, +A: S.Tm}

def cv(+f: Nat, +bk: S.Book, +op: CO) -> Bool:
  match f op:
    case 0n o:
      False{}
    case 1n+g CV{a, b}:
      cv(g, bk, CV1{teq(a, b), a, b})
    case 1n+g CV1{True{}, a, b}:
      True{}
    case 1n+g CV1{False{}, a, b}:
      cv(g, bk, CV2{cv(g, bk, CL{calls(bk, a, b)}), a, b})
    case 1n+g CV2{True{}, a, b}:
      True{}
    case 1n+g CV2{False{}, a, b}:
      cv(g, bk, CL{parts(wnf(g, bk, a), wnf(g, bk, b))})
    case 1n+g CL{None{}}:
      False{}
    case 1n+g CL{Some{Nil{}}}:
      True{}
    case 1n+g CL{Some{Con{TP{x, y}, r}}}:
      cv(g, bk, CLk{cv(g, bk, CV{x, y}), r})
    case 1n+g CLk{True{}, r}:
      cv(g, bk, CL{Some{r}})
    case 1n+g CLk{False{}, r}:
      False{}
    case 1n+g QG{q, h}:
      cv(g, bk, QA{wnf(g, bk, q), h})
    case 1n+g QA{S.Min{a, b}, h}:
      Bool.and(cv(g, bk, QG{a, h}), cv(g, bk, QG{b, h}))
    case 1n+g QA{q, h}:
      cv(g, bk, QB{q, wnf(g, bk, h)})
    case 1n+g QB{q, S.Min{a, b}}:
      Bool.or(cv(g, bk, QG{q, a}), cv(g, bk, QG{q, b}))
    case 1n+g QB{q, h}:
      Bool.or(lab.is(q, 2n), Bool.or(lab.is(h, 0n), Bool.or(lab.is(h, 1n), cv(g, bk, CV{q, h}))))
    case 1n+g FT{U, A}:
      cv(g, bk, FA{wnf(g, bk, U), A})
    case 1n+g FA{S.Typ{q}, A}:
      cv(g, bk, FTy{q, wnf(g, bk, A)})
    case 1n+g FA{S.Enu{ks}, A}:
      cv(g, bk, FEn{ks, wnf(g, bk, A)})
    case 1n+g FA{S.All{q, D, B}, A}:
      cv(g, bk, FAl{q, D, B, wnf(g, bk, A)})
    case 1n+g FA{U, A}:
      cv(g, bk, CV{U, A})
    case 1n+g FTy{q, S.Typ{h}}:
      cv(g, bk, QG{q, h})
    case 1n+g FTy{q, A}:
      cv(g, bk, CV{S.Typ{q}, A})
    case 1n+g FEn{ks, S.Enu{js}}:
      S.within(ks, js)
    case 1n+g FEn{ks, A}:
      cv(g, bk, CV{S.Enu{ks}, A})
    case 1n+g FAl{q, D, B, S.All{p, C, E}}:
      Bool.and(S.q.eq(q, p), Bool.and(cv(g, bk, FT{C, D}), cv(g, bk, FT{B, E})))
    case 1n+g FAl{q, D, B, A}:
      cv(g, bk, CV{S.All{q, D, B}, A})

# The rules
# ---------

# what a rule answers: yes (an inference: with the type), or no
type KR is Data:
  KY{+A: S.Tm}
  KN{}

def yes(c: Bool) -> KR:
  match c:
    case True{}:
      KY{S.Rfl{}}
    case False{}:
      KN{}

def both(r1: KR, r2: KR, A: S.Tm) -> KR:
  match r1 r2:
    case KY{a} KY{b}:
      KY{A}
    case KY{a} KN{}:
      KN{}
    case KN{} r:
      KN{}

def and3(c: Bool, r1: KR, r2: KR) -> KR:
  match c:
    case True{}:
      both(r1, r2, S.Rfl{})
    case False{}:
      KN{}

def both3(r1: KR, r2: KR, r3: KR, A: S.Tm) -> KR:
  match r1:
    case KY{a}:
      both(r2, r3, A)
    case KN{}:
      KN{}

def var.ty(d: Maybe<&2, S.Tm>, i: Nat) -> KR:
  match d:
    case Some{D}:
      KY{S.shift(D, 0n, 1n+i)}
    case None{}:
      KN{}

def ref.ty(d: Maybe<&2, S.Def>) -> KR:
  match d:
    case Some{S.Def{D, v}}:
      KY{D}
    case None{}:
      KN{}

# a pair's type, where its fields' types are inferred: the pair type
# whose second does not depend on the first
def tup.ty(q: S.Q, r1: KR, r2: KR) -> KR:
  match r1 r2:
    case KY{X} KY{Y}:
      KY{S.Sig{q, X, S.shift(Y, 0n, 1n)}}
    case KY{X} KN{}:
      KN{}
    case KN{} r:
      KN{}

# a let's type, where its body's is inferred: the body's, at the value
def let.ty(rk: KR, rb: KR, v: S.Tm) -> KR:
  match rk rb:
    case KY{k} KY{Y}:
      KY{S.inst(Y, v)}
    case KY{k} KN{}:
      KN{}
    case KN{} r:
      KN{}

# an inferred type, in weak head normal form
def wn(+n: Nat, +bk: S.Book, r: KR) -> KR:
  match r:
    case KY{U}:
      KY{wnf(n, bk, U)}
    case KN{}:
      KN{}

# what is inferred fits what is asked
def fb(+n: Nat, +bk: S.Book, r: KR, A: S.Tm) -> KR:
  match r:
    case KY{U}:
      yes(cv(n, bk, FT{U, A}))
    case KN{}:
      KN{}

def arg.if(c: Bool, x: S.Tm, A: S.Tm) -> S.Tm:
  match c:
    case True{}:
      S.Ann{x, A}
    case False{}:
      x

# an argument as it enters a type: a lambda or a match goes annotated, so
# its calls infer
def arg(+x: S.Tm, A: S.Tm) -> S.Tm:
  arg.if(S.takes(x), x, A)

def ap.out(c: Bool, r: KR, B: S.Tm) -> KR:
  match c r:
    case True{} KY{o}:
      KY{B}
    case True{} KN{}:
      KN{}
    case False{} r2:
      KN{}

# the type whose kind must be Data where the binder is +, else a type
# whose kind is
def on2(q: S.Q, D: S.Tm) -> S.Tm:
  match q:
    case S.Q0{}:
      S.Enu{[]}
    case S.Q1{}:
      S.Enu{[]}
    case S.Q2{}:
      D

# a function type's domain, in weak head normal form
def dw(+n: Nat, +bk: S.Book, A: S.Tm) -> S.Tm:
  match A:
    case S.All{q, D, P}:
      S.All{q, wnf(n, bk, D), P}
    case o:
      o

# The substitution that moves variable i to 0 under a new binder: j below
# i goes to j + 1, i to 0, j above i to j + 1.
def pick.ts(i: Nat, +j: Nat) -> List<&2, S.Tm>:
  match i:
    case 0n:
      [S.Var{0n}]
    case 1n+p:
      S.Var{j} <> pick.ts(p, 1n+j)

def pick(+i: Nat) -> S.Sb:
  S.Sb{pick.ts(i, 1n), 1n+1n+i}

# TI: t's type, inferred. TW: the same, in weak head normal form.
# TC: t checks against A. TD: the same, A in weak head normal form.
# TAp, TLi, TLe, TLe2, TRw, TEl, TEn, TEn2: the rest of a rule.
type TO is Data:
  TI{+c: List<&2, S.Tm>, +t: S.Tm}
  TW{+c: List<&2, S.Tm>, +t: S.Tm}
  TC{+c: List<&2, S.Tm>, +t: S.Tm, +A: S.Tm}
  TD{+c: List<&2, S.Tm>, +t: S.Tm, +A: S.Tm}
  TAp{+c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +x: S.Tm, +r: KR}
  TLi{+c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, +r: KR}
  TLe{+c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, +A: S.Tm, +r: KR}
  TLe2{+c: List<&2, S.Tm>, +q: S.Q, +v: S.Tm, +b: S.Tm, +A: S.Tm, +V: S.Tm, +rk: KR, +rb: KR}
  TRw{+c: List<&2, S.Tm>, +e: S.Tm, +P: S.Tm, +b: S.Tm, +A: S.Tm, +r: KR}
  TEl{+tk: Bool, +c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +i: Nat, +A: S.Tm, +d: Maybe<&2, S.Tm>}
  TEn{+tk: Bool, +c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +x: S.Tm, +A: S.Tm}
  TEn2{+c: List<&2, S.Tm>, +q: S.Q, +a: S.Tm, +x: S.Tm, +A: S.Tm, +r: KR}

def tc(+f: Nat, +bk: S.Book, +op: TO) -> KR:
  match f op:
    case 0n o:
      KN{}
    case 1n+g TI{c, S.Var{i}}:
      var.ty(List.get(&2, S.Tm, c, i), i)
    case 1n+g TI{c, S.Ref{k}}:
      ref.ty(List.get(&2, S.Def, bk, k))
    case 1n+g TI{c, S.Ann{x, A}}:
      both(tc(g, bk, TC{c, A, S.T1()}), tc(g, bk, TC{c, x, A}), A)
    case 1n+g TI{c, S.Typ{q}}:
      both(tc(g, bk, TC{c, q, S.Enu{S.QS()}}), KY{S.Rfl{}}, S.T1())
    case 1n+g TI{c, S.Min{a, b}}:
      both(tc(g, bk, TC{c, a, S.Enu{S.QS()}}), tc(g, bk, TC{c, b, S.Enu{S.QS()}}), S.Enu{S.QS()})
    case 1n+g TI{c, S.All{q, A, B}}:
      both(tc(g, bk, TC{c, A, S.kindof(q, S.T1())}), tc(g, bk, TC{A <> c, B, S.T1()}), S.T1())
    case 1n+g TI{c, S.Ap{q, a, x}}:
      tc(g, bk, TAp{c, q, a, x, tc(g, bk, TW{c, a})})
    case 1n+g TI{c, S.Tup{q, a, b}}:
      tup.ty(q, tc(g, bk, TI{c, a}), tc(g, bk, TI{c, b}))
    case 1n+g TI{c, S.Lab{k}}:
      KY{S.Enu{[k]}}
    case 1n+g TI{c, S.Let{q, v, b}}:
      tc(g, bk, TLi{c, q, v, b, tc(g, bk, TI{c, v})})
    case 1n+g TI{c, S.Enu{ks}}:
      KY{S.T2()}
    case 1n+g TI{c, S.Eql{a, b, A}}:
      both3(tc(g, bk, TC{c, A, S.T1()}), tc(g, bk, TC{c, a, A}), tc(g, bk, TC{c, b, A}), S.T2())
    case 1n+g TI{c, t}:
      KN{}
    case 1n+g TW{c, t}:
      wn(g, bk, tc(g, bk, TI{c, t}))
    case 1n+g TAp{c, q, a, x, KY{S.All{p, A, B}}}:
      ap.out(S.q.eq(p, q), tc(g, bk, TC{c, x, A}), S.inst(B, arg(x, A)))
    case 1n+g TAp{c, q, a, x, r}:
      KN{}
    case 1n+g TC{c, S.Let{q, v, b}, A}:
      tc(g, bk, TLe{c, q, v, b, A, tc(g, bk, TI{c, v})})
    case 1n+g TC{c, S.Lam{q, b}, A}:
      tc(g, bk, TD{c, S.Lam{q, b}, wnf(g, bk, A)})
    case 1n+g TC{c, S.Sig{q, D, B}, A}:
      tc(g, bk, TD{c, S.Sig{q, D, B}, wnf(g, bk, A)})
    case 1n+g TC{c, S.Tup{q, a, b}, A}:
      tc(g, bk, TD{c, S.Tup{q, a, b}, wnf(g, bk, A)})
    case 1n+g TC{c, S.Lab{k}, A}:
      tc(g, bk, TD{c, S.Lab{k}, wnf(g, bk, A)})
    case 1n+g TC{c, S.Rfl{}, A}:
      tc(g, bk, TD{c, S.Rfl{}, wnf(g, bk, A)})
    case 1n+g TC{c, S.Prj{h}, A}:
      tc(g, bk, TD{c, S.Prj{h}, dw(g, bk, wnf(g, bk, A))})
    case 1n+g TC{c, S.Mat{k, h, m}, A}:
      tc(g, bk, TD{c, S.Mat{k, h, m}, dw(g, bk, wnf(g, bk, A))})
    case 1n+g TC{c, S.Efq{}, A}:
      tc(g, bk, TD{c, S.Efq{}, dw(g, bk, wnf(g, bk, A))})
    case 1n+g TC{c, S.Rwt{e, P, b}, A}:
      tc(g, bk, TRw{c, e, P, b, A, tc(g, bk, TW{c, e})})
    case 1n+g TC{c, S.Ap{q, a, S.Var{i}}, A}:
      tc(g, bk, TEl{S.takes(S.head(a)), c, q, a, i, A, List.get(&2, S.Tm, c, i)})
    case 1n+g TC{c, S.Ap{q, a, x}, A}:
      tc(g, bk, TEn{S.takes(S.head(a)), c, q, a, x, A})
    case 1n+g TC{c, t, A}:
      fb(g, bk, tc(g, bk, TI{c, t}), A)
    case 1n+g TD{c, S.Lam{q, b}, S.All{p, D, B}}:
      and3(S.same(S.q.live(p), S.q.live(q)), tc(g, bk, TC{c, on2(q, D), S.T2()}), tc(g, bk, TC{D <> c, b, B}))
    case 1n+g TD{c, S.Sig{q, D, B}, S.Typ{k}}:
      both(tc(g, bk, TC{c, D, S.kindof(q, S.Typ{k})}), tc(g, bk, TC{D <> c, B, S.Typ{S.shift(k, 0n, 1n)}}), S.Rfl{})
    case 1n+g TD{c, S.Tup{q, a, b}, S.Sig{p, D, B}}:
      and3(S.q.eq(p, q), tc(g, bk, TC{c, a, D}), tc(g, bk, TC{c, b, S.inst(B, a)}))
    case 1n+g TD{c, S.Lab{k}, S.Enu{ks}}:
      yes(S.mem(ks, k))
    case 1n+g TD{c, S.Prj{h}, S.All{q, S.Sig{r, D, B}, P}}:
      and3(S.q.live(q), tc(g, bk, TC{c, h, S.All{S.q.fld(r, q), D, S.All{q, B, S.sub(P, S.sb.tup(r))}}}), KY{S.Rfl{}})
    case 1n+g TD{c, S.Mat{k, h, m}, S.All{q, S.Enu{ks}, P}}:
      and3(Bool.and(S.q.live(q), S.mem(ks, k)), tc(g, bk, TC{c, h, S.inst(P, S.Lab{k})}), tc(g, bk, TC{c, m, S.All{q, S.Enu{S.del(ks, k)}, P}}))
    case 1n+g TD{c, S.Efq{}, S.All{q, S.Enu{Nil{}}, P}}:
      yes(S.q.live(q))
    case 1n+g TD{c, S.Rfl{}, S.Eql{a, b, A}}:
      yes(cv(g, bk, CV{a, b}))
    case 1n+g TD{c, t, A}:
      KN{}
    case 1n+g TLi{c, q, v, b, KY{V}}:
      let.ty(tc(g, bk, TC{c, on2(q, V), S.T2()}), tc(g, bk, TI{V <> c, b}), v)
    case 1n+g TLi{c, q, v, b, KN{}}:
      KN{}
    case 1n+g TLe{c, q, v, b, A, KY{V}}:
      tc(g, bk, TLe2{c, q, v, b, A, V, tc(g, bk, TC{c, on2(q, V), S.T2()}), tc(g, bk, TC{V <> c, b, S.shift(A, 0n, 1n)})})
    case 1n+g TLe{c, q, v, b, A, KN{}}:
      KN{}
    case 1n+g TLe2{c, q, v, b, A, V, KY{k}, KY{o}}:
      KY{S.Rfl{}}
    case 1n+g TLe2{c, q, v, b, A, V, KY{k}, KN{}}:
      tc(g, bk, TC{c, S.inst(b, v), A})
    case 1n+g TLe2{c, q, v, b, A, V, KN{}, rb}:
      KN{}
    case 1n+g TRw{c, e, P, b, A, KY{S.Eql{x, y, X}}}:
      and3(cv(g, bk, FT{S.inst(S.inst(P, S.shift(e, 0n, 1n)), y), A}), tc(g, bk, TC{S.Eql{S.shift(x, 0n, 1n), S.Var{0n}, S.shift(X, 0n, 1n)} <> X <> c, P, S.T1()}), tc(g, bk, TC{c, b, S.inst(S.inst(P, S.Rfl{}), x)}))
    case 1n+g TRw{c, e, P, b, A, r}:
      KN{}
    case 1n+g TEl{True{}, c, q, a, i, A, Some{D}}:
      and3(teq(S.inst(S.sub(A, pick(i)), S.Var{i}), A), tc(g, bk, TC{c, a, S.All{q, S.shift(D, 0n, 1n+i), S.sub(A, pick(i))}}), KY{S.Rfl{}})
    case 1n+g TEl{True{}, c, q, a, i, A, None{}}:
      KN{}
    case 1n+g TEl{False{}, c, q, a, i, A, d}:
      fb(g, bk, tc(g, bk, TI{c, S.Ap{q, a, S.Var{i}}}), A)
    case 1n+g TEn{True{}, c, q, a, x, A}:
      tc(g, bk, TEn2{c, q, a, x, A, tc(g, bk, TI{c, x})})
    case 1n+g TEn{False{}, c, q, a, x, A}:
      fb(g, bk, tc(g, bk, TI{c, S.Ap{q, a, x}}), A)
    case 1n+g TEn2{c, q, a, x, A, KY{X}}:
      both(tc(g, bk, TC{c, a, S.All{q, X, S.shift(A, 0n, 1n)}}), KY{S.Rfl{}}, S.Rfl{})
    case 1n+g TEn2{c, q, a, x, A, KN{}}:
      KN{}

# The book
# --------

# the steps a rule may go down
def fuel() -> Nat:
  65536n

def ok(r: KR) -> Bool:
  match r:
    case KY{A}:
      True{}
    case KN{}:
      False{}

# a def's type is a type, and its body has it
def def.ok(+bk: S.Book, d: S.Def) -> Bool:
  match d:
    case S.Def{+A, +v}:
      Bool.and(ok(tc(fuel(), bk, TC{[], A, S.T1()})), ok(tc(fuel(), bk, TC{[], v, A})))

def defs.ok(+bk: S.Book, ds: List<&2, S.Def>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, r}:
      Bool.and(def.ok(bk, d), defs.ok(bk, r))

# every body is closed: the machine unfolds a def only as the calculus
# does, and the calculus unfolds closed bodies
def closed(ds: List<&2, S.Def>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{S.Def{A, +v}, r}:
      Bool.and(teq(S.shift(v, 0n, 1n), v), closed(r))

# The kernel accepts bk.
def book(+bk: S.Book) -> Bool:
  Bool.and(closed(bk), defs.ok(bk, bk))
