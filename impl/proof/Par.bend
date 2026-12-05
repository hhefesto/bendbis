import Base
import ../../Spec.bend as S

# Lemmas on the calculus's reduction: Par is reflexive, Pars is a path.

def q.refl(q: S.Q) -> {Bool.or(S.q.eq(q, q), S.q.eq(q, S.q.lin(q))) == True{} : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

# Every term steps to itself: the step with no redex.
def refl(-bk: S.Book, +t: S.Tm) -> S.Par<bk, t, t>:
  match t:
    case S.Var{i}:
      S.Par.var{i, {==}, {==}}
    case S.Ref{k}:
      S.Par.ref{k, {==}, {==}}
    case S.Ann{x, T}:
      S.Par.ann{x, x, T, T, refl(bk, x), refl(bk, T), {==}, {==}}
    case S.Let{q, v, f}:
      S.Par.let{q, v, v, f, f, refl(bk, v), refl(bk, f), {==}, {==}}
    case S.Typ{q}:
      S.Par.typ{q, q, refl(bk, q), {==}, {==}}
    case S.Min{a, b}:
      S.Par.min{a, a, b, b, refl(bk, a), refl(bk, b), {==}, {==}}
    case S.All{q, A, B}:
      S.Par.all{q, A, A, B, B, refl(bk, A), refl(bk, B), {==}, {==}}
    case S.Lam{q, f}:
      S.Par.lam{q, q, f, f, refl(bk, f), q.refl(q), {==}, {==}}
    case S.Ap{q, f, x}:
      S.Par.ap{q, f, f, x, x, refl(bk, f), refl(bk, x), {==}, {==}}
    case S.Sig{q, A, B}:
      S.Par.sig{q, A, A, B, B, refl(bk, A), refl(bk, B), {==}, {==}}
    case S.Tup{q, a, b}:
      S.Par.tup{q, a, a, b, b, refl(bk, a), refl(bk, b), {==}, {==}}
    case S.Prj{h}:
      S.Par.prj{h, h, refl(bk, h), {==}, {==}}
    case S.Enu{ks}:
      S.Par.enu{ks, {==}, {==}}
    case S.Lab{k}:
      S.Par.lab{k, {==}, {==}}
    case S.Mat{k, h, m}:
      S.Par.mat{k, h, h, m, m, refl(bk, h), refl(bk, m), {==}, {==}}
    case S.Efq{}:
      S.Par.efq{{==}, {==}}
    case S.Eql{a, b, T}:
      S.Par.eql{a, a, b, b, T, T, refl(bk, a), refl(bk, b), refl(bk, T), {==}, {==}}
    case S.Rfl{}:
      S.Par.rfl{{==}, {==}}
    case S.Rwt{e, P, f}:
      S.Par.rwt{e, e, P, P, f, f, refl(bk, e), refl(bk, P), refl(bk, f), {==}, {==}}

# One step is a path, and a path of one step is a conversion.
def one(-bk: S.Book, -t: S.Tm, +u: S.Tm, p: S.Par<bk, t, u>) -> S.Pars<bk, t, u>:
  S.Pars.step{u, p, S.Pars.refl{{==}}}

def conv(-bk: S.Book, -t: S.Tm, +u: S.Tm, p: S.Par<bk, t, u>) -> S.Conv<bk, t, u>:
  S.Conv{u, one(bk, t, u, p), S.Pars.refl{{==}}}
