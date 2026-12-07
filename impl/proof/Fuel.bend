import Base
import ../../Spec.bend as S
import ./Logic.bend as G

# LAW (fuel): a value is its own next, so more steps change nothing.
# LAW (lanes.span): a run's time is its span and something more.

def NoTm(m: Maybe<&2, S.Tm>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{d}:
      Empty

def eval.val(+p: Bool, n: Nat, +bk: S.Book, +t: S.Tm, +e: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.eval(p, n, bk, t) == Some{t} : Maybe<&2, S.Tm>}:
  match n:
    case 0n:
      %Equal.sym(Bool, S.val(t, False{}, bk), True{}, e) : {S.done(_, t) == Some{t} : Maybe<&2, S.Tm>}
      {==}
    case 1n+m:
      %Equal.sym(Bool, S.val(t, False{}, bk), True{}, e) : {S.eval(p, m, bk, S.next.go(_, S.step(t, p, bk), t)) == Some{t} : Maybe<&2, S.Tm>}
      eval.val(p, m, bk, t, e)

def fuel.zero(+p: Bool, +m: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, b: Bool, +eb: {S.val(t, False{}, bk) == b : Bool}, h: {S.done(b, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(p, Nat.add(m, 0n), bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match b:
    case True{}:
      %h : {S.eval(p, Nat.add(m, 0n), bk, t) == _ : Maybe<&2, S.Tm>}
      %Equal.sym(Nat, Nat.add(m, 0n), m, G.add.zero(m)) : {S.eval(p, _, bk, t) == Some{t} : Maybe<&2, S.Tm>}
      eval.val(p, m, bk, t, eb)
    case False{}:
      Empty.absurd({S.eval(p, Nat.add(m, 0n), bk, t) == Some{v} : Maybe<&2, S.Tm>}, (%h : NoTm(_); Unit{}))

def fuel(+p: Bool, n: Nat, +m: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, h: {S.eval(p, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(p, Nat.add(m, n), bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match n:
    case 0n:
      fuel.zero(p, m, bk, t, v, S.val(t, False{}, bk), {==}, h)
    case 1n+k:
      %Equal.sym(Nat, Nat.add(m, 1n+k), 1n+Nat.add(m, k), G.add.succ(m, k)) : {S.eval(p, _, bk, t) == Some{v} : Maybe<&2, S.Tm>}
      fuel(p, k, m, bk, S.next(p, bk, t), v, h)

def lanes.span(k: Nat, r: S.Run) -> {Nat.is_le(S.span(r), S.time(k, r)) == True{} : Bool}:
  match r:
    case S.Run{o, w, s}:
      G.le.add(s, Nat.div(Nat.sub(w, s), 1n+k))
