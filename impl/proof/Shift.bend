import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Tm.bend as T

# Shifting, on variables first: where a variable goes is a function of
# numbers (sh), and what is true of shifts of terms is true of it.

# where variable i goes when the variables from c on move up by k
def sh(c: Nat, i: Nat, k: Nat) -> Nat:
  match c i:
    case 0n j:
      Nat.add(j, k)
    case 1n+d 0n:
      0n
    case 1n+d 1n+j:
      1n+sh(d, j, k)

# the next variable
def vsuc(t: S.Tm) -> S.Tm:
  match t:
    case S.Var{j}:
      S.Var{1n+j}
    case o:
      o

def sv.suc(b: Bool, -i: Nat, -k: Nat) -> {S.shift.var(b, 1n+i, k) == vsuc(S.shift.var(b, i, k)) : S.Tm}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a shifted variable is the variable sh says
def shv(+c: Nat, +i: Nat, -k: Nat) -> {S.shift(S.Var{i}, c, k) == S.Var{sh(c, i, k)} : S.Tm}:
  match c i:
    case 0n j:
      %Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, N.lt0(j)) : {S.shift.var(_, j, k) == S.Var{Nat.add(j, k)} : S.Tm}
      {==}
    case 1n+d 0n:
      {==}
    case 1n+d 1n+j:
      Equal.trans(S.Tm, S.shift.var(Nat.is_lt(j, d), 1n+j, k), vsuc(S.shift.var(Nat.is_lt(j, d), j, k)), S.Var{1n+sh(d, j, k)},
        sv.suc(Nat.is_lt(j, d), j, k),
        Equal.cong(S.Tm, S.Tm, x => vsuc(x), S.shift(S.Var{j}, d, k), S.Var{sh(d, j, k)}, shv(d, j, k)))

def vsh(+c: Nat, +i: Nat, -k: Nat) -> {S.Var{sh(c, i, k)} == S.shift(S.Var{i}, c, k) : S.Tm}:
  Equal.sym(S.Tm, S.shift(S.Var{i}, c, k), S.Var{sh(c, i, k)}, shv(c, i, k))

# one up, from 0: the next variable
def sv1(+j: Nat) -> {S.shift(S.Var{j}, 0n, 1n) == S.Var{1n+j} : S.Tm}:
  %N.add1(j) : {S.shift(S.Var{j}, 0n, 1n) == S.Var{_} : S.Tm}
  shv(0n, j, 1n)

# Two shifts by one, the lower one at d and the upper c above it, in
# either order: on numbers,
def s1n(+d: Nat, +i: Nat, +c: Nat) -> {sh(d, sh(Nat.add(d, c), i, 1n), 1n) == sh(1n+Nat.add(d, c), sh(d, i, 1n), 1n) : Nat}:
  match d i:
    case 0n j:
      %Equal.sym(Nat, Nat.add(j, 1n), 1n+j, N.add1(j)) : {Nat.add(sh(c, j, 1n), 1n) == sh(1n+c, _, 1n) : Nat}
      N.add1(sh(c, j, 1n))
    case 1n+e 0n:
      {==}
    case 1n+e 1n+j:
      N.cong.suc(sh(e, sh(Nat.add(e, c), j, 1n), 1n), sh(1n+Nat.add(e, c), sh(e, j, 1n), 1n), s1n(e, j, c))

# and on terms.
def s1.l(x: S.Tm, +d: Nat, c: Nat) -> S.Tm:
  S.shift(S.shift(x, Nat.add(d, c), 1n), d, 1n)

def s1.r(x: S.Tm, +d: Nat, c: Nat) -> S.Tm:
  S.shift(S.shift(x, d, 1n), 1n+Nat.add(d, c), 1n)

def s1.var(+i: Nat, +d: Nat, +c: Nat) -> {s1.l(S.Var{i}, d, c) == s1.r(S.Var{i}, d, c) : S.Tm}:
  %vsh(Nat.add(d, c), i, 1n) : {S.shift(_, d, 1n) == s1.r(S.Var{i}, d, c) : S.Tm}
  %vsh(d, i, 1n) : {S.shift(S.Var{sh(Nat.add(d, c), i, 1n)}, d, 1n) == S.shift(_, 1n+Nat.add(d, c), 1n) : S.Tm}
  %vsh(d, sh(Nat.add(d, c), i, 1n), 1n) : {_ == S.shift(S.Var{sh(d, i, 1n)}, 1n+Nat.add(d, c), 1n) : S.Tm}
  %vsh(1n+Nat.add(d, c), sh(d, i, 1n), 1n) : {S.Var{sh(d, sh(Nat.add(d, c), i, 1n), 1n)} == _ : S.Tm}
  T.e.var(sh(d, sh(Nat.add(d, c), i, 1n), 1n), sh(1n+Nat.add(d, c), sh(d, i, 1n), 1n), s1n(d, i, c))

def s1(+x: S.Tm, +d: Nat, +c: Nat) -> {s1.l(x, d, c) == s1.r(x, d, c) : S.Tm}:
  match x:
    case S.Var{i}:
      s1.var(i, d, c)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1(ta, d, c), s1(tb, d, c))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, 1n+d, c), s1.r(tb, 1n+d, c), s1(ta, d, c), s1(tb, 1n+d, c))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, s1.l(ta, d, c), s1.r(ta, d, c), s1(ta, d, c))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1(ta, d, c), s1(tb, d, c))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, 1n+d, c), s1.r(tb, 1n+d, c), s1(ta, d, c), s1(tb, 1n+d, c))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, s1.l(ta, 1n+d, c), s1.r(ta, 1n+d, c), s1(ta, 1n+d, c))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1(ta, d, c), s1(tb, d, c))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, 1n+d, c), s1.r(tb, 1n+d, c), s1(ta, d, c), s1(tb, 1n+d, c))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1(ta, d, c), s1(tb, d, c))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, s1.l(ta, d, c), s1.r(ta, d, c), s1(ta, d, c))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1(ta, d, c), s1(tb, d, c))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, d, c), s1.r(tb, d, c), s1.l(tc, d, c), s1.r(tc, d, c), s1(ta, d, c), s1(tb, d, c), s1(tc, d, c))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, s1.l(ta, d, c), s1.r(ta, d, c), s1.l(tb, 1n+1n+d, c), s1.r(tb, 1n+1n+d, c), s1.l(tc, d, c), s1.r(tc, d, c), s1(ta, d, c), s1(tb, 1n+1n+d, c), s1(tc, d, c))
