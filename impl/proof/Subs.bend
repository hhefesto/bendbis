import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U
import ./Inst.bend as I

# More on shifts and substitutions, for typing: a shift by k and then by
# one is a shift by k + 1 (sa); the substitution of nothing changes
# nothing (sid); and the motive of a pair match goes under a substitution
# (tup.sub) and is instantiated field by field (split.inst).

# A shift by k, then by one, from the same place: on numbers,
def sa.n(+c: Nat, +i: Nat, +k: Nat) -> {H.sh(c, H.sh(c, i, k), 1n) == H.sh(c, i, 1n+k) : Nat}:
  match c i:
    case 0n j:
      Equal.trans(Nat, Nat.add(Nat.add(j, k), 1n), 1n+Nat.add(j, k), Nat.add(j, 1n+k), N.add1(Nat.add(j, k)), N.add.sucr(j, k))
    case 1n+d 0n:
      {==}
    case 1n+d 1n+j:
      N.cong.suc(H.sh(d, H.sh(d, j, k), 1n), H.sh(d, j, 1n+k), sa.n(d, j, k))

# and on terms.
def sa.l(t: S.Tm, +c: Nat, +k: Nat) -> S.Tm:
  S.shift(S.shift(t, c, k), c, 1n)

def sa.r(t: S.Tm, +c: Nat, +k: Nat) -> S.Tm:
  S.shift(t, c, 1n+k)

def sa.var(+i: Nat, +c: Nat, +k: Nat) -> {sa.l(S.Var{i}, c, k) == sa.r(S.Var{i}, c, k) : S.Tm}:
  %H.vsh(c, i, k) : {S.shift(_, c, 1n) == S.shift(S.Var{i}, c, 1n+k) : S.Tm}
  %H.vsh(c, H.sh(c, i, k), 1n) : {_ == S.shift(S.Var{i}, c, 1n+k) : S.Tm}
  %H.vsh(c, i, 1n+k) : {S.Var{H.sh(c, H.sh(c, i, k), 1n)} == _ : S.Tm}
  T.e.var(H.sh(c, H.sh(c, i, k), 1n), H.sh(c, i, 1n+k), sa.n(c, i, k))

def sa(+t: S.Tm, +c: Nat, +k: Nat) -> {sa.l(t, c, k) == sa.r(t, c, k) : S.Tm}:
  match t:
    case S.Var{i}:
      sa.var(i, c, k)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa(ta, c, k), sa(tb, c, k))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, 1n+c, k), sa.r(tb, 1n+c, k), sa(ta, c, k), sa(tb, 1n+c, k))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, sa.l(ta, c, k), sa.r(ta, c, k), sa(ta, c, k))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa(ta, c, k), sa(tb, c, k))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, 1n+c, k), sa.r(tb, 1n+c, k), sa(ta, c, k), sa(tb, 1n+c, k))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, sa.l(ta, 1n+c, k), sa.r(ta, 1n+c, k), sa(ta, 1n+c, k))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa(ta, c, k), sa(tb, c, k))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, 1n+c, k), sa.r(tb, 1n+c, k), sa(ta, c, k), sa(tb, 1n+c, k))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa(ta, c, k), sa(tb, c, k))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, sa.l(ta, c, k), sa.r(ta, c, k), sa(ta, c, k))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa(ta, c, k), sa(tb, c, k))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, c, k), sa.r(tb, c, k), sa.l(tc, c, k), sa.r(tc, c, k), sa(ta, c, k), sa(tb, c, k), sa(tc, c, k))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, sa.l(ta, c, k), sa.r(ta, c, k), sa.l(tb, 1n+1n+c, k), sa.r(tb, 1n+1n+c, k), sa.l(tc, c, k), sa.r(tc, c, k), sa(ta, c, k), sa(tb, 1n+1n+c, k), sa(tc, c, k))

# The substitution of nothing, by nothing: on a variable,
def sid.v(+d: Nat, +i: Nat) -> {S.sb.look(U.ups(d, S.Sb{[], 0n}), i) == S.Var{i} : S.Tm}:
  match d i:
    case 0n j:
      T.e.var(Nat.add(j, 0n), j, N.add0(j))
    case 1n+e 0n:
      U.up.z(U.ups(e, S.Sb{[], 0n}))
    case 1n+e 1n+j:
      Equal.trans(S.Tm,
        S.sb.look(S.sb.up(U.ups(e, S.Sb{[], 0n})), 1n+j),
        S.shift(S.sb.look(U.ups(e, S.Sb{[], 0n}), j), 0n, 1n),
        S.Var{1n+j},
        U.up.s(U.ups(e, S.Sb{[], 0n}), j),
        Equal.trans(S.Tm,
          S.shift(S.sb.look(U.ups(e, S.Sb{[], 0n}), j), 0n, 1n),
          S.shift(S.Var{j}, 0n, 1n),
          S.Var{1n+j},
          Equal.cong(S.Tm, S.Tm, x => S.shift(x, 0n, 1n), S.sb.look(U.ups(e, S.Sb{[], 0n}), j), S.Var{j}, sid.v(e, j)),
          H.sv1(j)))

def sid.l(t: S.Tm, +d: Nat) -> S.Tm:
  S.sub(t, U.ups(d, S.Sb{[], 0n}))

# and on a term.
def sid(+t: S.Tm, +d: Nat) -> {sid.l(t, d) == t : S.Tm}:
  match t:
    case S.Var{i}:
      sid.v(d, i)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid(ta, d), sid(tb, d))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, sid.l(ta, d), ta, sid.l(tb, 1n+d), tb, sid(ta, d), sid(tb, 1n+d))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, sid.l(ta, d), ta, sid(ta, d))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid(ta, d), sid(tb, d))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, sid.l(ta, d), ta, sid.l(tb, 1n+d), tb, sid(ta, d), sid(tb, 1n+d))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, sid.l(ta, 1n+d), ta, sid(ta, 1n+d))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid(ta, d), sid(tb, d))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, sid.l(ta, d), ta, sid.l(tb, 1n+d), tb, sid(ta, d), sid(tb, 1n+d))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid(ta, d), sid(tb, d))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, sid.l(ta, d), ta, sid(ta, d))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid(ta, d), sid(tb, d))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, sid.l(ta, d), ta, sid.l(tb, d), tb, sid.l(tc, d), tc, sid(ta, d), sid(tb, d), sid(tc, d))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, sid.l(ta, d), ta, sid.l(tb, 1n+1n+d), tb, sid.l(tc, d), tc, sid(ta, d), sid(tb, 1n+1n+d), sid(tc, d))

# One up from 0 is the substitution of nothing, one up; so is one up
# twice, two up; and a shifted term under a substitution of one term
# never meets it.
def sh1(+t: S.Tm) -> {S.sub(t, S.Sb{[], 1n}) == S.shift(t, 0n, 1n) : S.Tm}:
  I.rs(t, 0n)

def sh2(+t: S.Tm) -> {S.sub(t, S.Sb{[], 2n}) == S.shift(S.shift(t, 0n, 1n), 0n, 1n) : S.Tm}:
  %sh1(S.shift(t, 0n, 1n)) : {S.sub(t, S.Sb{[], 2n}) == _ : S.Tm}
  %sh1(t) : {S.sub(t, S.Sb{[], 2n}) == S.sub(_, S.Sb{[], 1n}) : S.Tm}
  U.cc(t, 0n, S.Sb{[], 1n}, S.Sb{[], 1n})

def past2(+t: S.Tm, +x: S.Tm) -> {S.sub(S.shift(t, 0n, 1n), S.Sb{[x], 2n}) == S.shift(S.shift(t, 0n, 1n), 0n, 1n) : S.Tm}:
  %sh2(t) : {S.sub(S.shift(t, 0n, 1n), S.Sb{[x], 2n}) == _ : S.Tm}
  %sh1(t) : {S.sub(_, S.Sb{[x], 2n}) == S.sub(t, S.Sb{[], 2n}) : S.Tm}
  Equal.sym(S.Tm, S.sub(t, S.Sb{[], 2n}), S.sub(S.sub(t, S.Sb{[], 1n}), S.Sb{[x], 2n}), U.cc(t, 0n, S.Sb{[], 1n}, S.Sb{[x], 2n}))

# The motive of a pair match
# --------------------------

# S.sb.tup(r) puts the pair of the two new variables for the motive's
# variable. Under a substitution lifted twice it is the substitution
# lifted once, then the pair: the two compositions are one list.
def cts.tup(ts: List<&2, S.Tm>, +n: Nat, +x: S.Tm) -> {S.sb.lift(S.sb.lift(ts)) == U.cts(S.sb.lift(ts), 1n+n, [x], 2n) : List<&2, S.Tm>}:
  match ts:
    case Nil{}:
      I.dropl.nil(n)
    case Con{+t, r}:
      U.e.con(S.shift(S.shift(t, 0n, 1n), 0n, 1n), S.sub(S.shift(t, 0n, 1n), S.Sb{[x], 2n}), S.sb.lift(S.sb.lift(r)), U.cts(S.sb.lift(r), 1n+n, [x], 2n),
        Equal.sym(S.Tm, S.sub(S.shift(t, 0n, 1n), S.Sb{[x], 2n}), S.shift(S.shift(t, 0n, 1n), 0n, 1n), past2(t, x)), cts.tup(r, n, x))

def cn2(n: Nat) -> {1n+1n+n == U.cn(n, [], 2n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      N.cong.suc(1n+1n+p, U.cn(p, [], 2n), cn2(p))

def tup.sub(+P: S.Tm, +r: S.Q, +s: S.Sb) -> {S.sub(S.sub(P, S.sb.tup(r)), S.sb.up(S.sb.up(s))) == S.sub(S.sub(P, S.sb.up(s)), S.sb.tup(r)) : S.Tm}:
  match s:
    case S.Sb{+ts, +n}:
      %U.cc(P, 0n, S.sb.tup(r), S.sb.up(S.sb.up(S.Sb{ts, n}))) : {_ == S.sub(S.sub(P, S.sb.up(S.Sb{ts, n})), S.sb.tup(r)) : S.Tm}
      %U.cc(P, 0n, S.sb.up(S.Sb{ts, n}), S.sb.tup(r)) : {S.sub(P, U.comp(S.sb.tup(r), S.sb.up(S.sb.up(S.Sb{ts, n})))) == _ : S.Tm}
      %cts.tup(ts, n, S.Tup{r, S.Var{1n}, S.Var{0n}}) : {S.sub(P, U.comp(S.sb.tup(r), S.sb.up(S.sb.up(S.Sb{ts, n})))) == S.sub(P, S.Sb{S.Tup{r, S.Var{1n}, S.Var{0n}} <> _, U.cn(n, [], 2n)}) : S.Tm}
      %cn2(n) : {S.sub(P, U.comp(S.sb.tup(r), S.sb.up(S.sb.up(S.Sb{ts, n})))) == S.sub(P, S.Sb{S.Tup{r, S.Var{1n}, S.Var{0n}} <> S.sb.lift(S.sb.lift(ts)), _}) : S.Tm}
      {==}

# The motive at the pair (a, b) is the motive of the pair match, its
# first variable a and then its second b.
def split.inst(+P: S.Tm, +r: S.Q, +a: S.Tm, +b: S.Tm) -> {S.inst(S.sub(S.sub(P, S.sb.tup(r)), S.sb.up(S.Sb{[a], 0n})), b) == S.inst(P, S.Tup{r, a, b}) : S.Tm}:
  %U.cc(S.sub(P, S.sb.tup(r)), 0n, S.sb.up(S.Sb{[a], 0n}), S.Sb{[b], 0n}) : {_ == S.inst(P, S.Tup{r, a, b}) : S.Tm}
  %U.cc(P, 0n, S.sb.tup(r), U.comp(S.sb.up(S.Sb{[a], 0n}), S.Sb{[b], 0n})) : {_ == S.inst(P, S.Tup{r, a, b}) : S.Tm}
  %Equal.sym(S.Tm, S.sub(S.shift(a, 0n, 1n), S.Sb{[b], 0n}), a, I.ish(a, 0n, b)) : {S.sub(P, S.Sb{[S.Tup{r, _, b}], 0n}) == S.sub(P, S.Sb{[S.Tup{r, a, b}], 0n}) : S.Tm}
  {==}
