import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Closed.bend as Cl
import ./Conv.bend as K
import ./Gen.bend as Gn
import ./Gen2.bend as G2
import ./Walk.bend as W
import ./Canon.bend as C
import ./Preserved.bend as Pr
import ./TSub.bend as X
import ./Data.bend as Dt
import ./Fire.bend as Fi
import ./KEq.bend as E

# LAW (progress), of the calculus: in a well typed book whose bodies are
# affine, a closed typed term is a value or it steps (upstream's
# progress, with walk_go and call_ok). By induction on the typing. A
# function on an argument, both values, fires: its typing says what the
# argument is (Fire.bend). A def's name on values walks its def's case
# tree, and the walk is never stuck: each node meets its argument as its
# typing says, and a variable the tree hands on to a node is a value,
# since the tree is affine: a variable bound to a term that did not run
# is not used where it would run.

# Small facts
# -----------

def or.r(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def or.l(-a: Bool, -b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, e) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.f(a: Bool, e: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and.assoc(a: Bool, -b: Bool, -c: Bool, e: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      e

def same.t(b: Bool, e: {S.same(True{}, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      E.no({False{} == True{} : Bool}, e)

def stepif.some(c: Bool, -u: S.Tm, e: {c == True{} : Bool}) -> {Maybe.is_some(&2, S.Tm, S.step.if(c, u)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      E.no({Maybe.is_some(&2, S.Tm, S.step.if(False{}, u)) == True{} : Bool}, e)

# a sum that is zero: both parts are
def add.z.l(a: Nat, -b: Nat, e: {Nat.is_eq(Nat.add(a, b), 0n) == True{} : Bool}) -> {Nat.is_eq(a, 0n) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      E.no({Nat.is_eq(1n+p, 0n) == True{} : Bool}, e)

def add.z.r(a: Nat, -b: Nat, e: {Nat.is_eq(Nat.add(a, b), 0n) == True{} : Bool}) -> {Nat.is_eq(b, 0n) == True{} : Bool}:
  match a:
    case 0n:
      e
    case 1n+p:
      E.no({Nat.is_eq(b, 0n) == True{} : Bool}, e)

def add1.nz(a: Nat) -> {Nat.is_eq(Nat.add(a, 1n), 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def or.z.l(c: Bool, a: Nat, -b: Nat, e: {Bool.or(c, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(c, Nat.is_eq(a, 0n)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      add.z.l(a, b, e)

def or.z.r(c: Bool, a: Nat, -b: Nat, e: {Bool.or(c, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(c, Nat.is_eq(b, 0n)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      add.z.r(a, b, e)

# A walk that is not stuck
# ------------------------

def NS(wk: S.W) -> Type:
  match wk:
    case S.Need{}:
      Unit
    case S.Leaf{t}:
      Unit
    case S.Stuck{}:
      Empty

def ns.if(c: Bool, -wk: S.W, ec: {c == True{} : Bool}, x: NS(wk)) -> NS(S.w.if(c, wk)):
  match c:
    case True{}:
      x
    case False{}:
      E.no(NS(S.w.if(False{}, wk)), ec)

# The arguments' live ones are values.
def vals(+bk: S.Book, xs: List<&2, S.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{S.Arg{q, x}, r}:
      Bool.and(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, r))

# Each term the tree's lambdas took, counted from i, is a value, or its
# variable does not run in t.
def eok(+bk: S.Book, e: List<&2, S.Tm>, +t: S.Tm, +i: Nat) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{x, r}:
      Bool.and(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(t, i), 0n)), eok(bk, r, t, 1n+i))

# Into a lambda's body the count goes up by one,
def eok.lam(-bk: S.Book, e: List<&2, S.Tm>, -p: S.Q, -f: S.Tm, -i: Nat) -> {eok(bk, e, S.Lam{p, f}, i) == eok(bk, e, f, 1n+i) : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{x, r}:
      %eok.lam(bk, r, p, f, 1n+i) : {Bool.and(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 1n+i), 0n)), eok(bk, r, S.Lam{p, f}, 1n+i)) == Bool.and(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 1n+i), 0n)), _) : Bool}
      {==}

# a pair match's function uses what the match does,
def eok.prj(-bk: S.Book, e: List<&2, S.Tm>, -h: S.Tm, -i: Nat) -> {eok(bk, e, S.Prj{h}, i) == eok(bk, e, h, i) : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{x, r}:
      %eok.prj(bk, r, h, 1n+i) : {Bool.and(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(h, i), 0n)), eok(bk, r, S.Prj{h}, 1n+i)) == Bool.and(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(h, i), 0n)), _) : Bool}
      {==}

# and a part uses no more than the whole: a label match's two cases, and
# the function of a node on a variable.
def eok.mat.h(+bk: S.Book, e: List<&2, S.Tm>, +k: Nat, +h: S.Tm, +m: S.Tm, +i: Nat, +eo: {eok(bk, e, S.Mat{k, h, m}, i) == True{} : Bool}) -> {eok(bk, e, h, i) == True{} : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(h, i), 0n)), eok(bk, r, h, 1n+i),
        or.z.l(S.val(x, False{}, bk), S.uses(h, i), S.uses(m, i), G.and.l(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Mat{k, h, m}, i), 0n)), eok(bk, r, S.Mat{k, h, m}, 1n+i), eo)),
        eok.mat.h(bk, r, k, h, m, 1n+i, G.and.r(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Mat{k, h, m}, i), 0n)), eok(bk, r, S.Mat{k, h, m}, 1n+i), eo)))

def eok.mat.m(+bk: S.Book, e: List<&2, S.Tm>, +k: Nat, +h: S.Tm, +m: S.Tm, +i: Nat, +eo: {eok(bk, e, S.Mat{k, h, m}, i) == True{} : Bool}) -> {eok(bk, e, m, i) == True{} : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(m, i), 0n)), eok(bk, r, m, 1n+i),
        or.z.r(S.val(x, False{}, bk), S.uses(h, i), S.uses(m, i), G.and.l(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Mat{k, h, m}, i), 0n)), eok(bk, r, S.Mat{k, h, m}, 1n+i), eo)),
        eok.mat.m(bk, r, k, h, m, 1n+i, G.and.r(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Mat{k, h, m}, i), 0n)), eok(bk, r, S.Mat{k, h, m}, 1n+i), eo)))

def eok.ap(+bk: S.Book, e: List<&2, S.Tm>, +q: S.Q, +f: S.Tm, +v: Nat, +i: Nat, +eo: {eok(bk, e, S.Ap{q, f, S.Var{v}}, i) == True{} : Bool}) -> {eok(bk, e, f, i) == True{} : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, i), 0n)), eok(bk, r, f, 1n+i),
        or.z.l(S.val(x, False{}, bk), S.uses(f, i), S.uses.if(S.q.live(q), S.uses(S.Var{v}, i)), G.and.l(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Ap{q, f, S.Var{v}}, i), 0n)), eok(bk, r, S.Ap{q, f, S.Var{v}}, 1n+i), eo)),
        eok.ap(bk, r, q, f, v, 1n+i, G.and.r(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(S.Ap{q, f, S.Var{v}}, i), 0n)), eok(bk, r, S.Ap{q, f, S.Var{v}}, 1n+i), eo)))

# The term a tree's variable v stands for: one the lambdas took, and then
# it is a value or v does not run in t; or none, and then it is a
# variable.
type Lk<-bk: S.Book, -e: List<&2, S.Tm>, -t: S.Tm, -i: Nat, -v: Nat> is Data:
  LkIn{h: {Bool.or(S.val(S.sb.at(e, v, 0n), False{}, bk), Nat.is_eq(S.uses(t, Nat.add(v, i)), 0n)) == True{} : Bool}}
  LkOut{j: Nat, ev: {S.sb.at(e, v, 0n) == S.Var{j} : S.Tm}}

def lk.s(-bk: S.Book, -x: S.Tm, -r: List<&2, S.Tm>, -t: S.Tm, +i: Nat, +p: Nat, l: Lk<bk, r, t, 1n+i, p>) -> Lk<bk, x <> r, t, i, 1n+p>:
  match l:
    case LkIn{h}:
      LkIn{(%N.add.suc(p, i) : {Bool.or(S.val(S.sb.at(r, p, 0n), False{}, bk), Nat.is_eq(S.uses(t, _), 0n)) == True{} : Bool}; h)}
    case LkOut{j, ev}:
      LkOut{j, ev}

def lk(+bk: S.Book, e: List<&2, S.Tm>, +t: S.Tm, +i: Nat, +v: Nat, +eo: {eok(bk, e, t, i) == True{} : Bool}) -> Lk<bk, e, t, i, v>:
  match e v:
    case Nil{} j:
      LkOut{Nat.add(j, 0n), {==}}
    case Con{+x, +r} 0n:
      LkIn{G.and.l(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(t, i), 0n)), eok(bk, r, t, 1n+i), eo)}
    case Con{+x, +r} 1n+p:
      lk.s(bk, x, r, t, i, p, lk(bk, r, t, 1n+i, p, G.and.r(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(t, i), 0n)), eok(bk, r, t, 1n+i), eo)))

# The walk's nodes
# ----------------

# a lambda
def lam.cnd(+bk: S.Book, +w: S.WellTyped(bk), +p: S.Q, -f2: S.Tm, +q: S.Q, +x: S.Tm, sa: G2.SA<bk, q, S.Lam{p, f2}, x>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))) == True{} : Bool}:
  match sa:
    case G2.SA{+A, +B, df, dx}:
      Fi.lam.cond(bk, w, p, f2, q, x, A, B, Gn.lam(bk, [], p, f2, S.All{q, A, B}, df), dx, vx)

# the term a lambda took is a value, or the lambda's variable does not run
def lam.eo(+bk: S.Book, p: S.Q, +f: S.Tm, +e: List<&2, S.Tm>, +q: S.Q, +x: S.Tm, sm: {S.same(S.q.live(p), S.q.live(q)) == True{} : Bool}, al: {S.q.allows(p, S.uses(f, 0n)) == True{} : Bool}, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}, eo: {eok(bk, e, S.Lam{p, f}, 0n) == True{} : Bool}) -> {eok(bk, x <> e, f, 0n) == True{} : Bool}:
  match p:
    case S.Q0{}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n)), eok(bk, e, f, 1n), or.r(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n), al),
        (%eok.lam(bk, e, S.Q0{}, f, 0n) : {_ == True{} : Bool}; eo))
    case S.Q1{}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n)), eok(bk, e, f, 1n),
        or.l(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n), Fi.or.live(S.q.live(q), S.val(x, False{}, bk), same.t(S.q.live(q), sm), vx)),
        (%eok.lam(bk, e, S.Q1{}, f, 0n) : {_ == True{} : Bool}; eo))
    case S.Q2{}:
      Cl.and.i(Bool.or(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n)), eok(bk, e, f, 1n),
        or.l(S.val(x, False{}, bk), Nat.is_eq(S.uses(f, 0n), 0n), Fi.or.live(S.q.live(q), S.val(x, False{}, bk), same.t(S.q.live(q), sm), vx)),
        (%eok.lam(bk, e, S.Q2{}, f, 0n) : {_ == True{} : Bool}; eo))

def lam.ns(+bk: S.Book, +p: S.Q, +f: S.Tm, +e: List<&2, S.Tm>, +q: S.Q, +x: S.Tm, -r: List<&2, S.Arg>, +cnd: {Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))) == True{} : Bool}, al: {S.q.allows(p, S.uses(f, 0n)) == True{} : Bool}, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}, eo: {eok(bk, e, S.Lam{p, f}, 0n) == True{} : Bool}, ih: {eok(bk, x <> e, f, 0n) == True{} : Bool} -> NS(S.walk(f, x <> e, r))) -> NS(S.w.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> e, r))):
  ns.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> e, r), cnd,
    ih(lam.eo(bk, p, f, e, q, x, G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x)), cnd), al, vx, eo)))

# a pair match: its argument runs, and is a pair
def prj.lvs(+bk: S.Book, -h2: S.Tm, +q: S.Q, -x: S.Tm, sa: G2.SA<bk, q, S.Prj{h2}, x>) -> {S.q.live(q) == True{} : Bool}:
  match sa:
    case G2.SA{+A, +B, df, dx}:
      Fi.prj.lv(bk, h2, q, A, B, Gn.prj(bk, [], h2, S.All{q, A, B}, df))

def prj.stuck(+bk: S.Book, +w: S.WellTyped(bk), -h2: S.Tm, +q: S.Q, +x: S.Tm, sa: G2.SA<bk, q, S.Prj{h2}, x>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {C.vt(x) == 9n : Nat}:
  match sa:
    case G2.SA{+A, +B, +df, dx}:
      Fi.prj.vt(bk, w, h2, q, x, A, B, Gn.prj(bk, [], h2, S.All{q, A, B}, df), dx,
        Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.prj.lv(bk, h2, q, A, B, Gn.prj(bk, [], h2, S.All{q, A, B}, df)), vx))

# the two fields of a pair that is a value where it runs are values where
# they run
def tup.vs(+bk: S.Book, r: S.Q, q: S.Q, +a: S.Tm, +b: S.Tm, +s: List<&2, S.Arg>, lq: {S.q.live(q) == True{} : Bool}, vs: {vals(bk, S.Arg{q, S.Tup{r, a, b}} <> s) == True{} : Bool}) -> {vals(bk, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s) == True{} : Bool}:
  match r q:
    case S.Q0{} S.Q0{}:
      E.no({vals(bk, S.Arg{S.q.fld(S.Q0{}, S.Q0{}), a} <> S.Arg{S.Q0{}, b} <> s) == True{} : Bool}, lq)
    case S.Q1{} S.Q0{}:
      E.no({vals(bk, S.Arg{S.q.fld(S.Q1{}, S.Q0{}), a} <> S.Arg{S.Q0{}, b} <> s) == True{} : Bool}, lq)
    case S.Q2{} S.Q0{}:
      E.no({vals(bk, S.Arg{S.q.fld(S.Q2{}, S.Q0{}), a} <> S.Arg{S.Q0{}, b} <> s) == True{} : Bool}, lq)
    case S.Q0{} S.Q1{}:
      vs
    case S.Q1{} S.Q1{}:
      and.assoc(S.val(a, False{}, bk), S.val(b, False{}, bk), vals(bk, s), vs)
    case S.Q2{} S.Q1{}:
      and.assoc(S.val(a, False{}, bk), S.val(b, False{}, bk), vals(bk, s), vs)
    case S.Q0{} S.Q2{}:
      vs
    case S.Q1{} S.Q2{}:
      and.assoc(S.val(a, False{}, bk), S.val(b, False{}, bk), vals(bk, s), vs)
    case S.Q2{} S.Q2{}:
      and.assoc(S.val(a, False{}, bk), S.val(b, False{}, bk), vals(bk, s), vs)

# a label match: its argument runs, and is a label
def mat.lvs(+bk: S.Book, -k: Nat, -h2: S.Tm, -m2: S.Tm, +q: S.Q, -x: S.Tm, sa: G2.SA<bk, q, S.Mat{k, h2, m2}, x>) -> {S.q.live(q) == True{} : Bool}:
  match sa:
    case G2.SA{+A, +B, df, dx}:
      Fi.mat.lv(bk, k, h2, m2, q, A, B, Gn.mat(bk, [], k, h2, m2, S.All{q, A, B}, df))

def mat.stuck(+bk: S.Book, +w: S.WellTyped(bk), -k: Nat, -h2: S.Tm, -m2: S.Tm, +q: S.Q, +x: S.Tm, sa: G2.SA<bk, q, S.Mat{k, h2, m2}, x>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {C.vt(x) == 12n : Nat}:
  match sa:
    case G2.SA{+A, +B, +df, dx}:
      Fi.mat.vt(bk, w, k, h2, m2, q, x, A, B, Gn.mat(bk, [], k, h2, m2, S.All{q, A, B}, df), dx,
        Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.mat.lv(bk, k, h2, m2, q, A, B, Gn.mat(bk, [], k, h2, m2, S.All{q, A, B}, df)), vx))

def mat.pick(c: Bool, -j: Nat, -k: Nat, -wa: S.W, -wb: S.W, ec: {Nat.is_eq(j, k) == c : Bool}, ihh: {Nat.is_eq(j, k) == True{} : Bool} -> NS(wa), ihm: {Nat.is_eq(j, k) == False{} : Bool} -> NS(wb)) -> NS(S.w.pick(c, wa, wb)):
  match c:
    case True{}:
      ihh(ec)
    case False{}:
      ihm(ec)

# the match on no label has no argument that runs
def efq.stuck(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +x: S.Tm, sa: G2.SA<bk, q, S.Efq{}, x>, vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> Empty:
  match sa:
    case G2.SA{+A, +B, +df, dx}:
      Fi.efq.no(bk, w, q, x, A, B, G2.efq(bk, [], S.All{q, A, B}, df), dx,
        Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.efq.lv(bk, q, A, B, G2.efq(bk, [], S.All{q, A, B}, df)), vx))

# a node on a variable of the tree: where it runs, the term the variable
# stands for is a value
def arg.out(-bk: S.Book, -q: S.Q, -f2: S.Tm, -y: S.Tm, -j: Nat, ev: {y == S.Var{j} : S.Tm}, sa: G2.SA<bk, q, f2, y>) -> Empty:
  match sa:
    case G2.SA{A, B, df, dx}:
      G2.novar(bk, [], j, A, (%ev : S.Typed<bk, [], _, A>; dx), {==})

def arg.in(+bk: S.Book, +q: S.Q, +f: S.Tm, +v: Nat, +e: List<&2, S.Tm>, lq: {S.q.live(q) == True{} : Bool}, l: Lk<bk, e, S.Ap{q, f, S.Var{v}}, 0n, v>, sa: G2.SA<bk, q, S.sub(f, S.Sb{e, 0n}), S.sb.at(e, v, 0n)>) -> {S.val(S.sb.at(e, v, 0n), False{}, bk) == True{} : Bool}:
  match l:
    case LkIn{h}:
      or.f(S.val(S.sb.at(e, v, 0n), False{}, bk),
        (%add1.nz(S.uses(f, v)) : {Bool.or(S.val(S.sb.at(e, v, 0n), False{}, bk), _) == True{} : Bool};
          (%Equal.sym(Bool, True{}, Nat.is_eq(v, v), N.eq.reflr(v)) : {Bool.or(S.val(S.sb.at(e, v, 0n), False{}, bk), Nat.is_eq(Nat.add(S.uses(f, v), S.uses.if(True{}, S.uses.var(_))), 0n)) == True{} : Bool};
            (%lq : {Bool.or(S.val(S.sb.at(e, v, 0n), False{}, bk), Nat.is_eq(Nat.add(S.uses(f, v), S.uses.if(_, S.uses.var(Nat.is_eq(v, v)))), 0n)) == True{} : Bool};
              (%N.add0(v) : {Bool.or(S.val(S.sb.at(e, v, 0n), False{}, bk), Nat.is_eq(S.uses(S.Ap{q, f, S.Var{v}}, _), 0n)) == True{} : Bool}; h)))))
    case LkOut{j, ev}:
      Empty.absurd({S.val(S.sb.at(e, v, 0n), False{}, bk) == True{} : Bool}, arg.out(bk, q, S.sub(f, S.Sb{e, 0n}), S.sb.at(e, v, 0n), j, ev, sa))

def arg.val(+bk: S.Book, q: S.Q, +f: S.Tm, +v: Nat, +e: List<&2, S.Tm>, l: Lk<bk, e, S.Ap{q, f, S.Var{v}}, 0n, v>, sa: G2.SA<bk, q, S.sub(f, S.Sb{e, 0n}), S.sb.at(e, v, 0n)>) -> {Bool.or(Bool.not(S.q.live(q)), S.val(S.sb.at(e, v, 0n), False{}, bk)) == True{} : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      arg.in(bk, S.Q1{}, f, v, e, {==}, l, sa)
    case S.Q2{}:
      arg.in(bk, S.Q2{}, f, v, e, {==}, l, sa)

def ap.pick(c: Bool, -wa: S.W, -lf: S.Tm, ih: NS(wa)) -> NS(S.w.pick(c, wa, S.Leaf{lf})):
  match c:
    case True{}:
      ih
    case False{}:
      Unit{}

# The walk
# --------

# The walk of an affine tree t on arguments xs, under the terms e its
# lambdas took, is not stuck: where the term t stands for (t under e, on
# xs) is typed, xs' live ones are values, and each of e is a value or its
# variable does not run in t. By induction on the tree; the typing goes
# along the walk by preserved.
def walk.go(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>, -T0: S.Tm, +d: S.Typed<bk, [], S.spine(xs, S.sub(t, S.Sb{e, 0n})), T0>, +af: {S.affine(t) == True{} : Bool}, +eo: {eok(bk, e, t, 0n) == True{} : Bool}, +vs: {vals(bk, xs) == True{} : Bool}) -> NS(S.walk(t, e, xs)):
  match t xs:
    case S.Lam{p, f} Nil{}:
      Unit{}
    case S.Lam{p, f} Con{S.Arg{q, x}, r}:
      lam.ns(bk, p, f, e, q, x, r,
        lam.cnd(bk, w, p, S.sub(f, S.sb.up(S.Sb{e, 0n})), q, x, G2.sarg(bk, r, q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{e, 0n}))}, x, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, r), vs)),
        G.and.l(S.q.allows(p, S.uses(f, 0n)), S.affine(f), af), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, r), vs), eo,
        eo2 => walk.go(bk, w, f, x <> e, r, T0,
          C.pars.sr(bk, w, [], S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{e, 0n}))}, x}), S.spine(r, S.sub(f, S.Sb{x <> e, 0n})), T0, W.beta.pars(bk, q, p, f, e, x, r), d),
          G.and.r(S.q.allows(p, S.uses(f, 0n)), S.affine(f), af), eo2, G.and.r(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, r), vs)))
    case S.Prj{h} Nil{}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Tup{r, a, b}}, s}:
      ns.if(S.q.live(q), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s),
        prj.lvs(bk, S.sub(h, S.Sb{e, 0n}), q, S.Tup{r, a, b}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Tup{r, a, b}, T0, d)),
        walk.go(bk, w, h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s, T0,
          C.pars.sr(bk, w, [], S.spine(s, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Tup{r, a, b}}), S.spine(s, S.Ap{q, S.Ap{S.q.fld(r, q), S.sub(h, S.Sb{e, 0n}), a}, b}), T0, W.split.pars(bk, q, r, S.sub(h, S.Sb{e, 0n}), a, b, s), d),
          af, (%eok.prj(bk, e, h, 0n) : {_ == True{} : Bool}; eo),
          tup.vs(bk, r, q, a, b, s, prj.lvs(bk, S.sub(h, S.Sb{e, 0n}), q, S.Tup{r, a, b}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Tup{r, a, b}, T0, d)), vs)))
    case S.Prj{h} Con{S.Arg{q, S.Var{i}}, s}:
      K.ne(C.vt(S.Var{i}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Var{i}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Var{i}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Var{i}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Ref{r}}, s}:
      K.ne(C.vt(S.Ref{r}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Ref{r}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Ref{r}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ref{r}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Ann{y, z}}, s}:
      K.ne(C.vt(S.Ann{y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Ann{y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Ann{y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ann{y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      K.ne(C.vt(S.Let{l, y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Let{l, y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Let{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Let{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Typ{y}}, s}:
      K.ne(C.vt(S.Typ{y}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Typ{y}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Typ{y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Typ{y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Min{y, z}}, s}:
      K.ne(C.vt(S.Min{y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Min{y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Min{y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Min{y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.All{l, y, z}}, s}:
      K.ne(C.vt(S.All{l, y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.All{l, y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.All{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.All{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Lam{l, y}}, s}:
      K.ne(C.vt(S.Lam{l, y}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Lam{l, y}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Lam{l, y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Lam{l, y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      K.ne(C.vt(S.Ap{l, y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Ap{l, y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Ap{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ap{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      K.ne(C.vt(S.Sig{l, y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Sig{l, y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Sig{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Sig{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Prj{y}}, s}:
      K.ne(C.vt(S.Prj{y}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Prj{y}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Prj{y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Prj{y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Enu{ks}}, s}:
      K.ne(C.vt(S.Enu{ks}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Enu{ks}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Enu{ks}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Enu{ks}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Lab{l}}, s}:
      K.ne(C.vt(S.Lab{l}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Lab{l}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Lab{l}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Lab{l}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      K.ne(C.vt(S.Mat{l, y, z}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Mat{l, y, z}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Mat{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Mat{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Efq{}}, s}:
      K.ne(C.vt(S.Efq{}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Efq{}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Efq{}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Efq{}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      K.ne(C.vt(S.Eql{y, z, o}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Eql{y, z, o}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Eql{y, z, o}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Eql{y, z, o}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Rfl{}}, s}:
      K.ne(C.vt(S.Rfl{}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Rfl{}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Rfl{}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Rfl{}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Prj{h} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      K.ne(C.vt(S.Rwt{y, z, o}), 9n, prj.stuck(bk, w, S.sub(h, S.Sb{e, 0n}), q, S.Rwt{y, z, o}, G2.sarg(bk, s, q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Rwt{y, z, o}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Rwt{y, z, o}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Nil{}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lab{j}}, s}:
      ns.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s)),
        mat.lvs(bk, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Lab{j}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}, T0, d)),
        mat.pick(Nat.is_eq(j, k), j, k, S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s), {==},
          ej => walk.go(bk, w, h, e, s, T0,
            C.pars.sr(bk, w, [], S.spine(s, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}}), S.spine(s, S.sub(h, S.Sb{e, 0n})), T0, W.hit.pars(bk, q, j, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), s, ej), d),
            G.and.l(S.affine(h), S.affine(m), af), eok.mat.h(bk, e, k, h, m, 0n, eo), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.val(S.Lab{j}, False{}, bk)), vals(bk, s), vs)),
          ej => walk.go(bk, w, m, e, S.Arg{q, S.Lab{j}} <> s, T0,
            C.pars.sr(bk, w, [], S.spine(s, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}}), S.spine(s, S.Ap{q, S.sub(m, S.Sb{e, 0n}), S.Lab{j}}), T0, W.miss.pars(bk, q, j, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), s, ej), d),
            G.and.r(S.affine(h), S.affine(m), af), eok.mat.m(bk, e, k, h, m, 0n, eo), vs)))
    case S.Mat{k, h, m} Con{S.Arg{q, S.Var{i}}, s}:
      K.ne(C.vt(S.Var{i}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Var{i}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Var{i}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Var{i}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ref{r}}, s}:
      K.ne(C.vt(S.Ref{r}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Ref{r}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Ref{r}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ref{r}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ann{y, z}}, s}:
      K.ne(C.vt(S.Ann{y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Ann{y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Ann{y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ann{y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      K.ne(C.vt(S.Let{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Let{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Let{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Let{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Typ{y}}, s}:
      K.ne(C.vt(S.Typ{y}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Typ{y}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Typ{y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Typ{y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Min{y, z}}, s}:
      K.ne(C.vt(S.Min{y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Min{y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Min{y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Min{y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.All{l, y, z}}, s}:
      K.ne(C.vt(S.All{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.All{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.All{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.All{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lam{l, y}}, s}:
      K.ne(C.vt(S.Lam{l, y}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Lam{l, y}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lam{l, y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Lam{l, y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      K.ne(C.vt(S.Ap{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Ap{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Ap{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Ap{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      K.ne(C.vt(S.Sig{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Sig{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Sig{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Sig{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Tup{l, y, z}}, s}:
      K.ne(C.vt(S.Tup{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Tup{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Tup{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Tup{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Prj{y}}, s}:
      K.ne(C.vt(S.Prj{y}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Prj{y}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Prj{y}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Prj{y}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Enu{ks}}, s}:
      K.ne(C.vt(S.Enu{ks}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Enu{ks}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Enu{ks}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Enu{ks}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      K.ne(C.vt(S.Mat{l, y, z}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Mat{l, y, z}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Mat{l, y, z}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Mat{l, y, z}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Efq{}}, s}:
      K.ne(C.vt(S.Efq{}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Efq{}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Efq{}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Efq{}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      K.ne(C.vt(S.Eql{y, z, o}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Eql{y, z, o}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Eql{y, z, o}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Eql{y, z, o}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rfl{}}, s}:
      K.ne(C.vt(S.Rfl{}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Rfl{}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Rfl{}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Rfl{}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      K.ne(C.vt(S.Rwt{y, z, o}), 12n, mat.stuck(bk, w, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), q, S.Rwt{y, z, o}, G2.sarg(bk, s, q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Rwt{y, z, o}, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(S.Rwt{y, z, o}, False{}, bk)), vals(bk, s), vs)), {==})
    case S.Efq{} Nil{}:
      Unit{}
    case S.Efq{} Con{S.Arg{q, x}, s}:
      efq.stuck(bk, w, q, x, G2.sarg(bk, s, q, S.Efq{}, x, T0, d), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, s), vs))
    case S.Ap{q, f, S.Var{v}} s:
      ap.pick(S.takes(S.head(f)), S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s), S.spine(s, S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n})),
        walk.go(bk, w, f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s, T0, d,
          G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(S.Var{v})), af),
          eok.ap(bk, e, q, f, v, 0n, eo),
          Cl.and.i(Bool.or(Bool.not(S.q.live(q)), S.val(S.sb.at(e, v, 0n), False{}, bk)), vals(bk, s),
            arg.val(bk, q, f, v, e, lk(bk, e, S.Ap{q, f, S.Var{v}}, 0n, v, eo), G2.sarg(bk, s, q, S.sub(f, S.Sb{e, 0n}), S.sb.at(e, v, 0n), T0, d)), vs)))
    case S.Ap{q, f, S.Ref{r}} s:
      Unit{}
    case S.Ap{q, f, S.Ann{y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Let{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Typ{y}} s:
      Unit{}
    case S.Ap{q, f, S.Min{y, z}} s:
      Unit{}
    case S.Ap{q, f, S.All{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Lam{l, y}} s:
      Unit{}
    case S.Ap{q, f, S.Ap{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Sig{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Tup{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Prj{y}} s:
      Unit{}
    case S.Ap{q, f, S.Enu{ks}} s:
      Unit{}
    case S.Ap{q, f, S.Lab{l}} s:
      Unit{}
    case S.Ap{q, f, S.Mat{l, y, z}} s:
      Unit{}
    case S.Ap{q, f, S.Efq{}} s:
      Unit{}
    case S.Ap{q, f, S.Eql{y, z, o}} s:
      Unit{}
    case S.Ap{q, f, S.Rfl{}} s:
      Unit{}
    case S.Ap{q, f, S.Rwt{y, z, o}} s:
      Unit{}
    case S.Var{i} s:
      Unit{}
    case S.Ref{r} s:
      Unit{}
    case S.Ann{y, z} s:
      Unit{}
    case S.Let{l, y, z} s:
      Unit{}
    case S.Typ{y} s:
      Unit{}
    case S.Min{y, z} s:
      Unit{}
    case S.All{l, y, z} s:
      Unit{}
    case S.Sig{l, y, z} s:
      Unit{}
    case S.Tup{l, y, z} s:
      Unit{}
    case S.Enu{ks} s:
      Unit{}
    case S.Lab{l} s:
      Unit{}
    case S.Eql{y, z, o} s:
      Unit{}
    case S.Rfl{} s:
      Unit{}
    case S.Rwt{y, z, o} s:
      Unit{}

# The call
# --------

# every body of the book is affine
def affs(bk: S.Book) -> Bool:
  match bk:
    case Nil{}:
      True{}
    case Con{S.Def{A, v}, r}:
      Bool.and(S.affine(v), affs(r))

def affs.at(bk: S.Book, k: Nat, -A: S.Tm, -v: S.Tm, e: {affs(bk) == True{} : Bool}, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> {S.affine(v) == True{} : Bool}:
  match bk k:
    case Nil{} j:
      Empty.absurd({S.affine(v) == True{} : Bool}, (%at : W.NoDef(_); Unit{}))
    case Con{S.Def{A2, v2}, r} 0n:
      %Equal.cong(Maybe<&2, S.Def>, S.Tm, m => W.dbo(W.und(m)), Some{S.Def{A2, v2}}, Some{S.Def{A, v}}, at) : {S.affine(_) == True{} : Bool}
      G.and.l(S.affine(v2), affs(r), e)
    case Con{S.Def{A2, v2}, r} 1n+p:
      affs.at(r, p, A, v, G.and.r(S.affine(v2), affs(r), e), at)

def isref(t: S.Tm) -> Bool:
  match t:
    case S.Ref{k}:
      True{}
    case o:
      False{}

# a def's name on arguments: its head is a def's name,
def val.head(+bk: S.Book, +t: S.Tm, cv: {S.val(t, True{}, bk) == True{} : Bool}) -> {isref(S.head(t)) == True{} : Bool}:
  match t:
    case S.Ap{q, f, x}:
      val.head(bk, f, G.and.l(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), cv))
    case S.Ref{k}:
      {==}
    case S.Var{i}:
      E.no({isref(S.head(S.Var{i})) == True{} : Bool}, cv)
    case S.Ann{y, z}:
      E.no({isref(S.head(S.Ann{y, z})) == True{} : Bool}, cv)
    case S.Let{l, y, z}:
      E.no({isref(S.head(S.Let{l, y, z})) == True{} : Bool}, cv)
    case S.Typ{y}:
      E.no({isref(S.head(S.Typ{y})) == True{} : Bool}, cv)
    case S.Min{y, z}:
      E.no({isref(S.head(S.Min{y, z})) == True{} : Bool}, cv)
    case S.All{l, y, z}:
      E.no({isref(S.head(S.All{l, y, z})) == True{} : Bool}, cv)
    case S.Lam{l, y}:
      E.no({isref(S.head(S.Lam{l, y})) == True{} : Bool}, cv)
    case S.Sig{l, y, z}:
      E.no({isref(S.head(S.Sig{l, y, z})) == True{} : Bool}, cv)
    case S.Tup{l, y, z}:
      E.no({isref(S.head(S.Tup{l, y, z})) == True{} : Bool}, cv)
    case S.Prj{y}:
      E.no({isref(S.head(S.Prj{y})) == True{} : Bool}, cv)
    case S.Enu{ks}:
      E.no({isref(S.head(S.Enu{ks})) == True{} : Bool}, cv)
    case S.Lab{l}:
      E.no({isref(S.head(S.Lab{l})) == True{} : Bool}, cv)
    case S.Mat{l, y, z}:
      E.no({isref(S.head(S.Mat{l, y, z})) == True{} : Bool}, cv)
    case S.Efq{}:
      E.no({isref(S.head(S.Efq{})) == True{} : Bool}, cv)
    case S.Eql{y, z, o}:
      E.no({isref(S.head(S.Eql{y, z, o})) == True{} : Bool}, cv)
    case S.Rfl{}:
      E.no({isref(S.head(S.Rfl{})) == True{} : Bool}, cv)
    case S.Rwt{y, z, o}:
      E.no({isref(S.head(S.Rwt{y, z, o})) == True{} : Bool}, cv)

# and its arguments' live ones are values.
def val.args(+bk: S.Book, +t: S.Tm, +xs: List<&2, S.Arg>, +cv: {S.val(t, True{}, bk) == True{} : Bool}, vx: {vals(bk, xs) == True{} : Bool}) -> {vals(bk, S.args(t, xs)) == True{} : Bool}:
  match t:
    case S.Ap{q, f, x}:
      val.args(bk, f, S.Arg{q, x} <> xs, G.and.l(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), cv),
        Cl.and.i(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), vals(bk, xs), G.and.r(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), cv), vx))
    case S.Ref{k}:
      vx
    case S.Var{i}:
      E.no({vals(bk, S.args(S.Var{i}, xs)) == True{} : Bool}, cv)
    case S.Ann{y, z}:
      E.no({vals(bk, S.args(S.Ann{y, z}, xs)) == True{} : Bool}, cv)
    case S.Let{l, y, z}:
      E.no({vals(bk, S.args(S.Let{l, y, z}, xs)) == True{} : Bool}, cv)
    case S.Typ{y}:
      E.no({vals(bk, S.args(S.Typ{y}, xs)) == True{} : Bool}, cv)
    case S.Min{y, z}:
      E.no({vals(bk, S.args(S.Min{y, z}, xs)) == True{} : Bool}, cv)
    case S.All{l, y, z}:
      E.no({vals(bk, S.args(S.All{l, y, z}, xs)) == True{} : Bool}, cv)
    case S.Lam{l, y}:
      E.no({vals(bk, S.args(S.Lam{l, y}, xs)) == True{} : Bool}, cv)
    case S.Sig{l, y, z}:
      E.no({vals(bk, S.args(S.Sig{l, y, z}, xs)) == True{} : Bool}, cv)
    case S.Tup{l, y, z}:
      E.no({vals(bk, S.args(S.Tup{l, y, z}, xs)) == True{} : Bool}, cv)
    case S.Prj{y}:
      E.no({vals(bk, S.args(S.Prj{y}, xs)) == True{} : Bool}, cv)
    case S.Enu{ks}:
      E.no({vals(bk, S.args(S.Enu{ks}, xs)) == True{} : Bool}, cv)
    case S.Lab{l}:
      E.no({vals(bk, S.args(S.Lab{l}, xs)) == True{} : Bool}, cv)
    case S.Mat{l, y, z}:
      E.no({vals(bk, S.args(S.Mat{l, y, z}, xs)) == True{} : Bool}, cv)
    case S.Efq{}:
      E.no({vals(bk, S.args(S.Efq{}, xs)) == True{} : Bool}, cv)
    case S.Eql{y, z, o}:
      E.no({vals(bk, S.args(S.Eql{y, z, o}, xs)) == True{} : Bool}, cv)
    case S.Rfl{}:
      E.no({vals(bk, S.args(S.Rfl{}, xs)) == True{} : Bool}, cv)
    case S.Rwt{y, z, o}:
      E.no({vals(bk, S.args(S.Rwt{y, z, o}, xs)) == True{} : Bool}, cv)

# The head of a typed term on arguments is typed.
type HT<-bk: S.Book, -h: S.Tm> is Data:
  HT{-T1: S.Tm, d: S.Typed<bk, [], h, T1>}

def ht.ap(-bk: S.Book, -q: S.Q, -h: S.Tm, -y: S.Tm, -T1: S.Tm, g: G2.GAp<bk, [], q, h, y, T1>) -> HT<bk, h>:
  match g:
    case G2.GAp{A, B, df, dx, fit}:
      HT{S.All{q, A, B}, df}

def ht.in(-bk: S.Book, -q: S.Q, -h: S.Tm, -y: S.Tm, x: HT<bk, S.Ap{q, h, y}>) -> HT<bk, h>:
  match x:
    case HT{T1, d}:
      ht.ap(bk, q, h, y, T1, G2.ap(bk, [], q, h, y, T1, d))

def shead(-bk: S.Book, xs: List<&2, S.Arg>, -h: S.Tm, -T0: S.Tm, d: S.Typed<bk, [], S.spine(xs, h), T0>) -> HT<bk, h>:
  match xs:
    case Nil{}:
      HT{T0, d}
    case Con{S.Arg{q, y}, r}:
      ht.in(bk, q, h, y, shead(bk, r, S.Ap{q, h, y}, T0, d))

# so a def's name that is typed names a def
def nodef(-bk: S.Book, -k: Nat, -T1: S.Tm, ed: {List.get(&2, S.Def, bk, k) == None{} : Maybe<&2, S.Def>}, g: G2.GRef<bk, k, T1>) -> Empty:
  match g:
    case G2.GRef{D, v, s, at, fit}:
      %Equal.trans(Maybe<&2, S.Def>, None{}, List.get(&2, S.Def, bk, k), Some{S.Def{D, v}}, Equal.sym(Maybe<&2, S.Def>, List.get(&2, S.Def, bk, k), None{}, ed), at) : W.NoDef(_)
      Unit{}

def ht.ref(-bk: S.Book, -k: Nat, ed: {List.get(&2, S.Def, bk, k) == None{} : Maybe<&2, S.Def>}, x: HT<bk, S.Ref{k}>) -> Empty:
  match x:
    case HT{T1, d}:
      nodef(bk, k, T1, ed, G2.ref(bk, [], k, T1, d))

def call.go2(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, -t: S.Tm, +k: Nat, +xs: List<&2, S.Arg>, -T0: S.Tm, dm: Maybe<&2, S.Def>, +ed: {List.get(&2, S.Def, bk, k) == dm : Maybe<&2, S.Def>}, +e: {S.spine(xs, S.Ref{k}) == t : S.Tm}, +d: S.Typed<bk, [], t, T0>, +hv: {vals(bk, xs) == True{} : Bool}) -> NS(S.call.go(dm, xs)):
  match dm:
    case None{}:
      ht.ref(bk, k, ed, shead(bk, xs, S.Ref{k}, T0, (%Equal.sym(S.Tm, S.spine(xs, S.Ref{k}), t, e) : S.Typed<bk, [], _, T0>; d)))
    case Some{S.Def{+A, +v}}:
      walk.go(bk, w, v, [], xs, T0,
        C.pars.sr(bk, w, [], t, S.spine(xs, S.sub(v, S.Sb{[], 0n})), T0, W.delta.pars(bk, w, t, k, A, v, xs, ed, e), d),
        affs.at(bk, k, A, v, af, ed), {==}, hv)

def call.at2(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, -t: S.Tm, +h: S.Tm, +xs: List<&2, S.Arg>, -T0: S.Tm, +e: {S.spine(xs, h) == t : S.Tm}, +d: S.Typed<bk, [], t, T0>, +hv: {vals(bk, xs) == True{} : Bool}, hr: {isref(h) == True{} : Bool}) -> NS(S.call.at(h, bk, xs)):
  match h:
    case S.Ref{k}:
      call.go2(bk, w, af, t, k, xs, T0, List.get(&2, S.Def, bk, k), {==}, e, d, hv)
    case S.Var{i}:
      E.no(NS(S.call.at(S.Var{i}, bk, xs)), hr)
    case S.Ann{y, z}:
      E.no(NS(S.call.at(S.Ann{y, z}, bk, xs)), hr)
    case S.Let{l, y, z}:
      E.no(NS(S.call.at(S.Let{l, y, z}, bk, xs)), hr)
    case S.Typ{y}:
      E.no(NS(S.call.at(S.Typ{y}, bk, xs)), hr)
    case S.Min{y, z}:
      E.no(NS(S.call.at(S.Min{y, z}, bk, xs)), hr)
    case S.All{l, y, z}:
      E.no(NS(S.call.at(S.All{l, y, z}, bk, xs)), hr)
    case S.Lam{l, y}:
      E.no(NS(S.call.at(S.Lam{l, y}, bk, xs)), hr)
    case S.Ap{l, y, z}:
      E.no(NS(S.call.at(S.Ap{l, y, z}, bk, xs)), hr)
    case S.Sig{l, y, z}:
      E.no(NS(S.call.at(S.Sig{l, y, z}, bk, xs)), hr)
    case S.Tup{l, y, z}:
      E.no(NS(S.call.at(S.Tup{l, y, z}, bk, xs)), hr)
    case S.Prj{y}:
      E.no(NS(S.call.at(S.Prj{y}, bk, xs)), hr)
    case S.Enu{ks}:
      E.no(NS(S.call.at(S.Enu{ks}, bk, xs)), hr)
    case S.Lab{l}:
      E.no(NS(S.call.at(S.Lab{l}, bk, xs)), hr)
    case S.Mat{l, y, z}:
      E.no(NS(S.call.at(S.Mat{l, y, z}, bk, xs)), hr)
    case S.Efq{}:
      E.no(NS(S.call.at(S.Efq{}, bk, xs)), hr)
    case S.Eql{y, z, o}:
      E.no(NS(S.call.at(S.Eql{y, z, o}, bk, xs)), hr)
    case S.Rfl{}:
      E.no(NS(S.call.at(S.Rfl{}, bk, xs)), hr)
    case S.Rwt{y, z, o}:
      E.no(NS(S.call.at(S.Rwt{y, z, o}, bk, xs)), hr)

# A typed def's name on arguments whose live ones are values walks its
# def's case tree, and the walk is not stuck (upstream's call_ok).
def call.ok(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, +t: S.Tm, -T0: S.Tm, +d: S.Typed<bk, [], t, T0>, +cv: {S.val(t, True{}, bk) == True{} : Bool}) -> NS(S.call(bk, t)):
  call.at2(bk, w, af, t, S.head(t), S.args(t, []), T0, W.head.spine(t, []), d, val.args(bk, t, [], cv, {==}), val.head(bk, t, cv))

# Progress
# --------

# t is a value, or it steps
def PG(-bk: S.Book, -t: S.Tm) -> Type:
  {Bool.or(S.value(bk, t), Maybe.is_some(&2, S.Tm, S.step(t, False{}, bk))) == True{} : Bool}

def pmv(-bk: S.Book, -t: S.Tm, -t2: S.Tm, et: {t == t2 : S.Tm}, x: PG(bk, t2)) -> PG(bk, t):
  %Equal.sym(S.Tm, t, t2, et) : PG(bk, _)
  x

def gm(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -T0: S.Tm, eg: {g == [] : List<&2, S.Tm>}, d: S.Typed<bk, g, t, T0>) -> S.Typed<bk, [], t, T0>:
  %eg : S.Typed<bk, _, t, T0>
  d

def wm(-bk: S.Book, -g: List<&2, S.Tm>, -c: Bool, -t: S.Tm, -T0: S.Tm, eg: {g == [] : List<&2, S.Tm>}, d: S.When<c, S.Typed<bk, g, t, T0>>) -> S.When<c, S.Typed<bk, [], t, T0>>:
  %eg : S.When<c, S.Typed<bk, _, t, T0>>
  d

# a call whose walk is not stuck is a value, or it steps to the walk's leaf
def call.fin(cv0: Bool, wk: S.W, ecv: {cv0 == True{} : Bool}, ns: NS(wk)) -> {Bool.or(Bool.and(cv0, S.w.need(wk)), Maybe.is_some(&2, S.Tm, S.step.leaf(wk))) == True{} : Bool}:
  match cv0 wk:
    case True{} S.Need{}:
      {==}
    case True{} S.Leaf{u}:
      {==}
    case True{} S.Stuck{}:
      Empty.absurd({Bool.or(Bool.and(True{}, S.w.need(S.Stuck{})), Maybe.is_some(&2, S.Tm, S.step.leaf(S.Stuck{}))) == True{} : Bool}, ns)
    case False{} o:
      E.no({Bool.or(Bool.and(False{}, S.w.need(o)), Maybe.is_some(&2, S.Tm, S.step.leaf(o))) == True{} : Bool}, ecv)

def ref.pg(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, +k: Nat, -T1: S.Tm, +d: S.Typed<bk, [], S.Ref{k}, T1>) -> PG(bk, S.Ref{k}):
  call.fin(True{}, S.call(bk, S.Ref{k}), {==}, call.ok(bk, w, af, S.Ref{k}, T1, d, {==}))

# A function that is a value, on an argument that is one where it runs,
# fires, or the two are a call that needs more.
def prj.fr(-bk: S.Book, +q: S.Q, -h: S.Tm, +x: S.Tm, lq: {S.q.live(q) == True{} : Bool}, evt: {C.vt(x) == 9n : Nat}) -> {Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, x, bk)) == True{} : Bool}:
  match x:
    case S.Tup{r, a, b}:
      stepif.some(S.q.live(q), S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b}, lq)
    case S.Var{i}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Var{i}, bk)) == True{} : Bool}, K.ne(C.vt(S.Var{i}), 9n, evt, {==}))
    case S.Ref{r}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Ref{r}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ref{r}), 9n, evt, {==}))
    case S.Ann{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Ann{y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ann{y, z}), 9n, evt, {==}))
    case S.Let{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Let{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Let{l, y, z}), 9n, evt, {==}))
    case S.Typ{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Typ{y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Typ{y}), 9n, evt, {==}))
    case S.Min{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Min{y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Min{y, z}), 9n, evt, {==}))
    case S.All{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.All{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.All{l, y, z}), 9n, evt, {==}))
    case S.Lam{l, y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Lam{l, y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Lam{l, y}), 9n, evt, {==}))
    case S.Ap{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Ap{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ap{l, y, z}), 9n, evt, {==}))
    case S.Sig{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Sig{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Sig{l, y, z}), 9n, evt, {==}))
    case S.Prj{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Prj{y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Prj{y}), 9n, evt, {==}))
    case S.Enu{ks}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Enu{ks}, bk)) == True{} : Bool}, K.ne(C.vt(S.Enu{ks}), 9n, evt, {==}))
    case S.Lab{l}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Lab{l}, bk)) == True{} : Bool}, K.ne(C.vt(S.Lab{l}), 9n, evt, {==}))
    case S.Mat{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Mat{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Mat{l, y, z}), 9n, evt, {==}))
    case S.Efq{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Efq{}, bk)) == True{} : Bool}, K.ne(C.vt(S.Efq{}), 9n, evt, {==}))
    case S.Eql{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Eql{y, z, o}, bk)) == True{} : Bool}, K.ne(C.vt(S.Eql{y, z, o}), 9n, evt, {==}))
    case S.Rfl{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Rfl{}, bk)) == True{} : Bool}, K.ne(C.vt(S.Rfl{}), 9n, evt, {==}))
    case S.Rwt{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, S.Rwt{y, z, o}, bk)) == True{} : Bool}, K.ne(C.vt(S.Rwt{y, z, o}), 9n, evt, {==}))

def mat.fr(-bk: S.Book, +q: S.Q, -k: Nat, -h: S.Tm, -m: S.Tm, +x: S.Tm, lq: {S.q.live(q) == True{} : Bool}, evt: {C.vt(x) == 12n : Nat}) -> {Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, x, bk)) == True{} : Bool}:
  match x:
    case S.Lab{j}:
      stepif.some(S.q.live(q), Bool.pick(S.Tm, Nat.is_eq(j, k), h, S.Ap{q, m, S.Lab{j}}), lq)
    case S.Var{i}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Var{i}, bk)) == True{} : Bool}, K.ne(C.vt(S.Var{i}), 12n, evt, {==}))
    case S.Ref{r}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Ref{r}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ref{r}), 12n, evt, {==}))
    case S.Ann{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Ann{y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ann{y, z}), 12n, evt, {==}))
    case S.Let{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Let{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Let{l, y, z}), 12n, evt, {==}))
    case S.Typ{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Typ{y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Typ{y}), 12n, evt, {==}))
    case S.Min{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Min{y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Min{y, z}), 12n, evt, {==}))
    case S.All{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.All{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.All{l, y, z}), 12n, evt, {==}))
    case S.Lam{l, y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Lam{l, y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Lam{l, y}), 12n, evt, {==}))
    case S.Ap{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Ap{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Ap{l, y, z}), 12n, evt, {==}))
    case S.Sig{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Sig{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Sig{l, y, z}), 12n, evt, {==}))
    case S.Tup{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Tup{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Tup{l, y, z}), 12n, evt, {==}))
    case S.Prj{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Prj{y}, bk)) == True{} : Bool}, K.ne(C.vt(S.Prj{y}), 12n, evt, {==}))
    case S.Enu{ks}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Enu{ks}, bk)) == True{} : Bool}, K.ne(C.vt(S.Enu{ks}), 12n, evt, {==}))
    case S.Mat{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Mat{l, y, z}, bk)) == True{} : Bool}, K.ne(C.vt(S.Mat{l, y, z}), 12n, evt, {==}))
    case S.Efq{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Efq{}, bk)) == True{} : Bool}, K.ne(C.vt(S.Efq{}), 12n, evt, {==}))
    case S.Eql{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Eql{y, z, o}, bk)) == True{} : Bool}, K.ne(C.vt(S.Eql{y, z, o}), 12n, evt, {==}))
    case S.Rfl{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Rfl{}, bk)) == True{} : Bool}, K.ne(C.vt(S.Rfl{}), 12n, evt, {==}))
    case S.Rwt{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, S.Rwt{y, z, o}, bk)) == True{} : Bool}, K.ne(C.vt(S.Rwt{y, z, o}), 12n, evt, {==}))

def fire.pg(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, +q: S.Q, +f: S.Tm, +x: S.Tm, +A: S.Tm, +B: S.Tm, +df: S.Typed<bk, [], f, S.All{q, A, B}>, +dx: S.Typed<bk, [], x, A>, +vf: {S.val(f, False{}, bk) == True{} : Bool}, +vx: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {Bool.or(S.val(S.Ap{q, f, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(f, q, x, bk))) == True{} : Bool}:
  match f:
    case S.Lam{p, g}:
      or.r(S.val(S.Ap{q, S.Lam{p, g}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Lam{p, g}, q, x, bk)),
        stepif.some(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.inst(g, x),
          Fi.lam.cond(bk, w, p, g, q, x, A, B, Gn.lam(bk, [], p, g, S.All{q, A, B}, df), dx, vx)))
    case S.Prj{h}:
      or.r(S.val(S.Ap{q, S.Prj{h}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Prj{h}, q, x, bk)),
        prj.fr(bk, q, h, x, Fi.prj.lv(bk, h, q, A, B, Gn.prj(bk, [], h, S.All{q, A, B}, df)),
          Fi.prj.vt(bk, w, h, q, x, A, B, Gn.prj(bk, [], h, S.All{q, A, B}, df), dx,
            Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.prj.lv(bk, h, q, A, B, Gn.prj(bk, [], h, S.All{q, A, B}, df)), vx))))
    case S.Mat{k, h, m}:
      or.r(S.val(S.Ap{q, S.Mat{k, h, m}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Mat{k, h, m}, q, x, bk)),
        mat.fr(bk, q, k, h, m, x, Fi.mat.lv(bk, k, h, m, q, A, B, Gn.mat(bk, [], k, h, m, S.All{q, A, B}, df)),
          Fi.mat.vt(bk, w, k, h, m, q, x, A, B, Gn.mat(bk, [], k, h, m, S.All{q, A, B}, df), dx,
            Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.mat.lv(bk, k, h, m, q, A, B, Gn.mat(bk, [], k, h, m, S.All{q, A, B}, df)), vx))))
    case S.Efq{}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Efq{}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Efq{}, q, x, bk))) == True{} : Bool},
        Fi.efq.no(bk, w, q, x, A, B, G2.efq(bk, [], S.All{q, A, B}, df), dx,
          Fi.or.live(S.q.live(q), S.val(x, False{}, bk), Fi.efq.lv(bk, q, A, B, G2.efq(bk, [], S.All{q, A, B}, df)), vx)))
    case S.Ref{k}:
      call.fin(Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), S.call(bk, S.Ap{q, S.Ref{k}, x}), vx,
        call.ok(bk, w, af, S.Ap{q, S.Ref{k}, x}, S.inst(B, x), S.Typed.ap{q, S.Ref{k}, x, A, B, df, dx, {==}, {==}}, vx))
    case S.Ap{p, g, z}:
      call.fin(Bool.and(S.val(S.Ap{p, g, z}, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.call(bk, S.Ap{q, S.Ap{p, g, z}, x}),
        Cl.and.i(S.val(S.Ap{p, g, z}, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), G.and.l(S.val(S.Ap{p, g, z}, True{}, bk), S.w.need(S.call(bk, S.Ap{p, g, z})), vf), vx),
        call.ok(bk, w, af, S.Ap{q, S.Ap{p, g, z}, x}, S.inst(B, x), S.Typed.ap{q, S.Ap{p, g, z}, x, A, B, df, dx, {==}, {==}},
          Cl.and.i(S.val(S.Ap{p, g, z}, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), G.and.l(S.val(S.Ap{p, g, z}, True{}, bk), S.w.need(S.call(bk, S.Ap{p, g, z})), vf), vx)))
    case S.Var{i}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Var{i}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Var{i}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Var{i}), 6n, C.vform(bk, w, S.Var{i}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Ann{y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Ann{y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Ann{y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Ann{y, z}), 6n, C.vform(bk, w, S.Ann{y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Let{l, y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Let{l, y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Let{l, y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Let{l, y, z}), 6n, C.vform(bk, w, S.Let{l, y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Typ{y}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Typ{y}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Typ{y}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Typ{y}), 6n, C.vform(bk, w, S.Typ{y}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Min{y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Min{y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Min{y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Min{y, z}), 6n, C.vform(bk, w, S.Min{y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.All{l, y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.All{l, y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.All{l, y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.All{l, y, z}), 6n, C.vform(bk, w, S.All{l, y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Sig{l, y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Sig{l, y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Sig{l, y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Sig{l, y, z}), 6n, C.vform(bk, w, S.Sig{l, y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Tup{l, y, z}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Tup{l, y, z}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Tup{l, y, z}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Tup{l, y, z}), 6n, C.vform(bk, w, S.Tup{l, y, z}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Enu{ks}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Enu{ks}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Enu{ks}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Enu{ks}), 6n, C.vform(bk, w, S.Enu{ks}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Lab{l}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Lab{l}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Lab{l}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Lab{l}), 6n, C.vform(bk, w, S.Lab{l}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Eql{y, z, o}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Eql{y, z, o}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Eql{y, z, o}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Eql{y, z, o}), 6n, C.vform(bk, w, S.Eql{y, z, o}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Rfl{}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Rfl{}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Rfl{}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Rfl{}), 6n, C.vform(bk, w, S.Rfl{}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))
    case S.Rwt{y, z, o}:
      Empty.absurd({Bool.or(S.val(S.Ap{q, S.Rwt{y, z, o}, x}, False{}, bk), Maybe.is_some(&2, S.Tm, S.fire(S.Rwt{y, z, o}, q, x, bk))) == True{} : Bool}, K.ne(C.vt(S.Rwt{y, z, o}), 6n, C.vform(bk, w, S.Rwt{y, z, o}, S.All{q, A, B}, S.All{q, A, B}, vf, df, K.refl(bk, S.All{q, A, B}), {==}), {==}))

# The typing's cases
# ------------------

# an application: its function steps; or its argument, where it runs,
# does; or the two fire
def ap.go(-bk: S.Book, -q: S.Q, -f: S.Tm, -x: S.Tm, vap: Bool, sf: Maybe<&2, S.Tm>, vf: Bool, lq: Bool, vx: Bool, sx: Maybe<&2, S.Tm>, ihf: {Bool.or(vf, Maybe.is_some(&2, S.Tm, sf)) == True{} : Bool}, ihx: {Bool.or(vx, Maybe.is_some(&2, S.Tm, sx)) == True{} : Bool}, fr: {vf == True{} : Bool} -> {Bool.or(Bool.not(lq), vx) == True{} : Bool} -> {Bool.or(vap, Maybe.is_some(&2, S.Tm, S.fire(f, q, x, bk))) == True{} : Bool}) -> {Bool.or(vap, Maybe.is_some(&2, S.Tm, S.step.ap(sf, vf, Bool.and(lq, Bool.not(vx)), sx, q, f, x, bk))) == True{} : Bool}:
  match sf vf lq vx sx:
    case Some{g} a b c d:
      or.r(vap, Maybe.is_some(&2, S.Tm, S.step.ap(Some{g}, a, Bool.and(b, Bool.not(c)), d, q, f, x, bk)), {==})
    case None{} False{} b c d:
      E.no({Bool.or(vap, Maybe.is_some(&2, S.Tm, S.step.ap(None{}, False{}, Bool.and(b, Bool.not(c)), d, q, f, x, bk))) == True{} : Bool}, ihf)
    case None{} True{} True{} False{} Some{y}:
      or.r(vap, Maybe.is_some(&2, S.Tm, S.step.ap(None{}, True{}, Bool.and(True{}, Bool.not(False{})), Some{y}, q, f, x, bk)), {==})
    case None{} True{} True{} False{} None{}:
      E.no({Bool.or(vap, Maybe.is_some(&2, S.Tm, S.step.ap(None{}, True{}, Bool.and(True{}, Bool.not(False{})), None{}, q, f, x, bk))) == True{} : Bool}, ihx)
    case None{} True{} True{} True{} d:
      fr({==}, {==})
    case None{} True{} False{} c d:
      fr({==}, {==})

def ap.pg(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, +q: S.Q, +f: S.Tm, +x: S.Tm, +A: S.Tm, +B: S.Tm, +df: S.Typed<bk, [], f, S.All{q, A, B}>, +dx: S.Typed<bk, [], x, A>, ihf: PG(bk, f), ihx: PG(bk, x)) -> PG(bk, S.Ap{q, f, x}):
  ap.go(bk, q, f, x, S.val(S.Ap{q, f, x}, False{}, bk), S.step(f, False{}, bk), S.val(f, False{}, bk), S.q.live(q), S.val(x, False{}, bk), S.step(x, False{}, bk), ihf, ihx,
    vf => vx => fire.pg(bk, w, af, q, f, x, A, B, df, dx, vf, vx))

# a let: its value steps where it runs, or the let does; a + let's value
# is then data
def when.q(-bk: S.Book, -q: S.Q, -V: S.Tm, eq: {S.q.eq(q, S.Q2{}) == True{} : Bool}, dV: S.When<S.q.eq(q, S.Q2{}), S.Typed<bk, [], V, S.T2()>>) -> S.Typed<bk, [], V, S.T2()>:
  match dV:
    case S.When.not{e0}:
      E.no(S.Typed<bk, [], V, S.T2()>, Equal.trans(Bool, False{}, S.q.eq(q, S.Q2{}), True{}, Equal.sym(Bool, S.q.eq(q, S.Q2{}), False{}, e0), eq))
    case S.When.so{k}:
      k

def let.go(-bk: S.Book, q: S.Q, +v: S.Tm, -f: S.Tm, vv: Bool, sv: Maybe<&2, S.Tm>, ih: {Bool.or(vv, Maybe.is_some(&2, S.Tm, sv)) == True{} : Bool}, dk: {S.q.eq(q, S.Q2{}) == True{} : Bool} -> {vv == True{} : Bool} -> {S.data(v) == True{} : Bool}) -> {Maybe.is_some(&2, S.Tm, S.step.let(Bool.and(S.q.live(q), Bool.not(vv)), sv, Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), q, v, f)) == True{} : Bool}:
  match q vv sv:
    case S.Q0{} a b:
      {==}
    case S.Q1{} True{} b:
      {==}
    case S.Q1{} False{} Some{y}:
      {==}
    case S.Q1{} False{} None{}:
      E.no({Maybe.is_some(&2, S.Tm, S.step.let(Bool.and(S.q.live(S.Q1{}), Bool.not(False{})), None{}, Bool.or(Bool.not(S.q.eq(S.Q1{}, S.Q2{})), S.data(v)), S.Q1{}, v, f)) == True{} : Bool}, ih)
    case S.Q2{} True{} b:
      stepif.some(Bool.or(False{}, S.data(v)), S.inst(f, v), dk({==}, {==}))
    case S.Q2{} False{} Some{y}:
      {==}
    case S.Q2{} False{} None{}:
      E.no({Maybe.is_some(&2, S.Tm, S.step.let(Bool.and(S.q.live(S.Q2{}), Bool.not(False{})), None{}, Bool.or(Bool.not(S.q.eq(S.Q2{}, S.Q2{})), S.data(v)), S.Q2{}, v, f)) == True{} : Bool}, ih)

def let.pg(+bk: S.Book, +w: S.WellTyped(bk), +q: S.Q, +v: S.Tm, -f: S.Tm, -V: S.Tm, dv: S.Typed<bk, [], v, V>, dV: S.When<S.q.eq(q, S.Q2{}), S.Typed<bk, [], V, S.T2()>>, ihv: PG(bk, v)) -> PG(bk, S.Let{q, v, f}):
  let.go(bk, q, v, f, S.val(v, False{}, bk), S.step(v, False{}, bk), ihv, eq => vv => Dt.data(bk, w, v, V, vv, dv, when.q(bk, q, V, eq, dV)))

# a meet: its sides step, or are two quantities, which meet
def meet.b(+bk: S.Book, +i: Nat, +b: S.Tm, mi: {S.mem(S.QS(), i) == True{} : Bool}, evb: {C.vt(b) == 12n : Nat}, db: S.Typed<bk, [], b, S.Enu{S.QS()}>) -> {Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, b)) == True{} : Bool}:
  match b:
    case S.Lab{j}:
      stepif.some(Bool.and(S.mem(S.QS(), i), S.mem(S.QS(), j)), S.qmin(S.Lab{i}, S.Lab{j}), Cl.and.i(S.mem(S.QS(), i), S.mem(S.QS(), j), mi, Pr.lab.in(bk, [], j, S.QS(), db)))
    case S.Var{i}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Var{i})) == True{} : Bool}, K.ne(C.vt(S.Var{i}), 12n, evb, {==}))
    case S.Ref{r}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Ref{r})) == True{} : Bool}, K.ne(C.vt(S.Ref{r}), 12n, evb, {==}))
    case S.Ann{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Ann{y, z})) == True{} : Bool}, K.ne(C.vt(S.Ann{y, z}), 12n, evb, {==}))
    case S.Let{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Let{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.Let{l, y, z}), 12n, evb, {==}))
    case S.Typ{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Typ{y})) == True{} : Bool}, K.ne(C.vt(S.Typ{y}), 12n, evb, {==}))
    case S.Min{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Min{y, z})) == True{} : Bool}, K.ne(C.vt(S.Min{y, z}), 12n, evb, {==}))
    case S.All{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.All{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.All{l, y, z}), 12n, evb, {==}))
    case S.Lam{l, y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Lam{l, y})) == True{} : Bool}, K.ne(C.vt(S.Lam{l, y}), 12n, evb, {==}))
    case S.Ap{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Ap{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.Ap{l, y, z}), 12n, evb, {==}))
    case S.Sig{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Sig{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.Sig{l, y, z}), 12n, evb, {==}))
    case S.Tup{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Tup{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.Tup{l, y, z}), 12n, evb, {==}))
    case S.Prj{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Prj{y})) == True{} : Bool}, K.ne(C.vt(S.Prj{y}), 12n, evb, {==}))
    case S.Enu{ks}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Enu{ks})) == True{} : Bool}, K.ne(C.vt(S.Enu{ks}), 12n, evb, {==}))
    case S.Mat{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Mat{l, y, z})) == True{} : Bool}, K.ne(C.vt(S.Mat{l, y, z}), 12n, evb, {==}))
    case S.Efq{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Efq{})) == True{} : Bool}, K.ne(C.vt(S.Efq{}), 12n, evb, {==}))
    case S.Eql{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Eql{y, z, o})) == True{} : Bool}, K.ne(C.vt(S.Eql{y, z, o}), 12n, evb, {==}))
    case S.Rfl{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Rfl{})) == True{} : Bool}, K.ne(C.vt(S.Rfl{}), 12n, evb, {==}))
    case S.Rwt{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lab{i}, S.Rwt{y, z, o})) == True{} : Bool}, K.ne(C.vt(S.Rwt{y, z, o}), 12n, evb, {==}))

def meet.a(+bk: S.Book, +a: S.Tm, +b: S.Tm, eva: {C.vt(a) == 12n : Nat}, evb: {C.vt(b) == 12n : Nat}, da: S.Typed<bk, [], a, S.Enu{S.QS()}>, db: S.Typed<bk, [], b, S.Enu{S.QS()}>) -> {Maybe.is_some(&2, S.Tm, S.meet(a, b)) == True{} : Bool}:
  match a:
    case S.Lab{j}:
      meet.b(bk, j, b, Pr.lab.in(bk, [], j, S.QS(), da), evb, db)
    case S.Var{i}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Var{i}, b)) == True{} : Bool}, K.ne(C.vt(S.Var{i}), 12n, eva, {==}))
    case S.Ref{r}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Ref{r}, b)) == True{} : Bool}, K.ne(C.vt(S.Ref{r}), 12n, eva, {==}))
    case S.Ann{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Ann{y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Ann{y, z}), 12n, eva, {==}))
    case S.Let{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Let{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Let{l, y, z}), 12n, eva, {==}))
    case S.Typ{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Typ{y}, b)) == True{} : Bool}, K.ne(C.vt(S.Typ{y}), 12n, eva, {==}))
    case S.Min{y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Min{y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Min{y, z}), 12n, eva, {==}))
    case S.All{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.All{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.All{l, y, z}), 12n, eva, {==}))
    case S.Lam{l, y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Lam{l, y}, b)) == True{} : Bool}, K.ne(C.vt(S.Lam{l, y}), 12n, eva, {==}))
    case S.Ap{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Ap{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Ap{l, y, z}), 12n, eva, {==}))
    case S.Sig{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Sig{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Sig{l, y, z}), 12n, eva, {==}))
    case S.Tup{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Tup{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Tup{l, y, z}), 12n, eva, {==}))
    case S.Prj{y}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Prj{y}, b)) == True{} : Bool}, K.ne(C.vt(S.Prj{y}), 12n, eva, {==}))
    case S.Enu{ks}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Enu{ks}, b)) == True{} : Bool}, K.ne(C.vt(S.Enu{ks}), 12n, eva, {==}))
    case S.Mat{l, y, z}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Mat{l, y, z}, b)) == True{} : Bool}, K.ne(C.vt(S.Mat{l, y, z}), 12n, eva, {==}))
    case S.Efq{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Efq{}, b)) == True{} : Bool}, K.ne(C.vt(S.Efq{}), 12n, eva, {==}))
    case S.Eql{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Eql{y, z, o}, b)) == True{} : Bool}, K.ne(C.vt(S.Eql{y, z, o}), 12n, eva, {==}))
    case S.Rfl{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Rfl{}, b)) == True{} : Bool}, K.ne(C.vt(S.Rfl{}), 12n, eva, {==}))
    case S.Rwt{y, z, o}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.meet(S.Rwt{y, z, o}, b)) == True{} : Bool}, K.ne(C.vt(S.Rwt{y, z, o}), 12n, eva, {==}))

def min.go(-bk: S.Book, -a: S.Tm, -b: S.Tm, sa: Maybe<&2, S.Tm>, va: Bool, sb: Maybe<&2, S.Tm>, vb: Bool, iha: {Bool.or(va, Maybe.is_some(&2, S.Tm, sa)) == True{} : Bool}, ihb: {Bool.or(vb, Maybe.is_some(&2, S.Tm, sb)) == True{} : Bool}, mt: {va == True{} : Bool} -> {vb == True{} : Bool} -> {Maybe.is_some(&2, S.Tm, S.meet(a, b)) == True{} : Bool}) -> {Maybe.is_some(&2, S.Tm, S.step.min(sa, va, sb, a, b)) == True{} : Bool}:
  match sa va sb vb:
    case Some{c} x y z:
      {==}
    case None{} False{} y z:
      E.no({Maybe.is_some(&2, S.Tm, S.step.min(None{}, False{}, y, a, b)) == True{} : Bool}, iha)
    case None{} True{} Some{d} z:
      {==}
    case None{} True{} None{} False{}:
      E.no({Maybe.is_some(&2, S.Tm, S.step.min(None{}, True{}, None{}, a, b)) == True{} : Bool}, ihb)
    case None{} True{} None{} True{}:
      mt({==}, {==})

def min.pg(+bk: S.Book, +w: S.WellTyped(bk), +a: S.Tm, +b: S.Tm, +da: S.Typed<bk, [], a, S.Enu{S.QS()}>, +db: S.Typed<bk, [], b, S.Enu{S.QS()}>, iha: PG(bk, a), ihb: PG(bk, b)) -> PG(bk, S.Min{a, b}):
  min.go(bk, a, b, S.step(a, False{}, bk), S.val(a, False{}, bk), S.step(b, False{}, bk), S.val(b, False{}, bk), iha, ihb,
    va => vb => meet.a(bk, a, b,
      C.vform(bk, w, a, S.Enu{S.QS()}, S.Enu{S.QS()}, va, da, K.refl(bk, S.Enu{S.QS()}), {==}),
      C.vform(bk, w, b, S.Enu{S.QS()}, S.Enu{S.QS()}, vb, db, K.refl(bk, S.Enu{S.QS()}), {==}), da, db))

# a pair: its first field steps where it runs, or its second does, or it
# is a value
def tup.go(-bk: S.Book, -q: S.Q, -a: S.Tm, -b: S.Tm, lq: Bool, va: Bool, sa: Maybe<&2, S.Tm>, vb: Bool, sb: Maybe<&2, S.Tm>, iha: {Bool.or(va, Maybe.is_some(&2, S.Tm, sa)) == True{} : Bool}, ihb: {Bool.or(vb, Maybe.is_some(&2, S.Tm, sb)) == True{} : Bool}) -> {Bool.or(Bool.and(Bool.or(Bool.not(lq), va), vb), Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(lq, Bool.not(va)), False{}, sa, sb, q, a, b))) == True{} : Bool}:
  match lq va sa vb sb:
    case True{} False{} Some{c} y z:
      {==}
    case True{} False{} None{} y z:
      E.no({Bool.or(Bool.and(Bool.or(Bool.not(True{}), False{}), y), Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(True{}, Bool.not(False{})), False{}, None{}, z, q, a, b))) == True{} : Bool}, iha)
    case True{} True{} x y Some{d}:
      or.r(y, Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(True{}, Bool.not(True{})), False{}, x, Some{d}, q, a, b)), {==})
    case True{} True{} x True{} None{}:
      {==}
    case True{} True{} x False{} None{}:
      E.no({Bool.or(Bool.and(Bool.or(Bool.not(True{}), True{}), False{}), Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(True{}, Bool.not(True{})), False{}, x, None{}, q, a, b))) == True{} : Bool}, ihb)
    case False{} v x y Some{d}:
      or.r(y, Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(False{}, Bool.not(v)), False{}, x, Some{d}, q, a, b)), {==})
    case False{} v x True{} None{}:
      {==}
    case False{} v x False{} None{}:
      E.no({Bool.or(Bool.and(Bool.or(Bool.not(False{}), v), False{}), Maybe.is_some(&2, S.Tm, S.step.tup(Bool.and(False{}, Bool.not(v)), False{}, x, None{}, q, a, b))) == True{} : Bool}, ihb)

def tup.pg(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, iha: PG(bk, a), ihb: PG(bk, b)) -> PG(bk, S.Tup{q, a, b}):
  tup.go(bk, q, a, b, S.q.live(q), S.val(a, False{}, bk), S.step(a, False{}, bk), S.val(b, False{}, bk), S.step(b, False{}, bk), iha, ihb)

# a rewrite: its proof steps, or is {==}, and then the rewrite steps
def rwt.go(-P0: S.Tm, -f: S.Tm, se: Maybe<&2, S.Tm>, ve: Bool, ihe: {Bool.or(ve, Maybe.is_some(&2, S.Tm, se)) == True{} : Bool}, nv: {ve == True{} : Bool} -> Empty) -> {Maybe.is_some(&2, S.Tm, S.step.rwt(se, P0, f)) == True{} : Bool}:
  match se ve:
    case Some{d} x:
      {==}
    case None{} True{}:
      Empty.absurd({Maybe.is_some(&2, S.Tm, S.step.rwt(None{}, P0, f)) == True{} : Bool}, nv({==}))
    case None{} False{}:
      E.no({Maybe.is_some(&2, S.Tm, S.step.rwt(None{}, P0, f)) == True{} : Bool}, ihe)

def rwt.pg(+bk: S.Book, +w: S.WellTyped(bk), +e: S.Tm, -P0: S.Tm, -f: S.Tm, +a: S.Tm, +b: S.Tm, +A: S.Tm, +de: S.Typed<bk, [], e, S.Eql{a, b, A}>, ihe: PG(bk, e)) -> PG(bk, S.Rwt{e, P0, f}):
  match e:
    case S.Rfl{}:
      {==}
    case S.Var{i}:
      rwt.go(P0, f, S.step(S.Var{i}, False{}, bk), S.val(S.Var{i}, False{}, bk), ihe, ev => K.ne(C.vt(S.Var{i}), 16n, C.vform(bk, w, S.Var{i}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Ref{r}:
      rwt.go(P0, f, S.step(S.Ref{r}, False{}, bk), S.val(S.Ref{r}, False{}, bk), ihe, ev => K.ne(C.vt(S.Ref{r}), 16n, C.vform(bk, w, S.Ref{r}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Ann{y, z}:
      rwt.go(P0, f, S.step(S.Ann{y, z}, False{}, bk), S.val(S.Ann{y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Ann{y, z}), 16n, C.vform(bk, w, S.Ann{y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Let{l, y, z}:
      rwt.go(P0, f, S.step(S.Let{l, y, z}, False{}, bk), S.val(S.Let{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Let{l, y, z}), 16n, C.vform(bk, w, S.Let{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Typ{y}:
      rwt.go(P0, f, S.step(S.Typ{y}, False{}, bk), S.val(S.Typ{y}, False{}, bk), ihe, ev => K.ne(C.vt(S.Typ{y}), 16n, C.vform(bk, w, S.Typ{y}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Min{y, z}:
      rwt.go(P0, f, S.step(S.Min{y, z}, False{}, bk), S.val(S.Min{y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Min{y, z}), 16n, C.vform(bk, w, S.Min{y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.All{l, y, z}:
      rwt.go(P0, f, S.step(S.All{l, y, z}, False{}, bk), S.val(S.All{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.All{l, y, z}), 16n, C.vform(bk, w, S.All{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Lam{l, y}:
      rwt.go(P0, f, S.step(S.Lam{l, y}, False{}, bk), S.val(S.Lam{l, y}, False{}, bk), ihe, ev => K.ne(C.vt(S.Lam{l, y}), 16n, C.vform(bk, w, S.Lam{l, y}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Ap{l, y, z}:
      rwt.go(P0, f, S.step(S.Ap{l, y, z}, False{}, bk), S.val(S.Ap{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Ap{l, y, z}), 16n, C.vform(bk, w, S.Ap{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Sig{l, y, z}:
      rwt.go(P0, f, S.step(S.Sig{l, y, z}, False{}, bk), S.val(S.Sig{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Sig{l, y, z}), 16n, C.vform(bk, w, S.Sig{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Tup{l, y, z}:
      rwt.go(P0, f, S.step(S.Tup{l, y, z}, False{}, bk), S.val(S.Tup{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Tup{l, y, z}), 16n, C.vform(bk, w, S.Tup{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Prj{y}:
      rwt.go(P0, f, S.step(S.Prj{y}, False{}, bk), S.val(S.Prj{y}, False{}, bk), ihe, ev => K.ne(C.vt(S.Prj{y}), 16n, C.vform(bk, w, S.Prj{y}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Enu{ks}:
      rwt.go(P0, f, S.step(S.Enu{ks}, False{}, bk), S.val(S.Enu{ks}, False{}, bk), ihe, ev => K.ne(C.vt(S.Enu{ks}), 16n, C.vform(bk, w, S.Enu{ks}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Lab{l}:
      rwt.go(P0, f, S.step(S.Lab{l}, False{}, bk), S.val(S.Lab{l}, False{}, bk), ihe, ev => K.ne(C.vt(S.Lab{l}), 16n, C.vform(bk, w, S.Lab{l}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Mat{l, y, z}:
      rwt.go(P0, f, S.step(S.Mat{l, y, z}, False{}, bk), S.val(S.Mat{l, y, z}, False{}, bk), ihe, ev => K.ne(C.vt(S.Mat{l, y, z}), 16n, C.vform(bk, w, S.Mat{l, y, z}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Efq{}:
      rwt.go(P0, f, S.step(S.Efq{}, False{}, bk), S.val(S.Efq{}, False{}, bk), ihe, ev => K.ne(C.vt(S.Efq{}), 16n, C.vform(bk, w, S.Efq{}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Eql{y, z, o}:
      rwt.go(P0, f, S.step(S.Eql{y, z, o}, False{}, bk), S.val(S.Eql{y, z, o}, False{}, bk), ihe, ev => K.ne(C.vt(S.Eql{y, z, o}), 16n, C.vform(bk, w, S.Eql{y, z, o}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))
    case S.Rwt{y, z, o}:
      rwt.go(P0, f, S.step(S.Rwt{y, z, o}, False{}, bk), S.val(S.Rwt{y, z, o}, False{}, bk), ihe, ev => K.ne(C.vt(S.Rwt{y, z, o}), 16n, C.vform(bk, w, S.Rwt{y, z, o}, S.Eql{a, b, A}, S.Eql{a, b, A}, ev, de, K.refl(bk, S.Eql{a, b, A}), {==}), {==}))

# A typed term with no variable in scope is a value, or it steps: by
# induction on the typing.
def prog(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, -g: List<&2, S.Tm>, -t: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, t, T0>, +eg: {g == [] : List<&2, S.Tm>}) -> PG(bk, t):
  match d:
    case S.Typed.var{i, A, at, et, eT}:
      Empty.absurd(PG(bk, t), (%X.at.nil(g, A, i, eg, at) : X.IsNone(_); Unit{}))
    case S.Typed.ref{+k, +D, +v, +s, at, et, eT}:
      pmv(bk, t, S.Ref{k}, et, ref.pg(bk, w, af, k, S.sub(D, s), S.Typed.ref{k, D, v, s, at, {==}, {==}}))
    case S.Typed.ann{x, dT, dx, et}:
      pmv(bk, t, S.Ann{x, T0}, et, {==})
    case S.Typed.let{+q, +v, f, V, +dv, dV, df, et}:
      pmv(bk, t, S.Let{q, v, f}, et, let.pg(bk, w, q, v, f, V, gm(bk, g, v, V, eg, dv), wm(bk, g, S.q.eq(q, S.Q2{}), V, S.T2(), eg, dV), prog(bk, w, af, g, v, V, dv, eg)))
    case S.Typed.typ{q, dq, et, eT}:
      pmv(bk, t, S.Typ{q}, et, {==})
    case S.Typed.min{+a, +b, +da, +db, et, eT}:
      pmv(bk, t, S.Min{a, b}, et, min.pg(bk, w, a, b, gm(bk, g, a, S.Enu{S.QS()}, eg, da), gm(bk, g, b, S.Enu{S.QS()}, eg, db), prog(bk, w, af, g, a, S.Enu{S.QS()}, da, eg), prog(bk, w, af, g, b, S.Enu{S.QS()}, db, eg)))
    case S.Typed.all{q, A, B, dA, dB, et, eT}:
      pmv(bk, t, S.All{q, A, B}, et, {==})
    case S.Typed.lam{p, q, A, B, f, lv, dA, df, et, eT}:
      pmv(bk, t, S.Lam{q, f}, et, {==})
    case S.Typed.ap{+q, +f, +x, +A, +B, +df, +dx, et, eT}:
      pmv(bk, t, S.Ap{q, f, x}, et, ap.pg(bk, w, af, q, f, x, A, B, gm(bk, g, f, S.All{q, A, B}, eg, df), gm(bk, g, x, A, eg, dx), prog(bk, w, af, g, f, S.All{q, A, B}, df, eg), prog(bk, w, af, g, x, A, dx, eg)))
    case S.Typed.sig{q, A, B, k, dA, dB, et, eT}:
      pmv(bk, t, S.Sig{q, A, B}, et, {==})
    case S.Typed.tup{+q, +a, +b, A, B, da, db, et, eT}:
      pmv(bk, t, S.Tup{q, a, b}, et, tup.pg(bk, q, a, b, prog(bk, w, af, g, a, A, da, eg), prog(bk, w, af, g, b, S.inst(B, a), db, eg)))
    case S.Typed.prj{q, r, h, A, B, P0, lv, dh, et, eT}:
      pmv(bk, t, S.Prj{h}, et, {==})
    case S.Typed.enu{ks, et, eT}:
      pmv(bk, t, S.Enu{ks}, et, {==})
    case S.Typed.lab{k, ks, mm, et, eT}:
      pmv(bk, t, S.Lab{k}, et, {==})
    case S.Typed.mat{q, k, ks, h, m, P0, lv, mm, dh, dm, et, eT}:
      pmv(bk, t, S.Mat{k, h, m}, et, {==})
    case S.Typed.efq{q, P0, lv, et, eT}:
      pmv(bk, t, S.Efq{}, et, {==})
    case S.Typed.eql{a, b, A, dA, da, db, et, eT}:
      pmv(bk, t, S.Eql{a, b, A}, et, {==})
    case S.Typed.rfl{a, b, A, c, et, eT}:
      pmv(bk, t, S.Rfl{}, et, {==})
    case S.Typed.rwt{+e, P0, f, +a, +b, +A, +de, dP, fit, df, et}:
      pmv(bk, t, S.Rwt{e, P0, f}, et, rwt.pg(bk, w, e, P0, f, a, b, A, gm(bk, g, e, S.Eql{a, b, A}, eg, de), prog(bk, w, af, g, e, S.Eql{a, b, A}, de, eg)))
    case S.Typed.conv{U, d2, fit}:
      prog(bk, w, af, g, t, U, d2, eg)

# In a well typed book whose bodies are affine, a closed typed term is a
# value or it steps.
def progress(+bk: S.Book, +w: S.WellTyped(bk), +af: {affs(bk) == True{} : Bool}, -t: S.Tm, -T0: S.Tm, d: S.Typed<bk, [], t, T0>) -> PG(bk, t):
  prog(bk, w, af, [], t, T0, d, {==})
