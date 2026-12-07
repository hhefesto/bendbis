import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Walk.bend as W

# What the kernel's small tests say: two quantities, two lists of labels
# and two terms that test equal are equal (teq.ok), and the bodies of a
# book that tests closed are closed (cl.at).

# no False is True
def no(-X: Type, e: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%e : G.So(Bool.not(_)); Unit{}))

def qeq(a: S.Q, b: S.Q, e: {S.q.eq(a, b) == True{} : Bool}) -> {a == b : S.Q}:
  match a b:
    case S.Q0{} S.Q0{}:
      {==}
    case S.Q0{} S.Q1{}:
      no({S.Q0{} == S.Q1{} : S.Q}, e)
    case S.Q0{} S.Q2{}:
      no({S.Q0{} == S.Q2{} : S.Q}, e)
    case S.Q1{} S.Q0{}:
      no({S.Q1{} == S.Q0{} : S.Q}, e)
    case S.Q1{} S.Q1{}:
      {==}
    case S.Q1{} S.Q2{}:
      no({S.Q1{} == S.Q2{} : S.Q}, e)
    case S.Q2{} S.Q0{}:
      no({S.Q2{} == S.Q0{} : S.Q}, e)
    case S.Q2{} S.Q1{}:
      no({S.Q2{} == S.Q1{} : S.Q}, e)
    case S.Q2{} S.Q2{}:
      {==}

def e.cons(-x: Nat, -y: Nat, -r: List<&2, Nat>, -s: List<&2, Nat>, e: {x == y : Nat}, f: {r == s : List<&2, Nat>}) -> {x <> r == y <> s : List<&2, Nat>}:
  %e : {x <> r == _ <> s : List<&2, Nat>}
  %f : {x <> r == x <> _ : List<&2, Nat>}
  {==}

def nats.ok(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {Kn.nats.eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, s}:
      no({[] == y <> s : List<&2, Nat>}, e)
    case Con{x, r} Nil{}:
      no({x <> r == [] : List<&2, Nat>}, e)
    case Con{x, r} Con{y, s}:
      e.cons(x, y, r, s, N.eq.yes(x, y, G.and.l(Nat.is_eq(x, y), Kn.nats.eq(r, s), e)), nats.ok(r, s, G.and.r(Nat.is_eq(x, y), Kn.nats.eq(r, s), e)))

# A term from its parts, by the number of its form.
def mk(n: Nat, +X: S.Tm) -> S.Tm:
  match n:
    case 0n:
      S.Var{T.cn(X)}
    case 1n:
      S.Ref{T.cn(X)}
    case 2n:
      S.Ann{T.c1(X), T.c2(X)}
    case 3n:
      S.Let{T.cq(X), T.c1(X), T.c2(X)}
    case 4n:
      S.Typ{T.c1(X)}
    case 5n:
      S.Min{T.c1(X), T.c2(X)}
    case 6n:
      S.All{T.cq(X), T.c1(X), T.c2(X)}
    case 7n:
      S.Lam{T.cq(X), T.c1(X)}
    case 8n:
      S.Ap{T.cq(X), T.c1(X), T.c2(X)}
    case 9n:
      S.Sig{T.cq(X), T.c1(X), T.c2(X)}
    case 10n:
      S.Tup{T.cq(X), T.c1(X), T.c2(X)}
    case 11n:
      S.Prj{T.c1(X)}
    case 12n:
      S.Enu{Kn.ce(X)}
    case 13n:
      S.Lab{T.cn(X)}
    case 14n:
      S.Mat{T.cn(X), T.c1(X), T.c2(X)}
    case 15n:
      S.Efq{}
    case 16n:
      S.Eql{T.c1(X), T.c2(X), T.c3(X)}
    case 17n:
      S.Rfl{}
    case 18n:
      S.Rwt{T.c1(X), T.c2(X), T.c3(X)}
    case o:
      X

# A term is its parts, put together by its form:
def re(+X: S.Tm) -> {X == mk(T.tag(X), X) : S.Tm}:
  match X:
    case S.Var{i}:
      {==}
    case S.Ref{r}:
      {==}
    case S.Ann{y, z}:
      {==}
    case S.Let{l, y, z}:
      {==}
    case S.Typ{y}:
      {==}
    case S.Min{y, z}:
      {==}
    case S.All{l, y, z}:
      {==}
    case S.Lam{l, y}:
      {==}
    case S.Ap{l, y, z}:
      {==}
    case S.Sig{l, y, z}:
      {==}
    case S.Tup{l, y, z}:
      {==}
    case S.Prj{y}:
      {==}
    case S.Enu{ks}:
      {==}
    case S.Lab{l}:
      {==}
    case S.Mat{l, y, z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{y, z, o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{y, z, o}:
      {==}

# so a term of form n is the form n of its parts.
def at(+X: S.Tm, -n: Nat, e: {T.tag(X) == n : Nat}) -> {X == mk(n, X) : S.Tm}:
  %e : {X == mk(_, X) : S.Tm}
  re(X)

def isf(+X: S.Tm, +n: Nat, e: {Nat.is_eq(T.tag(X), n) == True{} : Bool}) -> {X == mk(n, X) : S.Tm}:
  at(X, n, N.eq.yes(T.tag(X), n, e))

# a is m, and b is: so a is b
def fin(-a: S.Tm, -m: S.Tm, -b: S.Tm, e1: {a == m : S.Tm}, e2: {b == m : S.Tm}) -> {a == b : S.Tm}:
  Equal.trans(S.Tm, a, m, b, e1, Equal.sym(S.Tm, b, m, e2))

# equal parts, equal wholes: with a quantity, with a number
def e.q1(-F: S.Q -> S.Tm -> S.Tm, -q: S.Q, -p: S.Q, -a: S.Tm, -b: S.Tm, eq: {q == p : S.Q}, e: {a == b : S.Tm}) -> {F(q, a) == F(p, b) : S.Tm}:
  %eq : {F(q, a) == F(_, b) : S.Tm}
  %e : {F(q, a) == F(q, _) : S.Tm}
  {==}

def e.q2(-F: S.Q -> S.Tm -> S.Tm -> S.Tm, -q: S.Q, -p: S.Q, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, eq: {q == p : S.Q}, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {F(q, a, c) == F(p, b, d) : S.Tm}:
  %eq : {F(q, a, c) == F(_, b, d) : S.Tm}
  %e : {F(q, a, c) == F(q, _, d) : S.Tm}
  %f : {F(q, a, c) == F(q, a, _) : S.Tm}
  {==}

def e.n2(-F: Nat -> S.Tm -> S.Tm -> S.Tm, -q: Nat, -p: Nat, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, eq: {q == p : Nat}, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {F(q, a, c) == F(p, b, d) : S.Tm}:
  %eq : {F(q, a, c) == F(_, b, d) : S.Tm}
  %e : {F(q, a, c) == F(q, _, d) : S.Tm}
  %f : {F(q, a, c) == F(q, a, _) : S.Tm}
  {==}

# Two terms the kernel's test takes for one are one.
def teq.ok(+a: S.Tm, +b: S.Tm, +e: {Kn.teq(a, b) == True{} : Bool}) -> {a == b : S.Tm}:
  match a:
    case S.Var{i}:
      fin(S.Var{i}, S.Var{T.cn(b)}, b, Equal.cong(Nat, S.Tm, n => S.Var{n}, i, T.cn(b), N.eq.yes(i, T.cn(b), G.and.r(Nat.is_eq(T.tag(b), 0n), Nat.is_eq(i, T.cn(b)), e))), isf(b, 0n, G.and.l(Nat.is_eq(T.tag(b), 0n), Nat.is_eq(i, T.cn(b)), e)))
    case S.Ref{i}:
      fin(S.Ref{i}, S.Ref{T.cn(b)}, b, Equal.cong(Nat, S.Tm, n => S.Ref{n}, i, T.cn(b), N.eq.yes(i, T.cn(b), G.and.r(Nat.is_eq(T.tag(b), 1n), Nat.is_eq(i, T.cn(b)), e))), isf(b, 1n, G.and.l(Nat.is_eq(T.tag(b), 1n), Nat.is_eq(i, T.cn(b)), e)))
    case S.Ann{x, y}:
      fin(S.Ann{x, y}, S.Ann{T.c1(b), T.c2(b)}, b, T.e2(u => w => S.Ann{u, w}, x, T.c1(b), y, T.c2(b), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(T.tag(b), 2n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(T.tag(b), 2n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e)))), isf(b, 2n, G.and.l(Nat.is_eq(T.tag(b), 2n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e)))
    case S.Let{q, x, y}:
      fin(S.Let{q, x, y}, S.Let{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.Let{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 3n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 3n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 3n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 3n, G.and.l(Nat.is_eq(T.tag(b), 3n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Typ{x}:
      fin(S.Typ{x}, S.Typ{T.c1(b)}, b, T.e1(u => S.Typ{u}, x, T.c1(b), teq.ok(x, T.c1(b), G.and.r(Nat.is_eq(T.tag(b), 4n), Kn.teq(x, T.c1(b)), e))), isf(b, 4n, G.and.l(Nat.is_eq(T.tag(b), 4n), Kn.teq(x, T.c1(b)), e)))
    case S.Min{x, y}:
      fin(S.Min{x, y}, S.Min{T.c1(b), T.c2(b)}, b, T.e2(u => w => S.Min{u, w}, x, T.c1(b), y, T.c2(b), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(T.tag(b), 5n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(T.tag(b), 5n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e)))), isf(b, 5n, G.and.l(Nat.is_eq(T.tag(b), 5n), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), e)))
    case S.All{q, x, y}:
      fin(S.All{q, x, y}, S.All{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.All{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 6n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 6n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 6n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 6n, G.and.l(Nat.is_eq(T.tag(b), 6n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Lam{q, x}:
      fin(S.Lam{q, x}, S.Lam{T.cq(b), T.c1(b)}, b, e.q1(p => u => S.Lam{p, u}, q, T.cq(b), x, T.c1(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Kn.teq(x, T.c1(b)), G.and.r(Nat.is_eq(T.tag(b), 7n), Bool.and(S.q.eq(q, T.cq(b)), Kn.teq(x, T.c1(b))), e))), teq.ok(x, T.c1(b), G.and.r(S.q.eq(q, T.cq(b)), Kn.teq(x, T.c1(b)), G.and.r(Nat.is_eq(T.tag(b), 7n), Bool.and(S.q.eq(q, T.cq(b)), Kn.teq(x, T.c1(b))), e)))), isf(b, 7n, G.and.l(Nat.is_eq(T.tag(b), 7n), Bool.and(S.q.eq(q, T.cq(b)), Kn.teq(x, T.c1(b))), e)))
    case S.Ap{q, x, y}:
      fin(S.Ap{q, x, y}, S.Ap{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.Ap{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 8n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 8n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 8n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 8n, G.and.l(Nat.is_eq(T.tag(b), 8n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Sig{q, x, y}:
      fin(S.Sig{q, x, y}, S.Sig{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.Sig{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 9n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 9n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 9n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 9n, G.and.l(Nat.is_eq(T.tag(b), 9n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Tup{q, x, y}:
      fin(S.Tup{q, x, y}, S.Tup{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.Tup{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), G.and.l(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 10n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 10n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 10n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 10n, G.and.l(Nat.is_eq(T.tag(b), 10n), Bool.and(S.q.eq(q, T.cq(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Prj{x}:
      fin(S.Prj{x}, S.Prj{T.c1(b)}, b, T.e1(u => S.Prj{u}, x, T.c1(b), teq.ok(x, T.c1(b), G.and.r(Nat.is_eq(T.tag(b), 11n), Kn.teq(x, T.c1(b)), e))), isf(b, 11n, G.and.l(Nat.is_eq(T.tag(b), 11n), Kn.teq(x, T.c1(b)), e)))
    case S.Enu{ks}:
      fin(S.Enu{ks}, S.Enu{Kn.ce(b)}, b, Equal.cong(List<&2, Nat>, S.Tm, z => S.Enu{z}, ks, Kn.ce(b), nats.ok(ks, Kn.ce(b), G.and.r(Nat.is_eq(T.tag(b), 12n), Kn.nats.eq(ks, Kn.ce(b)), e))), isf(b, 12n, G.and.l(Nat.is_eq(T.tag(b), 12n), Kn.nats.eq(ks, Kn.ce(b)), e)))
    case S.Lab{i}:
      fin(S.Lab{i}, S.Lab{T.cn(b)}, b, Equal.cong(Nat, S.Tm, n => S.Lab{n}, i, T.cn(b), N.eq.yes(i, T.cn(b), G.and.r(Nat.is_eq(T.tag(b), 13n), Nat.is_eq(i, T.cn(b)), e))), isf(b, 13n, G.and.l(Nat.is_eq(T.tag(b), 13n), Nat.is_eq(i, T.cn(b)), e)))
    case S.Mat{k, x, y}:
      fin(S.Mat{k, x, y}, S.Mat{T.cn(b), T.c1(b), T.c2(b)}, b, e.n2(n => u => w => S.Mat{n, u, w}, k, T.cn(b), x, T.c1(b), y, T.c2(b), N.eq.yes(k, T.cn(b), G.and.l(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 14n), Bool.and(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 14n), Bool.and(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))), teq.ok(y, T.c2(b), G.and.r(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)), G.and.r(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b))), G.and.r(Nat.is_eq(T.tag(b), 14n), Bool.and(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e))))), isf(b, 14n, G.and.l(Nat.is_eq(T.tag(b), 14n), Bool.and(Nat.is_eq(k, T.cn(b)), Bool.and(Kn.teq(x, T.c1(b)), Kn.teq(y, T.c2(b)))), e)))
    case S.Efq{}:
      fin(S.Efq{}, S.Efq{}, b, {==}, isf(b, 15n, e))
    case S.Eql{x, y, z}:
      fin(S.Eql{x, y, z}, S.Eql{T.c1(b), T.c2(b), T.c3(b)}, b, T.e3(u => w => o => S.Eql{u, w, o}, x, T.c1(b), y, T.c2(b), z, T.c3(b), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 16n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e))), teq.ok(y, T.c2(b), G.and.l(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)), G.and.r(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 16n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e)))), teq.ok(z, T.c3(b), G.and.r(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)), G.and.r(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 16n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e))))), isf(b, 16n, G.and.l(Nat.is_eq(T.tag(b), 16n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e)))
    case S.Rfl{}:
      fin(S.Rfl{}, S.Rfl{}, b, {==}, isf(b, 17n, e))
    case S.Rwt{x, y, z}:
      fin(S.Rwt{x, y, z}, S.Rwt{T.c1(b), T.c2(b), T.c3(b)}, b, T.e3(u => w => o => S.Rwt{u, w, o}, x, T.c1(b), y, T.c2(b), z, T.c3(b), teq.ok(x, T.c1(b), G.and.l(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 18n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e))), teq.ok(y, T.c2(b), G.and.l(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)), G.and.r(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 18n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e)))), teq.ok(z, T.c3(b), G.and.r(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)), G.and.r(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b))), G.and.r(Nat.is_eq(T.tag(b), 18n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e))))), isf(b, 18n, G.and.l(Nat.is_eq(T.tag(b), 18n), Bool.and(Kn.teq(x, T.c1(b)), Bool.and(Kn.teq(y, T.c2(b)), Kn.teq(z, T.c3(b)))), e)))

# A book the kernel's test takes for closed: each body is closed.
def Cl(v: S.Tm) -> Type:
  {S.shift(v, 0n, 1n) == v : S.Tm}

def cl.at(bk: S.Book, k: Nat, -A: S.Tm, -v: S.Tm, +e: {Kn.closed(bk) == True{} : Bool}, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> {S.shift(v, 0n, 1n) == v : S.Tm}:
  match bk k:
    case Nil{} j:
      Empty.absurd({S.shift(v, 0n, 1n) == v : S.Tm}, (%at : W.NoDef(_); Unit{}))
    case Con{S.Def{A2, +v2}, r} 0n:
      %Equal.cong(Maybe<&2, S.Def>, S.Tm, m => W.dbo(W.und(m)), Some{S.Def{A2, v2}}, Some{S.Def{A, v}}, at) : Cl(_)
      teq.ok(S.shift(v2, 0n, 1n), v2, G.and.l(Kn.teq(S.shift(v2, 0n, 1n), v2), Kn.closed(r), e))
    case Con{S.Def{A2, +v2}, r} 1n+p:
      cl.at(r, p, A, v, G.and.r(Kn.teq(S.shift(v2, 0n, 1n), v2), Kn.closed(r), e), at)
