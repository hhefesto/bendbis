import Base
import ../../Spec.bend as S
import ./Logic.bend as G

# Terms: which form a term has, and that two forms are two terms.

# the form of a term, as a number
def tag(t: S.Tm) -> Nat:
  match t:
    case S.Var{i}:
      0n
    case S.Ref{k}:
      1n
    case S.Ann{x, T}:
      2n
    case S.Let{q, v, f}:
      3n
    case S.Typ{q}:
      4n
    case S.Min{a, b}:
      5n
    case S.All{q, A, B}:
      6n
    case S.Lam{q, f}:
      7n
    case S.Ap{q, f, x}:
      8n
    case S.Sig{q, A, B}:
      9n
    case S.Tup{q, a, b}:
      10n
    case S.Prj{h}:
      11n
    case S.Enu{ks}:
      12n
    case S.Lab{k}:
      13n
    case S.Mat{k, h, m}:
      14n
    case S.Efq{}:
      15n
    case S.Eql{a, b, T}:
      16n
    case S.Rfl{}:
      17n
    case S.Rwt{e, P, f}:
      18n

# t has form n. A clash of forms is refuted through it: with
# e : {a == b : S.Tm}, a of form n and b of another,
# (%e : At(n, _); Unit{}) is a proof of Empty.
def At(n: Nat, t: S.Tm) -> Type:
  G.So(Nat.is_eq(n, tag(t)))

# A term's parts: its first, second and third term, its number, its
# quantity. With Equal.cong they take an equation of two terms of one form
# to the equations of their parts.
def c1(t: S.Tm) -> S.Tm:
  match t:
    case S.Ann{x, T}:
      x
    case S.Let{q, v, f}:
      v
    case S.Typ{q}:
      q
    case S.Min{a, b}:
      a
    case S.All{q, A, B}:
      A
    case S.Lam{q, f}:
      f
    case S.Ap{q, f, x}:
      f
    case S.Sig{q, A, B}:
      A
    case S.Tup{q, a, b}:
      a
    case S.Prj{h}:
      h
    case S.Mat{k, h, m}:
      h
    case S.Eql{a, b, T}:
      a
    case S.Rwt{e, P, f}:
      e
    case o:
      S.Efq{}

def c2(t: S.Tm) -> S.Tm:
  match t:
    case S.Ann{x, T}:
      T
    case S.Let{q, v, f}:
      f
    case S.Min{a, b}:
      b
    case S.All{q, A, B}:
      B
    case S.Ap{q, f, x}:
      x
    case S.Sig{q, A, B}:
      B
    case S.Tup{q, a, b}:
      b
    case S.Mat{k, h, m}:
      m
    case S.Eql{a, b, T}:
      b
    case S.Rwt{e, P, f}:
      P
    case o:
      S.Efq{}

def c3(t: S.Tm) -> S.Tm:
  match t:
    case S.Eql{a, b, T}:
      T
    case S.Rwt{e, P, f}:
      f
    case o:
      S.Efq{}

def cn(t: S.Tm) -> Nat:
  match t:
    case S.Var{i}:
      i
    case S.Ref{k}:
      k
    case S.Lab{k}:
      k
    case S.Mat{k, h, m}:
      k
    case o:
      0n

def cq(t: S.Tm) -> S.Q:
  match t:
    case S.Let{q, v, f}:
      q
    case S.All{q, A, B}:
      q
    case S.Lam{q, f}:
      q
    case S.Ap{q, f, x}:
      q
    case S.Sig{q, A, B}:
      q
    case S.Tup{q, a, b}:
      q
    case o:
      S.Q0{}

# Equal parts make equal wholes: F is the form, as a function of its
# terms.
def e1(-F: S.Tm -> S.Tm, -a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {F(a) == F(b) : S.Tm}:
  %e : {F(a) == F(_) : S.Tm}
  {==}

def e2(-F: S.Tm -> S.Tm -> S.Tm, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {F(a, c) == F(b, d) : S.Tm}:
  %e : {F(a, c) == F(_, d) : S.Tm}
  %f : {F(a, c) == F(a, _) : S.Tm}
  {==}

def e3(-F: S.Tm -> S.Tm -> S.Tm -> S.Tm, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, -x: S.Tm, -y: S.Tm, e: {a == b : S.Tm}, f: {c == d : S.Tm}, g: {x == y : S.Tm}) -> {F(a, c, x) == F(b, d, y) : S.Tm}:
  %e : {F(a, c, x) == F(_, d, y) : S.Tm}
  %f : {F(a, c, x) == F(a, _, y) : S.Tm}
  %g : {F(a, c, x) == F(a, c, _) : S.Tm}
  {==}

# a variable's number
def e.var(-i: Nat, -j: Nat, e: {i == j : Nat}) -> {S.Var{i} == S.Var{j} : S.Tm}:
  %e : {S.Var{i} == S.Var{_} : S.Tm}
  {==}

def var.inj(-i: Nat, -j: Nat, e: {S.Var{i} == S.Var{j} : S.Tm}) -> {i == j : Nat}:
  %e : {i == cn(_) : Nat}
  {==}
