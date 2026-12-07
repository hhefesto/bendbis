import Base
import ../../Spec.bend as S
import ./Tm.bend as T

# What a step can be, read off the term it starts from.

# a step, between terms equal to its two, each under a map
def mv(-bk: S.Book, -F: S.Tm -> S.Tm, -G: S.Tm -> S.Tm, -t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, p: S.Par<bk, F(t2), G(u2)>) -> S.Par<bk, F(t), G(u)>:
  %Equal.sym(S.Tm, t, t2, et) : S.Par<bk, F(_), G(u)>
  %Equal.sym(S.Tm, u, u2, eu) : S.Par<bk, F(t2), G(_)>
  p

# A step from a meet goes into its two sides, or it is the meet of what
# they step to.
type MinInv<-bk: S.Book, -a: S.Tm, -b: S.Tm, -u: S.Tm> is Data:
  MinInv.in{e: {u == S.Min{T.c1(u), T.c2(u)} : S.Tm}, pa: S.Par<bk, a, T.c1(u)>, pb: S.Par<bk, b, T.c2(u)>}
  MinInv.meet{c: S.Tm, d: S.Tm, pa: S.Par<bk, a, c>, pb: S.Par<bk, b, d>, e: {u == S.qmin(c, d) : S.Tm}}

# A step from a lambda is to a lambda, body to body; from a match, to a
# match; from a pair, to a pair; from an equality type, to one; and a
# label or {==} stays what it is. Of the other forms this says nothing.
def Inv(-bk: S.Book, t: S.Tm, -u: S.Tm) -> Type:
  match t:
    case S.Lam{q, f}:
      {u == S.Lam{T.cq(u), T.c1(u)} : S.Tm} & S.Par<bk, f, T.c1(u)>
    case S.Prj{h}:
      {u == S.Prj{T.c1(u)} : S.Tm} & S.Par<bk, h, T.c1(u)>
    case S.Tup{r, a, b}:
      {u == S.Tup{r, T.c1(u), T.c2(u)} : S.Tm} & (S.Par<bk, a, T.c1(u)> & S.Par<bk, b, T.c2(u)>)
    case S.Mat{k, h, m}:
      {u == S.Mat{k, T.c1(u), T.c2(u)} : S.Tm} & (S.Par<bk, h, T.c1(u)> & S.Par<bk, m, T.c2(u)>)
    case S.Eql{a, b, A}:
      {u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm} & (S.Par<bk, a, T.c1(u)> & (S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>))
    case S.All{q, A, B}:
      {u == S.All{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>)
    case S.Sig{q, A, B}:
      {u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>)
    case S.Typ{q}:
      {u == S.Typ{T.c1(u)} : S.Tm} & S.Par<bk, q, T.c1(u)>
    case S.Min{a, b}:
      MinInv<bk, a, b, u>
    case S.Enu{ks}:
      {u == S.Enu{ks} : S.Tm}
    case S.Lab{k}:
      {u == S.Lab{k} : S.Tm}
    case S.Rfl{}:
      {u == S.Rfl{} : S.Tm}
    case o:
      Unit

def mvT(-bk: S.Book, -t: S.Tm, -t2: S.Tm, -u: S.Tm, et: {t == t2 : S.Tm}, x: Inv(bk, t2, u)) -> Inv(bk, t, u):
  %Equal.sym(S.Tm, t, t2, et) : Inv(bk, _, u)
  x

def mvI(-bk: S.Book, -t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, x: Inv(bk, t2, u2)) -> Inv(bk, t, u):
  %Equal.sym(S.Tm, t, t2, et) : Inv(bk, _, u)
  %Equal.sym(S.Tm, u, u2, eu) : Inv(bk, t2, _)
  x

def inv(-bk: S.Book, -t: S.Tm, -u: S.Tm, p: S.Par<bk, t, u>) -> Inv(bk, t, u):
  match p:
    case S.Par.var{i, et, eu}:
      mvT(bk, t, S.Var{i}, u, et, Unit{})
    case S.Par.ref{k, et, eu}:
      mvT(bk, t, S.Ref{k}, u, et, Unit{})
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      mvT(bk, t, S.Ann{x, A}, u, et, Unit{})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      mvT(bk, t, S.Let{q, v, f}, u, et, Unit{})
    case S.Par.typ{q, r, pq, et, eu}:
      mvI(bk, t, S.Typ{q}, u, S.Typ{r}, et, eu, ({==}, pq))
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      mvI(bk, t, S.Min{a, b}, u, S.Min{c, d}, et, eu, MinInv.in{{==}, pa, pb})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      mvI(bk, t, S.All{q, A, B}, u, S.All{q, C, D}, et, eu, ({==}, (pA, pB)))
    case S.Par.lam{q, p, f, g, pf, ok, et, eu}:
      mvI(bk, t, S.Lam{q, f}, u, S.Lam{p, g}, et, eu, ({==}, pf))
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      mvT(bk, t, S.Ap{q, f, x}, u, et, Unit{})
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      mvI(bk, t, S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu, ({==}, (pA, pB)))
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      mvI(bk, t, S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu, ({==}, (pa, pb)))
    case S.Par.prj{h, g, ph, et, eu}:
      mvI(bk, t, S.Prj{h}, u, S.Prj{g}, et, eu, ({==}, ph))
    case S.Par.enu{ks, et, eu}:
      mvI(bk, t, S.Enu{ks}, u, S.Enu{ks}, et, eu, {==})
    case S.Par.lab{k, et, eu}:
      mvI(bk, t, S.Lab{k}, u, S.Lab{k}, et, eu, {==})
    case S.Par.mat{k, h, g, m, n, ph, pm, et, eu}:
      mvI(bk, t, S.Mat{k, h, m}, u, S.Mat{k, g, n}, et, eu, ({==}, (ph, pm)))
    case S.Par.efq{et, eu}:
      mvT(bk, t, S.Efq{}, u, et, Unit{})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      mvI(bk, t, S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu, ({==}, (pa, (pb, pT))))
    case S.Par.rfl{et, eu}:
      mvI(bk, t, S.Rfl{}, u, S.Rfl{}, et, eu, {==})
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      mvT(bk, t, S.Rwt{e, P, f}, u, et, Unit{})
    case S.Par.delta{k, A, v, at, closed, et, eu}:
      mvT(bk, t, S.Ref{k}, u, et, Unit{})
    case S.Par.unann{x, y, A, px, et, eu}:
      mvT(bk, t, S.Ann{x, A}, u, et, Unit{})
    case S.Par.unlet{q, v, w, f, g, pv, pf, et, eu}:
      mvT(bk, t, S.Let{q, v, f}, u, et, Unit{})
    case S.Par.beta{q, p, f, g, x, y, pf, px, et, eu}:
      mvT(bk, t, S.Ap{q, S.Lam{p, f}, x}, u, et, Unit{})
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      mvT(bk, t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, et, Unit{})
    case S.Par.hit{q, k, h, g, m, ph, et, eu}:
      mvT(bk, t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, et, Unit{})
    case S.Par.miss{q, j, k, h, m, n, ne, pm, et, eu}:
      mvT(bk, t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, et, Unit{})
    case S.Par.cast{P, f, g, pf, et, eu}:
      mvT(bk, t, S.Rwt{S.Rfl{}, P, f}, u, et, Unit{})
    case S.Par.meet{a, c, b, d, pa, pb, et, eu}:
      mvI(bk, t, S.Min{a, b}, u, S.qmin(c, d), et, eu, MinInv.meet{c, d, pa, pb, {==}})

# A step from a label, known to be one by an equation, ends at it.
def lab.to(-bk: S.Book, -k: Nat, -a: S.Tm, -b: S.Tm, e: {S.Lab{k} == a : S.Tm}, p: S.Par<bk, a, b>) -> {S.Lab{k} == b : S.Tm}:
  Equal.sym(S.Tm, b, S.Lab{k}, inv(bk, S.Lab{k}, b, (%Equal.sym(S.Tm, S.Lab{k}, a, e) : S.Par<bk, _, b>; p)))

# The parts of what a step from a lambda, a match or a pair says.
# The parts of what a step from a lambda, a match or a pair says.
def lam.is(-bk: S.Book, -q: S.Q, -f: S.Tm, -u: S.Tm, p: S.Par<bk, S.Lam{q, f}, u>) -> {u == S.Lam{T.cq(u), T.c1(u)} : S.Tm}:
  Pair.fst({u == S.Lam{T.cq(u), T.c1(u)} : S.Tm}, S.Par<bk, f, T.c1(u)>, inv(bk, S.Lam{q, f}, u, p))

def lam.in(-bk: S.Book, -q: S.Q, -f: S.Tm, -u: S.Tm, p: S.Par<bk, S.Lam{q, f}, u>) -> S.Par<bk, f, T.c1(u)>:
  Pair.snd({u == S.Lam{T.cq(u), T.c1(u)} : S.Tm}, S.Par<bk, f, T.c1(u)>, inv(bk, S.Lam{q, f}, u, p))

def prj.is(-bk: S.Book, -h: S.Tm, -u: S.Tm, p: S.Par<bk, S.Prj{h}, u>) -> {u == S.Prj{T.c1(u)} : S.Tm}:
  Pair.fst({u == S.Prj{T.c1(u)} : S.Tm}, S.Par<bk, h, T.c1(u)>, inv(bk, S.Prj{h}, u, p))

def prj.in(-bk: S.Book, -h: S.Tm, -u: S.Tm, p: S.Par<bk, S.Prj{h}, u>) -> S.Par<bk, h, T.c1(u)>:
  Pair.snd({u == S.Prj{T.c1(u)} : S.Tm}, S.Par<bk, h, T.c1(u)>, inv(bk, S.Prj{h}, u, p))

def tup.is(-bk: S.Book, -r: S.Q, -a: S.Tm, -b: S.Tm, -u: S.Tm, p: S.Par<bk, S.Tup{r, a, b}, u>) -> {u == S.Tup{r, T.c1(u), T.c2(u)} : S.Tm}:
  Pair.fst({u == S.Tup{r, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & S.Par<bk, b, T.c2(u)>, inv(bk, S.Tup{r, a, b}, u, p))

def tup.fst(-bk: S.Book, -r: S.Q, -a: S.Tm, -b: S.Tm, -u: S.Tm, p: S.Par<bk, S.Tup{r, a, b}, u>) -> S.Par<bk, a, T.c1(u)>:
  Pair.fst(S.Par<bk, a, T.c1(u)>, S.Par<bk, b, T.c2(u)>, Pair.snd({u == S.Tup{r, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & S.Par<bk, b, T.c2(u)>, inv(bk, S.Tup{r, a, b}, u, p)))

def tup.snd(-bk: S.Book, -r: S.Q, -a: S.Tm, -b: S.Tm, -u: S.Tm, p: S.Par<bk, S.Tup{r, a, b}, u>) -> S.Par<bk, b, T.c2(u)>:
  Pair.snd(S.Par<bk, a, T.c1(u)>, S.Par<bk, b, T.c2(u)>, Pair.snd({u == S.Tup{r, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & S.Par<bk, b, T.c2(u)>, inv(bk, S.Tup{r, a, b}, u, p)))

def mat.is(-bk: S.Book, -k: Nat, -h: S.Tm, -m: S.Tm, -u: S.Tm, p: S.Par<bk, S.Mat{k, h, m}, u>) -> {u == S.Mat{k, T.c1(u), T.c2(u)} : S.Tm}:
  Pair.fst({u == S.Mat{k, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, h, T.c1(u)> & S.Par<bk, m, T.c2(u)>, inv(bk, S.Mat{k, h, m}, u, p))

def mat.fst(-bk: S.Book, -k: Nat, -h: S.Tm, -m: S.Tm, -u: S.Tm, p: S.Par<bk, S.Mat{k, h, m}, u>) -> S.Par<bk, h, T.c1(u)>:
  Pair.fst(S.Par<bk, h, T.c1(u)>, S.Par<bk, m, T.c2(u)>, Pair.snd({u == S.Mat{k, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, h, T.c1(u)> & S.Par<bk, m, T.c2(u)>, inv(bk, S.Mat{k, h, m}, u, p)))

def mat.snd(-bk: S.Book, -k: Nat, -h: S.Tm, -m: S.Tm, -u: S.Tm, p: S.Par<bk, S.Mat{k, h, m}, u>) -> S.Par<bk, m, T.c2(u)>:
  Pair.snd(S.Par<bk, h, T.c1(u)>, S.Par<bk, m, T.c2(u)>, Pair.snd({u == S.Mat{k, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, h, T.c1(u)> & S.Par<bk, m, T.c2(u)>, inv(bk, S.Mat{k, h, m}, u, p)))

def eql.is(-bk: S.Book, -a: S.Tm, -b: S.Tm, -A: S.Tm, -u: S.Tm, p: S.Par<bk, S.Eql{a, b, A}, u>) -> {u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm}:
  Pair.fst({u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & (S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>), inv(bk, S.Eql{a, b, A}, u, p))

def eql.fst(-bk: S.Book, -a: S.Tm, -b: S.Tm, -A: S.Tm, -u: S.Tm, p: S.Par<bk, S.Eql{a, b, A}, u>) -> S.Par<bk, a, T.c1(u)>:
  Pair.fst(S.Par<bk, a, T.c1(u)>, S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>, Pair.snd({u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & (S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>), inv(bk, S.Eql{a, b, A}, u, p)))

def eql.snd(-bk: S.Book, -a: S.Tm, -b: S.Tm, -A: S.Tm, -u: S.Tm, p: S.Par<bk, S.Eql{a, b, A}, u>) -> S.Par<bk, b, T.c2(u)>:
  Pair.fst(S.Par<bk, b, T.c2(u)>, S.Par<bk, A, T.c3(u)>, Pair.snd(S.Par<bk, a, T.c1(u)>, S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>, Pair.snd({u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm}, S.Par<bk, a, T.c1(u)> & (S.Par<bk, b, T.c2(u)> & S.Par<bk, A, T.c3(u)>), inv(bk, S.Eql{a, b, A}, u, p))))

# The same of a function type, a pair type and a set of labels.
def all.is(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.All{q, A, B}, u>) -> {u == S.All{q, T.c1(u), T.c2(u)} : S.Tm}:
  Pair.fst({u == S.All{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.All{q, A, B}, u, p))

def all.fst(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.All{q, A, B}, u>) -> S.Par<bk, A, T.c1(u)>:
  Pair.fst(S.Par<bk, A, T.c1(u)>, S.Par<bk, B, T.c2(u)>, Pair.snd({u == S.All{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.All{q, A, B}, u, p)))

def all.snd(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.All{q, A, B}, u>) -> S.Par<bk, B, T.c2(u)>:
  Pair.snd(S.Par<bk, A, T.c1(u)>, S.Par<bk, B, T.c2(u)>, Pair.snd({u == S.All{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.All{q, A, B}, u, p)))

def sig.is(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.Sig{q, A, B}, u>) -> {u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm}:
  Pair.fst({u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.Sig{q, A, B}, u, p))

def sig.fst(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.Sig{q, A, B}, u>) -> S.Par<bk, A, T.c1(u)>:
  Pair.fst(S.Par<bk, A, T.c1(u)>, S.Par<bk, B, T.c2(u)>, Pair.snd({u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.Sig{q, A, B}, u, p)))

def sig.snd(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, p: S.Par<bk, S.Sig{q, A, B}, u>) -> S.Par<bk, B, T.c2(u)>:
  Pair.snd(S.Par<bk, A, T.c1(u)>, S.Par<bk, B, T.c2(u)>, Pair.snd({u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm}, S.Par<bk, A, T.c1(u)> & S.Par<bk, B, T.c2(u)>, inv(bk, S.Sig{q, A, B}, u, p)))

def enu.is(-bk: S.Book, -ks: List<&2, Nat>, -u: S.Tm, p: S.Par<bk, S.Enu{ks}, u>) -> {u == S.Enu{ks} : S.Tm}:
  inv(bk, S.Enu{ks}, u, p)

def typ.is(-bk: S.Book, -q: S.Tm, -u: S.Tm, p: S.Par<bk, S.Typ{q}, u>) -> {u == S.Typ{T.c1(u)} : S.Tm}:
  Pair.fst({u == S.Typ{T.c1(u)} : S.Tm}, S.Par<bk, q, T.c1(u)>, inv(bk, S.Typ{q}, u, p))

def typ.in(-bk: S.Book, -q: S.Tm, -u: S.Tm, p: S.Par<bk, S.Typ{q}, u>) -> S.Par<bk, q, T.c1(u)>:
  Pair.snd({u == S.Typ{T.c1(u)} : S.Tm}, S.Par<bk, q, T.c1(u)>, inv(bk, S.Typ{q}, u, p))
