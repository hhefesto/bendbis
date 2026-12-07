import Base

# The words Bend's laws are said in.
#
# Bend is a fast, dependently typed, affine lambda calculus. This file is
# that calculus: its terms, what they compute to, which of them have which
# types, and how they run. It follows the declarative theory of upstream's
# kernel (bend2/bendtt.lean, its CLAIMS part) rule for rule, with these
# differences, all of form:
#
# - a name is a number: a def's is its place in the book, a label's is any;
# - a renaming is a shift and a substitution is a list of terms, since a
#   Bend function can be called once only;
# - a kind fits another by the checker's own rule (Qge), not by a claim
#   about every substitution, for the same reason;
# - running is a function (step), not a relation, and it has a second
#   mode that runs the two fields of a pair at once.
#
# None of this is notation: a Bend 2 program is written as upstream writes
# it, and the implementation reads it into a book.

# Quantities
# ----------

# How many times a variable may be used when its code runs: never (-x),
# at most once (x), or freely (+x).
type Q is Data:
  Q0{}
  Q1{}
  Q2{}

def q.live(q: Q) -> Bool:
  match q:
    case Q0{}:
      False{}
    case Q1{}:
      True{}
    case Q2{}:
      True{}

# A lambda's quantity as conversion sees it: + only says how it runs.
def q.lin(q: Q) -> Q:
  match q:
    case Q0{}:
      Q0{}
    case Q1{}:
      Q1{}
    case Q2{}:
      Q1{}

# The quantity of a pair's first field, the pair being used at q.
def q.fld(r: Q, q: Q) -> Q:
  match r:
    case Q0{}:
      Q0{}
    case Q1{}:
      q
    case Q2{}:
      Q2{}

def q.eq(a: Q, b: Q) -> Bool:
  match a b:
    case Q0{} Q0{}:
      True{}
    case Q1{} Q1{}:
      True{}
    case Q2{} Q2{}:
      True{}
    case x y:
      False{}

# A q binder allows n live uses.
def q.allows(q: Q, n: Nat) -> Bool:
  match q:
    case Q0{}:
      Nat.is_eq(n, 0n)
    case Q1{}:
      Nat.is_le(n, 1n)
    case Q2{}:
      True{}

def same(a: Bool, b: Bool) -> Bool:
  Bool.not(Bool.xor(a, b))

# Terms
# -----

# The nineteen forms. A variable is its distance to its binder; Let, All,
# Lam and Sig bind one in their last part, and Rwt binds two in P.
#
#   Var{i}        a bound variable
#   Ref{k}        the def at place k of the book
#   Ann{x, T}     {x : T}
#   Let{q, v, f}  q x = v; f
#   Typ{q}        the kind of quantity q: Type is Typ{Lab{1n}}, Data Typ{Lab{2n}}
#   Min{a, b}     a <&> b, the smaller of two quantities
#   All{q, A, B}  @x:A -> B
#   Lam{q, f}     x => f
#   Ap{q, f, x}   f(x)
#   Sig{q, A, B}  &x:A -> B
#   Tup{q, a, b}  (a, b)
#   Prj{h}        the match on a pair: h takes its two fields
#   Enu{ks}       a set of labels, a type
#   Lab{k}        a label
#   Mat{k, h, m}  the match on a label: h where it is k, else m
#   Efq{}         the match on no label
#   Eql{a, b, T}  {a == b : T}
#   Rfl{}         {==}
#   Rwt{e, P, f}  %e : P; f
#
# A datatype is a pair over a label, and a match a Prj or a Mat. A
# quantity, as a term, is one of the labels 0n, 1n, 2n.
type Tm is Data:
  Var{+i: Nat}
  Ref{+k: Nat}
  Ann{+x: Tm, +T: Tm}
  Let{+q: Q, +v: Tm, +f: Tm}
  Typ{+q: Tm}
  Min{+a: Tm, +b: Tm}
  All{+q: Q, +A: Tm, +B: Tm}
  Lam{+q: Q, +f: Tm}
  Ap{+q: Q, +f: Tm, +x: Tm}
  Sig{+q: Q, +A: Tm, +B: Tm}
  Tup{+q: Q, +a: Tm, +b: Tm}
  Prj{+h: Tm}
  Enu{+ks: List<&2, Nat>}
  Lab{+k: Nat}
  Mat{+k: Nat, +h: Tm, +m: Tm}
  Efq{}
  Eql{+a: Tm, +b: Tm, +T: Tm}
  Rfl{}
  Rwt{+e: Tm, +P: Tm, +f: Tm}

# A def is a type and a closed body; a book is its defs, in order.
type Def is Data:
  Def{+T: Tm, +v: Tm}

def Book() -> Data:
  List<&2, Def>

# Type and Data, and the labels of a quantity.
def T1() -> Tm:
  Typ{Lab{1n}}

def T2() -> Tm:
  Typ{Lab{2n}}

def QS() -> List<&2, Nat>:
  [0n, 1n, 2n]

# The kind a q binder's domain needs, inside a type of kind K.
def kindof(q: Q, K: Tm) -> Tm:
  match q:
    case Q0{}:
      T1()
    case Q1{}:
      K
    case Q2{}:
      T2()

def mem(ks: List<&2, Nat>, +k: Nat) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{h, t}:
      Bool.or(Nat.is_eq(k, h), mem(t, k))

# ks without its first k.
def del.if(hit: Bool, h: Nat, t: List<&2, Nat>, r: List<&2, Nat>) -> List<&2, Nat>:
  match hit:
    case True{}:
      t
    case False{}:
      h <> r

def del(ks: List<&2, Nat>, +k: Nat) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      []
    case Con{+h, +t}:
      del.if(Nat.is_eq(h, k), h, t, del(t, k))

# Every label of ks is one of js.
def within(ks: List<&2, Nat>, +js: List<&2, Nat>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(mem(js, h), within(t, js))

# The quantity a label is, if it is one.
def q.of(t: Tm) -> Maybe<&2, Q>:
  match t:
    case Lab{0n}:
      Some{Q0{}}
    case Lab{1n}:
      Some{Q1{}}
    case Lab{2n}:
      Some{Q2{}}
    case u:
      None{}

# The meet of two quantities, as far as they are known: 2n is its
# identity and 0n absorbs it, on either side.
def qmin.go(x: Maybe<&2, Q>, y: Maybe<&2, Q>, a: Tm, b: Tm) -> Tm:
  match x y:
    case Some{Q2{}} v:
      b
    case u Some{Q2{}}:
      a
    case Some{Q0{}} v:
      Lab{0n}
    case u Some{Q0{}}:
      Lab{0n}
    case Some{Q1{}} Some{Q1{}}:
      Lab{1n}
    case u v:
      Min{a, b}

def qmin(+a: Tm, +b: Tm) -> Tm:
  qmin.go(q.of(a), q.of(b), a, b)

# Shifting and substitution
# -------------------------

def shift.var(lt: Bool, +i: Nat, k: Nat) -> Tm:
  match lt:
    case True{}:
      Var{i}
    case False{}:
      Var{Nat.add(i, k)}

# t with every variable from c on moved up by k.
def shift(t: Tm, +c: Nat, +k: Nat) -> Tm:
  match t:
    case Var{+i}:
      shift.var(Nat.is_lt(i, c), i, k)
    case Ref{r}:
      Ref{r}
    case Ann{x, T}:
      Ann{shift(x, c, k), shift(T, c, k)}
    case Let{q, v, f}:
      Let{q, shift(v, c, k), shift(f, 1n+c, k)}
    case Typ{q}:
      Typ{shift(q, c, k)}
    case Min{a, b}:
      Min{shift(a, c, k), shift(b, c, k)}
    case All{q, A, B}:
      All{q, shift(A, c, k), shift(B, 1n+c, k)}
    case Lam{q, f}:
      Lam{q, shift(f, 1n+c, k)}
    case Ap{q, f, x}:
      Ap{q, shift(f, c, k), shift(x, c, k)}
    case Sig{q, A, B}:
      Sig{q, shift(A, c, k), shift(B, 1n+c, k)}
    case Tup{q, a, b}:
      Tup{q, shift(a, c, k), shift(b, c, k)}
    case Prj{h}:
      Prj{shift(h, c, k)}
    case Enu{ks}:
      Enu{ks}
    case Lab{l}:
      Lab{l}
    case Mat{l, h, m}:
      Mat{l, shift(h, c, k), shift(m, c, k)}
    case Efq{}:
      Efq{}
    case Eql{a, b, T}:
      Eql{shift(a, c, k), shift(b, c, k), shift(T, c, k)}
    case Rfl{}:
      Rfl{}
    case Rwt{e, P, f}:
      Rwt{shift(e, c, k), shift(P, 1n+1n+c, k), shift(f, c, k)}

# A substitution: variable i becomes the i-th of ts, and one past them,
# by j, becomes Var{j + n}.
type Sb is Data:
  Sb{+ts: List<&2, Tm>, +n: Nat}

def sb.at(ts: List<&2, Tm>, i: Nat, n: Nat) -> Tm:
  match ts i:
    case Nil{} j:
      Var{Nat.add(j, n)}
    case Con{t, r} 0n:
      t
    case Con{t, r} 1n+j:
      sb.at(r, j, n)

def sb.lift(ts: List<&2, Tm>) -> List<&2, Tm>:
  match ts:
    case Nil{}:
      []
    case Con{t, r}:
      shift(t, 0n, 1n) <> sb.lift(r)

# s under one more binder.
def sb.up(s: Sb) -> Sb:
  match s:
    case Sb{ts, n}:
      Sb{Var{0n} <> sb.lift(ts), 1n+n}

def sb.look(s: Sb, i: Nat) -> Tm:
  match s:
    case Sb{ts, n}:
      sb.at(ts, i, n)

def sub(t: Tm, +s: Sb) -> Tm:
  match t:
    case Var{i}:
      sb.look(s, i)
    case Ref{r}:
      Ref{r}
    case Ann{x, T}:
      Ann{sub(x, s), sub(T, s)}
    case Let{q, v, f}:
      Let{q, sub(v, s), sub(f, sb.up(s))}
    case Typ{q}:
      Typ{sub(q, s)}
    case Min{a, b}:
      Min{sub(a, s), sub(b, s)}
    case All{q, A, B}:
      All{q, sub(A, s), sub(B, sb.up(s))}
    case Lam{q, f}:
      Lam{q, sub(f, sb.up(s))}
    case Ap{q, f, x}:
      Ap{q, sub(f, s), sub(x, s)}
    case Sig{q, A, B}:
      Sig{q, sub(A, s), sub(B, sb.up(s))}
    case Tup{q, a, b}:
      Tup{q, sub(a, s), sub(b, s)}
    case Prj{h}:
      Prj{sub(h, s)}
    case Enu{ks}:
      Enu{ks}
    case Lab{l}:
      Lab{l}
    case Mat{l, h, m}:
      Mat{l, sub(h, s), sub(m, s)}
    case Efq{}:
      Efq{}
    case Eql{a, b, T}:
      Eql{sub(a, s), sub(b, s), sub(T, s)}
    case Rfl{}:
      Rfl{}
    case Rwt{e, P, f}:
      Rwt{sub(e, s), sub(P, sb.up(sb.up(s))), sub(f, s)}

# f with v for its variable 0.
def inst(f: Tm, v: Tm) -> Tm:
  sub(f, Sb{[v], 0n})

# The motive of a pair match, at the pair of its two new variables.
def sb.tup(r: Q) -> Sb:
  Sb{[Tup{r, Var{1n}, Var{0n}}], 2n}

# Spines
# ------

type Arg is Data:
  Arg{+q: Q, +x: Tm}

def spine(xs: List<&2, Arg>, t: Tm) -> Tm:
  match xs:
    case Nil{}:
      t
    case Con{Arg{q, x}, r}:
      spine(r, Ap{q, t, x})

def head(t: Tm) -> Tm:
  match t:
    case Ap{q, f, x}:
      head(f)
    case h:
      h

def args(t: Tm, xs: List<&2, Arg>) -> List<&2, Arg>:
  match t:
    case Ap{q, f, x}:
      args(f, Arg{q, x} <> xs)
    case h:
      xs

# A lambda or a match: a node of a case tree, which takes an argument.
def takes(t: Tm) -> Bool:
  match t:
    case Lam{q, f}:
      True{}
    case Prj{h}:
      True{}
    case Mat{k, h, m}:
      True{}
    case Efq{}:
      True{}
    case u:
      False{}

# Reduction
# ---------

# P where c holds: c is false, or here is P.
type When<-c: Bool, -P: Data> is Data:
  When.not{e: {c == False{} : Bool}}
  When.so{p: P}

# One parallel step of bk's calculus, from t to u: any number of redexes
# at once, none included. The rules beta, split, hit, miss, delta (a def
# unfolds), cast, meet, unann and unlet compute; the rest go inside.
type Par<-bk: Book, -t: Tm, -u: Tm> is Data:
  Par.var{i: Nat, et: {t == Var{i} : Tm}, eu: {u == Var{i} : Tm}}
  Par.ref{k: Nat, et: {t == Ref{k} : Tm}, eu: {u == Ref{k} : Tm}}
  Par.ann{x: Tm, y: Tm, T: Tm, U: Tm, px: Par<bk, x, y>, pT: Par<bk, T, U>, et: {t == Ann{x, T} : Tm}, eu: {u == Ann{y, U} : Tm}}
  Par.let{q: Q, v: Tm, w: Tm, f: Tm, g: Tm, pv: Par<bk, v, w>, pf: Par<bk, f, g>, et: {t == Let{q, v, f} : Tm}, eu: {u == Let{q, w, g} : Tm}}
  Par.typ{q: Tm, r: Tm, pq: Par<bk, q, r>, et: {t == Typ{q} : Tm}, eu: {u == Typ{r} : Tm}}
  Par.min{a: Tm, c: Tm, b: Tm, d: Tm, pa: Par<bk, a, c>, pb: Par<bk, b, d>, et: {t == Min{a, b} : Tm}, eu: {u == Min{c, d} : Tm}}
  Par.all{q: Q, A: Tm, C: Tm, B: Tm, D: Tm, pA: Par<bk, A, C>, pB: Par<bk, B, D>, et: {t == All{q, A, B} : Tm}, eu: {u == All{q, C, D} : Tm}}
  Par.lam{q: Q, p: Q, f: Tm, g: Tm, pf: Par<bk, f, g>, ok: {Bool.or(q.eq(p, q), q.eq(p, q.lin(q))) == True{} : Bool}, et: {t == Lam{q, f} : Tm}, eu: {u == Lam{p, g} : Tm}}
  Par.ap{q: Q, f: Tm, g: Tm, x: Tm, y: Tm, pf: Par<bk, f, g>, px: Par<bk, x, y>, et: {t == Ap{q, f, x} : Tm}, eu: {u == Ap{q, g, y} : Tm}}
  Par.sig{q: Q, A: Tm, C: Tm, B: Tm, D: Tm, pA: Par<bk, A, C>, pB: Par<bk, B, D>, et: {t == Sig{q, A, B} : Tm}, eu: {u == Sig{q, C, D} : Tm}}
  Par.tup{q: Q, a: Tm, c: Tm, b: Tm, d: Tm, pa: Par<bk, a, c>, pb: Par<bk, b, d>, et: {t == Tup{q, a, b} : Tm}, eu: {u == Tup{q, c, d} : Tm}}
  Par.prj{h: Tm, g: Tm, ph: Par<bk, h, g>, et: {t == Prj{h} : Tm}, eu: {u == Prj{g} : Tm}}
  Par.enu{ks: List<&2, Nat>, et: {t == Enu{ks} : Tm}, eu: {u == Enu{ks} : Tm}}
  Par.lab{k: Nat, et: {t == Lab{k} : Tm}, eu: {u == Lab{k} : Tm}}
  Par.mat{k: Nat, h: Tm, g: Tm, m: Tm, n: Tm, ph: Par<bk, h, g>, pm: Par<bk, m, n>, et: {t == Mat{k, h, m} : Tm}, eu: {u == Mat{k, g, n} : Tm}}
  Par.efq{et: {t == Efq{} : Tm}, eu: {u == Efq{} : Tm}}
  Par.eql{a: Tm, c: Tm, b: Tm, d: Tm, T: Tm, U: Tm, pa: Par<bk, a, c>, pb: Par<bk, b, d>, pT: Par<bk, T, U>, et: {t == Eql{a, b, T} : Tm}, eu: {u == Eql{c, d, U} : Tm}}
  Par.rfl{et: {t == Rfl{} : Tm}, eu: {u == Rfl{} : Tm}}
  Par.rwt{e: Tm, d: Tm, P: Tm, R: Tm, f: Tm, g: Tm, pe: Par<bk, e, d>, pP: Par<bk, P, R>, pf: Par<bk, f, g>, et: {t == Rwt{e, P, f} : Tm}, eu: {u == Rwt{d, R, g} : Tm}}
  Par.delta{k: Nat, T: Tm, v: Tm, at: {List.get(&2, Def, bk, k) == Some{Def{T, v}} : Maybe<&2, Def>}, closed: {shift(v, 0n, 1n) == v : Tm}, et: {t == Ref{k} : Tm}, eu: {u == v : Tm}}
  Par.unann{x: Tm, y: Tm, T: Tm, px: Par<bk, x, y>, et: {t == Ann{x, T} : Tm}, eu: {u == y : Tm}}
  Par.unlet{q: Q, v: Tm, w: Tm, f: Tm, g: Tm, pv: Par<bk, v, w>, pf: Par<bk, f, g>, et: {t == Let{q, v, f} : Tm}, eu: {u == inst(g, w) : Tm}}
  Par.beta{q: Q, p: Q, f: Tm, g: Tm, x: Tm, y: Tm, pf: Par<bk, f, g>, px: Par<bk, x, y>, et: {t == Ap{q, Lam{p, f}, x} : Tm}, eu: {u == inst(g, y) : Tm}}
  Par.split{q: Q, r: Q, h: Tm, g: Tm, a: Tm, c: Tm, b: Tm, d: Tm, ph: Par<bk, h, g>, pa: Par<bk, a, c>, pb: Par<bk, b, d>, et: {t == Ap{q, Prj{h}, Tup{r, a, b}} : Tm}, eu: {u == Ap{q, Ap{q.fld(r, q), g, c}, d} : Tm}}
  Par.hit{q: Q, k: Nat, h: Tm, g: Tm, m: Tm, ph: Par<bk, h, g>, et: {t == Ap{q, Mat{k, h, m}, Lab{k}} : Tm}, eu: {u == g : Tm}}
  Par.miss{q: Q, j: Nat, k: Nat, h: Tm, m: Tm, n: Tm, ne: {Nat.is_eq(j, k) == False{} : Bool}, pm: Par<bk, m, n>, et: {t == Ap{q, Mat{k, h, m}, Lab{j}} : Tm}, eu: {u == Ap{q, n, Lab{j}} : Tm}}
  Par.cast{P: Tm, f: Tm, g: Tm, pf: Par<bk, f, g>, et: {t == Rwt{Rfl{}, P, f} : Tm}, eu: {u == g : Tm}}
  Par.meet{a: Tm, c: Tm, b: Tm, d: Tm, pa: Par<bk, a, c>, pb: Par<bk, b, d>, et: {t == Min{a, b} : Tm}, eu: {u == qmin(c, d) : Tm}}

# Any number of steps.
type Pars<-bk: Book, -t: Tm, -u: Tm> is Data:
  Pars.refl{e: {t == u : Tm}}
  Pars.step{m: Tm, p: Par<bk, t, m>, ps: Pars<bk, m, u>}

# Conversion: a and b compute to one term. This is what `==` means.
type Conv<-bk: Book, -a: Tm, -b: Tm> is Data:
  Conv{c: Tm, l: Pars<bk, a, c>, r: Pars<bk, b, c>}

# Typing
# ------

# The quantity g is at least h: 2n is the top, 0n and 1n the bottom; a
# meet on the left needs both sides, on the right either.
type Qge<-bk: Book, -g: Tm, -h: Tm> is Data:
  Qge.top{c: Conv<bk, g, Lab{2n}>}
  Qge.zero{c: Conv<bk, h, Lab{0n}>}
  Qge.one{c: Conv<bk, h, Lab{1n}>}
  Qge.same{c: Conv<bk, g, h>}
  Qge.both{a: Tm, b: Tm, c: Conv<bk, g, Min{a, b}>, l: Qge<bk, a, h>, r: Qge<bk, b, h>}
  Qge.left{a: Tm, b: Tm, c: Conv<bk, h, Min{a, b}>, l: Qge<bk, g, a>}
  Qge.right{a: Tm, b: Tm, c: Conv<bk, h, Min{a, b}>, r: Qge<bk, g, b>}

# U fits T, so what has type U has type T: they convert; or they are
# kinds, U's quantity at least T's (Data fits Type); or sets of labels,
# U's among T's; or functions at one quantity, T's domain fitting U's and
# U's codomain T's; or by a type between.
type Fits<-bk: Book, -U: Tm, -T: Tm> is Data:
  Fits.conv{c: Conv<bk, U, T>}
  Fits.typ{g: Tm, h: Tm, ge: Qge<bk, g, h>, eU: {U == Typ{g} : Tm}, eT: {T == Typ{h} : Tm}}
  Fits.enu{ks: List<&2, Nat>, js: List<&2, Nat>, in: {within(ks, js) == True{} : Bool}, eU: {U == Enu{ks} : Tm}, eT: {T == Enu{js} : Tm}}
  Fits.all{q: Q, A: Tm, B: Tm, C: Tm, D: Tm, dom: Fits<bk, C, A>, cod: Fits<bk, B, D>, eU: {U == All{q, A, B} : Tm}, eT: {T == All{q, C, D} : Tm}}
  Fits.trans{M: Tm, l: Fits<bk, U, M>, r: Fits<bk, M, T>}

# In book bk, under the types g of its free variables (innermost first),
# t has type T.
type Typed<-bk: Book, -g: List<&2, Tm>, -t: Tm, -T: Tm> is Data:
  Typed.var{i: Nat, A: Tm, at: {List.get(&2, Tm, g, i) == Some{A} : Maybe<&2, Tm>}, et: {t == Var{i} : Tm}, eT: {T == shift(A, 0n, 1n+i) : Tm}}
  Typed.ref{k: Nat, D: Tm, v: Tm, s: Sb, at: {List.get(&2, Def, bk, k) == Some{Def{D, v}} : Maybe<&2, Def>}, et: {t == Ref{k} : Tm}, eT: {T == sub(D, s) : Tm}}
  Typed.ann{x: Tm, dT: Typed<bk, g, T, T1()>, dx: Typed<bk, g, x, T>, et: {t == Ann{x, T} : Tm}}
  Typed.let{q: Q, v: Tm, f: Tm, V: Tm, dv: Typed<bk, g, v, V>, dV: When<q.eq(q, Q2{}), Typed<bk, g, V, T2()>>, df: Typed<bk, g, inst(f, v), T>, et: {t == Let{q, v, f} : Tm}}
  Typed.typ{q: Tm, dq: Typed<bk, g, q, Enu{QS()}>, et: {t == Typ{q} : Tm}, eT: {T == T1() : Tm}}
  Typed.min{a: Tm, b: Tm, da: Typed<bk, g, a, Enu{QS()}>, db: Typed<bk, g, b, Enu{QS()}>, et: {t == Min{a, b} : Tm}, eT: {T == Enu{QS()} : Tm}}
  Typed.all{q: Q, A: Tm, B: Tm, dA: Typed<bk, g, A, kindof(q, T1())>, dB: Typed<bk, A <> g, B, T1()>, et: {t == All{q, A, B} : Tm}, eT: {T == T1() : Tm}}
  Typed.lam{p: Q, q: Q, A: Tm, B: Tm, f: Tm, lv: {q.live(p) == q.live(q) : Bool}, dA: When<q.eq(q, Q2{}), Typed<bk, g, A, T2()>>, df: Typed<bk, A <> g, f, B>, et: {t == Lam{q, f} : Tm}, eT: {T == All{p, A, B} : Tm}}
  Typed.ap{q: Q, f: Tm, x: Tm, A: Tm, B: Tm, df: Typed<bk, g, f, All{q, A, B}>, dx: Typed<bk, g, x, A>, et: {t == Ap{q, f, x} : Tm}, eT: {T == inst(B, x) : Tm}}
  Typed.sig{q: Q, A: Tm, B: Tm, k: Tm, dA: Typed<bk, g, A, kindof(q, Typ{k})>, dB: Typed<bk, A <> g, B, Typ{shift(k, 0n, 1n)}>, et: {t == Sig{q, A, B} : Tm}, eT: {T == Typ{k} : Tm}}
  Typed.tup{q: Q, a: Tm, b: Tm, A: Tm, B: Tm, da: Typed<bk, g, a, A>, db: Typed<bk, g, b, inst(B, a)>, et: {t == Tup{q, a, b} : Tm}, eT: {T == Sig{q, A, B} : Tm}}
  Typed.prj{q: Q, r: Q, h: Tm, A: Tm, B: Tm, P: Tm, lv: {q.live(q) == True{} : Bool}, dh: Typed<bk, g, h, All{q.fld(r, q), A, All{q, B, sub(P, sb.tup(r))}}>, et: {t == Prj{h} : Tm}, eT: {T == All{q, Sig{r, A, B}, P} : Tm}}
  Typed.enu{ks: List<&2, Nat>, et: {t == Enu{ks} : Tm}, eT: {T == T2() : Tm}}
  Typed.lab{k: Nat, ks: List<&2, Nat>, in: {mem(ks, k) == True{} : Bool}, et: {t == Lab{k} : Tm}, eT: {T == Enu{ks} : Tm}}
  Typed.mat{q: Q, k: Nat, ks: List<&2, Nat>, h: Tm, m: Tm, P: Tm, lv: {q.live(q) == True{} : Bool}, in: {mem(ks, k) == True{} : Bool}, dh: Typed<bk, g, h, inst(P, Lab{k})>, dm: Typed<bk, g, m, All{q, Enu{del(ks, k)}, P}>, et: {t == Mat{k, h, m} : Tm}, eT: {T == All{q, Enu{ks}, P} : Tm}}
  Typed.efq{q: Q, P: Tm, lv: {q.live(q) == True{} : Bool}, et: {t == Efq{} : Tm}, eT: {T == All{q, Enu{[]}, P} : Tm}}
  Typed.eql{a: Tm, b: Tm, A: Tm, dA: Typed<bk, g, A, T1()>, da: Typed<bk, g, a, A>, db: Typed<bk, g, b, A>, et: {t == Eql{a, b, A} : Tm}, eT: {T == T2() : Tm}}
  Typed.rfl{a: Tm, b: Tm, A: Tm, c: Conv<bk, a, b>, et: {t == Rfl{} : Tm}, eT: {T == Eql{a, b, A} : Tm}}
  Typed.rwt{e: Tm, P: Tm, f: Tm, a: Tm, b: Tm, A: Tm, de: Typed<bk, g, e, Eql{a, b, A}>, dP: Typed<bk, Eql{shift(a, 0n, 1n), Var{0n}, shift(A, 0n, 1n)} <> A <> g, P, T1()>, fit: Fits<bk, inst(inst(P, shift(e, 0n, 1n)), b), T>, df: Typed<bk, g, f, inst(inst(P, Rfl{}), a)>, et: {t == Rwt{e, P, f} : Tm}}
  Typed.conv{U: Tm, d: Typed<bk, g, t, U>, fit: Fits<bk, U, T>}

# Each def of ds has a type that is a type, and a closed body of it.
type Defs<-bk: Book, -ds: List<&2, Def>> is Data:
  Defs.nil{e: {ds == [] : List<&2, Def>}}
  Defs.con{T: Tm, v: Tm, r: List<&2, Def>, dT: Typed<bk, [], T, T1()>, dv: Typed<bk, [], v, T>, closed: {shift(v, 0n, 1n) == v : Tm}, rest: Defs<bk, r>, e: {ds == Def{T, v} <> r : List<&2, Def>}}

# The book is well typed.
def WellTyped(bk: Book) -> Data:
  Defs<bk, bk>

# Running
# -------

# The part of a term that runs is its live part. Types, annotations,
# motives, and the argument, field or value of a - Ap, Tup or Let are dead:
# they are checked and never run.

# The live uses of variable i in t.
def uses.var(hit: Bool) -> Nat:
  match hit:
    case True{}:
      1n
    case False{}:
      0n

def uses.if(live: Bool, n: Nat) -> Nat:
  match live:
    case True{}:
      n
    case False{}:
      0n

def uses(t: Tm, +i: Nat) -> Nat:
  match t:
    case Var{j}:
      uses.var(Nat.is_eq(i, j))
    case Ann{x, T}:
      uses(x, i)
    case Let{q, v, f}:
      Nat.add(uses.if(q.live(q), uses(v, i)), uses(f, 1n+i))
    case Lam{q, f}:
      uses(f, 1n+i)
    case Ap{q, f, x}:
      Nat.add(uses(f, i), uses.if(q.live(q), uses(x, i)))
    case Tup{q, a, b}:
      Nat.add(uses.if(q.live(q), uses(a, i)), uses(b, i))
    case Prj{h}:
      uses(h, i)
    case Mat{k, h, m}:
      Nat.add(uses(h, i), uses(m, i))
    case Rwt{e, P, f}:
      Nat.add(uses(e, i), uses(f, i))
    case Min{a, b}:
      Nat.add(uses(a, i), uses(b, i))
    case u:
      0n

# Every binder of t's live part is used as its quantity allows.
def affine(t: Tm) -> Bool:
  match t:
    case Ann{x, T}:
      affine(x)
    case Let{+q, v, +f}:
      Bool.and(q.allows(q, uses(f, 0n)), Bool.and(Bool.or(Bool.not(q.live(q)), affine(v)), affine(f)))
    case Lam{q, +f}:
      Bool.and(q.allows(q, uses(f, 0n)), affine(f))
    case Ap{q, f, x}:
      Bool.and(affine(f), Bool.or(Bool.not(q.live(q)), affine(x)))
    case Tup{q, a, b}:
      Bool.and(Bool.or(Bool.not(q.live(q)), affine(a)), affine(b))
    case Prj{h}:
      affine(h)
    case Mat{k, h, m}:
      Bool.and(affine(h), affine(m))
    case Rwt{e, P, f}:
      Bool.and(affine(e), affine(f))
    case Min{a, b}:
      Bool.and(affine(a), affine(b))
    case u:
      True{}

# t with every dead part forgotten.
def erase.if(live: Bool, t: Tm) -> Tm:
  match live:
    case True{}:
      t
    case False{}:
      Rfl{}

# A dead argument, forgotten. A variable stays: a def's case tree goes on
# through an argument that is one, live or dead (walk).
def erase.dead(x: Tm) -> Tm:
  match x:
    case Var{i}:
      Var{i}
    case u:
      Rfl{}

def erase.arg(live: Bool, t: Tm, d: Tm) -> Tm:
  match live:
    case True{}:
      t
    case False{}:
      d

def erase(t: Tm) -> Tm:
  match t:
    case Ann{x, T}:
      Ann{erase(x), Rfl{}}
    case Let{+q, v, f}:
      Let{q, erase.if(q.live(q), erase(v)), erase(f)}
    case Typ{q}:
      Typ{Rfl{}}
    case Min{a, b}:
      Min{erase(a), erase(b)}
    case All{q, A, B}:
      All{q, Rfl{}, Rfl{}}
    case Lam{q, f}:
      Lam{q, erase(f)}
    case Ap{+q, f, +x}:
      Ap{q, erase(f), erase.arg(q.live(q), erase(x), erase.dead(x))}
    case Sig{q, A, B}:
      Sig{q, Rfl{}, Rfl{}}
    case Tup{+q, a, b}:
      Tup{q, erase.if(q.live(q), erase(a)), erase(b)}
    case Prj{h}:
      Prj{erase(h)}
    case Mat{k, h, m}:
      Mat{k, erase(h), erase(m)}
    case Eql{a, b, T}:
      Eql{Rfl{}, Rfl{}, Rfl{}}
    case Rwt{e, P, f}:
      Rwt{erase(e), Rfl{}, erase(f)}
    case u:
      u

def erase.book(bk: Book) -> Book:
  match bk:
    case Nil{}:
      []
    case Con{Def{T, v}, r}:
      Def{Rfl{}, erase(v)} <> erase.book(r)

def erase.out(o: Maybe<&2, Tm>) -> Maybe<&2, Tm>:
  match o:
    case None{}:
      None{}
    case Some{t}:
      Some{erase(t)}

# Data: labels, proofs and pairs of them. No function, no call.
def data(t: Tm) -> Bool:
  match t:
    case Lab{k}:
      True{}
    case Rfl{}:
      True{}
    case Tup{q, a, b}:
      Bool.and(Bool.or(Bool.not(q.live(q)), data(a)), data(b))
    case u:
      False{}

# A def's leading lambdas and matches are its case tree. A call walks it
# on its arguments xs, under the values e its lambdas bound: it needs more
# arguments, or leaves the tree at a leaf (given under e, on the arguments
# left), or is stuck.
type W is Data:
  Need{}
  Leaf{+t: Tm}
  Stuck{}

def w.if(ok: Bool, w: W) -> W:
  match ok:
    case True{}:
      w
    case False{}:
      Stuck{}

def w.pick(c: Bool, a: W, b: W) -> W:
  match c:
    case True{}:
      a
    case False{}:
      b

def w.need(w: W) -> Bool:
  match w:
    case Need{}:
      True{}
    case u:
      False{}

def walk(+t: Tm, +e: List<&2, Tm>, +xs: List<&2, Arg>) -> W:
  match t xs:
    case Lam{p, f} Nil{}:
      Need{}
    case Lam{p, f} Con{Arg{q, x}, r}:
      w.if(Bool.and(same(q.live(p), q.live(q)), Bool.or(Bool.not(q.eq(p, Q2{})), data(x))), walk(f, x <> e, r))
    case Prj{h} Nil{}:
      Need{}
    case Prj{h} Con{Arg{q, Tup{r, a, b}}, s}:
      w.if(q.live(q), walk(h, e, Arg{q.fld(r, q), a} <> Arg{q, b} <> s))
    case Prj{h} Con{y, s}:
      Stuck{}
    case Mat{k, h, m} Nil{}:
      Need{}
    case Mat{k, h, m} Con{Arg{q, Lab{j}}, s}:
      w.if(q.live(q), w.pick(Nat.is_eq(j, k), walk(h, e, s), walk(m, e, Arg{q, Lab{j}} <> s)))
    case Mat{k, h, m} Con{y, s}:
      Stuck{}
    case Efq{} Nil{}:
      Need{}
    case Efq{} Con{y, s}:
      Stuck{}
    case Ap{q, f, Var{v}} s:
      w.pick(takes(head(f)), walk(f, e, Arg{q, sb.at(e, v, 0n)} <> s), Leaf{spine(s, sub(Ap{q, f, Var{v}}, Sb{e, 0n}))})
    case u s:
      Leaf{spine(s, sub(u, Sb{e, 0n}))}

# The walk of the call t: a def's name on arguments.
def call.go(d: Maybe<&2, Def>, xs: List<&2, Arg>) -> W:
  match d:
    case None{}:
      Stuck{}
    case Some{Def{T, v}}:
      walk(v, [], xs)

def call.at(h: Tm, bk: Book, xs: List<&2, Arg>) -> W:
  match h:
    case Ref{k}:
      call.go(List.get(&2, Def, bk, k), xs)
    case u:
      Stuck{}

def call(bk: Book, +t: Tm) -> W:
  call.at(head(t), bk, args(t, []))

# A value (m false): a lambda, a match, a label, a proof, a type, a pair
# whose live fields are values, or a call that needs more arguments. With m
# true: t is a def's name on arguments whose live ones are values.
def val(+t: Tm, m: Bool, +bk: Book) -> Bool:
  match t m:
    case Ap{q, f, x} True{}:
      Bool.and(val(f, True{}, bk), Bool.or(Bool.not(q.live(q)), val(x, False{}, bk)))
    case Ref{k} True{}:
      True{}
    case u True{}:
      False{}
    case Ap{q, f, x} False{}:
      Bool.and(Bool.and(val(f, True{}, bk), Bool.or(Bool.not(q.live(q)), val(x, False{}, bk))), w.need(call(bk, Ap{q, f, x})))
    case Ref{k} False{}:
      w.need(call(bk, Ref{k}))
    case Tup{q, a, b} False{}:
      Bool.and(Bool.or(Bool.not(q.live(q)), val(a, False{}, bk)), val(b, False{}, bk))
    case Lam{q, f} False{}:
      True{}
    case Prj{h} False{}:
      True{}
    case Mat{k, h, m} False{}:
      True{}
    case Efq{} False{}:
      True{}
    case Lab{k} False{}:
      True{}
    case Rfl{} False{}:
      True{}
    case Typ{q} False{}:
      True{}
    case All{q, A, B} False{}:
      True{}
    case Sig{q, A, B} False{}:
      True{}
    case Enu{ks} False{}:
      True{}
    case Eql{a, b, T} False{}:
      True{}
    case u False{}:
      False{}

def value(bk: Book, t: Tm) -> Bool:
  val(t, False{}, bk)

def step.if(ok: Bool, t: Tm) -> Maybe<&2, Tm>:
  match ok:
    case True{}:
      Some{t}
    case False{}:
      None{}

def step.leaf(w: W) -> Maybe<&2, Tm>:
  match w:
    case Leaf{t}:
      Some{t}
    case u:
      None{}

# A value f meets its argument x, itself a value where it is live: a
# lambda takes it (a + one only if it is data), a match splits a pair or
# picks by a label, and a call whose walk leaves its tree becomes the leaf.
def fire(+f: Tm, +q: Q, +x: Tm, bk: Book) -> Maybe<&2, Tm>:
  match f x:
    case Lam{p, g} y:
      step.if(Bool.and(same(q.live(p), q.live(q)), Bool.or(Bool.not(q.eq(p, Q2{})), data(y))), inst(g, y))
    case Prj{h} Tup{r, a, b}:
      step.if(q.live(q), Ap{q, Ap{q.fld(r, q), h, a}, b})
    case Mat{k, h, m} Lab{j}:
      step.if(q.live(q), Bool.pick(Tm, Nat.is_eq(j, k), h, Ap{q, m, Lab{j}}))
    case Ref{k} y:
      step.leaf(call(bk, Ap{q, Ref{k}, y}))
    case Ap{p, g, z} y:
      step.leaf(call(bk, Ap{q, Ap{p, g, z}, y}))
    case g y:
      None{}

def step.ap.x(sx: Maybe<&2, Tm>, q: Q, f: Tm) -> Maybe<&2, Tm>:
  match sx:
    case None{}:
      None{}
    case Some{y}:
      Some{Ap{q, f, y}}

# sf: f's step. vf: f is a value. wx: x is live and not yet a value.
def step.ap(sf: Maybe<&2, Tm>, vf: Bool, wx: Bool, sx: Maybe<&2, Tm>, q: Q, f: Tm, x: Tm, bk: Book) -> Maybe<&2, Tm>:
  match sf vf wx:
    case Some{g} v w:
      Some{Ap{q, g, x}}
    case None{} False{} w:
      None{}
    case None{} True{} True{}:
      step.ap.x(sx, q, f)
    case None{} True{} False{}:
      fire(f, q, x, bk)

def step.let.v(sv: Maybe<&2, Tm>, q: Q, f: Tm) -> Maybe<&2, Tm>:
  match sv:
    case None{}:
      None{}
    case Some{w}:
      Some{Let{q, w, f}}

# wv: v is live and not yet a value. ok: v may be copied, where q is +.
def step.let(wv: Bool, sv: Maybe<&2, Tm>, ok: Bool, q: Q, v: Tm, f: Tm) -> Maybe<&2, Tm>:
  match wv:
    case True{}:
      step.let.v(sv, q, f)
    case False{}:
      step.if(ok, inst(f, v))

# wa: a is live and not yet a value. p: both fields run at once.
def step.tup(wa: Bool, p: Bool, sa: Maybe<&2, Tm>, sb: Maybe<&2, Tm>, q: Q, a: Tm, b: Tm) -> Maybe<&2, Tm>:
  match wa p sa sb:
    case False{} o x Some{d}:
      Some{Tup{q, a, d}}
    case False{} o x None{}:
      None{}
    case True{} False{} Some{c} y:
      Some{Tup{q, c, b}}
    case True{} False{} None{} y:
      None{}
    case True{} True{} Some{c} Some{d}:
      Some{Tup{q, c, d}}
    case True{} True{} Some{c} None{}:
      Some{Tup{q, c, b}}
    case True{} True{} None{} Some{d}:
      Some{Tup{q, a, d}}
    case True{} True{} None{} None{}:
      None{}

def step.rwt(se: Maybe<&2, Tm>, P: Tm, f: Tm) -> Maybe<&2, Tm>:
  match se:
    case None{}:
      None{}
    case Some{d}:
      Some{Rwt{d, P, f}}

def meet(a: Tm, b: Tm) -> Maybe<&2, Tm>:
  match a b:
    case Lab{+i} Lab{+j}:
      step.if(Bool.and(mem(QS(), i), mem(QS(), j)), qmin(Lab{i}, Lab{j}))
    case x y:
      None{}

def step.min(sa: Maybe<&2, Tm>, va: Bool, sb: Maybe<&2, Tm>, a: Tm, b: Tm) -> Maybe<&2, Tm>:
  match sa va sb:
    case Some{c} v y:
      Some{Min{c, b}}
    case None{} False{} y:
      None{}
    case None{} True{} Some{d}:
      Some{Min{a, d}}
    case None{} True{} None{}:
      meet(a, b)

# One step of the live part of t, by value, leftmost first: None where t
# is a value, or stuck. Dead parts never run. With p false a pair's first
# field runs to its value before its second starts (one lane); with p true
# both step at once (as many lanes as there are pairs). This is the only
# fork: a parallel let `a b = f(x) g(y)` is the pair of its two calls.
def step(+t: Tm, +p: Bool, +bk: Book) -> Maybe<&2, Tm>:
  match t:
    case Ann{x, T}:
      Some{x}
    case Ref{k}:
      step.leaf(call(bk, Ref{k}))
    case Ap{q, f, x}:
      step.ap(step(f, p, bk), val(f, False{}, bk), Bool.and(q.live(q), Bool.not(val(x, False{}, bk))), step(x, p, bk), q, f, x, bk)
    case Let{q, v, f}:
      step.let(Bool.and(q.live(q), Bool.not(val(v, False{}, bk))), step(v, p, bk), Bool.or(Bool.not(q.eq(q, Q2{})), data(v)), q, v, f)
    case Tup{q, a, b}:
      step.tup(Bool.and(q.live(q), Bool.not(val(a, False{}, bk))), p, step(a, p, bk), step(b, p, bk), q, a, b)
    case Rwt{Rfl{}, P, f}:
      Some{f}
    case Rwt{e, P, f}:
      step.rwt(step(e, p, bk), P, f)
    case Min{a, b}:
      step.min(step(a, p, bk), val(a, False{}, bk), step(b, p, bk), a, b)
    case u:
      None{}

# t after one step, or t itself where it has none.
def next.go(v: Bool, s: Maybe<&2, Tm>, t: Tm) -> Tm:
  match v s:
    case False{} Some{u}:
      u
    case x y:
      t

def next(p: Bool, +bk: Book, +t: Tm) -> Tm:
  next.go(val(t, False{}, bk), step(t, p, bk), t)

def done(v: Bool, t: Tm) -> Maybe<&2, Tm>:
  match v:
    case True{}:
      Some{t}
    case False{}:
      None{}

# The answer of t within n steps: its value, if it reaches one. With p
# true a step is a round, every lane stepping at once.
def eval(+p: Bool, n: Nat, +bk: Book, +t: Tm) -> Maybe<&2, Tm>:
  match n:
    case 0n:
      done(val(t, False{}, bk), t)
    case 1n+m:
      eval(p, m, bk, next(p, bk, t))

def moved.go(v: Bool, s: Maybe<&2, Tm>) -> Nat:
  match v s:
    case False{} Some{u}:
      1n
    case x y:
      0n

def moved(p: Bool, +bk: Book, +t: Tm) -> Nat:
  moved.go(val(t, False{}, bk), step(t, p, bk))

# The steps t takes within n.
def took(+p: Bool, n: Nat, +bk: Book, +t: Tm) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      Nat.add(moved(p, bk, t), took(p, m, bk, next(p, bk, t)))

# Cost
# ----

# A run, counted: the answer, the work (steps on one lane) and the span
# (rounds, every lane stepping at once).
type Run is Data:
  Run{+out: Maybe<&2, Tm>, +work: Nat, +span: Nat}

def run(+n: Nat, +bk: Book, +t: Tm) -> Run:
  Run{eval(False{}, n, bk, t), took(False{}, n, bk, t), took(True{}, n, bk, t)}

def out(r: Run) -> Maybe<&2, Tm>:
  match r:
    case Run{o, w, s}:
      o

def work(r: Run) -> Nat:
  match r:
    case Run{o, w, s}:
      w

def span(r: Run) -> Nat:
  match r:
    case Run{o, w, s}:
      s

# The time of a run on 1 + k lanes, in steps: the span, and the rest of
# the work shared among the lanes (what a greedy scheduler keeps to).
def time(k: Nat, r: Run) -> Nat:
  match r:
    case Run{o, +w, +s}:
      Nat.add(s, Nat.div(Nat.sub(w, s), 1n+k))
