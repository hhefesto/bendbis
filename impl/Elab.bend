import Base
import ../Spec.bend as S
import ./Ast.bend as A
import ./Map.bend as M

# From declarations to a book of the calculus.
#
# - A datatype is a def: a pair (Sig) of a label, one of its constructors',
#   and that constructor's fields, a chain of pairs that ends in the label
#   0n. So K{x, y} is (K, (x, (y, 0n))).
# - A match on a variable is its case tree on the variables in scope: the
#   tree binds again every variable from the first plain one on, so that a
#   branch uses each at most once and sees its type at the pattern. Inside
#   a branch the matched variable stands for the pattern.
# - A def's name is its place; a constructor's label is its place among
#   all constructors, from 10n.
# - Quantities on calls, pairs and lambdas are what the text says, or
#   plain where it says nothing: the checker sets them from the types.
# - What cannot be read is a Ref past the book, which no checker accepts.

# Globals
# -------

# a constructor: its name, its label, its fields' quantities
type CI is Data:
  CI{+n: String, +lab: Nat, +fs: List<&2, Nat>}

# a datatype: its def's place, its constructors
type TI is Data:
  TI{+k: Nat, +cs: List<&2, CI>}

# what a global name is: a def (its place, parameters, leading quantity
# parameters, whether it may be named before its body, and 1 + its
# datatype's number), or a constructor of datatype ti
type GE is Data:
  GD{+k: Nat, +np: Nat, +nq: Nat, +ty: Bool, +ti: Nat}
  GC{+ti: Nat, +c: CI}

type AL is Data:
  AL{+a: String, +pre: String}

# a file: the prefix of its names, its imports' names and their
# prefixes, and whether it is trusted (Base: no order among its defs)
type FX is Data:
  FX{+pre: String, +als: List<&2, AL>, +trust: Bool}

type LawE is Data:
  LawE{+n: String, +t: A.Ex, +fx: FX}

# the labels and places the notation's sugar needs
type BL is Data:
  BL{+u32: Nat, +wcon: Nat, +wnil: Nat, +tru: Nat, +fls: Nat, +chr: Nat, +scon: Nat, +snil: Nat, +zero: Nat, +succ: Nat, +sigma: Nat, +tonat: Nat, +natadd: Nat, +f32: Nat}

type Glo is Data:
  Glo{+names: M.Tab<GE>, +types: List<&2, TI>, +laws: List<&2, LawE>, +bl: BL}

type Mod is Data:
  Mod{+fx: FX, +ds: List<&2, A.Decl>}

def qq(n: Nat) -> S.Q:
  match n:
    case 0n:
      S.Q0{}
    case 2n:
      S.Q2{}
    case j:
      S.Q1{}

# a parameter's quantity: a bare one is erased
def pq(n: Nat) -> Nat:
  match n:
    case 3n:
      0n
    case j:
      j

def poison(c: Nat) -> S.Tm:
  S.Ref{Nat.add(900000n, c)}

def res.try(hit: Bool, g: M.Tab<GE>, tag: String, pre: String, +a: String, n: String) -> Maybe<&2, GE>:
  match hit:
    case True{}:
      M.get(GE, g, tag ++ pre ++ String.drop(n, String.length(a)))
    case False{}:
      None{}

def res.als(als: List<&2, AL>, +g: M.Tab<GE>, +tag: String, +n: String) -> Maybe<&2, GE>:
  match als:
    case Nil{}:
      M.get(GE, g, tag ++ n)
    case Con{AL{+a, pre}, t}:
      Maybe.or(&2, GE, res.try(String.starts_with(n, a), g, tag, pre, a, n), res.als(t, g, tag, n))

# What a name means in a file: its own, an import's, or Base's. A
# constructor's name is kept apart from a def's, under tag "#".
def res(g: Glo, fx: FX, +tag: String, +n: String) -> Maybe<&2, GE>:
  match g fx:
    case Glo{+names, types, laws, bl} FX{pre, als, trust}:
      Maybe.or(&2, GE, M.get(GE, names, tag ++ pre ++ n), res.als(als, names, tag, n))

# Scopes
# ------

# A matched variable stands for its pattern: a variable (by its number)
# or a constructor on such.
type AT is Data:
  AV{+u: Nat}
  AC{+lab: Nat, +fs: List<&2, AF>}

type AF is Data:
  AF{+q: Nat, +t: AT}

# A binder in scope: its name ("" once another hides it), its quantity,
# its number (kept when a match binds it again) and its level, counted
# from the outermost binder.
type LB is Data:
  LB{+n: String, +q: Nat, +u: Nat, +l: Nat}

# A name that stands for a pattern; u: the binder it took the place of.
type VA is Data:
  VA{+n: String, +u: Nat, +t: AT}

# bs: the binders, the innermost first. d: how many binders there are
# above. nu: the next binder's number. pend: the binders that may still
# be matched, in order. self: the place of the def being read.
type Cx is Data:
  Cx{+g: Glo, +fx: FX, +bs: List<&2, LB>, +as: List<&2, VA>, +d: Nat, +nu: Nat, +pend: List<&2, Nat>, +self: Nat}

type LR is Data:
  LVar{+i: Nat, +q: Nat, +u: Nat}
  LAli{+t: AT}
  LNone{}

def b.hit.n(bs: List<&2, LB>, k: String) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{LB{n, q, u, l}, t}:
      String.eq(n, k)

def b.lk.n(bs: List<&2, LB>, hit: Bool, +k: String, d: Nat) -> LR:
  match bs hit:
    case Nil{} h:
      LNone{}
    case Con{LB{n, q, u, l}, t} True{}:
      LVar{Nat.sub(Nat.sub(d, 1n), l), q, u}
    case Con{e, +t} False{}:
      b.lk.n(t, b.hit.n(t, k), k, d)

def a.hit.n(as: List<&2, VA>, k: String) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{VA{n, u, t}, r}:
      String.eq(n, k)

def a.lk.n(as: List<&2, VA>, hit: Bool, +k: String) -> LR:
  match as hit:
    case Nil{} h:
      LNone{}
    case Con{VA{n, u, t}, r} True{}:
      LAli{t}
    case Con{e, +r} False{}:
      a.lk.n(r, a.hit.n(r, k), k)

def lk.then.n(r: LR, +as: List<&2, VA>, +k: String) -> LR:
  match r:
    case LNone{}:
      a.lk.n(as, a.hit.n(as, k), k)
    case LVar{i, q, u}:
      LVar{i, q, u}
    case LAli{t}:
      LAli{t}

def name.lk(+bs: List<&2, LB>, as: List<&2, VA>, d: Nat, +k: String) -> LR:
  lk.then.n(b.lk.n(bs, b.hit.n(bs, k), k, d), as, k)

def b.hit.u(bs: List<&2, LB>, k: Nat) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{LB{n, q, u, l}, t}:
      Nat.is_eq(u, k)

def b.lk.u(bs: List<&2, LB>, hit: Bool, +k: Nat, d: Nat) -> LR:
  match bs hit:
    case Nil{} h:
      LNone{}
    case Con{LB{n, q, u, l}, t} True{}:
      LVar{Nat.sub(Nat.sub(d, 1n), l), q, u}
    case Con{e, +t} False{}:
      b.lk.u(t, b.hit.u(t, k), k, d)

def a.hit.u(as: List<&2, VA>, k: Nat) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{VA{n, u, t}, r}:
      Nat.is_eq(u, k)

def a.lk.u(as: List<&2, VA>, hit: Bool, +k: Nat) -> LR:
  match as hit:
    case Nil{} h:
      LNone{}
    case Con{VA{n, u, t}, r} True{}:
      LAli{t}
    case Con{e, +r} False{}:
      a.lk.u(r, a.hit.u(r, k), k)

def lk.then.u(r: LR, +as: List<&2, VA>, +k: Nat) -> LR:
  match r:
    case LNone{}:
      a.lk.u(as, a.hit.u(as, k), k)
    case LVar{i, q, u}:
      LVar{i, q, u}
    case LAli{t}:
      LAli{t}

def uid.lk(+bs: List<&2, LB>, as: List<&2, VA>, d: Nat, +k: Nat) -> LR:
  lk.then.u(b.lk.u(bs, b.hit.u(bs, k), k, d), as, k)

def ctor0(lab: Nat) -> S.Tm:
  S.Tup{S.Q1{}, S.Lab{lab}, S.Lab{0n}}

type AO is Data:
  AOne{+t: AT}
  AFs{+fs: List<&2, AF>}
  ALk{+r: LR}

# the term a stand-in is, in a scope
def at.tm(+f: Nat, +bs: List<&2, LB>, +as: List<&2, VA>, +d: Nat, op: AO) -> S.Tm:
  match f op:
    case 0n o:
      poison(9n)
    case 1n+g AOne{AV{u}}:
      at.tm(g, bs, as, d, ALk{uid.lk(bs, as, d, u)})
    case 1n+g AOne{AC{lab, fs}}:
      S.Tup{S.Q1{}, S.Lab{lab}, at.tm(g, bs, as, d, AFs{fs})}
    case 1n+g AFs{Nil{}}:
      S.Lab{0n}
    case 1n+g AFs{Con{AF{q, t}, r}}:
      S.Tup{qq(q), at.tm(g, bs, as, d, AOne{t}), at.tm(g, bs, as, d, AFs{r})}
    case 1n+g ALk{LVar{i, q, u}}:
      S.Var{i}
    case 1n+g ALk{LAli{t}}:
      at.tm(g, bs, as, d, AOne{t})
    case 1n+g ALk{LNone{}}:
      poison(9n)

# a new name hides the same name above
def blank.b(bs: List<&2, LB>, +k: String) -> List<&2, LB>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{LB{+n, q, u, l}, t}:
      Con{LB{Bool.pick(String, String.eq(n, k), "", n), q, u, l}, blank.b(t, k)}

def blank.a(as: List<&2, VA>, +k: String) -> List<&2, VA>:
  match as:
    case Nil{}:
      Nil{}
    case Con{VA{+n, u, t}, r}:
      Con{VA{Bool.pick(String, String.eq(n, k), "", n), u, t}, blank.a(r, k)}

def lb.stop(bs: List<&2, LB>, k: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{LB{n, q, u, l}, t}:
      Bool.or(Bool.not(Nat.is_eq(q, 0n)), Nat.is_eq(u, k))

# bs (the outermost first) from its first binder that runs, or from binder k
def tele(bs: List<&2, LB>, stop: Bool, +k: Nat) -> List<&2, LB>:
  match bs stop:
    case Con{b, +t} False{}:
      tele(t, lb.stop(t, k), k)
    case r s:
      r

# and what stands before that
def outer(bs: List<&2, LB>, stop: Bool, +k: Nat) -> List<&2, LB>:
  match bs stop:
    case Con{b, +t} False{}:
      Con{b, outer(t, lb.stop(t, k), k)}
    case r s:
      Nil{}

def lb.is(bs: List<&2, LB>, k: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{LB{n, q, u, l}, t}:
      Nat.is_eq(u, k)

# the binders of bs before binder k
def before(bs: List<&2, LB>, stop: Bool, +k: Nat) -> List<&2, LB>:
  match bs stop:
    case Con{b, +t} False{}:
      Con{b, before(t, lb.is(t, k), k)}
    case r s:
      Nil{}

# and those after it
def after(bs: List<&2, LB>, stop: Bool, +k: Nat) -> List<&2, LB>:
  match bs stop:
    case Con{b, +t} False{}:
      after(t, lb.is(t, k), k)
    case Con{b, t} True{}:
      t
    case Nil{} s:
      Nil{}

def lb.args(bs: List<&2, LB>, +d: Nat, +k: Nat, +qk: Nat) -> List<&2, S.Arg>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{LB{n, q, u, l}, t}:
      Con{S.Arg{qq(Bool.pick(Nat, Nat.is_eq(u, k), qk, q)), S.Var{Nat.sub(Nat.sub(d, 1n), l)}}, lb.args(t, d, k, qk)}

def lb.qs(bs: List<&2, LB>) -> List<&2, Nat>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{LB{n, q, u, l}, t}:
      Con{q, lb.qs(t)}

# bs bound again, from level l on
def relevel(bs: List<&2, LB>, +l: Nat) -> List<&2, LB>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{LB{n, q, u, o}, t}:
      Con{LB{n, q, u, l}, relevel(t, 1n+l)}

# a constructor's fields as binders numbered from u, at levels from l
def fields.lb(qs: List<&2, Nat>, +u: Nat, +l: Nat) -> List<&2, LB>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, r}:
      Con{LB{"", q, u, l}, fields.lb(r, 1n+u, 1n+l)}

def lb.q(bs: List<&2, LB>, hit: Bool, +k: Nat) -> Nat:
  match bs hit:
    case Con{LB{n, q, u, l}, t} True{}:
      q
    case Con{b, +t} False{}:
      lb.q(t, lb.is(t, k), k)
    case Nil{} h:
      9n

def lb.n(bs: List<&2, LB>, hit: Bool, +k: Nat) -> String:
  match bs hit:
    case Con{LB{n, q, u, l}, t} True{}:
      n
    case Con{b, +t} False{}:
      lb.n(t, lb.is(t, k), k)
    case Nil{} h:
      ""

def lams(qs: List<&2, Nat>, t: S.Tm) -> S.Tm:
  match qs:
    case Nil{}:
      t
    case Con{q, r}:
      S.Lam{qq(q), lams(r, t)}

# the match on a constructor's fields, t what follows the last
def fields(qs: List<&2, Nat>, t: S.Tm) -> S.Tm:
  match qs:
    case Nil{}:
      t
    case Con{q, r}:
      S.Prj{S.Lam{qq(q), fields(r, t)}}

def hd.is(ps: List<&2, Nat>, k: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, t}:
      Nat.is_eq(p, k)

# pend after binder k is matched: what follows it
def pend.after(ps: List<&2, Nat>, hit: Bool, +k: Nat) -> List<&2, Nat>:
  match ps hit:
    case Con{p, +t} False{}:
      pend.after(t, hd.is(t, k), k)
    case Con{p, t} True{}:
      t
    case Nil{} h:
      Nil{}

# Literals
# --------

def bl.get(bl: BL, i: Nat) -> Nat:
  match bl i:
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 0n:
      u32
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 1n:
      wcon
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 2n:
      wnil
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 3n:
      tru
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 4n:
      fls
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 5n:
      chr
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 6n:
      scon
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 7n:
      snil
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 8n:
      zero
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 9n:
      succ
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 10n:
      sigma
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 11n:
      tonat
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} 12n:
      natadd
    case BL{u32, wcon, wnil, tru, fls, chr, scon, snil, zero, succ, sigma, tonat, natadd, f32} j:
      f32

def ctor1(lab: Nat, a: S.Tm) -> S.Tm:
  S.Tup{S.Q1{}, S.Lab{lab}, S.Tup{S.Q1{}, a, S.Lab{0n}}}

def ctor2(lab: Nat, a: S.Tm, b: S.Tm) -> S.Tm:
  S.Tup{S.Q1{}, S.Lab{lab}, S.Tup{S.Q1{}, a, S.Tup{S.Q1{}, b, S.Lab{0n}}}}

def word.tm(k: Nat, +n: Nat, +wcon: Nat, +wnil: Nat, +tru: Nat, +fls: Nat) -> S.Tm:
  match k:
    case 0n:
      ctor0(wnil)
    case 1n+p:
      ctor2(wcon, ctor0(Bool.pick(Nat, Nat.is_eq(Nat.mod(n, 2n), 1n), tru, fls)), word.tm(p, Nat.div(n, 2n), wcon, wnil, tru, fls))

def u32.tm(+bl: BL, n: Nat) -> S.Tm:
  ctor1(bl.get(bl, 0n), word.tm(32n, n, bl.get(bl, 1n), bl.get(bl, 2n), bl.get(bl, 3n), bl.get(bl, 4n)))

# an F32 of the bits n
def f32.tm(+bl: BL, n: Nat) -> S.Tm:
  ctor1(bl.get(bl, 13n), word.tm(32n, n, bl.get(bl, 1n), bl.get(bl, 2n), bl.get(bl, 3n), bl.get(bl, 4n)))

def chr.tm(+bl: BL, c: Nat) -> S.Tm:
  ctor1(bl.get(bl, 5n), u32.tm(bl, c))

def str.tm(s: String, +bl: BL) -> S.Tm:
  match s:
    case SNil{}:
      ctor0(bl.get(bl, 7n))
    case SCon{Chr{x}, t}:
      ctor2(bl.get(bl, 6n), chr.tm(bl, U32.to_nat(x)), str.tm(t, bl))

def nat.tm(n: Nat, +succ: Nat, base: S.Tm) -> S.Tm:
  match n:
    case 0n:
      base
    case 1n+p:
      ctor1(succ, nat.tm(p, succ, base))

def ap1(f: S.Tm, x: S.Tm) -> S.Tm:
  S.Ap{S.Q1{}, f, x}

# n as a Nat: past 256n it is U32.to_nat of a U32
def nat.lit(small: Bool, +bl: BL, n: Nat) -> S.Tm:
  match small:
    case True{}:
      nat.tm(n, bl.get(bl, 9n), ctor0(bl.get(bl, 8n)))
    case False{}:
      ap1(S.Ref{bl.get(bl, 11n)}, u32.tm(bl, n))

# n + e
def nat.plus(small: Bool, +bl: BL, n: Nat, e: S.Tm) -> S.Tm:
  match small:
    case True{}:
      nat.tm(n, bl.get(bl, 9n), e)
    case False{}:
      ap1(ap1(S.Ref{bl.get(bl, 12n)}, ap1(S.Ref{bl.get(bl, 11n)}, u32.tm(bl, n))), e)

# Patterns
# --------

type Bd is Data:
  Bd{+n: String, +t: AT}

# a case: its patterns left, the names it has bound, its body
type Row is Data:
  Row{+ps: List<&2, A.Pat>, +bs: List<&2, Bd>, +b: A.Ex}

def bits.pat(k: Nat, +n: Nat) -> A.Pat:
  match k:
    case 0n:
      A.PCtr{"WNil", Nil{}}
    case 1n+p:
      A.PCtr{"WCon", [A.PCtr{Bool.pick(String, Nat.is_eq(Nat.mod(n, 2n), 1n), "True", "False"), Nil{}}, bits.pat(p, Nat.div(n, 2n))]}

# a literal pattern as the constructor it is, one level
def pn(p: A.Pat) -> A.Pat:
  match p:
    case A.PNat{0n, q}:
      pn(q)
    case A.PNat{1n+k, q}:
      A.PCtr{"Succ", [A.PNat{k, q}]}
    case A.PNum{n}:
      A.PCtr{"U32", [bits.pat(32n, n)]}
    case A.PChr{c}:
      A.PCtr{"Chr", [A.PNum{c}]}
    case A.PStr{SNil{}}:
      A.PCtr{"SNil", Nil{}}
    case A.PStr{SCon{Chr{x}, t}}:
      A.PCtr{"SCon", [A.PChr{U32.to_nat(x)}, A.PStr{t}]}
    case o:
      o

def is.var(p: A.Pat) -> Bool:
  match p:
    case A.PVar{plus, n}:
      True{}
    case A.PErr{}:
      True{}
    case o:
      False{}

def is.plus(p: A.Pat) -> Bool:
  match p:
    case A.PVar{True{}, n}:
      True{}
    case o:
      False{}

def pat.cn(p: A.Pat) -> String:
  match p:
    case A.PCtr{n, ps}:
      n
    case o:
      ""

def pat.at(ps: List<&2, A.Pat>, j: Nat) -> A.Pat:
  match ps j:
    case Nil{} i:
      A.PErr{}
    case Con{p, t} 0n:
      p
    case Con{p, t} 1n+i:
      pat.at(t, i)

def nat.at(ps: List<&2, Nat>, j: Nat) -> Nat:
  match ps j:
    case Nil{} i:
      0n
    case Con{p, t} 0n:
      p
    case Con{p, t} 1n+i:
      nat.at(t, i)

def col.any(rows: List<&2, Row>, +j: Nat) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{Row{ps, bs, b}, t}:
      Bool.or(Bool.not(is.var(pn(pat.at(ps, j)))), col.any(t, j))

def fc.go(m: Nat, +j: Nat, +rows: List<&2, Row>, hit: Bool) -> Nat:
  match m hit:
    case 0n h:
      0n
    case 1n+p True{}:
      1n+j
    case 1n+p False{}:
      fc.go(p, 1n+j, rows, col.any(rows, 1n+j))

# 1 + the first of n columns where some case has a constructor, or 0
def fc(+rows: List<&2, Row>, n: Nat) -> Nat:
  fc.go(n, 0n, rows, col.any(rows, 0n))

def first.ne(+a: String, b: String) -> String:
  Bool.pick(String, String.is_empty(a), b, a)

# the constructor a column's first constructor pattern names
def col.ctor(rows: List<&2, Row>, +j: Nat) -> String:
  match rows:
    case Nil{}:
      ""
    case Con{Row{ps, bs, b}, t}:
      first.ne(pat.cn(pn(pat.at(ps, j))), col.ctor(t, j))

def wilds(n: Nat) -> List<&2, A.Pat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{A.PVar{False{}, "_"}, wilds(p)}

# ps as n patterns: cut, or filled with wildcards
def fit(n: Nat, ps: List<&2, A.Pat>) -> List<&2, A.Pat>:
  match n ps:
    case 0n q:
      Nil{}
    case 1n+k Nil{}:
      Con{A.PVar{False{}, "_"}, fit(k, Nil{})}
    case 1n+k Con{p, r}:
      Con{p, fit(k, r)}

def repl(+ps: List<&2, A.Pat>, +j: Nat, sub: List<&2, A.Pat>) -> List<&2, A.Pat>:
  List.append(&2, A.Pat, List.take(&2, A.Pat, ps, j), List.append(&2, A.Pat, sub, List.drop(&2, A.Pat, ps, 1n+j)))

def repl.n(+ps: List<&2, Nat>, +j: Nat, sub: List<&2, Nat>) -> List<&2, Nat>:
  List.append(&2, Nat, List.take(&2, Nat, ps, j), List.append(&2, Nat, sub, List.drop(&2, Nat, ps, 1n+j)))

def uids(m: Nat, +u: Nat) -> List<&2, Nat>:
  match m:
    case 0n:
      Nil{}
    case 1n+p:
      Con{u, uids(p, 1n+u)}

def afs(qs: List<&2, Nat>, +u: Nat) -> List<&2, AF>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, r}:
      Con{AF{q, AV{u}}, afs(r, 1n+u)}

def lab.of(r: Maybe<&2, GE>) -> Nat:
  match r:
    case Some{GC{ti, CI{n, lab, fs}}}:
      lab
    case o:
      0n

def sr.c(hit: Bool, sub: List<&2, A.Pat>, ps: List<&2, A.Pat>, bs: List<&2, Bd>, b: A.Ex, j: Nat, m: Nat) -> List<&2, Row>:
  match hit:
    case True{}:
      [Row{repl(ps, j, fit(m, sub)), bs, b}]
    case False{}:
      Nil{}

# a case at constructor lab of column j: its sub-patterns take the
# column's place; a variable there stands for the constructor on the new
# columns (binders fu on); a case at another constructor is gone
def sr(p: A.Pat, ps: List<&2, A.Pat>, bs: List<&2, Bd>, b: A.Ex, j: Nat, +lab: Nat, m: Nat, fu: Nat, dqs: List<&2, Nat>, g: Glo, fx: FX) -> List<&2, Row>:
  match p:
    case A.PCtr{n, sub}:
      sr.c(Nat.is_eq(lab.of(res(g, fx, "#", n)), lab), sub, ps, bs, b, j, m)
    case A.PVar{plus, x}:
      [Row{repl(ps, j, wilds(m)), Con{Bd{x, AC{lab, afs(dqs, fu)}}, bs}, b}]
    case o:
      Nil{}

def spec(rows: List<&2, Row>, +j: Nat, +lab: Nat, +m: Nat, +fu: Nat, +dqs: List<&2, Nat>, +g: Glo, +fx: FX) -> List<&2, Row>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Row{+ps, bs, b}, t}:
      List.append(&2, Row, sr(pn(pat.at(ps, j)), ps, bs, b, j, lab, m, fu, dqs, g, fx), spec(t, j, lab, m, fu, dqs, g, fx))

def pl.row(p: A.Pat, i: Nat, lab: Nat, g: Glo, fx: FX) -> Bool:
  match p:
    case A.PCtr{n, sub}:
      Bool.and(Nat.is_eq(lab.of(res(g, fx, "#", n)), lab), is.plus(pat.at(sub, i)))
    case o:
      False{}

# some case marks field i of constructor lab with a +
def plus.at(rows: List<&2, Row>, +j: Nat, +lab: Nat, +i: Nat, +g: Glo, +fx: FX) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{Row{ps, bs, b}, t}:
      Bool.or(pl.row(pn(pat.at(ps, j)), i, lab, g, fx), plus.at(t, j, lab, i, g, fx))

# some case marks column j itself with a +: the match may be used again
def col.plus(rows: List<&2, Row>, +j: Nat) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{Row{ps, bs, b}, t}:
      Bool.or(is.plus(pn(pat.at(ps, j))), col.plus(t, j))

# a field's quantity: its own, the match's where it is plain, + if asked
def fq(dq: Nat, qu: Nat, plus: Bool) -> Nat:
  match dq plus:
    case 0n p:
      0n
    case d True{}:
      2n
    case 2n False{}:
      2n
    case d False{}:
      qu

def fqs(dqs: List<&2, Nat>, +i: Nat, +qu: Nat, +rows: List<&2, Row>, +j: Nat, +lab: Nat, +g: Glo, +fx: FX) -> List<&2, Nat>:
  match dqs:
    case Nil{}:
      Nil{}
    case Con{d, r}:
      Con{fq(d, qu, plus.at(rows, j, lab, i, g, fx)), fqs(r, 1n+i, qu, rows, j, lab, g, fx)}

# Plans
# -----

type ArmP is Data:
  ArmP{+cx: Cx, +fqs: List<&2, Nat>, +lqs: List<&2, Nat>, +cols: List<&2, Nat>, +rows: List<&2, Row>}

# One branch of the match on binder u (column j) at constructor ci: the
# binders before u are bound again (pre), then ci's fields, then the
# binders after u (later); u stands for ci on its fields, and the cases
# are those that fit.
def arm.plan(cx: Cx, +u: Nat, +qu: Nat, un: String, +j: Nat, ci: CI, +pre: List<&2, LB>, +later: List<&2, LB>, outer: List<&2, LB>, +cols: List<&2, Nat>, +rows: List<&2, Row>) -> ArmP:
  match cx ci:
    case Cx{+g, +fx, bs, as, +d, +nu, +pend, self} CI{cn, +lab, +dqs}:
      +m = List.length(&2, Nat, dqs)
      +np = List.length(&2, LB, pre)
      +qs = fqs(dqs, 0n, qu, rows, j, lab, g, fx)
      +bs2 = List.reverse.go(&2, LB, relevel(later, Nat.add(d, Nat.add(np, m))), List.reverse.go(&2, LB, fields.lb(qs, nu, Nat.add(d, np)), List.reverse.go(&2, LB, relevel(pre, d), List.reverse(&2, LB, outer))))
      ArmP{Cx{g, fx, bs2, Con{VA{un, u, AC{lab, afs(dqs, nu)}}, as}, Nat.add(d, Nat.add(np, Nat.add(m, List.length(&2, LB, later)))), Nat.add(nu, m), List.append(&2, Nat, uids(m, nu), pend.after(pend, hd.is(pend, u), u)), self}, qs, lb.qs(later), repl.n(cols, j, uids(m, nu)), spec(rows, j, lab, m, nu, dqs, g, fx)}

type Plan is Data:
  PlFail{+m: Nat}
  PlLeaf{+cx: Cx, +b: A.Ex}
  PlSplit{+cx: Cx, +args: List<&2, S.Arg>, +u: Nat, +qu: Nat, +un: String, +j: Nat, +cis: List<&2, CI>, +pre: List<&2, LB>, +later: List<&2, LB>, +outer: List<&2, LB>, +cols: List<&2, Nat>, +rows: List<&2, Row>}

type CL is Data:
  CL{+ok: Bool, +cis: List<&2, CI>}

def ti.cis(r: Maybe<&2, TI>) -> CL:
  match r:
    case Some{TI{k, cs}}:
      CL{True{}, cs}
    case None{}:
      CL{False{}, Nil{}}

# the constructors of the datatype a constructor belongs to
def cis.of(r: Maybe<&2, GE>, types: List<&2, TI>) -> CL:
  match r:
    case Some{GC{ti, c}}:
      ti.cis(List.get(&2, TI, types, ti))
    case o:
      CL{False{}, Nil{}}

def cx.alias(cx: Cx, +n: String, t: AT) -> Cx:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      Cx{g, fx, blank.b(bs, n), Con{VA{n, 0n, t}, blank.a(as, n)}, d, nu, pend, self}

def leaf.one(p: A.Pat, c: Nat, cx: Cx) -> Cx:
  match p:
    case A.PVar{plus, x}:
      cx.alias(cx, x, AV{c})
    case o:
      cx

def leaf.cx(ps: List<&2, A.Pat>, cols: List<&2, Nat>, cx: Cx) -> Cx:
  match ps cols:
    case Con{p, pr} Con{c, cr}:
      leaf.cx(pr, cr, leaf.one(pn(p), c, cx))
    case q d:
      cx

def bs.cx(bs: List<&2, Bd>, cx: Cx) -> Cx:
  match bs:
    case Nil{}:
      cx
    case Con{Bd{n, t}, r}:
      bs.cx(r, cx.alias(cx, n, t))

def plan.ok(ok: Bool, cx: Cx, args: List<&2, S.Arg>, u: Nat, qu: Nat, un: String, j: Nat, cis: List<&2, CI>, pre: List<&2, LB>, later: List<&2, LB>, outer: List<&2, LB>, cols: List<&2, Nat>, rows: List<&2, Row>) -> Plan:
  match ok:
    case True{}:
      PlSplit{cx, args, u, qu, un, j, cis, pre, later, outer, cols, rows}
    case False{}:
      PlFail{2n}

# The match on binder u: the binders from the first plain one on are its
# arguments.
def plan.split(cx: Cx, +u: Nat, +j: Nat, cl: CL, cols: List<&2, Nat>, +rows: List<&2, Row>) -> Plan:
  match cx cl:
    case Cx{g, fx, +bs, as, +d, nu, +pend, self} CL{True{}, cis}:
      +lbs = List.reverse(&2, LB, bs)
      +tl = tele(lbs, lb.stop(lbs, u), u)
      +qu = Bool.pick(Nat, col.plus(rows, j), 2n, lb.q(tl, lb.is(tl, u), u))
      plan.ok(Bool.and(S.mem(pend, u), Nat.is_lt(qu, 9n)), Cx{g, fx, bs, as, d, nu, pend, self}, lb.args(tl, d, u, qu), u, qu, lb.n(tl, lb.is(tl, u), u), j, cis, before(tl, lb.is(tl, u), u), after(tl, lb.is(tl, u), u), outer(lbs, lb.stop(lbs, u), u), cols, rows)
    case c CL{False{}, cis}:
      PlFail{3n}

def glo.types(g: Glo) -> List<&2, TI>:
  match g:
    case Glo{names, types, laws, bl}:
      types

def cx.g(cx: Cx) -> Glo:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      g

def cx.res(cx: Cx, tag: String, n: String) -> Maybe<&2, GE>:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      res(g, fx, tag, n)

def plan.rows(+j1: Nat, +cx: Cx, +cols: List<&2, Nat>, +rows: List<&2, Row>, first: Row) -> Plan:
  match j1 first:
    case 0n Row{ps, bs, b}:
      PlLeaf{bs.cx(bs, leaf.cx(ps, cols, cx)), b}
    case 1n+j r:
      plan.split(cx, nat.at(cols, j), j, cis.of(cx.res(cx, "#", col.ctor(rows, j)), glo.types(cx.g(cx))), cols, rows)

# What a match does next: its first case where no pattern is left to
# test, or a split on the first column that has a constructor.
def plan(cx: Cx, cols: List<&2, Nat>, rows: List<&2, Row>) -> Plan:
  match cols rows:
    case Con{c, Nil{}} Nil{}:
      plan.split(cx, c, 0n, CL{True{}, Nil{}}, [c], Nil{})
    case cs Nil{}:
      PlFail{1n}
    case +cs Con{+r, +t}:
      plan.rows(fc(Con{r, t}, List.length(&2, Nat, cs)), cx, cs, Con{r, t}, r)

# Names
# -----

def cx.bind(cx: Cx, +n: String, q: Nat) -> Cx:
  match cx:
    case Cx{g, fx, bs, as, +d, +nu, pend, self}:
      Cx{g, fx, Con{LB{n, q, nu, d}, blank.b(bs, n)}, blank.a(as, n), 1n+d, 1n+nu, Nil{}, self}

# a parameter: it may be matched, after those before it
def cx.param(cx: Cx, +n: String, q: Nat) -> Cx:
  match cx:
    case Cx{g, fx, bs, as, +d, +nu, pend, self}:
      Cx{g, fx, Con{LB{n, q, nu, d}, blank.b(bs, n)}, blank.a(as, n), 1n+d, 1n+nu, List.append(&2, Nat, pend, [nu]), self}

def cx0(g: Glo, fx: FX, k: Nat) -> Cx:
  Cx{g, fx, Nil{}, Nil{}, 0n, 1n, Nil{}, k}

def cx.bl(cx: Cx) -> BL:
  match cx:
    case Cx{Glo{names, types, laws, bl}, fx, bs, as, d, nu, pend, self}:
      bl

def cx.lk(cx: Cx, n: String) -> LR:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      name.lk(bs, as, d, n)

def cx.trust(cx: Cx) -> Bool:
  match cx:
    case Cx{g, FX{pre, als, trust}, bs, as, d, nu, pend, self}:
      trust

def cx.self(cx: Cx) -> Nat:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      self

def pkn(c: Bool, a: Nat, b: Nat) -> Nat:
  Bool.pick(Nat, c, a, b)

def name.code(+n: String) -> Nat:
  pkn(String.eq(n, "Type"), 1n, pkn(String.eq(n, "Data"), 2n, pkn(String.eq(n, "Quant"), 3n, pkn(String.eq(n, "Kind"), 4n, 0n))))

def ref.ok(ok: Bool, k: Nat) -> S.Tm:
  match ok:
    case True{}:
      S.Ref{k}
    case False{}:
      poison(2n)

# a def named in a body is one whose own body stands above, a type, or
# the def being read
def var.glo(r: Maybe<&2, GE>, trust: Bool, self: Nat) -> S.Tm:
  match r:
    case Some{GD{+k, np, nq, ty, ti}}:
      ref.ok(Bool.or(ty, Bool.or(trust, Nat.is_le(k, self))), k)
    case o:
      poison(1n)

def fx.trust(fx: FX) -> Bool:
  match fx:
    case FX{pre, als, trust}:
      trust

def var.sp(c: Nat, g: Glo, +fx: FX, n: String, self: Nat) -> S.Tm:
  match c:
    case 1n:
      S.T1()
    case 2n:
      S.T2()
    case 3n:
      S.Enu{S.QS()}
    case 4n:
      S.Ann{S.Lam{S.Q1{}, S.Typ{S.Var{0n}}}, S.All{S.Q1{}, S.Enu{S.QS()}, S.T1()}}
    case j:
      var.glo(res(g, fx, "", n), fx.trust(fx), self)

def var.go(r: LR, bs: List<&2, LB>, as: List<&2, VA>, d: Nat, g: Glo, fx: FX, +n: String, self: Nat) -> S.Tm:
  match r:
    case LVar{i, q, u}:
      S.Var{i}
    case LAli{t}:
      at.tm(1000n, bs, as, d, AOne{t})
    case LNone{}:
      var.sp(name.code(n), g, fx, n, self)

def var.tm(cx: Cx, +n: String) -> S.Tm:
  match cx:
    case Cx{g, fx, +bs, +as, +d, nu, pend, self}:
      var.go(name.lk(bs, as, d, n), bs, as, d, g, fx, n, self)

def qfill(k: Nat, h: S.Tm, +plus: Bool) -> S.Tm:
  match k:
    case 0n:
      h
    case 1n+p:
      qfill(p, S.Ap{S.Q1{}, h, S.Lab{Bool.pick(Nat, plus, 2n, 1n)}}, plus)

# D<..> on n arguments: its missing leading quantities are &1, or &2
# under a +
def ty.head(r: Maybe<&2, GE>, n: Nat, plus: Bool, trust: Bool, self: Nat) -> S.Tm:
  match r:
    case Some{GD{+k, np, nq, ty, ti}}:
      qfill(Nat.min(Nat.sub(np, n), nq), ref.ok(Bool.or(ty, Bool.or(trust, Nat.is_le(k, self))), k), plus)
    case o:
      poison(1n)

def sig.tm(bl: BL, a: S.Tm, lam: S.Tm) -> S.Tm:
  ap1(ap1(ap1(ap1(S.Ref{bl.get(bl, 10n)}, S.Lab{1n}), S.Lab{1n}), a), lam)

def lr.u(r: LR) -> Nat:
  match r:
    case LVar{i, q, u}:
      u
    case LAli{AV{u}}:
      u
    case o:
      0n

def lr.u.old(r: LR) -> Nat:
  match r:
    case LVar{i, q, u}:
      u
    case o:
      0n

def cols.go(xs: List<&2, String>, +bs: List<&2, LB>, +as: List<&2, VA>, +d: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{lr.u(name.lk(bs, as, d, x)), cols.go(r, bs, as, d)}

def cols.of(cx: Cx, xs: List<&2, String>) -> List<&2, Nat>:
  match cx:
    case Cx{g, fx, bs, as, d, nu, pend, self}:
      cols.go(xs, bs, as, d)

def rows.of(cs: List<&2, A.Case>) -> List<&2, Row>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{A.Case{ps, b}, r}:
      Con{Row{ps, Nil{}, b}, rows.of(r)}

def labs(cis: List<&2, CI>) -> List<&2, Nat>:
  match cis:
    case Nil{}:
      Nil{}
    case Con{CI{n, lab, fs}, r}:
      Con{lab, labs(r)}

def par.ty(q: Nat, t: A.Ex) -> A.Ex:
  match q:
    case 3n:
      A.EVar{"Quant"}
    case j:
      t

# The translation
# ---------------

type DO is Data:
  DE{+cx: Cx, +e: A.Ex}
  DApp{+cx: Cx, +h: S.Tm, +xs: List<&2, A.Ex>}
  DPay{+cx: Cx, +qs: List<&2, Nat>, +xs: List<&2, A.Ex>}
  DCt{+cx: Cx, +r: Maybe<&2, GE>, +xs: List<&2, A.Ex>}
  DDs{+cx: Cx, +r: LR, +p: A.Pat, +b: A.Ex}
  DPt{+cx: Cx, +vs: List<&2, A.Ex>}
  DPh{+cx: Cx, +xs: List<&2, String>, +b: A.Ex}
  DPl{+p: Plan}
  DArms{+cx: Cx, +u: Nat, +qu: Nat, +un: String, +j: Nat, +cis: List<&2, CI>, +pre: List<&2, LB>, +later: List<&2, LB>, +outer: List<&2, LB>, +cols: List<&2, Nat>, +rows: List<&2, Row>}
  DArm{+a: ArmP}
  DAll{+cx: Cx, +ps: List<&2, A.Par>, +t: A.Ex}
  DLam{+cx: Cx, +ps: List<&2, A.Par>, +b: A.Ex}
  DLawL{+cx: Cx, +ps: List<&2, A.Par>, +t: A.Ex, +b: A.Ex}
  DTyL{+cx: Cx, +ps: List<&2, A.Par>, +cis: List<&2, CI>, +cs: List<&2, A.Ctr>}
  DCs{+cx: Cx, +cis: List<&2, CI>, +cs: List<&2, A.Ctr>}
  DFs{+cx: Cx, +fs: List<&2, A.Par>}

def tm(+f: Nat, op: DO) -> S.Tm:
  match f op:
    case 0n o:
      poison(8n)
    case 1n+g DE{cx, A.EVar{n}}:
      var.tm(cx, n)
    case 1n+g DE{cx, A.EFlt{n}}:
      f32.tm(cx.bl(cx), n)
    case 1n+g DE{cx, A.ENum{n}}:
      u32.tm(cx.bl(cx), n)
    case 1n+g DE{cx, A.ENat{n, A.ENil{}}}:
      nat.lit(Nat.is_le(n, 256n), cx.bl(cx), n)
    case 1n+g DE{cx, A.ENat{n, e}}:
      nat.plus(Nat.is_le(n, 256n), cx.bl(cx), n, tm(g, DE{cx, e}))
    case 1n+g DE{cx, A.EChr{c}}:
      chr.tm(cx.bl(cx), c)
    case 1n+g DE{cx, A.EStr{s}}:
      str.tm(s, cx.bl(cx))
    case 1n+g DE{cx, A.ECtr{n, xs}}:
      tm(g, DCt{cx, cx.res(cx, "#", n), xs})
    case 1n+g DE{cx, A.ELam{q, x, b}}:
      S.Lam{qq(q), tm(g, DE{cx.bind(cx, x, q), b})}
    case 1n+g DE{cx, A.EApp{fn, xs}}:
      tm(g, DApp{cx, tm(g, DE{cx, fn}), xs})
    case 1n+g DE{cx, A.ETyp{n, plus, xs}}:
      tm(g, DApp{cx, ty.head(cx.res(cx, "", n), List.length(&2, A.Ex, xs), plus, cx.trust(cx), cx.self(cx)), xs})
    case 1n+g DE{cx, A.EAnn{x, t}}:
      S.Ann{tm(g, DE{cx, x}), tm(g, DE{cx, t})}
    case 1n+g DE{cx, A.ERfl{}}:
      S.Rfl{}
    case 1n+g DE{cx, A.EEql{a, b, t}}:
      S.Eql{tm(g, DE{cx, a}), tm(g, DE{cx, b}), tm(g, DE{cx, t})}
    case 1n+g DE{cx, A.ERwt{e, nm, p, b}}:
      S.Rwt{tm(g, DE{cx, e}), tm(g, DE{cx.bind(cx.bind(cx, "_", 0n), nm, 0n), p}), tm(g, DE{cx, b})}
    case 1n+g DE{cx, A.EAll{q, x, a, b}}:
      S.All{qq(q), tm(g, DE{cx, a}), tm(g, DE{cx.bind(cx, x, q), b})}
    case 1n+g DE{cx, A.ESig{x, a, b}}:
      sig.tm(cx.bl(cx), tm(g, DE{cx, a}), S.Lam{S.Q0{}, tm(g, DE{cx.bind(cx, x, 0n), b})})
    case 1n+g DE{cx, A.EQua{n}}:
      S.Lab{n}
    case 1n+g DE{cx, A.EMin{a, b}}:
      S.Min{tm(g, DE{cx, a}), tm(g, DE{cx, b})}
    case 1n+g DE{cx, A.ELet{q, x, v, b}}:
      S.Let{qq(q), tm(g, DE{cx, v}), tm(g, DE{cx.bind(cx, x, q), b})}
    case 1n+g DE{cx, A.EDes{p, v, b}}:
      tm(g, DPl{plan(cx, [lr.u(cx.lk(cx, v))], [Row{[p], Nil{}, b}])})
    case 1n+g DE{cx, A.EPar{xs, vs, b}}:
      S.Ap{S.Q1{}, S.Prj{tm(g, DPh{cx, xs, b})}, tm(g, DPt{cx, vs})}
    case 1n+g DE{cx, A.EMat{xs, cs}}:
      tm(g, DPl{plan(cx, cols.of(cx, xs), rows.of(cs))})
    case 1n+g DE{cx, e}:
      poison(3n)
    case 1n+g DApp{cx, h, Nil{}}:
      h
    case 1n+g DApp{cx, h, Con{x, r}}:
      tm(g, DApp{cx, S.Ap{S.Q1{}, h, tm(g, DE{cx, x})}, r})
    case 1n+g DPay{cx, Nil{}, Nil{}}:
      S.Lab{0n}
    case 1n+g DPay{cx, Con{q, qr}, Con{x, xr}}:
      S.Tup{qq(q), tm(g, DE{cx, x}), tm(g, DPay{cx, qr, xr})}
    case 1n+g DPay{cx, qs, xs}:
      poison(5n)
    case 1n+g DCt{cx, Some{GC{ti, CI{n, lab, fs}}}, xs}:
      S.Tup{S.Q1{}, S.Lab{lab}, tm(g, DPay{cx, fs, xs})}
    case 1n+g DCt{cx, r, xs}:
      poison(4n)
    case 1n+g DDs{cx, LVar{i, q, u}, p, b}:
      tm(g, DPl{plan(cx, [u], [Row{[p], Nil{}, b}])})
    case 1n+g DDs{cx, r, p, b}:
      poison(6n)
    case 1n+g DPt{cx, Nil{}}:
      poison(7n)
    case 1n+g DPt{cx, Con{v, Nil{}}}:
      tm(g, DE{cx, v})
    case 1n+g DPt{cx, Con{v, Con{w, r}}}:
      S.Tup{S.Q1{}, tm(g, DE{cx, v}), tm(g, DPt{cx, Con{w, r}})}
    case 1n+g DPh{cx, Nil{}, b}:
      poison(7n)
    case 1n+g DPh{cx, Con{x, Nil{}}, b}:
      S.Lam{S.Q1{}, tm(g, DE{cx.bind(cx, x, 1n), b})}
    case 1n+g DPh{cx, Con{x, Con{y, Nil{}}}, b}:
      S.Lam{S.Q1{}, S.Lam{S.Q1{}, tm(g, DE{cx.bind(cx.bind(cx, x, 1n), y, 1n), b})}}
    case 1n+g DPh{cx, Con{x, Con{y, Con{z, r}}}, b}:
      S.Lam{S.Q1{}, S.Prj{tm(g, DPh{cx.bind(cx, x, 1n), Con{y, Con{z, r}}, b})}}
    case 1n+g DPl{PlFail{m}}:
      poison(Nat.add(10n, m))
    case 1n+g DPl{PlLeaf{cx, b}}:
      tm(g, DE{cx, b})
    case 1n+g DPl{PlSplit{cx, args, u, qu, un, j, cis, pre, later, outer, cols, rows}}:
      S.spine(args, lams(lb.qs(pre), S.Prj{tm(g, DArms{cx, u, qu, un, j, cis, pre, later, outer, cols, rows})}))
    case 1n+g DArms{cx, u, qu, un, j, Nil{}, pre, later, outer, cols, rows}:
      S.Efq{}
    case 1n+g DArms{cx, u, qu, un, j, Con{CI{cn, lab, dqs}, cr}, pre, later, outer, cols, rows}:
      S.Mat{lab, tm(g, DArm{arm.plan(cx, u, qu, un, j, CI{cn, lab, dqs}, pre, later, outer, cols, rows)}), tm(g, DArms{cx, u, qu, un, j, cr, pre, later, outer, cols, rows})}
    case 1n+g DArm{ArmP{cx, fqs, lqs, cols, rows}}:
      fields(fqs, S.Mat{0n, lams(lqs, tm(g, DPl{plan(cx, cols, rows)})), S.Efq{}})
    case 1n+g DAll{cx, Nil{}, t}:
      tm(g, DE{cx, t})
    case 1n+g DAll{cx, Con{A.Par{q, n, ty}, r}, t}:
      S.All{qq(pq(q)), tm(g, DE{cx, par.ty(q, ty)}), tm(g, DAll{cx.bind(cx, n, pq(q)), r, t})}
    case 1n+g DLam{cx, Nil{}, b}:
      tm(g, DE{cx, b})
    case 1n+g DLam{cx, Con{A.Par{q, n, ty}, r}, b}:
      S.Lam{qq(pq(q)), tm(g, DLam{cx.param(cx, n, pq(q)), r, b})}
    case 1n+g DLawL{cx, Nil{}, t, b}:
      tm(g, DE{cx, b})
    case 1n+g DLawL{cx, Con{A.Par{q, n, ty}, r}, A.EAll{lq, x, a, rest}, b}:
      S.Lam{qq(lq), tm(g, DLawL{cx.param(cx, n, lq), r, rest, b})}
    case 1n+g DLawL{cx, Con{A.Par{q, n, ty}, r}, t, b}:
      S.Lam{S.Q1{}, tm(g, DLawL{cx.param(cx, n, 1n), r, t, b})}
    case 1n+g DTyL{cx, Nil{}, cis, cs}:
      S.Sig{S.Q1{}, S.Enu{labs(cis)}, S.Ap{S.Q1{}, tm(g, DCs{cx.bind(cx, "", 1n), cis, cs}), S.Var{0n}}}
    case 1n+g DTyL{cx, Con{A.Par{q, n, ty}, r}, cis, cs}:
      S.Lam{qq(pq(q)), tm(g, DTyL{cx.bind(cx, n, pq(q)), r, cis, cs})}
    case 1n+g DCs{cx, Con{CI{cn, lab, dqs}, cr}, Con{A.Ctr{n, fs}, sr}}:
      S.Mat{lab, tm(g, DFs{cx, fs}), tm(g, DCs{cx, cr, sr})}
    case 1n+g DCs{cx, cis, cs}:
      S.Efq{}
    case 1n+g DFs{cx, Nil{}}:
      S.Enu{[0n]}
    case 1n+g DFs{cx, Con{A.Par{q, n, ty}, r}}:
      S.Sig{qq(pq(q)), tm(g, DE{cx, ty}), tm(g, DFs{cx.bind(cx, n, pq(q)), r})}

# Declarations
# ------------

type G1 is Data:
  G1{+names: M.Tab<GE>, +types: List<&2, TI>, +laws: List<&2, LawE>, +nk: Nat, +nl: Nat, +nt: Nat, +dn: List<&2, String>, +tr: List<&2, Nat>}

# The machine's operations: the laws of Base no def fills (`bend base`).
# Each is a def the calculus has no step for: under its parameters, a
# match on nothing, which the evaluator leaves as the call it is.
def prims() -> List<&2, String>:
  ["U32.to_f32", "F32.to_u32", "F32.add", "F32.sub", "F32.mul", "F32.div", "F32.mod", "F32.pow", "F32.atan2", "F32.neg", "F32.abs", "F32.sqrt",
   "F32.exp", "F32.log", "F32.log2", "F32.log10", "F32.sin", "F32.cos", "F32.tan", "F32.asin", "F32.acos", "F32.atan", "F32.sinh", "F32.cosh",
   "F32.tanh", "F32.floor", "F32.ceil", "F32.trunc", "F32.is_eq", "F32.is_ne", "F32.is_lt", "F32.is_le", "F32.is_gt", "F32.is_ge", "F32.show",
   "F32.bits", "F32.read", "F32.from_nat", "Array.atomic.add", "Array.atomic.min", "Array.atomic.max", "Array.atomic.and", "Array.atomic.or",
   "Array.atomic.xor", "Array.atomic.exch", "Array.atomic.cas", "Array.atomic.fadd"]

def str.in(xs: List<&2, String>, +n: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(String.eq(x, n), str.in(r, n))

# a law of a trusted file (Base) that is one of the machine's operations
def is.prim(trust: Bool, +n: String) -> Bool:
  Bool.and(trust, str.in(prims(), n))

# a law's parameters: how many, and the def that takes them and stops
def law.np(t: A.Ex) -> Nat:
  match t:
    case A.EAll{q, x, a, b}:
      1n+law.np(b)
    case o:
      0n

def prim.body(t: A.Ex) -> S.Tm:
  match t:
    case A.EAll{q, x, a, b}:
      S.Lam{qq(q), prim.body(b)}
    case o:
      S.Efq{}

def par.qs(fs: List<&2, A.Par>) -> List<&2, Nat>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{A.Par{q, n, t}, r}:
      Con{pq(q), par.qs(r)}

def mk.cis(cs: List<&2, A.Ctr>, +pre: String, +lab: Nat) -> List<&2, CI>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{A.Ctr{n, fs}, r}:
      Con{CI{pre ++ n, lab, par.qs(fs)}, mk.cis(r, pre, 1n+lab)}

def reg.cis(cis: List<&2, CI>, names: M.Tab<GE>, +nt: Nat) -> M.Tab<GE>:
  match cis:
    case Nil{}:
      names
    case Con{CI{+n, lab, fs}, r}:
      reg.cis(r, M.set(GE, names, "#" ++ n, GC{nt, CI{n, lab, fs}}), nt)

def hd.q(ps: List<&2, A.Par>) -> Bool:
  match ps:
    case Con{A.Par{3n, n, t}, r}:
      True{}
    case Con{A.Par{q, n, A.EVar{s}}, r}:
      String.eq(s, "Quant")
    case o:
      False{}

# the leading quantity parameters
def nq(ps: List<&2, A.Par>, hit: Bool) -> Nat:
  match ps hit:
    case Con{p, +t} True{}:
      1n+nq(t, hd.q(t))
    case q h:
      0n

def kindy(t: A.Ex) -> Bool:
  match t:
    case A.EVar{+s}:
      Bool.or(String.eq(s, "Type"), String.eq(s, "Data"))
    case A.EApp{A.EVar{s}, xs}:
      String.eq(s, "Kind")
    case o:
      False{}

def law.hit(laws: List<&2, LawE>, k: String) -> Bool:
  match laws:
    case Nil{}:
      False{}
    case Con{LawE{n, t, fx}, r}:
      String.eq(n, k)

def law.get(laws: List<&2, LawE>, hit: Bool, +k: String) -> Maybe<&2, LawE>:
  match laws hit:
    case Nil{} h:
      None{}
    case Con{l, r} True{}:
      Some{l}
    case Con{l, +r} False{}:
      law.get(r, law.hit(r, k), k)

def law.has(+laws: List<&2, LawE>, +k: String) -> Bool:
  Maybe.is_some(&2, LawE, law.get(laws, law.hit(laws, k), k))

def law.als(als: List<&2, AL>, +laws: List<&2, LawE>, +n: String, dflt: String) -> String:
  match als:
    case Nil{}:
      dflt
    case Con{AL{+a, +p}, t}:
      Bool.pick(String, Bool.and(String.starts_with(n, a), law.has(laws, p ++ String.drop(n, String.length(a)))), p ++ String.drop(n, String.length(a)), law.als(t, laws, n, dflt))

# the law a def with no type fills: one of its file, or of an import
def law.name(+laws: List<&2, LawE>, fx: FX, +n: String) -> String:
  match fx:
    case FX{+pre, als, trust}:
      Bool.pick(String, law.has(laws, pre ++ n), pre ++ n, law.als(als, laws, n, pre ++ n))

def plen(ps: List<&2, A.Par>) -> Nat:
  List.length(&2, A.Par, ps)

def p1.typ(st: G1, fx: FX, +n: String, +ps: List<&2, A.Par>, +cs: List<&2, A.Ctr>) -> G1:
  match st fx:
    case G1{names, types, laws, +nk, +nl, +nt, dn, tr} FX{+pre, als, trust}:
      G1{reg.cis(mk.cis(cs, pre, nl), M.set(GE, names, pre ++ n, GD{nk, plen(ps), nq(ps, hd.q(ps)), True{}, 1n+nt}), nt), Con{TI{nk, mk.cis(cs, pre, nl)}, types}, laws, 1n+nk, Nat.add(nl, List.length(&2, A.Ctr, cs)), 1n+nt, Con{pre ++ n, dn}, tr}

# a def's name and place; un: it is taken on trust (@unsafe, or one of
# the machine's operations), and its place is kept in tr
def p1.put(st: G1, +cn: String, np: Nat, nq: Nat, ty: Bool, un: Bool) -> G1:
  match st:
    case G1{names, types, laws, +nk, nl, nt, dn, +tr}:
      G1{M.set(GE, names, cn, GD{nk, np, nq, ty, 0n}), types, laws, 1n+nk, nl, nt, Con{cn, dn}, Bool.pick(List<&2, Nat>, un, Con{nk, tr}, tr)}

def g1.laws(st: G1) -> List<&2, LawE>:
  match st:
    case G1{names, types, laws, nk, nl, nt, dn, tr}:
      laws

def fx.pre(fx: FX) -> String:
  match fx:
    case FX{pre, als, trust}:
      pre

def p1.law(st: G1, +fx: FX, n: String, t: A.Ex) -> G1:
  match st:
    case G1{names, types, laws, nk, nl, nt, dn, tr}:
      G1{names, types, Con{LawE{fx.pre(fx) ++ n, t, fx}, laws}, nk, nl, nt, dn, tr}

def p1.law.if(prim: Bool, st: G1, +fx: FX, +n: String, +t: A.Ex) -> G1:
  match prim:
    case True{}:
      p1.put(st, fx.pre(fx) ++ n, law.np(t), 0n, False{}, True{})
    case False{}:
      p1.law(st, fx, n, t)

def p1.decl(d: A.Decl, +st: G1, +fx: FX) -> G1:
  match d:
    case A.DTyp{n, ps, k, cs}:
      p1.typ(st, fx, n, ps, cs)
    case A.DDef{n, uns, +ps, A.ENil{}, b}:
      p1.put(st, law.name(g1.laws(st), fx, n), plen(ps), 0n, False{}, uns)
    case A.DDef{n, uns, +ps, t, b}:
      p1.put(st, fx.pre(fx) ++ n, plen(ps), nq(ps, hd.q(ps)), kindy(t), uns)
    case A.DLaw{+n, t}:
      p1.law.if(is.prim(fx.trust(fx), n), st, fx, n, t)
    case o:
      st

def p1.ds(ds: List<&2, A.Decl>, st: G1, +fx: FX) -> G1:
  match ds:
    case Nil{}:
      st
    case Con{d, r}:
      p1.ds(r, p1.decl(d, st, fx), fx)

def p1.mods(ms: List<&2, Mod>, st: G1) -> G1:
  match ms:
    case Nil{}:
      st
    case Con{Mod{fx, ds}, r}:
      p1.mods(r, p1.ds(ds, st, fx))

def k.of(r: Maybe<&2, GE>) -> Nat:
  match r:
    case Some{GD{k, np, nq, ty, ti}}:
      k
    case o:
      900000n

def bl.mk(+names: M.Tab<GE>) -> BL:
  BL{lab.of(M.get(GE, names, "#U32")), lab.of(M.get(GE, names, "#WCon")), lab.of(M.get(GE, names, "#WNil")), lab.of(M.get(GE, names, "#True")),
    lab.of(M.get(GE, names, "#False")), lab.of(M.get(GE, names, "#Chr")), lab.of(M.get(GE, names, "#SCon")), lab.of(M.get(GE, names, "#SNil")),
    lab.of(M.get(GE, names, "#Zero")), lab.of(M.get(GE, names, "#Succ")), k.of(M.get(GE, names, "Sigma")), k.of(M.get(GE, names, "U32.to_nat")),
    k.of(M.get(GE, names, "Nat.add")), lab.of(M.get(GE, names, "#F32"))}

def fuel() -> Nat:
  100000n

def ti.cs(r: Maybe<&2, TI>) -> List<&2, CI>:
  match r:
    case Some{TI{k, cs}}:
      cs
    case None{}:
      Nil{}

def cis.for(r: Maybe<&2, GE>, types: List<&2, TI>) -> List<&2, CI>:
  match r:
    case Some{GD{k, np, nq, ty, 1n+ti}}:
      ti.cs(List.get(&2, TI, types, ti))
    case o:
      Nil{}

def p2.law(r: Maybe<&2, LawE>, +g: Glo, fx: FX, +k: Nat, ps: List<&2, A.Par>, b: A.Ex) -> List<&2, S.Def>:
  match r:
    case Some{LawE{ln, +lt, lfx}}:
      [S.Def{tm(fuel(), DE{cx0(g, lfx, k), lt}), tm(fuel(), DLawL{cx0(g, fx, k), ps, lt, b})}]
    case None{}:
      [S.Def{poison(20n), poison(20n)}]

def glo.laws(g: Glo) -> List<&2, LawE>:
  match g:
    case Glo{names, types, laws, bl}:
      laws

def law.find(+laws: List<&2, LawE>, +n: String) -> Maybe<&2, LawE>:
  law.get(laws, law.hit(laws, n), n)

# the def a declaration is, if it is one
def p2.decl(d: A.Decl, +g: Glo, +fx: FX, +k: Nat) -> List<&2, S.Def>:
  match d:
    case A.DTyp{n, +ps, kd, cs}:
      [S.Def{tm(fuel(), DAll{cx0(g, fx, k), ps, kd}), tm(fuel(), DTyL{cx0(g, fx, k), ps, cis.for(res(g, fx, "", n), glo.types(g)), cs})}]
    case A.DDef{n, uns, ps, A.ENil{}, b}:
      p2.law(law.find(glo.laws(g), law.name(glo.laws(g), fx, n)), g, fx, k, ps, b)
    case A.DDef{n, uns, +ps, t, b}:
      [S.Def{tm(fuel(), DAll{cx0(g, fx, k), ps, t}), tm(fuel(), DLam{cx0(g, fx, k), ps, b})}]
    case A.DLaw{n, +t}:
      Bool.pick(List<&2, S.Def>, is.prim(fx.trust(fx), n), [S.Def{tm(fuel(), DE{cx0(g, fx, k), t}), prim.body(t)}], Nil{})
    case o:
      Nil{}

def d.n(d: A.Decl, trust: Bool) -> Nat:
  match d:
    case A.DTyp{n, ps, k, cs}:
      1n
    case A.DDef{n, uns, ps, t, b}:
      1n
    case A.DLaw{n, t}:
      Bool.pick(Nat, is.prim(trust, n), 1n, 0n)
    case o:
      0n

def ds.n(ds: List<&2, A.Decl>, +trust: Bool) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, r}:
      Nat.add(d.n(d, trust), ds.n(r, trust))

def p2.ds(ds: List<&2, A.Decl>, +g: Glo, +fx: FX, +k: Nat) -> List<&2, S.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, r}:
      List.append(&2, S.Def, p2.decl(d, g, fx, k), p2.ds(r, g, fx, Nat.add(k, d.n(d, fx.trust(fx)))))

def p2.mods(ms: List<&2, Mod>, +g: Glo, +k: Nat) -> List<&2, S.Def>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Mod{+fx, +ds}, r}:
      List.append(&2, S.Def, p2.ds(ds, g, fx, k), p2.mods(r, g, Nat.add(k, ds.n(ds, fx.trust(fx)))))

# the laws no def fills
def todo(laws: List<&2, LawE>, +names: M.Tab<GE>) -> Nat:
  match laws:
    case Nil{}:
      0n
    case Con{LawE{n, t, fx}, r}:
      Nat.add(Bool.pick(Nat, Maybe.is_some(&2, GE, M.get(GE, names, n)), 0n, 1n), todo(r, names))

# A book, its defs' names in order, what its names mean, and how many
# laws are open.
type Out is Data:
  Out{+bk: S.Book, +dn: List<&2, String>, +g: Glo, +todo: Nat, +tr: List<&2, Nat>}

def out(+ms: List<&2, Mod>, st: G1) -> Out:
  match st:
    case G1{+names, types, +laws, nk, nl, nt, dn, tr}:
      +g = {Glo{names, List.reverse(&2, TI, types), laws, bl.mk(names)} : Glo}
      Out{p2.mods(ms, g, 0n), List.reverse(&2, String, dn), g, todo(laws, names), tr}

# The book of some files, each after the files it imports.
def elab(+ms: List<&2, Mod>) -> Out:
  out(ms, p1.mods(ms, G1{M.TN{}, Nil{}, Nil{}, 0n, 10n, 0n, Nil{}, Nil{}}))

# a name less its file's prefix: what follows the last '~'
def strip.go(s: String, +acc: String) -> String:
  match s:
    case SNil{}:
      String.reverse(acc)
    case SCon{Chr{+x}, t}:
      strip.go(t, Bool.pick(String, U32.is_eq(x, 126), SNil{}, SCon{Chr{x}, acc}))

def strip(s: String) -> String:
  strip.go(s, SNil{})
