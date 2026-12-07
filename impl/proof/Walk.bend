import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Sub.bend as U
import ./Inst.bend as I
import ./Subs.bend as B
import ./Par.bend as P
import ./Conv.bend as K

# A call walks its def's case tree by the calculus's own steps: where the
# walk of a tree t on arguments xs, under the values vs its lambdas bound,
# leaves at a leaf, the term t stands for there (t under vs, on xs)
# computes to that leaf. A lambda takes its argument by beta, a pair match
# by split, a label match by hit or miss; a node whose argument is a
# variable of the tree takes no step. So a call computes to its leaf:
# the def's name unfolds (delta) in the head of the call, and the walk
# goes on from the body.

# Steps inside a term
# -------------------

# A term with one hole: the places a run steps into, and the head of a
# spine.
type Ctx is Data:
  ApL{+q: S.Q, +x: S.Tm}
  ApR{+q: S.Q, +f: S.Tm}
  LetV{+q: S.Q, +f: S.Tm}
  TupL{+q: S.Q, +b: S.Tm}
  TupR{+q: S.Q, +a: S.Tm}
  RwtE{+m: S.Tm, +f: S.Tm}
  MinL{+b: S.Tm}
  MinR{+a: S.Tm}
  Sp{+xs: List<&2, S.Arg>}

def plug(c: Ctx, t: S.Tm) -> S.Tm:
  match c:
    case ApL{q, x}:
      S.Ap{q, t, x}
    case ApR{q, f}:
      S.Ap{q, f, t}
    case LetV{q, f}:
      S.Let{q, t, f}
    case TupL{q, b}:
      S.Tup{q, t, b}
    case TupR{q, a}:
      S.Tup{q, a, t}
    case RwtE{m, f}:
      S.Rwt{t, m, f}
    case MinL{b}:
      S.Min{t, b}
    case MinR{a}:
      S.Min{a, t}
    case Sp{xs}:
      S.spine(xs, t)

# A step in the head of a spine is a step of the spine.
def par.spine(-bk: S.Book, xs: List<&2, S.Arg>, +a: S.Tm, +b: S.Tm, p: S.Par<bk, a, b>) -> S.Par<bk, S.spine(xs, a), S.spine(xs, b)>:
  match xs:
    case Nil{}:
      p
    case Con{S.Arg{+q, +x}, r}:
      par.spine(bk, r, S.Ap{q, a, x}, S.Ap{q, b, x}, S.Par.ap{q, a, b, x, x, p, P.refl(bk, x), {==}, {==}})

# A step in the hole is a step of the whole,
def par.plug(-bk: S.Book, c: Ctx, +a: S.Tm, +b: S.Tm, p: S.Par<bk, a, b>) -> S.Par<bk, plug(c, a), plug(c, b)>:
  match c:
    case ApL{+q, +x}:
      S.Par.ap{q, a, b, x, x, p, P.refl(bk, x), {==}, {==}}
    case ApR{+q, +f}:
      S.Par.ap{q, f, f, a, b, P.refl(bk, f), p, {==}, {==}}
    case LetV{+q, +f}:
      S.Par.let{q, a, b, f, f, p, P.refl(bk, f), {==}, {==}}
    case TupL{+q, +y}:
      S.Par.tup{q, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case TupR{+q, +x}:
      S.Par.tup{q, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case RwtE{+m, +f}:
      S.Par.rwt{a, b, m, m, f, f, p, P.refl(bk, m), P.refl(bk, f), {==}, {==}}
    case MinL{+y}:
      S.Par.min{a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case MinR{+x}:
      S.Par.min{x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case Sp{+xs}:
      par.spine(bk, xs, a, b, p)

# and so is a path. (The path's first term comes after it, with an
# equation: see Joins.)
def pars.plug(-bk: S.Book, +c: Ctx, -a: S.Tm, -m: S.Tm, ps: S.Pars<bk, a, m>, +a2: S.Tm, +ea: {a2 == a : S.Tm}) -> S.Pars<bk, plug(c, a), plug(c, m)>:
  match ps:
    case S.Pars.refl{e}:
      S.Pars.refl{Equal.cong(S.Tm, S.Tm, z => plug(c, z), a, m, e)}
    case S.Pars.step{+n, p, rest}:
      S.Pars.step{plug(c, n),
        (%ea : S.Par<bk, plug(c, _), plug(c, n)>; par.plug(bk, c, a2, n, (%Equal.sym(S.Tm, a2, a, ea) : S.Par<bk, _, n>; p))),
        pars.plug(bk, c, n, m, rest, n, {==})}

# The walk
# --------

# A walk that needs more arguments stopped at a node: a term that takes
# one, which the term it started from computes to.
type Took<-bk: S.Book, -a: S.Tm> is Data:
  Took{u: S.Tm, ps: S.Pars<bk, a, u>, tk: {S.takes(u) == True{} : Bool}}

def took.pre(-bk: S.Book, -a: S.Tm, -b: S.Tm, ps: S.Pars<bk, a, b>, x: Took<bk, b>) -> Took<bk, a>:
  match x:
    case Took{u, qs, tk}:
      Took{u, K.pars.trans(bk, a, b, u, ps, qs), tk}

# What a walk's outcome says of the term a it started from: at a leaf, a
# computes to the leaf; where it needs more arguments, to a node; where
# it is stuck, nothing.
def WP(-bk: S.Book, -a: S.Tm, w: S.W) -> Type:
  match w:
    case S.Need{}:
      Took<bk, a>
    case S.Leaf{t}:
      S.Pars<bk, a, t>
    case S.Stuck{}:
      Unit

# a computes to b, and b's walk says so of b: then of a.
def wp.pre(-bk: S.Book, -a: S.Tm, -b: S.Tm, w: S.W, ps: S.Pars<bk, a, b>, x: WP(bk, b, w)) -> WP(bk, a, w):
  match w:
    case S.Need{}:
      took.pre(bk, a, b, ps, x)
    case S.Leaf{t}:
      K.pars.trans(bk, a, b, t, ps, x)
    case S.Stuck{}:
      Unit{}

def wp.if(-bk: S.Book, -a: S.Tm, ok: Bool, -w: S.W, x: WP(bk, a, w)) -> WP(bk, a, S.w.if(ok, w)):
  match ok:
    case True{}:
      x
    case False{}:
      Unit{}

# A node on a variable of the tree goes on into its function, or is a leaf.
def wp.leaf(-bk: S.Book, -a: S.Tm, c: Bool, -w: S.W, x: WP(bk, a, w)) -> WP(bk, a, S.w.pick(c, w, S.Leaf{a})):
  match c:
    case True{}:
      x
    case False{}:
      S.Pars.refl{{==}}

# The values a tree's lambdas bound are one substitution: the body under
# the value x and then vs is the lambda's body under vs, x put for its
# variable.
def env.inst(+f: S.Tm, +vs: List<&2, S.Tm>, +x: S.Tm) -> {S.inst(S.sub(f, S.sb.up(S.Sb{vs, 0n})), x) == S.sub(f, S.Sb{x <> vs, 0n}) : S.Tm}:
  %U.cc(f, 0n, S.sb.up(S.Sb{vs, 0n}), S.Sb{[x], 0n}) : {_ == S.sub(f, S.Sb{x <> vs, 0n}) : S.Tm}
  %I.cts.inst(vs, 0n, x) : {S.sub(f, S.Sb{x <> _, 0n}) == S.sub(f, S.Sb{x <> vs, 0n}) : S.Tm}
  {==}

# beta, in the head of a spine, to the body under the longer list
def beta.pars(-bk: S.Book, +q: S.Q, +p: S.Q, +f: S.Tm, +vs: List<&2, S.Tm>, +x: S.Tm, +r: List<&2, S.Arg>) -> S.Pars<bk, S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}), S.spine(r, S.sub(f, S.Sb{x <> vs, 0n}))>:
  %env.inst(f, vs, x) : S.Pars<bk, S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}), S.spine(r, _)>
  P.one(bk, S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}), S.spine(r, S.inst(S.sub(f, S.sb.up(S.Sb{vs, 0n})), x)),
    par.spine(bk, r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}, S.inst(S.sub(f, S.sb.up(S.Sb{vs, 0n})), x),
      S.Par.beta{q, p, S.sub(f, S.sb.up(S.Sb{vs, 0n})), S.sub(f, S.sb.up(S.Sb{vs, 0n})), x, x, P.refl(bk, S.sub(f, S.sb.up(S.Sb{vs, 0n}))), P.refl(bk, x), {==}, {==}}))

# split, in the head of a spine
def split.pars(-bk: S.Book, +q: S.Q, +r: S.Q, +h: S.Tm, +a: S.Tm, +b: S.Tm, +s: List<&2, S.Arg>) -> S.Pars<bk, S.spine(s, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}), S.spine(s, S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b})>:
  P.one(bk, S.spine(s, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}), S.spine(s, S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b}),
    par.spine(bk, s, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b},
      S.Par.split{q, r, h, h, a, a, b, b, P.refl(bk, h), P.refl(bk, a), P.refl(bk, b), {==}, {==}}))

# hit, where the labels are equal by is_eq,
def hit.pars(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, +h: S.Tm, +m: S.Tm, +s: List<&2, S.Arg>, +e: {Nat.is_eq(j, k) == True{} : Bool}) -> S.Pars<bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.spine(s, h)>:
  %Equal.sym(Nat, j, k, N.eq.yes(j, k, e)) : S.Pars<bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{_}}), S.spine(s, h)>
  P.one(bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}), S.spine(s, h),
    par.spine(bk, s, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, h, S.Par.hit{q, k, h, h, m, P.refl(bk, h), {==}, {==}}))

# and miss, where they are not.
def miss.pars(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, +h: S.Tm, +m: S.Tm, +s: List<&2, S.Arg>, +e: {Nat.is_eq(j, k) == False{} : Bool}) -> S.Pars<bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.spine(s, S.Ap{q, m, S.Lab{j}})>:
  P.one(bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.spine(s, S.Ap{q, m, S.Lab{j}}),
    par.spine(bk, s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, S.Ap{q, m, S.Lab{j}}, S.Par.miss{q, j, k, h, m, m, e, P.refl(bk, m), {==}, {==}}))

def wp.pick(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, +h: S.Tm, +m: S.Tm, +s: List<&2, S.Arg>, c: Bool, +ec: {Nat.is_eq(j, k) == c : Bool}, wa: S.W, wb: S.W, xa: WP(bk, S.spine(s, h), wa), xb: WP(bk, S.spine(s, S.Ap{q, m, S.Lab{j}}), wb)) -> WP(bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.w.pick(c, wa, wb)):
  match c:
    case True{}:
      wp.pre(bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.spine(s, h), wa, hit.pars(bk, q, j, k, h, m, s, ec), xa)
    case False{}:
      wp.pre(bk, S.spine(s, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}), S.spine(s, S.Ap{q, m, S.Lab{j}}), wb, miss.pars(bk, q, j, k, h, m, s, ec), xb)

# The walk of t on xs under vs says: t under vs, on xs, computes to its
# leaf. By induction on the tree.
def wp(-bk: S.Book, +t: S.Tm, +vs: List<&2, S.Tm>, +xs: List<&2, S.Arg>) -> WP(bk, S.spine(xs, S.sub(t, S.Sb{vs, 0n})), S.walk(t, vs, xs)):
  match t xs:
    case S.Lam{p, f} Nil{}:
      Took{S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, S.Pars.refl{{==}}, {==}}
    case S.Lam{p, f} Con{S.Arg{q, x}, r}:
      wp.if(bk, S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}),
        Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> vs, r),
        wp.pre(bk, S.spine(r, S.Ap{q, S.Lam{p, S.sub(f, S.sb.up(S.Sb{vs, 0n}))}, x}), S.spine(r, S.sub(f, S.Sb{x <> vs, 0n})), S.walk(f, x <> vs, r),
          beta.pars(bk, q, p, f, vs, x, r), wp(bk, f, x <> vs, r)))
    case S.Prj{h} Nil{}:
      Took{S.Prj{S.sub(h, S.Sb{vs, 0n})}, S.Pars.refl{{==}}, {==}}
    case S.Prj{h} Con{S.Arg{q, S.Tup{r, a, b}}, s}:
      wp.if(bk, S.spine(s, S.Ap{q, S.Prj{S.sub(h, S.Sb{vs, 0n})}, S.Tup{r, a, b}}), S.q.live(q), S.walk(h, vs, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s),
        wp.pre(bk, S.spine(s, S.Ap{q, S.Prj{S.sub(h, S.Sb{vs, 0n})}, S.Tup{r, a, b}}), S.spine(s, S.Ap{q, S.Ap{S.q.fld(r, q), S.sub(h, S.Sb{vs, 0n}), a}, b}), S.walk(h, vs, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s),
          split.pars(bk, q, r, S.sub(h, S.Sb{vs, 0n}), a, b, s), wp(bk, h, vs, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s)))
    case S.Prj{h} Con{S.Arg{q, S.Var{i}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Ref{r}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Ann{y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Typ{y}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Min{y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.All{l, y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Lam{l, y}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Prj{y}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Enu{ks}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Lab{l}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Efq{}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Rfl{}}, s}:
      Unit{}
    case S.Prj{h} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      Unit{}
    case S.Mat{k, h, m} Nil{}:
      Took{S.Mat{k, S.sub(h, S.Sb{vs, 0n}), S.sub(m, S.Sb{vs, 0n})}, S.Pars.refl{{==}}, {==}}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lab{j}}, s}:
      wp.if(bk, S.spine(s, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{vs, 0n}), S.sub(m, S.Sb{vs, 0n})}, S.Lab{j}}), S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(h, vs, s), S.walk(m, vs, S.Arg{q, S.Lab{j}} <> s)),
        wp.pick(bk, q, j, k, S.sub(h, S.Sb{vs, 0n}), S.sub(m, S.Sb{vs, 0n}), s, Nat.is_eq(j, k), {==}, S.walk(h, vs, s), S.walk(m, vs, S.Arg{q, S.Lab{j}} <> s),
          wp(bk, h, vs, s), wp(bk, m, vs, S.Arg{q, S.Lab{j}} <> s)))
    case S.Mat{k, h, m} Con{S.Arg{q, S.Var{i}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ref{r}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ann{y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Let{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Typ{y}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Min{y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.All{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lam{l, y}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Ap{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Sig{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Tup{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Prj{y}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Enu{ks}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Mat{l, y, z}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Efq{}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Eql{y, z, o}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rfl{}}, s}:
      Unit{}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Rwt{y, z, o}}, s}:
      Unit{}
    case S.Efq{} Nil{}:
      Took{S.Efq{}, S.Pars.refl{{==}}, {==}}
    case S.Efq{} Con{y, s}:
      Unit{}
    case S.Ap{q, f, S.Var{v}} s:
      wp.leaf(bk, S.spine(s, S.Ap{q, S.sub(f, S.Sb{vs, 0n}), S.sb.at(vs, v, 0n)}), S.takes(S.head(f)), S.walk(f, vs, S.Arg{q, S.sb.at(vs, v, 0n)} <> s), wp(bk, f, vs, S.Arg{q, S.sb.at(vs, v, 0n)} <> s))
    case S.Ap{q, f, S.Ref{r}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Ann{y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Let{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Typ{y}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Min{y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.All{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Lam{l, y}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Ap{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Sig{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Tup{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Prj{y}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Enu{ks}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Lab{l}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Mat{l, y, z}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Efq{}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Eql{y, z, o}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Rfl{}} s:
      S.Pars.refl{{==}}
    case S.Ap{q, f, S.Rwt{y, z, o}} s:
      S.Pars.refl{{==}}
    case S.Var{i} s:
      S.Pars.refl{{==}}
    case S.Ref{r} s:
      S.Pars.refl{{==}}
    case S.Ann{y, z} s:
      S.Pars.refl{{==}}
    case S.Let{l, y, z} s:
      S.Pars.refl{{==}}
    case S.Typ{y} s:
      S.Pars.refl{{==}}
    case S.Min{y, z} s:
      S.Pars.refl{{==}}
    case S.All{l, y, z} s:
      S.Pars.refl{{==}}
    case S.Sig{l, y, z} s:
      S.Pars.refl{{==}}
    case S.Tup{l, y, z} s:
      S.Pars.refl{{==}}
    case S.Enu{ks} s:
      S.Pars.refl{{==}}
    case S.Lab{l} s:
      S.Pars.refl{{==}}
    case S.Eql{y, z, o} s:
      S.Pars.refl{{==}}
    case S.Rfl{} s:
      S.Pars.refl{{==}}
    case S.Rwt{y, z, o} s:
      S.Pars.refl{{==}}

# The call
# --------

def NoDef(m: Maybe<&2, S.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def und(m: Maybe<&2, S.Def>) -> S.Def:
  match m:
    case None{}:
      S.Def{S.Efq{}, S.Efq{}}
    case Some{x}:
      x

def dbo(d: S.Def) -> S.Tm:
  match d:
    case S.Def{a, v}:
      v

def def.nil(-ds: List<&2, S.Def>, -x: S.Def, -j: Nat, e: {ds == [] : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, j) == Some{x} : Maybe<&2, S.Def>}) -> {None{} == Some{x} : Maybe<&2, S.Def>}:
  %e : {List.get(&2, S.Def, _, j) == Some{x} : Maybe<&2, S.Def>}
  at

def def.hd(-ds: List<&2, S.Def>, -x0: S.Def, -r: List<&2, S.Def>, -x: S.Def, e: {ds == x0 <> r : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, 0n) == Some{x} : Maybe<&2, S.Def>}) -> {x0 == x : S.Def}:
  Equal.cong(Maybe<&2, S.Def>, S.Def, z => und(z), Some{x0}, Some{x}, (%e : {List.get(&2, S.Def, _, 0n) == Some{x} : Maybe<&2, S.Def>}; at))

def def.tl(-ds: List<&2, S.Def>, -x0: S.Def, -r: List<&2, S.Def>, -x: S.Def, -j: Nat, e: {ds == x0 <> r : List<&2, S.Def>}, at: {List.get(&2, S.Def, ds, 1n+j) == Some{x} : Maybe<&2, S.Def>}) -> {List.get(&2, S.Def, r, j) == Some{x} : Maybe<&2, S.Def>}:
  %e : {List.get(&2, S.Def, _, 1n+j) == Some{x} : Maybe<&2, S.Def>}
  at

# A def of a well typed book has a closed body.
def closed.at(-bk: S.Book, -ds: List<&2, S.Def>, w: S.Defs<bk, ds>, k: Nat, -a: S.Tm, -v: S.Tm, at: {List.get(&2, S.Def, ds, k) == Some{S.Def{a, v}} : Maybe<&2, S.Def>}) -> {S.shift(v, 0n, 1n) == v : S.Tm}:
  match w k:
    case S.Defs.nil{e} j:
      Empty.absurd({S.shift(v, 0n, 1n) == v : S.Tm}, (%def.nil(ds, S.Def{a, v}, j, e, at) : NoDef(_); Unit{}))
    case S.Defs.con{a1, v1, r, dT, dv, closed, rest, e} 0n:
      %Equal.cong(S.Def, S.Tm, z => dbo(z), S.Def{a1, v1}, S.Def{a, v}, def.hd(ds, S.Def{a1, v1}, r, S.Def{a, v}, e, at)) : {S.shift(_, 0n, 1n) == _ : S.Tm}
      closed
    case S.Defs.con{a1, v1, r, dT, dv, closed, rest, e} 1n+j:
      closed.at(bk, r, rest, j, a, v, def.tl(ds, S.Def{a1, v1}, r, S.Def{a, v}, j, e, at))

# A term is its head on its arguments.
def head.spine(+t: S.Tm, +xs: List<&2, S.Arg>) -> {S.spine(S.args(t, xs), S.head(t)) == S.spine(xs, t) : S.Tm}:
  match t:
    case S.Ap{q, f, x}:
      head.spine(f, S.Arg{q, x} <> xs)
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

# A def's name on arguments computes to its body on them: delta, in the
# head; and the body is itself under the empty list of values.
def delta.pars(+bk: S.Book, +w: S.WellTyped(bk), -t: S.Tm, +k: Nat, +a: S.Tm, +v: S.Tm, +xs: List<&2, S.Arg>, +at: {List.get(&2, S.Def, bk, k) == Some{S.Def{a, v}} : Maybe<&2, S.Def>}, +e: {S.spine(xs, S.Ref{k}) == t : S.Tm}) -> S.Pars<bk, t, S.spine(xs, S.sub(v, S.Sb{[], 0n}))>:
  %e : S.Pars<bk, _, S.spine(xs, S.sub(v, S.Sb{[], 0n}))>
  %Equal.sym(S.Tm, S.sub(v, S.Sb{[], 0n}), v, B.sid(v, 0n)) : S.Pars<bk, S.spine(xs, S.Ref{k}), S.spine(xs, _)>
  P.one(bk, S.spine(xs, S.Ref{k}), S.spine(xs, v),
    par.spine(bk, xs, S.Ref{k}, v, S.Par.delta{k, a, v, at, closed.at(bk, bk, w, k, a, v, at), {==}, {==}}))

def call.go(+bk: S.Book, +w: S.WellTyped(bk), -t: S.Tm, +k: Nat, +xs: List<&2, S.Arg>, d: Maybe<&2, S.Def>, +ed: {List.get(&2, S.Def, bk, k) == d : Maybe<&2, S.Def>}, +e: {S.spine(xs, S.Ref{k}) == t : S.Tm}) -> WP(bk, t, S.call.go(d, xs)):
  match d:
    case None{}:
      Unit{}
    case Some{S.Def{+a, +v}}:
      wp.pre(bk, t, S.spine(xs, S.sub(v, S.Sb{[], 0n})), S.walk(v, [], xs), delta.pars(bk, w, t, k, a, v, xs, ed, e), wp(bk, v, [], xs))

def call.at(+bk: S.Book, +w: S.WellTyped(bk), -t: S.Tm, +h: S.Tm, +xs: List<&2, S.Arg>, +e: {S.spine(xs, h) == t : S.Tm}) -> WP(bk, t, S.call.at(h, bk, xs)):
  match h:
    case S.Ref{k}:
      call.go(bk, w, t, k, xs, List.get(&2, S.Def, bk, k), {==}, e)
    case S.Var{i}:
      Unit{}
    case S.Ann{y, z}:
      Unit{}
    case S.Let{l, y, z}:
      Unit{}
    case S.Typ{y}:
      Unit{}
    case S.Min{y, z}:
      Unit{}
    case S.All{l, y, z}:
      Unit{}
    case S.Lam{l, y}:
      Unit{}
    case S.Ap{l, y, z}:
      Unit{}
    case S.Sig{l, y, z}:
      Unit{}
    case S.Tup{l, y, z}:
      Unit{}
    case S.Prj{y}:
      Unit{}
    case S.Enu{ks}:
      Unit{}
    case S.Lab{l}:
      Unit{}
    case S.Mat{l, y, z}:
      Unit{}
    case S.Efq{}:
      Unit{}
    case S.Eql{y, z, o}:
      Unit{}
    case S.Rfl{}:
      Unit{}
    case S.Rwt{y, z, o}:
      Unit{}

# A call that leaves its def's tree computes to the leaf.
def call(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm) -> WP(bk, t, S.call(bk, t)):
  call.at(bk, w, t, S.head(t), S.args(t, []), head.spine(t, []))
