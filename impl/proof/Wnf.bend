import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ./Subs.bend as B
import ./Par.bend as P
import ./Conv.bend as K
import ./Walk.bend as W
import ./KEq.bend as E

# The kernel's machine (Kernel.bend: ev) goes by the calculus's steps
# (upstream's wnf_pars): what an operation answers is a term the term it
# started from computes to. So a weak head normal form converts with its
# term (wnf.ok), in a book whose bodies are closed.

# What an answer says of the term a it is an answer for: a computes to
# the answer's term; or to the tree a step goes on with, under its
# values, on its arguments; or nothing.
def Good(-bk: S.Book, -a: S.Tm, r: Kn.ER) -> Type:
  match r:
    case Kn.ET{t}:
      S.Pars<bk, a, t>
    case Kn.ES{u, e, ys}:
      S.Pars<bk, a, S.spine(ys, S.sub(u, S.Sb{e, 0n}))>
    case Kn.EN{}:
      Unit

# a computes to b, and the answer says so of b: then of a.
def good.pre(-bk: S.Book, -a: S.Tm, -b: S.Tm, r: Kn.ER, ps: S.Pars<bk, a, b>, x: Good(bk, b, r)) -> Good(bk, a, r):
  match r:
    case Kn.ET{t}:
      K.pars.trans(bk, a, b, t, ps, x)
    case Kn.ES{u, e, ys}:
      K.pars.trans(bk, a, b, S.spine(ys, S.sub(u, S.Sb{e, 0n})), ps, x)
    case Kn.EN{}:
      Unit{}

# The term an operation is about
# ------------------------------

# after a firing: where it stepped, the tree it goes on with; else d
def fi.src(r: Kn.ER, d: S.Tm) -> S.Tm:
  match r:
    case Kn.ET{t}:
      d
    case Kn.ES{u, e, ys}:
      S.spine(ys, S.sub(u, S.Sb{e, 0n}))
    case Kn.EN{}:
      d

# after a def's walk: its leaf; else the call
def rf.src(r: Kn.ER, k: Nat, xs: List<&2, S.Arg>) -> S.Tm:
  match r:
    case Kn.ET{t}:
      t
    case Kn.ES{u, e, ys}:
      S.spine(xs, S.Ref{k})
    case Kn.EN{}:
      S.spine(xs, S.Ref{k})

# a def's walk: its body on the arguments; or the call, where there is
# no def
def rd.src(d: Maybe<&2, S.Def>, k: Nat, xs: List<&2, S.Arg>) -> S.Tm:
  match d:
    case Some{S.Def{A, v}}:
      S.spine(xs, S.sub(v, S.Sb{[], 0n}))
    case None{}:
      S.spine(xs, S.Ref{k})

def src(op: Kn.EO) -> S.Tm:
  match op:
    case Kn.W{t, xs}:
      S.spine(xs, t)
    case Kn.WRw{r, e, P0, b, xs}:
      S.spine(xs, S.Rwt{Kn.tm(r, e), P0, b})
    case Kn.WRf{r, k, xs}:
      rf.src(r, k, xs)
    case Kn.WFi{r, t, xs}:
      fi.src(r, S.spine(xs, t))
    case Kn.RD{k, d, xs}:
      rd.src(d, k, xs)
    case Kn.R{t, e, xs}:
      S.spine(xs, S.sub(t, S.Sb{e, 0n}))
    case Kn.RAp{c, q, a, v, e, xs}:
      S.spine(xs, S.sub(S.Ap{q, a, S.Var{v}}, S.Sb{e, 0n}))
    case Kn.RFi{r, tk, t, e, xs}:
      fi.src(r, S.spine(xs, S.sub(t, S.Sb{e, 0n})))
    case Kn.F{t, e, xs}:
      S.spine(xs, S.sub(t, S.Sb{e, 0n}))

# The steps
# ---------

# an answer's term, or the term itself, is what the term computes to
def tm.pars(-bk: S.Book, -a: S.Tm, r: Kn.ER, x: Good(bk, a, r)) -> S.Pars<bk, a, Kn.tm(r, a)>:
  match r:
    case Kn.ET{t}:
      x
    case Kn.ES{u, e, ys}:
      S.Pars.refl{{==}}
    case Kn.EN{}:
      S.Pars.refl{{==}}

def unann.pars(-bk: S.Book, +x: S.Tm, +A: S.Tm, +xs: List<&2, S.Arg>) -> S.Pars<bk, S.spine(xs, S.Ann{x, A}), S.spine(xs, x)>:
  P.one(bk, S.spine(xs, S.Ann{x, A}), S.spine(xs, x), W.par.spine(bk, xs, S.Ann{x, A}, x, S.Par.unann{x, x, A, P.refl(bk, x), {==}, {==}}))

def unlet.pars(-bk: S.Book, +q: S.Q, +v: S.Tm, +b: S.Tm, +xs: List<&2, S.Arg>) -> S.Pars<bk, S.spine(xs, S.Let{q, v, b}), S.spine(xs, S.inst(b, v))>:
  P.one(bk, S.spine(xs, S.Let{q, v, b}), S.spine(xs, S.inst(b, v)), W.par.spine(bk, xs, S.Let{q, v, b}, S.inst(b, v), S.Par.unlet{q, v, v, b, b, P.refl(bk, v), P.refl(bk, b), {==}, {==}}))

def cast.pars(-bk: S.Book, +P0: S.Tm, +b: S.Tm, +xs: List<&2, S.Arg>) -> S.Pars<bk, S.spine(xs, S.Rwt{S.Rfl{}, P0, b}), S.spine(xs, b)>:
  P.one(bk, S.spine(xs, S.Rwt{S.Rfl{}, P0, b}), S.spine(xs, b), W.par.spine(bk, xs, S.Rwt{S.Rfl{}, P0, b}, b, S.Par.cast{P0, b, b, P.refl(bk, b), {==}, {==}}))

# a rewrite's proof computes inside it
def rw.pars(-bk: S.Book, +r: Kn.ER, +e: S.Tm, +P0: S.Tm, +b: S.Tm, +xs: List<&2, S.Arg>, x: Good(bk, e, r)) -> S.Pars<bk, S.spine(xs, S.Rwt{e, P0, b}), S.spine(xs, S.Rwt{Kn.tm(r, e), P0, b})>:
  W.pars.plug(bk, W.Sp{xs}, S.Rwt{e, P0, b}, S.Rwt{Kn.tm(r, e), P0, b},
    W.pars.plug(bk, W.RwtE{P0, b}, e, Kn.tm(r, e), tm.pars(bk, e, r, x), e, {==}), S.Rwt{e, P0, b}, {==})

# a meet's two sides compute, and then it does
def min.pars(-bk: S.Book, +a: S.Tm, +b: S.Tm, +ra: Kn.ER, +rb: Kn.ER, +xs: List<&2, S.Arg>, xa: Good(bk, a, ra), xb: Good(bk, b, rb)) -> S.Pars<bk, S.spine(xs, S.Min{a, b}), S.spine(xs, S.qmin(Kn.tm(ra, a), Kn.tm(rb, b)))>:
  W.pars.plug(bk, W.Sp{xs}, S.Min{a, b}, S.qmin(Kn.tm(ra, a), Kn.tm(rb, b)),
    K.pars.trans(bk, S.Min{a, b}, S.Min{Kn.tm(ra, a), b}, S.qmin(Kn.tm(ra, a), Kn.tm(rb, b)),
      W.pars.plug(bk, W.MinL{b}, a, Kn.tm(ra, a), tm.pars(bk, a, ra, xa), a, {==}),
      K.pars.trans(bk, S.Min{Kn.tm(ra, a), b}, S.Min{Kn.tm(ra, a), Kn.tm(rb, b)}, S.qmin(Kn.tm(ra, a), Kn.tm(rb, b)),
        W.pars.plug(bk, W.MinR{Kn.tm(ra, a)}, b, Kn.tm(rb, b), tm.pars(bk, b, rb, xb), b, {==}),
        P.one(bk, S.Min{Kn.tm(ra, a), Kn.tm(rb, b)}, S.qmin(Kn.tm(ra, a), Kn.tm(rb, b)),
          S.Par.meet{Kn.tm(ra, a), Kn.tm(ra, a), Kn.tm(rb, b), Kn.tm(rb, b), P.refl(bk, Kn.tm(ra, a)), P.refl(bk, Kn.tm(rb, b)), {==}, {==}}))),
    S.Min{a, b}, {==})

# A def's name on arguments computes to its body on them (delta, in the
# head), in a book whose bodies are closed; the body is itself under the
# empty list of values.
def delta.pars(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +k: Nat, +A: S.Tm, +v: S.Tm, +xs: List<&2, S.Arg>, +at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> S.Pars<bk, S.spine(xs, S.Ref{k}), S.spine(xs, S.sub(v, S.Sb{[], 0n}))>:
  %Equal.sym(S.Tm, S.sub(v, S.Sb{[], 0n}), v, B.sid(v, 0n)) : S.Pars<bk, S.spine(xs, S.Ref{k}), S.spine(xs, _)>
  P.one(bk, S.spine(xs, S.Ref{k}), S.spine(xs, v),
    W.par.spine(bk, xs, S.Ref{k}, v, S.Par.delta{k, A, v, at, E.cl.at(bk, k, A, v, hc, at), {==}, {==}}))

# the call computes to what its def's walk starts from
def rd.pars(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +k: Nat, +xs: List<&2, S.Arg>, d: Maybe<&2, S.Def>, +ed: {List.get(&2, S.Def, bk, k) == d : Maybe<&2, S.Def>}) -> S.Pars<bk, S.spine(xs, S.Ref{k}), rd.src(d, k, xs)>:
  match d:
    case Some{S.Def{+A, +v}}:
      delta.pars(bk, hc, k, A, v, xs, ed)
    case None{}:
      S.Pars.refl{{==}}

# and so to what goes on after the walk
def rf.pars(+bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +k: Nat, +xs: List<&2, S.Arg>, +d: Maybe<&2, S.Def>, +ed: {List.get(&2, S.Def, bk, k) == d : Maybe<&2, S.Def>}, r: Kn.ER, x: Good(bk, rd.src(d, k, xs), r)) -> S.Pars<bk, S.spine(xs, S.Ref{k}), rf.src(r, k, xs)>:
  match r:
    case Kn.ET{t}:
      K.pars.trans(bk, S.spine(xs, S.Ref{k}), rd.src(d, k, xs), t, rd.pars(bk, hc, k, xs, d, ed), x)
    case Kn.ES{u, e, ys}:
      S.Pars.refl{{==}}
    case Kn.EN{}:
      S.Pars.refl{{==}}

# a term computes to what goes on after its firing
def fi.pars(-bk: S.Book, -a: S.Tm, r: Kn.ER, x: Good(bk, a, r)) -> S.Pars<bk, a, fi.src(r, a)>:
  match r:
    case Kn.ET{t}:
      S.Pars.refl{{==}}
    case Kn.ES{u, e, ys}:
      x
    case Kn.EN{}:
      S.Pars.refl{{==}}

# the same, of a term under no values
def fi0.pars(-bk: S.Book, +t: S.Tm, +xs: List<&2, S.Arg>, r: Kn.ER, x: Good(bk, S.spine(xs, S.sub(t, S.Sb{[], 0n})), r)) -> S.Pars<bk, S.spine(xs, t), fi.src(r, S.spine(xs, t))>:
  %B.sid(t, 0n) : S.Pars<bk, S.spine(xs, _), fi.src(r, S.spine(xs, _))>
  fi.pars(bk, S.spine(xs, S.sub(t, S.Sb{[], 0n})), r, x)

def leaf.ok(-bk: S.Book, tk: Bool, +t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>) -> Good(bk, S.spine(xs, S.sub(t, S.Sb{e, 0n})), Kn.r.leaf(tk, t, e, xs)):
  match tk:
    case True{}:
      Unit{}
    case False{}:
      S.Pars.refl{{==}}

# A pair match on a term that computes to a pair splits it.
def prj.ok(-bk: S.Book, r: Kn.ER, +x: S.Tm, +h: S.Tm, +e: List<&2, S.Tm>, +q: S.Q, +xs: List<&2, S.Arg>, gx: Good(bk, x, r)) -> Good(bk, S.spine(xs, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, x}), Kn.f.prj(r, h, e, q, xs)):
  match r:
    case Kn.ET{S.Tup{p, a, b}}:
      K.pars.trans(bk, S.spine(xs, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, x}), S.spine(xs, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Tup{p, a, b}}), S.spine(xs, S.Ap{q, S.Ap{S.q.fld(p, q), S.sub(h, S.Sb{e, 0n}), a}, b}),
        W.pars.plug(bk, W.Sp{xs}, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, x}, S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, S.Tup{p, a, b}},
          W.pars.plug(bk, W.ApR{q, S.Prj{S.sub(h, S.Sb{e, 0n})}}, x, S.Tup{p, a, b}, gx, x, {==}), S.Ap{q, S.Prj{S.sub(h, S.Sb{e, 0n})}, x}, {==}),
        W.split.pars(bk, q, p, S.sub(h, S.Sb{e, 0n}), a, b, xs))
    case Kn.ET{S.Var{i}}:
      Unit{}
    case Kn.ET{S.Ref{r}}:
      Unit{}
    case Kn.ET{S.Ann{y, z}}:
      Unit{}
    case Kn.ET{S.Let{l, y, z}}:
      Unit{}
    case Kn.ET{S.Typ{y}}:
      Unit{}
    case Kn.ET{S.Min{y, z}}:
      Unit{}
    case Kn.ET{S.All{l, y, z}}:
      Unit{}
    case Kn.ET{S.Lam{l, y}}:
      Unit{}
    case Kn.ET{S.Ap{l, y, z}}:
      Unit{}
    case Kn.ET{S.Sig{l, y, z}}:
      Unit{}
    case Kn.ET{S.Prj{y}}:
      Unit{}
    case Kn.ET{S.Enu{ks}}:
      Unit{}
    case Kn.ET{S.Lab{l}}:
      Unit{}
    case Kn.ET{S.Mat{l, y, z}}:
      Unit{}
    case Kn.ET{S.Efq{}}:
      Unit{}
    case Kn.ET{S.Eql{y, z, o}}:
      Unit{}
    case Kn.ET{S.Rfl{}}:
      Unit{}
    case Kn.ET{S.Rwt{y, z, o}}:
      Unit{}
    case Kn.ES{u, e2, ys}:
      Unit{}
    case Kn.EN{}:
      Unit{}

def pick.ok(-bk: S.Book, c: Bool, +j: Nat, +k: Nat, +h: S.Tm, +m: S.Tm, +e: List<&2, S.Tm>, +q: S.Q, +xs: List<&2, S.Arg>, +ec: {Nat.is_eq(j, k) == c : Bool}) -> Good(bk, S.spine(xs, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}}), Kn.f.pick(c, j, h, m, e, q, xs)):
  match c:
    case True{}:
      W.hit.pars(bk, q, j, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), xs, ec)
    case False{}:
      W.miss.pars(bk, q, j, k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n}), xs, ec)

# A label match on a term that computes to a label hits or misses.
def mat.ok(-bk: S.Book, r: Kn.ER, +x: S.Tm, +k: Nat, +h: S.Tm, +m: S.Tm, +e: List<&2, S.Tm>, +q: S.Q, +xs: List<&2, S.Arg>, gx: Good(bk, x, r)) -> Good(bk, S.spine(xs, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, x}), Kn.f.mat(r, k, h, m, e, q, xs)):
  match r:
    case Kn.ET{S.Lab{j}}:
      good.pre(bk, S.spine(xs, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, x}), S.spine(xs, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}}), Kn.f.pick(Nat.is_eq(j, k), j, h, m, e, q, xs),
        W.pars.plug(bk, W.Sp{xs}, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, x}, S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, S.Lab{j}},
          W.pars.plug(bk, W.ApR{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}}, x, S.Lab{j}, gx, x, {==}), S.Ap{q, S.Mat{k, S.sub(h, S.Sb{e, 0n}), S.sub(m, S.Sb{e, 0n})}, x}, {==}),
        pick.ok(bk, Nat.is_eq(j, k), j, k, h, m, e, q, xs, {==}))
    case Kn.ET{S.Var{i}}:
      Unit{}
    case Kn.ET{S.Ref{r}}:
      Unit{}
    case Kn.ET{S.Ann{y, z}}:
      Unit{}
    case Kn.ET{S.Let{l, y, z}}:
      Unit{}
    case Kn.ET{S.Typ{y}}:
      Unit{}
    case Kn.ET{S.Min{y, z}}:
      Unit{}
    case Kn.ET{S.All{l, y, z}}:
      Unit{}
    case Kn.ET{S.Lam{l, y}}:
      Unit{}
    case Kn.ET{S.Ap{l, y, z}}:
      Unit{}
    case Kn.ET{S.Sig{l, y, z}}:
      Unit{}
    case Kn.ET{S.Tup{l, y, z}}:
      Unit{}
    case Kn.ET{S.Prj{y}}:
      Unit{}
    case Kn.ET{S.Enu{ks}}:
      Unit{}
    case Kn.ET{S.Mat{l, y, z}}:
      Unit{}
    case Kn.ET{S.Efq{}}:
      Unit{}
    case Kn.ET{S.Eql{y, z, o}}:
      Unit{}
    case Kn.ET{S.Rfl{}}:
      Unit{}
    case Kn.ET{S.Rwt{y, z, o}}:
      Unit{}
    case Kn.ES{u, e2, ys}:
      Unit{}
    case Kn.EN{}:
      Unit{}

# The machine
# -----------

# What an operation answers, the term it is about computes to: by
# induction on the steps it may take.
def ev.ok(+f: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +op: Kn.EO) -> Good(bk, src(op), Kn.ev(f, bk, op)):
  match f op:
    case 0n o:
      Unit{}
    case 1n+g Kn.W{S.Ann{x, A}, xs}:
      good.pre(bk, S.spine(xs, S.Ann{x, A}), S.spine(xs, x), Kn.ev(g, bk, Kn.W{x, xs}), unann.pars(bk, x, A, xs), ev.ok(g, bk, hc, Kn.W{x, xs}))
    case 1n+g Kn.W{S.Let{q, v, b}, xs}:
      good.pre(bk, S.spine(xs, S.Let{q, v, b}), S.spine(xs, S.inst(b, v)), Kn.ev(g, bk, Kn.W{S.inst(b, v), xs}), unlet.pars(bk, q, v, b, xs), ev.ok(g, bk, hc, Kn.W{S.inst(b, v), xs}))
    case 1n+g Kn.W{S.Ap{q, a, x}, xs}:
      ev.ok(g, bk, hc, Kn.W{a, S.Arg{q, x} <> xs})
    case 1n+g Kn.W{S.Rwt{e, P0, b}, xs}:
      good.pre(bk, S.spine(xs, S.Rwt{e, P0, b}), S.spine(xs, S.Rwt{Kn.tm(Kn.ev(g, bk, Kn.W{e, []}), e), P0, b}), Kn.ev(g, bk, Kn.WRw{Kn.ev(g, bk, Kn.W{e, []}), e, P0, b, xs}),
        rw.pars(bk, Kn.ev(g, bk, Kn.W{e, []}), e, P0, b, xs, ev.ok(g, bk, hc, Kn.W{e, []})),
        ev.ok(g, bk, hc, Kn.WRw{Kn.ev(g, bk, Kn.W{e, []}), e, P0, b, xs}))
    case 1n+g Kn.W{S.Min{a, b}, xs}:
      min.pars(bk, a, b, Kn.ev(g, bk, Kn.W{a, []}), Kn.ev(g, bk, Kn.W{b, []}), xs, ev.ok(g, bk, hc, Kn.W{a, []}), ev.ok(g, bk, hc, Kn.W{b, []}))
    case 1n+g Kn.W{S.Ref{k}, xs}:
      good.pre(bk, S.spine(xs, S.Ref{k}), rf.src(Kn.ev(g, bk, Kn.RD{k, List.get(&2, S.Def, bk, k), xs}), k, xs), Kn.ev(g, bk, Kn.WRf{Kn.ev(g, bk, Kn.RD{k, List.get(&2, S.Def, bk, k), xs}), k, xs}),
        rf.pars(bk, hc, k, xs, List.get(&2, S.Def, bk, k), {==}, Kn.ev(g, bk, Kn.RD{k, List.get(&2, S.Def, bk, k), xs}), ev.ok(g, bk, hc, Kn.RD{k, List.get(&2, S.Def, bk, k), xs})),
        ev.ok(g, bk, hc, Kn.WRf{Kn.ev(g, bk, Kn.RD{k, List.get(&2, S.Def, bk, k), xs}), k, xs}))
    case 1n+g Kn.W{S.Lam{p, b}, xs}:
      good.pre(bk, S.spine(xs, S.Lam{p, b}), fi.src(Kn.ev(g, bk, Kn.F{S.Lam{p, b}, [], xs}), S.spine(xs, S.Lam{p, b})), Kn.ev(g, bk, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Lam{p, b}, [], xs}), S.Lam{p, b}, xs}),
        fi0.pars(bk, S.Lam{p, b}, xs, Kn.ev(g, bk, Kn.F{S.Lam{p, b}, [], xs}), ev.ok(g, bk, hc, Kn.F{S.Lam{p, b}, [], xs})),
        ev.ok(g, bk, hc, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Lam{p, b}, [], xs}), S.Lam{p, b}, xs}))
    case 1n+g Kn.W{S.Prj{h}, xs}:
      good.pre(bk, S.spine(xs, S.Prj{h}), fi.src(Kn.ev(g, bk, Kn.F{S.Prj{h}, [], xs}), S.spine(xs, S.Prj{h})), Kn.ev(g, bk, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Prj{h}, [], xs}), S.Prj{h}, xs}),
        fi0.pars(bk, S.Prj{h}, xs, Kn.ev(g, bk, Kn.F{S.Prj{h}, [], xs}), ev.ok(g, bk, hc, Kn.F{S.Prj{h}, [], xs})),
        ev.ok(g, bk, hc, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Prj{h}, [], xs}), S.Prj{h}, xs}))
    case 1n+g Kn.W{S.Mat{k, h, m}, xs}:
      good.pre(bk, S.spine(xs, S.Mat{k, h, m}), fi.src(Kn.ev(g, bk, Kn.F{S.Mat{k, h, m}, [], xs}), S.spine(xs, S.Mat{k, h, m})), Kn.ev(g, bk, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Mat{k, h, m}, [], xs}), S.Mat{k, h, m}, xs}),
        fi0.pars(bk, S.Mat{k, h, m}, xs, Kn.ev(g, bk, Kn.F{S.Mat{k, h, m}, [], xs}), ev.ok(g, bk, hc, Kn.F{S.Mat{k, h, m}, [], xs})),
        ev.ok(g, bk, hc, Kn.WFi{Kn.ev(g, bk, Kn.F{S.Mat{k, h, m}, [], xs}), S.Mat{k, h, m}, xs}))
    case 1n+g Kn.W{S.Var{i}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Typ{y}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.All{l, y, z}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Sig{l, y, z}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Tup{l, y, z}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Enu{ks}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Lab{l}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Efq{}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Eql{y, z, o}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.W{S.Rfl{}, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Rfl{}}, e, P0, b, xs}:
      good.pre(bk, S.spine(xs, S.Rwt{S.Rfl{}, P0, b}), S.spine(xs, b), Kn.ev(g, bk, Kn.W{b, xs}), cast.pars(bk, P0, b, xs), ev.ok(g, bk, hc, Kn.W{b, xs}))
    case 1n+g Kn.WRw{Kn.ET{S.Var{i}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Ref{r}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Ann{y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Let{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Typ{y}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Min{y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.All{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Lam{l, y}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Ap{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Sig{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Tup{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Prj{y}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Enu{ks}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Lab{l}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Mat{l, y, z}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Efq{}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Eql{y, z, o}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ET{S.Rwt{y, z, o}}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.ES{u, e2, ys}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRw{Kn.EN{}, e, P0, b, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRf{Kn.ET{t}, k, xs}:
      ev.ok(g, bk, hc, Kn.W{t, []})
    case 1n+g Kn.WRf{Kn.ES{u, e2, ys}, k, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WRf{Kn.EN{}, k, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WFi{Kn.ES{u, e, ys}, t, xs}:
      ev.ok(g, bk, hc, Kn.W{S.sub(u, S.Sb{e, 0n}), ys})
    case 1n+g Kn.WFi{Kn.ET{u}, t, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.WFi{Kn.EN{}, t, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.RD{k, Some{S.Def{A, v}}, xs}:
      ev.ok(g, bk, hc, Kn.R{v, [], xs})
    case 1n+g Kn.RD{k, None{}, xs}:
      Unit{}
    case 1n+g Kn.R{S.Ap{q, a, S.Var{v}}, e, xs}:
      ev.ok(g, bk, hc, Kn.RAp{S.takes(S.head(a)), q, a, v, e, xs})
    case 1n+g Kn.R{S.Ap{q, a, S.Ref{r}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ref{r}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ref{r}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Ref{r}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ref{r}}, e, xs}), S.takes(S.Ap{q, a, S.Ref{r}}), S.Ap{q, a, S.Ref{r}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ref{r}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ref{r}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Ref{r}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ref{r}}, e, xs}), S.takes(S.Ap{q, a, S.Ref{r}}), S.Ap{q, a, S.Ref{r}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Ann{y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ann{y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ann{y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Ann{y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ann{y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Ann{y, z}}), S.Ap{q, a, S.Ann{y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ann{y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ann{y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Ann{y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ann{y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Ann{y, z}}), S.Ap{q, a, S.Ann{y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Let{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Let{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Let{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Let{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Let{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Let{l, y, z}}), S.Ap{q, a, S.Let{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Let{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Let{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Let{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Let{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Let{l, y, z}}), S.Ap{q, a, S.Let{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Typ{y}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Typ{y}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Typ{y}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Typ{y}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Typ{y}}, e, xs}), S.takes(S.Ap{q, a, S.Typ{y}}), S.Ap{q, a, S.Typ{y}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Typ{y}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Typ{y}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Typ{y}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Typ{y}}, e, xs}), S.takes(S.Ap{q, a, S.Typ{y}}), S.Ap{q, a, S.Typ{y}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Min{y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Min{y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Min{y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Min{y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Min{y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Min{y, z}}), S.Ap{q, a, S.Min{y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Min{y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Min{y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Min{y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Min{y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Min{y, z}}), S.Ap{q, a, S.Min{y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.All{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.All{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.All{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.All{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.All{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.All{l, y, z}}), S.Ap{q, a, S.All{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.All{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.All{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.All{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.All{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.All{l, y, z}}), S.Ap{q, a, S.All{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Lam{l, y}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Lam{l, y}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lam{l, y}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Lam{l, y}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lam{l, y}}, e, xs}), S.takes(S.Ap{q, a, S.Lam{l, y}}), S.Ap{q, a, S.Lam{l, y}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Lam{l, y}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lam{l, y}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Lam{l, y}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lam{l, y}}, e, xs}), S.takes(S.Ap{q, a, S.Lam{l, y}}), S.Ap{q, a, S.Lam{l, y}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Ap{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ap{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ap{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Ap{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ap{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Ap{l, y, z}}), S.Ap{q, a, S.Ap{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Ap{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ap{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Ap{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Ap{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Ap{l, y, z}}), S.Ap{q, a, S.Ap{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Sig{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Sig{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Sig{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Sig{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Sig{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Sig{l, y, z}}), S.Ap{q, a, S.Sig{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Sig{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Sig{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Sig{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Sig{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Sig{l, y, z}}), S.Ap{q, a, S.Sig{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Tup{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Tup{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Tup{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Tup{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Tup{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Tup{l, y, z}}), S.Ap{q, a, S.Tup{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Tup{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Tup{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Tup{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Tup{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Tup{l, y, z}}), S.Ap{q, a, S.Tup{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Prj{y}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Prj{y}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Prj{y}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Prj{y}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Prj{y}}, e, xs}), S.takes(S.Ap{q, a, S.Prj{y}}), S.Ap{q, a, S.Prj{y}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Prj{y}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Prj{y}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Prj{y}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Prj{y}}, e, xs}), S.takes(S.Ap{q, a, S.Prj{y}}), S.Ap{q, a, S.Prj{y}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Enu{ks}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Enu{ks}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Enu{ks}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Enu{ks}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Enu{ks}}, e, xs}), S.takes(S.Ap{q, a, S.Enu{ks}}), S.Ap{q, a, S.Enu{ks}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Enu{ks}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Enu{ks}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Enu{ks}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Enu{ks}}, e, xs}), S.takes(S.Ap{q, a, S.Enu{ks}}), S.Ap{q, a, S.Enu{ks}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Lab{l}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Lab{l}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lab{l}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Lab{l}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lab{l}}, e, xs}), S.takes(S.Ap{q, a, S.Lab{l}}), S.Ap{q, a, S.Lab{l}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Lab{l}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lab{l}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Lab{l}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Lab{l}}, e, xs}), S.takes(S.Ap{q, a, S.Lab{l}}), S.Ap{q, a, S.Lab{l}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Mat{l, y, z}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Mat{l, y, z}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Mat{l, y, z}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Mat{l, y, z}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Mat{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Mat{l, y, z}}), S.Ap{q, a, S.Mat{l, y, z}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Mat{l, y, z}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Mat{l, y, z}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Mat{l, y, z}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Mat{l, y, z}}, e, xs}), S.takes(S.Ap{q, a, S.Mat{l, y, z}}), S.Ap{q, a, S.Mat{l, y, z}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Efq{}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Efq{}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Efq{}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Efq{}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Efq{}}, e, xs}), S.takes(S.Ap{q, a, S.Efq{}}), S.Ap{q, a, S.Efq{}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Efq{}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Efq{}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Efq{}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Efq{}}, e, xs}), S.takes(S.Ap{q, a, S.Efq{}}), S.Ap{q, a, S.Efq{}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Eql{y, z, o}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Eql{y, z, o}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Eql{y, z, o}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Eql{y, z, o}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Eql{y, z, o}}, e, xs}), S.takes(S.Ap{q, a, S.Eql{y, z, o}}), S.Ap{q, a, S.Eql{y, z, o}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Eql{y, z, o}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Eql{y, z, o}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Eql{y, z, o}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Eql{y, z, o}}, e, xs}), S.takes(S.Ap{q, a, S.Eql{y, z, o}}), S.Ap{q, a, S.Eql{y, z, o}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Rfl{}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Rfl{}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rfl{}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Rfl{}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rfl{}}, e, xs}), S.takes(S.Ap{q, a, S.Rfl{}}), S.Ap{q, a, S.Rfl{}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Rfl{}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rfl{}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Rfl{}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rfl{}}, e, xs}), S.takes(S.Ap{q, a, S.Rfl{}}), S.Ap{q, a, S.Rfl{}}, e, xs}))
    case 1n+g Kn.R{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Rwt{y, z, o}}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}), S.spine(xs, S.sub(S.Ap{q, a, S.Rwt{y, z, o}}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}), S.takes(S.Ap{q, a, S.Rwt{y, z, o}}), S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ap{q, a, S.Rwt{y, z, o}}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}), S.takes(S.Ap{q, a, S.Rwt{y, z, o}}), S.Ap{q, a, S.Rwt{y, z, o}}, e, xs}))
    case 1n+g Kn.R{S.Var{i}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Var{i}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Var{i}, e, xs}), S.spine(xs, S.sub(S.Var{i}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Var{i}, e, xs}), S.takes(S.Var{i}), S.Var{i}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Var{i}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Var{i}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Var{i}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Var{i}, e, xs}), S.takes(S.Var{i}), S.Var{i}, e, xs}))
    case 1n+g Kn.R{S.Ref{r}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ref{r}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ref{r}, e, xs}), S.spine(xs, S.sub(S.Ref{r}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ref{r}, e, xs}), S.takes(S.Ref{r}), S.Ref{r}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ref{r}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ref{r}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ref{r}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ref{r}, e, xs}), S.takes(S.Ref{r}), S.Ref{r}, e, xs}))
    case 1n+g Kn.R{S.Ann{y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Ann{y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Ann{y, z}, e, xs}), S.spine(xs, S.sub(S.Ann{y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ann{y, z}, e, xs}), S.takes(S.Ann{y, z}), S.Ann{y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Ann{y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Ann{y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Ann{y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Ann{y, z}, e, xs}), S.takes(S.Ann{y, z}), S.Ann{y, z}, e, xs}))
    case 1n+g Kn.R{S.Let{l, y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Let{l, y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Let{l, y, z}, e, xs}), S.spine(xs, S.sub(S.Let{l, y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Let{l, y, z}, e, xs}), S.takes(S.Let{l, y, z}), S.Let{l, y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Let{l, y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Let{l, y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Let{l, y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Let{l, y, z}, e, xs}), S.takes(S.Let{l, y, z}), S.Let{l, y, z}, e, xs}))
    case 1n+g Kn.R{S.Typ{y}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Typ{y}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Typ{y}, e, xs}), S.spine(xs, S.sub(S.Typ{y}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Typ{y}, e, xs}), S.takes(S.Typ{y}), S.Typ{y}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Typ{y}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Typ{y}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Typ{y}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Typ{y}, e, xs}), S.takes(S.Typ{y}), S.Typ{y}, e, xs}))
    case 1n+g Kn.R{S.Min{y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Min{y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Min{y, z}, e, xs}), S.spine(xs, S.sub(S.Min{y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Min{y, z}, e, xs}), S.takes(S.Min{y, z}), S.Min{y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Min{y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Min{y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Min{y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Min{y, z}, e, xs}), S.takes(S.Min{y, z}), S.Min{y, z}, e, xs}))
    case 1n+g Kn.R{S.All{l, y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.All{l, y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.All{l, y, z}, e, xs}), S.spine(xs, S.sub(S.All{l, y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.All{l, y, z}, e, xs}), S.takes(S.All{l, y, z}), S.All{l, y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.All{l, y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.All{l, y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.All{l, y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.All{l, y, z}, e, xs}), S.takes(S.All{l, y, z}), S.All{l, y, z}, e, xs}))
    case 1n+g Kn.R{S.Lam{l, y}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Lam{l, y}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Lam{l, y}, e, xs}), S.spine(xs, S.sub(S.Lam{l, y}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Lam{l, y}, e, xs}), S.takes(S.Lam{l, y}), S.Lam{l, y}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Lam{l, y}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Lam{l, y}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Lam{l, y}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Lam{l, y}, e, xs}), S.takes(S.Lam{l, y}), S.Lam{l, y}, e, xs}))
    case 1n+g Kn.R{S.Sig{l, y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Sig{l, y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Sig{l, y, z}, e, xs}), S.spine(xs, S.sub(S.Sig{l, y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Sig{l, y, z}, e, xs}), S.takes(S.Sig{l, y, z}), S.Sig{l, y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Sig{l, y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Sig{l, y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Sig{l, y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Sig{l, y, z}, e, xs}), S.takes(S.Sig{l, y, z}), S.Sig{l, y, z}, e, xs}))
    case 1n+g Kn.R{S.Tup{l, y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Tup{l, y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Tup{l, y, z}, e, xs}), S.spine(xs, S.sub(S.Tup{l, y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Tup{l, y, z}, e, xs}), S.takes(S.Tup{l, y, z}), S.Tup{l, y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Tup{l, y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Tup{l, y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Tup{l, y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Tup{l, y, z}, e, xs}), S.takes(S.Tup{l, y, z}), S.Tup{l, y, z}, e, xs}))
    case 1n+g Kn.R{S.Prj{y}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Prj{y}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Prj{y}, e, xs}), S.spine(xs, S.sub(S.Prj{y}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Prj{y}, e, xs}), S.takes(S.Prj{y}), S.Prj{y}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Prj{y}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Prj{y}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Prj{y}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Prj{y}, e, xs}), S.takes(S.Prj{y}), S.Prj{y}, e, xs}))
    case 1n+g Kn.R{S.Enu{ks}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Enu{ks}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Enu{ks}, e, xs}), S.spine(xs, S.sub(S.Enu{ks}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Enu{ks}, e, xs}), S.takes(S.Enu{ks}), S.Enu{ks}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Enu{ks}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Enu{ks}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Enu{ks}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Enu{ks}, e, xs}), S.takes(S.Enu{ks}), S.Enu{ks}, e, xs}))
    case 1n+g Kn.R{S.Lab{l}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Lab{l}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Lab{l}, e, xs}), S.spine(xs, S.sub(S.Lab{l}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Lab{l}, e, xs}), S.takes(S.Lab{l}), S.Lab{l}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Lab{l}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Lab{l}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Lab{l}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Lab{l}, e, xs}), S.takes(S.Lab{l}), S.Lab{l}, e, xs}))
    case 1n+g Kn.R{S.Mat{l, y, z}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Mat{l, y, z}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Mat{l, y, z}, e, xs}), S.spine(xs, S.sub(S.Mat{l, y, z}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Mat{l, y, z}, e, xs}), S.takes(S.Mat{l, y, z}), S.Mat{l, y, z}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Mat{l, y, z}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Mat{l, y, z}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Mat{l, y, z}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Mat{l, y, z}, e, xs}), S.takes(S.Mat{l, y, z}), S.Mat{l, y, z}, e, xs}))
    case 1n+g Kn.R{S.Efq{}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Efq{}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Efq{}, e, xs}), S.spine(xs, S.sub(S.Efq{}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Efq{}, e, xs}), S.takes(S.Efq{}), S.Efq{}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Efq{}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Efq{}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Efq{}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Efq{}, e, xs}), S.takes(S.Efq{}), S.Efq{}, e, xs}))
    case 1n+g Kn.R{S.Eql{y, z, o}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Eql{y, z, o}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Eql{y, z, o}, e, xs}), S.spine(xs, S.sub(S.Eql{y, z, o}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Eql{y, z, o}, e, xs}), S.takes(S.Eql{y, z, o}), S.Eql{y, z, o}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Eql{y, z, o}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Eql{y, z, o}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Eql{y, z, o}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Eql{y, z, o}, e, xs}), S.takes(S.Eql{y, z, o}), S.Eql{y, z, o}, e, xs}))
    case 1n+g Kn.R{S.Rfl{}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Rfl{}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Rfl{}, e, xs}), S.spine(xs, S.sub(S.Rfl{}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Rfl{}, e, xs}), S.takes(S.Rfl{}), S.Rfl{}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Rfl{}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Rfl{}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Rfl{}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Rfl{}, e, xs}), S.takes(S.Rfl{}), S.Rfl{}, e, xs}))
    case 1n+g Kn.R{S.Rwt{y, z, o}, e, xs}:
      good.pre(bk, S.spine(xs, S.sub(S.Rwt{y, z, o}, S.Sb{e, 0n})), fi.src(Kn.ev(g, bk, Kn.F{S.Rwt{y, z, o}, e, xs}), S.spine(xs, S.sub(S.Rwt{y, z, o}, S.Sb{e, 0n}))), Kn.ev(g, bk, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Rwt{y, z, o}, e, xs}), S.takes(S.Rwt{y, z, o}), S.Rwt{y, z, o}, e, xs}),
        fi.pars(bk, S.spine(xs, S.sub(S.Rwt{y, z, o}, S.Sb{e, 0n})), Kn.ev(g, bk, Kn.F{S.Rwt{y, z, o}, e, xs}), ev.ok(g, bk, hc, Kn.F{S.Rwt{y, z, o}, e, xs})),
        ev.ok(g, bk, hc, Kn.RFi{Kn.ev(g, bk, Kn.F{S.Rwt{y, z, o}, e, xs}), S.takes(S.Rwt{y, z, o}), S.Rwt{y, z, o}, e, xs}))
    case 1n+g Kn.RAp{True{}, q, a, v, e, xs}:
      ev.ok(g, bk, hc, Kn.R{a, e, S.Arg{q, S.sb.at(e, v, 0n)} <> xs})
    case 1n+g Kn.RAp{False{}, q, a, v, e, xs}:
      S.Pars.refl{{==}}
    case 1n+g Kn.RFi{Kn.ES{u, e2, ys}, tk, t, e, xs}:
      ev.ok(g, bk, hc, Kn.R{u, e2, ys})
    case 1n+g Kn.RFi{Kn.ET{u}, tk, t, e, xs}:
      leaf.ok(bk, tk, t, e, xs)
    case 1n+g Kn.RFi{Kn.EN{}, tk, t, e, xs}:
      leaf.ok(bk, tk, t, e, xs)
    case 1n+g Kn.F{S.Lam{p, b}, e, Nil{}}:
      Unit{}
    case 1n+g Kn.F{S.Lam{p, b}, e, Con{S.Arg{q, x}, xs}}:
      W.beta.pars(bk, q, p, b, e, x, xs)
    case 1n+g Kn.F{S.Prj{h}, e, Nil{}}:
      Unit{}
    case 1n+g Kn.F{S.Prj{h}, e, Con{S.Arg{q, x}, xs}}:
      prj.ok(bk, Kn.ev(g, bk, Kn.W{x, []}), x, h, e, q, xs, ev.ok(g, bk, hc, Kn.W{x, []}))
    case 1n+g Kn.F{S.Mat{k, h, m}, e, Nil{}}:
      Unit{}
    case 1n+g Kn.F{S.Mat{k, h, m}, e, Con{S.Arg{q, x}, xs}}:
      mat.ok(bk, Kn.ev(g, bk, Kn.W{x, []}), x, k, h, m, e, q, xs, ev.ok(g, bk, hc, Kn.W{x, []}))
    case 1n+g Kn.F{S.Var{i}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Ref{r}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Ann{y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Let{l, y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Typ{y}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Min{y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.All{l, y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Ap{l, y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Sig{l, y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Tup{l, y, z}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Enu{ks}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Lab{l}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Efq{}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Eql{y, z, o}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Rfl{}, e, xs}:
      Unit{}
    case 1n+g Kn.F{S.Rwt{y, z, o}, e, xs}:
      Unit{}

# A term computes to its weak head normal form, and so converts with it.
def wnf.pars(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +t: S.Tm) -> S.Pars<bk, t, Kn.wnf(n, bk, t)>:
  tm.pars(bk, t, Kn.ev(n, bk, Kn.W{t, []}), ev.ok(n, bk, hc, Kn.W{t, []}))

def wnf.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +t: S.Tm) -> S.Conv<bk, t, Kn.wnf(n, bk, t)>:
  S.Conv{Kn.wnf(n, bk, t), wnf.pars(n, bk, hc, t), S.Pars.refl{{==}}}
