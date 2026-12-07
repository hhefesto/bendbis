import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Par.bend as P
import ./Conv.bend as K
import ./Walk.bend as W

# LAW (run): a run takes only the calculus's steps. One step of the
# evaluator (S.step), on one lane or many, is a path of the calculus:
# where it goes into a part, the part's step is a path there (by
# induction); where a value meets its argument it is beta, split, hit or
# miss; a call that leaves its def's tree is the walk's path (Walk); and
# an annotation, a let, a rewrite by {==} and a meet of two quantities
# take the rule of their own. (upstream: eval_pars.)

# What a step's outcome says of the term a it was taken from: a computes
# to where the step went; of no step, nothing.
def SP(-bk: S.Book, -a: S.Tm, m: Maybe<&2, S.Tm>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{u}:
      S.Pars<bk, a, u>

def sp.if(-bk: S.Book, -a: S.Tm, ok: Bool, -u: S.Tm, ps: S.Pars<bk, a, u>) -> SP(bk, a, S.step.if(ok, u)):
  match ok:
    case True{}:
      ps
    case False{}:
      Unit{}

def sp.leaf(-bk: S.Book, -a: S.Tm, w: S.W, x: W.WP(bk, a, w)) -> SP(bk, a, S.step.leaf(w)):
  match w:
    case S.Need{}:
      Unit{}
    case S.Leaf{t}:
      x
    case S.Stuck{}:
      Unit{}

# A value meets its argument
# --------------------------

def pick.pars(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, +h: S.Tm, +m: S.Tm, c: Bool, +ec: {Nat.is_eq(j, k) == c : Bool}) -> S.Pars<bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, Bool.pick(S.Tm, c, h, S.Ap{q, m, S.Lab{j}})>:
  match c:
    case True{}:
      W.hit.pars(bk, q, j, k, h, m, [], ec)
    case False{}:
      W.miss.pars(bk, q, j, k, h, m, [], ec)

def fire(+bk: S.Book, +w: S.WellTyped(bk), +f: S.Tm, +q: S.Q, +x: S.Tm) -> SP(bk, S.Ap{q, f, x}, S.fire(f, q, x, bk)):
  match f x:
    case S.Lam{p, g} y:
      sp.if(bk, S.Ap{q, S.Lam{p, g}, y}, Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y))), S.inst(g, y),
        P.one(bk, S.Ap{q, S.Lam{p, g}, y}, S.inst(g, y), S.Par.beta{q, p, g, g, y, y, P.refl(bk, g), P.refl(bk, y), {==}, {==}}))
    case S.Prj{h} S.Tup{r, a, b}:
      sp.if(bk, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, S.q.live(q), S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b}, W.split.pars(bk, q, r, h, a, b, []))
    case S.Prj{h} S.Var{i}:
      Unit{}
    case S.Prj{h} S.Ref{r}:
      Unit{}
    case S.Prj{h} S.Ann{y, z}:
      Unit{}
    case S.Prj{h} S.Let{l, y, z}:
      Unit{}
    case S.Prj{h} S.Typ{y}:
      Unit{}
    case S.Prj{h} S.Min{y, z}:
      Unit{}
    case S.Prj{h} S.All{l, y, z}:
      Unit{}
    case S.Prj{h} S.Lam{l, y}:
      Unit{}
    case S.Prj{h} S.Ap{l, y, z}:
      Unit{}
    case S.Prj{h} S.Sig{l, y, z}:
      Unit{}
    case S.Prj{h} S.Prj{y}:
      Unit{}
    case S.Prj{h} S.Enu{ks}:
      Unit{}
    case S.Prj{h} S.Lab{l}:
      Unit{}
    case S.Prj{h} S.Mat{l, y, z}:
      Unit{}
    case S.Prj{h} S.Efq{}:
      Unit{}
    case S.Prj{h} S.Eql{y, z, o}:
      Unit{}
    case S.Prj{h} S.Rfl{}:
      Unit{}
    case S.Prj{h} S.Rwt{y, z, o}:
      Unit{}
    case S.Mat{k, h, m} S.Lab{j}:
      sp.if(bk, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, S.q.live(q), Bool.pick(S.Tm, Nat.is_eq(j, k), h, S.Ap{q, m, S.Lab{j}}), pick.pars(bk, q, j, k, h, m, Nat.is_eq(j, k), {==}))
    case S.Mat{k, h, m} S.Var{i}:
      Unit{}
    case S.Mat{k, h, m} S.Ref{r}:
      Unit{}
    case S.Mat{k, h, m} S.Ann{y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Let{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Typ{y}:
      Unit{}
    case S.Mat{k, h, m} S.Min{y, z}:
      Unit{}
    case S.Mat{k, h, m} S.All{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Lam{l, y}:
      Unit{}
    case S.Mat{k, h, m} S.Ap{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Sig{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Tup{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Prj{y}:
      Unit{}
    case S.Mat{k, h, m} S.Enu{ks}:
      Unit{}
    case S.Mat{k, h, m} S.Mat{l, y, z}:
      Unit{}
    case S.Mat{k, h, m} S.Efq{}:
      Unit{}
    case S.Mat{k, h, m} S.Eql{y, z, o}:
      Unit{}
    case S.Mat{k, h, m} S.Rfl{}:
      Unit{}
    case S.Mat{k, h, m} S.Rwt{y, z, o}:
      Unit{}
    case S.Ref{k} y:
      sp.leaf(bk, S.Ap{q, S.Ref{k}, y}, S.call(bk, S.Ap{q, S.Ref{k}, y}), W.call(bk, w, S.Ap{q, S.Ref{k}, y}))
    case S.Ap{p, g, z} y:
      sp.leaf(bk, S.Ap{q, S.Ap{p, g, z}, y}, S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}), W.call(bk, w, S.Ap{q, S.Ap{p, g, z}, y}))
    case S.Var{i} x2:
      Unit{}
    case S.Ann{y, z} x2:
      Unit{}
    case S.Let{l, y, z} x2:
      Unit{}
    case S.Typ{y} x2:
      Unit{}
    case S.Min{y, z} x2:
      Unit{}
    case S.All{l, y, z} x2:
      Unit{}
    case S.Sig{l, y, z} x2:
      Unit{}
    case S.Tup{l, y, z} x2:
      Unit{}
    case S.Enu{ks} x2:
      Unit{}
    case S.Lab{l} x2:
      Unit{}
    case S.Efq{} x2:
      Unit{}
    case S.Eql{y, z, o} x2:
      Unit{}
    case S.Rfl{} x2:
      Unit{}
    case S.Rwt{y, z, o} x2:
      Unit{}

# The forms that step
# -------------------

def ap(-bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, sx: Maybe<&2, S.Tm>, hf: SP(bk, f, sf), hx: SP(bk, x, sx), hfire: SP(bk, S.Ap{q, f, x}, S.fire(f, q, x, bk))) -> SP(bk, S.Ap{q, f, x}, S.step.ap(sf, vf, wx, sx, q, f, x, bk)):
  match sf vf wx sx:
    case Some{g} v w y:
      W.pars.plug(bk, W.ApL{q, x}, f, g, hf, f, {==})
    case None{} False{} w y:
      Unit{}
    case None{} True{} True{} Some{y}:
      W.pars.plug(bk, W.ApR{q, f}, x, y, hx, x, {==})
    case None{} True{} True{} None{}:
      Unit{}
    case None{} True{} False{} y:
      hfire

def let(-bk: S.Book, +q: S.Q, +v: S.Tm, +f: S.Tm, wv: Bool, sv: Maybe<&2, S.Tm>, ok: Bool, hv: SP(bk, v, sv)) -> SP(bk, S.Let{q, v, f}, S.step.let(wv, sv, ok, q, v, f)):
  match wv sv ok:
    case True{} Some{w} o:
      W.pars.plug(bk, W.LetV{q, f}, v, w, hv, v, {==})
    case True{} None{} o:
      Unit{}
    case False{} y True{}:
      P.one(bk, S.Let{q, v, f}, S.inst(f, v), S.Par.unlet{q, v, v, f, f, P.refl(bk, v), P.refl(bk, f), {==}, {==}})
    case False{} y False{}:
      Unit{}

def tup(-bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, wa: Bool, p: Bool, sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, ha: SP(bk, a, sa), hb: SP(bk, b, sb)) -> SP(bk, S.Tup{q, a, b}, S.step.tup(wa, p, sa, sb, q, a, b)):
  match wa p sa sb:
    case False{} o x Some{d}:
      W.pars.plug(bk, W.TupR{q, a}, b, d, hb, b, {==})
    case False{} o x None{}:
      Unit{}
    case True{} False{} Some{c} y:
      W.pars.plug(bk, W.TupL{q, b}, a, c, ha, a, {==})
    case True{} False{} None{} y:
      Unit{}
    case True{} True{} Some{+c} Some{d}:
      K.pars.trans(bk, S.Tup{q, a, b}, S.Tup{q, c, b}, S.Tup{q, c, d}, W.pars.plug(bk, W.TupL{q, b}, a, c, ha, a, {==}), W.pars.plug(bk, W.TupR{q, c}, b, d, hb, b, {==}))
    case True{} True{} Some{c} None{}:
      W.pars.plug(bk, W.TupL{q, b}, a, c, ha, a, {==})
    case True{} True{} None{} Some{d}:
      W.pars.plug(bk, W.TupR{q, a}, b, d, hb, b, {==})
    case True{} True{} None{} None{}:
      Unit{}

def rwt.e(-bk: S.Book, +e: S.Tm, +m: S.Tm, +f: S.Tm, se: Maybe<&2, S.Tm>, he: SP(bk, e, se)) -> SP(bk, S.Rwt{e, m, f}, S.step.rwt(se, m, f)):
  match se:
    case None{}:
      Unit{}
    case Some{d}:
      W.pars.plug(bk, W.RwtE{m, f}, e, d, he, e, {==})

# A rewrite by {==} is its body (cast); by another proof, the proof steps.
def rwt(+bk: S.Book, +pl: Bool, +e: S.Tm, +m: S.Tm, +f: S.Tm, he: SP(bk, e, S.step(e, pl, bk))) -> SP(bk, S.Rwt{e, m, f}, S.step(S.Rwt{e, m, f}, pl, bk)):
  match e:
    case S.Rfl{}:
      P.one(bk, S.Rwt{S.Rfl{}, m, f}, f, S.Par.cast{m, f, f, P.refl(bk, f), {==}, {==}})
    case S.Var{i}:
      rwt.e(bk, S.Var{i}, m, f, S.step(S.Var{i}, pl, bk), he)
    case S.Ref{r}:
      rwt.e(bk, S.Ref{r}, m, f, S.step(S.Ref{r}, pl, bk), he)
    case S.Ann{y, z}:
      rwt.e(bk, S.Ann{y, z}, m, f, S.step(S.Ann{y, z}, pl, bk), he)
    case S.Let{l, y, z}:
      rwt.e(bk, S.Let{l, y, z}, m, f, S.step(S.Let{l, y, z}, pl, bk), he)
    case S.Typ{y}:
      rwt.e(bk, S.Typ{y}, m, f, S.step(S.Typ{y}, pl, bk), he)
    case S.Min{y, z}:
      rwt.e(bk, S.Min{y, z}, m, f, S.step(S.Min{y, z}, pl, bk), he)
    case S.All{l, y, z}:
      rwt.e(bk, S.All{l, y, z}, m, f, S.step(S.All{l, y, z}, pl, bk), he)
    case S.Lam{l, y}:
      rwt.e(bk, S.Lam{l, y}, m, f, S.step(S.Lam{l, y}, pl, bk), he)
    case S.Ap{l, y, z}:
      rwt.e(bk, S.Ap{l, y, z}, m, f, S.step(S.Ap{l, y, z}, pl, bk), he)
    case S.Sig{l, y, z}:
      rwt.e(bk, S.Sig{l, y, z}, m, f, S.step(S.Sig{l, y, z}, pl, bk), he)
    case S.Tup{l, y, z}:
      rwt.e(bk, S.Tup{l, y, z}, m, f, S.step(S.Tup{l, y, z}, pl, bk), he)
    case S.Prj{y}:
      rwt.e(bk, S.Prj{y}, m, f, S.step(S.Prj{y}, pl, bk), he)
    case S.Enu{ks}:
      rwt.e(bk, S.Enu{ks}, m, f, S.step(S.Enu{ks}, pl, bk), he)
    case S.Lab{l}:
      rwt.e(bk, S.Lab{l}, m, f, S.step(S.Lab{l}, pl, bk), he)
    case S.Mat{l, y, z}:
      rwt.e(bk, S.Mat{l, y, z}, m, f, S.step(S.Mat{l, y, z}, pl, bk), he)
    case S.Efq{}:
      rwt.e(bk, S.Efq{}, m, f, S.step(S.Efq{}, pl, bk), he)
    case S.Eql{y, z, o}:
      rwt.e(bk, S.Eql{y, z, o}, m, f, S.step(S.Eql{y, z, o}, pl, bk), he)
    case S.Rwt{y, z, o}:
      rwt.e(bk, S.Rwt{y, z, o}, m, f, S.step(S.Rwt{y, z, o}, pl, bk), he)

def meet(-bk: S.Book, +a: S.Tm, +b: S.Tm) -> SP(bk, S.Min{a, b}, S.meet(a, b)):
  match a b:
    case S.Lab{i} S.Lab{j}:
      sp.if(bk, S.Min{S.Lab{i}, S.Lab{j}}, Bool.and(S.mem(S.QS(), i), S.mem(S.QS(), j)), S.qmin(S.Lab{i}, S.Lab{j}),
        P.one(bk, S.Min{S.Lab{i}, S.Lab{j}}, S.qmin(S.Lab{i}, S.Lab{j}), S.Par.meet{S.Lab{i}, S.Lab{i}, S.Lab{j}, S.Lab{j}, P.refl(bk, S.Lab{i}), P.refl(bk, S.Lab{j}), {==}, {==}}))
    case S.Lab{i} S.Var{i}:
      Unit{}
    case S.Lab{i} S.Ref{r}:
      Unit{}
    case S.Lab{i} S.Ann{y, z}:
      Unit{}
    case S.Lab{i} S.Let{l, y, z}:
      Unit{}
    case S.Lab{i} S.Typ{y}:
      Unit{}
    case S.Lab{i} S.Min{y, z}:
      Unit{}
    case S.Lab{i} S.All{l, y, z}:
      Unit{}
    case S.Lab{i} S.Lam{l, y}:
      Unit{}
    case S.Lab{i} S.Ap{l, y, z}:
      Unit{}
    case S.Lab{i} S.Sig{l, y, z}:
      Unit{}
    case S.Lab{i} S.Tup{l, y, z}:
      Unit{}
    case S.Lab{i} S.Prj{y}:
      Unit{}
    case S.Lab{i} S.Enu{ks}:
      Unit{}
    case S.Lab{i} S.Mat{l, y, z}:
      Unit{}
    case S.Lab{i} S.Efq{}:
      Unit{}
    case S.Lab{i} S.Eql{y, z, o}:
      Unit{}
    case S.Lab{i} S.Rfl{}:
      Unit{}
    case S.Lab{i} S.Rwt{y, z, o}:
      Unit{}
    case S.Var{i} b2:
      Unit{}
    case S.Ref{r} b2:
      Unit{}
    case S.Ann{y, z} b2:
      Unit{}
    case S.Let{l, y, z} b2:
      Unit{}
    case S.Typ{y} b2:
      Unit{}
    case S.Min{y, z} b2:
      Unit{}
    case S.All{l, y, z} b2:
      Unit{}
    case S.Lam{l, y} b2:
      Unit{}
    case S.Ap{l, y, z} b2:
      Unit{}
    case S.Sig{l, y, z} b2:
      Unit{}
    case S.Tup{l, y, z} b2:
      Unit{}
    case S.Prj{y} b2:
      Unit{}
    case S.Enu{ks} b2:
      Unit{}
    case S.Mat{l, y, z} b2:
      Unit{}
    case S.Efq{} b2:
      Unit{}
    case S.Eql{y, z, o} b2:
      Unit{}
    case S.Rfl{} b2:
      Unit{}
    case S.Rwt{y, z, o} b2:
      Unit{}

def min(-bk: S.Book, +a: S.Tm, +b: S.Tm, sa: Maybe<&2, S.Tm>, va: Bool, sb: Maybe<&2, S.Tm>, ha: SP(bk, a, sa), hb: SP(bk, b, sb), hm: SP(bk, S.Min{a, b}, S.meet(a, b))) -> SP(bk, S.Min{a, b}, S.step.min(sa, va, sb, a, b)):
  match sa va sb:
    case Some{c} v y:
      W.pars.plug(bk, W.MinL{b}, a, c, ha, a, {==})
    case None{} False{} y:
      Unit{}
    case None{} True{} Some{d}:
      W.pars.plug(bk, W.MinR{a}, b, d, hb, b, {==})
    case None{} True{} None{}:
      hm

# The step
# --------

# By induction on the term.
def step(+bk: S.Book, +w: S.WellTyped(bk), +pl: Bool, +t: S.Tm) -> SP(bk, t, S.step(t, pl, bk)):
  match t:
    case S.Ann{x, y}:
      P.one(bk, S.Ann{x, y}, x, S.Par.unann{x, x, y, P.refl(bk, x), {==}, {==}})
    case S.Ref{k}:
      sp.leaf(bk, S.Ref{k}, S.call(bk, S.Ref{k}), W.call(bk, w, S.Ref{k}))
    case S.Ap{q, f, x}:
      ap(bk, q, f, x, S.step(f, pl, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(x, pl, bk), step(bk, w, pl, f), step(bk, w, pl, x), fire(bk, w, f, q, x))
    case S.Let{q, v, f}:
      let(bk, q, v, f, Bool.and(S.q.live(q), Bool.not(S.val(v, False{}, bk))), S.step(v, pl, bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), step(bk, w, pl, v))
    case S.Tup{q, a, b}:
      tup(bk, q, a, b, Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), pl, S.step(a, pl, bk), S.step(b, pl, bk), step(bk, w, pl, a), step(bk, w, pl, b))
    case S.Rwt{e, m, f}:
      rwt(bk, pl, e, m, f, step(bk, w, pl, e))
    case S.Min{a, b}:
      min(bk, a, b, S.step(a, pl, bk), S.val(a, False{}, bk), S.step(b, pl, bk), step(bk, w, pl, a), step(bk, w, pl, b), meet(bk, a, b))
    case S.Var{i}:
      Unit{}
    case S.Typ{y}:
      Unit{}
    case S.All{l, y, z}:
      Unit{}
    case S.Lam{l, y}:
      Unit{}
    case S.Sig{l, y, z}:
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

# The law: a step the evaluator takes is a path of the calculus.
def run(+bk: S.Book, +w: S.WellTyped(bk), +pl: Bool, +t: S.Tm, -u: S.Tm, s: {S.step(t, pl, bk) == Some{u} : Maybe<&2, S.Tm>}) -> S.Pars<bk, t, u>:
  %s : SP(bk, t, _)
  step(bk, w, pl, t)
