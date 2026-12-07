import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Closed.bend as Cl
import ./KEq.bend as E
import ./Fuel.bend as F
import ./Val.bend as V

# A frame is a term with one place left open, where the evaluator steps
# while what is there is no value: the function of a call, its live
# argument once the function is a value, a live let's value, a live pair's
# first field, its second once the first is a value or dead, a rewrite's
# proof, and the two sides of a meet, the second once the first is a value.
#
# What is proved of them, on one lane: a run of the whole is a run of the
# part to its value w, then a run of the frame on w, step for step (dec
# takes a run apart, comp puts one together, took.fr counts). A pair's
# first field is a frame on one lane only: on every lane the second field
# steps with it.

# Small facts
# -----------

def IsTm(o: Maybe<&2, S.Tm>) -> Type:
  match o:
    case None{}:
      Empty
    case Some{d}:
      Unit

def IsSuc(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Unit

def none.no(-X: Type, -d: S.Tm, e: {None{} == Some{d} : Maybe<&2, S.Tm>}) -> X:
  Empty.absurd(X, (%e : F.NoTm(_); Unit{}))

def some.no(-X: Type, -d: S.Tm, e: {Some{d} == None{} : Maybe<&2, S.Tm>}) -> X:
  Empty.absurd(X, (%e : IsTm(_); Unit{}))

def suc.no(-X: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> X:
  Empty.absurd(X, (%e : IsSuc(_); Unit{}))

def un(o: Maybe<&2, S.Tm>, d: S.Tm) -> S.Tm:
  match o:
    case None{}:
      d
    case Some{x}:
      x

def some.inj(-a: S.Tm, -b: S.Tm, e: {Some{a} == Some{b} : Maybe<&2, S.Tm>}) -> {a == b : S.Tm}:
  Equal.cong(Maybe<&2, S.Tm>, S.Tm, c => un(c, a), Some{a}, Some{b}, e)

def clash(-X: Type, -b: Bool, e1: {b == True{} : Bool}, e2: {b == False{} : Bool}) -> X:
  V.no2(X, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, e1), e2))

# b is false, for it is not true.
def nt(b: Bool, k: {b == True{} : Bool} -> Empty) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, k({==}))
    case False{}:
      {==}

def not.t(p: Bool, e: {Bool.not(p) == True{} : Bool}) -> {p == False{} : Bool}:
  match p:
    case True{}:
      E.no({True{} == False{} : Bool}, e)
    case False{}:
      {==}

def or.r(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# Dead, or a value: where it is dead.
def or.dead(lq: Bool, -vx: Bool, e: {lq == False{} : Bool}) -> {Bool.or(Bool.not(lq), vx) == True{} : Bool}:
  match lq:
    case True{}:
      V.no2({Bool.or(Bool.not(True{}), vx) == True{} : Bool}, e)
    case False{}:
      {==}

# Live and no value is not dead or a value.
def or.no(lq: Bool, vx: Bool, el: {lq == True{} : Bool}, ev: {vx == False{} : Bool}, e: {Bool.or(Bool.not(lq), vx) == True{} : Bool}) -> Empty:
  match lq vx:
    case True{} True{}:
      V.no2(Empty, ev)
    case True{} False{}:
      E.no(Empty, e)
    case False{} u:
      E.no(Empty, el)

# Live and not yet a value.
def wx.yes(lq: Bool, vx: Bool, el: {lq == True{} : Bool}, ev: {vx == False{} : Bool}) -> {Bool.and(lq, Bool.not(vx)) == True{} : Bool}:
  match lq vx:
    case True{} True{}:
      V.no2({Bool.and(True{}, Bool.not(True{})) == True{} : Bool}, ev)
    case True{} False{}:
      {==}
    case False{} u:
      E.no({Bool.and(False{}, Bool.not(u)) == True{} : Bool}, el)

# No answer where there is no value yet and no step left.
def done.no(-X: Type, b: Bool, -t: S.Tm, -w: S.Tm, eb: {b == False{} : Bool}, h: {S.done(b, t) == Some{w} : Maybe<&2, S.Tm>}) -> X:
  match b:
    case True{}:
      V.no2(X, eb)
    case False{}:
      none.no(X, w, h)

# An answer in no step is the term, a value.
def done.eq(b: Bool, -t: S.Tm, -w: S.Tm, h: {S.done(b, t) == Some{w} : Maybe<&2, S.Tm>}) -> {t == w : S.Tm}:
  match b:
    case True{}:
      some.inj(t, w, h)
    case False{}:
      none.no({t == w : S.Tm}, w, h)

def done.val(b: Bool, -t: S.Tm, -w: S.Tm, h: {S.done(b, t) == Some{w} : Maybe<&2, S.Tm>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      none.no({False{} == True{} : Bool}, w, h)

# An answer is a value.
def ans.val(+p: Bool, n: Nat, +bk: S.Book, +t: S.Tm, -w: S.Tm, +h: {S.eval(p, n, bk, t) == Some{w} : Maybe<&2, S.Tm>}) -> {S.val(w, False{}, bk) == True{} : Bool}:
  match n:
    case 0n:
      %done.eq(S.val(t, False{}, bk), t, w, h) : {S.val(_, False{}, bk) == True{} : Bool}
      done.val(S.val(t, False{}, bk), t, w, h)
    case 1n+m:
      ans.val(p, m, bk, S.next(p, bk, t), w, h)

# A value's answer is the value.
def val.ans(+p: Bool, +n: Nat, +bk: S.Book, +t: S.Tm, -w: S.Tm, +ev: {S.val(t, False{}, bk) == True{} : Bool}, h: {S.eval(p, n, bk, t) == Some{w} : Maybe<&2, S.Tm>}) -> {t == w : S.Tm}:
  some.inj(t, w, Equal.trans(Maybe<&2, S.Tm>, Some{t}, S.eval(p, n, bk, t), Some{w},
    Equal.sym(Maybe<&2, S.Tm>, S.eval(p, n, bk, t), Some{t}, F.eval.val(p, n, bk, t, ev)), h))

# Frames
# ------

type Fr is Data:
  FApF{+q: S.Q, +x: S.Tm}
  FApX{+q: S.Q, +f: S.Tm}
  FLet{+q: S.Q, +f: S.Tm}
  FTupA{+q: S.Q, +b: S.Tm}
  FTupB{+q: S.Q, +a: S.Tm}
  FRwt{+P: S.Tm, +f: S.Tm}
  FMinA{+b: S.Tm}
  FMinB{+a: S.Tm}

def plug(fr: Fr, t: S.Tm) -> S.Tm:
  match fr:
    case FApF{q, x}:
      S.Ap{q, t, x}
    case FApX{q, f}:
      S.Ap{q, f, t}
    case FLet{q, f}:
      S.Let{q, t, f}
    case FTupA{q, b}:
      S.Tup{q, t, b}
    case FTupB{q, a}:
      S.Tup{q, a, t}
    case FRwt{P, f}:
      S.Rwt{t, P, f}
    case FMinA{b}:
      S.Min{t, b}
    case FMinB{a}:
      S.Min{a, t}

# The evaluator steps into the frame's place (with p, on every lane).
def fr.ok(fr: Fr, p: Bool, +bk: S.Book) -> Bool:
  match fr:
    case FApF{q, x}:
      True{}
    case FApX{q, f}:
      Bool.and(S.q.live(q), S.val(f, False{}, bk))
    case FLet{q, f}:
      S.q.live(q)
    case FTupA{q, b}:
      Bool.and(S.q.live(q), Bool.not(p))
    case FTupB{q, a}:
      Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk))
    case FRwt{P, f}:
      True{}
    case FMinA{b}:
      True{}
    case FMinB{a}:
      S.val(a, False{}, bk)

def omap(fr: Fr, s: Maybe<&2, S.Tm>) -> Maybe<&2, S.Tm>:
  match s:
    case None{}:
      None{}
    case Some{u}:
      Some{plug(fr, u)}

# With no value in its place, a frame is no value.
def fr.nv(+fr: Fr, +p: Bool, +bk: S.Book, +t: S.Tm, +ok: {fr.ok(fr, p, bk) == True{} : Bool}, +nv: {S.val(t, False{}, bk) == False{} : Bool}) -> {S.val(plug(fr, t), False{}, bk) == False{} : Bool}:
  match fr:
    case FApF{q, x}:
      nt(S.val(S.Ap{q, t, x}, False{}, bk), e => clash(Empty, S.val(t, False{}, bk), V.val.fn(bk, q, t, x, e), nv))
    case FApX{q, f}:
      nt(S.val(S.Ap{q, f, t}, False{}, bk), e => or.no(S.q.live(q), S.val(t, False{}, bk), G.and.l(S.q.live(q), S.val(f, False{}, bk), ok), nv,
        G.and.r(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(t, False{}, bk)), G.and.l(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(t, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, t})), e))))
    case FLet{q, f}:
      {==}
    case FTupA{q, b}:
      nt(S.val(S.Tup{q, t, b}, False{}, bk), e => or.no(S.q.live(q), S.val(t, False{}, bk), G.and.l(S.q.live(q), Bool.not(p), ok), nv,
        G.and.l(Bool.or(Bool.not(S.q.live(q)), S.val(t, False{}, bk)), S.val(b, False{}, bk), e)))
    case FTupB{q, a}:
      nt(S.val(S.Tup{q, a, t}, False{}, bk), e => clash(Empty, S.val(t, False{}, bk), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk)), S.val(t, False{}, bk), e), nv))
    case FRwt{P, f}:
      {==}
    case FMinA{b}:
      {==}
    case FMinB{a}:
      {==}

# The step of a frame is the step of what is in its place.
def apf.go(sf: Maybe<&2, S.Tm>, vf: Bool, -wx: Bool, -sx: Maybe<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -bk: S.Book, evf: {vf == False{} : Bool}) -> {S.step.ap(sf, vf, wx, sx, q, f, x, bk) == omap(FApF{q, x}, sf) : Maybe<&2, S.Tm>}:
  match sf:
    case None{}:
      %Equal.sym(Bool, vf, False{}, evf) : {S.step.ap(None{}, _, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      {==}

def apx.go(sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, sx: Maybe<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -bk: S.Book, esf: {sf == None{} : Maybe<&2, S.Tm>}, evf: {vf == True{} : Bool}, ewx: {wx == True{} : Bool}) -> {S.step.ap(sf, vf, wx, sx, q, f, x, bk) == omap(FApX{q, f}, sx) : Maybe<&2, S.Tm>}:
  match sx:
    case None{}:
      %Equal.sym(Maybe<&2, S.Tm>, sf, None{}, esf) : {S.step.ap(_, vf, wx, None{}, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, vf, True{}, evf) : {S.step.ap(None{}, _, wx, None{}, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, wx, True{}, ewx) : {S.step.ap(None{}, True{}, _, None{}, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      %Equal.sym(Maybe<&2, S.Tm>, sf, None{}, esf) : {S.step.ap(_, vf, wx, Some{g}, q, f, x, bk) == Some{S.Ap{q, f, g}} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, vf, True{}, evf) : {S.step.ap(None{}, _, wx, Some{g}, q, f, x, bk) == Some{S.Ap{q, f, g}} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, wx, True{}, ewx) : {S.step.ap(None{}, True{}, _, Some{g}, q, f, x, bk) == Some{S.Ap{q, f, g}} : Maybe<&2, S.Tm>}
      {==}

def let.go(wv: Bool, sv: Maybe<&2, S.Tm>, -c: Bool, -q: S.Q, -v: S.Tm, -f: S.Tm, ewv: {wv == True{} : Bool}) -> {S.step.let(wv, sv, c, q, v, f) == omap(FLet{q, f}, sv) : Maybe<&2, S.Tm>}:
  match sv:
    case None{}:
      %Equal.sym(Bool, wv, True{}, ewv) : {S.step.let(_, None{}, c, q, v, f) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      %Equal.sym(Bool, wv, True{}, ewv) : {S.step.let(_, Some{g}, c, q, v, f) == Some{S.Let{q, g, f}} : Maybe<&2, S.Tm>}
      {==}

def tupa.go(wa: Bool, p: Bool, sa: Maybe<&2, S.Tm>, -sb: Maybe<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, ewa: {wa == True{} : Bool}, ep: {p == False{} : Bool}) -> {S.step.tup(wa, p, sa, sb, q, a, b) == omap(FTupA{q, b}, sa) : Maybe<&2, S.Tm>}:
  match sa:
    case None{}:
      %Equal.sym(Bool, wa, True{}, ewa) : {S.step.tup(_, p, None{}, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, p, False{}, ep) : {S.step.tup(True{}, _, None{}, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      %Equal.sym(Bool, wa, True{}, ewa) : {S.step.tup(_, p, Some{g}, sb, q, a, b) == Some{S.Tup{q, g, b}} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, p, False{}, ep) : {S.step.tup(True{}, _, Some{g}, sb, q, a, b) == Some{S.Tup{q, g, b}} : Maybe<&2, S.Tm>}
      {==}

def tupb.go(wa: Bool, -p: Bool, -sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, ewa: {wa == False{} : Bool}) -> {S.step.tup(wa, p, sa, sb, q, a, b) == omap(FTupB{q, a}, sb) : Maybe<&2, S.Tm>}:
  match sb:
    case None{}:
      %Equal.sym(Bool, wa, False{}, ewa) : {S.step.tup(_, p, sa, None{}, q, a, b) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      %Equal.sym(Bool, wa, False{}, ewa) : {S.step.tup(_, p, sa, Some{g}, q, a, b) == Some{S.Tup{q, a, g}} : Maybe<&2, S.Tm>}
      {==}

def rwt.go(se: Maybe<&2, S.Tm>, -P: S.Tm, -f: S.Tm) -> {S.step.rwt(se, P, f) == omap(FRwt{P, f}, se) : Maybe<&2, S.Tm>}:
  match se:
    case None{}:
      {==}
    case Some{g}:
      {==}

def mina.go(sa: Maybe<&2, S.Tm>, va: Bool, -sb: Maybe<&2, S.Tm>, -a: S.Tm, -b: S.Tm, eva: {va == False{} : Bool}) -> {S.step.min(sa, va, sb, a, b) == omap(FMinA{b}, sa) : Maybe<&2, S.Tm>}:
  match sa:
    case None{}:
      %Equal.sym(Bool, va, False{}, eva) : {S.step.min(None{}, _, sb, a, b) == None{} : Maybe<&2, S.Tm>}
      {==}
    case Some{g}:
      {==}

# Two quantities meet only where both are labels, and a label is a value.
def meet.lab(-bk: S.Book, +k: Nat, +b: S.Tm, nv: {S.val(b, False{}, bk) == False{} : Bool}) -> {S.meet(S.Lab{k}, b) == None{} : Maybe<&2, S.Tm>}:
  match b:
    case S.Lab{l}:
      V.no2({S.meet(S.Lab{k}, S.Lab{l}) == None{} : Maybe<&2, S.Tm>}, nv)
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

def meet.no(-bk: S.Book, +a: S.Tm, +b: S.Tm, nv: {S.val(b, False{}, bk) == False{} : Bool}) -> {S.meet(a, b) == None{} : Maybe<&2, S.Tm>}:
  match a:
    case S.Lab{l}:
      meet.lab(bk, l, b, nv)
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

def minb.go(sa: Maybe<&2, S.Tm>, va: Bool, sb: Maybe<&2, S.Tm>, -a: S.Tm, -b: S.Tm, esa: {sa == None{} : Maybe<&2, S.Tm>}, eva: {va == True{} : Bool}, em: {S.meet(a, b) == None{} : Maybe<&2, S.Tm>}) -> {S.step.min(sa, va, sb, a, b) == omap(FMinB{a}, sb) : Maybe<&2, S.Tm>}:
  match sb:
    case None{}:
      %Equal.sym(Maybe<&2, S.Tm>, sa, None{}, esa) : {S.step.min(_, va, None{}, a, b) == None{} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, va, True{}, eva) : {S.step.min(None{}, _, None{}, a, b) == None{} : Maybe<&2, S.Tm>}
      em
    case Some{g}:
      %Equal.sym(Maybe<&2, S.Tm>, sa, None{}, esa) : {S.step.min(_, va, Some{g}, a, b) == Some{S.Min{a, g}} : Maybe<&2, S.Tm>}
      %Equal.sym(Bool, va, True{}, eva) : {S.step.min(None{}, _, Some{g}, a, b) == Some{S.Min{a, g}} : Maybe<&2, S.Tm>}
      {==}

# A rewrite steps its proof where that is no value: it is not {==} then.
def rwt.step(+p: Bool, +bk: S.Book, +t: S.Tm, -P: S.Tm, -f: S.Tm, nv: {S.val(t, False{}, bk) == False{} : Bool}) -> {S.step(S.Rwt{t, P, f}, p, bk) == omap(FRwt{P, f}, S.step(t, p, bk)) : Maybe<&2, S.Tm>}:
  match t:
    case S.Rfl{}:
      V.no2({S.step(S.Rwt{S.Rfl{}, P, f}, p, bk) == omap(FRwt{P, f}, S.step(S.Rfl{}, p, bk)) : Maybe<&2, S.Tm>}, nv)
    case S.Var{i}:
      rwt.go(S.step(S.Var{i}, p, bk), P, f)
    case S.Ref{r}:
      rwt.go(S.step(S.Ref{r}, p, bk), P, f)
    case S.Ann{y, z}:
      rwt.go(S.step(S.Ann{y, z}, p, bk), P, f)
    case S.Let{l, y, z}:
      rwt.go(S.step(S.Let{l, y, z}, p, bk), P, f)
    case S.Typ{y}:
      rwt.go(S.step(S.Typ{y}, p, bk), P, f)
    case S.Min{y, z}:
      rwt.go(S.step(S.Min{y, z}, p, bk), P, f)
    case S.All{l, y, z}:
      rwt.go(S.step(S.All{l, y, z}, p, bk), P, f)
    case S.Lam{l, y}:
      rwt.go(S.step(S.Lam{l, y}, p, bk), P, f)
    case S.Ap{l, y, z}:
      rwt.go(S.step(S.Ap{l, y, z}, p, bk), P, f)
    case S.Sig{l, y, z}:
      rwt.go(S.step(S.Sig{l, y, z}, p, bk), P, f)
    case S.Tup{l, y, z}:
      rwt.go(S.step(S.Tup{l, y, z}, p, bk), P, f)
    case S.Prj{y}:
      rwt.go(S.step(S.Prj{y}, p, bk), P, f)
    case S.Enu{ks}:
      rwt.go(S.step(S.Enu{ks}, p, bk), P, f)
    case S.Lab{l}:
      rwt.go(S.step(S.Lab{l}, p, bk), P, f)
    case S.Mat{l, y, z}:
      rwt.go(S.step(S.Mat{l, y, z}, p, bk), P, f)
    case S.Efq{}:
      rwt.go(S.step(S.Efq{}, p, bk), P, f)
    case S.Eql{y, z, o}:
      rwt.go(S.step(S.Eql{y, z, o}, p, bk), P, f)
    case S.Rwt{y, z, o}:
      rwt.go(S.step(S.Rwt{y, z, o}, p, bk), P, f)

def fr.step(+fr: Fr, +p: Bool, +bk: S.Book, +t: S.Tm, +ok: {fr.ok(fr, p, bk) == True{} : Bool}, +nv: {S.val(t, False{}, bk) == False{} : Bool}) -> {S.step(plug(fr, t), p, bk) == omap(fr, S.step(t, p, bk)) : Maybe<&2, S.Tm>}:
  match fr:
    case FApF{q, x}:
      apf.go(S.step(t, p, bk), S.val(t, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(x, p, bk), q, t, x, bk, nv)
    case FApX{q, f}:
      apx.go(S.step(f, p, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(t, False{}, bk))), S.step(t, p, bk), q, f, t, bk,
        V.val.stop(bk, p, f, G.and.r(S.q.live(q), S.val(f, False{}, bk), ok)),
        G.and.r(S.q.live(q), S.val(f, False{}, bk), ok),
        wx.yes(S.q.live(q), S.val(t, False{}, bk), G.and.l(S.q.live(q), S.val(f, False{}, bk), ok), nv))
    case FLet{q, f}:
      let.go(Bool.and(S.q.live(q), Bool.not(S.val(t, False{}, bk))), S.step(t, p, bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(t)), q, t, f,
        wx.yes(S.q.live(q), S.val(t, False{}, bk), ok, nv))
    case FTupA{q, b}:
      tupa.go(Bool.and(S.q.live(q), Bool.not(S.val(t, False{}, bk))), p, S.step(t, p, bk), S.step(b, p, bk), q, t, b,
        wx.yes(S.q.live(q), S.val(t, False{}, bk), G.and.l(S.q.live(q), Bool.not(p), ok), nv),
        not.t(p, G.and.r(S.q.live(q), Bool.not(p), ok)))
    case FTupB{q, a}:
      tupb.go(Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), p, S.step(a, p, bk), S.step(t, p, bk), q, a, t,
        V.nw(S.q.live(q), S.val(a, False{}, bk), ok))
    case FRwt{P, f}:
      rwt.step(p, bk, t, P, f, nv)
    case FMinA{b}:
      mina.go(S.step(t, p, bk), S.val(t, False{}, bk), S.step(b, p, bk), t, b, nv)
    case FMinB{a}:
      minb.go(S.step(a, p, bk), S.val(a, False{}, bk), S.step(t, p, bk), a, t, V.val.stop(bk, p, a, ok), ok, meet.no(bk, a, t, nv))

def next.map(fr: Fr, s: Maybe<&2, S.Tm>, -t: S.Tm) -> {S.next.go(False{}, omap(fr, s), plug(fr, t)) == plug(fr, S.next.go(False{}, s, t)) : S.Tm}:
  match s:
    case None{}:
      {==}
    case Some{u}:
      {==}

# So the frame's next term is the frame on its part's next.
def fr.next(+fr: Fr, +p: Bool, +bk: S.Book, +t: S.Tm, +ok: {fr.ok(fr, p, bk) == True{} : Bool}, +nv: {S.val(t, False{}, bk) == False{} : Bool}) -> {S.next(p, bk, plug(fr, t)) == plug(fr, S.next(p, bk, t)) : S.Tm}:
  %Equal.sym(Bool, S.val(plug(fr, t), False{}, bk), False{}, fr.nv(fr, p, bk, t, ok, nv)) : {S.next.go(_, S.step(plug(fr, t), p, bk), plug(fr, t)) == plug(fr, S.next(p, bk, t)) : S.Tm}
  %Equal.sym(Maybe<&2, S.Tm>, S.step(plug(fr, t), p, bk), omap(fr, S.step(t, p, bk)), fr.step(fr, p, bk, t, ok, nv)) : {S.next.go(False{}, _, plug(fr, t)) == plug(fr, S.next(p, bk, t)) : S.Tm}
  %Equal.sym(Bool, S.val(t, False{}, bk), False{}, nv) : {S.next.go(False{}, omap(fr, S.step(t, p, bk)), plug(fr, t)) == plug(fr, S.next.go(_, S.step(t, p, bk), t)) : S.Tm}
  next.map(fr, S.step(t, p, bk), t)

def mv.map(fr: Fr, s: Maybe<&2, S.Tm>) -> {S.moved.go(False{}, omap(fr, s)) == S.moved.go(False{}, s) : Nat}:
  match s:
    case None{}:
      {==}
    case Some{u}:
      {==}

# And it moves where its part does.
def fr.moved(+fr: Fr, +p: Bool, +bk: S.Book, +t: S.Tm, +ok: {fr.ok(fr, p, bk) == True{} : Bool}, +nv: {S.val(t, False{}, bk) == False{} : Bool}) -> {S.moved(p, bk, plug(fr, t)) == S.moved(p, bk, t) : Nat}:
  %Equal.sym(Bool, S.val(plug(fr, t), False{}, bk), False{}, fr.nv(fr, p, bk, t, ok, nv)) : {S.moved.go(_, S.step(plug(fr, t), p, bk)) == S.moved(p, bk, t) : Nat}
  %Equal.sym(Maybe<&2, S.Tm>, S.step(plug(fr, t), p, bk), omap(fr, S.step(t, p, bk)), fr.step(fr, p, bk, t, ok, nv)) : {S.moved.go(False{}, _) == S.moved(p, bk, t) : Nat}
  %Equal.sym(Bool, S.val(t, False{}, bk), False{}, nv) : {S.moved.go(False{}, omap(fr, S.step(t, p, bk))) == S.moved.go(_, S.step(t, p, bk)) : Nat}
  mv.map(fr, S.step(t, p, bk))

# Runs, on one lane
# -----------------

# Put together: the part runs to w in k steps and the frame on w to v in
# j: the frame on the part runs to v in k + j.
def comp.v(+fr: Fr, +bk: S.Book, +k: Nat, +j: Nat, +t: S.Tm, +w: S.Tm, +v: S.Tm, +ev: {S.val(t, False{}, bk) == True{} : Bool}, h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, h2: {S.eval(False{}, j, bk, plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(False{}, Nat.add(k, j), bk, plug(fr, t)) == Some{v} : Maybe<&2, S.Tm>}:
  %Equal.sym(S.Tm, t, w, val.ans(False{}, k, bk, t, w, ev, h1)) : {S.eval(False{}, Nat.add(k, j), bk, plug(fr, _)) == Some{v} : Maybe<&2, S.Tm>}
  F.fuel(False{}, j, k, bk, plug(fr, w), v, h2)

def comp(+fr: Fr, +bk: S.Book, k: Nat, +j: Nat, +t: S.Tm, +w: S.Tm, +v: S.Tm, +ok: {fr.ok(fr, False{}, bk) == True{} : Bool}, b: Bool, +eb: {S.val(t, False{}, bk) == b : Bool}, +h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(False{}, Nat.add(k, j), bk, plug(fr, t)) == Some{v} : Maybe<&2, S.Tm>}:
  match k b:
    case 0n True{}:
      comp.v(fr, bk, 0n, j, t, w, v, eb, h1, h2)
    case 0n False{}:
      done.no({S.eval(False{}, j, bk, plug(fr, t)) == Some{v} : Maybe<&2, S.Tm>}, S.val(t, False{}, bk), t, w, eb, h1)
    case 1n+m True{}:
      comp.v(fr, bk, 1n+m, j, t, w, v, eb, h1, h2)
    case 1n+m False{}:
      %Equal.sym(S.Tm, S.next(False{}, bk, plug(fr, t)), plug(fr, S.next(False{}, bk, t)), fr.next(fr, False{}, bk, t, ok, eb)) : {S.eval(False{}, Nat.add(m, j), bk, _) == Some{v} : Maybe<&2, S.Tm>}
      comp(fr, bk, m, j, S.next(False{}, bk, t), w, v, ok, S.val(S.next(False{}, bk, t), False{}, bk), {==}, h1, h2)

# Taken apart: a run of the frame on a part, in n steps, is the part's
# run to a value w in k and the frame's on w in j, with n = k + j.
type Dec<-bk: S.Book, -fr: Fr, -n: Nat, -t: S.Tm, -v: S.Tm> is Data:
  Dec{+w: S.Tm, +k: Nat, +j: Nat, +h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}, +en: {n == Nat.add(k, j) : Nat}}

def dec.s(-bk: S.Book, -fr: Fr, -m: Nat, -t: S.Tm, -v: S.Tm, d: Dec<bk, fr, m, S.next(False{}, bk, t), v>) -> Dec<bk, fr, 1n+m, t, v>:
  match d:
    case Dec{w, k, j, h1, h2, en}:
      Dec{w, 1n+k, j, h1, h2, N.cong.suc(m, Nat.add(k, j), en)}

def dec(+fr: Fr, +bk: S.Book, n: Nat, +t: S.Tm, +v: S.Tm, +ok: {fr.ok(fr, False{}, bk) == True{} : Bool}, b: Bool, +eb: {S.val(t, False{}, bk) == b : Bool}, +h: {S.eval(False{}, n, bk, plug(fr, t)) == Some{v} : Maybe<&2, S.Tm>}) -> Dec<bk, fr, n, t, v>:
  match n b:
    case 0n True{}:
      Dec{t, 0n, 0n, F.eval.val(False{}, 0n, bk, t, eb), h, {==}}
    case 0n False{}:
      done.no(Dec<bk, fr, 0n, t, v>, S.val(plug(fr, t), False{}, bk), plug(fr, t), v, fr.nv(fr, False{}, bk, t, ok, eb), h)
    case 1n+m True{}:
      Dec{t, 0n, 1n+m, F.eval.val(False{}, 0n, bk, t, eb), h, {==}}
    case 1n+m False{}:
      dec.s(bk, fr, m, t, v, dec(fr, bk, m, S.next(False{}, bk, t), v, ok, S.val(S.next(False{}, bk, t), False{}, bk), {==},
        (%fr.next(fr, False{}, bk, t, ok, eb) : {S.eval(False{}, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}; h)))

# The same of a part that is no value: its run takes a step at least.
type Dec1<-bk: S.Book, -fr: Fr, -m: Nat, -t: S.Tm, -v: S.Tm> is Data:
  Dec1{+w: S.Tm, +k: Nat, +j: Nat, +h1: {S.eval(False{}, 1n+k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}, +en: {m == Nat.add(k, j) : Nat}}

def dec1.k(+bk: S.Book, -fr: Fr, -m: Nat, +t: S.Tm, -v: S.Tm, +w: S.Tm, k: Nat, +j: Nat, nv: {S.val(t, False{}, bk) == False{} : Bool}, +h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}, +en: {1n+m == Nat.add(k, j) : Nat}) -> Dec1<bk, fr, m, t, v>:
  match k:
    case 0n:
      done.no(Dec1<bk, fr, m, t, v>, S.val(t, False{}, bk), t, w, nv, h1)
    case 1n+c:
      Dec1{w, c, j, h1, h2, N.inj.suc(m, Nat.add(c, j), en)}

def dec1.of(+bk: S.Book, -fr: Fr, -m: Nat, +t: S.Tm, -v: S.Tm, nv: {S.val(t, False{}, bk) == False{} : Bool}, d: Dec<bk, fr, 1n+m, t, v>) -> Dec1<bk, fr, m, t, v>:
  match d:
    case Dec{+w, +k, +j, +h1, +h2, +en}:
      dec1.k(bk, fr, m, t, v, w, k, j, nv, h1, h2, en)

def dec1(+fr: Fr, +bk: S.Book, +m: Nat, +t: S.Tm, +v: S.Tm, +ok: {fr.ok(fr, False{}, bk) == True{} : Bool}, +nv: {S.val(t, False{}, bk) == False{} : Bool}, +h: {S.eval(False{}, 1n+m, bk, plug(fr, t)) == Some{v} : Maybe<&2, S.Tm>}) -> Dec1<bk, fr, m, t, v>:
  dec1.of(bk, fr, m, t, v, nv, dec(fr, bk, 1n+m, t, v, ok, S.val(t, False{}, bk), {==}, h))
