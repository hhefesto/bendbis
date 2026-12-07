import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Closed.bend as Cl
import ./KEq.bend as E
import ./Fuel.bend as F
import ./Val.bend as V
import ./Frame.bend as R

# LAW (par answers): what one lane answers in n steps, every lane answers
# in n rounds.
# LAW (par sound): and what every lane answers, one lane answers, given
# steps enough.
#
# A round is a step, but for a live pair whose first field is no value:
# there both fields step (tup.pn). So of a term t, by induction on t:
#
# - one: where one lane answers t in 1 + m steps, it answers t's next
#   term by a round in m. In a frame (Frame.bend) the run comes apart, the
#   part's run is a step shorter by induction, and the run goes together
#   again; in a pair the second field's run is no longer (weak).
# - back: where one lane answers t's next term by a round, it answers t.
#
# Then each law is an induction on the number of rounds.

# One step, on one lane and on every lane
# ---------------------------------------

# A value on an argument that is a value, or dead, fires.
def ap.fire(sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, -sx: Maybe<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -bk: S.Book, esf: {sf == None{} : Maybe<&2, S.Tm>}, evf: {vf == True{} : Bool}, ewx: {wx == False{} : Bool}) -> {S.step.ap(sf, vf, wx, sx, q, f, x, bk) == S.fire(f, q, x, bk) : Maybe<&2, S.Tm>}:
  %Equal.sym(Maybe<&2, S.Tm>, sf, None{}, esf) : {S.step.ap(_, vf, wx, sx, q, f, x, bk) == S.fire(f, q, x, bk) : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, vf, True{}, evf) : {S.step.ap(None{}, _, wx, sx, q, f, x, bk) == S.fire(f, q, x, bk) : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, wx, False{}, ewx) : {S.step.ap(None{}, True{}, _, sx, q, f, x, bk) == S.fire(f, q, x, bk) : Maybe<&2, S.Tm>}
  {==}

def ap.same(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +evf: {S.val(f, False{}, bk) == True{} : Bool}, +eo: {Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)) == True{} : Bool}) -> {S.step(S.Ap{q, f, x}, False{}, bk) == S.step(S.Ap{q, f, x}, True{}, bk) : Maybe<&2, S.Tm>}:
  Equal.trans(Maybe<&2, S.Tm>, S.step(S.Ap{q, f, x}, False{}, bk), S.fire(f, q, x, bk), S.step(S.Ap{q, f, x}, True{}, bk),
    ap.fire(S.step(f, False{}, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(x, False{}, bk), q, f, x, bk, V.val.stop(bk, False{}, f, evf), evf, V.nw(S.q.live(q), S.val(x, False{}, bk), eo)),
    Equal.sym(Maybe<&2, S.Tm>, S.step(S.Ap{q, f, x}, True{}, bk), S.fire(f, q, x, bk),
      ap.fire(S.step(f, True{}, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(x, True{}, bk), q, f, x, bk, V.val.stop(bk, True{}, f, evf), evf, V.nw(S.q.live(q), S.val(x, False{}, bk), eo))))

def let.same.go(wv: Bool, -s1: Maybe<&2, S.Tm>, -s2: Maybe<&2, S.Tm>, -c: Bool, -q: S.Q, -v: S.Tm, -f: S.Tm, e: {wv == False{} : Bool}) -> {S.step.let(wv, s1, c, q, v, f) == S.step.let(wv, s2, c, q, v, f) : Maybe<&2, S.Tm>}:
  match wv:
    case True{}:
      V.no2({S.step.let(True{}, s1, c, q, v, f) == S.step.let(True{}, s2, c, q, v, f) : Maybe<&2, S.Tm>}, e)
    case False{}:
      {==}

def let.same(+bk: S.Book, +q: S.Q, +v: S.Tm, +f: S.Tm, eo: {Bool.or(Bool.not(S.q.live(q)), S.val(v, False{}, bk)) == True{} : Bool}) -> {S.step(S.Let{q, v, f}, False{}, bk) == S.step(S.Let{q, v, f}, True{}, bk) : Maybe<&2, S.Tm>}:
  let.same.go(Bool.and(S.q.live(q), Bool.not(S.val(v, False{}, bk))), S.step(v, False{}, bk), S.step(v, True{}, bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), q, v, f, V.nw(S.q.live(q), S.val(v, False{}, bk), eo))

def tup.same(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +eo: {Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk)) == True{} : Bool}, +evb: {S.val(b, False{}, bk) == True{} : Bool}) -> {S.step(S.Tup{q, a, b}, False{}, bk) == S.step(S.Tup{q, a, b}, True{}, bk) : Maybe<&2, S.Tm>}:
  Equal.trans(Maybe<&2, S.Tm>, S.step(S.Tup{q, a, b}, False{}, bk), None{}, S.step(S.Tup{q, a, b}, True{}, bk),
    V.tup.stop.go(Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), False{}, S.step(a, False{}, bk), S.step(b, False{}, bk), q, a, b, V.nw(S.q.live(q), S.val(a, False{}, bk), eo), V.val.stop(bk, False{}, b, evb)),
    Equal.sym(Maybe<&2, S.Tm>, S.step(S.Tup{q, a, b}, True{}, bk), None{},
      V.tup.stop.go(Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), True{}, S.step(a, True{}, bk), S.step(b, True{}, bk), q, a, b, V.nw(S.q.live(q), S.val(a, False{}, bk), eo), V.val.stop(bk, True{}, b, evb))))

def rwt.same.go(s1: Maybe<&2, S.Tm>, s2: Maybe<&2, S.Tm>, -P: S.Tm, -f: S.Tm, e1: {s1 == None{} : Maybe<&2, S.Tm>}, e2: {s2 == None{} : Maybe<&2, S.Tm>}) -> {S.step.rwt(s1, P, f) == S.step.rwt(s2, P, f) : Maybe<&2, S.Tm>}:
  %Equal.sym(Maybe<&2, S.Tm>, s1, None{}, e1) : {S.step.rwt(_, P, f) == S.step.rwt(s2, P, f) : Maybe<&2, S.Tm>}
  %Equal.sym(Maybe<&2, S.Tm>, s2, None{}, e2) : {S.step.rwt(None{}, P, f) == S.step.rwt(_, P, f) : Maybe<&2, S.Tm>}
  {==}

def rwt.same(+bk: S.Book, +t: S.Tm, -P: S.Tm, -f: S.Tm, +ev: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.step(S.Rwt{t, P, f}, False{}, bk) == S.step(S.Rwt{t, P, f}, True{}, bk) : Maybe<&2, S.Tm>}:
  match t:
    case S.Rfl{}:
      {==}
    case S.Var{i}:
      rwt.same.go(S.step(S.Var{i}, False{}, bk), S.step(S.Var{i}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Var{i}, ev), V.val.stop(bk, True{}, S.Var{i}, ev))
    case S.Ref{r}:
      rwt.same.go(S.step(S.Ref{r}, False{}, bk), S.step(S.Ref{r}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Ref{r}, ev), V.val.stop(bk, True{}, S.Ref{r}, ev))
    case S.Ann{y, z}:
      rwt.same.go(S.step(S.Ann{y, z}, False{}, bk), S.step(S.Ann{y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Ann{y, z}, ev), V.val.stop(bk, True{}, S.Ann{y, z}, ev))
    case S.Let{l, y, z}:
      rwt.same.go(S.step(S.Let{l, y, z}, False{}, bk), S.step(S.Let{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Let{l, y, z}, ev), V.val.stop(bk, True{}, S.Let{l, y, z}, ev))
    case S.Typ{y}:
      rwt.same.go(S.step(S.Typ{y}, False{}, bk), S.step(S.Typ{y}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Typ{y}, ev), V.val.stop(bk, True{}, S.Typ{y}, ev))
    case S.Min{y, z}:
      rwt.same.go(S.step(S.Min{y, z}, False{}, bk), S.step(S.Min{y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Min{y, z}, ev), V.val.stop(bk, True{}, S.Min{y, z}, ev))
    case S.All{l, y, z}:
      rwt.same.go(S.step(S.All{l, y, z}, False{}, bk), S.step(S.All{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.All{l, y, z}, ev), V.val.stop(bk, True{}, S.All{l, y, z}, ev))
    case S.Lam{l, y}:
      rwt.same.go(S.step(S.Lam{l, y}, False{}, bk), S.step(S.Lam{l, y}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Lam{l, y}, ev), V.val.stop(bk, True{}, S.Lam{l, y}, ev))
    case S.Ap{l, y, z}:
      rwt.same.go(S.step(S.Ap{l, y, z}, False{}, bk), S.step(S.Ap{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Ap{l, y, z}, ev), V.val.stop(bk, True{}, S.Ap{l, y, z}, ev))
    case S.Sig{l, y, z}:
      rwt.same.go(S.step(S.Sig{l, y, z}, False{}, bk), S.step(S.Sig{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Sig{l, y, z}, ev), V.val.stop(bk, True{}, S.Sig{l, y, z}, ev))
    case S.Tup{l, y, z}:
      rwt.same.go(S.step(S.Tup{l, y, z}, False{}, bk), S.step(S.Tup{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Tup{l, y, z}, ev), V.val.stop(bk, True{}, S.Tup{l, y, z}, ev))
    case S.Prj{y}:
      rwt.same.go(S.step(S.Prj{y}, False{}, bk), S.step(S.Prj{y}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Prj{y}, ev), V.val.stop(bk, True{}, S.Prj{y}, ev))
    case S.Enu{ks}:
      rwt.same.go(S.step(S.Enu{ks}, False{}, bk), S.step(S.Enu{ks}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Enu{ks}, ev), V.val.stop(bk, True{}, S.Enu{ks}, ev))
    case S.Lab{l}:
      rwt.same.go(S.step(S.Lab{l}, False{}, bk), S.step(S.Lab{l}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Lab{l}, ev), V.val.stop(bk, True{}, S.Lab{l}, ev))
    case S.Mat{l, y, z}:
      rwt.same.go(S.step(S.Mat{l, y, z}, False{}, bk), S.step(S.Mat{l, y, z}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Mat{l, y, z}, ev), V.val.stop(bk, True{}, S.Mat{l, y, z}, ev))
    case S.Efq{}:
      rwt.same.go(S.step(S.Efq{}, False{}, bk), S.step(S.Efq{}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Efq{}, ev), V.val.stop(bk, True{}, S.Efq{}, ev))
    case S.Eql{y, z, o}:
      rwt.same.go(S.step(S.Eql{y, z, o}, False{}, bk), S.step(S.Eql{y, z, o}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Eql{y, z, o}, ev), V.val.stop(bk, True{}, S.Eql{y, z, o}, ev))
    case S.Rwt{y, z, o}:
      rwt.same.go(S.step(S.Rwt{y, z, o}, False{}, bk), S.step(S.Rwt{y, z, o}, True{}, bk), P, f, V.val.stop(bk, False{}, S.Rwt{y, z, o}, ev), V.val.stop(bk, True{}, S.Rwt{y, z, o}, ev))

def min.meet(sa: Maybe<&2, S.Tm>, va: Bool, sb: Maybe<&2, S.Tm>, -a: S.Tm, -b: S.Tm, esa: {sa == None{} : Maybe<&2, S.Tm>}, eva: {va == True{} : Bool}, esb: {sb == None{} : Maybe<&2, S.Tm>}) -> {S.step.min(sa, va, sb, a, b) == S.meet(a, b) : Maybe<&2, S.Tm>}:
  %Equal.sym(Maybe<&2, S.Tm>, sa, None{}, esa) : {S.step.min(_, va, sb, a, b) == S.meet(a, b) : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, va, True{}, eva) : {S.step.min(None{}, _, sb, a, b) == S.meet(a, b) : Maybe<&2, S.Tm>}
  %Equal.sym(Maybe<&2, S.Tm>, sb, None{}, esb) : {S.step.min(None{}, True{}, _, a, b) == S.meet(a, b) : Maybe<&2, S.Tm>}
  {==}

def min.same(+bk: S.Book, +a: S.Tm, +b: S.Tm, +eva: {S.val(a, False{}, bk) == True{} : Bool}, +evb: {S.val(b, False{}, bk) == True{} : Bool}) -> {S.step(S.Min{a, b}, False{}, bk) == S.step(S.Min{a, b}, True{}, bk) : Maybe<&2, S.Tm>}:
  Equal.trans(Maybe<&2, S.Tm>, S.step(S.Min{a, b}, False{}, bk), S.meet(a, b), S.step(S.Min{a, b}, True{}, bk),
    min.meet(S.step(a, False{}, bk), S.val(a, False{}, bk), S.step(b, False{}, bk), a, b, V.val.stop(bk, False{}, a, eva), eva, V.val.stop(bk, False{}, b, evb)),
    Equal.sym(Maybe<&2, S.Tm>, S.step(S.Min{a, b}, True{}, bk), S.meet(a, b),
      min.meet(S.step(a, True{}, bk), S.val(a, False{}, bk), S.step(b, True{}, bk), a, b, V.val.stop(bk, True{}, a, eva), eva, V.val.stop(bk, True{}, b, evb))))

# On every lane a live pair whose first field is no value steps both its
# fields: its next term is the pair of their next terms.
def tup.pn.end(sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, vb: Bool, -q: S.Q, -a: S.Tm, -b: S.Tm, hb: {vb == True{} : Bool} -> {sb == None{} : Maybe<&2, S.Tm>}) -> {S.next.go(False{}, S.step.tup(True{}, True{}, sa, sb, q, a, b), S.Tup{q, a, b}) == S.Tup{q, S.next.go(False{}, sa, a), S.next.go(vb, sb, b)} : S.Tm}:
  match sa sb vb:
    case None{} None{} True{}:
      {==}
    case None{} None{} False{}:
      {==}
    case None{} Some{d} True{}:
      R.some.no({S.Tup{q, a, d} == S.Tup{q, a, b} : S.Tm}, d, hb({==}))
    case None{} Some{d} False{}:
      {==}
    case Some{c} None{} True{}:
      {==}
    case Some{c} None{} False{}:
      {==}
    case Some{c} Some{d} True{}:
      R.some.no({S.Tup{q, c, d} == S.Tup{q, c, b} : S.Tm}, d, hb({==}))
    case Some{c} Some{d} False{}:
      {==}

def tup.pn.go(vt: Bool, wa: Bool, sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, va: Bool, vb: Bool, -q: S.Q, -a: S.Tm, -b: S.Tm, evt: {vt == False{} : Bool}, ewa: {wa == True{} : Bool}, eva: {va == False{} : Bool}, hb: {vb == True{} : Bool} -> {sb == None{} : Maybe<&2, S.Tm>}) -> {S.next.go(vt, S.step.tup(wa, True{}, sa, sb, q, a, b), S.Tup{q, a, b}) == S.Tup{q, S.next.go(va, sa, a), S.next.go(vb, sb, b)} : S.Tm}:
  %Equal.sym(Bool, vt, False{}, evt) : {S.next.go(_, S.step.tup(wa, True{}, sa, sb, q, a, b), S.Tup{q, a, b}) == S.Tup{q, S.next.go(va, sa, a), S.next.go(vb, sb, b)} : S.Tm}
  %Equal.sym(Bool, wa, True{}, ewa) : {S.next.go(False{}, S.step.tup(_, True{}, sa, sb, q, a, b), S.Tup{q, a, b}) == S.Tup{q, S.next.go(va, sa, a), S.next.go(vb, sb, b)} : S.Tm}
  %Equal.sym(Bool, va, False{}, eva) : {S.next.go(False{}, S.step.tup(True{}, True{}, sa, sb, q, a, b), S.Tup{q, a, b}) == S.Tup{q, S.next.go(_, sa, a), S.next.go(vb, sb, b)} : S.Tm}
  tup.pn.end(sa, sb, vb, q, a, b, hb)

def tup.pn(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, +nva: {S.val(a, False{}, bk) == False{} : Bool}) -> {S.next(True{}, bk, S.Tup{q, a, b}) == S.Tup{q, S.next(True{}, bk, a), S.next(True{}, bk, b)} : S.Tm}:
  tup.pn.go(S.val(S.Tup{q, a, b}, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), S.step(a, True{}, bk), S.step(b, True{}, bk), S.val(a, False{}, bk), S.val(b, False{}, bk), q, a, b,
    R.fr.nv(R.FTupA{q, b}, False{}, bk, a, Cl.and.i(S.q.live(q), Bool.not(False{}), elq, {==}), nva),
    R.wx.yes(S.q.live(q), S.val(a, False{}, bk), elq, nva),
    nva,
    e => V.val.stop(bk, True{}, b, e))

# One lane to every lane
# ----------------------

# The claim of a term t: its run on one lane is a step shorter after a
# round; and, weaker, no longer.
def One(bk: S.Book, t: S.Tm) -> Type:
  @k: Nat -> @w: S.Tm -> {S.eval(False{}, 1n+k, bk, t) == Some{w} : Maybe<&2, S.Tm>} -> {S.eval(False{}, k, bk, S.next(True{}, bk, t)) == Some{w} : Maybe<&2, S.Tm>}

def Weak(bk: S.Book, t: S.Tm) -> Type:
  @k: Nat -> @w: S.Tm -> {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>} -> {S.eval(False{}, k, bk, S.next(True{}, bk, t)) == Some{w} : Maybe<&2, S.Tm>}

def weak(+bk: S.Book, +t: S.Tm, +k: Nat, +w: S.Tm, +h: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, ih: One(bk, t)) -> {S.eval(False{}, k, bk, S.next(True{}, bk, t)) == Some{w} : Maybe<&2, S.Tm>}:
  match k:
    case 0n:
      %Equal.sym(Bool, S.val(t, False{}, bk), True{}, R.done.val(S.val(t, False{}, bk), t, w, h)) : {S.eval(False{}, 0n, bk, S.next.go(_, S.step(t, True{}, bk), t)) == Some{w} : Maybe<&2, S.Tm>}
      h
    case 1n+c:
      F.fuel(False{}, c, 1n, bk, S.next(True{}, bk, t), w, ih(c, w, h))

# Where the step is the same on one lane and on every lane.
def par.same(-bk: S.Book, -t: S.Tm, -m: Nat, -v: S.Tm, h: {S.eval(False{}, 1n+m, bk, t) == Some{v} : Maybe<&2, S.Tm>}, es: {S.step(t, False{}, bk) == S.step(t, True{}, bk) : Maybe<&2, S.Tm>}) -> {S.eval(False{}, m, bk, S.next(True{}, bk, t)) == Some{v} : Maybe<&2, S.Tm>}:
  %es : {S.eval(False{}, m, bk, S.next.go(S.val(t, False{}, bk), _, t)) == Some{v} : Maybe<&2, S.Tm>}
  h

# In a frame.
def par.ctx.go(+fr: R.Fr, +bk: S.Book, +s: S.Tm, -m: Nat, +v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, d: R.Dec1<bk, fr, m, s, v>, ih: One(bk, s)) -> {S.eval(False{}, m, bk, R.plug(fr, S.next(True{}, bk, s))) == Some{v} : Maybe<&2, S.Tm>}:
  match d:
    case R.Dec1{+w, +k, +j, +h1, +h2, +en}:
      %Equal.sym(Nat, m, Nat.add(k, j), en) : {S.eval(False{}, _, bk, R.plug(fr, S.next(True{}, bk, s))) == Some{v} : Maybe<&2, S.Tm>}
      R.comp(fr, bk, k, j, S.next(True{}, bk, s), w, v, ok, S.val(S.next(True{}, bk, s), False{}, bk), {==}, ih(k, w, h1), h2)

def par.ctx(+fr: R.Fr, +bk: S.Book, +s: S.Tm, +m: Nat, +v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, +okp: {R.fr.ok(fr, True{}, bk) == True{} : Bool}, +nv: {S.val(s, False{}, bk) == False{} : Bool}, +h: {S.eval(False{}, 1n+m, bk, R.plug(fr, s)) == Some{v} : Maybe<&2, S.Tm>}, ih: One(bk, s)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, R.plug(fr, s))) == Some{v} : Maybe<&2, S.Tm>}:
  %Equal.sym(S.Tm, S.next(True{}, bk, R.plug(fr, s)), R.plug(fr, S.next(True{}, bk, s)), R.fr.next(fr, True{}, bk, s, okp, nv)) : {S.eval(False{}, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}
  par.ctx.go(fr, bk, s, m, v, ok, R.dec1(fr, bk, m, s, v, ok, nv, h), ih)

# In a live pair whose first field is no value.
def par.tup.b(+bk: S.Book, +q: S.Q, +w: S.Tm, +b: S.Tm, -j: Nat, +v: S.Tm, +okb: {Bool.or(Bool.not(S.q.live(q)), S.val(w, False{}, bk)) == True{} : Bool}, d: R.Dec<bk, R.FTupB{q, w}, j, b, v>, ihb: Weak(bk, b)) -> {S.eval(False{}, j, bk, S.Tup{q, w, S.next(True{}, bk, b)}) == Some{v} : Maybe<&2, S.Tm>}:
  match d:
    case R.Dec{+u, +k, +c, +h1, +h2, +en}:
      %Equal.sym(Nat, j, Nat.add(k, c), en) : {S.eval(False{}, _, bk, S.Tup{q, w, S.next(True{}, bk, b)}) == Some{v} : Maybe<&2, S.Tm>}
      R.comp(R.FTupB{q, w}, bk, k, c, S.next(True{}, bk, b), u, v, okb, S.val(S.next(True{}, bk, b), False{}, bk), {==}, ihb(k, u, h1), h2)

def par.tup.a(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, -m: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, d: R.Dec1<bk, R.FTupA{q, b}, m, a, v>, iha: One(bk, a), ihb: Weak(bk, b)) -> {S.eval(False{}, m, bk, S.Tup{q, S.next(True{}, bk, a), S.next(True{}, bk, b)}) == Some{v} : Maybe<&2, S.Tm>}:
  match d:
    case R.Dec1{+w, +k, +j, +h1, +h2, +en}:
      %Equal.sym(Nat, m, Nat.add(k, j), en) : {S.eval(False{}, _, bk, S.Tup{q, S.next(True{}, bk, a), S.next(True{}, bk, b)}) == Some{v} : Maybe<&2, S.Tm>}
      R.comp(R.FTupA{q, S.next(True{}, bk, b)}, bk, k, j, S.next(True{}, bk, a), w, v, Cl.and.i(S.q.live(q), Bool.not(False{}), elq, {==}), S.val(S.next(True{}, bk, a), False{}, bk), {==}, iha(k, w, h1),
        par.tup.b(bk, q, w, b, j, v, R.or.r(Bool.not(S.q.live(q)), S.val(w, False{}, bk), R.ans.val(False{}, 1n+k, bk, a, w, h1)),
          R.dec(R.FTupB{q, w}, bk, j, b, v, R.or.r(Bool.not(S.q.live(q)), S.val(w, False{}, bk), R.ans.val(False{}, 1n+k, bk, a, w, h1)), S.val(b, False{}, bk), {==}, h2), ihb))

def par.tup(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, +nva: {S.val(a, False{}, bk) == False{} : Bool}, +h: {S.eval(False{}, 1n+m, bk, S.Tup{q, a, b}) == Some{v} : Maybe<&2, S.Tm>}, iha: One(bk, a), ihb: Weak(bk, b)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Tup{q, a, b})) == Some{v} : Maybe<&2, S.Tm>}:
  %Equal.sym(S.Tm, S.next(True{}, bk, S.Tup{q, a, b}), S.Tup{q, S.next(True{}, bk, a), S.next(True{}, bk, b)}, tup.pn(bk, q, a, b, elq, nva)) : {S.eval(False{}, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}
  par.tup.a(bk, q, a, b, m, v, elq, R.dec1(R.FTupA{q, b}, bk, m, a, v, Cl.and.i(S.q.live(q), Bool.not(False{}), elq, {==}), nva, h), iha, ihb)

# Form by form.
def par.ap(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, S.Ap{q, f, x}) == Some{v} : Maybe<&2, S.Tm>}, vf: Bool, lq: Bool, vx: Bool, +evf: {S.val(f, False{}, bk) == vf : Bool}, +elq: {S.q.live(q) == lq : Bool}, +evx: {S.val(x, False{}, bk) == vx : Bool}, ihf: One(bk, f), ihx: One(bk, x)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Ap{q, f, x})) == Some{v} : Maybe<&2, S.Tm>}:
  match vf lq vx:
    case False{} lv xv:
      par.ctx(R.FApF{q, x}, bk, f, m, v, {==}, {==}, evf, h, ihf)
    case True{} False{} xv:
      par.same(bk, S.Ap{q, f, x}, m, v, h, ap.same(bk, q, f, x, evf, R.or.dead(S.q.live(q), S.val(x, False{}, bk), elq)))
    case True{} True{} False{}:
      par.ctx(R.FApX{q, f}, bk, x, m, v, Cl.and.i(S.q.live(q), S.val(f, False{}, bk), elq, evf), Cl.and.i(S.q.live(q), S.val(f, False{}, bk), elq, evf), evx, h, ihx)
    case True{} True{} True{}:
      par.same(bk, S.Ap{q, f, x}, m, v, h, ap.same(bk, q, f, x, evf, R.or.r(Bool.not(S.q.live(q)), S.val(x, False{}, bk), evx)))

def par.let(+bk: S.Book, +q: S.Q, +x: S.Tm, +f: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, S.Let{q, x, f}) == Some{v} : Maybe<&2, S.Tm>}, lq: Bool, vx: Bool, +elq: {S.q.live(q) == lq : Bool}, +evx: {S.val(x, False{}, bk) == vx : Bool}, ihx: One(bk, x)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Let{q, x, f})) == Some{v} : Maybe<&2, S.Tm>}:
  match lq vx:
    case False{} xv:
      par.same(bk, S.Let{q, x, f}, m, v, h, let.same(bk, q, x, f, R.or.dead(S.q.live(q), S.val(x, False{}, bk), elq)))
    case True{} False{}:
      par.ctx(R.FLet{q, f}, bk, x, m, v, elq, elq, evx, h, ihx)
    case True{} True{}:
      par.same(bk, S.Let{q, x, f}, m, v, h, let.same(bk, q, x, f, R.or.r(Bool.not(S.q.live(q)), S.val(x, False{}, bk), evx)))

def par.tp(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, S.Tup{q, a, b}) == Some{v} : Maybe<&2, S.Tm>}, lq: Bool, va: Bool, vb: Bool, +elq: {S.q.live(q) == lq : Bool}, +eva: {S.val(a, False{}, bk) == va : Bool}, +evb: {S.val(b, False{}, bk) == vb : Bool}, iha: One(bk, a), ihb: One(bk, b)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Tup{q, a, b})) == Some{v} : Maybe<&2, S.Tm>}:
  match lq va vb:
    case False{} av False{}:
      par.ctx(R.FTupB{q, a}, bk, b, m, v, R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), evb, h, ihb)
    case False{} av True{}:
      par.same(bk, S.Tup{q, a, b}, m, v, h, tup.same(bk, q, a, b, R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), evb))
    case True{} False{} bv:
      par.tup(bk, q, a, b, m, v, elq, eva, h, iha, c => w => g => weak(bk, b, c, w, g, ihb))
    case True{} True{} False{}:
      par.ctx(R.FTupB{q, a}, bk, b, m, v, R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), evb, h, ihb)
    case True{} True{} True{}:
      par.same(bk, S.Tup{q, a, b}, m, v, h, tup.same(bk, q, a, b, R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), evb))

def par.rwt(+bk: S.Book, +a: S.Tm, +P: S.Tm, +f: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, S.Rwt{a, P, f}) == Some{v} : Maybe<&2, S.Tm>}, va: Bool, +eva: {S.val(a, False{}, bk) == va : Bool}, iha: One(bk, a)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Rwt{a, P, f})) == Some{v} : Maybe<&2, S.Tm>}:
  match va:
    case False{}:
      par.ctx(R.FRwt{P, f}, bk, a, m, v, {==}, {==}, eva, h, iha)
    case True{}:
      par.same(bk, S.Rwt{a, P, f}, m, v, h, rwt.same(bk, a, P, f, eva))

def par.min(+bk: S.Book, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, S.Min{a, b}) == Some{v} : Maybe<&2, S.Tm>}, va: Bool, vb: Bool, +eva: {S.val(a, False{}, bk) == va : Bool}, +evb: {S.val(b, False{}, bk) == vb : Bool}, iha: One(bk, a), ihb: One(bk, b)) -> {S.eval(False{}, m, bk, S.next(True{}, bk, S.Min{a, b})) == Some{v} : Maybe<&2, S.Tm>}:
  match va vb:
    case False{} bv:
      par.ctx(R.FMinA{b}, bk, a, m, v, {==}, {==}, eva, h, iha)
    case True{} False{}:
      par.ctx(R.FMinB{a}, bk, b, m, v, eva, eva, evb, h, ihb)
    case True{} True{}:
      par.same(bk, S.Min{a, b}, m, v, h, min.same(bk, a, b, eva, evb))

# A round in place of a step: the run on one lane is a step shorter.
def par.one(+bk: S.Book, +t: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, 1n+m, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(False{}, m, bk, S.next(True{}, bk, t)) == Some{v} : Maybe<&2, S.Tm>}:
  match t:
    case S.Ap{l, y, z}:
      par.ap(bk, l, y, z, m, v, h, S.val(y, False{}, bk), S.q.live(l), S.val(z, False{}, bk), {==}, {==}, {==}, c => w => g => par.one(bk, y, c, w, g), c => w => g => par.one(bk, z, c, w, g))
    case S.Let{l, y, z}:
      par.let(bk, l, y, z, m, v, h, S.q.live(l), S.val(y, False{}, bk), {==}, {==}, c => w => g => par.one(bk, y, c, w, g))
    case S.Tup{l, y, z}:
      par.tp(bk, l, y, z, m, v, h, S.q.live(l), S.val(y, False{}, bk), S.val(z, False{}, bk), {==}, {==}, {==}, c => w => g => par.one(bk, y, c, w, g), c => w => g => par.one(bk, z, c, w, g))
    case S.Rwt{y, z, o}:
      par.rwt(bk, y, z, o, m, v, h, S.val(y, False{}, bk), {==}, c => w => g => par.one(bk, y, c, w, g))
    case S.Min{y, z}:
      par.min(bk, y, z, m, v, h, S.val(y, False{}, bk), S.val(z, False{}, bk), {==}, {==}, c => w => g => par.one(bk, y, c, w, g), c => w => g => par.one(bk, z, c, w, g))
    case S.Var{i}:
      par.same(bk, S.Var{i}, m, v, h, {==})
    case S.Ref{r}:
      par.same(bk, S.Ref{r}, m, v, h, {==})
    case S.Ann{y, z}:
      par.same(bk, S.Ann{y, z}, m, v, h, {==})
    case S.Typ{y}:
      par.same(bk, S.Typ{y}, m, v, h, {==})
    case S.All{l, y, z}:
      par.same(bk, S.All{l, y, z}, m, v, h, {==})
    case S.Lam{l, y}:
      par.same(bk, S.Lam{l, y}, m, v, h, {==})
    case S.Sig{l, y, z}:
      par.same(bk, S.Sig{l, y, z}, m, v, h, {==})
    case S.Prj{y}:
      par.same(bk, S.Prj{y}, m, v, h, {==})
    case S.Enu{ks}:
      par.same(bk, S.Enu{ks}, m, v, h, {==})
    case S.Lab{l}:
      par.same(bk, S.Lab{l}, m, v, h, {==})
    case S.Mat{l, y, z}:
      par.same(bk, S.Mat{l, y, z}, m, v, h, {==})
    case S.Efq{}:
      par.same(bk, S.Efq{}, m, v, h, {==})
    case S.Eql{y, z, o}:
      par.same(bk, S.Eql{y, z, o}, m, v, h, {==})
    case S.Rfl{}:
      par.same(bk, S.Rfl{}, m, v, h, {==})

# LAW (par answers).
def par_answers(+n: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, +h: {S.eval(False{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(True{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match n:
    case 0n:
      h
    case 1n+m:
      par_answers(m, bk, S.next(True{}, bk, t), v, par.one(bk, t, m, v, h))

# Every lane back to one lane
# ---------------------------

# The claim of a term t: an answer of its next term by a round, on one
# lane, is an answer of t, in some number of steps.
type Ans<-bk: S.Book, -t: S.Tm, -w: S.Tm> is Data:
  Ans{+c: Nat, +g: {S.eval(False{}, c, bk, t) == Some{w} : Maybe<&2, S.Tm>}}

def Back(bk: S.Book, t: S.Tm) -> Type:
  @k: Nat -> @w: S.Tm -> {S.eval(False{}, k, bk, S.next(True{}, bk, t)) == Some{w} : Maybe<&2, S.Tm>} -> Ans<bk, t, w>

def back.same(-bk: S.Book, -t: S.Tm, +m: Nat, -v: S.Tm, h: {S.eval(False{}, m, bk, S.next(True{}, bk, t)) == Some{v} : Maybe<&2, S.Tm>}, es: {S.step(t, False{}, bk) == S.step(t, True{}, bk) : Maybe<&2, S.Tm>}) -> Ans<bk, t, v>:
  Ans{1n+m, (%Equal.sym(Maybe<&2, S.Tm>, S.step(t, False{}, bk), S.step(t, True{}, bk), es) : {S.eval(False{}, m, bk, S.next.go(S.val(t, False{}, bk), _, t)) == Some{v} : Maybe<&2, S.Tm>}; h)}

def back.ctx.e(+fr: R.Fr, +bk: S.Book, +s: S.Tm, +j: Nat, +w: S.Tm, +v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, +h2: {S.eval(False{}, j, bk, R.plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}, r: Ans<bk, s, w>) -> Ans<bk, R.plug(fr, s), v>:
  match r:
    case Ans{+c, +g}:
      Ans{Nat.add(c, j), R.comp(fr, bk, c, j, s, w, v, ok, S.val(s, False{}, bk), {==}, g, h2)}

def back.ctx.d(+fr: R.Fr, +bk: S.Book, +s: S.Tm, -m: Nat, +v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, d: R.Dec<bk, fr, m, S.next(True{}, bk, s), v>, ih: Back(bk, s)) -> Ans<bk, R.plug(fr, s), v>:
  match d:
    case R.Dec{+w, +k, +j, +h1, +h2, +en}:
      back.ctx.e(fr, bk, s, j, w, v, ok, h2, ih(k, w, h1))

def back.ctx(+fr: R.Fr, +bk: S.Book, +s: S.Tm, +m: Nat, +v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, +okp: {R.fr.ok(fr, True{}, bk) == True{} : Bool}, +nv: {S.val(s, False{}, bk) == False{} : Bool}, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, R.plug(fr, s))) == Some{v} : Maybe<&2, S.Tm>}, ih: Back(bk, s)) -> Ans<bk, R.plug(fr, s), v>:
  back.ctx.d(fr, bk, s, m, v, ok, R.dec(fr, bk, m, S.next(True{}, bk, s), v, ok, S.val(S.next(True{}, bk, s), False{}, bk), {==},
    (%R.fr.next(fr, True{}, bk, s, okp, nv) : {S.eval(False{}, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}; h)), ih)

def back.tup.c(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +wa: S.Tm, +wb: S.Tm, +j: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, +okb: {Bool.or(Bool.not(S.q.live(q)), S.val(wa, False{}, bk)) == True{} : Bool}, +g2: {S.eval(False{}, j, bk, S.Tup{q, wa, wb}) == Some{v} : Maybe<&2, S.Tm>}, ra: Ans<bk, a, wa>, rb: Ans<bk, b, wb>) -> Ans<bk, S.Tup{q, a, b}, v>:
  match ra rb:
    case Ans{+ka, +ga} Ans{+kb, +gb}:
      Ans{Nat.add(ka, Nat.add(kb, j)), R.comp(R.FTupA{q, b}, bk, ka, Nat.add(kb, j), a, wa, v, Cl.and.i(S.q.live(q), Bool.not(False{}), elq, {==}), S.val(a, False{}, bk), {==}, ga,
        R.comp(R.FTupB{q, wa}, bk, kb, j, b, wb, v, okb, S.val(b, False{}, bk), {==}, gb, g2))}

def back.tup.b(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +wa: S.Tm, -j: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, +okb: {Bool.or(Bool.not(S.q.live(q)), S.val(wa, False{}, bk)) == True{} : Bool}, ra: Ans<bk, a, wa>, d: R.Dec<bk, R.FTupB{q, wa}, j, S.next(True{}, bk, b), v>, ihb: Back(bk, b)) -> Ans<bk, S.Tup{q, a, b}, v>:
  match d:
    case R.Dec{+wb, +k, +c, +g1, +g2, +en}:
      back.tup.c(bk, q, a, b, wa, wb, c, v, elq, okb, g2, ra, ihb(k, wb, g1))

def back.tup.a(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, -m: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, d: R.Dec<bk, R.FTupA{q, S.next(True{}, bk, b)}, m, S.next(True{}, bk, a), v>, iha: Back(bk, a), ihb: Back(bk, b)) -> Ans<bk, S.Tup{q, a, b}, v>:
  match d:
    case R.Dec{+wa, +k, +j, +h1, +h2, +en}:
      back.tup.b(bk, q, a, b, wa, j, v, elq, R.or.r(Bool.not(S.q.live(q)), S.val(wa, False{}, bk), R.ans.val(False{}, k, bk, S.next(True{}, bk, a), wa, h1)), iha(k, wa, h1),
        R.dec(R.FTupB{q, wa}, bk, j, S.next(True{}, bk, b), v, R.or.r(Bool.not(S.q.live(q)), S.val(wa, False{}, bk), R.ans.val(False{}, k, bk, S.next(True{}, bk, a), wa, h1)), S.val(S.next(True{}, bk, b), False{}, bk), {==}, h2), ihb)

def back.tup(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +elq: {S.q.live(q) == True{} : Bool}, +nva: {S.val(a, False{}, bk) == False{} : Bool}, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Tup{q, a, b})) == Some{v} : Maybe<&2, S.Tm>}, iha: Back(bk, a), ihb: Back(bk, b)) -> Ans<bk, S.Tup{q, a, b}, v>:
  back.tup.a(bk, q, a, b, m, v, elq, R.dec(R.FTupA{q, S.next(True{}, bk, b)}, bk, m, S.next(True{}, bk, a), v, Cl.and.i(S.q.live(q), Bool.not(False{}), elq, {==}), S.val(S.next(True{}, bk, a), False{}, bk), {==},
    (%tup.pn(bk, q, a, b, elq, nva) : {S.eval(False{}, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}; h)), iha, ihb)

def back.ap(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Ap{q, f, x})) == Some{v} : Maybe<&2, S.Tm>}, vf: Bool, lq: Bool, vx: Bool, +evf: {S.val(f, False{}, bk) == vf : Bool}, +elq: {S.q.live(q) == lq : Bool}, +evx: {S.val(x, False{}, bk) == vx : Bool}, ihf: Back(bk, f), ihx: Back(bk, x)) -> Ans<bk, S.Ap{q, f, x}, v>:
  match vf lq vx:
    case False{} lv xv:
      back.ctx(R.FApF{q, x}, bk, f, m, v, {==}, {==}, evf, h, ihf)
    case True{} False{} xv:
      back.same(bk, S.Ap{q, f, x}, m, v, h, ap.same(bk, q, f, x, evf, R.or.dead(S.q.live(q), S.val(x, False{}, bk), elq)))
    case True{} True{} False{}:
      back.ctx(R.FApX{q, f}, bk, x, m, v, Cl.and.i(S.q.live(q), S.val(f, False{}, bk), elq, evf), Cl.and.i(S.q.live(q), S.val(f, False{}, bk), elq, evf), evx, h, ihx)
    case True{} True{} True{}:
      back.same(bk, S.Ap{q, f, x}, m, v, h, ap.same(bk, q, f, x, evf, R.or.r(Bool.not(S.q.live(q)), S.val(x, False{}, bk), evx)))

def back.let(+bk: S.Book, +q: S.Q, +x: S.Tm, +f: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Let{q, x, f})) == Some{v} : Maybe<&2, S.Tm>}, lq: Bool, vx: Bool, +elq: {S.q.live(q) == lq : Bool}, +evx: {S.val(x, False{}, bk) == vx : Bool}, ihx: Back(bk, x)) -> Ans<bk, S.Let{q, x, f}, v>:
  match lq vx:
    case False{} xv:
      back.same(bk, S.Let{q, x, f}, m, v, h, let.same(bk, q, x, f, R.or.dead(S.q.live(q), S.val(x, False{}, bk), elq)))
    case True{} False{}:
      back.ctx(R.FLet{q, f}, bk, x, m, v, elq, elq, evx, h, ihx)
    case True{} True{}:
      back.same(bk, S.Let{q, x, f}, m, v, h, let.same(bk, q, x, f, R.or.r(Bool.not(S.q.live(q)), S.val(x, False{}, bk), evx)))

def back.tp(+bk: S.Book, +q: S.Q, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Tup{q, a, b})) == Some{v} : Maybe<&2, S.Tm>}, lq: Bool, va: Bool, vb: Bool, +elq: {S.q.live(q) == lq : Bool}, +eva: {S.val(a, False{}, bk) == va : Bool}, +evb: {S.val(b, False{}, bk) == vb : Bool}, iha: Back(bk, a), ihb: Back(bk, b)) -> Ans<bk, S.Tup{q, a, b}, v>:
  match lq va vb:
    case False{} av False{}:
      back.ctx(R.FTupB{q, a}, bk, b, m, v, R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), evb, h, ihb)
    case False{} av True{}:
      back.same(bk, S.Tup{q, a, b}, m, v, h, tup.same(bk, q, a, b, R.or.dead(S.q.live(q), S.val(a, False{}, bk), elq), evb))
    case True{} False{} bv:
      back.tup(bk, q, a, b, m, v, elq, eva, h, iha, ihb)
    case True{} True{} False{}:
      back.ctx(R.FTupB{q, a}, bk, b, m, v, R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), evb, h, ihb)
    case True{} True{} True{}:
      back.same(bk, S.Tup{q, a, b}, m, v, h, tup.same(bk, q, a, b, R.or.r(Bool.not(S.q.live(q)), S.val(a, False{}, bk), eva), evb))

def back.rwt(+bk: S.Book, +a: S.Tm, +P: S.Tm, +f: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Rwt{a, P, f})) == Some{v} : Maybe<&2, S.Tm>}, va: Bool, +eva: {S.val(a, False{}, bk) == va : Bool}, iha: Back(bk, a)) -> Ans<bk, S.Rwt{a, P, f}, v>:
  match va:
    case False{}:
      back.ctx(R.FRwt{P, f}, bk, a, m, v, {==}, {==}, eva, h, iha)
    case True{}:
      back.same(bk, S.Rwt{a, P, f}, m, v, h, rwt.same(bk, a, P, f, eva))

def back.min(+bk: S.Book, +a: S.Tm, +b: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, S.Min{a, b})) == Some{v} : Maybe<&2, S.Tm>}, va: Bool, vb: Bool, +eva: {S.val(a, False{}, bk) == va : Bool}, +evb: {S.val(b, False{}, bk) == vb : Bool}, iha: Back(bk, a), ihb: Back(bk, b)) -> Ans<bk, S.Min{a, b}, v>:
  match va vb:
    case False{} bv:
      back.ctx(R.FMinA{b}, bk, a, m, v, {==}, {==}, eva, h, iha)
    case True{} False{}:
      back.ctx(R.FMinB{a}, bk, b, m, v, eva, eva, evb, h, ihb)
    case True{} True{}:
      back.same(bk, S.Min{a, b}, m, v, h, min.same(bk, a, b, eva, evb))

# A round back: what one lane answers after it, it answers before it.
def back(+bk: S.Book, +t: S.Tm, +m: Nat, +v: S.Tm, +h: {S.eval(False{}, m, bk, S.next(True{}, bk, t)) == Some{v} : Maybe<&2, S.Tm>}) -> Ans<bk, t, v>:
  match t:
    case S.Ap{l, y, z}:
      back.ap(bk, l, y, z, m, v, h, S.val(y, False{}, bk), S.q.live(l), S.val(z, False{}, bk), {==}, {==}, {==}, c => w => g => back(bk, y, c, w, g), c => w => g => back(bk, z, c, w, g))
    case S.Let{l, y, z}:
      back.let(bk, l, y, z, m, v, h, S.q.live(l), S.val(y, False{}, bk), {==}, {==}, c => w => g => back(bk, y, c, w, g))
    case S.Tup{l, y, z}:
      back.tp(bk, l, y, z, m, v, h, S.q.live(l), S.val(y, False{}, bk), S.val(z, False{}, bk), {==}, {==}, {==}, c => w => g => back(bk, y, c, w, g), c => w => g => back(bk, z, c, w, g))
    case S.Rwt{y, z, o}:
      back.rwt(bk, y, z, o, m, v, h, S.val(y, False{}, bk), {==}, c => w => g => back(bk, y, c, w, g))
    case S.Min{y, z}:
      back.min(bk, y, z, m, v, h, S.val(y, False{}, bk), S.val(z, False{}, bk), {==}, {==}, c => w => g => back(bk, y, c, w, g), c => w => g => back(bk, z, c, w, g))
    case S.Var{i}:
      back.same(bk, S.Var{i}, m, v, h, {==})
    case S.Ref{r}:
      back.same(bk, S.Ref{r}, m, v, h, {==})
    case S.Ann{y, z}:
      back.same(bk, S.Ann{y, z}, m, v, h, {==})
    case S.Typ{y}:
      back.same(bk, S.Typ{y}, m, v, h, {==})
    case S.All{l, y, z}:
      back.same(bk, S.All{l, y, z}, m, v, h, {==})
    case S.Lam{l, y}:
      back.same(bk, S.Lam{l, y}, m, v, h, {==})
    case S.Sig{l, y, z}:
      back.same(bk, S.Sig{l, y, z}, m, v, h, {==})
    case S.Prj{y}:
      back.same(bk, S.Prj{y}, m, v, h, {==})
    case S.Enu{ks}:
      back.same(bk, S.Enu{ks}, m, v, h, {==})
    case S.Lab{l}:
      back.same(bk, S.Lab{l}, m, v, h, {==})
    case S.Mat{l, y, z}:
      back.same(bk, S.Mat{l, y, z}, m, v, h, {==})
    case S.Efq{}:
      back.same(bk, S.Efq{}, m, v, h, {==})
    case S.Eql{y, z, o}:
      back.same(bk, S.Eql{y, z, o}, m, v, h, {==})
    case S.Rfl{}:
      back.same(bk, S.Rfl{}, m, v, h, {==})

def sound.go(+bk: S.Book, +t: S.Tm, +v: S.Tm, r: Ans<bk, S.next(True{}, bk, t), v>) -> Ans<bk, t, v>:
  match r:
    case Ans{+c, +g}:
      back(bk, t, c, v, g)

def sound(n: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, +h: {S.eval(True{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> Ans<bk, t, v>:
  match n:
    case 0n:
      Ans{0n, h}
    case 1n+m:
      sound.go(bk, t, v, sound(m, bk, S.next(True{}, bk, t), v, h))

def ans.pair(-bk: S.Book, -t: S.Tm, -v: S.Tm, r: Ans<bk, t, v>) -> &c: Nat -> {S.eval(False{}, c, bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match r:
    case Ans{c, g}:
      (c, g)

# LAW (par sound).
def par_sound(+n: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, +h: {S.eval(True{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> &c: Nat -> {S.eval(False{}, c, bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  ans.pair(bk, t, v, sound(n, bk, t, v, h))
