import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Closed.bend as Cl
import ./KEq.bend as E
import ./Fuel.bend as F
import ./Val.bend as V
import ./Frame.bend as R
import ./Lanes.bend as L

# LAW (fork): a pair's work is the sum of its two fields' and its span the
# longer of the two.
# LAW (lanes.one): on one lane a finished run takes its work.
# LAW (lanes.more): a lane more never takes longer.
#
# Steps are counted by `took`: a step where the term moved. A term that
# does not move, a value or a stuck one, stays as it is, and takes no step
# again (stay). So:
#
# - span: on every lane a pair of quantity 1 moves where a field moves, and
#   its next term is the pair of its fields' next (fork.mv, fork.nx): the
#   steps it takes are the longer of the two counts. No hypothesis is
#   needed.
# - work: on one lane the pair is a frame on its first field and then one
#   on its second (Frame.bend), and a frame's run takes its part's steps
#   and then its own (took.fr).
# - lanes.one: a run that answers within n steps answers in its work
#   exactly (exact); every lane answers in as many rounds (par answers);
#   and a run that answers in k takes no more than k (bound). So the span
#   is at most the work, and the time on one lane, the span and the rest of
#   the work, is the work.
# - lanes.more: Base's division, a count that turns over every divisor
#   steps, by a larger divisor stays behind (div.mono).

# A term that does not move
# -------------------------

def stay.next(v: Bool, s: Maybe<&2, S.Tm>, -t: S.Tm, e: {S.moved.go(v, s) == 0n : Nat}) -> {S.next.go(v, s, t) == t : S.Tm}:
  match v s:
    case True{} None{}:
      {==}
    case True{} Some{u}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{u}:
      R.suc.no({u == t : S.Tm}, 0n, e)

def stay(+p: Bool, n: Nat, +bk: S.Book, +t: S.Tm, +e: {S.moved(p, bk, t) == 0n : Nat}) -> {S.took(p, n, bk, t) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(Nat, S.moved(p, bk, t), 0n, e) : {Nat.add(_, S.took(p, m, bk, S.next(p, bk, t))) == 0n : Nat}
      %Equal.sym(S.Tm, S.next(p, bk, t), t, stay.next(S.val(t, False{}, bk), S.step(t, p, bk), t, e)) : {S.took(p, m, bk, _) == 0n : Nat}
      stay(p, m, bk, t, e)

def stay2(+p: Bool, +m: Nat, +bk: S.Book, +t: S.Tm, +e: {S.moved(p, bk, t) == 0n : Nat}) -> {S.took(p, m, bk, S.next(p, bk, t)) == 0n : Nat}:
  %Equal.sym(S.Tm, S.next(p, bk, t), t, stay.next(S.val(t, False{}, bk), S.step(t, p, bk), t, e)) : {S.took(p, m, bk, _) == 0n : Nat}
  stay(p, m, bk, t, e)

# A value does not move.
def val.moved(+p: Bool, +bk: S.Book, +t: S.Tm, ev: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.moved(p, bk, t) == 0n : Nat}:
  %Equal.sym(Bool, S.val(t, False{}, bk), True{}, ev) : {S.moved.go(_, S.step(t, p, bk)) == 0n : Nat}
  {==}

def took.val(+p: Bool, +n: Nat, +bk: S.Book, +t: S.Tm, ev: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.took(p, n, bk, t) == 0n : Nat}:
  stay(p, n, bk, t, val.moved(p, bk, t, ev))

# A term moves by no step or by one.
type Bit<-n: Nat> is Data:
  B0{+e: {n == 0n : Nat}}
  B1{+e: {n == 1n : Nat}}

def bit(v: Bool, s: Maybe<&2, S.Tm>) -> Bit<S.moved.go(v, s)>:
  match v s:
    case True{} None{}:
      B0{{==}}
    case True{} Some{u}:
      B0{{==}}
    case False{} None{}:
      B0{{==}}
    case False{} Some{u}:
      B1{{==}}

# The span of a pair
# ------------------

def fork.mv.go(va: Bool, vb: Bool, sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, -a: S.Tm, -b: S.Tm, hb: {vb == True{} : Bool} -> {sb == None{} : Maybe<&2, S.Tm>}) -> {S.moved.go(Bool.and(va, vb), S.step.tup(Bool.not(va), True{}, sa, sb, S.Q1{}, a, b)) == Nat.max(S.moved.go(va, sa), S.moved.go(vb, sb)) : Nat}:
  match va vb sa sb:
    case True{} True{} None{} None{}:
      {==}
    case True{} True{} None{} Some{d}:
      {==}
    case True{} True{} Some{c} None{}:
      {==}
    case True{} True{} Some{c} Some{d}:
      {==}
    case True{} False{} None{} None{}:
      {==}
    case True{} False{} None{} Some{d}:
      {==}
    case True{} False{} Some{c} None{}:
      {==}
    case True{} False{} Some{c} Some{d}:
      {==}
    case False{} True{} None{} None{}:
      {==}
    case False{} True{} None{} Some{d}:
      R.some.no({1n == 0n : Nat}, d, hb({==}))
    case False{} True{} Some{c} None{}:
      {==}
    case False{} True{} Some{c} Some{d}:
      {==}
    case False{} False{} None{} None{}:
      {==}
    case False{} False{} None{} Some{d}:
      {==}
    case False{} False{} Some{c} None{}:
      {==}
    case False{} False{} Some{c} Some{d}:
      {==}

# On every lane a pair moves where one of its fields does.
def fork.mv(+bk: S.Book, +a: S.Tm, +b: S.Tm) -> {S.moved(True{}, bk, S.Tup{S.Q1{}, a, b}) == Nat.max(S.moved(True{}, bk, a), S.moved(True{}, bk, b)) : Nat}:
  fork.mv.go(S.val(a, False{}, bk), S.val(b, False{}, bk), S.step(a, True{}, bk), S.step(b, True{}, bk), a, b, e => V.val.stop(bk, True{}, b, e))

def fork.nx.go(va: Bool, vb: Bool, sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, -a: S.Tm, -b: S.Tm, hb: {vb == True{} : Bool} -> {sb == None{} : Maybe<&2, S.Tm>}) -> {S.next.go(Bool.and(va, vb), S.step.tup(Bool.not(va), True{}, sa, sb, S.Q1{}, a, b), S.Tup{S.Q1{}, a, b}) == S.Tup{S.Q1{}, S.next.go(va, sa, a), S.next.go(vb, sb, b)} : S.Tm}:
  match va vb sa sb:
    case True{} True{} None{} None{}:
      {==}
    case True{} True{} None{} Some{d}:
      {==}
    case True{} True{} Some{c} None{}:
      {==}
    case True{} True{} Some{c} Some{d}:
      {==}
    case True{} False{} None{} None{}:
      {==}
    case True{} False{} None{} Some{d}:
      {==}
    case True{} False{} Some{c} None{}:
      {==}
    case True{} False{} Some{c} Some{d}:
      {==}
    case False{} True{} None{} None{}:
      {==}
    case False{} True{} None{} Some{d}:
      R.some.no({S.Tup{S.Q1{}, a, d} == S.Tup{S.Q1{}, a, b} : S.Tm}, d, hb({==}))
    case False{} True{} Some{c} None{}:
      {==}
    case False{} True{} Some{c} Some{d}:
      R.some.no({S.Tup{S.Q1{}, c, d} == S.Tup{S.Q1{}, c, b} : S.Tm}, d, hb({==}))
    case False{} False{} None{} None{}:
      {==}
    case False{} False{} None{} Some{d}:
      {==}
    case False{} False{} Some{c} None{}:
      {==}
    case False{} False{} Some{c} Some{d}:
      {==}

# And its next term is the pair of its fields' next terms.
def fork.nx(+bk: S.Book, +a: S.Tm, +b: S.Tm) -> {S.next(True{}, bk, S.Tup{S.Q1{}, a, b}) == S.Tup{S.Q1{}, S.next(True{}, bk, a), S.next(True{}, bk, b)} : S.Tm}:
  fork.nx.go(S.val(a, False{}, bk), S.val(b, False{}, bk), S.step(a, True{}, bk), S.step(b, True{}, bk), a, b, e => V.val.stop(bk, True{}, b, e))

def max.zero(x: Nat) -> {Nat.max(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Two counts, each a step or none and then the rest, where no step leaves
# no rest: the longer is the longer first step and the longer rest.
def mx(-ma: Nat, -mb: Nat, +ta: Nat, +tb: Nat, ba: Bit<ma>, bb: Bit<mb>, za: {ma == 0n : Nat} -> {ta == 0n : Nat}, zb: {mb == 0n : Nat} -> {tb == 0n : Nat}) -> {Nat.add(Nat.max(ma, mb), Nat.max(ta, tb)) == Nat.max(Nat.add(ma, ta), Nat.add(mb, tb)) : Nat}:
  match ba bb:
    case B0{+ea} B0{+eb}:
      %Equal.sym(Nat, ma, 0n, ea) : {Nat.add(Nat.max(_, mb), Nat.max(ta, tb)) == Nat.max(Nat.add(_, ta), Nat.add(mb, tb)) : Nat}
      %Equal.sym(Nat, mb, 0n, eb) : {Nat.add(Nat.max(0n, _), Nat.max(ta, tb)) == Nat.max(Nat.add(0n, ta), Nat.add(_, tb)) : Nat}
      {==}
    case B0{+ea} B1{+eb}:
      %Equal.sym(Nat, ta, 0n, za(ea)) : {Nat.add(Nat.max(ma, mb), Nat.max(_, tb)) == Nat.max(Nat.add(ma, _), Nat.add(mb, tb)) : Nat}
      %Equal.sym(Nat, ma, 0n, ea) : {Nat.add(Nat.max(_, mb), Nat.max(0n, tb)) == Nat.max(Nat.add(_, 0n), Nat.add(mb, tb)) : Nat}
      %Equal.sym(Nat, mb, 1n, eb) : {Nat.add(Nat.max(0n, _), Nat.max(0n, tb)) == Nat.max(Nat.add(0n, 0n), Nat.add(_, tb)) : Nat}
      {==}
    case B1{+ea} B0{+eb}:
      %Equal.sym(Nat, tb, 0n, zb(eb)) : {Nat.add(Nat.max(ma, mb), Nat.max(ta, _)) == Nat.max(Nat.add(ma, ta), Nat.add(mb, _)) : Nat}
      %Equal.sym(Nat, ma, 1n, ea) : {Nat.add(Nat.max(_, mb), Nat.max(ta, 0n)) == Nat.max(Nat.add(_, ta), Nat.add(mb, 0n)) : Nat}
      %Equal.sym(Nat, mb, 0n, eb) : {Nat.add(Nat.max(1n, _), Nat.max(ta, 0n)) == Nat.max(Nat.add(1n, ta), Nat.add(_, 0n)) : Nat}
      %Equal.sym(Nat, Nat.max(ta, 0n), ta, max.zero(ta)) : {1n+_ == 1n+ta : Nat}
      {==}
    case B1{+ea} B1{+eb}:
      %Equal.sym(Nat, ma, 1n, ea) : {Nat.add(Nat.max(_, mb), Nat.max(ta, tb)) == Nat.max(Nat.add(_, ta), Nat.add(mb, tb)) : Nat}
      %Equal.sym(Nat, mb, 1n, eb) : {Nat.add(Nat.max(1n, _), Nat.max(ta, tb)) == Nat.max(Nat.add(1n, ta), Nat.add(_, tb)) : Nat}
      {==}

# LAW (fork), its second half: the span.
def fork.span(+n: Nat, +bk: S.Book, +a: S.Tm, +b: S.Tm) -> {S.took(True{}, n, bk, S.Tup{S.Q1{}, a, b}) == Nat.max(S.took(True{}, n, bk, a), S.took(True{}, n, bk, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(Nat, S.moved(True{}, bk, S.Tup{S.Q1{}, a, b}), Nat.max(S.moved(True{}, bk, a), S.moved(True{}, bk, b)), fork.mv(bk, a, b)) : {Nat.add(_, S.took(True{}, m, bk, S.next(True{}, bk, S.Tup{S.Q1{}, a, b}))) == Nat.max(S.took(True{}, 1n+m, bk, a), S.took(True{}, 1n+m, bk, b)) : Nat}
      %Equal.sym(S.Tm, S.next(True{}, bk, S.Tup{S.Q1{}, a, b}), S.Tup{S.Q1{}, S.next(True{}, bk, a), S.next(True{}, bk, b)}, fork.nx(bk, a, b)) : {Nat.add(Nat.max(S.moved(True{}, bk, a), S.moved(True{}, bk, b)), S.took(True{}, m, bk, _)) == Nat.max(S.took(True{}, 1n+m, bk, a), S.took(True{}, 1n+m, bk, b)) : Nat}
      %Equal.sym(Nat, S.took(True{}, m, bk, S.Tup{S.Q1{}, S.next(True{}, bk, a), S.next(True{}, bk, b)}), Nat.max(S.took(True{}, m, bk, S.next(True{}, bk, a)), S.took(True{}, m, bk, S.next(True{}, bk, b))), fork.span(m, bk, S.next(True{}, bk, a), S.next(True{}, bk, b))) : {Nat.add(Nat.max(S.moved(True{}, bk, a), S.moved(True{}, bk, b)), _) == Nat.max(S.took(True{}, 1n+m, bk, a), S.took(True{}, 1n+m, bk, b)) : Nat}
      mx(S.moved(True{}, bk, a), S.moved(True{}, bk, b), S.took(True{}, m, bk, S.next(True{}, bk, a)), S.took(True{}, m, bk, S.next(True{}, bk, b)), bit(S.val(a, False{}, bk), S.step(a, True{}, bk)), bit(S.val(b, False{}, bk), S.step(b, True{}, bk)), e => stay2(True{}, m, bk, a, e), e => stay2(True{}, m, bk, b, e))

# The work of a pair
# ------------------

# Once it has answered, a run takes no step more.
def took.fuel(+p: Bool, +j: Nat, +k: Nat, +bk: S.Book, +x: S.Tm, -v: S.Tm, +h: {S.eval(p, j, bk, x) == Some{v} : Maybe<&2, S.Tm>}) -> {S.took(p, Nat.add(k, j), bk, x) == S.took(p, j, bk, x) : Nat}:
  match j:
    case 0n:
      took.val(p, Nat.add(k, 0n), bk, x, R.done.val(S.val(x, False{}, bk), x, v, h))
    case 1n+c:
      %Equal.sym(Nat, Nat.add(k, 1n+c), 1n+Nat.add(k, c), G.add.succ(k, c)) : {S.took(p, _, bk, x) == S.took(p, 1n+c, bk, x) : Nat}
      %took.fuel(p, c, k, bk, S.next(p, bk, x), v, h) : {Nat.add(S.moved(p, bk, x), S.took(p, Nat.add(k, c), bk, S.next(p, bk, x))) == Nat.add(S.moved(p, bk, x), _) : Nat}
      {==}

# Counted: the frame's run takes the part's steps and then its own.
def took.fr.v(+fr: R.Fr, +bk: S.Book, +k: Nat, +j: Nat, +t: S.Tm, +w: S.Tm, -v: S.Tm, +ev: {S.val(t, False{}, bk) == True{} : Bool}, +h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, R.plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}) -> {S.took(False{}, Nat.add(k, j), bk, R.plug(fr, t)) == Nat.add(S.took(False{}, k, bk, t), S.took(False{}, j, bk, R.plug(fr, w))) : Nat}:
  %Equal.sym(Nat, S.took(False{}, k, bk, t), 0n, took.val(False{}, k, bk, t, ev)) : {S.took(False{}, Nat.add(k, j), bk, R.plug(fr, t)) == Nat.add(_, S.took(False{}, j, bk, R.plug(fr, w))) : Nat}
  %Equal.sym(S.Tm, t, w, R.val.ans(False{}, k, bk, t, w, ev, h1)) : {S.took(False{}, Nat.add(k, j), bk, R.plug(fr, _)) == S.took(False{}, j, bk, R.plug(fr, w)) : Nat}
  took.fuel(False{}, j, k, bk, R.plug(fr, w), v, h2)

def took.fr(+fr: R.Fr, +bk: S.Book, k: Nat, +j: Nat, +t: S.Tm, +w: S.Tm, -v: S.Tm, +ok: {R.fr.ok(fr, False{}, bk) == True{} : Bool}, b: Bool, +eb: {S.val(t, False{}, bk) == b : Bool}, +h1: {S.eval(False{}, k, bk, t) == Some{w} : Maybe<&2, S.Tm>}, +h2: {S.eval(False{}, j, bk, R.plug(fr, w)) == Some{v} : Maybe<&2, S.Tm>}) -> {S.took(False{}, Nat.add(k, j), bk, R.plug(fr, t)) == Nat.add(S.took(False{}, k, bk, t), S.took(False{}, j, bk, R.plug(fr, w))) : Nat}:
  match k b:
    case 0n True{}:
      took.fr.v(fr, bk, 0n, j, t, w, v, eb, h1, h2)
    case 0n False{}:
      R.done.no({S.took(False{}, j, bk, R.plug(fr, t)) == S.took(False{}, j, bk, R.plug(fr, w)) : Nat}, S.val(t, False{}, bk), t, w, eb, h1)
    case 1n+m True{}:
      took.fr.v(fr, bk, 1n+m, j, t, w, v, eb, h1, h2)
    case 1n+m False{}:
      %Equal.sym(Nat, S.moved(False{}, bk, R.plug(fr, t)), S.moved(False{}, bk, t), R.fr.moved(fr, False{}, bk, t, ok, eb)) : {Nat.add(_, S.took(False{}, Nat.add(m, j), bk, S.next(False{}, bk, R.plug(fr, t)))) == Nat.add(S.took(False{}, 1n+m, bk, t), S.took(False{}, j, bk, R.plug(fr, w))) : Nat}
      %Equal.sym(S.Tm, S.next(False{}, bk, R.plug(fr, t)), R.plug(fr, S.next(False{}, bk, t)), R.fr.next(fr, False{}, bk, t, ok, eb)) : {Nat.add(S.moved(False{}, bk, t), S.took(False{}, Nat.add(m, j), bk, _)) == Nat.add(S.took(False{}, 1n+m, bk, t), S.took(False{}, j, bk, R.plug(fr, w))) : Nat}
      %Equal.sym(Nat, S.took(False{}, Nat.add(m, j), bk, R.plug(fr, S.next(False{}, bk, t))), Nat.add(S.took(False{}, m, bk, S.next(False{}, bk, t)), S.took(False{}, j, bk, R.plug(fr, w))), took.fr(fr, bk, m, j, S.next(False{}, bk, t), w, v, ok, S.val(S.next(False{}, bk, t), False{}, bk), {==}, h1, h2)) : {Nat.add(S.moved(False{}, bk, t), _) == Nat.add(S.took(False{}, 1n+m, bk, t), S.took(False{}, j, bk, R.plug(fr, w))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(S.moved(False{}, bk, t), S.took(False{}, m, bk, S.next(False{}, bk, t))), S.took(False{}, j, bk, R.plug(fr, w))), Nat.add(S.moved(False{}, bk, t), Nat.add(S.took(False{}, m, bk, S.next(False{}, bk, t)), S.took(False{}, j, bk, R.plug(fr, w)))), N.add.assoc(S.moved(False{}, bk, t), S.took(False{}, m, bk, S.next(False{}, bk, t)), S.took(False{}, j, bk, R.plug(fr, w))))

# The pair of two values, a value, answers itself in no step.
def tup.ans(+bk: S.Book, +va: S.Tm, +vb: S.Tm, e1: {S.val(va, False{}, bk) == True{} : Bool}, e2: {S.val(vb, False{}, bk) == True{} : Bool}) -> {S.eval(False{}, 0n, bk, S.Tup{S.Q1{}, va, vb}) == Some{S.Tup{S.Q1{}, va, vb}} : Maybe<&2, S.Tm>}:
  F.eval.val(False{}, 0n, bk, S.Tup{S.Q1{}, va, vb}, Cl.and.i(S.val(va, False{}, bk), S.val(vb, False{}, bk), e1, e2))

# With its first field a value, the pair takes its second field's steps.
def fork.b(+n: Nat, +bk: S.Book, +b: S.Tm, +va: S.Tm, +vb: S.Tm, +ea: {S.val(va, False{}, bk) == True{} : Bool}, +hb: {S.eval(False{}, n, bk, b) == Some{vb} : Maybe<&2, S.Tm>}) -> {S.took(False{}, n, bk, S.Tup{S.Q1{}, va, b}) == S.took(False{}, n, bk, b) : Nat}:
  %G.add.zero(n) : {S.took(False{}, _, bk, S.Tup{S.Q1{}, va, b}) == S.took(False{}, n, bk, b) : Nat}
  %G.add.zero(S.took(False{}, n, bk, b)) : {S.took(False{}, Nat.add(n, 0n), bk, S.Tup{S.Q1{}, va, b}) == _ : Nat}
  took.fr(R.FTupB{S.Q1{}, va}, bk, n, 0n, b, vb, S.Tup{S.Q1{}, va, vb}, ea, S.val(b, False{}, bk), {==}, hb,
    tup.ans(bk, va, vb, ea, R.ans.val(False{}, n, bk, b, vb, hb)))

# And it answers when its second field has.
def fork.b.ans(+n: Nat, +bk: S.Book, +b: S.Tm, +va: S.Tm, +vb: S.Tm, +ea: {S.val(va, False{}, bk) == True{} : Bool}, +hb: {S.eval(False{}, n, bk, b) == Some{vb} : Maybe<&2, S.Tm>}) -> {S.eval(False{}, n, bk, S.Tup{S.Q1{}, va, b}) == Some{S.Tup{S.Q1{}, va, vb}} : Maybe<&2, S.Tm>}:
  %G.add.zero(n) : {S.eval(False{}, _, bk, S.Tup{S.Q1{}, va, b}) == Some{S.Tup{S.Q1{}, va, vb}} : Maybe<&2, S.Tm>}
  R.comp(R.FTupB{S.Q1{}, va}, bk, n, 0n, b, vb, S.Tup{S.Q1{}, va, vb}, ea, S.val(b, False{}, bk), {==}, hb,
    tup.ans(bk, va, vb, ea, R.ans.val(False{}, n, bk, b, vb, hb)))

# LAW (fork), its first half: the work.
def fork.work(+n: Nat, +bk: S.Book, +a: S.Tm, +b: S.Tm, +va: S.Tm, +vb: S.Tm, +ha: {S.eval(False{}, n, bk, a) == Some{va} : Maybe<&2, S.Tm>}, +hb: {S.eval(False{}, n, bk, b) == Some{vb} : Maybe<&2, S.Tm>}) -> {S.took(False{}, Nat.add(n, n), bk, S.Tup{S.Q1{}, a, b}) == Nat.add(S.took(False{}, n, bk, a), S.took(False{}, n, bk, b)) : Nat}:
  %fork.b(n, bk, b, va, vb, R.ans.val(False{}, n, bk, a, va, ha), hb) : {S.took(False{}, Nat.add(n, n), bk, S.Tup{S.Q1{}, a, b}) == Nat.add(S.took(False{}, n, bk, a), _) : Nat}
  took.fr(R.FTupA{S.Q1{}, b}, bk, n, n, a, va, S.Tup{S.Q1{}, va, vb}, {==}, S.val(a, False{}, bk), {==}, ha,
    fork.b.ans(n, bk, b, va, vb, R.ans.val(False{}, n, bk, a, va, ha), hb))

# One lane
# --------

# A term that is no value and does not move answers nothing.
def stuck.no(-X: Type, +p: Bool, n: Nat, +bk: S.Book, +t: S.Tm, -v: S.Tm, +nv: {S.val(t, False{}, bk) == False{} : Bool}, +e0: {S.moved(p, bk, t) == 0n : Nat}, h: {S.eval(p, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> X:
  match n:
    case 0n:
      R.done.no(X, S.val(t, False{}, bk), t, v, nv, h)
    case 1n+m:
      stuck.no(X, p, m, bk, t, v, nv, e0, (%stay.next(S.val(t, False{}, bk), S.step(t, p, bk), t, e0) : {S.eval(p, m, bk, _) == Some{v} : Maybe<&2, S.Tm>}; h))

# A run that answers within n steps answers in the steps it took.
def exact.v(+p: Bool, +n: Nat, +bk: S.Book, +t: S.Tm, -v: S.Tm, +ev: {S.val(t, False{}, bk) == True{} : Bool}, h: {S.eval(p, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(p, S.took(p, n, bk, t), bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  %Equal.sym(Nat, S.took(p, n, bk, t), 0n, took.val(p, n, bk, t, ev)) : {S.eval(p, _, bk, t) == Some{v} : Maybe<&2, S.Tm>}
  %R.val.ans(p, n, bk, t, v, ev, h) : {S.eval(p, 0n, bk, t) == Some{_} : Maybe<&2, S.Tm>}
  F.eval.val(p, 0n, bk, t, ev)

def exact.n(+p: Bool, +m: Nat, +bk: S.Book, +t: S.Tm, -v: S.Tm, +nv: {S.val(t, False{}, bk) == False{} : Bool}, h: {S.eval(p, 1n+m, bk, t) == Some{v} : Maybe<&2, S.Tm>}, bt: Bit<S.moved(p, bk, t)>, ih: {S.eval(p, S.took(p, m, bk, S.next(p, bk, t)), bk, S.next(p, bk, t)) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(p, S.took(p, 1n+m, bk, t), bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match bt:
    case B0{e0}:
      stuck.no({S.eval(p, S.took(p, 1n+m, bk, t), bk, t) == Some{v} : Maybe<&2, S.Tm>}, p, 1n+m, bk, t, v, nv, e0, h)
    case B1{e1}:
      %Equal.sym(Nat, S.moved(p, bk, t), 1n, e1) : {S.eval(p, Nat.add(_, S.took(p, m, bk, S.next(p, bk, t))), bk, t) == Some{v} : Maybe<&2, S.Tm>}
      ih

def exact(+p: Bool, +n: Nat, +bk: S.Book, +t: S.Tm, -v: S.Tm, b: Bool, +eb: {S.val(t, False{}, bk) == b : Bool}, +h: {S.eval(p, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.eval(p, S.took(p, n, bk, t), bk, t) == Some{v} : Maybe<&2, S.Tm>}:
  match n b:
    case 0n c:
      h
    case 1n+m True{}:
      exact.v(p, 1n+m, bk, t, v, eb, h)
    case 1n+m False{}:
      exact.n(p, m, bk, t, v, eb, h, bit(S.val(t, False{}, bk), S.step(t, p, bk)), exact(p, m, bk, S.next(p, bk, t), v, S.val(S.next(p, bk, t), False{}, bk), {==}, h))

# a is at most b: b is a and d more.
type Le<-a: Nat, -b: Nat> is Data:
  Le{+d: Nat, +e: {b == Nat.add(a, d) : Nat}}

def bound.s(-mv: Nat, +x: Nat, -c: Nat, bt: Bit<mv>, r: Le<x, c>) -> Le<Nat.add(mv, x), 1n+c>:
  match bt r:
    case B0{e0} Le{d, e}:
      Le{1n+d, (%Equal.sym(Nat, mv, 0n, e0) : {1n+c == Nat.add(Nat.add(_, x), 1n+d) : Nat}; %Equal.sym(Nat, Nat.add(x, 1n+d), 1n+Nat.add(x, d), G.add.succ(x, d)) : {1n+c == _ : Nat}; N.cong.suc(c, Nat.add(x, d), e))}
    case B1{e1} Le{d, e}:
      Le{d, (%Equal.sym(Nat, mv, 1n, e1) : {1n+c == Nat.add(Nat.add(_, x), d) : Nat}; N.cong.suc(c, Nat.add(x, d), e))}

# A run that answers in k steps takes no more than k, whatever it is given.
def bound(+p: Bool, k: Nat, +n: Nat, +bk: S.Book, +t: S.Tm, -v: S.Tm, +h: {S.eval(p, k, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> Le<S.took(p, n, bk, t), k>:
  match k n:
    case 0n c:
      Le{0n, (%Equal.sym(Nat, S.took(p, c, bk, t), 0n, took.val(p, c, bk, t, R.done.val(S.val(t, False{}, bk), t, v, h))) : {0n == Nat.add(_, 0n) : Nat}; {==})}
    case 1n+c 0n:
      Le{1n+c, {==}}
    case 1n+c 1n+m:
      bound.s(S.moved(p, bk, t), S.took(p, m, bk, S.next(p, bk, t)), c, bit(S.val(t, False{}, bk), S.step(t, p, bk)), bound(p, c, m, bk, S.next(p, bk, t), v, h))

def sub.add(s: Nat, d: Nat) -> {Nat.sub(Nat.add(s, d), s) == d : Nat}:
  match s d:
    case 0n 0n:
      {==}
    case 0n 1n+p:
      {==}
    case 1n+c e:
      sub.add(c, e)

def div1.go(+n: Nat, d: Nat) -> {Nat.div.go(Nat.divmod.go(n, 0n, d, 0n)) == Nat.add(n, d) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+c:
      %G.add.succ(c, d) : {Nat.div.go(Nat.divmod.go(c, 0n, 1n+d, 0n)) == _ : Nat}
      div1.go(c, 1n+d)

def div.one(+x: Nat) -> {Nat.div(x, 1n) == x : Nat}:
  %G.add.zero(x) : {Nat.div(x, 1n) == _ : Nat}
  div1.go(x, 0n)

def time.one(-w: Nat, +s: Nat, +d: Nat, e: {w == Nat.add(s, d) : Nat}) -> {Nat.add(s, Nat.div(Nat.sub(w, s), 1n)) == w : Nat}:
  %Equal.sym(Nat, w, Nat.add(s, d), e) : {Nat.add(s, Nat.div(Nat.sub(_, s), 1n)) == _ : Nat}
  %Equal.sym(Nat, Nat.sub(Nat.add(s, d), s), d, sub.add(s, d)) : {Nat.add(s, Nat.div(_, 1n)) == Nat.add(s, d) : Nat}
  %Equal.sym(Nat, Nat.div(d, 1n), d, div.one(d)) : {Nat.add(s, _) == Nat.add(s, d) : Nat}
  {==}

def lanes.one.go(-w: Nat, +s: Nat, r: Le<s, w>) -> {Nat.add(s, Nat.div(Nat.sub(w, s), 1n)) == w : Nat}:
  match r:
    case Le{+d, e}:
      time.one(w, s, d, e)

# LAW (lanes.one).
def lanes.one(+n: Nat, +bk: S.Book, +t: S.Tm, +v: S.Tm, +h: {S.eval(False{}, n, bk, t) == Some{v} : Maybe<&2, S.Tm>}) -> {S.time(0n, S.run(n, bk, t)) == S.work(S.run(n, bk, t)) : Nat}:
  lanes.one.go(S.took(False{}, n, bk, t), S.took(True{}, n, bk, t),
    bound(True{}, S.took(False{}, n, bk, t), n, bk, t, v,
      L.par_answers(S.took(False{}, n, bk, t), bk, t, v, exact(False{}, n, bk, t, v, S.val(t, False{}, bk), {==}, h))))
