import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H

# Substitution: a substitution under binders, after a shift, and after
# another substitution (comp). A lemma here is read {plain == composed},
# so that a rewrite by it makes a goal plainer.

# s under d binders
def ups(d: Nat, s: S.Sb) -> S.Sb:
  match d:
    case 0n:
      s
    case 1n+e:
      S.sb.up(ups(e, s))

# under a binder variable 0 is itself,
def up.z(s: S.Sb) -> {S.sb.look(S.sb.up(s), 0n) == S.Var{0n} : S.Tm}:
  match s:
    case S.Sb{ts, n}:
      {==}

def up.zr(s: S.Sb) -> {S.Var{0n} == S.sb.look(S.sb.up(s), 0n) : S.Tm}:
  match s:
    case S.Sb{ts, n}:
      {==}

def at.lift(ts: List<&2, S.Tm>, +i: Nat, +n: Nat) -> {S.sb.at(S.sb.lift(ts), i, 1n+n) == S.shift(S.sb.at(ts, i, n), 0n, 1n) : S.Tm}:
  match ts i:
    case Nil{} j:
      Equal.trans(S.Tm, S.Var{Nat.add(j, 1n+n)}, S.Var{1n+Nat.add(j, n)}, S.shift(S.Var{Nat.add(j, n)}, 0n, 1n),
        T.e.var(Nat.add(j, 1n+n), 1n+Nat.add(j, n), N.add.suc(j, n)),
        Equal.sym(S.Tm, S.shift(S.Var{Nat.add(j, n)}, 0n, 1n), S.Var{1n+Nat.add(j, n)}, H.sv1(Nat.add(j, n))))
    case Con{t, r} 0n:
      {==}
    case Con{t, r} 1n+j:
      at.lift(r, j, n)

# and variable 1 + i is what i was, shifted.
def up.s(s: S.Sb, +i: Nat) -> {S.sb.look(S.sb.up(s), 1n+i) == S.shift(S.sb.look(s, i), 0n, 1n) : S.Tm}:
  match s:
    case S.Sb{ts, +n}:
      at.lift(ts, i, n)

# A shift at d, then a substitution under d + 1 binders, is the
# substitution under d and then the shift. On a variable:
def ss.v(+d: Nat, +i: Nat, +s: S.Sb) -> {S.sb.look(ups(1n+d, s), H.sh(d, i, 1n)) == S.shift(S.sb.look(ups(d, s), i), d, 1n) : S.Tm}:
  match d i:
    case 0n j:
      %N.add1r(j) : {S.sb.look(S.sb.up(s), _) == S.shift(S.sb.look(s, j), 0n, 1n) : S.Tm}
      up.s(s, j)
    case 1n+e 0n:
      %up.zr(ups(e, s)) : {S.sb.look(S.sb.up(ups(1n+e, s)), 0n) == S.shift(_, 1n+e, 1n) : S.Tm}
      up.z(ups(1n+e, s))
    case 1n+e 1n+j:
      Equal.trans(S.Tm,
        S.sb.look(S.sb.up(ups(1n+e, s)), 1n+H.sh(e, j, 1n)),
        S.shift(S.shift(S.sb.look(ups(e, s), j), e, 1n), 0n, 1n),
        S.shift(S.sb.look(S.sb.up(ups(e, s)), 1n+j), 1n+e, 1n),
        Equal.trans(S.Tm,
          S.sb.look(S.sb.up(ups(1n+e, s)), 1n+H.sh(e, j, 1n)),
          S.shift(S.sb.look(ups(1n+e, s), H.sh(e, j, 1n)), 0n, 1n),
          S.shift(S.shift(S.sb.look(ups(e, s), j), e, 1n), 0n, 1n),
          up.s(ups(1n+e, s), H.sh(e, j, 1n)),
          Equal.cong(S.Tm, S.Tm, x => S.shift(x, 0n, 1n), S.sb.look(ups(1n+e, s), H.sh(e, j, 1n)), S.shift(S.sb.look(ups(e, s), j), e, 1n), ss.v(e, j, s))),
        Equal.trans(S.Tm,
          S.shift(S.shift(S.sb.look(ups(e, s), j), e, 1n), 0n, 1n),
          S.shift(S.shift(S.sb.look(ups(e, s), j), 0n, 1n), 1n+e, 1n),
          S.shift(S.sb.look(S.sb.up(ups(e, s)), 1n+j), 1n+e, 1n),
          H.s1(S.sb.look(ups(e, s), j), 0n, e),
          Equal.sym(S.Tm, S.shift(S.sb.look(S.sb.up(ups(e, s)), 1n+j), 1n+e, 1n), S.shift(S.shift(S.sb.look(ups(e, s), j), 0n, 1n), 1n+e, 1n),
            Equal.cong(S.Tm, S.Tm, x => S.shift(x, 1n+e, 1n), S.sb.look(S.sb.up(ups(e, s)), 1n+j), S.shift(S.sb.look(ups(e, s), j), 0n, 1n), up.s(ups(e, s), j)))))

def ss.l(t: S.Tm, +d: Nat, s: S.Sb) -> S.Tm:
  S.sub(S.shift(t, d, 1n), ups(1n+d, s))

def ss.r(t: S.Tm, +d: Nat, s: S.Sb) -> S.Tm:
  S.shift(S.sub(t, ups(d, s)), d, 1n)

# and on a term.
def ss(+t: S.Tm, +d: Nat, +s: S.Sb) -> {ss.l(t, d, s) == ss.r(t, d, s) : S.Tm}:
  match t:
    case S.Var{i}:
      %H.vsh(d, i, 1n) : {S.sub(_, ups(1n+d, s)) == S.shift(S.sb.look(ups(d, s), i), d, 1n) : S.Tm}
      ss.v(d, i, s)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss(ta, d, s), ss(tb, d, s))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, 1n+d, s), ss.r(tb, 1n+d, s), ss(ta, d, s), ss(tb, 1n+d, s))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, ss.l(ta, d, s), ss.r(ta, d, s), ss(ta, d, s))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss(ta, d, s), ss(tb, d, s))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, 1n+d, s), ss.r(tb, 1n+d, s), ss(ta, d, s), ss(tb, 1n+d, s))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, ss.l(ta, 1n+d, s), ss.r(ta, 1n+d, s), ss(ta, 1n+d, s))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss(ta, d, s), ss(tb, d, s))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, 1n+d, s), ss.r(tb, 1n+d, s), ss(ta, d, s), ss(tb, 1n+d, s))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss(ta, d, s), ss(tb, d, s))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, ss.l(ta, d, s), ss.r(ta, d, s), ss(ta, d, s))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss(ta, d, s), ss(tb, d, s))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, d, s), ss.r(tb, d, s), ss.l(tc, d, s), ss.r(tc, d, s), ss(ta, d, s), ss(tb, d, s), ss(tc, d, s))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, ss.l(ta, d, s), ss.r(ta, d, s), ss.l(tb, 1n+1n+d, s), ss.r(tb, 1n+1n+d, s), ss.l(tc, d, s), ss.r(tc, d, s), ss(ta, d, s), ss(tb, 1n+1n+d, s), ss(tc, d, s))

# Composition
# -----------

# us past its first n,
def dropl(n: Nat, us: List<&2, S.Tm>) -> List<&2, S.Tm>:
  match n us:
    case 0n vs:
      vs
    case 1n+p Nil{}:
      []
    case 1n+p Con{u, r}:
      dropl(p, r)

# and how far a variable past all of them goes: n past us, then m.
def cn(n: Nat, us: List<&2, S.Tm>, m: Nat) -> Nat:
  match n us:
    case 0n vs:
      m
    case 1n+p Nil{}:
      1n+cn(p, [], m)
    case 1n+p Con{u, r}:
      cn(p, r, m)

def cts(ts: List<&2, S.Tm>, n: Nat, +us: List<&2, S.Tm>, +m: Nat) -> List<&2, S.Tm>:
  match ts:
    case Nil{}:
      dropl(n, us)
    case Con{t, r}:
      S.sub(t, S.Sb{us, m}) <> cts(r, n, us, m)

# s1, then s2, as one substitution
def comp(s1: S.Sb, s2: S.Sb) -> S.Sb:
  match s1 s2:
    case S.Sb{ts, +n} S.Sb{+us, +m}:
      S.Sb{cts(ts, n, us, m), cn(n, us, m)}

def cn.nil(n: Nat, -m: Nat) -> {Nat.add(n, m) == cn(n, [], m) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      N.cong.suc(Nat.add(p, m), cn(p, [], m), cn.nil(p, m))

def drop.ar(j: Nat, +p: Nat, -m: Nat) -> {Nat.add(j, 1n+cn(p, [], m)) == Nat.add(Nat.add(j, 1n+p), m) : Nat}:
  %cn.nil(p, m) : {Nat.add(j, 1n+_) == Nat.add(Nat.add(j, 1n+p), m) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(j, 1n+p), m), Nat.add(j, 1n+Nat.add(p, m)), N.add.assoc(j, 1n+p, m))

def drop.at(+n: Nat, us: List<&2, S.Tm>, +j: Nat, +m: Nat) -> {S.sb.at(dropl(n, us), j, cn(n, us, m)) == S.sb.at(us, Nat.add(j, n), m) : S.Tm}:
  match n us:
    case 0n vs:
      %N.add0r(j) : {S.sb.at(vs, j, m) == S.sb.at(vs, _, m) : S.Tm}
      {==}
    case 1n+p Nil{}:
      T.e.var(Nat.add(j, 1n+cn(p, [], m)), Nat.add(Nat.add(j, 1n+p), m), drop.ar(j, p, m))
    case 1n+p Con{u, r}:
      %N.add.sucr(j, p) : {S.sb.at(dropl(p, r), j, cn(p, r, m)) == S.sb.at(u <> r, _, m) : S.Tm}
      drop.at(p, r, j, m)

def cat.at(ts: List<&2, S.Tm>, +i: Nat, +n: Nat, +us: List<&2, S.Tm>, +m: Nat) -> {S.sb.at(cts(ts, n, us, m), i, cn(n, us, m)) == S.sub(S.sb.at(ts, i, n), S.Sb{us, m}) : S.Tm}:
  match ts i:
    case Nil{} j:
      drop.at(n, us, j, m)
    case Con{t, r} 0n:
      {==}
    case Con{t, r} 1n+j:
      cat.at(r, j, n, us, m)

# The composition's variable is s1's, under s2.
def look.comp(s1: S.Sb, s2: S.Sb, +i: Nat) -> {S.sb.look(comp(s1, s2), i) == S.sub(S.sb.look(s1, i), s2) : S.Tm}:
  match s1 s2:
    case S.Sb{ts, +n} S.Sb{+us, +m}:
      cat.at(ts, i, n, us, m)

def drop.lift(n: Nat, us: List<&2, S.Tm>) -> {dropl(n, S.sb.lift(us)) == S.sb.lift(dropl(n, us)) : List<&2, S.Tm>}:
  match n us:
    case 0n vs:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{u, r}:
      drop.lift(p, r)

def e.con(-a: S.Tm, -b: S.Tm, -x: List<&2, S.Tm>, -y: List<&2, S.Tm>, e: {a == b : S.Tm}, f: {x == y : List<&2, S.Tm>}) -> {a <> x == b <> y : List<&2, S.Tm>}:
  %e : {a <> x == _ <> y : List<&2, S.Tm>}
  %f : {a <> x == a <> _ : List<&2, S.Tm>}
  {==}

def e.sb(-x: List<&2, S.Tm>, -y: List<&2, S.Tm>, -a: Nat, -b: Nat, e: {x == y : List<&2, S.Tm>}, f: {a == b : Nat}) -> {S.Sb{x, a} == S.Sb{y, b} : S.Sb}:
  %e : {S.Sb{x, a} == S.Sb{_, b} : S.Sb}
  %f : {S.Sb{x, a} == S.Sb{x, _} : S.Sb}
  {==}

def cts.lift(ts: List<&2, S.Tm>, +n: Nat, +us: List<&2, S.Tm>, +m: Nat) -> {cts(S.sb.lift(ts), 1n+n, S.Var{0n} <> S.sb.lift(us), 1n+m) == S.sb.lift(cts(ts, n, us, m)) : List<&2, S.Tm>}:
  match ts:
    case Nil{}:
      drop.lift(n, us)
    case Con{+t, r}:
      e.con(S.sub(S.shift(t, 0n, 1n), S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+m}), S.shift(S.sub(t, S.Sb{us, m}), 0n, 1n),
        cts(S.sb.lift(r), 1n+n, S.Var{0n} <> S.sb.lift(us), 1n+m), S.sb.lift(cts(r, n, us, m)),
        ss(t, 0n, S.Sb{us, m}), cts.lift(r, n, us, m))

def cn.lift(n: Nat, us: List<&2, S.Tm>, -m: Nat) -> {cn(n, S.sb.lift(us), 1n+m) == 1n+cn(n, us, m) : Nat}:
  match n us:
    case 0n vs:
      {==}
    case 1n+p Nil{}:
      N.cong.suc(cn(p, [], 1n+m), 1n+cn(p, [], m), cn.lift(p, [], m))
    case 1n+p Con{u, r}:
      cn.lift(p, r, m)

# Composition goes under a binder,
def comp.up(s1: S.Sb, s2: S.Sb) -> {comp(S.sb.up(s1), S.sb.up(s2)) == S.sb.up(comp(s1, s2)) : S.Sb}:
  match s1 s2:
    case S.Sb{+ts, +n} S.Sb{+us, +m}:
      e.sb(S.Var{0n} <> cts(S.sb.lift(ts), 1n+n, S.Var{0n} <> S.sb.lift(us), 1n+m), S.Var{0n} <> S.sb.lift(cts(ts, n, us, m)),
        cn(n, S.sb.lift(us), 1n+m), 1n+cn(n, us, m),
        e.con(S.Var{0n}, S.Var{0n}, cts(S.sb.lift(ts), 1n+n, S.Var{0n} <> S.sb.lift(us), 1n+m), S.sb.lift(cts(ts, n, us, m)), {==}, cts.lift(ts, n, us, m)),
        cn.lift(n, us, m))

# and under d of them.
def ups.comp(+d: Nat, +s1: S.Sb, +s2: S.Sb) -> {comp(ups(d, s1), ups(d, s2)) == ups(d, comp(s1, s2)) : S.Sb}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.trans(S.Sb, comp(S.sb.up(ups(e, s1)), S.sb.up(ups(e, s2))), S.sb.up(comp(ups(e, s1), ups(e, s2))), S.sb.up(ups(e, comp(s1, s2))),
        comp.up(ups(e, s1), ups(e, s2)),
        Equal.cong(S.Sb, S.Sb, x => S.sb.up(x), comp(ups(e, s1), ups(e, s2)), ups(e, comp(s1, s2)), ups.comp(e, s1, s2)))

def cc.l(t: S.Tm, +d: Nat, s1: S.Sb, s2: S.Sb) -> S.Tm:
  S.sub(t, ups(d, comp(s1, s2)))

def cc.r(t: S.Tm, +d: Nat, s1: S.Sb, s2: S.Sb) -> S.Tm:
  S.sub(S.sub(t, ups(d, s1)), ups(d, s2))

# Two substitutions are their composition: sub(t, comp(s1, s2)) is
# sub(sub(t, s1), s2), under any number of binders.
def cc(+t: S.Tm, +d: Nat, +s1: S.Sb, +s2: S.Sb) -> {cc.l(t, d, s1, s2) == cc.r(t, d, s1, s2) : S.Tm}:
  match t:
    case S.Var{i}:
      %ups.comp(d, s1, s2) : {S.sb.look(_, i) == S.sub(S.sb.look(ups(d, s1), i), ups(d, s2)) : S.Tm}
      look.comp(ups(d, s1), ups(d, s2), i)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, 1n+d, s1, s2), cc.r(tb, 1n+d, s1, s2), cc(ta, d, s1, s2), cc(tb, 1n+d, s1, s2))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc(ta, d, s1, s2))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, 1n+d, s1, s2), cc.r(tb, 1n+d, s1, s2), cc(ta, d, s1, s2), cc(tb, 1n+d, s1, s2))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, cc.l(ta, 1n+d, s1, s2), cc.r(ta, 1n+d, s1, s2), cc(ta, 1n+d, s1, s2))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, 1n+d, s1, s2), cc.r(tb, 1n+d, s1, s2), cc(ta, d, s1, s2), cc(tb, 1n+d, s1, s2))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc(ta, d, s1, s2))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, d, s1, s2), cc.r(tb, d, s1, s2), cc.l(tc, d, s1, s2), cc.r(tc, d, s1, s2), cc(ta, d, s1, s2), cc(tb, d, s1, s2), cc(tc, d, s1, s2))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, cc.l(ta, d, s1, s2), cc.r(ta, d, s1, s2), cc.l(tb, 1n+1n+d, s1, s2), cc.r(tb, 1n+1n+d, s1, s2), cc.l(tc, d, s1, s2), cc.r(tc, d, s1, s2), cc(ta, d, s1, s2), cc(tb, 1n+1n+d, s1, s2), cc(tc, d, s1, s2))
