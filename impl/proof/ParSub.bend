import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Par.bend as P
import ./Inv.bend as V
import ./Qmin.bend as Q
import ./Inst.bend as I

# A step stays a step under a shift and under a substitution, and so
# under an instantiation. (Printed by impl/proof/par.sh, which says how.)

def mv(-bk: S.Book, -F: S.Tm -> S.Tm, -G: S.Tm -> S.Tm, -t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, p: S.Par<bk, F(t2), G(u2)>) -> S.Par<bk, F(t), G(u)>:
  V.mv(bk, F, G, t, t2, u, u2, et, eu, p)

# Under a shift
# -------------

def qm.shift(-bk: S.Book, +x: S.Tm, +y: S.Tm, +c: S.Tm, +d: S.Tm, +dp: Nat, vc: Q.QV<c>, vd: Q.QV<d>, px: S.Par<bk, x, S.shift(c, dp, 1n)>, py: S.Par<bk, y, S.shift(d, dp, 1n)>) -> S.Par<bk, S.Min{x, y}, S.shift(S.qmin(c, d), dp, 1n)>:
  match vc vd:
    case Q.QV.q2{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %Q.q2l(d) : S.Par<bk, S.Min{x, y}, S.shift(_, dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.shift(d, dp, 1n) == S.qmin(S.shift(_, dp, 1n), S.shift(d, dp, 1n)) : S.Tm}; Q.q2l(S.shift(d, dp, 1n)))}
    case Q.QV.q0{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %Q.q0l(d) : S.Par<bk, S.Min{x, y}, S.shift(_, dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin(S.shift(_, dp, 1n), S.shift(d, dp, 1n)) : S.Tm}; Q.q0l(S.shift(d, dp, 1n)))}
    case Q.QV.q1{+kc} Q.QV.q2{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(S.Lab{1n}, _), dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin(S.shift(_, dp, 1n), S.shift(d, dp, 1n)) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, S.shift(_, dp, 1n)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q0{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(S.Lab{1n}, _), dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin(S.shift(_, dp, 1n), S.shift(d, dp, 1n)) : S.Tm}; %kd : {S.Lab{0n} == S.qmin(S.Lab{1n}, S.shift(_, dp, 1n)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q1{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(S.Lab{1n}, _), dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin(S.shift(_, dp, 1n), S.shift(d, dp, 1n)) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, S.shift(_, dp, 1n)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.no{nd}:
      %kc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(_, d), dp, 1n)>
      %nd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(Some{S.Q1{}}, _, S.Lab{1n}, d), dp, 1n)>
      S.Par.min{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kc : {S.Min{S.Lab{1n}, S.shift(d, dp, 1n)} == S.Min{S.shift(_, dp, 1n), S.shift(d, dp, 1n)} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.q2{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(c, _), dp, 1n)>
      %nc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(_, Some{S.Q2{}}, c, S.Lab{2n}), dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kd : {S.shift(c, dp, 1n) == S.qmin(S.shift(c, dp, 1n), S.shift(_, dp, 1n)) : S.Tm}; Q.q2r(S.shift(c, dp, 1n)))}
    case Q.QV.no{nc} Q.QV.q0{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(c, _), dp, 1n)>
      %nc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(_, Some{S.Q0{}}, c, S.Lab{0n}), dp, 1n)>
      S.Par.meet{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kd : {S.Lab{0n} == S.qmin(S.shift(c, dp, 1n), S.shift(_, dp, 1n)) : S.Tm}; Q.q0r(S.shift(c, dp, 1n)))}
    case Q.QV.no{nc} Q.QV.q1{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin(c, _), dp, 1n)>
      %nc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(_, Some{S.Q1{}}, c, S.Lab{1n}), dp, 1n)>
      S.Par.min{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, (%kd : {S.Min{S.shift(c, dp, 1n), S.Lab{1n}} == S.Min{S.shift(c, dp, 1n), S.shift(_, dp, 1n)} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.no{nd}:
      %nc : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(_, S.q.of(d), c, d), dp, 1n)>
      %nd : S.Par<bk, S.Min{x, y}, S.shift(S.qmin.go(None{}, _, c, d), dp, 1n)>
      S.Par.min{x, S.shift(c, dp, 1n), y, S.shift(d, dp, 1n), px, py, {==}, {==}}

def ps(-bk: S.Book, -t: S.Tm, -u: S.Tm, st: S.Par<bk, t, u>, +dp: Nat) -> S.Par<bk, S.shift(t, dp, 1n), S.shift(u, dp, 1n)>:
  match st:
    case S.Par.var{i, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Var{i}, u, S.Var{i}, et, eu, P.refl(bk, S.shift(S.Var{i}, dp, 1n)))
    case S.Par.ref{k, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ref{k}, u, S.Ref{k}, et, eu, S.Par.ref{k, {==}, {==}})
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ann{x, A}, u, S.Ann{y, U}, et, eu,
        S.Par.ann{S.shift(x, dp, 1n), S.shift(y, dp, 1n), S.shift(A, dp, 1n), S.shift(U, dp, 1n), ps(bk, x, y, px, dp), ps(bk, A, U, pT, dp), {==}, {==}})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Let{q, v, f}, u, S.Let{q, w, g}, et, eu,
        S.Par.let{q, S.shift(v, dp, 1n), S.shift(w, dp, 1n), S.shift(f, 1n+dp, 1n), S.shift(g, 1n+dp, 1n), ps(bk, v, w, pv, dp), ps(bk, f, g, pf, 1n+dp), {==}, {==}})
    case S.Par.typ{q, r, pq, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Typ{q}, u, S.Typ{r}, et, eu,
        S.Par.typ{S.shift(q, dp, 1n), S.shift(r, dp, 1n), ps(bk, q, r, pq, dp), {==}, {==}})
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Min{a, b}, u, S.Min{c, d}, et, eu,
        S.Par.min{S.shift(a, dp, 1n), S.shift(c, dp, 1n), S.shift(b, dp, 1n), S.shift(d, dp, 1n), ps(bk, a, c, pa, dp), ps(bk, b, d, pb, dp), {==}, {==}})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.All{q, A, B}, u, S.All{q, C, D}, et, eu,
        S.Par.all{q, S.shift(A, dp, 1n), S.shift(C, dp, 1n), S.shift(B, 1n+dp, 1n), S.shift(D, 1n+dp, 1n), ps(bk, A, C, pA, dp), ps(bk, B, D, pB, 1n+dp), {==}, {==}})
    case S.Par.lam{q, r, f, g, pf, ok, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Lam{q, f}, u, S.Lam{r, g}, et, eu,
        S.Par.lam{q, r, S.shift(f, 1n+dp, 1n), S.shift(g, 1n+dp, 1n), ps(bk, f, g, pf, 1n+dp), ok, {==}, {==}})
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ap{q, f, x}, u, S.Ap{q, g, y}, et, eu,
        S.Par.ap{q, S.shift(f, dp, 1n), S.shift(g, dp, 1n), S.shift(x, dp, 1n), S.shift(y, dp, 1n), ps(bk, f, g, pf, dp), ps(bk, x, y, px, dp), {==}, {==}})
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu,
        S.Par.sig{q, S.shift(A, dp, 1n), S.shift(C, dp, 1n), S.shift(B, 1n+dp, 1n), S.shift(D, 1n+dp, 1n), ps(bk, A, C, pA, dp), ps(bk, B, D, pB, 1n+dp), {==}, {==}})
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu,
        S.Par.tup{q, S.shift(a, dp, 1n), S.shift(c, dp, 1n), S.shift(b, dp, 1n), S.shift(d, dp, 1n), ps(bk, a, c, pa, dp), ps(bk, b, d, pb, dp), {==}, {==}})
    case S.Par.prj{h, g, ph, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Prj{h}, u, S.Prj{g}, et, eu,
        S.Par.prj{S.shift(h, dp, 1n), S.shift(g, dp, 1n), ps(bk, h, g, ph, dp), {==}, {==}})
    case S.Par.enu{ks, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Enu{ks}, u, S.Enu{ks}, et, eu, S.Par.enu{ks, {==}, {==}})
    case S.Par.lab{k, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Lab{k}, u, S.Lab{k}, et, eu, S.Par.lab{k, {==}, {==}})
    case S.Par.mat{k, h, g, m, o, ph, pm, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Mat{k, h, m}, u, S.Mat{k, g, o}, et, eu,
        S.Par.mat{k, S.shift(h, dp, 1n), S.shift(g, dp, 1n), S.shift(m, dp, 1n), S.shift(o, dp, 1n), ps(bk, h, g, ph, dp), ps(bk, m, o, pm, dp), {==}, {==}})
    case S.Par.efq{et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Efq{}, u, S.Efq{}, et, eu, S.Par.efq{{==}, {==}})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu,
        S.Par.eql{S.shift(a, dp, 1n), S.shift(c, dp, 1n), S.shift(b, dp, 1n), S.shift(d, dp, 1n), S.shift(A, dp, 1n), S.shift(U, dp, 1n), ps(bk, a, c, pa, dp), ps(bk, b, d, pb, dp), ps(bk, A, U, pT, dp), {==}, {==}})
    case S.Par.rfl{et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Rfl{}, u, S.Rfl{}, et, eu, S.Par.rfl{{==}, {==}})
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Rwt{e, P, f}, u, S.Rwt{d, R, g}, et, eu,
        S.Par.rwt{S.shift(e, dp, 1n), S.shift(d, dp, 1n), S.shift(P, 1n+1n+dp, 1n), S.shift(R, 1n+1n+dp, 1n), S.shift(f, dp, 1n), S.shift(g, dp, 1n), ps(bk, e, d, pe, dp), ps(bk, P, R, pP, 1n+1n+dp), ps(bk, f, g, pf, dp), {==}, {==}})
    case S.Par.delta{k, A, +v, at, +closed, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ref{k}, u, v, et, eu,
        S.Par.delta{k, A, v, at, closed, {==}, I.closed.shift(v, dp, closed)})
    case S.Par.unann{x, y, A, px, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ann{x, A}, u, y, et, eu,
        S.Par.unann{S.shift(x, dp, 1n), S.shift(y, dp, 1n), S.shift(A, dp, 1n), ps(bk, x, y, px, dp), {==}, {==}})
    case S.Par.unlet{q, v, +w, f, +g, pv, pf, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Let{q, v, f}, u, S.inst(g, w), et, eu,
        S.Par.unlet{q, S.shift(v, dp, 1n), S.shift(w, dp, 1n), S.shift(f, 1n+dp, 1n), S.shift(g, 1n+dp, 1n), ps(bk, v, w, pv, dp), ps(bk, f, g, pf, 1n+dp), {==}, I.shift.inst(g, w, dp)})
    case S.Par.beta{q, r, f, +g, x, +y, pf, px, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ap{q, S.Lam{r, f}, x}, u, S.inst(g, y), et, eu,
        S.Par.beta{q, r, S.shift(f, 1n+dp, 1n), S.shift(g, 1n+dp, 1n), S.shift(x, dp, 1n), S.shift(y, dp, 1n), ps(bk, f, g, pf, 1n+dp), ps(bk, x, y, px, dp), {==}, I.shift.inst(g, y, dp)})
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, S.Ap{q, S.Ap{S.q.fld(r, q), g, c}, d}, et, eu,
        S.Par.split{q, r, S.shift(h, dp, 1n), S.shift(g, dp, 1n), S.shift(a, dp, 1n), S.shift(c, dp, 1n), S.shift(b, dp, 1n), S.shift(d, dp, 1n), ps(bk, h, g, ph, dp), ps(bk, a, c, pa, dp), ps(bk, b, d, pb, dp), {==}, {==}})
    case S.Par.hit{q, k, h, g, m, ph, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, g, et, eu,
        S.Par.hit{q, k, S.shift(h, dp, 1n), S.shift(g, dp, 1n), S.shift(m, dp, 1n), ps(bk, h, g, ph, dp), {==}, {==}})
    case S.Par.miss{q, j, k, h, m, o, ne, pm, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, S.Ap{q, o, S.Lab{j}}, et, eu,
        S.Par.miss{q, j, k, S.shift(h, dp, 1n), S.shift(m, dp, 1n), S.shift(o, dp, 1n), ne, ps(bk, m, o, pm, dp), {==}, {==}})
    case S.Par.cast{P, f, g, pf, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Rwt{S.Rfl{}, P, f}, u, g, et, eu,
        S.Par.cast{S.shift(P, 1n+1n+dp, 1n), S.shift(f, dp, 1n), S.shift(g, dp, 1n), ps(bk, f, g, pf, dp), {==}, {==}})
    case S.Par.meet{a, +c, b, +d, pa, pb, et, eu}:
      mv(bk, w => S.shift(w, dp, 1n), w => S.shift(w, dp, 1n), t, S.Min{a, b}, u, S.qmin(c, d), et, eu,
        qm.shift(bk, S.shift(a, dp, 1n), S.shift(b, dp, 1n), c, d, dp, Q.qv(c), Q.qv(d), ps(bk, a, c, pa, dp), ps(bk, b, d, pb, dp)))

# Under a substitution
# --------------------

# Two lists of terms, each term of the first a step from its like in the
# second.
type ParL<-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>> is Data:
  ParL.nil{et: {ts == [] : List<&2, S.Tm>}, eu: {us == [] : List<&2, S.Tm>}}
  ParL.con{t: S.Tm, u: S.Tm, r: List<&2, S.Tm>, v: List<&2, S.Tm>, p: S.Par<bk, t, u>, ps: ParL<bk, r, v>, et: {ts == t <> r : List<&2, S.Tm>}, eu: {us == u <> v : List<&2, S.Tm>}}

def mvl(-bk: S.Book, -F: List<&2, S.Tm> -> S.Tm, -ts: List<&2, S.Tm>, -ts2: List<&2, S.Tm>, -us: List<&2, S.Tm>, -us2: List<&2, S.Tm>, et: {ts == ts2 : List<&2, S.Tm>}, eu: {us == us2 : List<&2, S.Tm>}, p: S.Par<bk, F(ts2), F(us2)>) -> S.Par<bk, F(ts), F(us)>:
  %Equal.sym(List<&2, S.Tm>, ts, ts2, et) : S.Par<bk, F(_), F(us)>
  %Equal.sym(List<&2, S.Tm>, us, us2, eu) : S.Par<bk, F(ts2), F(_)>
  p

# so are their terms at i,
def at(-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>, pl: ParL<bk, ts, us>, +i: Nat, +n: Nat) -> S.Par<bk, S.sb.at(ts, i, n), S.sb.at(us, i, n)>:
  match pl i:
    case ParL.nil{et, eu} j:
      mvl(bk, w => S.sb.at(w, j, n), ts, [], us, [], et, eu, S.Par.var{Nat.add(j, n), {==}, {==}})
    case ParL.con{x, y, r, v, p, rest, et, eu} 0n:
      mvl(bk, w => S.sb.at(w, 0n, n), ts, x <> r, us, y <> v, et, eu, p)
    case ParL.con{x, y, r, v, p, rest, et, eu} 1n+j:
      mvl(bk, w => S.sb.at(w, 1n+j, n), ts, x <> r, us, y <> v, et, eu, at(bk, r, v, rest, j, n))

# and the lists under a binder.
def lift(-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.sb.lift(ts), S.sb.lift(us)>:
  match pl:
    case ParL.nil{et, eu}:
      ParL.nil{Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), ts, [], et), Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), us, [], eu)}
    case ParL.con{x, y, r, v, p, rest, et, eu}:
      ParL.con{S.shift(x, 0n, 1n), S.shift(y, 0n, 1n), S.sb.lift(r), S.sb.lift(v), ps(bk, x, y, p, 0n), lift(bk, r, v, rest),
        Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), ts, x <> r, et), Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), us, y <> v, eu)}

def up(-bk: S.Book, ts: List<&2, S.Tm>, us: List<&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us)>:
  ParL.con{S.Var{0n}, S.Var{0n}, S.sb.lift(ts), S.sb.lift(us), S.Par.var{0n, {==}, {==}}, lift(bk, ts, us, pl), {==}, {==}}

def qm.sub(-bk: S.Book, +x: S.Tm, +y: S.Tm, +c: S.Tm, +d: S.Tm, +us: List<&2, S.Tm>, +n: Nat, vc: Q.QV<c>, vd: Q.QV<d>, px: S.Par<bk, x, S.sub(c, S.Sb{us, n})>, py: S.Par<bk, y, S.sub(d, S.Sb{us, n})>) -> S.Par<bk, S.Min{x, y}, S.sub(S.qmin(c, d), S.Sb{us, n})>:
  match vc vd:
    case Q.QV.q2{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %Q.q2l(d) : S.Par<bk, S.Min{x, y}, S.sub(_, S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.sub(d, S.Sb{us, n}) == S.qmin(S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})) : S.Tm}; Q.q2l(S.sub(d, S.Sb{us, n})))}
    case Q.QV.q0{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %Q.q0l(d) : S.Par<bk, S.Min{x, y}, S.sub(_, S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin(S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})) : S.Tm}; Q.q0l(S.sub(d, S.Sb{us, n})))}
    case Q.QV.q1{+kc} Q.QV.q2{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(S.Lab{1n}, _), S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin(S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, S.sub(_, S.Sb{us, n})) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q0{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(S.Lab{1n}, _), S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin(S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})) : S.Tm}; %kd : {S.Lab{0n} == S.qmin(S.Lab{1n}, S.sub(_, S.Sb{us, n})) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q1{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(S.Lab{1n}, _), S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin(S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, S.sub(_, S.Sb{us, n})) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.no{nd}:
      %kc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(_, d), S.Sb{us, n})>
      %nd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(Some{S.Q1{}}, _, S.Lab{1n}, d), S.Sb{us, n})>
      S.Par.min{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kc : {S.Min{S.Lab{1n}, S.sub(d, S.Sb{us, n})} == S.Min{S.sub(_, S.Sb{us, n}), S.sub(d, S.Sb{us, n})} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.q2{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(c, _), S.Sb{us, n})>
      %nc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(_, Some{S.Q2{}}, c, S.Lab{2n}), S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kd : {S.sub(c, S.Sb{us, n}) == S.qmin(S.sub(c, S.Sb{us, n}), S.sub(_, S.Sb{us, n})) : S.Tm}; Q.q2r(S.sub(c, S.Sb{us, n})))}
    case Q.QV.no{nc} Q.QV.q0{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(c, _), S.Sb{us, n})>
      %nc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(_, Some{S.Q0{}}, c, S.Lab{0n}), S.Sb{us, n})>
      S.Par.meet{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kd : {S.Lab{0n} == S.qmin(S.sub(c, S.Sb{us, n}), S.sub(_, S.Sb{us, n})) : S.Tm}; Q.q0r(S.sub(c, S.Sb{us, n})))}
    case Q.QV.no{nc} Q.QV.q1{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin(c, _), S.Sb{us, n})>
      %nc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(_, Some{S.Q1{}}, c, S.Lab{1n}), S.Sb{us, n})>
      S.Par.min{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, (%kd : {S.Min{S.sub(c, S.Sb{us, n}), S.Lab{1n}} == S.Min{S.sub(c, S.Sb{us, n}), S.sub(_, S.Sb{us, n})} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.no{nd}:
      %nc : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(_, S.q.of(d), c, d), S.Sb{us, n})>
      %nd : S.Par<bk, S.Min{x, y}, S.sub(S.qmin.go(None{}, _, c, d), S.Sb{us, n})>
      S.Par.min{x, S.sub(c, S.Sb{us, n}), y, S.sub(d, S.Sb{us, n}), px, py, {==}, {==}}

def psub(-bk: S.Book, -t: S.Tm, -u: S.Tm, st: S.Par<bk, t, u>, +ts: List<&2, S.Tm>, +us: List<&2, S.Tm>, +n: Nat, +pl: ParL<bk, ts, us>) -> S.Par<bk, S.sub(t, S.Sb{ts, n}), S.sub(u, S.Sb{us, n})>:
  match st:
    case S.Par.var{i, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Var{i}, u, S.Var{i}, et, eu, at(bk, ts, us, pl, i, n))
    case S.Par.ref{k, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ref{k}, u, S.Ref{k}, et, eu, S.Par.ref{k, {==}, {==}})
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ann{x, A}, u, S.Ann{y, U}, et, eu,
        S.Par.ann{S.sub(x, S.Sb{ts, n}), S.sub(y, S.Sb{us, n}), S.sub(A, S.Sb{ts, n}), S.sub(U, S.Sb{us, n}), psub(bk, x, y, px, ts, us, n, pl), psub(bk, A, U, pT, ts, us, n, pl), {==}, {==}})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Let{q, v, f}, u, S.Let{q, w, g}, et, eu,
        S.Par.let{q, S.sub(v, S.Sb{ts, n}), S.sub(w, S.Sb{us, n}), S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(g, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), psub(bk, v, w, pv, ts, us, n, pl), psub(bk, f, g, pf, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), {==}, {==}})
    case S.Par.typ{q, r, pq, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Typ{q}, u, S.Typ{r}, et, eu,
        S.Par.typ{S.sub(q, S.Sb{ts, n}), S.sub(r, S.Sb{us, n}), psub(bk, q, r, pq, ts, us, n, pl), {==}, {==}})
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Min{a, b}, u, S.Min{c, d}, et, eu,
        S.Par.min{S.sub(a, S.Sb{ts, n}), S.sub(c, S.Sb{us, n}), S.sub(b, S.Sb{ts, n}), S.sub(d, S.Sb{us, n}), psub(bk, a, c, pa, ts, us, n, pl), psub(bk, b, d, pb, ts, us, n, pl), {==}, {==}})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.All{q, A, B}, u, S.All{q, C, D}, et, eu,
        S.Par.all{q, S.sub(A, S.Sb{ts, n}), S.sub(C, S.Sb{us, n}), S.sub(B, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(D, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), psub(bk, A, C, pA, ts, us, n, pl), psub(bk, B, D, pB, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), {==}, {==}})
    case S.Par.lam{q, r, f, g, pf, ok, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Lam{q, f}, u, S.Lam{r, g}, et, eu,
        S.Par.lam{q, r, S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(g, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), psub(bk, f, g, pf, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), ok, {==}, {==}})
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ap{q, f, x}, u, S.Ap{q, g, y}, et, eu,
        S.Par.ap{q, S.sub(f, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), S.sub(x, S.Sb{ts, n}), S.sub(y, S.Sb{us, n}), psub(bk, f, g, pf, ts, us, n, pl), psub(bk, x, y, px, ts, us, n, pl), {==}, {==}})
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu,
        S.Par.sig{q, S.sub(A, S.Sb{ts, n}), S.sub(C, S.Sb{us, n}), S.sub(B, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(D, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), psub(bk, A, C, pA, ts, us, n, pl), psub(bk, B, D, pB, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), {==}, {==}})
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu,
        S.Par.tup{q, S.sub(a, S.Sb{ts, n}), S.sub(c, S.Sb{us, n}), S.sub(b, S.Sb{ts, n}), S.sub(d, S.Sb{us, n}), psub(bk, a, c, pa, ts, us, n, pl), psub(bk, b, d, pb, ts, us, n, pl), {==}, {==}})
    case S.Par.prj{h, g, ph, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Prj{h}, u, S.Prj{g}, et, eu,
        S.Par.prj{S.sub(h, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), psub(bk, h, g, ph, ts, us, n, pl), {==}, {==}})
    case S.Par.enu{ks, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Enu{ks}, u, S.Enu{ks}, et, eu, S.Par.enu{ks, {==}, {==}})
    case S.Par.lab{k, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Lab{k}, u, S.Lab{k}, et, eu, S.Par.lab{k, {==}, {==}})
    case S.Par.mat{k, h, g, m, o, ph, pm, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Mat{k, h, m}, u, S.Mat{k, g, o}, et, eu,
        S.Par.mat{k, S.sub(h, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), S.sub(m, S.Sb{ts, n}), S.sub(o, S.Sb{us, n}), psub(bk, h, g, ph, ts, us, n, pl), psub(bk, m, o, pm, ts, us, n, pl), {==}, {==}})
    case S.Par.efq{et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Efq{}, u, S.Efq{}, et, eu, S.Par.efq{{==}, {==}})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu,
        S.Par.eql{S.sub(a, S.Sb{ts, n}), S.sub(c, S.Sb{us, n}), S.sub(b, S.Sb{ts, n}), S.sub(d, S.Sb{us, n}), S.sub(A, S.Sb{ts, n}), S.sub(U, S.Sb{us, n}), psub(bk, a, c, pa, ts, us, n, pl), psub(bk, b, d, pb, ts, us, n, pl), psub(bk, A, U, pT, ts, us, n, pl), {==}, {==}})
    case S.Par.rfl{et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Rfl{}, u, S.Rfl{}, et, eu, S.Par.rfl{{==}, {==}})
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Rwt{e, P, f}, u, S.Rwt{d, R, g}, et, eu,
        S.Par.rwt{S.sub(e, S.Sb{ts, n}), S.sub(d, S.Sb{us, n}), S.sub(P, S.Sb{S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), 1n+1n+n}), S.sub(R, S.Sb{S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(us)), 1n+1n+n}), S.sub(f, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), psub(bk, e, d, pe, ts, us, n, pl), psub(bk, P, R, pP, S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(us)), 1n+1n+n, up(bk, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), up(bk, ts, us, pl))), psub(bk, f, g, pf, ts, us, n, pl), {==}, {==}})
    case S.Par.delta{k, A, +v, at, +closed, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ref{k}, u, v, et, eu,
        S.Par.delta{k, A, v, at, closed, {==}, I.closed.sub(v, S.Sb{us, n}, closed)})
    case S.Par.unann{x, y, A, px, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ann{x, A}, u, y, et, eu,
        S.Par.unann{S.sub(x, S.Sb{ts, n}), S.sub(y, S.Sb{us, n}), S.sub(A, S.Sb{ts, n}), psub(bk, x, y, px, ts, us, n, pl), {==}, {==}})
    case S.Par.unlet{q, v, +w, f, +g, pv, pf, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Let{q, v, f}, u, S.inst(g, w), et, eu,
        S.Par.unlet{q, S.sub(v, S.Sb{ts, n}), S.sub(w, S.Sb{us, n}), S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(g, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), psub(bk, v, w, pv, ts, us, n, pl), psub(bk, f, g, pf, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), {==}, I.inst.sub(g, w, S.Sb{us, n})})
    case S.Par.beta{q, r, f, +g, x, +y, pf, px, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ap{q, S.Lam{r, f}, x}, u, S.inst(g, y), et, eu,
        S.Par.beta{q, r, S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), S.sub(g, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+n}), S.sub(x, S.Sb{ts, n}), S.sub(y, S.Sb{us, n}), psub(bk, f, g, pf, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us), 1n+n, up(bk, ts, us, pl)), psub(bk, x, y, px, ts, us, n, pl), {==}, I.inst.sub(g, y, S.Sb{us, n})})
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, S.Ap{q, S.Ap{S.q.fld(r, q), g, c}, d}, et, eu,
        S.Par.split{q, r, S.sub(h, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), S.sub(a, S.Sb{ts, n}), S.sub(c, S.Sb{us, n}), S.sub(b, S.Sb{ts, n}), S.sub(d, S.Sb{us, n}), psub(bk, h, g, ph, ts, us, n, pl), psub(bk, a, c, pa, ts, us, n, pl), psub(bk, b, d, pb, ts, us, n, pl), {==}, {==}})
    case S.Par.hit{q, k, h, g, m, ph, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, g, et, eu,
        S.Par.hit{q, k, S.sub(h, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), S.sub(m, S.Sb{ts, n}), psub(bk, h, g, ph, ts, us, n, pl), {==}, {==}})
    case S.Par.miss{q, j, k, h, m, o, ne, pm, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, S.Ap{q, o, S.Lab{j}}, et, eu,
        S.Par.miss{q, j, k, S.sub(h, S.Sb{ts, n}), S.sub(m, S.Sb{ts, n}), S.sub(o, S.Sb{us, n}), ne, psub(bk, m, o, pm, ts, us, n, pl), {==}, {==}})
    case S.Par.cast{P, f, g, pf, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Rwt{S.Rfl{}, P, f}, u, g, et, eu,
        S.Par.cast{S.sub(P, S.Sb{S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), 1n+1n+n}), S.sub(f, S.Sb{ts, n}), S.sub(g, S.Sb{us, n}), psub(bk, f, g, pf, ts, us, n, pl), {==}, {==}})
    case S.Par.meet{a, +c, b, +d, pa, pb, et, eu}:
      mv(bk, w => S.sub(w, S.Sb{ts, n}), w => S.sub(w, S.Sb{us, n}), t, S.Min{a, b}, u, S.qmin(c, d), et, eu,
        qm.sub(bk, S.sub(a, S.Sb{ts, n}), S.sub(b, S.Sb{ts, n}), c, d, us, n, Q.qv(c), Q.qv(d), psub(bk, a, c, pa, ts, us, n, pl), psub(bk, b, d, pb, ts, us, n, pl)))

# So a step in a body and a step in what is put for its variable are a
# step of the instantiation.
def inst(-bk: S.Book, -f: S.Tm, -g: S.Tm, +v: S.Tm, +w: S.Tm, pf: S.Par<bk, f, g>, pv: S.Par<bk, v, w>) -> S.Par<bk, S.inst(f, v), S.inst(g, w)>:
  psub(bk, f, g, pf, [v], [w], 0n, ParL.con{v, w, [], [], pv, ParL.nil{{==}, {==}}, {==}, {==}})
