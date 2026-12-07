import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Inv.bend as V

# The meet of two quantities (S.qmin) and a step.

# What a term is to a meet: one of the three quantities, or none of them.
# Each equation reads {plain == t}, so a rewrite by it puts the plain term
# where t is.
type QV<-t: S.Tm> is Data:
  QV.q0{e: {S.Lab{0n} == t : S.Tm}}
  QV.q1{e: {S.Lab{1n} == t : S.Tm}}
  QV.q2{e: {S.Lab{2n} == t : S.Tm}}
  QV.no{e: {None{} == S.q.of(t) : Maybe<&2, S.Q>}}

def qv(t: S.Tm) -> QV<t>:
  match t:
    case S.Lab{0n}:
      QV.q0{{==}}
    case S.Lab{1n}:
      QV.q1{{==}}
    case S.Lab{2n}:
      QV.q2{{==}}
    case S.Lab{3n+k}:
      QV.no{{==}}
    case S.Var{i}:
      QV.no{{==}}
    case S.Ref{k}:
      QV.no{{==}}
    case S.Ann{x, A}:
      QV.no{{==}}
    case S.Let{q, v, f}:
      QV.no{{==}}
    case S.Typ{q}:
      QV.no{{==}}
    case S.Min{a, b}:
      QV.no{{==}}
    case S.All{q, A, B}:
      QV.no{{==}}
    case S.Lam{q, f}:
      QV.no{{==}}
    case S.Ap{q, f, x}:
      QV.no{{==}}
    case S.Sig{q, A, B}:
      QV.no{{==}}
    case S.Tup{q, a, b}:
      QV.no{{==}}
    case S.Prj{h}:
      QV.no{{==}}
    case S.Enu{ks}:
      QV.no{{==}}
    case S.Mat{k, h, m}:
      QV.no{{==}}
    case S.Efq{}:
      QV.no{{==}}
    case S.Eql{a, b, A}:
      QV.no{{==}}
    case S.Rfl{}:
      QV.no{{==}}
    case S.Rwt{e, P, f}:
      QV.no{{==}}

# 0n absorbs a meet, on either side, and 2n on the right is its identity.
# (On the left both compute.)
def q0l.go(-b: S.Tm, v: QV<b>) -> {S.Lab{0n} == S.qmin(S.Lab{0n}, b) : S.Tm}:
  match v:
    case QV.q0{e}:
      %e : {S.Lab{0n} == S.qmin(S.Lab{0n}, _) : S.Tm}
      {==}
    case QV.q1{e}:
      %e : {S.Lab{0n} == S.qmin(S.Lab{0n}, _) : S.Tm}
      {==}
    case QV.q2{e}:
      %e : {S.Lab{0n} == S.qmin(S.Lab{0n}, _) : S.Tm}
      {==}
    case QV.no{e}:
      %e : {S.Lab{0n} == S.qmin.go(Some{S.Q0{}}, _, S.Lab{0n}, b) : S.Tm}
      {==}

def q0l(+b: S.Tm) -> {S.Lab{0n} == S.qmin(S.Lab{0n}, b) : S.Tm}:
  q0l.go(b, qv(b))

def q0r.go(-a: S.Tm, v: QV<a>) -> {S.Lab{0n} == S.qmin(a, S.Lab{0n}) : S.Tm}:
  match v:
    case QV.q0{e}:
      %e : {S.Lab{0n} == S.qmin(_, S.Lab{0n}) : S.Tm}
      {==}
    case QV.q1{e}:
      %e : {S.Lab{0n} == S.qmin(_, S.Lab{0n}) : S.Tm}
      {==}
    case QV.q2{e}:
      %e : {S.Lab{0n} == S.qmin(_, S.Lab{0n}) : S.Tm}
      {==}
    case QV.no{e}:
      %e : {S.Lab{0n} == S.qmin.go(_, Some{S.Q0{}}, a, S.Lab{0n}) : S.Tm}
      {==}

def q0r(+a: S.Tm) -> {S.Lab{0n} == S.qmin(a, S.Lab{0n}) : S.Tm}:
  q0r.go(a, qv(a))

def q2r.go(-a: S.Tm, v: QV<a>) -> {a == S.qmin(a, S.Lab{2n}) : S.Tm}:
  match v:
    case QV.q0{e}:
      %e : {_ == S.qmin(_, S.Lab{2n}) : S.Tm}
      {==}
    case QV.q1{e}:
      %e : {_ == S.qmin(_, S.Lab{2n}) : S.Tm}
      {==}
    case QV.q2{e}:
      %e : {_ == S.qmin(_, S.Lab{2n}) : S.Tm}
      {==}
    case QV.no{e}:
      %e : {a == S.qmin.go(_, Some{S.Q2{}}, a, S.Lab{2n}) : S.Tm}
      {==}

def q2r(+a: S.Tm) -> {a == S.qmin(a, S.Lab{2n}) : S.Tm}:
  q2r.go(a, qv(a))

def q2l.go(-b: S.Tm, v: QV<b>) -> {b == S.qmin(S.Lab{2n}, b) : S.Tm}:
  match v:
    case QV.q0{e}:
      %e : {_ == S.qmin(S.Lab{2n}, _) : S.Tm}
      {==}
    case QV.q1{e}:
      %e : {_ == S.qmin(S.Lab{2n}, _) : S.Tm}
      {==}
    case QV.q2{e}:
      %e : {_ == S.qmin(S.Lab{2n}, _) : S.Tm}
      {==}
    case QV.no{e}:
      %e : {b == S.qmin.go(Some{S.Q2{}}, _, S.Lab{2n}, b) : S.Tm}
      {==}

def q2l(+b: S.Tm) -> {b == S.qmin(S.Lab{2n}, b) : S.Tm}:
  q2l.go(b, qv(b))

# A step on each side of a meet is a step of the meet.
def qp(-bk: S.Book, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, va: QV<a>, vb: QV<b>, pa: S.Par<bk, a, A>, pb: S.Par<bk, b, B>) -> S.Par<bk, S.qmin(a, b), S.qmin(A, B)>:
  match va vb:
    case QV.q2{+ea} v:
      %ea : S.Par<bk, S.qmin(_, b), S.qmin(A, B)>
      %V.lab.to(bk, 2n, a, A, ea, pa) : S.Par<bk, S.qmin(S.Lab{2n}, b), S.qmin(_, B)>
      %q2l(b) : S.Par<bk, _, S.qmin(S.Lab{2n}, B)>
      %q2l(B) : S.Par<bk, b, _>
      pb
    case QV.q0{+ea} v:
      %ea : S.Par<bk, S.qmin(_, b), S.qmin(A, B)>
      %V.lab.to(bk, 0n, a, A, ea, pa) : S.Par<bk, S.qmin(S.Lab{0n}, b), S.qmin(_, B)>
      %q0l(b) : S.Par<bk, _, S.qmin(S.Lab{0n}, B)>
      %q0l(B) : S.Par<bk, S.Lab{0n}, _>
      S.Par.lab{0n, {==}, {==}}
    case QV.q1{+ea} QV.q2{+eb}:
      %ea : S.Par<bk, S.qmin(_, b), S.qmin(A, B)>
      %eb : S.Par<bk, S.qmin(S.Lab{1n}, _), S.qmin(A, B)>
      %V.lab.to(bk, 1n, a, A, ea, pa) : S.Par<bk, S.Lab{1n}, S.qmin(_, B)>
      %V.lab.to(bk, 2n, b, B, eb, pb) : S.Par<bk, S.Lab{1n}, S.qmin(S.Lab{1n}, _)>
      S.Par.lab{1n, {==}, {==}}
    case QV.q1{+ea} QV.q0{+eb}:
      %ea : S.Par<bk, S.qmin(_, b), S.qmin(A, B)>
      %eb : S.Par<bk, S.qmin(S.Lab{1n}, _), S.qmin(A, B)>
      %V.lab.to(bk, 1n, a, A, ea, pa) : S.Par<bk, S.Lab{0n}, S.qmin(_, B)>
      %V.lab.to(bk, 0n, b, B, eb, pb) : S.Par<bk, S.Lab{0n}, S.qmin(S.Lab{1n}, _)>
      S.Par.lab{0n, {==}, {==}}
    case QV.q1{+ea} QV.q1{+eb}:
      %ea : S.Par<bk, S.qmin(_, b), S.qmin(A, B)>
      %eb : S.Par<bk, S.qmin(S.Lab{1n}, _), S.qmin(A, B)>
      %V.lab.to(bk, 1n, a, A, ea, pa) : S.Par<bk, S.Lab{1n}, S.qmin(_, B)>
      %V.lab.to(bk, 1n, b, B, eb, pb) : S.Par<bk, S.Lab{1n}, S.qmin(S.Lab{1n}, _)>
      S.Par.lab{1n, {==}, {==}}
    case QV.q1{ea} QV.no{eb}:
      %eb : S.Par<bk, S.qmin.go(S.q.of(a), _, a, b), S.qmin(A, B)>
      %ea : S.Par<bk, S.qmin.go(S.q.of(_), None{}, a, b), S.qmin(A, B)>
      S.Par.meet{a, A, b, B, pa, pb, {==}, {==}}
    case QV.no{+ea} QV.q2{+eb}:
      %eb : S.Par<bk, S.qmin(a, _), S.qmin(A, B)>
      %ea : S.Par<bk, S.qmin.go(_, Some{S.Q2{}}, a, S.Lab{2n}), S.qmin(A, B)>
      %V.lab.to(bk, 2n, b, B, eb, pb) : S.Par<bk, a, S.qmin(A, _)>
      %q2r(A) : S.Par<bk, a, _>
      pa
    case QV.no{+ea} QV.q0{+eb}:
      %eb : S.Par<bk, S.qmin(a, _), S.qmin(A, B)>
      %ea : S.Par<bk, S.qmin.go(_, Some{S.Q0{}}, a, S.Lab{0n}), S.qmin(A, B)>
      %V.lab.to(bk, 0n, b, B, eb, pb) : S.Par<bk, S.Lab{0n}, S.qmin(A, _)>
      %q0r(A) : S.Par<bk, S.Lab{0n}, _>
      S.Par.lab{0n, {==}, {==}}
    case QV.no{ea} QV.q1{eb}:
      %ea : S.Par<bk, S.qmin.go(_, S.q.of(b), a, b), S.qmin(A, B)>
      %eb : S.Par<bk, S.qmin.go(None{}, S.q.of(_), a, b), S.qmin(A, B)>
      S.Par.meet{a, A, b, B, pa, pb, {==}, {==}}
    case QV.no{ea} QV.no{eb}:
      %ea : S.Par<bk, S.qmin.go(_, S.q.of(b), a, b), S.qmin(A, B)>
      %eb : S.Par<bk, S.qmin.go(None{}, _, a, b), S.qmin(A, B)>
      S.Par.meet{a, A, b, B, pa, pb, {==}, {==}}

def qmin.par(-bk: S.Book, +a: S.Tm, +b: S.Tm, +A: S.Tm, +B: S.Tm, pa: S.Par<bk, a, A>, pb: S.Par<bk, b, B>) -> S.Par<bk, S.qmin(a, b), S.qmin(A, B)>:
  qp(bk, a, b, A, B, qv(a), qv(b), pa, pb)
