import Base
import ../../Spec.bend as S
import ./Dev.bend as D

# Confluence: two paths from one term meet. From the triangle (Dev.bend):
# a step and a path from one term close with a path and a step (strip),
# and so two paths close with two paths (joins).
#
# A def may call itself only on a smaller part of an argument, the ones
# before it passed as they are, and those are read left to right. So the
# terms a path runs between stay erased, and what the proof needs of them
# when it runs comes after the path, with an equation: da is the first
# term's development, b2 and c2 the far ends.

def cast(-bk: S.Book, -a: S.Tm, -c: S.Tm, -b: S.Tm, -b2: S.Tm, e: {a == c : S.Tm}, eb: {b == b2 : S.Tm}, p: S.Par<bk, a, b>) -> S.Par<bk, c, b2>:
  %e : S.Par<bk, _, b2>
  %eb : S.Par<bk, a, _>
  p

def casts(-bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, -c2: S.Tm, e: {a == b : S.Tm}, ec: {c == c2 : S.Tm}, r: S.Pars<bk, a, c>) -> S.Pars<bk, b, c2>:
  %e : S.Pars<bk, _, c2>
  %ec : S.Pars<bk, a, _>
  r

def strip.go(-bk: S.Book, -b: S.Tm, -c: S.Tm, +da: S.Tm, pb: S.Par<bk, b, da>, r: &d: S.Tm -> (S.Pars<bk, da, d> & S.Par<bk, c, d>)) -> &d: S.Tm -> (S.Pars<bk, b, d> & S.Par<bk, c, d>):
  (d, (h1, h2)) = r
  (d, (S.Pars.step{da, pb, h1}, h2))

# The strip: a step a -> b and a path a ->* c close, by a path b ->* d
# and a step c -> d.
def strip(+bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, ps: S.Pars<bk, a, c>, +b2: S.Tm, +da: S.Tm, +eb: {b == b2 : S.Tm}, +eda: {D.dev(bk, a) == da : S.Tm}, p: S.Par<bk, a, b>) -> &d: S.Tm -> (S.Pars<bk, b, d> & S.Par<bk, c, d>):
  match ps:
    case S.Pars.refl{e}:
      (b2, (S.Pars.refl{eb}, cast(bk, a, c, b, b2, e, eb, p)))
    case S.Pars.step{+m, s, rest}:
      strip.go(bk, b, c, da, (%eda : S.Par<bk, b, _>; D.tri(bk, a, b, p)),
        strip(bk, m, da, c, rest, da, D.dev(bk, m), {==}, {==}, (%eda : S.Par<bk, m, _>; D.tri(bk, a, m, s))))

# what a strip gives, part by part
def st.w(-bk: S.Book, -b: S.Tm, -c: S.Tm, r: &d: S.Tm -> (S.Pars<bk, b, d> & S.Par<bk, c, d>)) -> S.Tm:
  (d, hs) = r
  d

def st.l(-bk: S.Book, -b: S.Tm, -c: S.Tm, r: &d: S.Tm -> (S.Pars<bk, b, d> & S.Par<bk, c, d>)) -> S.Pars<bk, b, st.w(bk, b, c, r)>:
  (d, (h1, h2)) = r
  h1

def st.r(-bk: S.Book, -b: S.Tm, -c: S.Tm, r: &d: S.Tm -> (S.Pars<bk, b, d> & S.Par<bk, c, d>)) -> S.Par<bk, c, st.w(bk, b, c, r)>:
  (d, (h1, h2)) = r
  h2

def joins.go(-bk: S.Book, -b: S.Tm, -c: S.Tm, +d1: S.Tm, h2: S.Par<bk, c, d1>, r: &d: S.Tm -> (S.Pars<bk, b, d> & S.Pars<bk, d1, d>)) -> &d: S.Tm -> (S.Pars<bk, b, d> & S.Pars<bk, c, d>):
  (d, (k1, k2)) = r
  (d, (k1, S.Pars.step{d1, h2, k2}))

# Two paths a ->* b and a ->* c close, by paths b ->* d and c ->* d.
def joins(+bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, l: S.Pars<bk, a, b>, +c2: S.Tm, +da: S.Tm, +ec: {c == c2 : S.Tm}, +eda: {D.dev(bk, a) == da : S.Tm}, +r: S.Pars<bk, a, c>) -> &d: S.Tm -> (S.Pars<bk, b, d> & S.Pars<bk, c, d>):
  match l:
    case S.Pars.refl{e}:
      (c2, (casts(bk, a, b, c, c2, e, ec, r), S.Pars.refl{ec}))
    case S.Pars.step{+m, +s, rest}:
      joins.go(bk, b, c, st.w(bk, m, c, strip(bk, a, m, c, r, m, da, {==}, eda, s)),
        st.r(bk, m, c, strip(bk, a, m, c, r, m, da, {==}, eda, s)),
        joins(bk, m, b, st.w(bk, m, c, strip(bk, a, m, c, r, m, da, {==}, eda, s)), rest,
          st.w(bk, m, c, strip(bk, a, m, c, r, m, da, {==}, eda, s)), D.dev(bk, m), {==}, {==},
          st.l(bk, m, c, strip(bk, a, m, c, r, m, da, {==}, eda, s))))
