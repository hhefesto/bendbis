import Base
import ../../Spec.bend as S
import ../Bend.bend as B
import ../Lower.bend as L
import ./Logic.bend as G

# The notation laws: read_show, lower_plain, lower_idem, lower_same.

# a text reads to the program it is: the reader's check is a Bool, and a
# Bool has one proof of being True
def rs(+t: String, b: Bool, +e: {B.valid(t) == b : Bool}, +ok: {B.valid(t) == True{} : Bool}) -> {B.read.go(t, b, e) == Some{B.Program{t, ok}} : Maybe<&2, B.Program>}:
  match b:
    case True{}:
      Equal.cong({B.valid(t) == True{} : Bool}, Maybe<&2, B.Program>, x => Some{B.Program{t, x}}, e, ok, G.uip(B.valid(t), e, ok))
    case False{}:
      Empty.absurd({None{} == Some{B.Program{t, ok}} : Maybe<&2, B.Program>}, (%e : G.So(_); %Equal.sym(Bool, B.valid(t), True{}, ok) : G.So(_); Unit{}))

def read_show(p: B.Program) -> {B.read(B.show(p)) == Some{p} : Maybe<&2, B.Program>}:
  match p:
    case B.Program{t, ok}:
      rs(t, B.valid(t), {==}, ok)

def lower_plain(+p: B.Program, h: {B.plain(p) == True{} : Bool}) -> {B.lower(p) == p : B.Program}:
  %Equal.sym(Bool, B.plain(p), True{}, h) : {B.lower.if(_, p) == p : B.Program}
  {==}

# lower(p) where p is not plain and the lowered text does not read
def low.none(+p: B.Program, er: {B.read(L.text(B.show(p), B.lib())) == None{} : Maybe<&2, B.Program>}, e: {B.plain(p) == False{} : Bool}) -> {B.lower(p) == p : B.Program}:
  %Equal.sym(Bool, B.plain(p), False{}, e) : {B.lower.if(_, p) == p : B.Program}
  %Equal.sym(Maybe<&2, B.Program>, B.read(L.text(B.show(p), B.lib())), None{}, er) : {B.lower.to(p, _) == p : B.Program}
  {==}

def idem.ok(c: Bool, +p: B.Program, +q: B.Program, ec: {B.plain(q) == c : Bool}, er: {B.read(L.text(B.show(p), B.lib())) == Some{q} : Maybe<&2, B.Program>}, e: {B.plain(p) == False{} : Bool}) -> {B.lower(B.lower.ok(c, p, q)) == B.lower.ok(c, p, q) : B.Program}:
  match c:
    case True{}:
      lower_plain(q, ec)
    case False{}:
      %Equal.sym(Bool, B.plain(p), False{}, e) : {B.lower.if(_, p) == p : B.Program}
      %Equal.sym(Maybe<&2, B.Program>, B.read(L.text(B.show(p), B.lib())), Some{q}, er) : {B.lower.to(p, _) == p : B.Program}
      %Equal.sym(Bool, B.plain(q), False{}, ec) : {B.lower.ok(_, p, q) == p : B.Program}
      {==}

def idem.to(+p: B.Program, r: Maybe<&2, B.Program>, er: {B.read(L.text(B.show(p), B.lib())) == r : Maybe<&2, B.Program>}, e: {B.plain(p) == False{} : Bool}) -> {B.lower(B.lower.to(p, r)) == B.lower.to(p, r) : B.Program}:
  match r:
    case None{}:
      low.none(p, er, e)
    case Some{+q}:
      idem.ok(B.plain(q), p, q, {==}, er, e)

def idem.if(pl: Bool, +p: B.Program, e: {B.plain(p) == pl : Bool}) -> {B.lower(B.lower.if(pl, p)) == B.lower.if(pl, p) : B.Program}:
  match pl:
    case True{}:
      lower_plain(p, e)
    case False{}:
      idem.to(p, B.read(L.text(B.show(p), B.lib())), {==}, e)

def lower_idem(+p: B.Program) -> {B.lower(B.lower(p)) == B.lower(p) : B.Program}:
  idem.if(B.plain(p), p, {==})

def lower_same(+p: B.Program) -> {B.core(B.lower(p)) == B.core(p) : Maybe<&2, S.Book>}:
  Equal.cong(B.Program, Maybe<&2, S.Book>, x => B.core.text(B.show(x)), B.lower(B.lower(p)), B.lower(p), lower_idem(p))
