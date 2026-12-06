import Base
import ../Spec.bend as S

# A term of the calculus as text, for reading.

def q(q: S.Q) -> String:
  match q:
    case S.Q0{}:
      "-"
    case S.Q1{}:
      ""
    case S.Q2{}:
      "+"

def nats(ks: List<&2, Nat>) -> String:
  match ks:
    case Nil{}:
      ""
    case Con{k, Nil{}}:
      Nat.show(k)
    case Con{k, Con{j, r}}:
      Nat.show(k) ++ "," ++ nats(Con{j, r})

def tm(t: S.Tm) -> String:
  match t:
    case S.Var{i}:
      "#" ++ Nat.show(i)
    case S.Ref{k}:
      "@" ++ Nat.show(k)
    case S.Ann{x, T}:
      "{" ++ tm(x) ++ " : " ++ tm(T) ++ "}"
    case S.Let{p, v, f}:
      "(let" ++ q(p) ++ " " ++ tm(v) ++ "; " ++ tm(f) ++ ")"
    case S.Typ{k}:
      "Kind(" ++ tm(k) ++ ")"
    case S.Min{a, b}:
      "(" ++ tm(a) ++ " <&> " ++ tm(b) ++ ")"
    case S.All{p, A, B}:
      "(@" ++ q(p) ++ tm(A) ++ " -> " ++ tm(B) ++ ")"
    case S.Lam{p, f}:
      "(\\" ++ q(p) ++ " " ++ tm(f) ++ ")"
    case S.Ap{p, f, x}:
      tm(f) ++ "(" ++ q(p) ++ tm(x) ++ ")"
    case S.Sig{p, A, B}:
      "(&" ++ q(p) ++ tm(A) ++ " -> " ++ tm(B) ++ ")"
    case S.Tup{p, a, b}:
      "<" ++ q(p) ++ tm(a) ++ ", " ++ tm(b) ++ ">"
    case S.Prj{h}:
      "prj " ++ tm(h)
    case S.Enu{ks}:
      "[" ++ nats(ks) ++ "]"
    case S.Lab{k}:
      "'" ++ Nat.show(k)
    case S.Mat{k, h, m}:
      "{'" ++ Nat.show(k) ++ ": " ++ tm(h) ++ " | " ++ tm(m) ++ "}"
    case S.Efq{}:
      "efq"
    case S.Eql{a, b, T}:
      "{" ++ tm(a) ++ " == " ++ tm(b) ++ " : " ++ tm(T) ++ "}"
    case S.Rfl{}:
      "refl"
    case S.Rwt{e, P, f}:
      "(%" ++ tm(e) ++ " : " ++ tm(P) ++ "; " ++ tm(f) ++ ")"
