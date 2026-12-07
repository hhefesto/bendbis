import Base

# A proof of Empty by a recursion that does not shrink: in its 0n case
# bad calls itself on 0n, which is its argument there, not a smaller one.
def bad(n: Nat) -> Empty:
  match n:
    case 0n:
      bad(0n)
    case 1n+p:
      bad(p)

law absurd:
  Empty

def absurd():
  bad(0n)
