import Base

# A map from names to values: a binary trie twelve levels deep on a hash
# of the name, with the names that share a hash in a list at each leaf.

type KV<-V: Data> is Data:
  KV{+k: String, +v: V}

type Tab<-V: Data> is Data:
  TN{}
  TL{+es: List<&2, KV<V>>}
  TB{+l: Tab<V>, +r: Tab<V>}

def hash.go(s: String, +h: Nat) -> Nat:
  match s:
    case SNil{}:
      h
    case SCon{Chr{x}, t}:
      hash.go(t, Nat.mod(Nat.add(Nat.mul(h, 31n), U32.to_nat(x)), 65521n))

def hash(s: String) -> Nat:
  hash.go(s, 7n)

def new(-V: Data) -> Tab<V>:
  TN{}

def hit.es(-V: Data, es: List<&2, KV<V>>, k: String) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{KV{j, v}, t}:
      String.eq(j, k)

def get.es(-V: Data, es: List<&2, KV<V>>, hit: Bool, +k: String) -> Maybe<&2, V>:
  match es hit:
    case Nil{} h:
      None{}
    case Con{KV{j, v}, t} True{}:
      Some{v}
    case Con{e, +t} False{}:
      get.es(V, t, hit.es(V, t, k), k)

def get.go(-V: Data, d: Nat, m: Tab<V>, +h: Nat, +k: String) -> Maybe<&2, V>:
  match d m:
    case 0n TL{+es}:
      get.es(V, es, hit.es(V, es, k), k)
    case 1n+p TB{l, r}:
      get.go(V, p, Bool.pick(Tab<V>, Nat.is_eq(Nat.mod(h, 2n), 0n), l, r), Nat.div(h, 2n), k)
    case e o:
      None{}

def get(-V: Data, m: Tab<V>, +k: String) -> Maybe<&2, V>:
  get.go(V, 12n, m, hash(k), k)

def set.pick(-V: Data, left: Bool, l: Tab<V>, r: Tab<V>, n: Tab<V>) -> Tab<V>:
  match left:
    case True{}:
      TB{n, r}
    case False{}:
      TB{l, n}

def set.go(-V: Data, d: Nat, m: Tab<V>, +h: Nat, k: String, v: V) -> Tab<V>:
  match d m:
    case 0n TL{es}:
      TL{Con{KV{k, v}, es}}
    case 0n o:
      TL{[KV{k, v}]}
    case 1n+p TB{+l, +r}:
      set.pick(V, Nat.is_eq(Nat.mod(h, 2n), 0n), l, r, set.go(V, p, Bool.pick(Tab<V>, Nat.is_eq(Nat.mod(h, 2n), 0n), l, r), Nat.div(h, 2n), k, v))
    case 1n+p o:
      set.pick(V, Nat.is_eq(Nat.mod(h, 2n), 0n), TN{}, TN{}, set.go(V, p, TN{}, Nat.div(h, 2n), k, v))

# m with k bound to v; a later binding hides an earlier one
def set(-V: Data, m: Tab<V>, +k: String, v: V) -> Tab<V>:
  set.go(V, 12n, m, hash(k), k, v)
