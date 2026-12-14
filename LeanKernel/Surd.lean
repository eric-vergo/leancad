/-
Exact numbers: finite sums `q₁√n₁ + q₂√n₂ + …`, each `q` rational and each `n` a whole number
with no square factor, or none that was found: where two in a sum are multiples of one root they are put
together, and two sums are the same if their difference is nothing. Their signs are told exactly, so no test in
the kernel has a tolerance.
-/
namespace LeanKernel

/-- A sum of `q * √n` over its pairs `(n, q)`: `n` rising and square-free, no `q` zero. -/
structure Surd where
  terms : List (Nat × Rat)
deriving DecidableEq, Repr, Inhabited

namespace Surd

def ofRat (q : Rat) : Surd := ⟨if q = 0 then [] else [(1, q)]⟩

instance : Coe Rat Surd := ⟨ofRat⟩
instance (n : Nat) : OfNat Surd n := ⟨ofRat n⟩

/-- The root of a whole number, rounded down, by bits from `2^k` down. -/
def isqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r =>
    let t := r + 2 ^ k
    isqrtBits n k (if t * t ≤ n then t else r)

def isqrt (n : Nat) : Nat := isqrtBits n (n.log2 / 2 + 1) 0

/-- One more term in a sum, put in its place by its root. -/
def put (n : Nat) (q : Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => if q = 0 then [] else [(n, q)]
  | (m, r) :: rest =>
    if q = 0 then (m, r) :: rest
    else if n < m then (n, q) :: (m, r) :: rest
    else if n = m then (if q + r = 0 then rest else (m, q + r) :: rest)
    else (m, r) :: put n q rest

/-- Below this every square in a number is found (`rootParts`). -/
def told : Nat := 20000 * 20000 * 20000

/-- What a number leaves over by 64 · 63 · 65 · 11 · 17 · 19 · 23 · 31, which is asked of every root there is and fits a word. -/
def residues : Nat := 663924381120

/-- Whether what a product leaves over by each of those is what a square may. (A bit to each that may.) -/
def mayBeSquare (r s : Nat) : Bool :=
  [(64, 0x202021202030213), (63, 0x402483012450293), (65, 0x1218a019866014613), (11, 0x23b), (17, 0x1a317), (19, 0x30af3), (23, 0x5335f), (31, 0x121d47b7)].all fun (p, squares) =>
    Nat.testBit squares ((r % p) * (s % p) % p)

/-- `k` where `√n = k √m`, of two roots that are written otherwise: `n m` is then a square, which is asked first
by what it leaves over. -/
def ratio? (n m : Nat) : Option Rat :=
  if n < told && m < told || m = 0 || !mayBeSquare (n % residues) (m % residues) then none
  else let r := isqrt (n * m); if r * r = n * m then some (mkRat r m) else none

/-- One more term in a sum, with one it is a multiple of if there is one. -/
def insert (n : Nat) (q : Rat) (l : List (Nat × Rat)) : List (Nat × Rat) :=
  match l.findSome? fun t => if n = t.1 then none else (ratio? n t.1).map (t.1, ·) with
  | some (m, k) => put m (q * k) l
  | none => put n q l

def add (a b : Surd) : Surd := ⟨a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩

def neg (a : Surd) : Surd := ⟨a.terms.map fun t => (t.1, -t.2)⟩

def scale (n : Nat) (q : Rat) (b : List (Nat × Rat)) : List (Nat × Rat) :=
  b.foldr (fun t acc =>
    let g := Nat.gcd n t.1
    insert (n / g * (t.1 / g)) (q * t.2 * g) acc) []

/-- `√m √n = g √(m/g · n/g)`, `g` their greatest common divisor. -/
def mul (a b : Surd) : Surd :=
  ⟨a.terms.foldr (fun t acc => (scale t.1 t.2 b.terms).foldr (fun s acc => insert s.1 s.2 acc) acc) []⟩

instance : Add Surd := ⟨add⟩
instance : Neg Surd := ⟨neg⟩
instance : Sub Surd := ⟨fun a b => a + -b⟩
instance : Mul Surd := ⟨mul⟩

def isZero (a : Surd) : Bool := a.terms.isEmpty
/-- The same number, however it is written. -/
instance : BEq Surd := ⟨fun a b => a.terms == b.terms || ((a.terms ++ b.terms).any (·.1 ≥ told) && (a - b).isZero)⟩

/-- The value where it is rational. -/
def rat? (a : Surd) : Option Rat :=
  match a.terms with
  | [] => some 0
  | [(1, q)] => some q
  | _ => none

/-- `n` less every factor `p` it has, and how many those were. -/
def strip (p : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, n, k => (n, k)
  | fuel + 1, n, k => if n % p = 0 then strip p fuel (n / p) (k + 1) else (n, k)

def stripped (p n : Nat) : Nat × Nat := if p ≤ 1 || n = 0 then (n, 0) else strip p n.log2 n 0

/-- `a + b√p` apart: the terms with an even number of factors `p`, and those with an odd one,
over `√p`. -/
def part (p : Nat) (a : Surd) : Surd × Surd :=
  let both := a.terms.foldr (fun (t : Nat × Rat) (acc : List (Nat × Rat) × List (Nat × Rat)) =>
    let nk := stripped p t.1
    let q : Rat := t.2 * ((p ^ (nk.2 / 2) : Nat) : Rat)
    if nk.2 % 2 = 0 then (insert nk.1 q acc.1, acc.2) else (acc.1, insert nk.1 q acc.2)) ([], [])
  (Surd.mk both.1, Surd.mk both.2)

/-- A divisor of the numbers under the roots such that each of them, less its factors of it,
shares nothing with it: no factoring is wanted for one. -/
def prime? (a : Surd) : Option Nat :=
  (a.terms.find? fun t => t.1 ≠ 1).map fun t =>
    let once := fun p => a.terms.foldl (fun p s =>
      let g := Nat.gcd p s.1
      if g = 1 then p else
        let h := Nat.gcd g (stripped g s.1).1
        if h = 1 then g else h) p
    let rec go : Nat → Nat → Nat
      | 0, p => p
      | fuel + 1, p => let q := once p; if q = p then p else go fuel q
    go t.1.log2 t.1

/-- The sign of `a + b√p` from those of `a`, `b` and `a² - p b²`, which has no `√p` in it.
`fuel` is the most primes under the roots. -/
def signIn : Nat → Surd → Int
  | 0, _ => 0
  | fuel + 1, x =>
    match prime? x with
    | none => match x.terms with
      | [] => 0
      | t :: _ => if t.2 < 0 then -1 else if t.2 = 0 then 0 else 1
    | some p =>
      let (a, b) := part p x
      let sa := signIn fuel a
      let sb := signIn fuel b
      if sb = 0 then sa else if sa = 0 then sb else if sa = sb then sa
      else sa * signIn fuel (a * a - ofRat p * b * b)

/-- The root of a whole number, rounded down, from one above it, by Newton's way: each is nearer till it is there. -/
def rootFrom (n : Nat) : Nat → Nat → Nat
  | 0, r => isqrtBits n (n.log2 / 2 + 1) 0 + 0 * r
  | fuel + 1, r => let t := (r + n / r) / 2; if t < r then rootFrom n fuel t else r

/-- `|q| √n · 2^p` rounded down twice: less than two below it. -/
def about (p : Int) (n : Nat) (q : Rat) : Nat :=
  let top := q.num.natAbs * q.num.natAbs * n; let low := q.den * q.den
  let w := if p ≥ 0 then (top <<< (2 * p.toNat)) / low else top / (low <<< (2 * (-p).toNat))
  rootFrom w 40 (2 ^ (w.log2 / 2 + 1))

/-- The sign where it can be told from each term as near as `bits` bits of the largest: none where they
come too near to nothing for that. -/
def signBy (bits : Nat) (x : Surd) : Option Int :=
  let size := fun (t : Nat × Rat) => ((t.2.num.natAbs.log2 * 2 + t.1.log2 : Nat) : Int) - 2 * (t.2.den.log2 : Int)
  let most := x.terms.foldl (fun m t => max m (size t)) (match x.terms with | t :: _ => size t | [] => 0)
  let p := (bits : Int) - most / 2
  let sum : Int := x.terms.foldl (fun s t => let a : Int := about p t.1 t.2; if t.2.num < 0 then s - a else s + a) 0
  if sum.natAbs < 2 * x.terms.length then none else some (if sum < 0 then -1 else 1)

def sign (x : Surd) : Int :=
  match x.terms with
  | [] => 0
  | [t] => if t.2.num < 0 then -1 else if t.2.num = 0 || t.1 = 0 then 0 else 1
  | _ => ((signBy 60 x).orElse fun _ => signBy 240 x).getD (signIn 64 x)

def lt (a b : Surd) : Bool := sign (a - b) < 0
def le (a b : Surd) : Bool := sign (a - b) ≤ 0

/-- One over it: `1 / (a + b√p) = (a - b√p) / (a² - p b²)`. Zero for zero. -/
def invIn : Nat → Surd → Surd
  | 0, _ => ⟨[]⟩
  | fuel + 1, x =>
    match prime? x with
    | none => match x.terms with
      | [] => ⟨[]⟩
      | t :: _ => ofRat t.2⁻¹
    | some p =>
      let (a, b) := part p x
      let norm := a * a - ofRat p * b * b
      -- (Nothing is left where `√p` is a whole number and `a = b√p`: then x = 2a.)
      if signIn fuel norm = 0 then invIn fuel (a + a)
      else (a - ⟨[(p, 1)]⟩ * b) * invIn fuel norm

def inv (x : Surd) : Surd := invIn 64 x
instance : Div Surd := ⟨fun a b => a * inv b⟩

/-- The root of a whole number as `s √m`, `m` square-free; none where that would take more
divisors than are tried. What is left once no divisor up to its cube root is in it is a prime,
two primes, or one prime's square. Where that is not reached what is left stays whole, its own
root where it has one: signs do not want it free of squares. -/
def rootParts (n : Nat) : Option (Nat × Nat) :=
  let r := isqrt n
  if r * r = n then some (r, 1)
  else
    let rec go : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
      | 0, _, s, k, m =>
        let r := isqrt m
        some (if r * r = m then (s * r, k) else (s, k * m))
      | fuel + 1, d, s, k, m =>
        if d * d * d > m then
          let r := isqrt m
          some (if r * r = m then (s * r, k) else (s, k * m))
        else if m % (d * d) = 0 then go fuel d (s * d) k (m / (d * d))
        else if m % d = 0 then go fuel (d + 1) s (k * d) (m / d)
        else go fuel (d + 1) s k m
    go 20000 2 1 1 n

def sqrtRat? (q : Rat) : Option Surd :=
  if q < 0 then none else if q = 0 then some ⟨[]⟩
  else do
    -- (Each by itself: they share no divisor, and a square in either is found.) `s√m / (t√k) = s / (t k) √(m k)`
    let (s, m) ← rootParts q.num.toNat
    let (t, k) ← rootParts q.den
    return ⟨[(m * k, mkRat s (t * k))]⟩

/-- The root of a rational whose root is known to be found, such as a small whole number. -/
def sqrtRat (q : Rat) : Surd := (sqrtRat? q).getD ⟨[]⟩

/-- The root, where it is such a sum too: of a rational, or of `a + b√d` where that is the
square of `√x ± √y`. -/
def sqrt? (x : Surd) : Option Surd :=
  match x.rat? with
  | some q => sqrtRat? q
  | none =>
    if sign x < 0 then none
    else match x.terms with
      | [(1, a), (d, b)] => do
        let disc := a * a - b * b * d
        if disc < 0 then none
        else
          let r ← (← sqrtRat? disc).rat?
          let s ← sqrtRat? ((a + r) / 2)
          let t ← sqrtRat? ((a - r) / 2)
          return if b < 0 then s - t else s + t
      | _ => none

def abs (x : Surd) : Surd := if sign x < 0 then -x else x

/-- A sum of one term alone, or with brackets about it. -/
def showRat (q : Rat) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def toString (x : Surd) : String :=
  match x.terms with
  | [] => "0"
  | ts => (ts.zipIdx.map fun ((n, q), i) =>
      let a := if q < 0 then -q else q
      let sgn := if q < 0 then (if i = 0 then "-" else " - ") else (if i = 0 then "" else " + ")
      sgn ++ (if n = 1 then showRat a else if a = 1 then s!"√{n}" else s!"{showRat a}·√{n}")).foldl
        (· ++ ·) ""

instance : ToString Surd := ⟨toString⟩

end Surd
end LeanKernel
