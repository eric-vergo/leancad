/-
Roots of polynomials, exactly.

A sum of square roots cannot say a root of a quartic, such as where a line passes a torus. Such a number
is kept here as what defines it: a polynomial, and two rationals with that one root of it between them.
How many roots lie between two numbers is told by the signs of a row of remainders (Sturm), and so is
the sign of any other polynomial at a root (Tarski). The polynomials' numbers are the kernel's exact
ones, so nothing here has a tolerance: a line that touches a surface has one root there, not two or none.

Where a line or a closed curve meets a surface is told so, whatever the surface's degree.

Not here yet: sums and products of two such numbers, which want resultants.
-/
import LeanKernel.Surf
namespace LeanKernel

/-- A polynomial by its numbers from the constant up, the last of them not zero. -/
structure Poly where
  c : List Surd
deriving Repr, Inhabited

namespace Poly

/-- Without the zeros after its last number that is not one. -/
def trim (l : List Surd) : Poly := ⟨(l.reverse.dropWhile fun x => x.sign == 0).reverse⟩

def const (x : Surd) : Poly := trim [x]
def isZero (p : Poly) : Bool := p.c.isEmpty
def degree (p : Poly) : Nat := p.c.length - 1
def lead (p : Poly) : Surd := p.c.getLast?.getD 0

/-- Two rows number by number, the shorter going on in zeros. -/
def both (f : Surd → Surd → Surd) : List Surd → List Surd → List Surd
  | [], b => b.map (f 0)
  | x :: a, b => f x (b.headD 0) :: both f a b.tail

def add (p q : Poly) : Poly := trim (both (fun x y => x + y) p.c q.c)
def sub (p q : Poly) : Poly := trim (both (fun x y => x - y) p.c q.c)
def neg (p : Poly) : Poly := ⟨p.c.map fun x => -x⟩
def scale (k : Surd) (p : Poly) : Poly := trim (p.c.map fun x => k * x)
/-- `k xⁿ` and nothing more, `k` not zero. -/
def term (k : Surd) (n : Nat) : Poly := ⟨List.replicate n (0 : Surd) ++ [k]⟩
/-- `a₀ q + x (a₁ q + x (…))`. -/
def mul (p q : Poly) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (scale a q) (if acc.isZero then acc else ⟨(0 : Surd) :: acc.c⟩)) (⟨[]⟩ : Poly)

def eval (p : Poly) (x : Surd) : Surd := p.c.foldr (fun (a acc : Surd) => a + x * acc) (0 : Surd)

def deriv (p : Poly) : Poly := trim ((p.c.zipIdx.drop 1).map fun (a, i) => Surd.ofRat (i : Rat) * a)

def npow (x : Surd) : Nat → Surd
  | 0 => 1
  | n + 1 => x * npow x n

/-- How many times `b`, which is not nothing, goes into `a`, and what is left: of lower degree than `b`.
Each step takes the highest power off what is left, so there are no more steps than `a` has numbers. -/
def divMod (a b : Poly) : Poly × Poly :=
  let rec go : Nat → Poly → Poly → Poly × Poly
    | 0, q, r => (q, r)
    | fuel + 1, q, r =>
      if r.c.length < b.c.length then (q, r)
      else
        let k := r.lead / b.lead
        let n := r.c.length - b.c.length
        let less := both (fun x y => x - y) r.c (List.replicate n (0 : Surd) ++ b.c.map fun x => k * x)
        go fuel (add q (term k n)) (trim (less.take (r.c.length - 1)))
  if b.isZero then ((⟨[]⟩ : Poly), a) else go a.c.length (⟨[]⟩ : Poly) a

/-- `a`, `b`, and after any two the next: what the first leaves over the second, its sign turned. The last
is what divides both. Each after `b` is of lower degree than the one before, so there are no more than `b`
has numbers, and two. -/
def chain (a b : Poly) : List Poly :=
  let rec go : Nat → Poly → Poly → List Poly
    | 0, _, _ => []
    | fuel + 1, a, b => if b.isZero then [a] else a :: go fuel b (neg (divMod a b).2)
  go (b.c.length + 2) a b

/-- How many times the sign turns along a row, zeros left out. -/
def changes (l : List Int) : Nat :=
  ((l.filter fun s => s != 0).foldl (fun (acc : Nat × Int) s =>
    (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, 0)).1

def turnsAt (ch : List Poly) (x : Rat) : Nat := changes (ch.map fun p => (p.eval (Surd.ofRat x)).sign)

/-- How many more turns of sign there are at `a` than at `b`. -/
def lost (ch : List Poly) (a b : Rat) : Int := Int.ofNat (turnsAt ch a) - Int.ofNat (turnsAt ch b)

/-- Over the roots of `p` between `a` and `b`, neither of them a root: at how many `q` is above zero, less
at how many it is below. With `q = 1` that is how many roots there are, each counted once. (Sturm's
theorem as Tarski widened it: the turns of sign along the chain of `p` and `p′ q`, at `a` less at `b`.) -/
def query (p q : Poly) (a b : Rat) : Int := lost (chain p (mul (deriv p) q)) a b

/-- The absolute value of the resultant of the two a chain begins with, from the chain: over each three in
a row, the middle one's first number to the power of the degrees between the outer two. -/
def resultant (ch : List Poly) : Surd :=
  (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun (acc : Surd) (t : Poly × Poly × Poly) => acc * npow t.2.1.lead.abs (t.1.degree - t.2.2.degree)) (1 : Surd)

/-- A whole number no less than this one. -/
def above (x : Surd) : Nat := (Iv.ofSurd x).hi.ceil.toNat

/-- The sum of its numbers' sizes. -/
def size (p : Poly) : Surd := p.c.foldl (fun acc a => acc + a.abs) (0 : Surd)

/-- `d` such that no two roots of `p`, which has none twice, are within `2^-d` of each other. By Mahler's
bound: two roots of a polynomial of degree `n` and discriminant `D` are further apart than
`√(3 |D|) / (n^(n/2+1) M^(n-1))`, and `M` is no more than `size`. `ch` is the chain of `p` and its slope. -/
def apart (p : Poly) (ch : List Poly) : Nat :=
  let n := p.degree
  let x := p.lead.abs * Surd.ofRat ((n ^ (n + 2) : Nat) : Rat) * npow p.size (2 * n - 2)
    / (Surd.ofRat 3 * resultant ch)
  ((above x).log2 + 1) / 2 + 1

end Poly

/-- The fraction of the smallest numbers from `lo` to `hi`, both above zero: the first place where they differ as
continued fractions tells it. (`lo` itself after so many steps; that it lies between them is proved.) -/
def simplest : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let k : Rat := lo.floor
    if k = lo then lo else if k + 1 ≤ hi then k + 1 else k + 1 / simplest n (1 / (hi - k)) (1 / (lo - k))

/-- A real root of a polynomial: the one root `p` has between `lo` and `hi`, where `p` has no root twice
and neither of the two is a root of it; or `lo` itself, where the two are one number. -/
structure Alg where
  p : Poly
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Poly

/-- The roots between `a` and `b` of `p`, which has no root twice and none at `a` or `b`: in rising order,
each alone between its two numbers. The span is halved until one root or none is in it; a half's end that
is itself a root is given as that number, and divided out of `p` for the halves. `ch` is the chain of `p` and its slope, which counts them. None where `fuel` runs
out, which it does not if it is more than the halvings that bring the span below `2^-apart`. -/
def isolate : Nat → Poly → List Poly → Rat → Rat → Option (List Alg)
  | 0, _, _, _, _ => none
  | fuel + 1, p, ch, a, b =>
    let n := lost ch a b
    if n ≤ 0 then some []
    else if n = 1 then some [⟨p, a, b⟩]
    else
      let m := (a + b) / 2
      let hit := (p.eval (Surd.ofRat m)).sign == 0
      let rest := if hit then (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 else p
      let ch := if hit then chain rest (deriv rest) else ch
      match isolate fuel rest ch a m, isolate fuel rest ch m b with
      | some l, some r => some (l ++ (if hit then [⟨p, m, m⟩] else []) ++ r)
      | _, _ => none

/-- Every real root, each once however many times it is one, in rising order. None of the polynomial
that is nothing, which is zero everywhere. -/
def roots (p : Poly) : Option (List Alg) :=
  if p.isZero then none
  else
    -- (What divides it and its slope is its roots that are more than once.)
    let ch := chain p (deriv p)
    let twice := ch.getLast?.getD p
    let once := twice.degree = 0
    let p := if once then p else (divMod p twice).1
    let ch := if once then ch else chain p (deriv p)
    if p.degree = 0 then some []
    else
      -- (Cauchy: no root is as far from zero as the sum of the sizes over the first number's.)
      let reach := above (p.size / p.lead.abs) + 1
      isolate ((2 * reach).log2 + apart p ch + 2) p ch (-(reach : Rat)) (reach : Rat)

/-- Its integral. -/
def over (p : Poly) (a b : Surd) : Surd :=
  let q : Poly := ⟨0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))⟩
  q.eval b - q.eval a

/-- `q`, its first number above zero, whose square `p` is, if there is one: from the top down, each number of `q` is what its square still
lacks there, over twice the first. -/
def sqrt? (p : Poly) : Option Poly := do
  let p := trim p.c
  if p.c.isEmpty then return p
  if p.degree % 2 = 1 then none
  let n := p.degree / 2
  let top ← (p.c.getD (2 * n) 0).root?
  let mut q : Array Surd := (Array.replicate (n + 1) 0).set! n top
  for k' in [0:n] do
    let k := n - 1 - k'
    let mut s : Surd := 0
    for i in [k + 1:n] do
      let j := n + k - i
      if k < j && j < n then s := s + q[i]! * q[j]!
    q := q.set! k ((p.c.getD (n + k) 0 - s) / (2 * top))
  let root := trim q.toList
  if ((root.mul root).sub p).c.isEmpty then some root else none

instance : Arith Poly where
  add := Poly.add
  sub := Poly.sub
  mul := Poly.mul
  of := Poly.const

end Poly

namespace Alg

/-- The sign of a polynomial at it. -/
def sign (x : Alg) (q : Poly) : Int :=
  if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign else Poly.query x.p q x.lo x.hi

/-- -1 where it is below a number, 1 above, 0 where it is that: between its two numbers its polynomial turns sign once,
at itself, so that the sign there tells. -/
def cmpAt (x : Alg) (c : Surd) : Int :=
  let a := Surd.ofRat x.lo
  if x.lo = x.hi then (a - c).sign
  else if (a - c).sign ≥ 0 then 1
  else if (Surd.ofRat x.hi - c).sign ≤ 0 then -1
  else
    let s := (x.p.eval c).sign
    if s = 0 then 0 else if s = (x.p.eval a).sign then 1 else -1

def cmpRat (x : Alg) (c : Rat) : Int := x.cmpAt (Surd.ofRat c)

/-- -1 where it is below another, 1 above, 0 where they are one number, however each is written. -/
def cmp (x y : Alg) : Int :=
  if y.lo = y.hi then x.cmpRat y.lo
  else if x.lo = x.hi then -(y.cmpRat x.lo)
  else if x.cmpRat y.lo ≤ 0 then -1
  else if x.cmpRat y.hi ≥ 0 then 1
  else
    -- Between the other's two numbers, where its polynomial turns sign once, at the other.
    let s := x.sign y.p
    if s = 0 then 0 else if s = (y.p.eval (Surd.ofRat y.lo)).sign then -1 else 1

/-- Between two numbers half as far apart. -/
def halve (x : Alg) : Alg :=
  if x.lo = x.hi then x
  else
    let m := (x.lo + x.hi) / 2
    let s := (x.p.eval (Surd.ofRat m)).sign
    if s = 0 then ⟨x.p, m, m⟩
    else if s = (x.p.eval (Surd.ofRat x.lo)).sign then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩

/-- Between two numbers no more than `2^-bits` apart: halved as often as its span has bits above that. -/
def narrow (x : Alg) (bits : Nat) : Alg :=
  let n := ((x.hi - x.lo) * (2 ^ bits : Nat)).ceil.toNat.log2 + 1
  (List.range n).foldl (fun (y : Alg) _ => y.halve) x

def within (x : Alg) (bits : Nat) : Iv := let y := x.narrow bits; ⟨y.lo, y.hi⟩

/-- A rational within `2^-bits` of it: itself if it is one of the fewest digits there are between its two numbers. -/
def rat (x : Alg) (bits : Nat) : Rat :=
  let i := x.within bits
  let r := if i.lo > 0 then simplest (2 * bits) i.lo i.hi else if i.hi < 0 then -(simplest (2 * bits) (-i.hi) (-i.lo)) else 0
  if (x.p.eval (Surd.ofRat r)).sign = 0 then r else (i.lo + i.hi) / 2

end Alg

/-- A number along a curve: a quotient of two sums of roots, the lower of them above zero, or a root of a
polynomial. -/
inductive Num where
  | quot (n d : Surd)
  | root (x : Alg)
deriving Inhabited

/-- -1 where it is below another, 1 above, 0 where they are one number, however each is written. -/
def Num.cmp : Num → Num → Int
  | quot n d, quot n' d' => (n * d' - n' * d).sign
  | root x, quot n d => x.cmpAt (n / d)
  | quot n d, root x => -(x.cmpAt (n / d))
  | root x, root y => x.cmp y

/-- A surface's polynomial along the line `p + t d`, in `t`. -/
def Surf.onLine (s : Surf) (p d : P3) : Poly :=
  s.poly (α := Poly) ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩

/-- Where a line meets a surface, as so many `d` from `p`: every place once, in order, and exactly, whatever
the surface's degree. None where the line lies in the surface. -/
def Surf.meetsLine (s : Surf) (p d : P3) : Option (List Alg) := (s.onLine p d).roots

/-- A polynomial in `t` over a power of `1 + t²`: what a surface's polynomial comes to round a closed curve,
`t` the tangent of half the angle. -/
structure Turned where
  num : Poly
  k : Nat

/-- Its top over the `k`-th power, which is no less than its own. -/
def Turned.lift (a : Turned) (k : Nat) : Poly :=
  (List.range (k - a.k)).foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) a.num

instance : Arith Turned where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- A surface's polynomial round `c + cos θ u + sin θ w`, in `t = tan (θ/2)`, less the power of `1 + t²` it is
over, which is nowhere zero: `cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2 t / (1 + t²)`. -/
def Surf.onRound (s : Surf) (c u w : P3) : Poly :=
  let at_ := fun (c u w : Surd) => (⟨Poly.trim [c + u, w + w, c - u], 1⟩ : Turned)
  (s.poly (α := Turned) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num

/-- A polynomial in `t` over a power of `t`. -/
structure Over where
  num : Poly
  k : Nat

def Over.lift (a : Over) (k : Nat) : Poly := if a.num.isZero then a.num else ⟨List.replicate (k - a.k) 0 ++ a.num.c⟩

instance : Arith Over where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- A surface's polynomial along `c + t u + t² w`, or along `c + t u + t⁻¹ w` (`back`) times a power of `t`. -/
def Surf.onBow (s : Surf) (c u w : P3) (back : Bool) : Poly :=
  if back then
    let at_ := fun (c u w : Surd) => (⟨Poly.trim [w, c, u], 1⟩ : Over)
    (s.poly (α := Over) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num
  else s.poly (α := Poly) ⟨Poly.trim [c.x, u.x, w.x], Poly.trim [c.y, u.y, w.y], Poly.trim [c.z, u.z, w.z]⟩

/-- A surface's polynomial along the cubic `c + t² v + (t³ + b t) w`. -/
def Surf.onCube (s : Surf) (c v w : P3) (b : Surd) : Poly :=
  let at_ := fun (c v w : Surd) => Poly.trim [c, b * w, v, w]
  s.poly (α := Poly) ⟨at_ c.x v.x w.x, at_ c.y v.y w.y, at_ c.z v.z w.z⟩

/-- Where such a curve meets a surface: every place once, in order, and exactly, `t` above zero where it goes by `t⁻¹`. -/
def Surf.meetsBow (s : Surf) (c u w : P3) (back : Bool) : Option (List Alg) :=
  (s.onBow c u w back).roots.map fun l => if back then l.filter fun x => x.cmpRat 0 > 0 else l

/-- Where the closed curve `c + cos θ u + sin θ w` meets a surface: every place once, and exactly, as the
tangent of half its angle, which is from -1 to 1. The angle is from `u` for the half of the curve about `u`
(`false`), and from `-u` for the other half (`true`), so that none is at the tangent's end. None where the
curve lies in the surface. -/
def Surf.meetsRound (s : Surf) (c u w : P3) : Option (List (Bool × Alg)) := do
  let near ← (s.onRound c u w).roots
  let far ← (s.onRound c (-u) (-w)).roots
  return (near.filter fun x => x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0).map (fun x => (false, x))
    ++ (far.filter fun x => x.cmpRat (-1) > 0 && x.cmpRat 1 < 0).map (fun x => (true, x))

end LeanKernel
