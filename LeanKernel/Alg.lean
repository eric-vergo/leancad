/-
Exact roots of polynomials.

A sum of square roots cannot represent a root of a quartic, such as the intersection of a line with a torus.
Such a number is stored here by what defines it: a polynomial, and two rationals that enclose exactly one of
its roots. The number of roots between two values is computed from the signs of a sequence of remainders
(Sturm), and so is the sign of any other polynomial at a root (Tarski). The coefficients are the kernel's exact
numbers, so nothing here has a tolerance: a line tangent to a surface has one root there, not two or none.

The intersections of a line or a closed curve with a surface are computed this way, whatever the surface's
degree.

Not here yet: sums and products of two such numbers, which need resultants.
-/
import LeanKernel.Surf
namespace LeanKernel

/-- A polynomial by its coefficients from the constant term up; the last one is nonzero. -/
structure Poly where
  c : List Surd
deriving Repr, Inhabited

namespace Poly

/-- Drops the zeros after the last nonzero coefficient. -/
def trim (l : List Surd) : Poly := ⟨(l.reverse.dropWhile fun x => x.sign == 0).reverse⟩

def const (x : Surd) : Poly := trim [x]
def isZero (p : Poly) : Bool := p.c.isEmpty
def degree (p : Poly) : Nat := p.c.length - 1
def lead (p : Poly) : Surd := p.c.getLast?.getD 0

/-- Combines two coefficient lists entry by entry, padding the shorter one with zeros. -/
def both (f : Surd → Surd → Surd) : List Surd → List Surd → List Surd
  | [], b => b.map (f 0)
  | x :: a, b => f x (b.headD 0) :: both f a b.tail

def add (p q : Poly) : Poly := trim (both (fun x y => x + y) p.c q.c)
def sub (p q : Poly) : Poly := trim (both (fun x y => x - y) p.c q.c)
def neg (p : Poly) : Poly := ⟨p.c.map fun x => -x⟩
def scale (k : Surd) (p : Poly) : Poly := trim (p.c.map fun x => k * x)
/-- The single term `k xⁿ`, with `k` nonzero. -/
def term (k : Surd) (n : Nat) : Poly := ⟨List.replicate n (0 : Surd) ++ [k]⟩
/-- `a₀ q + x (a₁ q + x (…))`. -/
def mul (p q : Poly) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (scale a q) (if acc.isZero then acc else ⟨(0 : Surd) :: acc.c⟩)) (⟨[]⟩ : Poly)

def eval (p : Poly) (x : Surd) : Surd := p.c.foldr (fun (a acc : Surd) => a + x * acc) (0 : Surd)

def deriv (p : Poly) : Poly := trim ((p.c.zipIdx.drop 1).map fun (a, i) => Surd.ofRat (i : Rat) * a)

def npow (x : Surd) : Nat → Surd
  | 0 => 1
  | n + 1 => x * npow x n

/-- Divides `a` by a nonzero `b`: the quotient, and the remainder, of lower degree than `b`.
Each step removes the leading term of the remainder, so there are no more steps than `a` has coefficients. -/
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

/-- `a`, `b`, and after any two the next: the remainder of the first divided by the second, negated. The
last is their greatest common divisor. Each one after `b` has lower degree than the one before, so there are
at most as many as `b` has coefficients, plus two. -/
def chain (a b : Poly) : List Poly :=
  let rec go : Nat → Poly → Poly → List Poly
    | 0, _, _ => []
    | fuel + 1, a, b => if b.isZero then [a] else a :: go fuel b (neg (divMod a b).2)
  go (b.c.length + 2) a b

/-- The number of sign changes along a list, ignoring zeros. -/
def changes (l : List Int) : Nat :=
  ((l.filter fun s => s != 0).foldl (fun (acc : Nat × Int) s =>
    (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, 0)).1

def turnsAt (ch : List Poly) (x : Rat) : Nat := changes (ch.map fun p => (p.eval (Surd.ofRat x)).sign)

/-- How many more sign changes there are at `a` than at `b`. -/
def lost (ch : List Poly) (a b : Rat) : Int := Int.ofNat (turnsAt ch a) - Int.ofNat (turnsAt ch b)

/-- Over the roots of `p` between `a` and `b` (neither of which is a root): the number where `q` is
positive minus the number where it is negative. With `q = 1` that is the number of roots, each counted once.
(Sturm's theorem as generalized by Tarski: the sign changes along the chain of `p` and `p′ q`, at `a` minus
at `b`.) -/
def query (p q : Poly) (a b : Rat) : Int := lost (chain p (mul (deriv p) q)) a b

/-- The absolute value of the resultant of the first two polynomials of a chain, computed from the chain:
the product, over each three consecutive entries, of the middle one's leading coefficient raised to the
difference of the outer two's degrees. -/
def resultant (ch : List Poly) : Surd :=
  (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun (acc : Surd) (t : Poly × Poly × Poly) => acc * npow t.2.1.lead.abs (t.1.degree - t.2.2.degree)) (1 : Surd)

/-- A natural number no less than `x`. -/
def above (x : Surd) : Nat := (Iv.ofSurd x).hi.ceil.toNat

/-- The sum of the absolute values of its coefficients. -/
def size (p : Poly) : Surd := p.c.foldl (fun acc a => acc + a.abs) (0 : Surd)

/-- `d` such that no two roots of `p`, which has no repeated roots, are within `2^-d` of each other. By
Mahler's bound, two roots of a polynomial of degree `n` and discriminant `D` are further apart than
`√(3 |D|) / (n^(n/2+1) M^(n-1))`, and `M` is at most `size`. `ch` is the chain of `p` and its derivative. -/
def apart (p : Poly) (ch : List Poly) : Nat :=
  let n := p.degree
  let x := p.lead.abs * Surd.ofRat ((n ^ (n + 2) : Nat) : Rat) * npow p.size (2 * n - 2)
    / (Surd.ofRat 3 * resultant ch)
  ((above x).log2 + 1) / 2 + 1

end Poly

/-- The simplest fraction from `lo` to `hi`, both positive, found from the first place where their continued
fractions differ. (Returns `lo` itself once the steps run out; that the result lies between them is proved.) -/
def simplest : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let k : Rat := lo.floor
    if k = lo then lo else if k + 1 ≤ hi then k + 1 else k + 1 / simplest n (1 / (hi - k)) (1 / (lo - k))

/-- A real root of a polynomial: the one root of `p` between `lo` and `hi`, where `p` has no repeated roots
and neither bound is a root of it; or `lo` itself, when the two bounds are equal. -/
structure Alg where
  p : Poly
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Poly

/-- The roots of `p` between `a` and `b`, where `p` has no repeated roots and none at `a` or `b`: in
increasing order, each alone in its own interval. The interval is bisected until it holds one root or none; a
midpoint that is itself a root is returned as that number, and divided out of `p` for the two halves. `ch` is
the chain of `p` and its derivative, which counts the roots. None if `fuel` runs out, which it does not if it
exceeds the number of bisections that bring the interval below `2^-apart`. -/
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

/-- Every real root, each once whatever its multiplicity, in increasing order. None for the zero
polynomial, which vanishes everywhere. -/
def roots (p : Poly) : Option (List Alg) :=
  if p.isZero then none
  else
    -- (The greatest common divisor of it and its derivative holds its repeated roots.)
    let ch := chain p (deriv p)
    let twice := ch.getLast?.getD p
    let once := twice.degree = 0
    let p := if once then p else (divMod p twice).1
    let ch := if once then ch else chain p (deriv p)
    if p.degree = 0 then some []
    else
      -- (Cauchy: no root's absolute value reaches the sum of the coefficients' absolute values over the leading one's.)
      let reach := above (p.size / p.lead.abs) + 1
      isolate ((2 * reach).log2 + apart p ch + 2) p ch (-(reach : Rat)) (reach : Rat)

/-- Its integral from `a` to `b`. -/
def over (p : Poly) (a b : Surd) : Surd :=
  let q : Poly := ⟨0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))⟩
  q.eval b - q.eval a

instance : Arith Poly where
  add := Poly.add
  sub := Poly.sub
  mul := Poly.mul
  of := Poly.const

end Poly

namespace Alg

/-- The sign of a polynomial at this root. -/
def sign (x : Alg) (q : Poly) : Int :=
  if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign else Poly.query x.p q x.lo x.hi

/-- -1 if it is below a number, 1 if above, 0 if equal: between its two bounds its polynomial changes sign once,
at the root, so the sign at the number decides. -/
def cmpAt (x : Alg) (c : Surd) : Int :=
  let a := Surd.ofRat x.lo
  if x.lo = x.hi then (a - c).sign
  else if (a - c).sign ≥ 0 then 1
  else if (Surd.ofRat x.hi - c).sign ≤ 0 then -1
  else
    let s := (x.p.eval c).sign
    if s = 0 then 0 else if s = (x.p.eval a).sign then 1 else -1

def cmpRat (x : Alg) (c : Rat) : Int := x.cmpAt (Surd.ofRat c)

/-- -1 if it is below another, 1 if above, 0 if they are equal, however each is represented. -/
def cmp (x y : Alg) : Int :=
  if y.lo = y.hi then x.cmpRat y.lo
  else if x.lo = x.hi then -(y.cmpRat x.lo)
  else if x.cmpRat y.lo ≤ 0 then -1
  else if x.cmpRat y.hi ≥ 0 then 1
  else
    -- Inside the other's interval, where the other's polynomial changes sign once, at the other root.
    let s := x.sign y.p
    if s = 0 then 0 else if s = (y.p.eval (Surd.ofRat y.lo)).sign then -1 else 1

/-- The same root, in an interval half as wide. -/
def halve (x : Alg) : Alg :=
  if x.lo = x.hi then x
  else
    let m := (x.lo + x.hi) / 2
    let s := (x.p.eval (Surd.ofRat m)).sign
    if s = 0 then ⟨x.p, m, m⟩
    else if s = (x.p.eval (Surd.ofRat x.lo)).sign then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩

/-- The same root, in an interval at most `2^-bits` wide: halved once per bit its width has above that. -/
def narrow (x : Alg) (bits : Nat) : Alg :=
  let n := ((x.hi - x.lo) * (2 ^ bits : Nat)).ceil.toNat.log2 + 1
  (List.range n).foldl (fun (y : Alg) _ => y.halve) x

def within (x : Alg) (bits : Nat) : Iv := let y := x.narrow bits; ⟨y.lo, y.hi⟩

/-- A rational within `2^-bits` of it: the root itself if it is the simplest fraction between its two bounds. -/
def rat (x : Alg) (bits : Nat) : Rat :=
  let i := x.within bits
  let r := if i.lo > 0 then simplest (2 * bits) i.lo i.hi else if i.hi < 0 then -(simplest (2 * bits) (-i.hi) (-i.lo)) else 0
  if (x.p.eval (Surd.ofRat r)).sign = 0 then r else (i.lo + i.hi) / 2

end Alg

/-- A parameter along a curve: a quotient of two sums of square roots with a positive denominator, or a
root of a polynomial. -/
inductive Num where
  | quot (n d : Surd)
  | root (x : Alg)
deriving Inhabited

/-- -1 if it is below another, 1 if above, 0 if they are equal, however each is represented. -/
def Num.cmp : Num → Num → Int
  | quot n d, quot n' d' => (n * d' - n' * d).sign
  | root x, quot n d => x.cmpAt (n / d)
  | quot n d, root x => -(x.cmpAt (n / d))
  | root x, root y => x.cmp y

/-- A surface's polynomial along the line `p + t d`, as a polynomial in `t`. -/
def Surf.onLine (s : Surf) (p d : P3) : Poly :=
  s.poly (α := Poly) ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩

/-- The intersections of a line with a surface, as multiples of `d` from `p`: every point once, in order,
and exact, whatever the surface's degree. None if the line lies in the surface. -/
def Surf.meetsLine (s : Surf) (p d : P3) : Option (List Alg) := (s.onLine p d).roots

/-- A polynomial in `t` over a power of `1 + t²`: what a surface's polynomial becomes around a closed curve,
with `t` the tangent of the half angle. -/
structure Turned where
  num : Poly
  k : Nat

/-- Its numerator over the `k`-th power, where `k` is no less than its own. -/
def Turned.lift (a : Turned) (k : Nat) : Poly :=
  (List.range (k - a.k)).foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) a.num

instance : Arith Turned where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- A surface's polynomial around `c + cos θ u + sin θ w`, in `t = tan (θ/2)`, without its denominator, a
power of `1 + t²` that is never zero: `cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2 t / (1 + t²)`. -/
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

/-- The intersections of such a curve with a surface: every point once, in order, and exact; `t > 0` for the `t⁻¹` form. -/
def Surf.meetsBow (s : Surf) (c u w : P3) (back : Bool) : Option (List Alg) :=
  (s.onBow c u w back).roots.map fun l => if back then l.filter fun x => x.cmpRat 0 > 0 else l

/-- The intersections of the closed curve `c + cos θ u + sin θ w` with a surface: every point once, and
exact, as the tangent of the half angle, which lies from -1 to 1. The angle is measured from `u` for the half
of the curve around `u` (`false`) and from `-u` for the other half (`true`), so that no point falls where the
tangent is infinite. None if the curve lies in the surface. -/
def Surf.meetsRound (s : Surf) (c u w : P3) : Option (List (Bool × Alg)) := do
  let near ← (s.onRound c u w).roots
  let far ← (s.onRound c (-u) (-w)).roots
  return (near.filter fun x => x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0).map (fun x => (false, x))
    ++ (far.filter fun x => x.cmpRat (-1) > 0 && x.cmpRat 1 < 0).map (fun x => (true, x))

end LeanKernel
