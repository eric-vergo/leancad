import LeanKernel.Surf

/-!
# Exact roots of polynomials

In this file we define `Alg`, a real root of a polynomial given exactly, and we use it to intersect a line or a
closed curve with a surface, whatever the surface's degree.

A sum of square roots cannot represent a root of a quartic, such as the intersection of a line with a torus. We
therefore store such a number by what defines it: a polynomial, and two rationals that enclose exactly one of its
roots. The number of roots between two values is computed from the signs of a sequence of remainders by
**Sturm's theorem**, and so is the sign of any other polynomial at a root, by Tarski's generalization of it. The
coefficients are the kernel's exact numbers, so nothing here has a tolerance. A line tangent to a surface has one
root there, not two or none. Sums, products, negatives and reciprocals of such roots are again such roots: the
polynomial of a sum or product is found by elimination in the ring of polynomials modulo the two polynomials, and is
checked there.

## Main definitions

* `Poly`: a polynomial with exact coefficients.
* `Poly.query`: the Sturm–Tarski count of the roots of one polynomial by the sign of another.
* `Poly.roots`: every real root of a polynomial, each isolated in its own interval.
* `Alg`: a real root of a polynomial, given by the polynomial and an interval that holds no other root.
* `Alg.add`, `Alg.mul`, `Alg.neg`, `Alg.inv`: the sum, product, negative and reciprocal of such roots, and
  `Alg.addSurd`, `Alg.mulSurd` with an exact number.
* `Num`: a parameter along a curve, either a quotient of sums of square roots or an `Alg`.
* `Surf.meetsLine`, `Surf.meetsBow`, `Surf.meetsRound`: the exact intersections of a surface with a line, a
  conic arc or cubic, and a closed curve.

## Tags

polynomial, root, Sturm sequence, real algebraic number, root isolation, intersection
-/

namespace LeanKernel

/-- A polynomial, given by its coefficients from the constant term up. The last coefficient is nonzero. -/
structure Poly where
  c : List Surd
deriving Repr, Inhabited

namespace Poly

/-- The polynomial with coefficients `l`, with the zeros after the last nonzero coefficient dropped. -/
def trim (l : List Surd) : Poly := ⟨(l.reverse.dropWhile fun x => x.sign == 0).reverse⟩

def const (x : Surd) : Poly := trim [x]
def isZero (p : Poly) : Bool := p.c.isEmpty
def degree (p : Poly) : Nat := p.c.length - 1
def lead (p : Poly) : Surd := p.c.getLast?.getD 0

/-- `both f a b` combines two coefficient lists entry by entry with `f`, padding the shorter one with zeros. -/
def both (f : Surd → Surd → Surd) : List Surd → List Surd → List Surd
  | [], b => b.map (f 0)
  | x :: a, b => f x (b.headD 0) :: both f a b.tail

def add (p q : Poly) : Poly := trim (both (fun x y => x + y) p.c q.c)
def sub (p q : Poly) : Poly := trim (both (fun x y => x - y) p.c q.c)
def neg (p : Poly) : Poly := ⟨p.c.map fun x => -x⟩
def scale (k : Surd) (p : Poly) : Poly := trim (p.c.map fun x => k * x)
/-- The single term `k xⁿ`, where `k` is nonzero. -/
def term (k : Surd) (n : Nat) : Poly := ⟨List.replicate n (0 : Surd) ++ [k]⟩
/-- The product of `p` and `q`, computed as `a₀ q + x (a₁ q + x (…))` where `a₀, a₁, …` are the
coefficients of `p`. -/
def mul (p q : Poly) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (scale a q) (if acc.isZero then acc else ⟨(0 : Surd) :: acc.c⟩)) (⟨[]⟩ : Poly)

def eval (p : Poly) (x : Surd) : Surd := p.c.foldr (fun (a acc : Surd) => a + x * acc) (0 : Surd)

def deriv (p : Poly) : Poly := trim ((p.c.zipIdx.drop 1).map fun (a, i) => Surd.ofRat (i : Rat) * a)

def npow (x : Surd) : Nat → Surd
  | 0 => 1
  | n + 1 => x * npow x n

/-- `divMod a b` divides `a` by a nonzero `b`. It returns the quotient and the remainder, whose degree is lower
than that of `b`. Each step removes the leading term of the remainder, so there are no more steps than `a` has
coefficients. -/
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

/-- `chain a b` starts with `a` and `b`. After any two entries, the next is the remainder of the first divided by
the second, negated. The last entry is the greatest common divisor of `a` and `b`. Each entry after `b` has lower
degree than the one before, so there are at most as many entries as `b` has coefficients, plus two. -/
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

/-- `Poly.ivAt cs x` encloses the values on the enclosure `x` of a polynomial whose coefficients are enclosed by `cs`,
by Horner's rule, each product rounded outward to the precision `Iv.bits` (`ivAt_spec`). -/
def ivAt (cs : List Iv) (x : Iv) : Iv := cs.foldr (fun a acc => a + Iv.mul acc x Iv.bits) (Iv.ofRat 0)

/-- `p.encl` encloses each coefficient of `p`. -/
def encl (p : Poly) : List Iv := p.c.map (Iv.ofSurd ·)

/-- `p.signAt cs x` is the sign of `p` at `x`, where `cs` is `p.encl`: from the enclosure where that has one sign,
and otherwise exactly (`signAt_spec`). -/
def signAt (p : Poly) (cs : List Iv) (x : Rat) : Int :=
  match (ivAt cs (Iv.ofRat x)).signOf with
  | some s => s
  | none => (p.eval (Surd.ofRat x)).sign

/-- `lostIn ch a b` is `lost` for a chain given with the enclosures of its coefficients, which tell most signs without
exact arithmetic (`lostIn_spec`). -/
def lostIn (ch : List (Poly × List Iv)) (a b : Rat) : Int :=
  let at_ := fun (x : Rat) => Int.ofNat (changes (ch.map fun (p, cs) => p.signAt cs x))
  at_ a - at_ b

/-- `lost ch a b` is how many more sign changes the chain `ch` has at `a` than at `b`. -/
def lost (ch : List Poly) (a b : Rat) : Int := Int.ofNat (turnsAt ch a) - Int.ofNat (turnsAt ch b)

/-- `query p q a b` is the number of roots of `p` between `a` and `b` where `q` is positive, minus the number
where `q` is negative. Neither `a` nor `b` may be a root. With `q = 1` it is the number of roots, each counted
once.

By **Sturm's theorem** as generalized by Tarski, this is the number of sign changes along the chain of `p` and
`p′ q` at `a`, minus the number at `b`. -/
def query (p q : Poly) (a b : Rat) : Int := lost (chain p (mul (deriv p) q)) a b

/-- The absolute value of the resultant of the first two polynomials of the chain `ch`, computed from the
chain. It is the product, over each three consecutive entries, of the leading coefficient of the middle one
raised to the difference of the degrees of the outer two. -/
def resultant (ch : List Poly) : Surd :=
  (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun (acc : Surd) (t : Poly × Poly × Poly) => acc * npow t.2.1.lead.abs (t.1.degree - t.2.2.degree)) (1 : Surd)

/-- A natural number no less than `x`. -/
def above (x : Surd) : Nat := (Iv.ofSurd x).hi.ceil.toNat

/-- The sum of the absolute values of the coefficients of `p`. -/
def size (p : Poly) : Surd := p.c.foldl (fun acc a => acc + a.abs) (0 : Surd)

/-- `apart p ch` is a `d` such that no two roots of `p` are within `2^-d` of each other. The polynomial `p`
has no repeated roots, and `ch` is the chain of `p` and its derivative.

By **Mahler's bound**, two roots of a polynomial of degree `n` and discriminant `D` are further apart than
`√(3 |D|) / (n^(n/2+1) M^(n-1))`, and `M` is at most `size`. The bound only needs to be no smaller than that, so each
number in it is taken from its enclosure: the magnitudes above from their upper ends, and the resultant, whose factors
are the chain's leading coefficients, from their lower ends. Where an enclosure of one of those holds zero, the bound is
computed exactly instead. -/
def apart (p : Poly) (ch : List Poly) : Nat :=
  let n := p.degree
  let pow := fun (q : Rat) (k : Nat) => (List.replicate k q).foldl (· * ·) 1
  let high := fun (x : Surd) => let i := Iv.ofSurd x; max i.hi (-i.lo)
  let low := fun (x : Surd) => let i := Iv.ofSurd x; max (max i.lo (-i.hi)) 0
  let res := (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun acc (a, b, c) => acc * pow (low b.lead) (a.degree - c.degree)) (1 : Rat)
  let x : Rat :=
    if res > 0 then high p.lead * ((n ^ (n + 2) : Nat) : Rat) * pow (p.c.foldl (· + high ·) 0) (2 * n - 2) / (3 * res)
    else (above (p.lead.abs * Surd.ofRat ((n ^ (n + 2) : Nat) : Rat) * npow p.size (2 * n - 2)
      / (Surd.ofRat 3 * resultant ch)) : Rat)
  (x.ceil.toNat.log2 + 1) / 2 + 1

end Poly

/-- The simplest fraction from `lo` to `hi`, both positive, found from the first place where their continued
fractions differ. Once the steps run out it returns `lo` itself. That the result lies between `lo` and `hi` is
proved. -/
def simplest : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let k : Rat := lo.floor
    if k = lo then lo else if k + 1 ≤ hi then k + 1 else k + 1 / simplest n (1 / (hi - k)) (1 / (lo - k))

/-- A real root of a polynomial. It is the one root of `p` between `lo` and `hi`, where `p` has no repeated
roots and neither bound is a root of it. When the two bounds are equal, it is `lo` itself. The sum, product, negative
and reciprocal of such roots are again such roots (`Alg.add`, `Alg.mul`, `Alg.neg`, `Alg.inv`). -/
structure Alg where
  p : Poly
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Poly

/-- `isolate fuel p ch a b` lists the roots of `p` between `a` and `b` in increasing order, each alone in its own
interval. The polynomial `p` has no repeated roots and none at `a` or `b`. The chain `ch` of `p` and its
derivative, each with the enclosures of its coefficients, counts the roots.

We bisect the interval until it holds one root or none. A midpoint that is itself a root is returned as that
number, and divided out of `p` for the two halves. The result is `none` if `fuel` runs out, which does not
happen if `fuel` exceeds the number of bisections that bring the interval below `2^-apart`. -/
def isolate : Nat → Poly → List (Poly × List Iv) → Rat → Rat → Option (List Alg)
  | 0, _, _, _, _ => none
  | fuel + 1, p, ch, a, b =>
    let n := lostIn ch a b
    if n ≤ 0 then some []
    else if n = 1 then some [⟨p, a, b⟩]
    else
      let m := (a + b) / 2
      let hit := (p.eval (Surd.ofRat m)).sign == 0
      let rest := if hit then (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 else p
      let ch := if hit then (chain rest (deriv rest)).map (fun q => (q, q.encl)) else ch
      match isolate fuel rest ch a m, isolate fuel rest ch m b with
      | some l, some r => some (l ++ (if hit then [⟨p, m, m⟩] else []) ++ r)
      | _, _ => none

/-- The greatest common divisor of `p` and `q`. -/
def common (p q : Poly) : Poly := (chain p q).getLast?.getD p

/-- The square-free part of `p`: `p` divided by its greatest common divisor with its derivative, which holds its
repeated roots. It has the roots of `p`, each once. -/
def squarefree (p : Poly) : Poly :=
  let twice := (chain p (deriv p)).getLast?.getD p
  if twice.degree = 0 then p else (divMod p twice).1

/-- The coefficients of `p(-t)`, from those of `p(t)`. -/
def flip : List Surd → List Surd
  | [] => []
  | a :: l => a :: (flip l).map (- ·)

/-- Every real root of `p` in increasing order, each once whatever its multiplicity. It is `none` for the zero
polynomial, which vanishes everywhere. -/
def roots (p : Poly) : Option (List Alg) :=
  if p.isZero then none
  else
    -- The greatest common divisor of `p` and its derivative holds its repeated roots.
    let ch := chain p (deriv p)
    let twice := ch.getLast?.getD p
    let once := twice.degree = 0
    let p := if once then p else (divMod p twice).1
    let ch := if once then ch else chain p (deriv p)
    if p.degree = 0 then some []
    else
      -- By Cauchy's bound, no root's absolute value reaches the sum of the absolute values of the coefficients,
      -- divided by that of the leading one.
      let reach := above (p.size / p.lead.abs) + 1
      isolate ((2 * reach).log2 + apart p ch + 2) p (ch.map fun q => (q, q.encl)) (-(reach : Rat)) (reach : Rat)

/-- The integral of `p` from `a` to `b`. -/
def over (p : Poly) (a b : Surd) : Surd :=
  let q : Poly := ⟨0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))⟩
  q.eval b - q.eval a

/-- `p.sqrt?` is the polynomial `q` with positive leading coefficient whose square is `p`, if there is one. From the top
down, each coefficient of `q` is what its square still lacks at that degree, divided by twice the leading
coefficient. -/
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

/-- The sign of the polynomial `q` at the root `x`. -/
def sign (x : Alg) (q : Poly) : Int :=
  if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign else Poly.query x.p q x.lo x.hi

/-- `x.halveBy cs` is `x.halve`, where `cs` is `x.p.encl`, when enclosures tell the signs it needs, and otherwise
nothing (`halveBy_spec`). -/
def halveBy (x : Alg) (cs : List Iv) : Option Alg :=
  if x.lo = x.hi then none
  else
    let m := (x.lo + x.hi) / 2
    match (Poly.ivAt cs (Iv.ofRat m)).signOf, (Poly.ivAt cs (Iv.ofRat x.lo)).signOf with
    | some s, some s0 => some (if s = s0 then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩)
    | _, _ => none

/-- `x.tight steps` is the root `x` in an interval narrowed by halving (`Alg.halveBy`), `steps` times or for as long as
enclosures tell the signs that takes. Without `steps`, it goes no further than the precision `Iv.bits` those enclosures
carry (`tight_spec`). -/
def tight (x : Alg) (steps : Nat := Iv.bits) : Alg :=
  let cs := x.p.encl
  (List.range steps).foldl (fun y _ => (y.halveBy cs).getD y) x

/-- `x.signFrom cs steps` is the sign at the root `x` of the polynomial whose coefficients `cs` encloses, where its
enclosure over the root's narrowed interval (`x.tight steps`) has one (`signFrom_spec`). -/
def signFrom (x : Alg) (cs : List Iv) (steps : Nat := Iv.bits) : Option Int :=
  let y := x.tight steps; (Poly.ivAt cs ⟨y.lo, y.hi⟩).signOf

/-- `x.on g` is whether the root `x`, between two different bounds, is shown to be a root of `g`, a divisor of its
polynomial: `g` has then no other root between the bounds, so it changes sign there (`on_spec`). -/
def on (x : Alg) (g : Poly) : Bool := (g.eval (Surd.ofRat x.lo)).sign != (g.eval (Surd.ofRat x.hi)).sign

/-- `signs q xs` is the sign of the polynomial `q` at each root in `xs`, as `xs.map (·.sign q)` (`signs_spec`). It is
taken from an enclosure where a rough one tells it (`Alg.signFrom`). Where none does, `q` may be zero there, which no
enclosure tells: that is told by the common divisor of `q` and the root's polynomial (`Alg.on`), found once for a run of
roots of one polynomial. Then a finer enclosure is tried, and last the Sturm–Tarski chain. How rough the first enclosure
is affects only the time. -/
def signs (q : Poly) (xs : List Alg) : List Int :=
  let cs := q.encl
  let rec go (last : Option (List Surd × Poly)) : List Alg → List Int
    | [] => []
    | x :: rest =>
      if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign :: go last rest
      else match x.signFrom cs 16 with
        | some s => s :: go last rest
        | none =>
          let g := match last with
            | some (c, g) => if c = x.p.c then g else x.p.common q
            | none => x.p.common q
          (if x.on g then 0 else (x.signFrom cs).getD (x.sign q)) :: go (some (x.p.c, g)) rest
  go none xs

/-- `cmpAt x c` is -1 if `x` is below `c`, 1 if it is above and 0 if they are equal. Between the two bounds of
`x` its polynomial changes sign once, at the root, so the sign at `c` decides. -/
def cmpAt (x : Alg) (c : Surd) : Int :=
  let a := Surd.ofRat x.lo
  if x.lo = x.hi then (a - c).sign
  else if (a - c).sign ≥ 0 then 1
  else if (Surd.ofRat x.hi - c).sign ≤ 0 then -1
  else
    let s := (x.p.eval c).sign
    if s = 0 then 0 else if s = (x.p.eval a).sign then 1 else -1

def cmpRat (x : Alg) (c : Rat) : Int := x.cmpAt (Surd.ofRat c)

/-- `cmp x y` is -1 if `x` is below `y`, 1 if it is above and 0 if they are equal, however each is
represented. -/
def cmp (x y : Alg) : Int :=
  if y.lo = y.hi then x.cmpRat y.lo
  else if x.lo = x.hi then -(y.cmpRat x.lo)
  else if x.cmpRat y.lo ≤ 0 then -1
  else if x.cmpRat y.hi ≥ 0 then 1
  else
    -- Now `x` lies inside the interval of `y`, where the polynomial of `y` changes sign once, at `y` itself.
    let s := x.sign y.p
    if s = 0 then 0 else if s = (y.p.eval (Surd.ofRat y.lo)).sign then -1 else 1

/-- The same root in an interval half as wide. -/
def halve (x : Alg) : Alg :=
  if x.lo = x.hi then x
  else
    let m := (x.lo + x.hi) / 2
    let s := (x.p.eval (Surd.ofRat m)).sign
    if s = 0 then ⟨x.p, m, m⟩
    else if s = (x.p.eval (Surd.ofRat x.lo)).sign then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩

/-- The same root in an interval at most `2^-bits` wide. We halve the interval once for each bit by which its
width exceeds that. -/
def narrow (x : Alg) (bits : Nat) : Alg :=
  let n := ((x.hi - x.lo) * (2 ^ bits : Nat)).ceil.toNat.log2 + 1
  (List.range n).foldl (fun (y : Alg) _ => y.halve) x

def within (x : Alg) (bits : Nat) : Iv := let y := x.narrow bits; ⟨y.lo, y.hi⟩

/-- A rational within `2^-bits` of the root. It is the root itself if the root is the simplest fraction between
its two bounds. -/
def rat (x : Alg) (bits : Nat) : Rat :=
  let i := x.within bits
  let r := if i.lo > 0 then simplest (2 * bits) i.lo i.hi else if i.hi < 0 then -(simplest (2 * bits) (-i.hi) (-i.lo)) else 0
  if (x.p.eval (Surd.ofRat r)).sign = 0 then r else (i.lo + i.hi) / 2

/-! ### Sums and products

We add and multiply two roots `r` and `s` of polynomials `p` and `q` in the ring of polynomials in `y` and `z` taken
modulo `p(y)` and `q(z)`, where `y` stands for `r` and `z` for `s`. An element of it is a list of polynomials in `z`,
the coefficients of `1, y, y², …`. Multiplying by `y + z`, or by `y z`, is a linear map on the elements whose degree in
`y` is below that of `p` and whose degree in `z` is below that of `q`, so the powers `1, y + z, (y + z)², …` are
linearly dependent. A dependence among them is a polynomial `f` with `f(y + z) = 0` in that ring, and so with
`f(r + s) = 0`. The polynomial is found by elimination and then checked: `f(y + z)` is computed again by Horner's rule
and must be zero. So only the check needs to be correct, and the proof rests on it alone. The polynomial found divides
the resultant of `p(y)` and `q(t - y)` in `y` (for a product, of `p(y)` and `yⁿ q(t / y)`), and often has a lower
degree. -/

/-- `plus a b` is the sum of two elements, entry by entry. -/
def plus : List Poly → List Poly → List Poly
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => Poly.add x y :: plus a b

/-- `lower k top a cs` subtracts `k c top` from each entry of `a`, where `c` runs through `cs`. It ends with the
shorter of `a` and `cs`. -/
def lower (k : Surd) (top : Poly) : List Poly → List Surd → List Poly
  | x :: a, c :: cs => Poly.sub x (Poly.scale (k * c) top) :: lower k top a cs
  | _, _ => []

/-- `byY p a` is `y a`. Where that reaches `yᵐ`, with `m` the degree of `p`, its coefficient `top` is replaced by
`-(p₀ + p₁ y + ⋯ + pₘ₋₁ yᵐ⁻¹) top / pₘ`, which is the same modulo `p(y)`. -/
def byY (p : Poly) (a : List Poly) : List Poly :=
  let b := (⟨[]⟩ : Poly) :: a
  if b.length = p.degree + 1 then lower (1 / p.lead) (b.getLastD ⟨[]⟩) b.dropLast p.c else b

/-- `byZ q a` is `z a`, each entry taken modulo `q`. -/
def byZ (q : Poly) (a : List Poly) : List Poly := a.map fun x => (Poly.divMod (Poly.mul x ⟨[0, 1]⟩) q).2

/-- Multiplication by `y + z`. -/
def sumStep (p q : Poly) (a : List Poly) : List Poly := plus (byY p a) (byZ q a)

/-- Multiplication by `y z`. -/
def mulStep (p q : Poly) (a : List Poly) : List Poly := byZ q (byY p a)

/-- `run step f` is `f₀ + step (f₁ + step (⋯))`, starting from `1`: the polynomial `f` at the element that `step`
multiplies by, by Horner's rule. -/
def run (step : List Poly → List Poly) (f : Poly) : List Poly :=
  f.c.foldr (fun c acc => plus [Poly.const c] (step acc)) []

/-- The coefficients of `yⁱ zʲ` in an element, for `i < m` and `j < n`, in that order. -/
def entries (m n : Nat) (a : List Poly) : List Surd :=
  (List.range m).flatMap fun i => (List.range n).map fun j => (a.getD i ⟨[]⟩).c.getD j 0

/-- `reduceBy basis v w` subtracts from `v` the multiple of each row of `basis` that makes it zero at the row's pivot,
and the same multiple of the row's combination from the combination `w`. The rows are in increasing order of their
pivots, and each is zero before its pivot. -/
def reduceBy (basis : List (Nat × List Surd × List Surd)) (v w : List Surd) : List Surd × List Surd :=
  basis.foldl (fun (vw : List Surd × List Surd) (b : Nat × List Surd × List Surd) =>
    let k := vw.1.getD b.1 0 / b.2.1.getD b.1 0
    if k.sign == 0 then vw
    else (Poly.both (fun x y => x - y) vw.1 (b.2.1.map (k * ·)), Poly.both (fun x y => x - y) vw.2 (b.2.2.map (k * ·))))
    (v, w)

/-- `place row basis` puts `row` into `basis` in the order of the pivots. -/
def place (row : Nat × List Surd × List Surd) : List (Nat × List Surd × List Surd) → List (Nat × List Surd × List Surd)
  | [] => [row]
  | b :: l => if row.1 < b.1 then row :: b :: l else b :: place row l

/-- `search step m n` is a polynomial `f`, with a last coefficient of 1, such that `f` at the element that `step`
multiplies by is zero, found by elimination over the coefficients of its powers. There are `m n` coefficients, so
there is a dependence among the first `m n + 1` powers. -/
def search (step : List Poly → List Poly) (m n : Nat) : Option Poly :=
  let rec go : Nat → Nat → List Poly → List (Nat × List Surd × List Surd) → Option Poly
    | 0, _, _, _ => none
    | fuel + 1, k, u, basis =>
      let vw := reduceBy basis (entries m n u) (List.replicate k 0 ++ [1])
      match vw.1.findIdx? (·.sign != 0) with
      | none => some (Poly.trim vw.2)
      | some i => go fuel (k + 1) (step u) (place (i, vw.1, vw.2) basis)
  go (m * n + 1) 0 [Poly.const 1] []

/-- `annihilator step m n` is a nonzero polynomial whose value at the element that `step` multiplies by is zero, as
`run` checks. -/
def annihilator (step : List Poly → List Poly) (m n : Nat) : Option Poly := do
  let f ← search step m n
  if f.isZero then none else if (run step f).all Poly.isZero then some f else none

/-- The rational `q` as a root: the single number. -/
def ofRat (q : Rat) : Alg := ⟨⟨[Surd.ofRat (-q), 1]⟩, q, q⟩

/-- The polynomial that `x` is a root of: its own, or `t - x.lo` for a single number. -/
def poly (x : Alg) : Poly := if x.lo = x.hi then ⟨[Surd.ofRat (-x.lo), 1]⟩ else x.p

/-- `x` as the single number it is, when that is rational and `x` is a root of a polynomial with rational coefficients;
otherwise `x`, its interval perhaps narrowed. A rational root of such a polynomial has a denominator that divides `d`,
its last coefficient times the least common denominator of its coefficients, and two such fractions are at least
`1 / d²` apart. So once the interval is narrower than that, it is the simplest fraction there (`simplest`), if it is
rational. Where the coefficients are not rational, only the simplest fraction between the bounds is tried. The steps
of `simplest` follow the continued fractions of the bounds, which have fewer terms than twice the bits of their
denominators, plus two. -/
def exactly (x : Alg) : Alg :=
  let y := match x.p.c.mapM Surd.rat? with
    | some cs => x.narrow (2 * (cs.getLastD 1 * (cs.foldl (fun l c => l.lcm c.den) 1 : Nat)).num.natAbs.log2 + 2)
    | none => x
  let n := 2 * (y.lo.den.log2 + y.hi.den.log2) + 2
  let q := if 0 < y.lo then simplest n y.lo y.hi else if y.hi < 0 then -simplest n (-y.hi) (-y.lo) else 0
  if y.lo ≠ y.hi ∧ (y.p.eval (Surd.ofRat q)).sign = 0 then ofRat q else y

/-- `settle g ch lo hi` is the root of `g` between `lo` and `hi`, when it is the only one there and neither bound is a
root, or the single number when the bounds are equal. The polynomial `g` has no repeated roots, and `ch` is its
chain with its derivative, with the enclosures of their coefficients. -/
def settle (g : Poly) (ch : List (Poly × List Iv)) (lo hi : Rat) : Option Alg :=
  if lo = hi then some (ofRat lo)
  else if (g.eval (Surd.ofRat lo)).sign ≠ 0 ∧ (g.eval (Surd.ofRat hi)).sign ≠ 0 ∧ Poly.lostIn ch lo hi = 1 then
    some (exactly ⟨g, lo, hi⟩)
  else none

/-- `pick image g ch fuel x y` settles on the root of `g` in the interval `image x y`, halving the intervals of `x`
and `y` until it can, at most `fuel` times. An `image` of `none` gives no interval yet. -/
def pick (image : Alg → Alg → Option (Rat × Rat)) (g : Poly) (ch : List (Poly × List Iv)) :
    Nat → Alg → Alg → Option Alg
  | 0, _, _ => none
  | fuel + 1, x, y =>
    match (image x y).bind fun (lo, hi) => settle g ch lo hi with
    | some z => some z
    | none => pick image g ch fuel x.halve y.halve

/-- The number of halvings after which a width `w` is below `2^-d`. -/
def halvings (w : Rat) (d : Nat) : Nat := (w * (2 ^ d : Nat)).ceil.toNat.log2 + 1

/-- `finish f image w x y` is the root of `f` in the interval `image x y`, once the intervals of `x` and `y` are
narrow enough. The polynomial is first reduced to its square-free part. Halving goes on until the width `w` of the
image, halved as often, is below the distance between two roots of that part (`Poly.apart`), where only the root
sought can be in the interval. -/
def finish (f : Poly) (image : Alg → Alg → Option (Rat × Rat)) (w : Rat) (x y : Alg) : Option Alg :=
  let g := f.squarefree
  let ch := Poly.chain g (Poly.deriv g)
  pick image g (ch.map fun q => (q, q.encl)) (halvings w (Poly.apart g ch + 1) + 1) x y

/-- The greatest absolute value of a bound of `x`. -/
def bound (x : Alg) : Rat := max (max x.lo (-x.lo)) (max x.hi (-x.hi))

/-- The negative of a root, a root of `p(-t)`. -/
def neg (x : Alg) : Alg :=
  if x.lo = x.hi then ofRat (-x.lo) else ⟨Poly.trim (Poly.flip x.p.c), -x.hi, -x.lo⟩

/-- The sum of two roots. It is `none` if its polynomial is not found or the root is not isolated in time. -/
def add (x y : Alg) : Option Alg :=
  if x.lo = x.hi ∧ y.lo = y.hi then some (ofRat (x.lo + y.lo))
  else do
    let f ← annihilator (sumStep x.poly y.poly) x.poly.degree y.poly.degree
    finish f (fun x y => some (x.lo + y.lo, x.hi + y.hi)) (x.hi - x.lo + (y.hi - y.lo)) x y

/-- The least and the greatest of the products of a bound of `x` and a bound of `y`. -/
def corners (x y : Alg) : Rat × Rat :=
  let a := x.lo * y.lo; let b := x.lo * y.hi; let c := x.hi * y.lo; let d := x.hi * y.hi
  (min (min a b) (min c d), max (max a b) (max c d))

/-- The product of two roots. It is `none` if its polynomial is not found or the root is not isolated in time. -/
def mul (x y : Alg) : Option Alg :=
  if x.lo = x.hi ∧ y.lo = y.hi then some (ofRat (x.lo * y.lo))
  else if x.lo = x.hi ∧ x.lo = 0 ∨ y.lo = y.hi ∧ y.lo = 0 then some (ofRat 0)
  else do
    let f ← annihilator (mulStep x.poly y.poly) x.poly.degree y.poly.degree
    let w := (x.hi - x.lo) * (y.bound + (y.hi - y.lo)) + (y.hi - y.lo) * x.bound
    finish f (fun x y => some (corners x y)) w x y

/-- The reciprocal of a root, a root of `tᵐ p(1/t)`. It is `none` for zero, and if the root is not isolated in time. -/
def inv (x : Alg) : Option Alg :=
  if x.lo = x.hi then if x.lo = 0 then none else some (ofRat x.lo⁻¹)
  else if x.lo < 0 ∧ 0 < x.hi ∧ (x.p.eval 0).sign = 0 then none
  else
    let f := Poly.trim x.p.c.reverse
    if f.isZero then none
    else
      -- By Cauchy's bound on the roots of `f`, no root of `p` but zero is nearer to zero than `1 / reach`. Below that
      -- width the interval holds no zero, and the reciprocals of its bounds are within `4 reach²` times its width.
      let reach : Rat := Poly.above (f.size / f.lead.abs) + 1
      let w := (x.hi - x.lo) * (4 * reach * reach + 2 * reach)
      finish f (fun x _ => if 0 < x.lo ∨ x.hi < 0 then some (x.hi⁻¹, x.lo⁻¹) else none) w x x

/-- The number `c` as a root: of `t - c`, between the bounds of its enclosure to whole numbers, or the single number
where it is one of them. Halving narrows the interval where that is needed. -/
def ofSurd (c : Surd) : Alg :=
  let i := Iv.ofSurd c 0
  let p : Poly := ⟨[-c, 1]⟩
  if i.lo = i.hi ∨ (p.eval (Surd.ofRat i.lo)).sign = 0 then ofRat i.lo
  else if (p.eval (Surd.ofRat i.hi)).sign = 0 then ofRat i.hi
  else ⟨p, i.lo, i.hi⟩

/-- The sum of a root and an exact number. -/
def addSurd (x : Alg) (c : Surd) : Option Alg := x.add (ofSurd c)

/-- The product of a root and an exact number. -/
def mulSurd (x : Alg) (c : Surd) : Option Alg := x.mul (ofSurd c)

end Alg

/-- A parameter along a curve. It is either a quotient of two sums of square roots with a positive
denominator, or a root of a polynomial. -/
inductive Num where
  | quot (n d : Surd)
  | root (x : Alg)
deriving Inhabited

/-- `Num.cmp x y` is -1 if `x` is below `y`, 1 if it is above and 0 if they are equal, however each is
represented. -/
def Num.cmp : Num → Num → Int
  | quot n d, quot n' d' => (n * d' - n' * d).sign
  | root x, quot n d => x.cmpAt (n / d)
  | quot n d, root x => -(x.cmpAt (n / d))
  | root x, root y => x.cmp y

/-- The polynomial of the surface `s` along the line `p + t d`, as a polynomial in `t`. -/
def Surf.onLine (s : Surf) (p d : P3) : Poly :=
  s.poly (α := Poly) ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩

/-- The intersections of the line `p + t d` with the surface `s`, as multiples of `d` from `p`. Every point
appears once, in order and exactly, whatever the surface's degree. The result is `none` if the line lies in the
surface. -/
def Surf.meetsLine (s : Surf) (p d : P3) : Option (List Alg) := (s.onLine p d).roots

/-- A polynomial in `t` over a power of `1 + t²`. This is what a surface's polynomial becomes around a closed
curve, with `t` the tangent of the half angle. -/
structure Turned where
  num : Poly
  k : Nat

/-- The numerator of `a` over the `k`-th power of `1 + t²`, where `k` is no less than `a.k`. -/
def Turned.lift (a : Turned) (k : Nat) : Poly :=
  (List.range (k - a.k)).foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) a.num

instance : Arith Turned where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- The polynomial of the surface `s` around `c + cos θ u + sin θ w`, in `t = tan (θ/2)`. We substitute
`cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2 t / (1 + t²)` and drop the denominator, a power of `1 + t²` that is
never zero. -/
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

/-- The polynomial of the surface `s` along `c + t u + t² w`. When `back` holds, it is instead the polynomial
along `c + t u + t⁻¹ w`, times a power of `t`. -/
def Surf.onBow (s : Surf) (c u w : P3) (back : Bool) : Poly :=
  if back then
    let at_ := fun (c u w : Surd) => (⟨Poly.trim [w, c, u], 1⟩ : Over)
    (s.poly (α := Over) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num
  else s.poly (α := Poly) ⟨Poly.trim [c.x, u.x, w.x], Poly.trim [c.y, u.y, w.y], Poly.trim [c.z, u.z, w.z]⟩

/-- The polynomial of the surface `s` along the cubic `c + t² v + (t³ + b t) w`. -/
def Surf.onCube (s : Surf) (c v w : P3) (b : Surd) : Poly :=
  let at_ := fun (c v w : Surd) => Poly.trim [c, b * w, v, w]
  s.poly (α := Poly) ⟨at_ c.x v.x w.x, at_ c.y v.y w.y, at_ c.z v.z w.z⟩

/-- The intersections of the curve of `Surf.onBow` with the surface `s`, every point once, in order and exact.
For the `t⁻¹` form, only those with `t > 0` are kept. -/
def Surf.meetsBow (s : Surf) (c u w : P3) (back : Bool) : Option (List Alg) :=
  (s.onBow c u w back).roots.map fun l => if back then l.filter fun x => x.cmpRat 0 > 0 else l

/-- The intersections of the closed curve `c + cos θ u + sin θ w` with the surface `s`, every point once and
exact. Each is given as the tangent of the half angle, which lies from -1 to 1. The angle is measured from `u`
for the half of the curve around `u` (`false`) and from `-u` for the other half (`true`), so that no point falls
where the tangent is infinite. The result is `none` if the curve lies in the surface. -/
def Surf.meetsRound (s : Surf) (c u w : P3) : Option (List (Bool × Alg)) := do
  let near ← (s.onRound c u w).roots
  let far ← (s.onRound c (-u) (-w)).roots
  return (near.filter fun x => x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0).map (fun x => (false, x))
    ++ (far.filter fun x => x.cmpRat (-1) > 0 && x.cmpRat 1 < 0).map (fun x => (true, x))

end LeanKernel
