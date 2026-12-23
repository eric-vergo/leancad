import BrepBench
import LeanKernel.Edit
import LeanKernel.Tight

/-!
# Tests of the tight bounds on volumes

In this file we collect the tests of `Solid.volumeWithin` and of what it is made of. That its bounds hold the volume is
proved. These tests check the compiled program against volumes known apart from it, and that the bounds come close.

* Solids whose volume is known, by a closed form or by an integral worked out apart from the kernel, and every case of
  brep-bench: the bounds hold the volume.
* Recipes without an end, though they give a box: there are no bounds, but a reason.
* Each single step, on random numbers and where its error is at its largest: the enclosure holds the exact value, computed in
  rational numbers in another way.

## Tags

volume, bounds, enclosure, test
-/

open LeanKernel LeanKernel.Tight BrepBench

namespace TightTests

/-! ### Solids -/

open Solid in
section
def q (a : Int) (b : Nat) : Surd := .ofRat (mkRat a b)
def box (a b c x y z : Rat) : Option Box := some ⟨(a, b, c), (x, y, z)⟩
def at3 (p : P3) (x y z : Rat) : Bool := p.x == Surd.ofRat x && p.y == Surd.ofRat y && p.z == Surd.ofRat z

/-- A ball in a box of half its size. -/
def ballCut : Solid := prim [(.sphere (vec 0 0 0) 1, false)] (box (-1 / 2) (-1 / 2) (-1 / 2) (1 / 2) (1 / 2) (1 / 2))
/-- A bar between two planes that slant away from each other, whose recipe gives it an end that no side makes. -/
def openTrough : Solid := prim [(.plane (vec 0 1 0) 1, false), (.plane (vec 0 (-1) 0) 0, false), (.plane (vec 1 0 (-1)) 0, false),
  (.plane (vec 1 0 1) 3, false), (.plane (vec (-1) 0 (-1)) (-2), false)] (box (-9) (-9) (-9) 11 10 11)
/-- Both halves of an elliptic cone below a plane, in the box of the upper one. -/
def twoCones : Solid := prim [(.horn (vec 0 0 0) (vec 2 0 0) (vec 0 1 0) (vec 0 0 3), false), (.plane (vec 0 0 1) 3, false)] (box (-2) (-1) 0 2 1 3)
/-- What is left of a ball's outside, and a cylinder without ends, in boxes. -/
def noBall : Solid := prim [(.sphere (vec 0 0 0) 1, true)] (box (-1) (-1) (-1) 1 1 1)
def noEnds : Solid := prim [(.cyl (vec 0 0 0) (vec 0 0 1) 1, false)] (box (-1) (-1) (-1) 1 1 1)
/-- A paraboloid of an opening of a millionth, with a tail that leaves the box thin and far out. -/
def tail : Solid := prim [(.quad (vec 0 0 0) (vec 1 2 2) 0 (q 1 1000000) 0, false), (.sphere (vec 0 0 0) 100, false)] (box (-1) (-1) (-1) 1 1 1)
/-- The cube from `x` to `y` along each axis, with the box `o` for its own. -/
def blockIn (x y : Surd) (o : Option Box) : Solid := match block (vec x x x) (vec y y y) with
  | .prim l _ => prim l o
  | s => s

/-- Recipes without an end, though they give a box. -/
def outsides : List (String × Solid) := [
  ("a trough with an open end", openTrough), ("two cones in the box of one", twoCones), ("the outside of a ball", noBall),
  ("a cylinder without ends", noEnds)]

def rod : Solid := ellipticCylinder 3 3 (-4) 4
def slot : Solid := prim [(.plane (vec 4 0 (-1)) 40, false), (.plane (vec (-4) 0 (-1)) (-40), false),
  (.plane (vec 0 0 1) 9, false), (.plane (vec 0 0 (-1)) (-2), false), (.plane (vec 0 1 0) 11, false), (.plane (vec 0 (-1) 0) 1, false)] none
def slotted (low : Int) : Solid := block (vec 0 0 (q low 1)) (vec 20 10 8) \ slot
def bowl (lo hi : Surd) (n m : P3) : Solid :=
  quadric 0 1 0 0 4 ∩ halfSpace n 0 ∩ halfSpace m 0 ∩ block (vec (-4) (-4) lo) (vec 4 4 hi)
def tubes (k : Rat) : List (Surf × Bool) :=
  let r := fun (x : Rat) => Surd.ofRat (x * k)
  let far := r 100
  [(.tube (vec 0 0 0) (vec (r 5) 0 0) (vec 0 (r 4) 0), false), (.tube (vec 0 0 0) (vec 0 (r 3) 0) (vec 0 0 (r 6)), false),
   (.plane (vec 1 0 0) far, false), (.plane (vec (-1) 0 0) far, false), (.plane (vec 0 1 0) far, false),
   (.plane (vec 0 (-1) 0) far, false), (.plane (vec 0 0 1) far, false), (.plane (vec 0 0 (-1)) far, false)]

/-- A volume that is known: exactly, or as decimals, of which the last may be off by one. -/
inductive Known where
  | exact (v : Val)
  | places (x : Rat) (digits : Nat)

def Known.within : Known → Rat × Rat
  | .exact v => let e := v.enclose; (e.lo, e.hi)
  | .places x n => (x - mkRat 1 (10 ^ n), x + mkRat 1 (10 ^ n))

/-- Solids whose volume is known, with how many digits the bounds must give at least. -/
def solids : List (String × Res Solid × Known × Nat) := [
  ("a cylinder in itself and a ball", .ok (rod ∩ (rod ∪ ball (vec 0 0 0) 5)), .exact (72 * Val.pi), 5),
  ("a cone and a peg in its side", .ok (frustum (vec 0 0 0) (vec 0 0 6) 0 6 ∪ (Solid.cylinder (vec 7 0 6) (vec 7 0 10) 1 ∩ ball (vec 14 0 0) 10)),
    .places (mkRat 229615673996 1000000000) 8, 4),
  ("two bars that cross off their axes", .ok (Solid.cylinder (vec (-9) 0 0) (vec 9 0 0) 3 ∪ Solid.cylinder (vec 0 (q 1 2) (-9)) (vec 0 (q 1 2) 9) 2),
    .places (mkRat 665514790405 1000000000) 8, 4),
  ("nothing", .ok (ball (vec 0 0 0) 1 \ ball (vec 0 0 0) 2), .exact 0, 0),
  ("a ball at a fraction", .ok (ball (vec (q 1 3) (q 2 7) (q 5 11)) (q 17 13)), .exact (4 * Val.pi / 3 * Val.ofSurd (q 17 13) ^ 3), 5),
  ("a cylinder about a slanted axis", .ok (Solid.cylinder (vec 0 0 0) (vec 1 2 3) 1), .exact (Val.pi * Val.ofSurd (√14)), 5),
  ("a ring about a slanted axis", .ok (ring (vec 0 0 0) (vec 1 2 3) 5 2), .exact (40 * Val.pi ^ 2), 5),
  ("a ball with a slanted bore", .ok (ball (vec 1 0 0) 5 \ Solid.cylinder (vec (-5) (-12) (-12)) (vec 7 12 12) 3), .exact (256 * Val.pi / 3), 5),
  ("two cones on one another", .ok (frustum (vec 0 0 0) (vec 0 0 6) 0 6 ∪ frustum (vec 0 0 6) (vec 0 0 9) 6 0), .exact (108 * Val.pi), 5),
  ("a drum with a saddle for its top", .ok saddleDrum, .exact (640 * Val.pi), 5),
  ("an elliptic drum with its rim chamfered", (ovalDrum 6 3).bevelled (atHeight 10) (fun _ => false) (.two 1 1),
    .exact (180 * Val.pi - (1 / 2 : Surd) * oval 6 3 + (1 / 3 : Surd) * Val.pi), 1),
  ("two cylinders that cross in a slanted plane", .ok (Solid.cylinder (vec (-4) (-8) (-8)) (vec 4 8 8) 3 ∩ Solid.cylinder (vec (-8) (-4) 8) (vec 8 4 (-8)) 3), .exact 144, 0),
  ("a thousandth of a ball less a ball", .ok (ball (vec 0 0 0) (q 1 1000) \ ball (vec (q 1 1000) 0 0) (q 1 1000)),
    .exact (11 * Val.pi / 12 * Val.ofSurd (q 1 1000000000)), 3),
  ("a million times a ball less a ball", .ok (ball (vec 0 0 0) 1000000 \ ball (vec 1000000 0 0) 1000000),
    .exact (11 * Val.pi / 12 * Val.ofSurd (.ofRat (10 ^ 18))), 3),
  ("three cylinders that cross", .ok (Solid.cylinder (vec (-5) 0 0) (vec 5 0 0) 2 ∩ Solid.cylinder (vec 0 (-5) 0) (vec 0 5 0) 2 ∩ Solid.cylinder (vec 0 0 (-5)) (vec 0 0 5) 2),
    .exact (Val.ofSurd (64 * (2 - √2))), 3),
  ("a wedge on a block", .ok (block (vec (-2) 0 0) (vec 2 2 2) ∪
    (block (vec (-2) 0 2) (vec 2 2 3) ∩ halfSpace (vec 2 (-1) 0) 0 ∩ halfSpace (vec (-2) (-1) 0) 0)), .exact 18, 6),
  ("a prism on the rim of a cylinder", .ok (Solid.cylinder (vec 0 0 0) (vec 0 0 2) 2 ∪
    (Solid.cylinder (vec 0 0 2) (vec 0 0 3) 2 ∩ halfSpace (vec (-1) 2 0) 2 ∩ halfSpace (vec (-1) (-2) 0) 2)), .places (mkRat 32041922101 1000000000) 8, 4),
  ("hollows of a paraboloid in a block", .ok (block (vec (-4) (-4) (-4)) (vec 4 4 5) \
    (bowl 0 (q 1 2) (vec (-1) 0 0) (vec 0 1 0) ∪ bowl (q 1 2) 1 (vec (-1) 0 0) (vec 0 1 0) ∪
      bowl (q 1 2) 1 (vec 1 0 0) (vec (-4) (-3) 0) ∪ bowl 0 (q 1 2) (vec 3 (-4) 0) (vec (-1) 0 0))), .places (mkRat 575428688509 1000000000) 8, 2),
  ("a cube with a corner rounded by 6", (block (vec 0 0 0) (vec 10 10 10)).rounded fun p =>
    if at3 p 10 10 5 || at3 p 10 5 10 || at3 p 5 10 10 then some 6 else none, .places (mkRat 804389342117 1000000000) 8, 3),
  ("a block with an edge cut off", (block (vec 0 0 0) (vec 10 8 6)).bevelled (at3 · 10 8 3) (facing (vec 1 0 0) 10) (.two 1 1), .exact 477, 5),
  ("two elliptic cylinders that cross, 5000 long", boxed (tubes 1000), .places (mkRat 52226331292274 100) 2, 3),
  ("a ball in a box too small for it", .ok ballCut, .exact (4 * Val.pi / 3), 4),
  ("a ball in a flat box", .ok (prim [(.sphere (vec 0 0 0) 1, false)] (box (-1) (-1) 0 1 1 0)), .exact (4 * Val.pi / 3), 4),
  ("a ball without a box, far from the origin", .ok (prim [(.sphere (vec 1000 0 0) 1, false)] none), .exact (4 * Val.pi / 3), 4),
  ("a block in a box elsewhere", .ok (blockIn 0 1 (box 100 100 100 101 101 101)), .exact 1, 6),
  ("a ball in a box too small for it, beside a block", .ok (ballCut ∪ block (vec 5 0 0) (vec 6 1 1)), .exact (4 * Val.pi / 3 + 1), 4),
  ("a block without a ball in a box too small, in a box too small", .ok (blockIn (-3) 3 (box (-1) (-1) (-1) 1 1 1) \ ballCut),
    .exact (216 - 4 * Val.pi / 3), 4),
  ("a solid with a thin tail", .ok tail, .places (mkRat 5235988 100000000000) 10, 5)]

/-- As `solids`, with how many cells are measured: a cell of these takes long. -/
def slow : List (String × Res Solid × Known × Nat × Nat) := [
  ("an elliptic drum with its rim filleted", (ovalDrum 6 3).filleted (atHeight 10) 1,
    .exact (180 * Val.pi - (1 - Val.pi / 4) * oval 6 3 + 2 * Val.pi * (5 / 6 - Val.pi / 4)), 0, 400)]
end

/-- What is wrong with the bounds of a solid whose volume is known, if anything: they don't hold it, or give fewer digits than
they should. -/
def solidWrong (s : Res Solid) (v : Known) (digits : Nat) (ask : Ask := {}) : Option String :=
  match s.bind (·.volumeWithin ask) with
  | .error why => some s!"no bounds: {why}"
  | .ok a =>
    let (lo, hi) := v.within
    if a.hi < lo || hi < a.lo then some s!"{a.told} does not hold the volume, {fl lo}"
    else if lo > 0 && (a.hi - a.lo) * (10 ^ digits : Nat) > a.hi then some s!"only {a.told}, for {digits} digits" else none
where fl (x : Rat) : String := Iv.decimalOf x 12

/-! ### Random numbers, and exact values of polynomials -/

/-- Random choices. -/
abbrev G := StateM UInt64
def u64 : G UInt64 := do
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)
def nat (n : Nat) : G Nat := do return ((← u64) >>> 11).toNat % n
/-- A number from `-2^b` to `2^b`, for `b ≤ 100`. -/
def upTo (b : Nat) : G Int := do
  let x := (← u64).toNat * 2 ^ 64 + (← u64).toNat
  return ((x % (2 ^ (b + 1) + 1) : Nat) : Int) - 2 ^ b
/-- A coefficient of a size that is itself random, with the awkward ones often. -/
def coeff (b : Nat) : G Int := do
  match ← nat 10 with
  | 0 => return 0
  | 1 => return -1
  | 2 => return 2 ^ (min b 27) - 1
  | 3 => return -(2 ^ (min b 27))
  | 4 => return 2 ^ b
  | 5 => return -(2 ^ b)
  | _ => do let k ← nat (b + 1); upTo k
def frac : G Rat := do
  match ← nat 6 with
  | 0 => return 1
  | 1 => return -1
  | _ => return mkRat ((← nat 2049) - 1024 : Int) 1024

def powr (x : Rat) : Nat → Rat | 0 => 1 | n + 1 => powr x n * x

/-- How many coefficients a polynomial in two variables of total degree at most `d` has. -/
def count (d : Nat) : Nat := (d + 1) * (d + 2) / 2

/-- A polynomial of total degree at most `d`, from its coefficients in the order of their degree. -/
def twoOf (d : Nat) (c : Array Int) (off : Int) : Two :=
  ⟨Two.build (d + 1) (d + 1) fun i j => c[(i + j) * (i + j + 1) / 2 + j]!, off⟩

def evalTwo (d : Nat) (p : Two) (u v : Rat) : Rat := Id.run do
  let mut s : Rat := 0
  for i in [0:d + 1] do for j in [0:d + 1 - i] do s := s + p.at_ (d + 1) i j * (powr u i * powr v j)
  return s
def evalLine (p : Array Int) (u : Rat) : Rat := p.foldr (fun (a : Int) (y : Rat) => y * u + (a : Rat)) 0
def evalCube (p : Tight.Poly) (x y z : Rat) : Rat := Id.run do
  let mut s : Rat := 0
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
    s := s + p.at_ i j k * (powr x i * powr y j * powr z k)
  return s

structure Tally where
  tried : Nat := 0
  bad : Nat := 0
  /-- What was wrong first. -/
  first : String := ""
/-- One comparison more, of an error with what it may be. -/
def Tally.add (t : Tally) (used allowed : Rat) (what : Unit → String) : Tally :=
  let bad := used > allowed
  { tried := t.tried + 1, bad := t.bad + (if bad then 1 else 0), first := if bad && t.first == "" then what () else t.first }
def fl (q : Rat) : String := Iv.decimalOf q 12

def absr (x : Rat) : Rat := if x < 0 then -x else x

/-! ### Products -/

def randTwo (d : Nat) (b : Nat) : G Two := do
  let mut c : Array Int := #[]
  for _ in [0:count d] do c := c.push (← coeff b)
  let e ← nat (2 ^ (← nat 40))
  return twoOf d c (if (← nat 3) == 0 then 0 else (e : Int))

def testMul (d n : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:n] do
    let b := 57 - (count d).log2 - 1
    let p ← randTwo d (← nat (b + 1))
    let q ← randTwo d (← nat (b + 1))
    let r := Two.mul (d + 1) (d + 1) p q
    for _ in [0:4] do
      let (u, v) := (← frac, ← frac)
      let (x, y, z) := (evalTwo d p u v, evalTwo d q u v, evalTwo d r u v)
      for (e, f) in [((1 : Rat), (1 : Rat)), (1, -1), (-1, 1), (-1, -1)] do
        t := t.add (absr ((x + e * p.off) * (y + f * q.off) / unit - z)) r.off fun _ => s!"d {d} at {u} {v}: {repr p.c} {p.off} {repr q.c} {q.off}"
  return t

def randLine (n b : Nat) : G Two := do
  let mut c : Array Int := #[]
  for _ in [0:n] do c := c.push (← coeff b)
  let e ← nat (2 ^ (← nat 40))
  return ⟨c, if (← nat 3) == 0 then 0 else (e : Int)⟩

def testLine (n k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let b := 57 - n.log2 - 1
    let p ← randLine n (← nat (b + 1)); let q ← randLine n (← nat (b + 1))
    let r := Two.mul n 1 p q
    for _ in [0:4] do
      let u ← frac
      let (x, y, z) := (evalLine p.c u, evalLine q.c u, evalLine r.c u)
      for (e, f) in [((1 : Rat), (1 : Rat)), (1, -1), (-1, 1), (-1, -1)] do
        t := t.add (absr ((x + e * p.off) * (y + f * q.off) / unit - z)) r.off fun _ => s!"n {n} at {u}: {repr p.c} {p.off} {repr q.c} {q.off}"
  return t

/-! ### Moving a polynomial into a part of the cell, its range, its half-space share -/

def randPoly (n b : Nat)   : G Tight.Poly := do
  let mut c : Array Int := #[]
  for _ in [0:(n + 1) * (n + 1) * (n + 1)] do
    let x ← coeff b
    c := c.push (if (← nat 3) == 0 then 0 else x)
  return ⟨⟨n, c⟩, 0⟩

def testMoved (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let n ← nat 5
    let p ← randPoly n (← nat 101)
    let a ← nat 3
    let m ← upTo (← nat 101)
    let room := one - size m
    let x ← upTo 100
    let r : Int := if (← nat 3) == 0 then room else (x.toNat : Int) % (room + 1)
    let q := p.moved a m r
    for _ in [0:4] do
      let (x, y, z) := (← frac, ← frac, ← frac)
      let go := fun (x : Rat) => (m + r * x) / one
      let was := if a == 0 then evalCube p (go x) y z else if a == 1 then evalCube p x (go y) z else evalCube p x y (go z)
      t := t.add (absr (evalCube q x y z - was)) q.off fun _ => s!"moved {repr p.c} axis {a} to {m} {r}"
  return t

def testRange (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let p ← randPoly (← nat 5) (← nat 101)
    let e ← nat 1000
    let p : Tight.Poly := { p with off := (e : Int) }
    let (lo, hi) := p.range
    for _ in [0:4] do
      let x := evalCube p (← frac) (← frac) (← frac)
      t := t.add (max (x + p.off - hi) (lo - (x - p.off))) 0 fun _ => s!"range {repr p.c}"
  return t

/-- The part of the cube from -1 to 1 where `a x + b y + c z + e ≤ 0`, for positive `a ≥ b ≥ c`, by integrating the cross-section:
a road of its own, in rational numbers. The length along `x` is `clamp`, whose integral over `y` and `z` is taken with the second and
third antiderivatives of the positive part. -/
def exactShare (a b c e : Rat) : Rat :=
  -- ∫∫ over y, z in [-1, 1] of (length of {x ∈ [-1, 1] : a x ≤ -(e + b y + c z)})
  -- length = (clamp(L, -1, 1) + 1), L = -(e + b y + c z) / a; clamp(L) + 1 = (L + 1)⁺ - (L - 1)⁺
  let pos3 := fun (x : Rat) => if x ≤ 0 then (0 : Rat) else x * x * x / 6
  -- ∫∫ (s - β y - γ z)⁺ dy dz over [-1,1]² = Σ ± pos3(s ± β ± γ) / (β γ)
  let twice := fun (s β γ : Rat) => (pos3 (s + β + γ) - pos3 (s + β - γ) - pos3 (s - β + γ) + pos3 (s - β - γ)) / (β * γ)
  twice (-e / a + 1) (b / a) (c / a) - twice (-e / a - 1) (b / a) (c / a)

def testShare (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let b ← nat 101
    let nz : G Int := do let x ← upTo b; return if x == 0 then 1 else x
    let (x, y, z, e) := (← nz, ← nz, ← nz, ← upTo (← nat 102))
    let p : Tight.Poly := ⟨⟨1, #[e, z, y, 0, x, 0, 0, 0]⟩, 0⟩
    let (lo, hi) := p.share
    let v := exactShare (size x) (size y) (size z) e * one
    t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"share {x} {y} {z} {e}: {lo} {hi} {fl v}"
  return t

/-! ### Polynomials in one variable with rational coefficients, for exact integrals -/

abbrev Q := Array Rat
def qadd (p q : Q) : Q := (Array.range (max p.size q.size)).map fun i => p.getD i 0 + q.getD i 0
def qmul (p q : Q) : Q := Id.run do
  let mut c : Q := Array.replicate (p.size + q.size) 0
  for i in [0:p.size] do for j in [0:q.size] do c := c.modify (i + j) (· + p[i]! * q[j]!)
  return c
def qpow (p : Q) : Nat → Q | 0 => #[1] | n + 1 => qmul (qpow p n) p
def qint (p : Q) (a b : Rat) : Rat := Id.run do
  let mut s : Rat := 0
  for i in [0:p.size] do s := s + p[i]! * (powr b (i + 1) - powr a (i + 1)) / (i + 1 : Nat)
  return s
/-- `∫_{u0}^{u1} ∫_{r(u)}^{1} p dv du`, in units, for the polynomial `p` in units. -/
def exactOver (d : Nat) (p : Two) (r : Q) (u0 u1 : Rat) : Rat := Id.run do
  let mut s : Rat := 0
  for t in [0:d + 1] do for j in [0:t + 1] do
    let c := p.at_ (d + 1) (t - j) j
    if c != 0 then
      let f := qadd #[1] ((qpow r (j + 1)).map (- ·))
      let f := f.map (· * (c : Rat) / (j + 1 : Nat))
      s := s + qint (qmul (Array.replicate (t - j) 0 |>.push 1) f) u0 u1
  return s

def ofTerms (d : Nat) (l : List (Nat × Nat × Rat)) : Two := Id.run do
  let mut c : Array Int := Array.replicate (count d) 0
  for (i, j, x) in l do c := c.modify ((i + j) * (i + j + 1) / 2 + j) (· + (x * unit).floor)
  return twoOf d c 0

/-- `p = k (v - r u) h(u, v)`, with `h` near one, `r` a line or a curve that leaves the square at a rational place. The exact integral
of its positive part against `positive`. Everything has denominators that go into the unit. -/
def testPositive (k : Nat) (wide : Bool) : G (Tally × Rat) := do
  let d := 8
  let mut t : Tally := {}
  let mut widest : Rat := 0
  for _ in [0:k] do
    let dy : Nat → G Rat := fun b => do return mkRat ((← nat (2 * 2 ^ b + 1)) - 2 ^ b : Int) (2 ^ b)
    -- the curve: `r u = e + (u - x) g u`, with `g` from 1/8 up
    let kind ← nat 3
    let (r, u0, u1) ← (do
      if kind == 0 then
        -- stays within the square
        let a ← dy 6
        let b := (← dy 6) * (1 - absr a) / 2
        let c := (← dy 6) * (1 - absr a) / 4
        return ((#[a, b, c, (← dy 5) * (1 - absr a) / 4] : Q), (-1 : Rat), (1 : Rat))
      else
        -- reaches 1 at `x`, going up; it is above -1 on the way as its slope is at most 2 / (x + 1)
        let x ← dy 8
        let x := if x ≤ -1 + 1 / 64 then 0 else x
        let most : Rat := min 1 (2 / (x + 1))
        let g : Rat := most * (1 / 2 + (← dy 6) / 4)
        let g2 : Rat := most * (← dy 6) / 8
        -- the denominators must be powers of two
        let snap := fun (q : Rat) => mkRat (q * 4096).floor 4096
        let g := snap g; let g2 := snap g2
        return ((qadd #[1] (qmul #[-x, 1] #[g, g2])), -1, x) : G (Q × Rat × Rat))
    let h1 := (← dy 6) / (if wide then 4 else 16); let h2 := (← dy 6) / (if wide then 4 else 16); let h3 := (← dy 6) / 16
    let size_ : Rat := mkRat 1 (2 ^ (← nat 10))
    -- p = s (v - r u) (1 + h1 u + h2 v + h3 u v)
    let h : List (Nat × Nat × Rat) := [(0, 0, 1), (1, 0, h1), (0, 1, h2), (1, 1, h3)]
    let l1 : List (Nat × Nat × Rat) := (0, 1, 1) :: (List.range r.size).map fun i => (i, 0, -(r.getD i 0))
    let terms := h.flatMap fun (i, j, x) => l1.map fun (i', j', y) => (i + i', j + j', x * y * size_)
    if terms.any fun (i, j, x) => i + j > d || (x * unit).den != 1 then continue
    let p := ofTerms d terms
    let v := exactOver d p r u0 u1
    let flip ← nat 4
    -- the mirror images, and the variables exchanged
    let p := if flip % 2 == 1 then p.turned (d + 1) else p
    let ((lo, hi), _) := p.positive d
    widest := max widest ((hi - lo : Int) : Rat)
    t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"positive {repr p.c}: {lo} {hi} {fl v}, r {r}, {u0} {u1}"
  return (t, widest / unit)

/-- A linear function with an error: `(a + b u + c v + e)⁺` for every `e` within the error has its integral in the bounds. -/
def testPositiveLinear (k : Nat) : G Tally := do
  let d := 8
  let mut t : Tally := {}
  for _ in [0:k] do
    let s ← nat 55
    let nz : G Int := do let x ← upTo s; return if x == 0 then 1 else x
    let (a, b, c) := (← upTo (← nat 56), ← nz, ← nz)
    let off : Int := ((← nat (2 ^ (← nat 30))) : Nat)
    let p : Two := twoOf d ((Array.replicate (count d) (0 : Int)).set! 0 a |>.set! 1 b |>.set! 2 c) off
    let ((lo, hi), _) := p.positive d
    let pos3 := fun (x : Rat) => if x ≤ 0 then (0 : Rat) else x * x * x / 6
    let exact := fun (a : Rat) => let (b, c) : Rat × Rat := (size b, size c)
      (pos3 (a + b + c) - pos3 (a + b - c) - pos3 (a - b + c) + pos3 (a - b - c)) / (b * c)
    for e in [(0 : Rat), off, -off] do
      let v := exact (a + e)
      t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"positive of {a} {b} {c} within {off}: {lo} {hi} {fl v}"
  return t

/-- `between`: the exact integral over a part of the interval, with the error at its worst. `atLeast`: the sign on both sides. -/
def testBetween (k : Nat) : G (Tally × Tally) := do
  let mut t : Tally := {}
  let mut t' : Tally := {}
  for _ in [0:k] do
    let n := 1 + (← nat 17)
    let p ← randLine n (← nat 53)
    let (s, e) := (← frac, ← frac)
    let (s, e) := (min s e, max s e)
    let (lo, hi) := Line.between n p (s * unit).floor (e * unit).floor
    let v := qint (p.c.map fun (x : Int) => (x : Rat)) s e
    for f in [(1 : Rat), -1] do
      let v := v + f * p.off * (e - s)
      t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"between {repr p.c} {p.off} {s} {e}: {lo} {hi} {fl v}"
    -- a curve with a slope of one sign that crosses the level somewhere: the guess is moved off by a random amount
    let level : Int := if (← nat 2) == 0 then unit else -unit
    let guess : Int := (max (-1) (min 1 (← frac)) * unit).floor
    if let some ((x, y), w) := Line.atLeast n p level (some guess) then
      for _ in [0:4] do
        let u ← frac
        let v := evalLine p.c u
        let inside := decide ((x : Rat) ≤ u * unit) && decide (u * unit ≤ (y : Rat)) && x < y
        -- where the answer is wrong, the polynomial is within `w` of the level
        for f in [(1 : Rat), -1] do
          let v := v + f * p.off
          let wrong := inside != decide (v ≥ level)
          if wrong then t' := t'.add (absr (v - level)) w fun _ => s!"atLeast {repr p.c} {p.off} level {level} guess {guess}: {x} {y} {w} at {u}: {fl v}"
          else t' := { t' with tried := t'.tried + 1 }
  return (t, t')

/-! ### Graphs -/

/-- A surface as a graph: where the third coordinate is off the graph by the error, the function has the sign it should have, for
the function moved by its own error either way. -/
def testGraph (k : Nat) : G (Tally × Nat × Rat) := do
  let d := 8
  let mut t : Tally := {}
  let mut made := 0
  let mut least : Rat := 1
  for _ in [0:k] do
    let n := 1 + (← nat 4)
    let a ← nat 3
    -- a slope along `a`, and everything else smaller
    let small ← nat 12
    let mut c : Array Int := #[]
    for i in [0:n + 1] do for j in [0:n + 1] do for l in [0:n + 1] do
      if i + j + l == 0 then c := c.push (← upTo 99)
      else if i + j + l == 1 then c := c.push (← upTo 98)
      else c := c.push (← upTo (98 - min 97 (small + 2 * (i + j + l))))
    let e ← nat (2 ^ (← nat 60))
    let p : Tight.Poly := ⟨⟨n, c⟩, (e : Int)⟩
    let at_ := if a == 0 then (n + 1) * (n + 1) else if a == 1 then n + 1 else 1
    let p := { p with c := p.c.set! at_ (if (← nat 2) == 0 then 2 ^ 99 else -(2 ^ 99)) }
    if let some g := graph d p a then
      made := made + 1
      least := min least (g.off / unit)
      for _ in [0:4] do
        let (u, v) := (← frac, ← frac)
        let q := evalTwo d g.q u v
        for up in [true, false] do
          let w := (if up then q + g.off else q - g.off) / unit
          if w ≤ 1 && -1 ≤ w then
            let f := if a == 0 then evalCube p w u v else if a == 1 then evalCube p u w v else evalCube p u v w
            -- above the graph the function is positive, unless the inside is above it
            let sign : Rat := if up != g.above then 1 else -1
            t := t.add (p.off - sign * f) 0 fun _ => s!"graph {repr p.c} {p.off} axis {a} at {u} {v}: {fl w} {fl f}"
  return (t, made, least)

/-! ### Where the errors are at their largest -/

def ok (t : Tally) (b : Bool) (what : Unit → String) : Tally := t.add (if b then 0 else 1) 0 what

/-- The roundings, by their definition. -/
def testRound (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let x ← coeff 100
    let n ← nat 120
    let y := 1 + size (← coeff 100)
    let p : Int := 2 ^ n
    let (a, b, c) := (under2 x n, over2 x n, over x y)
    t := ok t (decide (a * p ≤ x) && decide (x < (a + 1) * p)) fun _ => s!"under2 {x} {n}"
    t := ok t (decide (b * p ≥ x) && decide (x > (b - 1) * p)) fun _ => s!"over2 {x} {n}"
    t := ok t (decide (c * y ≥ x) && decide (x > (c - 1) * y)) fun _ => s!"over {x} {y}"
    t := ok t (scaled x == under2 x bits && shrunk x == under2 x fine && size x == (x.natAbs : Int)) fun _ => s!"scaled, shrunk, size {x}"
  return t

/-- Polynomials with whole numbers for enclosed coefficients: the numbers of the enclosures that lie furthest. -/
def testOfCube (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let n ← nat 4
    let shift ← nat 300
    let k0 : Rat := if (← nat 2) == 0 then ((2 ^ shift : Nat) : Rat) else mkRat 1 (2 ^ shift)
    let mut l : Array Iv := #[]
    for _ in [0:(n + 1) * (n + 1) * (n + 1)] do
      let a : Rat := mkRat (← upTo (← nat 60)) (1 + (← nat 1000)) * k0
      let w : Rat := mkRat (← nat (2 ^ (← nat 40))) (2 ^ (← nat 100)) * k0
      l := l.push (match ← nat 4 with | 0 => ⟨0, 0⟩ | 1 => ⟨a, a⟩ | _ => ⟨a, a + w⟩)
    let p := Tight.Poly.ofCube ⟨n, l⟩
    let top := l.foldl (fun s x => max s (max x.hi (-x.lo))) 0
    if top == 0 then continue
    let e : Int := (top.den.log2 : Int) - top.num.natAbs.log2
    let scale : Rat := (if e ≥ 0 then ((2 ^ e.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-e).toNat)) * one
    for _ in [0:3] do
      let (x, y, z) := (← frac, ← frac, ← frac)
      let mut hi : Rat := 0
      let mut lo : Rat := 0
      for i in [0:n + 1] do for j in [0:n + 1] do for m in [0:n + 1] do
        let c := l[(i * (n + 1) + j) * (n + 1) + m]!
        let u := powr x i * powr y j * powr z m
        hi := hi + (if u ≥ 0 then c.hi else c.lo) * u
        lo := lo + (if u ≥ 0 then c.lo else c.hi) * u
      let v := evalCube p x y z
      t := t.add (max (hi * scale - v) (v - lo * scale)) p.off fun _ => s!"ofCube n {n} at {x} {y} {z}: off {p.off}"
  return t

/-- A polynomial that has an error already, moved to a part of the cell. -/
def testMovedOff (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let n ← nat 4
    let p ← randPoly n (← nat 101)
    let e ← nat (2 ^ (← nat 90))
    let p : Tight.Poly := { p with off := (e : Int) }
    let a ← nat 3
    let m ← upTo (← nat 101)
    let r := one - size m
    let q := p.moved a m r
    for _ in [0:4] do
      let (x, y, z) := (← frac, ← frac, ← frac)
      let go := fun (x : Rat) => (m + r * x) / one
      let was := if a == 0 then evalCube p (go x) y z else if a == 1 then evalCube p x (go y) z else evalCube p x y (go z)
      for s in [(1 : Rat), -1] do
        t := t.add (absr (evalCube q x y z - (was + s * p.off))) q.off fun _ => s!"moved {repr p.c} off {p.off} axis {a} to {m} {r}"
  return t

/-- The share of a half-space for a linear function with an error, and for `c x + g y z`, whose share is an integral of `g`. -/
def testShareOff (k : Nat) : G (Tally × Tally) := do
  let mut t : Tally := {}
  let mut t' : Tally := {}
  for _ in [0:k] do
    let b ← nat 101
    let nz : G Int := do let x ← upTo b; return if x == 0 then 1 else x
    let (x, y, z, e) := (← nz, ← nz, ← nz, ← upTo (← nat 102))
    let off ← nat (2 ^ (← nat 100))
    let p : Tight.Poly := ⟨⟨1, #[e, z, y, 0, x, 0, 0, 0]⟩, (off : Int)⟩
    let (lo, hi) := p.share
    for s in [(1 : Rat), -1] do
      let v := exactShare (size x) (size y) (size z) (e + s * off) * one
      t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"share {x} {y} {z} {e} within {off}: {lo} {hi} {fl v}"
    -- One slope large, and terms in the other two variables that add up to less.
    let n := 1 + (← nat 6)
    let c : Int := (if (← nat 2) == 0 then 1 else -1) * 2 ^ 99
    let mut l : Array Int := Array.replicate ((n + 1) * (n + 1) * (n + 1)) 0
    let mut left : Int := 2 ^ 99
    let mut sum : Rat := 0
    let terms := 1 + (← nat 5)
    let a ← nat 3
    for _ in [0:terms] do
      let (i, j) := (← nat (n + 1), ← nat (n + 1))
      let x ← upTo (← nat 99)
      if size x < left then
        left := left - size x
        let at_ := if a == 0 then i * (n + 1) + j else if a == 1 then i * (n + 1) * (n + 1) + j else (i * (n + 1) + j) * (n + 1)
        l := l.modify at_ (· + x)
        if i % 2 == 0 && j % 2 == 0 then sum := sum + x * mkRat 4 ((i + 1) * (j + 1))
    let off : Int := (← nat (2 ^ (← nat 99)) : Nat) % left
    let at_ := if a == 0 then (n + 1) * (n + 1) else if a == 1 then n + 1 else 1
    let p : Tight.Poly := ⟨⟨n, l.set! at_ c⟩, off⟩
    let (lo, hi) := p.share
    for s in [(1 : Rat), -1] do
      let v := (4 - (sum + 4 * s * off) / (2 ^ 99 : Nat)) * one
      t' := t'.add (max (v - hi) (lo - v)) 0 fun _ => s!"share of a graph {repr p.c} within {off}: {lo} {hi} {fl v}"
  return (t, t')

/-- The share for `c x + b y^k + e`, which leaves the cell at two rational places along `y`, so that one power counts in full. -/
def testSharePower (n : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:n] do
    let k := 2 + (← nat 4)
    let place : G Rat := do return mkRat (1 + (← nat 1023)) 1024 * (if k % 2 == 1 && (← nat 2) == 0 then -1 else 1)
    let (y1, y2) := (← place, ← place)
    if y1 == y2 then continue
    -- `(b y^k + e) / c` is 1 at `y1` and -1 at `y2`
    let b := 2 / (powr y1 k - powr y2 k)
    let e := 1 - b * powr y1 k
    let c : Rat := (2 ^ 99 : Nat) / (max 1 (max (absr b) (absr e)))
    let (cx, bx, ex) := ((c.floor : Int), (b * c).floor, (e * c).floor)
    -- the three are rounded, by less than 1 each, which is an error of the polynomial
    let off : Int := 3
    let (a, swap) := (← nat 3, ← nat 2)
    let m := k + 1
    let step := fun (a : Nat) => if a == 0 then m * m else if a == 1 then m else 1
    let other := (a + 1 + swap) % 3
    let c' := (((Array.replicate (m * m * m) (0 : Int)).set! 0 ex).set! (step a) cx).set! (k * step other) bx
    let (lo, hi) := (⟨⟨k, c'⟩, off⟩ : Tight.Poly).share
    -- the length along `x` is `1 - (b y^k + e)` between the two places, and all or none beyond them
    let (s, u) := (min y1 y2, max y1 y2)
    let between := (u - s) * (1 - e) - b * (powr u (k + 1) - powr s (k + 1)) / (k + 1 : Nat)
    let at_ := fun (y : Rat) => if b * powr y k + e ≥ 1 then (0 : Rat) else 2
    let area := if k % 2 == 1 then between + at_ (-1) * (s + 1) + at_ 1 * (1 - u) else 2 * (between + at_ 0 * s + at_ 1 * (1 - u))
    let v := 2 * area * one
    t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"share with a power {k} from {y1} to {y2}: {lo} {hi} {fl v}"
  return t

/-- The integral over the square of a polynomial with an error. -/
def testIntegral (n : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:n] do
    let d := 1 + (← nat 8)
    let p ← randTwo d (← nat 54)
    let (lo, hi) := p.integral (d + 1)
    let v := exactOver d p #[-1] (-1) 1
    for s in [(1 : Rat), -1] do
      let v := v + 4 * s * p.off
      t := t.add (max (v - hi) (lo - v)) 0 fun _ => s!"integral of order {d} {repr p.c} within {p.off}: {lo} {hi} {fl v}"
  return t

/-- `atLeast` next to the places that it gives, where what it leaves out is at its largest. -/
def testAtLeast (k : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:k] do
    let n := 2 + (← nat 16)
    -- a slope of one sign, a crossing somewhere, and a guess that is off by a random amount
    let small ← nat 20
    let mut c : Array Int := #[← upTo 54, (if (← nat 2) == 0 then 1 else -1) * 2 ^ 53]
    for i in [2:n] do c := c.push (← upTo (50 - min 49 (small + i)))
    let e ← nat (2 ^ (← nat 45))
    let p : Two := ⟨c, (e : Int)⟩
    let level : Int := if (← nat 2) == 0 then unit else -unit
    let start : Rat := mkRat (level - c[0]!) c[1]!.natAbs * (if c[1]! < 0 then -1 else 1)
    let near ← upTo (← nat 50)
    let guess : Int := max (-unit) (min unit ((start * unit).floor + near))
    if let some ((x, y), w) := Line.atLeast n p level (some guess) then
      for m in [x, y] do for h in [(0 : Rat), mkRat 1 3, mkRat (-1) 3, 1, -1, 1000, -1000] do
        let u := (m + h) / unit
        if -1 ≤ u && u ≤ 1 then
          let inside := decide ((x : Rat) ≤ u * unit) && decide (u * unit ≤ (y : Rat)) && x < y
          let v := evalLine p.c u
          for f in [(1 : Rat), -1] do
            let v := v + f * p.off
            if inside != decide (v ≥ level) then
              t := t.add (absr (v - level)) w fun _ => s!"atLeast {repr p.c} {p.off} level {level} guess {guess}: {x} {y} {w} at {u}: {fl v}"
            else t := { t with tried := t.tried + 1 }
  return t

/-- Graphs of low degree, so that terms are cut off, and with errors up to the size of the slope. -/
def testGraphOff (k : Nat) : G (Tally × Nat × Rat) := do
  let mut t : Tally := {}
  let mut made := 0
  let mut least : Rat := 1000
  for _ in [0:k] do
    let d := #[1, 2, 3, 8][← nat 4]!
    let n := 1 + (← nat 3)
    let a ← nat 3
    let small ← nat 12
    let mut c : Array Int := #[]
    for i in [0:n + 1] do for j in [0:n + 1] do for l in [0:n + 1] do
      if i + j + l == 0 then c := c.push (← upTo 99)
      else if i + j + l == 1 then c := c.push (← upTo 98)
      else
        let x ← upTo (98 - min 97 (small + i + j + l))
        c := c.push (if (← nat 3) == 0 then x else 0)
    let e ← nat (2 ^ (← nat 97))
    let p : Tight.Poly := ⟨⟨n, c⟩, (e : Int)⟩
    let at_ := if a == 0 then (n + 1) * (n + 1) else if a == 1 then n + 1 else 1
    let p := { p with c := p.c.set! at_ (if (← nat 2) == 0 then 2 ^ 99 else -(2 ^ 99)) }
    if let some g := graph d p a then
      made := made + 1
      least := min least (g.off / unit)
      for i in [0:5] do
        let (u0, v0) := (← frac, ← frac)
        let (u, v) := if i == 0 then ((1 : Rat), (1 : Rat)) else (u0, v0)
        let q := evalTwo d g.q u v / unit
        for up in [true, false] do
          let w := if up then q + g.off / unit else q - g.off / unit
          let more := absr (← frac)
          -- a place further off on the same side, if the cell has one there
          let further := if up then (if w > 1 then 2 else max w (-1) + (1 - max w (-1)) * more) else if w < -1 then 2 else min w 1 - (1 + min w 1) * more
          for w in [w, further] do
            if w ≤ 1 && -1 ≤ w then
              let f := if a == 0 then evalCube p w u v else if a == 1 then evalCube p u w v else evalCube p u v w
              let sign : Rat := if up != g.above then 1 else -1
              t := t.add (p.off - sign * f) 0 fun _ => s!"graph of order {d} {repr p.c} {p.off} axis {a} at {u} {v}: {fl w} {fl f}"
  return (t, made, least)

/-! ### Cells with planes only: the exact volume of the recipe, for planes moved as far as their errors let them -/

abbrev Lin := Rat × Rat × Rat   -- a u + b v + c
def Lin.at_ (l : Lin) (p : Rat × Rat) : Rat := l.1 * p.1 + l.2.1 * p.2 + l.2.2
def Lin.sub (l m : Lin) : Lin := (l.1 - m.1, l.2.1 - m.2.1, l.2.2 - m.2.2)

/-- The two parts of a convex polygon on the sides of a line. -/
def split (l : Lin) (p : List (Rat × Rat)) : List (List (Rat × Rat)) := Id.run do
  let v := p.map fun x => (x, l.at_ x)
  if v.all (·.2 ≥ 0) || v.all (·.2 ≤ 0) then return [p]
  let mut up : List (Rat × Rat) := []
  let mut down : List (Rat × Rat) := []
  for ((x, a), (y, b)) in v.zip (v.drop 1 ++ v.take 1) do
    if a ≥ 0 then up := x :: up
    if a ≤ 0 then down := x :: down
    if (a > 0 && b < 0) || (a < 0 && b > 0) then
      let s := a / (a - b)
      let m := (x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2))
      up := m :: up; down := m :: down
  return [up, down]

def integral (l : Lin) (p : List (Rat × Rat)) : Rat := Id.run do
  let o :: rest := p | return 0
  let mut s : Rat := 0
  for (x, y) in rest.zip (rest.drop 1) do
    let area := absr ((x.1 - o.1) * (y.2 - o.2) - (x.2 - o.2) * (y.1 - o.1)) / 2
    s := s + area * (l.at_ o + l.at_ x + l.at_ y) / 3
  return s

/-- The exact volume of the part of the cube from -1 to 1 in the recipe, where the `i`th surface is `a x + b y + c z + e ≤ 0`. -/
def exactCell (tree : Tree) (planes : Array (Rat × Rat × Rat × Rat)) : Rat := Id.run do
  let heights : Array (Option Lin) := planes.map fun (a, b, c, e) => if c == 0 then none else some (-a / c, -b / c, -e / c)
  let up : List Lin := heights.toList.filterMap id
  let mut lines : List Lin := up.flatMap fun h => [h.sub (0, 0, 1), h.sub (0, 0, -1)]
  lines := lines ++ (up.zipIdx.flatMap fun (h, i) => (up.drop (i + 1)).map h.sub)
  for (a, b, c, e) in planes do if c == 0 then lines := (a, b, e) :: lines
  let mut parts : List (List (Rat × Rat)) := [[(-1, -1), (1, -1), (1, 1), (-1, 1)]]
  for l in lines do if l.1 != 0 || l.2.1 != 0 then parts := parts.flatMap (split l)
  let mut s : Rat := 0
  for p in parts do
    let n : Rat := (p.length : Nat)
    let m : Rat × Rat := (p.foldl (fun s x => s + x.1) 0 / n, p.foldl (fun s x => s + x.2) 0 / n)
    let ends : List Lin := ((0, 0, -1) :: (0, 0, 1) :: up.filter fun (h : Lin) => decide (-1 < h.at_ m) && decide (h.at_ m < 1)).mergeSort fun (h k : Lin) => decide (h.at_ m ≤ k.at_ m)
    for ((h, k) : Lin × Lin) in ends.zip (ends.drop 1) do
      let z := (h.at_ m + k.at_ m) / 2
      let inside := fun (i : Nat) => let (a, b, c, e) := planes[i]!; decide (a * m.1 + b * m.2 + c * z + e ≤ 0)
      if tree.eval inside then s := s + integral (Lin.sub k h) p
  return s

partial def randTree (n : Nat) : G Tree := do
  -- every surface once, in a random order of operations
  let rec go (l : List Nat) : G Tree := do
    match l with
    | [] => return .all true
    | [i] => return .lit i ((← nat 2) == 0)
    | l =>
      let k := 1 + (← nat (l.length - 1))
      let (a, b) := (← go (l.take k), ← go (l.drop k))
      return match ← nat 3 with | 0 => .both a b | 1 => .either a b | _ => .but a b
  go (List.range n)

/-- `work` cells of a recipe of planes: the bounds that they add up to against the exact volume. -/
def testCells (k work : Nat) (upright : Bool) : G (Tally × Rat) := do
  let mut t : Tally := {}
  let mut widest : Rat := 0
  for _ in [0:k] do
    let n := 1 + (← nat 4)
    let tree ← randTree n
    let mut planes : Array (Int × Int × Int × Int × Int) := #[]
    for _ in [0:n] do
      let few : Nat → G Int := fun b => do return (← upTo b) * 2 ^ (99 - b)
      let e ← few 9
      let off : Int := (1 + (← nat 1000) : Nat) * 2 ^ (← nat 88)
      let off := if (← nat 3) == 0 then 0 else off
      -- upright: perpendicular to an axis, or steep along one of them, as where graphs are used
      let kind ← nat 3
      let (x, y, z) ← (do
        if upright && kind == 0 then
          let s : Int := (if (← nat 2) == 0 then 1 else -1) * ((700 + (← nat 300) : Nat) : Int) * 2 ^ 89
          match ← nat 3 with | 0 => return (s, 0, 0) | 1 => return (0, s, 0) | _ => return (0, 0, s)
        else if upright || kind == 1 then return ((← few 7) / 4, (← few 7) / 4, (if (← nat 2) == 0 then (1 : Int) else -1) * 2 ^ 99)
        else return (← few 9, ← few 9, ← few 9) : G (Int × Int × Int))
      planes := planes.push (x, y, z, e, off)
    let sheets : Array (Option Sheet) := planes.map fun (x, y, z, e, off) => some ⟨.plain, [⟨⟨1, #[e, z, y, 0, x, 0, 0, 0]⟩, off⟩]⟩
    let mut q := (settle atOnce 1 0 tree sheets).foldl Queue.put {}
    for _ in [1:work] do
      if let some (c, rest) := q.pop q.top then q := c.next.foldl Queue.put rest
    widest := max widest ((q.hi - q.lo : Int) : Rat)
    for s in [0:4] do
      let mut moved : Array (Rat × Rat × Rat × Rat) := #[]
      for (x, y, z, e, off) in planes do
        let coin ← nat 2
        let f : Int := if s == 0 then 1 else if s == 1 then -1 else if coin == 0 then 1 else -1
        let scale : Rat := mkRat 1 (2 ^ 99)
        moved := moved.push (x * scale, y * scale, z * scale, (e + f * off : Int) * scale)
      let v := exactCell tree moved * one
      t := t.add (max (v - q.hi) (q.lo - v)) 0 fun _ => s!"cells {work}: {planes} errors {s}: {fl (q.lo / one)} {fl (q.hi / one)} exact {fl (v / one)}"
  return (t, widest / one)


/-- The checks of the single steps, each with its name. There are `n` or a few times `n` random ones of each. -/
def steps (n : Nat) : List (String × G (List Tally)) :=
  ([2, 5, order, 20].map fun d => (s!"products of order {d}", do return [← testMul d n])) ++
  ([5, 2 * order + 1, 33].map fun l => (s!"products of {l} coefficients", do return [← testLine l n])) ++
  [("the roundings", do return [← testRound (10 * n)]),
   ("whole numbers for enclosures", do return [← testOfCube (3 * n)]),
   ("a polynomial over a part of the cell", do return [← testMoved n, ← testMovedOff n]),
   ("a polynomial's range", do return [← testRange n]),
   ("the share of a half-space", do let (t, t') ← testShareOff (10 * n); return [← testShare (10 * n), t, t', ← testSharePower (10 * n)]),
   ("the integral of a polynomial", do return [← testIntegral (3 * n)]),
   ("the integral of a positive part", do return [(← testPositive n false).1, (← testPositive n true).1, ← testPositiveLinear n]),
   ("an integral up to a curve", do let (t, t') ← testBetween n; return [t, t', ← testAtLeast (10 * n)]),
   ("a surface as a graph", do return [(← testGraph n).1, (← testGraphOff (3 * n)).1]),
   ("cells of planes", do
      let mut l := []
      for (work, up) in [(1, true), (1, false), (8, true), (8, false), (60, true), (60, false)] do l := (← testCells n work up).1 :: l
      return l)]

/-! ### What is printed, and when the search stops -/

/-- The two numbers that a text like `12.5664 ± 0.0005` stands for. -/
def read (s : String) : Option (Rat × Rat) := match s.splitOn " ± " with
  | [a, b] => do return (← number a, ← number b)
  | _ => none
where number (s : String) : Option Rat := do
  let neg := s.startsWith "-"
  match ((if neg then s.drop 1 else s.drop 0).toString).splitOn "." with
  | [a] => do let x : Rat := (← a.toNat? : Nat); return if neg then -x else x
  | [a, b] => do let x := mkRat (← (a ++ b).toNat?) (10 ^ b.length); return if neg then -x else x
  | _ => none

/-- Bounds of random sizes and widths, as they are printed: the text holds both ends, and goes no further beyond them than it must
for its last place. -/
def testTold (n : Nat) : G Tally := do
  let mut t : Tally := {}
  for _ in [0:n] do
    let lo := mkRat (← upTo (← nat 100)) (1 + (← nat (2 ^ (← nat 50))))
    let wide := mkRat (← nat (2 ^ (← nat 50))) (1 + (← nat (2 ^ (← nat 50))))
    let a : Answer := ⟨lo, lo + wide, true, 0⟩
    let some (m, e) := read a.told | t := t.add 1 0 fun _ => s!"{a.told} is not read"
    let least := max (wide / 2) (max (lo + wide) (-lo) / 10 ^ 12)
    t := t.add (max (m - e - a.lo) (a.hi - (m + e))) 0 fun _ => s!"{a.told} for {fl a.lo} to {fl a.hi}"
    t := t.add e (5 / 2 * least) fun _ => s!"{a.told} is wider than {fl a.lo} to {fl a.hi}"
  return t

/-- A ball in a block, whose surfaces are not all of revolution about one line, so that cells of space are looked at. -/
def boxedBall : Solid := Solid.ball (vec 0 0 0) 1 ∩ Solid.block (vec (-2) (-2) (-2)) (vec 2 2 2)

/-- Checks of the search as a whole. -/
def bench (name : String) : Res Solid := match (BrepBench.all : List BrepBench.Case).find? (·.name == name) with
  | some c => c.solid ()
  | none => refuse .undecided "there is no such part"
def searchChecks : List (String × (Unit → Bool)) := [
  ("the first bounds are there after a few steps", fun _ =>
    [("offset/grooved-drum-grown", 6000), ("offset/filleted-cone-boss-grown-by-its-fillet", 6000), ("shell/rounded-puck-hollowed-past-its-rounds", 3000),
      ("thicken/cup-past-its-bend", 1500)].all fun (name, n) => match (bench name).bind (Search.start ·) with
        | .ok t => match (t.advance n).result with | .ok a => a.lo ≤ a.hi | _ => false
        | _ => false),
  ("five or more surfaces through a cell are told apart", fun _ =>
    ["chamfer/sector-rim-distance-angle", "offset/ball-tipped-cone-shrunk-past-its-tip"].all fun name =>
      match (bench name).bind (·.volumeWithin) with | .ok a => a.reached && a.lo > 0 | _ => false),
  ("bounds are as far apart as asked, or say that they are not", fun _ =>
    match boxedBall.volumeWithin { width := 1 / 100, share := 0 }, boxedBall.volumeWithin { width := 1 / 10000, share := 0, cells := 100 } with
    | .ok a, .ok b => a.reached && a.hi - a.lo ≤ 1 / 100 && !b.reached && b.hi - b.lo > 1 / 10000 && b.lo < b.hi
    | _, _ => false),
  ("a search stopped from outside has the bounds of so many steps", fun _ =>
    let stop : StateM Nat Bool := modifyGet fun n => (n == 0, n - 1)
    match ((boxedBall.volumeWithinUntil stop).run 60).1, Search.start boxedBall with
    | .ok a, .ok t => (match (t.advance 60).result with | .ok b => a == b | _ => false) && a.lo ≤ 5 && 4 ≤ a.hi && !a.reached
    | _, _ => false),
  ("a search stopped before the solid is shown to lie in its box has no bounds", fun _ =>
    match (boxedBall.volumeWithinUntil (m := Id) true) with | .error r => r.kind == .undecided | _ => false),
  ("a search with little room ends", fun _ => match boxedBall.volumeWithin { numbers := 500, share := 0 } with
    | .ok a => !a.reached && a.lo ≤ 5 && 4 ≤ a.hi | _ => false),
  ("a refused part has none, but its own reason", fun _ => match (Solid.refused { why := "so" } ∪ ball 0 1).volumeWithin with
    | .error r => r.why == "so" | _ => false),
  ("a solid is held by a box, and by no smaller one", fun _ => let s := (ball 0 1)
    s.heldBy 1000 ⟨(-1, -1, -1), (1, 1, 1)⟩ && !s.heldBy 1000 ⟨(-1, -1, -1), (1, 1, 1 / 2)⟩),
  ("a part without a box is held where the sides around it hold it", fun _ =>
    let s := Solid.prim [(.cyl (vec 0 0 0) (vec 0 0 1) 1, false)] none ∩ Solid.prim [(.plane (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 0, false)] none
    s.heldBy 1000 ⟨(-1, -1, 0), (1, 1, 1)⟩)]
where ball (_ : Nat) (r : Surd) : Solid := Solid.ball (vec 0 0 0) r

/-- Runs all of it, on `threads` threads, and gives how many checks failed. -/
def run (say : String → IO Unit) (threads : Nat) : IO Nat := do
  let mut jobs : Array (String × (Unit → Option String)) := #[]
  for (name, s) in outsides do
    jobs := jobs.push (s!"{name}, which has no volume", fun _ => match s.volumeWithin with
      | .error r => if r.kind == .undecided then none else some s!"another reason: {r}"
      | .ok a => some s!"bounds {a.told}")
  for (name, s, v, digits) in solids do jobs := jobs.push (s!"the volume of {name}", fun _ => solidWrong s v digits)
  for (name, s, v, digits, cells) in slow do
    jobs := jobs.push (s!"the volume of {name}", fun _ => solidWrong s v digits { cells })
  for ((name, checks), i) in (steps 60).zipIdx do
    jobs := jobs.push (name, fun _ => (((checks.run (i + 1).toUInt64).1).find? (·.bad > 0)).map (·.first))
  jobs := jobs.push ("bounds as they are printed", fun _ => let t := ((testTold 2000).run 1).1; if t.bad > 0 then some t.first else none)
  for (name, ok) in searchChecks do jobs := jobs.push (name, fun _ => if ok () then none else some "it is not so")
  let steps := jobs.size
  -- A few cells are enough here: whether the bounds hold does not depend on how close they are.
  for c in (BrepBench.all : List BrepBench.Case) do
    jobs := jobs.push (s!"the volume of {c.name}", fun _ => match c.solid () with
      | .error why => some s!"{why}"
      | .ok s => match s.volumeWithin { cells := 200 } with
        | .error r => if r.kind == .undecided then none else some s!"{r}"
        | .ok a => let e := (c.volume ()).enclose; if a.lo ≤ e.hi && e.lo ≤ a.hi then none else some s!"{a.told} does not hold {c.volume ()}")
  let next ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let workers ← (List.range (max 1 threads)).mapM fun _ => IO.asTask (prio := .dedicated) do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (name, wrong) := jobs[i]? | break
      if let some why := wrong () then bad.modify (· + 1); say s!"FAILED {name}: {why}"
  for w in workers do if let .error e := w.get then bad.modify (· + 1); say s!"FAILED {e}"
  say s!"{steps} checks of tight bounds on volumes, and {jobs.size - steps} cases"
  bad.get

end TightTests
