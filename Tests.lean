import BrepBench
import BrepBench.angles
import LeanKernel.Alg
import LeanKernel.Checked
import Tests.Account
import Tests.CrossHole
import Tests.StepVolume
import Tests.Copies
import Tests.Kernel
import Tests.Names
import Tests.Features
import Tests.Fewer
import Tests.Cutting
import Tests.Holes
import Tests.Marks
import Tests.Datum
import Tests.Moving
import Tests.Overlaps
import Tests.Loft
import Tests.LoftKinds
import Tests.LoftBuilt
import Tests.Tight
import Tests.Turned
import Tests.Crossed
import Tests.Dressed
import Tests.Refusals
import Tests.Resized
import Tests.Setback
import Tests.Gear
import Tests.GearRoll
import Tests.GearSpec
import Tests.Edited

/-!
# Tests

In this file we collect leancad's own tests. The command `tests DIR` runs them all and writes the STEP files they
produce into the directory `DIR`, for `.github/step.py` to read. Each volume must be exactly its closed form; only
points that the kernel finds, draws or writes in floating point are checked to within a bound.
-/

open LeanKernel Solid
open EditedTests (described)

/-! ### Touching parts, united both with and without merging -/

def at_ (x y z : Int) : P3 := vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
def b (x y z x' y' z' : Int) : Solid := block (at_ x y z) (at_ x' y' z')
def c (x y z x' y' z' r : Int) : Solid := Solid.cylinder (at_ x y z) (at_ x' y' z') (Surd.ofRat r)

structure Contact where
  name : String
  parts : List Solid
  volume : String
  /-- The number of bodies when touching ones are merged, and when they are not. -/
  merged : Nat
  kept : Nat

def contacts : List Contact := [
  ⟨"volume", [b 0 0 0 2 2 2, b 1 1 1 3 3 3], "15", 1, 1⟩,
  ⟨"face", [b 0 0 0 1 1 1, b 1 0 0 2 1 1], "2", 1, 2⟩,
  ⟨"part of a face", [b 0 0 0 2 2 2, b 2 1 1 4 3 3], "16", 1, 2⟩,
  ⟨"edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1], "2", 2, 2⟩,
  ⟨"part of an edge", [b 0 0 0 1 1 2, b 1 1 1 2 2 3], "4", 2, 2⟩,
  ⟨"point", [b 0 0 0 1 1 1, b 1 1 1 2 2 2], "2", 2, 2⟩,
  ⟨"apart", [b 0 0 0 1 1 1, b 3 0 0 4 1 1], "2", 2, 2⟩,
  ⟨"one within the other", [b 0 0 0 3 3 3, b 1 1 1 2 2 2], "27", 1, 1⟩,
  ⟨"the same twice", [b 0 0 0 1 1 1, b 0 0 0 1 1 1], "1", 1, 1⟩,
  ⟨"a ring of four by faces and volume", [b 0 0 0 3 1 1, b 2 0 0 3 3 1, b 0 2 0 2 3 1, b 0 1 0 1 2 1], "8", 1, 3⟩,
  ⟨"itself along an edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 0 0 (-1) 2 2 0], "6", 1, 3⟩,
  ⟨"four of eight cubes", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 1 0 1 2 1 2, b 0 1 1 1 2 2], "4", 4, 4⟩,
  ⟨"three wedges about an edge", [extrude [(0, 0), (2, 0), (2, 1)] 0 1, extrude [(0, 0), (0, 2), (-1, 2)] 0 1,
    extrude [(0, 0), (-2, -1), (-1, -2)] 0 1], "7/2", 3, 3⟩,
  ⟨"a wedge on its edge on a plate", [b (-2) (-1) 0 2 0 1, extrude [(0, 0), (1, 1), (-1, 1)] 0 1], "5", 2, 2⟩,
  ⟨"a plug in its hole", [b (-2) (-2) 0 2 2 1 \ c 0 0 (-1) 0 0 2 1, c 0 0 0 0 0 1 1], "16", 1, 2⟩,
  ⟨"a ball in its socket", [b (-2) (-2) (-2) 2 2 0 \ ball (at_ 0 0 0) 1, ball (at_ 0 0 0) 1], "32 + 2/3·π", 1, 2⟩,
  ⟨"balls at a point", [ball (at_ 0 0 0) 1, ball (at_ 2 0 0) 1], "8/3·π", 2, 2⟩,
  ⟨"a post on a plate", [b (-2) (-2) 0 2 2 1, c 0 0 1 0 0 3 1], "16 + 2·π", 1, 2⟩,
  ⟨"a cylinder lying on a plate", [b (-2) (-2) 0 2 2 1, c 0 (-1) 2 0 1 2 1], "16 + 2·π", 2, 2⟩,
  ⟨"a bore that just touches a side", [b (-2) (-2) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "12 - π", 1, 1⟩,
  ⟨"a bore that cuts a bar in two", [b (-2) (-1) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "8 - π", 2, 2⟩,
  ⟨"a pocket that touches a wall from within", [b (-1) (-3) (-3) 2 3 3 \ c 0 (-1) 0 0 1 0 2], "108 - 2·√3 - 16/3·π", 1, 1⟩,
  ⟨"a groove whose edge just comes to a wall", [b 0 (-2) (-2) 2 2 2 \ extrude [(0, 0), (1, -1), (1, 1)] (-1) 1], "30", 1, 1⟩]

/-- The number of solid bodies in a STEP file written by the kernel. -/
private def solidCount (text : String) : Nat :=
  (text.splitOn "=MANIFOLD_SOLID_BREP(").length + (text.splitOn "=BREP_WITH_VOIDS(").length - 2

/-- A description of what is wrong with the contact case `t`, if anything. -/
def Contact.wrong (t : Contact) (dir : String) (merge : Bool) : IO (Option String) := do
  let made : Res (String × String) := do
    let bodies ← unite t.parts merge
    return (toString (Val.sum ((← bodies.mapM report).map (·.volume))), ← steps bodies t.name)
  match made with
  | .error why => return some s!"refused: {why}"
  | .ok (volume, text) =>
    IO.FS.writeFile s!"{dir}/{t.name.replace " " "-"}-{if merge then "merged" else "kept"}.step" text
    let solids := solidCount text
    let want := if merge then t.merged else t.kept
    return if volume != t.volume then some s!"volume {volume}, not {t.volume}"
      else if solids != want then some s!"{solids} bodies, not {want}" else none

/-! ### Volume identities on random pairs: `V(A) + V(B) = V(A ∪ B) + V(A ∩ B)`, `V(A) = V(A \ B) + V(A ∩ B)` -/

/-- A random number below `n`, together with the next state. We use xorshift, so the pairs are the same on every run. -/
def draw (n : Nat) : StateM UInt64 Nat := modifyGet fun (s : UInt64) =>
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); let s := s ^^^ (s <<< 17)
  ((s >>> 11).toNat % n, s)

/-- A block, a cylinder or cone along an axis, or a ball or torus about one, with small integer dimensions so that they
often only touch. -/
def shape : StateM UInt64 (String × Solid) := do
  let place := return ((← draw 5 : Int) - 2)
  let size := return ((← draw 5 : Int) + 1)
  let (x, y, z) := (← place, ← place, ← place)
  let r := (← draw 3 : Int) + 1
  match ← draw 5 with
  | 0 => let (u, v, w) := (← size, ← size, ← size); return (s!"block {(x, y, z)} + {(u, v, w)}", b x y z (x + u) (y + v) (z + w))
  | 1 =>
    let h ← size
    let (u, v, w) : Int × Int × Int := match ← draw 3 with | 0 => (h, 0, 0) | 1 => (0, h, 0) | _ => (0, 0, h)
    return (s!"cylinder {(x, y, z)} + {(u, v, w)} r {r}", c x y z (x + u) (y + v) (z + w) r)
  | 2 => return (s!"ball {(x, y, z)} r {r}", ball (at_ x y z) (Surd.ofRat r))
  | k =>
    let h ← size
    let (way, a) := match ← draw 3 with | 0 => ("x", at_ 1 0 0) | 1 => ("y", at_ 0 1 0) | _ => ("z", at_ 0 0 1)
    if k = 3 then
      let s ← draw 4
      return (s!"cone {(x, y, z)} + {h} along {way}, r {r} to {s}", frustum (at_ x y z) (at_ x y z + a.smul (Surd.ofRat h)) (Surd.ofRat r) (Surd.ofRat s))
    else return (s!"ring {(x, y, z)} about {way}, {h} and {r}", ring (at_ x y z) a (Surd.ofRat h) (Surd.ofRat r))

/-! ### Polynomial roots, each determined exactly: how many, where, and the signs there -/

def ints (l : List Int) : Poly := Poly.trim (l.map fun (k : Int) => Surd.ofRat k)
def decimals (l : Option (List Alg)) : Option (List String) := l.map fun l => l.map fun x => ((x.within 40).decimal? 10).getD "not told"
def halfTurns (l : Option (List (Bool × Alg))) : Option (List (Bool × String)) :=
  l.map fun l => l.map fun (far, x) => (far, ((x.within 40).decimal? 10).getD "not told")
def nthRoot (p : Poly) (i : Nat) : Alg := (p.roots.getD [])[i]!
/-- The torus swept about `z` by a disc of radius 1 at distance 2 from the centre. -/
def donut : Surf := .torus (at_ 0 0 0) (at_ 0 0 1) 2 1

def rootChecks : List (String × Bool) :=
  let root2 : Surd := Surd.sqrtRat 2
  -- This is `x² - 2√2 x + 1`, whose roots are `√2 - 1` and `√2 + 1`.
  let surds : Poly := ⟨[1, -(root2 + root2), 1]⟩
  let touch := donut.onLine (at_ 3 0 0) (at_ 0 1 0)
  [("x⁴ - x - 1 has two", decimals (ints [-1, -1, 0, 0, 1]).roots == some ["-0.7244919590", "1.2207440846"]),
   ("a root twice is one root", decimals (ints [2, -3, 0, 1]).roots == some ["-2.0000000000", "1.0000000000"]),
   ("eight in a row",
     decimals (ints [40320, -109584, 118124, -67284, 22449, -4536, 546, -36, 1]).roots
       == some ((List.range 8).map fun k => s!"{k + 1}.0000000000")),
   ("none where there is none", decimals (ints [1, 0, 1]).roots == some []),
   ("nothing has no roots to list", (ints []).roots.isNone),
   ("√2 is one number by two polynomials", (nthRoot (ints [-2, 0, 1]) 1).cmp (nthRoot (ints [-4, 0, 0, 0, 1]) 1) == 0),
   ("and above the cube root of 2",
     (nthRoot (ints [-2, 0, 1]) 1).cmp (nthRoot (ints [-2, 0, 0, 1]) 0) == 1
       && (nthRoot (ints [-2, 0, 0, 1]) 0).cmp (nthRoot (ints [-2, 0, 1]) 1) == -1),
   ("the sign of x³ - 2 at √2 and at -√2",
     (nthRoot (ints [-2, 0, 1]) 1).sign (ints [-2, 0, 0, 1]) == 1 && (nthRoot (ints [-2, 0, 1]) 0).sign (ints [-2, 0, 0, 1]) == -1),
   ("numbers with roots in them: √2 - 1 is a root", (nthRoot surds 0).sign ⟨[1 - root2, 1]⟩ == 0),
   ("and √2 + 1 is between 12/5 and 5/2", (nthRoot surds 1).cmpRat (12 / 5) == 1 && (nthRoot surds 1).cmpRat (5 / 2) == -1),
   ("a line through a torus' middle",
     decimals (donut.meetsLine (at_ 0 0 0) (at_ 1 0 0)) == some ["-3.0000000000", "-1.0000000000", "1.0000000000", "3.0000000000"]),
   ("a line askew through a torus",
     decimals (donut.meetsLine (vec (1 / 2) (-4) (1 / 3)) (vec (1 / 5) 1 (-(1 / 10)))) == some ["1.1140788286", "6.3619924879"]),
   ("a line that touches a torus: once, at 0, and not through it",
     match touch.roots with
     | some [x] => x.cmpRat 0 == 0 && x.sign touch.deriv == 0
     | _ => false),
   ("a line that passes a torus by", decimals (donut.meetsLine (at_ 0 0 2) (at_ 1 0 0)) == some []),
   ("a line from √2: the third place is 1 - √2",
     match donut.meetsLine (vec root2 0 0) (at_ 1 0 0) with
     | some [_, _, x, _] => x.sign ⟨[root2 - 1, 1]⟩ == 0 && x.cmpRat 0 == -1
     | _ => false),
   ("a circle aslant through a torus, by the tangents of its half angles",
     halfTurns (donut.meetsRound (at_ 1 0 0) (at_ 2 0 1) (at_ 0 2 0))
       == some [(false, "-0.4589911489"), (false, "0.4589911489"), (true, "-0.3525872612"), (true, "0.3525872612")]),
   ("an ellipse through a torus",
     halfTurns (donut.meetsRound (at_ 0 0 0) (vec 4 0 (1 / 2)) (at_ 0 1 1))
       == some [(false, "-0.7597800023"), (false, "-0.4088334862"), (true, "-0.7597800023"), (true, "-0.4088334862")]),
   ("a circle that touches a torus: once, where it starts",
     match donut.meetsRound (at_ 3 1 0) (at_ 0 (-1) 0) (at_ 0 0 1) with
     | some [(false, x)] => x.cmpRat 0 == 0
     | _ => false),
   ("a circle clear of a torus", halfTurns (donut.meetsRound (at_ 0 0 5) (at_ 1 0 0) (at_ 0 1 0)) == some []),
   ("a circle of a torus lies in it", (donut.meetsRound (at_ 0 0 0) (at_ 3 0 0) (at_ 0 3 0)).isNone),
   ("a line in a plane meets it nowhere in particular", ((Surf.plane (at_ 0 0 1) 0).meetsLine (at_ 0 0 0) (at_ 1 0 0)).isNone)]

/-! ### Sums and products of roots -/

/-- `isolated z` is `true` when `z` is a single number, or when its polynomial has each root once and the one root
between its bounds, neither of which is a root. -/
def isolated (z : Alg) : Bool :=
  z.lo == z.hi || ((Poly.chain z.p (Poly.deriv z.p)).getLast?.map (·.degree) == some 0 &&
    (z.p.eval (Surd.ofRat z.lo)).sign != 0 && (z.p.eval (Surd.ofRat z.hi)).sign != 0 &&
    Poly.lost (Poly.chain z.p (Poly.deriv z.p)) z.lo z.hi == 1)

def sumChecks : List (String × Bool) :=
  let root2 := nthRoot (ints [-2, 0, 1]) 1
  let root3 := nthRoot (ints [-3, 0, 1]) 1
  let root2' := nthRoot (ints [-2, 0, 0, 1]) 0
  let single (z : Option Alg) (q : Rat) : Bool := z.any fun z => z.lo == q && z.hi == q
  let between (z : Option Alg) (lo hi : Rat) : Bool :=
    z.any fun z => isolated z && z.cmpRat lo == 1 && z.cmpRat hi == -1
  -- The first point where a line meets the torus, at 1.1140788285…
  let first := ((donut.meetsLine (vec (1 / 2) (-4) (1 / 3)) (vec (1 / 5) 1 (-(1 / 10)))).getD [])[0]!
  -- √2 as a root of (x² + 1)² (x² - 2), and √3 of (x² + 1)² (x² - 3): each has a double complex root.
  let twice2 : Alg := ⟨ints [-2, 0, -3, 0, 0, 0, 1], 1, 2⟩
  let twice3 : Alg := ⟨ints [-3, 0, -5, 0, -1, 0, 1], 1, 2⟩
  -- √2 as a root of (x² - 2)(x - 1), and √(13/4) of (4x² - 13)(x - 2). Their sum is 3.2169…, and 1 + 2 = 3 is a root of
  -- the polynomial of the sum at the lower end of the sum of their intervals.
  let near2 : Alg := ⟨ints [2, -2, -1, 1], 5 / 4, 3 / 2⟩
  let near13 : Alg := ⟨ints [26, -13, -8, 4], 7 / 4, 15 / 8⟩
  [("√2 + √3 is the root of x⁴ - 10x² + 1 between 3 and 4",
     between (root2.add root3) 3 4 && (root2.add root3).any (·.sign (ints [1, 0, -10, 0, 1]) == 0)),
   ("√2 √2 is the single number 2", single (root2.mul root2) 2),
   ("√2 + (-√2) is the single number 0", single (root2.add root2.neg) 0),
   ("-√2 is the root of x² - 2 below 0", root2.neg.cmpRat 0 == -1 && root2.neg.sign (ints [-2, 0, 1]) == 0),
   ("the negative of the cube root of 2 is the root of x³ + 2",
     root2'.neg.cmpRat (-(5 / 4)) == -1 && root2'.neg.cmpRat (-(63 / 50)) == 1 && root2'.neg.sign (ints [2, 0, 0, 1]) == 0),
   ("1/√2 √2 is the single number 1", single (root2.inv.bind (·.mul root2)) 1),
   ("1/√2 is the root of 2x² - 1 above 0",
     between root2.inv (7 / 10) (5 / 7) && root2.inv.any (·.sign (ints [-1, 0, 2]) == 0)),
   ("0 has no reciprocal, as a number or as a root of x² - 3x",
     (Alg.ofRat 0).inv.isNone && (Alg.mk (ints [0, -3, 1]) (-1 / 3) 1).inv.isNone),
   ("√2 + 1/2 and √2 · 0", between (root2.add (Alg.ofRat (1 / 2))) (19 / 10) 2 && single (root2.mul (Alg.ofRat 0)) 0),
   ("the negative root of x² - x - 1 times √2, between -0.875 and -0.874",
     between ((nthRoot (ints [-1, -1, 1]) 0).mul root2) (-(7 / 8)) (-(874 / 1000))),
   ("a torus's point plus √3, 2.84612963615…",
     between (first.addSurd (Surd.sqrtRat 3)) (mkRat 28461296361 (10 ^ 10)) (mkRat 28461296362 (10 ^ 10))),
   ("and times √3, 1.92964113474…",
     between (first.mulSurd (Surd.sqrtRat 3)) (mkRat 19296411347 (10 ^ 10)) (mkRat 19296411348 (10 ^ 10))),
   ("√2 + √3 from polynomials with double complex roots has a polynomial with each root once",
     between (twice2.add twice3) 3 4 && (twice2.add twice3).any (·.sign (ints [1, 0, -10, 0, 1]) == 0)),
   ("√2 + √(13/4), with a root of its polynomial where the first interval begins",
     between (near2.add near13) (16 / 5) (13 / 4) && (near2.add near13).any (·.sign (ints [25, 0, -168, 0, 16]) == 0))]

/-! ### Enclosures and what they determine -/

def ivChecks : List (String × Bool) :=
  let third := Iv.ofRat (1 / 3)
  [("a decimal of an enclosure that tells its places", (Iv.mk (1 / 3) (1 / 3)).decimal? 3 == some "0.333"),
   ("no decimal of one too wide for them", ((Iv.mk 0 1).decimal? 3).isNone && ((Iv.mk 0 (mkRat 2 1000)).decimal? 3).isNone),
   ("a product by `*` is not rounded", (third * third).lo == 1 / 9 && (third * third).hi == 1 / 9),
   ("and by `mul` is, outward", (Iv.mul third third 4).lo == 1 / 16 && (Iv.mul third third 4).hi == 1 / 8),
   ("no root of what is all below zero", (Iv.sqrt? ⟨-5, -5⟩).isNone),
   ("the root of what only dips below zero starts at zero", (Iv.sqrt? ⟨-1, 4⟩).map (·.lo) == some 0),
   ("π is where it is, to 26 places",
     Iv.pi.lo > mkRat 31415926535897932384626433 (10 ^ 25) && Iv.pi.hi < mkRat 31415926535897932384626434 (10 ^ 25)
       && Iv.pi.hi - Iv.pi.lo < mkRat 1 (10 ^ 26)),
   ("and to 80 by more bits, the last rounded up", ((Iv.piTo 300).decimal? 80) ==
     some "3.14159265358979323846264338327950288419716939937510582097494459230781640628620900"),
   ("the arc tangent of 1 is a quarter of π", (Iv.atan 1).lo * 4 < Iv.pi.hi && Iv.pi.lo < (Iv.atan 1).hi * 4)]

/-! ### Integrals with a narrow peak, and numbers that are not well formed -/

/-- `nearly e` is the integral of `1 / (cos θ + k)` over half a turn, for `k = 1 + 2 ^ (-e)`. It is `π / √(k² - 1)`, which
lies between `2.2 · 2 ^ (e / 2)` and `2.23 · 2 ^ (e / 2)` for an even `e` from 10 up. -/
def nearly (e : Nat) : Swing := ⟨.over (Surd.ofRat (1 + mkRat 1 (2 ^ e))), 0, 0, 1, -1, 1⟩

/-- The ball of radius 1 about a point, within the cylinder of radius 2 about the z axis, or within a block that the
cylinder is bored through. -/
def besideWall (bored : Bool) (c : P3) : Solid :=
  let rod := cylinder (vec 0 0 (-5)) (vec 0 0 5) 2
  (if bored then block (vec (-5) (-5) (-5)) (vec 5 5 5) \ rod else rod) ∩ ball c 1

/-- Whether the report of `besideWall bored c` has `volume` and `area` to within `10⁻⁶`, or, where `refusing` holds, is
refused as `undecided`. -/
def besideIs (bored : Bool) (c : P3) (volume area : Rat) (refusing : Bool) : Bool :=
  let near := fun (v : Val) (want : Rat) =>
    let e := v.enclose
    want - mkRat 1 (10 ^ 6) ≤ e.lo && e.hi ≤ want + mkRat 1 (10 ^ 6)
  match (besideWall bored c).report with
  | .error why => refusing && why.kind == .undecided
  | .ok r => near r.volume volume && r.area.any (near · area)

/-- `besideChecks bored what` checks `besideWall bored`, described as `what`, for centres so near the wall that the kernel
may refuse. The volume and the area for a centre on the wall were found by numerical integration outside the kernel. They
change by far less than `10⁻⁶` over the distances here. -/
def besideChecks (bored : Bool) (what : String) : List (String × (Unit → Bool)) :=
  let right := fun (c : P3) => besideIs bored c (if bored then 22917857571 / 10 ^ 10 else 18970044477 / 10 ^ 10)
    (if bored then 102415991357 / 10 ^ 10 else 86582336043 / 10 ^ 10) true
  let sides : List (Int × String) := [(-1, "inside"), (1, "outside")]
  let near : List (String × (Unit → Bool)) := ([44, 46, 50, 100] : List Nat).flatMap fun n => sides.map fun (way, side) =>
    (s!"a ball in {what}, centred 10^-{n} {side} of the wall", fun _ =>
      right (vec (Surd.ofRat (2 + way * mkRat 1 (10 ^ n))) 0 0))
  -- `sinCos` gives an angle of 270° to 40 places, so the ball is centred a hair off the wall.
  let turned : List (String × (Unit → Bool)) := [(s!"a ball in {what}, put on its wall at 270° by `sinCos`", fun _ =>
    let (s, c) := sinCos ((Iv.pi.lo + Iv.pi.hi) / 2 * 3 / 2)
    right (vec (Surd.ofRat (2 * c)) (Surd.ofRat (2 * s)) 0))]
  near ++ turned

/-- Enclosures, signs and reports that rest on an integral whose integrand has a peak too narrow for the bits used, and
on numbers that are not well formed. Each is timed (`peakLimit`). -/
def peakChecks : List (String × (Unit → Bool)) :=
  -- The integral less a number far below it, which is above zero.
  let less := fun (e : Nat) => (⟨[(⟨0, [], [nearly e]⟩, 1), (⟨0, [], []⟩, Surd.ofRat (-(10 ^ 50)))]⟩ : Val)
  let unreal : Surd := .ext 0 1 (-1)
  let flawed := Solid.prim [(.sphere (vec 0 0 0) 1, false), (.plane (vec 0 0 1) unreal, false)] (some ⟨(-1, -1, -1), (1, 1, 1)⟩)
  let enclosed := fun (e : Nat) =>
    ((s!"the integral of 1 / (cos θ + 1 + 2^-{e}) over half a turn is in its enclosure", fun _ =>
      let v := (nearly e).enclose Iv.bits
      v.lo ≤ mkRat 223 100 * (2 ^ (e / 2) : Nat) && mkRat 22 10 * (2 ^ (e / 2) : Nat) ≤ v.hi) : String × (Unit → Bool))
  -- An irrational `k`, whose enclosure does not tell it from 1: √2 less √2 cut to 120 places, and 1.
  let cut := mkRat (Nat.sqrt (2 * 10 ^ 240)) (10 ^ 120)
  let hair : Swing := ⟨.over (1 + (Surd.sqrtRat 2 - Surd.ofRat cut)), 0, 0, 1, -1, 1⟩
  let others : List (String × (Unit → Bool)) := [
   ("a peak as wide as 100 halvings is reached, and one half as wide is not", fun _ =>
     let reached := fun (x : Swing) => match x.weight with
       | .over k => Integral.reaches 100 (Swing.least k 100 (-x.lo))
       | _ => false
     reached (nearly 200) && !reached (nearly 201)),
   ("the integral for a k that is irrational and a hair above 1 is above 2^200 and in its enclosure", fun _ =>
     let v := hair.enclose Iv.bits
     0 ≤ v.lo && (2 ^ 200 : Nat) ≤ v.hi),
   ("a ball in a cylinder, centred 1/10 outside of the wall, is measured", fun _ =>
     besideIs false (vec (Surd.ofRat (mkRat 21 10)) 0 0) (15948485953 / 10 ^ 10) (79577935927 / 10 ^ 10) false),
   ("the sign of such an integral less a number below it is not given wrong", fun _ => (less 400).sign? != some (-1)),
   ("nor where the peak is narrower still", fun _ => (less 4000).sign? != some (-1)),
   ("no sign and no decimals of the square root of -1", fun _ =>
     (Val.ofSurd unreal).sign? == none && ((Val.ofSurd unreal).decimal? 3).isNone),
   ("nor of an integral up to a cosine of 2", fun _ =>
     let v : Val := ⟨[(⟨0, [], [⟨.one, 0, 0, 1, 0, 2⟩]⟩, 1)]⟩
     v.sign? == none && (v.decimal? 3).isNone),
   ("a solid with the square root of -1 in a surface is refused as invalid", fun _ =>
     match flawed.report with | .error why => why.kind == .invalid | .ok _ => false),
   ("nor has a cylinder whose radius is 2 plus that root a boundary", fun _ =>
     match Brep.make (cylinder (vec 0 0 0) (vec 0 0 1) (.ext 2 1 (-1))) with
     | .error why => why.kind == .invalid | .ok _ => false),
   ("and it gets no bounds on its volume", fun _ => (flawed.volumeBetween 4).isNone)]
  ([10, 40, 400, 1000] : List Nat).map enclosed ++ besideChecks false "a cylinder" ++ besideChecks true "a block with a bore" ++ others

/-- The time that each of `peakChecks` may take, in milliseconds. A refusal takes about a second, and the solid that is
measured some seconds. An answer that comes far later than that is a search that does not end. -/
def peakLimit : Nat := 120000

/-! ### Volumes checked against bounds from the recipe alone -/

/-- How often a box is halved at most, for the bounds that the volumes here are checked against: until no more than
$2^{-10}$ of the whole is left undecided. How tight the bounds get is a matter of time, never of whether they hold. -/
def boundsDepth : Nat := 10

/-- What is wrong, if anything, with the volume and the area of the report `r` of the solid `s`, as `Report.checked` finds
it against bounds computed from the recipe alone. The volume of a recipe inside a box is proved to lie between them in
`proofs/Proofs/Bounds.lean`. Where the recipe gives no box, we use the box of the boundary that the kernel found, and
nothing proves that this holds the solid. A volume other than zero with no box at all counts as wrong, unless `boxless`
holds: then only the signs are checked. -/
def contradiction (s : Solid) (r : Report) (boxless : Bool := false) : Option String :=
  let own := fun (_ : Unit) => ((Brep.make s).toOption.bind Brep.extent).map fun box =>
    s.bounds (box.volume / (2 ^ boundsDepth : Nat)) boundsDepth box
  let given := s.volumeBetween boundsDepth
  let bounds := given <|> own ()
  match r.checked bounds with
  | .error why =>
    let ends := match bounds with
      | some (lo, hi) => s!", with bounds {places lo false} and {places hi true}" ++
        (if given.isNone then " over the box of the boundary found, not proved" else "")
      | none => ""
    some s!"{why}: volume {places r.volume.enclose.lo false}{ends}"
  | .ok (.unbounded _) => if boxless || r.volume.terms.isEmpty then none else some s!"a volume of {r.volume} in no box"
  | .ok (.between ..) | .ok (.undecided ..) => none

/-! ### brep-bench cases, checked against the formulas it gives for them -/

/-- A description of what is wrong with the case `c`, if anything. Its volume and area must equal the formulas
exactly. Tagged with its name, each of its faces carries the name, in the order of `Brep.faces`. Where its recipe
takes an angle that `degrees` rounds (`BrepBench.foundRounded`), the kernel must report it no more than `rounded`. -/
def wrong (c : BrepBench.Case) : Option String :=
  match (do
    let s ← c.solid ()
    let t := s.tagged c.name
    let b ← Brep.make t
    return (s, t, b, ← b.measure, ← b.faces) : Res (Solid × Solid × Brep × Report × List Face)) with
  | .error why => some s!"refused: {why}"
  | .ok (s, t, b, r, faces) =>
    if let some why := contradiction s r then some why else
    if (b.faceTags t).map (fun f => (b.surfs[f.surf]?, f.out, f.tags)) != faces.map (fun f => (some f.surf, f.out, [c.name]))
    then some "its faces are not named in the order of Brep.faces" else
    if BrepBench.foundRounded.contains c.name && r.exactness == .exact then
      some "it takes a rounded angle, but it is reported exact" else
    let off := fun (what : String) (got want : Val) => if (got - want).isZero then [] else [s!"{what} {got}, not {want}"]
    match off "volume" r.volume (c.volume ()) ++ (match r.area with
      | some area => off "area" area (c.area ())
      | none => ["no area"]) with
    | [] => none
    | l => some (", ".intercalate l)

/-- `sliver` is `q √2 - p` for a fraction `p / q` just below `√2`, with `q` near `10 ^ 306`. It is positive, and no
enclosure that `Val.enclose` gives of it tells it from zero: only `Surd.sign` does. -/
def sliver : Surd :=
  let (p, q) := (List.range 400).foldl (fun (p, q) _ => (3 * p + 4 * q, 2 * p + 3 * q)) ((1 : Int), (1 : Int))
  Surd.ofRat q * root 2 - Surd.ofRat p

/-- Quantities that are exactly zero, and some that only come close to it. -/
def zeroChecks : List (String × Bool) :=
  let acos := Val.acos
  let third := Val.ofSurd (ratio 1 3)
  let long := Val.ofSurd (Surd.ofRat (mkRat 231766162384084 6636914528439987))
  [("acos(7/25) is π less twice acos(3/5)", (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi).isZero),
   ("and that with parts and roots before it", (Val.ofSurd (root 2) * third * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi)).isZero),
   ("and with a power of π", (Val.pi * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi)).isZero),
   ("a full turn is not nothing", !(acos (ratio 7 25) + 2 * acos (ratio 3 5) + Val.pi).isZero),
   ("nor is an angle all but the same", !(acos (ratio 1 3) - acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 60)))).isZero),
   ("nor a small number", !(Val.ofSurd (Surd.ofRat (mkRat 1 (10 ^ 60)))).isZero),
   -- Two relations, `cos 2a = 2cos²a - 1` for `acos(1/3)` and for `acos(3/5)`, one multiplied by a number as long as
   -- `tan 2°`. The integers they scale to are far too large to raise a rotation to, but the relations themselves are not.
   ("two relations in long parts", (long * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi) + 2 * acos (ratio 1 3) + acos (ratio 7 9) - Val.pi).isZero),
   ("and not where one is all but so", !(long * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi) + 2 * acos (ratio 1 3) + acos (Surd.ofRat (7 / 9 + mkRat 1 (10 ^ 60))) - Val.pi).isZero),
   -- A sign is told by an enclosure, exactly for a number times a power of `π`, or as zero by `isZero`, and is not told
   -- otherwise.
   ("the sign of nothing told by isZero", (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi).sign? == some 0),
   ("the sign of a small number", (Val.ofSurd (Surd.ofRat (mkRat (-1) (10 ^ 60)))).sign? == some (-1)),
   ("the sign of a sliver told exactly", (Val.ofSurd sliver).sign? == some 1),
   ("no sign told for two arcs all but equal", (acos (ratio 1 3) - acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 600)))).sign? == none),
   -- `windsOf` takes the angle it is given to be a whole number of turns, so one that no enclosure tells from zero,
   -- but that lies within one turn of it, does not wind.
   ("an angle taken as whole turns, too near zero to tell, does not wind",
     (windsOf "a turn" (acos (ratio 1 3) - acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 600))))).toOption == some false),
   ("a slab as thin as a sliver has six faces",
     ((block (vec 0 0 0) (vec sliver 1 1)).report.toOption.map (·.faces)) == some [("plane", 6)]),
   -- Which of its two shells is the larger is a number times `π`, too near zero for an enclosure, with its sign exact.
   ("a ball hollowed to a skin too thin for an enclosure is written as STEP",
     ((ball (vec 0 0 0) (Surd.ofRat (1 + mkRat 1 (10 ^ 300))) \ ball (vec 0 0 0) 1).step "skin").toOption.isSome)]

mutual
/-- Reads a sum as it is written, by the usual order of operations, and gives an enclosure of it and what follows. -/
partial def readSum (l : List Char) : Option (Iv × List Char) := do
  let (x, l) ← readProduct l
  let rec more (x : Iv) (l : List Char) : Option (Iv × List Char) := match l with
    | ' ' :: '+' :: ' ' :: l => do let (y, l) ← readProduct l; more (x + y) l
    | ' ' :: '-' :: ' ' :: l => do let (y, l) ← readProduct l; more (x - y) l
    | l => some (x, l)
  more x l

/-- Reads factors with a dot between them, and a minus sign before the first. -/
partial def readProduct (l : List Char) : Option (Iv × List Char) := do
  if let '-' :: l := l then
    let (x, l) ← readProduct l
    return (-x, l)
  let (x, l) ← readFactor l
  if let '·' :: l := l then
    let (y, l) ← readProduct l
    return (x * y, l)
  return (x, l)

/-- Reads a fraction, a root, a power of `π`, an arc cosine or something in brackets. -/
partial def readFactor (l : List Char) : Option (Iv × List Char) := do
  let inside := fun (l : List Char) => do
    let (x, ')' :: l) ← readSum l | none
    return (x, l)
  let digits := fun (l : List Char) => do
    let d := l.takeWhile Char.isDigit
    return (← (String.ofList d).toNat?, l.drop d.length)
  match l with
  | 'a' :: 'c' :: 'o' :: 's' :: 'h' :: '(' :: l => do let (x, l) ← inside l; return (Iv.acosh x, l)
  | 'a' :: 'c' :: 'o' :: 's' :: '(' :: l => do let (x, l) ← inside l; return (Iv.acos x, l)
  | '√' :: '(' :: l => do let (x, l) ← inside l; return (Iv.sqrtOfSquare x, l)
  | '√' :: l => do let (n, l) ← digits l; return (Iv.sqrtOfSquare (Iv.ofRat n), l)
  | '(' :: l => inside l
  | 'π' :: '^' :: l => do
    let (n, l) ← digits l
    return ((List.range n).foldl (fun x _ => x * Iv.pi) (Iv.ofRat 1), l)
  | 'π' :: l => some (Iv.pi, l)
  | l => do
    let (n, l) ← digits l
    if let '/' :: l := l then
      let (d, l) ← digits l
      return (Iv.ofRat (mkRat n d), l)
    return (Iv.ofRat n, l)
end

/-- Whether the text of a measure, read back, is the measure, to twenty places. -/
def readsBack (v : Val) : Bool := match readSum v.toString.toList with
  | some (x, []) => let y := v.enclose
    x.lo ≤ y.hi && y.lo ≤ x.hi && x.hi - x.lo < mkRat 1 (10 ^ 20) && y.hi - y.lo < mkRat 1 (10 ^ 20)
  | _ => false

/-- Measures with coefficients of one part and of several, flat and nested, of either sign, before each kind of factor
and in each place of a sum. -/
def written : List Val :=
  let deep := ([2 + root 2, 5 - root 5, 3 + root 2 + root 13].filterMap Surd.root?)
  let deep := deep ++ (deep.map (1 + ·)).filterMap Surd.root?
  let coefficients := deep.flatMap fun r => [0, 27, -(root 3), root 3 - 2, root 2 * root 3].flatMap fun a =>
    [1, -1, ratio (-1) 2, root 7, -(root 7), 1 - root 7].map fun b => a + b * r
  let factors := [1, Val.pi, Val.pi * Val.pi, Val.acos (ratio 1 3), Val.acosh 2, Val.pi * Val.acos (root 2 / 3)]
  ([1, -1, ratio 2 3, root 2, 1 - root 2] ++ coefficients).flatMap fun c => factors.flatMap fun x =>
    let v := Val.ofSurd c * x
    [v, Val.ofSurd 27 - v, v + Val.acos (ratio 1 5)]

/-- Exact numbers that are equal, however they were computed. -/
def surdChecks : List (String × Bool) :=
  -- Each prime is larger than the divisors tried when looking for square factors.
  let (p, q) := (54193, 1000003)
  let large := Surd.sqrtRat (p * p * q : Nat)
  let x := root 2 + root 13
  let deep := (3 + x).root?.getD 0
  [("a measure's text, read back, is the measure", written.all readsBack),
   ("a coefficient of one nested root is one term after a minus sign, and alone",
     let v := Val.ofSurd (ratio 1 2 * (2 + root 2).root?.getD 0)
     (Val.ofSurd 27 - v * Val.pi).toString == "27 - (1/2)·√(2 + √2)·π" && (-v).toString == "-(1/2)·√(2 + √2)"),
   ("a number whose root has no coefficient is written without it", (Surd.ext 3 0 2).toString == "3"),
   ("a number below zero has no root left as it stands, one above has", (1 - root 2 : Surd).bare.isNone && (root 2 - 1 : Surd).bare.isSome),
   ("√(p² q) √q = p q", (large * root q - Surd.ofRat (p * q : Nat)).isZero && large * root q == Surd.ofRat (p * q : Nat)),
   ("and over √q, p", large / root q == Surd.ofRat p),
   ("a root of a root, squared", deep * deep == 3 + x && (deep * deep - 3 - x).isZero),
   ("and one over it", (deep * deep.inv - 1).isZero),
   ("a root that is of the same roots is found so", ((1 + x * deep) * (1 + x * deep)).sqrt? == some (1 + x * deep)),
   ("√(5 - √5) √(5 + √5) = 2√5, though each is a root of its own",
     match (5 - root 5).root?, (5 + root 5).root? with
     | some a, some b => a * b == 2 * root 5 && !(a * b - 2 * root 5 - Surd.ofRat (mkRat 1 (10 ^ 60))).isZero
     | _, _ => false),
   ("cos² + sin² = 1 at every third degree and its half",
     (List.range 60).all fun k => let (c, s) := degrees (mkRat (3 * k) 2); c * c + s * s == 1)]

/-- How much a fillet of radius `r` takes off the rim of an ellipse with semi-axes 5 and 3, or, for negative `r`, off
the rim of a hole. It follows from **Pappus's theorem**, since an ellipse's total turning is `2π` whatever its
shape. -/
def ovalRound (r : Surd) : Val :=
  (Val.ofSurd (r * r)) * (1 - Val.pi / 4) * BrepBench.oval 5 3 - Val.ofSurd (2 * r * r * r) * Val.pi * (5 / 6 - Val.pi / 4)

/-- An ellipse with semi-axes 5 and 3 centred at `(R, h)`, revolved. -/
def ovalRing (R h : Surd) : Res Solid :=
  revolvePath (R + 5, h) [.bend (R + 5, h + 3) (1 / 2) (R, h + 3), .bend (R - 5, h + 3) (1 / 2) (R - 5, h),
    .bend (R - 5, h - 3) (1 / 2) (R, h - 3), .bend (R + 5, h - 3) (1 / 2) (R + 5, h)]

/-- The region under the arch of the cubic with poles `(0, 0)`, `(0, 3)`, `(3, 3)` and `(3, 0)`, 27/5 in area, from
the floor to a plane. -/
def arch (n : P3) (d : Surd) : Res Solid := do
  let wall ← cubicWall (vec 0 0 0) (vec 0 3 0) (vec 3 3 0) (vec 3 0 0) (vec 0 0 1) (vec (3 / 2) 1 0)
  return prim [wall, (.plane (vec 0 (-1) 0) 0, false), (.plane (vec 0 0 (-1)) 0, false), (.plane n d, false)] (some ⟨(0, 0, 0), (3, 3, 2)⟩)

/-- The tetrahedron `x, y, z ≥ 0`, `x + y + z ≤ 1`, as four half-spaces, and its mirror image across `x = 0`. -/
def halvesTetra : Solid := halfSpace (at_ (-1) 0 0) 0 ∩ halfSpace (at_ 0 (-1) 0) 0 ∩ halfSpace (at_ 0 0 (-1)) 0 ∩
  halfSpace (at_ 1 1 1) 1
def halvesTetra' : Solid := halfSpace (at_ 1 0 0) 0 ∩ halfSpace (at_ 0 (-1) 0) 0 ∩ halfSpace (at_ 0 0 (-1)) 0 ∩
  halfSpace (at_ (-1) 1 1) 1

/-- A block under two roofs that meet in a valley along its diagonal. -/
def valley : Solid := block (vec 0 0 0) (vec 10 10 20) ∩
  (halfSpace (vec (ratio (-1) 2) (ratio 1 2) 1) 15 ∪ halfSpace (vec (ratio 1 2) (ratio (-1) 2) 1) 15)

/-- A part of planes alone, with no box. -/
def planesOnly (l : List (Int × Int × Int × Int)) : Solid :=
  prim (l.map fun (x, y, z, d) => (.plane (at_ x y z) (Surd.ofRat d), false)) none

/-- A bowl of seven half-spaces under the paraboloid `z = x² + y²`, open upwards. -/
def bowlOpen : Solid := planesOnly [(0, 0, -1, 0), (2, 0, -1, 1), (-2, 0, -1, 1), (0, 2, -1, 1), (0, -2, -1, 1),
  (2, 2, -1, 2), (4, 0, -1, 4)]

/-- The octant `x, y, z ≥ 0`. -/
def octantOpen : Solid := planesOnly [(-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0)]

/-- The unit square `[1, 2] × {0} × [0, 1]` in the plane `y = 0`, with its box, and the square
`{1} × [0, 1] × [0, 1]`. -/
def flatSquare : Solid := prim ((planesOnly [(1, 0, 0, 2), (-1, 0, 0, -1), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 1),
  (0, 0, -1, 0)]).surfsOf.map (·, false)) (some ⟨(1, 0, 0), (2, 0, 1)⟩)
def flatSquare' : Solid := prim ((planesOnly [(1, 0, 0, 1), (-1, 0, 0, -1), (0, 1, 0, 1), (0, -1, 0, 0), (0, 0, 1, 1),
  (0, 0, -1, 0)]).surfsOf.map (·, false)) (some ⟨(1, 0, 0), (1, 1, 1)⟩)

/-- A cylinder cut by two planes, in a part with no box. -/
def cappedBare : Solid :=
  prim [(.cyl (at_ 0 0 0) (at_ 0 0 1) 1, false), (.plane (at_ 0 0 1) 1, false), (.plane (at_ 0 0 (-1)) 0, false)] none

/-- A flat triangle in the plane `y = 0` with an edge on the `z` axis, with its box. -/
def flatTriangle : Solid :=
  prim ((planesOnly [(0, 1, 0, 0), (0, -1, 0, 0), (-1, 0, 0, 0), (0, 0, -1, 0), (1, 0, 1, 1)]).surfsOf.map (·, false))
    (some ⟨(0, 0, 0), (1, 0, 1)⟩)

/-- The sides `n · x ≤ d` of the half-spaces `l`. -/
def planeSides (l : List (Int × Int × Int × Int)) : List (Surf × Bool) :=
  l.map fun (x, y, z, d) => (.plane (at_ x y z) (Surd.ofRat d), false)

/-- The outside of the unit ball, and a cylinder with one end, as `boxed` makes them. They have no end. -/
def outsideBall : Res Solid := boxed [(.sphere (at_ 0 0 0) 1, true)]
def cupOpen : Res Solid := boxed [(.cyl (at_ 0 0 0) (at_ 0 0 1) 1, false), (.plane (at_ 0 0 (-1)) 0, false)]

/-- The unit cube, the unit ball, a cylinder with both ends and a cone below `z = 1`, as `boxed` makes them. -/
def cubeBoxed : Res Solid :=
  boxed (planeSides [(1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0)])
def ballBoxed : Res Solid := boxed [(.sphere (at_ 0 0 0) 1, false)]
def drumBoxed : Res Solid := boxed ((.cyl (at_ 0 0 0) (at_ 0 0 1) 1, false) :: planeSides [(0, 0, -1, 0), (0, 0, 1, 1)])
def coneBoxed : Res Solid := boxed ((.cone (at_ 0 0 0) (at_ 0 0 1) 1, false) :: planeSides [(0, 0, 1, 1)])

/-- One quarter of the spire of the bench, under a cubic wall between two vertical planes and two levels, in a part
with no box, or between one of the planes only. -/
def spireQuarter (both : Bool) : Res Solid := do
  let wall ← cubicWall (at_ 9 0 0) (at_ 15 0 8) (at_ 12 0 19) (at_ 0 0 24) (at_ 0 1 0) (at_ 1 0 1)
  let planes := [(-1, -1, 0, 0), (0, 0, -1, 0), (0, 0, 1, 24)]
  return prim (wall :: planeSides (if both then (-1, 1, 0, 0) :: planes else planes)) none

/-- The dome of the bench, a cubic turned about `z` above its base, in a part with no box; or the outside of the
cubic above that base. -/
def domeBare (outside : Bool) : Res Solid := do
  let (dome, flip) ← turnedCubic (9, 0) (12, 4) (9, 10) (0, 10) (at_ 0 0 0) (at_ 0 0 1) (at_ 0 0 5)
  return prim [(dome, flip != outside), (.plane (at_ 0 0 (-1)) 0, false)] none

/-- A paraboloid `ρ² ≤ z` below `z = 1`, as `boxed` makes it; or above `z = 1`, where it opens. -/
def paraboloidBoxed : Res Solid := boxed [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 1 0, false), (.plane (at_ 0 0 1) 1, false)]
def paraboloidOpen : Res Solid :=
  boxed [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 1 0, false), (.plane (at_ 0 0 (-1)) (-1), false)]

/-- The surface `s` of an edit, with a plane whose normal points up moved to the height `h`. -/
def moveTop (h : Surd) (s : Surf) : Res (Option Surf) := match s with
  | .plane n d => .ok (some (.plane n (if n.x.isZero && n.y.isZero && n.z.sign > 0 then n.z * h else d)))
  | s => .ok (some s)

/-- The spire of the bench, in parts with no box. -/
def spireBare : Res Solid := do
  let l ← [(1, 0), (0, 1), (-1, 0), (0, -1)].mapM fun ((x, y) : Int × Int) => do
    let at' := fun (r z : Int) => at_ (r * x) (r * y) z
    let wall ← cubicWall (at' 9 0) (at' 15 8) (at' 12 19) (at' 0 24) (at_ (-y) x 0) (at' 1 1)
    return prim (wall :: planeSides [(-x - y, x - y, 0, 0), (y - x, -x - y, 0, 0), (0, 0, -1, 0), (0, 0, 1, 24)]) none
  return unions l

/-- Sides without end that each fail one condition of `Solid.endsWithin` and meet the others, and two quadrics whose
height is bounded on one side only. -/
def oneShort : List (String × Res (List (Surf × Bool))) :=
  let wall := cubicWall (at_ 9 0 0) (at_ 15 0 8) (at_ 12 0 19) (at_ 0 0 24) (at_ 0 1 0) (at_ 1 0 1)
  -- Its `X` is `ρ - 1`, which grows with the distance from the axis.
  let grows : Surf := .lathe (at_ 0 0 0) (at_ 0 0 1) (1, 0) (1, 0) (0, 1) 0
  -- Its `X` is the height and its `Y` the distance from the axis: `ρ² ≤ z³`.
  let horn : Surf := .lathe (at_ 0 0 0) (at_ 0 0 1) (0, 0) (0, 1) (1, 0) 0
  [("a cone and a half-space that leans more than the cone", .ok ((.cone (at_ 0 0 0) (at_ 0 0 1) 1, false) ::
     planeSides [(2, 0, 1, 2)])),
   ("a hyperboloid of one sheet above z = 0", .ok ((.quad (at_ 0 0 0) (at_ 0 0 1) 1 (-1) 1, false) ::
     planeSides [(0, 0, -1, 0)])),
   ("a paraboloid that opens downward, alone", .ok [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 (-1) 0, false)]),
   ("a cubic wall between two planes along its axis only", do
     return (← wall) :: planeSides [(0, 1, 0, 1), (0, -1, 0, 1)]),
   ("a cubic wall cut across its profile only", do
     return (← wall) :: planeSides [(-1, 0, 0, 0), (0, 0, -1, 0), (0, 0, 1, 24)]),
   ("a cubic wall cut across its profile and one way along its axis", do
     return (← wall) :: planeSides [(-1, 0, 0, 0), (0, 0, -1, 0), (0, 0, 1, 24), (0, -1, 0, 0)]),
   ("a cubic wall cut across its profile and the other way along its axis", do
     return (← wall) :: planeSides [(-1, 0, 0, 0), (0, 0, -1, 0), (0, 0, 1, 24), (0, 1, 0, 0)]),
   ("a turned cubic that grows away from its axis", .ok [(grows, false)]),
   ("a turned cubic that grows with its height, alone", .ok [(horn, false)]),
   ("a turned cubic that grows with its height, above z = 1", .ok ((horn, false) :: planeSides [(0, 0, -1, -1)]))]

/-- A spindle, a cubic from its axis back to it turned about it, and the cubic of the dome of the bench, alone. -/
def spindle : Res (Surf × Bool) := turnedCubic (0, 0) (5, 2) (5, 8) (0, 10) (at_ 0 0 0) (at_ 0 0 1) (at_ 1 0 5)
def domeCubic : Res (Surf × Bool) := turnedCubic (9, 0) (12, 4) (9, 10) (0, 10) (at_ 0 0 0) (at_ 0 0 1) (at_ 0 0 5)

/-- A plate of radius 2 grown by 1, the unit ball grown by a half as a spheroid's parallel, and a spheroid of semi-axes
2, 2 and 1 grown by 1, as `boxed` makes them. -/
def plateBoxed : Res Solid := boxed [(.plate (at_ 0 0 0) (at_ 2 0 0) (at_ 0 2 0) (1 / 2), false)]
def huskBall : Res Solid := boxed [(.husk (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1) false (1 / 2), false)]
def huskBoxed : Res Solid := boxed [(.husk (at_ 0 0 0) (at_ 2 0 0) (at_ 0 2 0) (at_ 0 0 1) false (1 / 2), false)]

/-- A part of each kind of side that the test of an end reads as closing it, by itself or with half-spaces alone, as
`boxed` makes it, with its volume. Each is measured alone, and united with a block apart from it. -/
def closingParts : List (String × Res Solid × Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  [("the unit ball", ballBoxed, n (4 / 3) * π),
   ("an ellipsoid of semi-axes 1, 2 and 3",
     boxed [(.egg (at_ 0 0 0) (at_ 1 0 0) (at_ 0 2 0) (at_ 0 0 3), false)], n 8 * π),
   ("a ring of radii 3 and 1", boxed [(.torus (at_ 0 0 0) (at_ 0 0 1) 3 1, false)], n 6 * π * π),
   -- A lemon with tips at ±600. Integrating the discs of radius `√(r² - z²) - a` from -h to h gives
   -- π times `2 h (r² - h²/3) - a r² acos(2 (a/r)² - 1)`, where h² = r² - a².
   ("a thin lemon", boxed [(.torus (at_ 0 0 0) (at_ 0 0 1) (-89999) 90001, false)],
     (n (1200 * (90001^2 - 600^2 / 3)) -
       n (89999 * 90001^2) * Val.acos (ratio (2 * 89999^2 - 90001^2) (90001^2))) * π),
   ("a quadric that closes, of semi-axes 1, 1 and 2", boxed [(.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 (-1 / 4), false)],
     n (8 / 3) * π),
   ("a circle 3 from its axis, turned", boxed [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, -6, 0, 8⟩, false)],
     n 6 * π * π),
   ("a cylinder with both ends", drumBoxed, π),
   ("an elliptic cylinder with both ends",
     boxed ((.tube (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0), false) :: planeSides [(0, 0, -1, 0), (0, 0, 1, 1)]), n 2 * π),
   ("a cone below z = 1", coneBoxed, n (1 / 3) * π),
   ("a saddle above a unit square",
     boxed ((.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1), false) ::
       planeSides [(1, 0, 0, 1), (-1, 0, 0, 0), (0, 1, 0, 1), (0, -1, 0, 0), (0, 0, -1, 0)]), n (1 / 4)),
   ("a spindle cut at its middle", do boxed ((← spindle) :: planeSides [(0, 0, -1, -5)]), n (585 / 14) * π),
   ("a paraboloid below z = 1", paraboloidBoxed, n (1 / 2) * π),
   ("the spire of the bench, of cubic walls cut off", BrepBench.loft.square_spire_on_four_guides.solid (),
     n (329832 / 35)),
   ("the dome of the bench, a turned cubic cut off", do
     boxed ((← turnedCubic (9, 0) (12, 4) (9, 10) (0, 10) (at_ 0 0 0) (at_ 0 0 1) (at_ 0 0 5)) ::
       planeSides [(0, 0, -1, 0)]), n (27459 / 35) * π),
   ("a plate of radius 2 grown by 1", plateBoxed, n (28 / 3) * π + n 2 * π * π),
   ("the unit ball grown by a half as a spheroid's parallel", huskBall, n (9 / 2) * π)]

/-- Sixteen half-spaces `n · x ≤ 100` in general directions, which bound a region. -/
def sixteenPlanes : List (Surf × Bool) :=
  planeSides [(1, 2, 3, 100), (-2, 1, 4, 100), (3, -1, 2, 100), (-1, -3, 1, 100), (2, 3, -1, 100), (-3, 2, -2, 100),
    (1, -2, -3, 100), (4, 1, 1, 100), (-1, 4, -2, 100), (2, -3, 4, 100), (-4, -1, 3, 100), (3, 3, -4, 100),
    (-2, -4, -1, 100), (1, 5, 2, 100), (5, -2, 1, 100), (-3, 1, 5, 100)]

/-- The paraboloid `ρ² ≤ h` about the `z` axis, or about the axis pointing down where `down` holds. -/
def paraboloid (down : Bool := false) : Surf := .quad (at_ 0 0 0) (at_ 0 0 (if down then -1 else 1)) 0 1 0

/-- A part with no box bounded by the surface `s` and the plane `n · x ≤ d`. -/
def cutOnce (s : Surf) (n : P3) (d : Surd) : Solid := prim [(s, false), (.plane n d, false)] none

/-- A parallel with collinear semi-axes. It gives no bound along either of the directions across them. -/
def collinearHusk : Surf := .husk (at_ 0 0 0) (at_ 2 0 0) (at_ 0 0 0) (at_ 1 0 0) false 1

/-- The turned parabola `ρ² + ρ ≤ z`. -/
def turnedParabola : Surf := .spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 0, 1, -1, 0⟩

/-- Each plane whose normal points up moved to `k` times its distance from the origin. -/
def topScaled (k : Surd) : Surf → Res (Option Surf)
  | .plane n d => .ok (some (.plane n (if n.z.sign > 0 then d * k else d)))
  | s => .ok (some s)

/-- On either sheet of `ρ² = h² - 1`, a cap has volume `π ∫₁ʰ (z² - 1) dz`. Its curved area is
`2 π ∫₁ʰ √(2 z² - 1) dz`. The gap between the sheets contributes to neither. -/
def sheetChecks : List (String × Bool) :=
  let o := vec 0 0 0
  let z := vec 0 0 1
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let r := fun (x : Rat) => Val.ofSurd (Surd.sqrtRat x)
  let π := Val.pi
  let surf := Surf.quad o z (-1) 0 1
  let sides := fun (h : Surd) => [(surf, false), (.plane z h, false), (.plane (-z) h, false)]
  let both := prim (sides 2) none
  let top := both ∩ halfSpace (-z) 0
  let bottom := both ∩ halfSpace z 0
  let drilled := prim [(surf, true), (.cyl o z 3, false)] none
  let area := fun (s : Solid) => s.report.toOption.bind (·.area)
  let check := fun (s : Res Solid) (count : Int) (volume : Val) (want : Option Val) =>
    (s.bind report).toOption.any fun t =>
      t.exactness == .exact && t.faces.lookup "quadric" == some count && (t.volume - volume).isZero &&
        t.area.any fun a => want.any fun b => (a - b).isZero
  let curved := π * (2 * r 7 - 1 - r (1 / 2) * (Val.acosh (Surd.sqrtRat 8) - Val.acosh (Surd.sqrtRat 2)))
  let cap := curved + 3 * π
  let small := prim (sides (ratio 6 5)) none
  let sector := both.sector 0 1
  let split := fun (s : Solid) => do return (← area (s ∩ halfSpace (-z) 0)) + (← area (s ∩ halfSpace z 0))
  let a := vec 1 1 1
  let tilted := prim [(.quad o a (-1) 0 1, false), (.plane a 6, false), (.plane (-a) 6, false)] none
  let shifted := prim [(.quad o (vec 0 0 2) 8 (-6) 1, false), (.plane z 10, false), (.plane (-z) (-2), false)] none
  let separate := fun (s : Solid) (k : Nat) =>
    (s.step "caps").toOption.any fun text => (text.splitOn "CLOSED_SHELL(").length == k + 1
  [("the upper sheet", check (.ok top) 1 (n (4 / 3) * π) (some cap)),
   ("the lower sheet", check (.ok bottom) 1 (n (4 / 3) * π) (some cap)),
   ("both sheets", check (.ok both) 2 (n (8 / 3) * π) (some (2 * cap))),
   ("both sheets with an explicit box", check (.ok (quadric (-1) 0 1 (-2) 2)) 2 (n (8 / 3) * π) (some (2 * cap))),
   ("both sheets with a box from their faces", check (boxed (sides 2)) 2 (n (8 / 3) * π) (some (2 * cap))),
   ("two short caps", check (.ok small) 2 (n (32 / 375) * π) (split small)),
   ("two holes in a cylinder", check (.ok drilled) 2 (n (28 / 3) * π) (some (2 * curved + 8 * r 3 * π))),
   ("the two caps about a slanted axis", check (.ok tilted) 2 (n (8 / 3) * r 3 * π) (split tilted)),
   ("the gap above the origin", check (.ok shifted) 2 (n (16 / 3) * π)
     (do return (← area (shifted ∩ halfSpace z 6)) + (← area (shifted ∩ halfSpace (-z) (-6))))),
   ("a quarter of both caps", check (.ok sector) 2 (n (2 / 3) * π) (split sector)),
   ("both caps and a separate cube", check (.ok (both ∪ b 5 5 5 6 6 6)) 2 (n (8 / 3) * π + 1) (some (2 * cap + 6))),
   ("both caps moved and doubled", check ((both.moved (vec 1 2 3)).bind (·.scaled 2)) 2 (n (64 / 3) * π) (some (8 * cap))),
   ("separate shells for both caps and for their quarters", separate both 2 && separate sector 2),
   ("separate shells for caps and bands on both sheets",
     separate (both ∪ quadric (-1) 0 1 3 4 ∪ quadric (-1) 0 1 (-4) (-3)) 4)]

/-- A closed band has an outer and an inner rim. A sector apart from it is another
face, whereas a sector removed from its interior leaves a hole. Check both the report
and the number of loops in each connected region used for export. -/
def patchChecks : List (String × Bool) :=
  let q := quadric (-1) 0 1
  let caps := q (-2) 2
  let pair := q 3 4 ∪ q (-4) (-3)
  let farther := (q 5 6 ∪ q (-6) (-5)).sector 0 1
  let mixed := pair ∪ farther
  let cut := (caps ∪ pair).sector 0 1
  let holes := q (-4) 4 \ (q 2 3 ∪ q (-3) (-2)).sector 0 1
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x) * Val.pi
  let area := fun (s : Solid) => s.report.toOption.bind (·.area)
  let sum := fun (s t : Solid) => do return (← area s) + (← area t)
  let check := fun (s : Solid) (v : Val) (counts : List Nat) => (do
    let t : Report ← s.report.toOption
    let fs : List Face ← ((Brep.make s).bind Brep.faces).toOption
    let groups ← (fs.filter (fun (f : Face) => f.surf matches .quad ..)).mapM fun f => (Step.partsOf f).toOption
    return t.exactness == Exactness.exact && (t.volume - v).isZero && t.faces.lookup "quadric" == some (Int.ofNat counts.length) &&
      t.area.isSome && (groups.flatten.map List.length).mergeSort == counts).getD false
  let equal := fun (s : Solid) (a : Option Val) => (area s).any fun b => a.any fun v => (b - v).isZero
  let written := fun (s : Solid) => (s.step "cut").toOption.isSome
  let stepped := caps ∪ (q 2 3).sector 0 1
  let notch := q 0 3 \ (q 0 2).sector (-1) 0
  let blocked := (q (-6) 6 \ (q (-3) 3).sector 0 1) \ (q (-5) (-4) ∪ q 4 5).sector 0 1
  let h := ratio 11 10
  -- Halfway along the rational quadratic the height is cosh(t/2), the
  -- middle weight itself. Check the point and the weights actually written: the
  -- edge ends on the rim, at height 2, and the surface a sixteenth higher.
  let profile := do
    let s := Surf.quad (vec 0 0 0) (vec 0 0 1) (-1) 0 1
    let p := vec (Surd.sqrtRat 3) 0 2
    let (g, a, b) ← (Step.sheetProfile s p).toOption
    let (v, w2) := g.shoulder a b
    let w ← w2.root?
    let mid := (g.point a + v.smul (2 * w) + g.point b).smul (2 + 2 * w).inv
    let text ← ((q 0 2).step "profile").toOption
    let edge ← Step.digits (Iv.ofSurd (Surd.sqrtRat (3 / 2)))
    let surface ← Step.digits (Iv.ofSurd (ratio 5 4))
    let curves := (text.splitOn "RATIONAL_B_SPLINE_CURVE((1.,").drop 1
    return mid == vec (Surd.sqrtRat (1 / 2)) 0 (Surd.sqrtRat (3 / 2)) &&
      curves.length == 2 && [edge, surface].all fun w => curves.any (·.startsWith (w ++ ",1.))"))
  let bored := q 0 3 \ cylinder (vec 0 0 2) (vec 0 0 4) (ratio 1 2)
  let part := bored \ ball (vec 1 1 (ratio 5 2)) (ratio 1 10)
  let assembly := part ∪ (ring (vec 0 0 2) (vec 0 0 1) 6 1).sector 1 1
  let refused := [assembly, (ring (vec 0 0 2) (vec 0 0 1) 6 1).sector 1 1 ∪ part].all fun s => match s.step "cavity" with
    | .error r => r.kind == .unsupported && r.surfs.any (· matches .torus ..)
    | .ok _ => false
  [("the middle of a meridian", profile.getD false),
   ("a cavity with an unresolved smaller shell", refused && assembly.report.toOption.any fun r =>
     r.exactness == .exact && (r.volume - n (9623 / 1500) - n (3 / 2) * Val.pi).isZero),
   ("nested full rims on one sheet", check (q 2 3 ∪ q 4 5) (n (74 / 3)) [2, 2]),
   ("a cut to the vertex inside the rim", check notch (n 6) [2]),
   ("cuts to both vertices", check (q (-6) 6 \ (q (-3) 3).sector (-1) 0) (n (380 / 3)) [2, 2]),
   ("a cut to the vertex with another hole on the same meridian",
     check blocked (n (361 / 3)) [3, 3] && written blocked),
   ("a cut through the rim", check (q 0 3 \ (q 0 3).sector (-1) 0) (n (10 / 3)) [1]),
   ("two shallow caps", check (q (-h) h) (n (31 / 1500)) [1, 1]),
   ("a cap scaled down", ((q 0 2).scaled (ratio 1 10)).toOption.any fun s => check s (n (1 / 750)) [1]),
   ("a divided rim", check stepped (n 4) [1, 1] && written stepped),
   ("two caps cut aslant are two bodies", ((caps ∩ halfSpace (vec 1 0 0) 1).step "cut").toOption.any fun t =>
     (t.splitOn "=MANIFOLD_SOLID_BREP(").length = 3),
   ("full bands with separate sectors", [mixed, farther ∪ pair].all fun s =>
     check s (n (112 / 3)) [1, 1, 2, 2] && equal s (sum pair farther)),
   ("the axis reversed", (mixed.placed (vec 0 0 0) (vec 1 0 0) (vec 0 (-1) 0) (vec 0 0 (-1))).toOption.any fun s =>
     check s (n (112 / 3)) [1, 1, 2, 2] && equal s (sum pair farther)),
   ("full bands and sectors removed from a block", check (b (-7) (-7) (-7) 7 7 7 \ mixed)
     (2744 - n (112 / 3)) [1, 1, 2, 2]),
   ("sectors of caps with sectors of separate bands", check cut (n (19 / 3)) [1, 1, 1, 1] &&
     equal cut (sum (caps.sector 0 1) (pair.sector 0 1))),
   ("two caps and one sector", check (caps ∪ (q 3 4).sector 0 1) (n (11 / 2)) [1, 1, 1]),
   ("a hole in each cap", check holes (n (100 / 3)) [2, 2]),
   ("holes in two caps beside separate sectors", check (holes ∪ farther) (n 48) [1, 1, 2, 2] &&
     equal (holes ∪ farther) (sum holes farther))]

/-- STEP files for independent checks of the rims, seams and meridians of hyperboloids.
The last number counts bodies, so a block with several cavities still counts once. -/
def sheetExports : List (String × Solid × Nat) :=
  let q := quadric (-1) 0 1
  let caps := q (-2) 2
  let pair := q 3 4 ∪ q (-4) (-3)
  let farther := (q 5 6 ∪ q (-6) (-5)).sector 0 1
  let a := vec 1 1 1
  let z := vec 0 0 1
  let o := vec 0 0 0
  let short := ratio 6 5
  let h := ratio 11 10
  let notch := fun (x y : Surd) => q (-3) 3 \ caps.sector x y
  let scale := fun (s : Solid) => match s.scaled (ratio 1 10) with
    | .ok t => t
    | .error r => Solid.refused r
  [("shallow", q 0 h, 1), ("shallow-pair", q (-h) h, 2),
   ("shallow-half", (q 0 h).sector (-1) 0, 1), ("shallow-quarter", (q 0 h).sector 0 1, 1),
   ("scaled", scale (q 0 2), 1), ("very-shallow", q 0 (ratio 1001 1000), 1),
   ("nested-rims", q 2 3 ∪ q 4 5, 2),
   ("notch", q 0 3 \ (q 0 2).sector (-1) 0, 1),
   ("two-notches", q (-6) 6 \ (q (-3) 3).sector (-1) 0, 2),
   ("eighth-notches", notch 1 1, 2), ("wide-notches", notch 0 (-1), 2),
   ("scaled-notches", scale (notch 0 1), 2),
   ("inside-block", b (-5) (-5) (-5) 5 5 5 \ notch 0 1, 1),
   ("cut-through-rim", q 0 3 \ (q 0 3).sector (-1) 0, 1),
   ("short-caps", q (-short) short, 2),
   ("short-surfaces", prim [(.quad o z (-1) 0 1, false), (.plane z short, false), (.plane (-z) short, false)] none, 2),
   ("caps", caps, 2), ("upper-cap", q 0 2, 1), ("lower-cap", q (-2) 0, 1),
   ("reversed-caps", prim [(.quad o (-z) (-1) 0 1, false), (.plane z 2, false), (.plane (-z) 2, false)] none, 2),
   ("slanted-caps", prim [(.quad o a (-1) 0 1, false), (.plane a 6, false), (.plane (-a) 6, false)] none, 2),
   ("shifted-caps", prim [(.quad o (vec 0 0 2) 8 (-6) 1, false), (.plane z 10, false), (.plane (-z) (-2), false)] none, 2),
   ("hollow-drum", prim [(.quad o z (-1) 0 1, true), (.cyl o z 3, false)] none, 1),
   ("paired-bands", pair, 2), ("quarter-bands", farther, 2), ("separate-bands", pair ∪ farther, 4),
   ("half-caps", caps.sector (-1) 0, 2), ("three-quarter-caps", caps.sector 0 (-1), 2),
   ("eighth-caps", caps.sector 1 1, 2), ("quarter-caps", caps.sector 0 1, 2),
   ("quarter-patches", (caps ∪ pair).sector 0 1, 4), ("caps-and-sector", caps ∪ (q 3 4).sector 0 1, 3),
   ("caps-and-band", caps ∪ q 3 4, 3), ("caps-and-bands", caps ∪ pair, 4),
   ("pierced-caps", q (-4) 4 \ (q 2 3 ∪ q (-3) (-2)).sector 0 1, 2),
   ("hollow-block", b (-7) (-7) (-7) 7 7 7 \ (pair ∪ farther), 1), ("divided-rim", caps ∪ (q 2 3).sector 0 1, 2),
   ("notch-and-holes", (q (-6) 6 \ (q (-3) 3).sector 0 1) \ (q (-5) (-4) ∪ q 4 5).sector 0 1, 2)]

/-- The outer faces and number of cavities of each body. A reader can
accept a misplaced cavity and bring it back as an extra filled body. -/
def cavityExports : List (String × Solid × List (Nat × Nat)) :=
  let q := quadric (-1) 0 1
  let cube := b (-4) (-4) (-4) 4 4 4
  let bracket := fun (w : Int) => b (-w) (-6) (-6) w 6 6 \ b (-w - 1) (-7) (-5) (w + 1) 5 5
  let cut := cube \ q 0 3
  let s := cut ∪ bracket 1
  let pair := [(6, 1), (10, 0)]
  let pierced := q 0 3 \ cylinder (vec 0 0 2) (vec 0 0 4) (ratio 1 2)
  let gap := ball (vec 1 1 (ratio 5 2)) (ratio 1 10)
  let cap := pierced \ gap
  let torus := ring (vec 0 0 2) (vec 0 0 1) 6 1
  let frame := b (-5) (-5) 1 5 5 3 \ b (-4) (-4) 0 4 4 4
  let tilt := fun (s : Solid) => s.placed (vec 7 2 (-3)) (vec 3 0 (-4)) (vec 0 5 0) (vec 4 0 3)
  let get := fun (s : Res Solid) => match s with | .ok t => t | .error r => Solid.refused r
  let shell := b (-8) (-8) (-8) 8 8 8 \ b (-6) (-6) (-6) 6 6 6
  let island := ball (vec 0 0 0) 5 \ q (-3) 3
  let hollow := b (-7) (-7) (-7) 7 7 7 \ ball (vec 0 0 0) 6
  let bubble := cube \ ball (vec 0 0 0) 1
  let far := b 100 100 100 160 160 160
  let arc := fun (x : Surd) => get ((torus.sector 1 1).moved (vec x 0 0))
  [("cube", cut, [(6, 1)]), ("bracket", s, pair), ("other-order", bracket 1 ∪ cut, pair),
   ("wide", cut ∪ bracket 4, pair), ("shorter", (cube \ q 0 2) ∪ bracket 1, pair),
   ("lower", (cube \ q (-3) 0) ∪ bracket 1, pair),
   ("twin", (cube \ q (-3) 3) ∪ bracket 1, [(6, 2), (10, 0)]),
   ("scaled", get (s.scaled (ratio 1 10)), pair), ("tilted", get (tilt s), pair),
   ("reversed", get (s.placed (vec 0 0 0) (vec 0 1 0) (vec 1 0 0) (vec 0 0 (-1))), pair),
   ("nested", shell ∪ cut, [(6, 1), (6, 1)]),
   ("island", hollow ∪ island, [(1, 2), (6, 1)]),
   ("ball", (cube \ gap) ∪ bracket 4, pair),
   ("bore", cap, [(4, 1)]), ("ring", cap ∪ torus, [(1, 0), (4, 1)]),
   ("frame", frame ∪ cap, [(4, 1), (10, 0)]), ("tilted-cap", get (tilt cap), [(4, 1)]),
   -- The part of a ring is larger than the cavity and has faces that a ray is not followed through, but its box
   -- does not reach the cavity.
   ("far-ring", bubble ∪ arc 30, [(3, 0), (6, 1)]), ("far-ring-first", arc 30 ∪ bubble, [(3, 0), (6, 1)]),
   -- What holds each of these cavities is told by its own box and not the far block's: a cone's with its tip, an arc's
   -- beyond its two ends, a whole ring's, and that of a bowl.
   ("cone", (frustum (vec 0 0 0) (vec 0 0 10) 0 10 \ ball (vec 0 0 7) (ratio 1 2)) ∪ far, [(2, 1), (6, 0)]),
   ("segment", ((cylinder (vec 0 0 (-2)) (vec 0 0 2) 5 ∩ b 3 (-6) (-6) 6 6 6) \ ball (vec 4 0 0) (ratio 1 2)) ∪ far,
     [(4, 1), (6, 0)]),
   ("hollow-ring", (ring (vec 0 0 0) (vec 0 0 1) 6 2 \ ball (vec (ratio 15 2) 0 0) (ratio 1 4)) ∪ far, [(1, 1), (6, 0)]),
   ("bowl", (quadric 0 1 0 0 9 \ ball (vec 0 0 5) 1) ∪ far, [(2, 1), (6, 0)])]

/-- Count the faces of the actual outer shell referenced by each solid,
and the voids assigned to that shell. Entity numbers depend on the model. -/
private def cavityCounts (text : String) : Option (List (Nat × Nat)) := do
  let records := (text.splitOn "\n").filterMap fun line => match line.splitOn "=" with
    | [key, value] => some (key, value)
    | _ => none
  let shells := records.filterMap fun (key, value) =>
    if value.startsWith "CLOSED_SHELL(" then some (key, (value.splitOn "#").length - 1) else none
  let bodies := records.filter fun (_, v) => v.startsWith "MANIFOLD_SOLID_BREP(" || v.startsWith "BREP_WITH_VOIDS("
  let counts ← bodies.mapM fun (_, v) => do
    let _ :: outer :: holes := v.splitOn "#" | none
    let key := "#" ++ (outer.takeWhile Char.isDigit).toString
    return (← shells.lookup key, holes.length)
  return counts.mergeSort fun x y => x.1 < y.1 || x.1 == y.1 && x.2 ≤ y.2

/-- Above or below `z = x y` over the unit square, with the opposite plane at `h` or `-h`. -/
def unitSaddle (flip : Bool) (h : Surd) : Solid :=
  let (x, y, z) := (vec 1 0 0, vec 0 1 0, vec 0 0 1)
  prim [(.saddle (vec 0 0 0) x y z, flip), (.plane x 1, false), (.plane (-x) 0, false),
    (.plane y 1, false), (.plane (-y) 0, false), (.plane (if flip then z else -z) h, false)] none

/-- Both sides of a saddle have the same graph area. The integral of `x y` is `1/4` over the unit
square and `1/8` over the quarter disc in it. -/
def saddleChecks : List (String × Bool) :=
  let o := vec 0 0 0
  let (x, y, z) := (vec 1 0 0, vec 0 1 0, vec 0 0 1)
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let above := unitSaddle true 2
  let below := unitSaddle false 2
  let graph := (above.report.toOption.bind (·.area)).getD 0 - 8
  let check := fun (s : Res Solid) (volume area : Val) => (s.bind report).toOption.any fun r =>
    r.exactness == .exact && (r.volume - volume).isZero && r.area.any (fun a => (a - area).isZero)
  let box := b 0 0 (-2) 1 1 2
  let cut := fun (u v w : P3) (flip : Bool) => box ∩ prim [(.saddle o u v w, flip)] none
  let drum := fun (a : P3) (flip : Bool) =>
    (Solid.cylinder (a.smul (-2)) (a.smul 2) 1).sector 0 1 ∩ prim [(.saddle o x y z, flip)] none
  -- The curved graph over the quarter disc has area `π (2 √2 - 1) / 6`. The plane has area
  -- `π/4`, the two radial faces have area 4 and the cylinder has area `π ± 1/2`.
  let round := (n (13 / 12) + n (1 / 3) * Val.ofSurd (Surd.sqrtRat 2)) * Val.pi
  -- A rod and a pipe round it that do not meet, above the saddle: two parts, each with a piece of the saddle.
  let rod := fun (r : Surd) => Solid.cylinder (vec 0 0 (-2)) (vec 0 0 2) r
  let over := fun (s : Solid) => s ∩ prim [(.saddle o x y z, true)] none
  let (inner, pipe) := (rod (ratio 1 3), rod 1 \ rod (ratio 2 3))
  let bodies := fun (s : Solid) => (s.step "saddle").toOption.map solidCount
  let pieces := fun (s : Solid) => ((Brep.make s).bind Brep.faces).toOption.map fun fs =>
    (fs.filter (·.surf matches .saddle ..)).flatMap fun f => ((Step.partsOf f).toOption.getD []).map List.length
  [("above the saddle to three ceilings", [1, 2, 3].all fun (h : Rat) =>
     check (.ok (unitSaddle true (Surd.ofRat h))) (n (h - 1 / 4)) (graph + n (4 * h))),
   ("under the saddle", check (.ok below) (n (9 / 4)) (graph + 10)),
   ("the saddle cuts the whole block", (do
     let a ← (cut x y z true).report.toOption
     let b ← (cut x y z false).report.toOption
     let t ← box.report.toOption
     return (a.volume - n (7 / 4)).isZero && (a.volume + b.volume - t.volume).isZero).getD false),
   ("the same saddle with two axes reversed", check (.ok (cut (-x) y (-z) false)) (n (7 / 4)) (graph + 8)),
   ("the same saddle with its parameters exchanged", check (.ok (cut y x z true)) (n (7 / 4)) (graph + 8)),
   ("the same saddle with a longer first axis", check (.ok (cut (x.smul 2) y (z.smul 2) true)) (n (7 / 4)) (graph + 8)),
   ("the part above the saddle moved and doubled", check ((above.moved (vec 3 4 5)).bind (·.scaled 2)) 14 (4 * (graph + 8))),
   ("a quarter drum cut by a saddle", [z, -z].all fun a =>
     check (.ok (drum a true)) (n (1 / 2) * Val.pi - n (1 / 8)) (round + n (7 / 2)) &&
     check (.ok (drum a false)) (n (1 / 2) * Val.pi + n (1 / 8)) (round + n (9 / 2))),
   ("a rod and a pipe round it above a saddle are two bodies", bodies (over (inner ∪ pipe)) == some 2 &&
     (pieces (over (inner ∪ pipe))).map (·.mergeSort) == some [1, 2]),
   ("and so are quarters of them", bodies (over ((inner ∪ pipe).sector 0 1)) == some 2 &&
     pieces (over ((inner ∪ pipe).sector 0 1)) == some [1, 1]),
   ("a hole in a parabolic face is of one region with its rim, and two pieces of such a face are two",
     (((block (vec 0 0 0) (vec 40 40 40)).blended (· == vec 0 20 0) (fun _ => false) (.two 20 20) 1).toOption.map fun s =>
       [block (vec 1 15 (-1)) (vec 12 25 41), block (vec (-1) 15 (-1)) (vec 41 25 41)].map fun t =>
         (((Brep.make (s \ t)).bind Brep.faces).toOption.getD []).filterMap fun f =>
           if f.surf matches .trough .. then (Step.partsOf f).toOption.map (·.map List.length) else none) ==
     some [[[2]], [[1, 1]]]),
   ("the pipe alone above the saddle is one body", bodies (over pipe) == some 1 && pieces (over pipe) == some [2])]

/-- The diagonal cuts have parabolic edges that project to lines. At a level cut the
edge projects to a hyperbola and the volume contains a logarithm. -/
def saddleCutChecks : List (String × Bool) :=
  let o := vec 0 0 0
  let (x, y, z) := (vec 1 0 0, vec 0 1 0, vec 0 0 1)
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let root := Val.ofSurd (Surd.sqrtRat 2)
  let under := unitSaddle false 2
  let above := unitSaddle true 2
  let area := fun (s : Solid) => s.report.toOption.bind (·.area)
  let diagonal := fun (s : Solid) (d : P3) (h : Surd) (a b seam : Rat) => (do
    let l : Report ← (s ∩ halfSpace d h).report.toOption
    let r : Report ← (s ∩ halfSpace (-d) (-h)).report.toOption
    let (u, v) := (← l.area, ← r.area)
    return l.exactness == Exactness.exact && r.exactness == Exactness.exact && (l.volume - n a).isZero &&
      (r.volume - n b).isZero && (u + v - (← area s) - n (2 * seam) * root).isZero &&
      (a != b || (u - v).isZero)).getD false
  let level := unitSaddle false (ratio (-1) 2)
  -- ∫ from 1/2 to 1 of ∫ from 1/(2 x) to 1 of (x y - 1/2) dy dx.
  let piece := n (1 / 8) * Val.log 2 - n (1 / 16)
  let check := fun (s : Res Solid) (v : Val) (k : Int) => (s.bind report).toOption.any fun t =>
    t.exactness == Exactness.exact && t.area.isNone && t.faces.lookup "saddle" == some k && (t.volume - v).isZero
  let pair := fun (u v : P3) => block (vec (-1) (-1) (ratio 1 2)) (vec 1 1 2) ∩ prim [(.saddle o u v z, false)] none
  let refused := ((Brep.make level).bind Brep.faces).toOption.any fun fs => fs.any fun f =>
    f.surf == .saddle o x y z && match f.ruled o x y z with
      | .error r => r.kind == .unsupported && r.operands == [.surf f.surf]
      | .ok _ => false
  [("below a saddle cut along the diagonal", diagonal under (x - y) 0 (9 / 8) (9 / 8) (7 / 3)),
   ("above a saddle cut along the diagonal", diagonal above (x - y) 0 (7 / 8) (7 / 8) (5 / 3)),
   ("below a saddle cut along the other diagonal", diagonal under (x + y) 1 (25 / 24) (29 / 24) (13 / 6)),
   ("above a saddle cut along the other diagonal", diagonal above (x + y) 1 (23 / 24) (19 / 24) (11 / 6)),
   ("a saddle above a level floor", check (.ok level) piece 1),
   ("the complementary part under a level ceiling", check (.ok (unitSaddle true (ratio 1 2))) (piece + n (1 / 4)) 1),
   ("a saddle cut at a level, moved and doubled", check ((level.moved (vec 3 4 5)).bind (·.scaled 2)) (8 * piece) 1),
   -- For (x + 1)(y + 1) ≥ 2 the volume is the integral of 2 x²/(1 + x) from 0 to 1.
   ("a saddle above a tilted floor", check (.ok (under ∩ halfSpace (-(x + y + z)) (-1))) (2 * Val.log 2 - 1) 1),
   ("both branches of a saddle cut at a level", [pair x y, pair y x].all fun s =>
     check (.ok s) (2 * piece) 2 && (s.step "saddle").toOption.any fun t => (t.splitOn "CLOSED_SHELL(").length == 3),
   -- One over the block's floor and `x y` less the part of it above 1/2: `1 + 1/4 - (log 2 / 8 - 1/16)`.
   ("a block under a saddle, cut at a level", check (.ok (block (vec 0 0 (-1)) (vec 1 1 (ratio 1 2)) ∩
     prim [(.saddle o x y z, false)] none)) (n (21 / 16) - n (1 / 8) * Val.log 2) 1),
   ("a block about a saddle's centre, cut at two levels", check (.ok (block (vec (-1) (-1) (ratio (-1) 2)) (vec 1 1 (ratio 1 2)) ∩
     prim [(.saddle o x y z, false)] none)) (n 2) 1),
   ("the ruled area formula refuses a hyperbola", refused)]

/-- A block whose edge `x = z = 10` is cut off by a strip too narrow for a ball of radius 2, the strip and the block
each with its tag, and beside the strip a rod that touches neither. -/
def narrowed : Solid :=
  ((b 0 0 0 10 10 10).tagged "block" ∩ (halfSpace (at_ 1 0 1) 19).tagged "strip") ∪
    block (vec (ratio 49 5) 2 (ratio 49 5)) (vec 10 6 10)

/-- A radius of 2 for the two long edges of the strip of `narrowed`. -/
def stripRounds (p : P3) : Option Surd :=
  if (p.x == 9 && p.z == 10) || (p.x == 10 && p.z == 9) then some 2 else none

/-- What lies between the planes `4 x + w z = right` and `-4 x + w z = left`, below `z = top` and above `z = -foot`, for `y`
up to `back` and from `-front`. -/
def wedged (right left w top foot back front : Surd) : Solid :=
  prim [(.plane (vec 4 0 w) right, false), (.plane (vec (-4) 0 w) left, false), (.plane (vec 0 0 1) top, false),
    (.plane (vec 0 0 (-1)) foot, false), (.plane (vec 0 1 0) back, false), (.plane (vec 0 (-1) 0) front, false)] none

/-! ### Outlines whose arcs' chords touch or cross their other sides -/

/-- An outline and its start, `x` further out: two half circles and five sides, one of which runs from the centre of one
half circle to that of the other, so that two corners lie on the chords of the arcs, `wide` or not. -/
def twoHalves (x : Rat) (wide : Bool := false) : P2 × List Leg :=
  let p := fun (a b : Rat) => ((Surd.ofRat (x + a), Surd.ofRat b) : P2)
  let (c, d) := if wide then (p 8 4, p 4 8) else (p 0 4, p 4 0)
  (p 0 8, [.arc c true (p 0 0), .arc d true (p 8 0), .to (p 8 2), .to (p 4 0), .to (p 0 4), .to (p 2 8), .to (p 0 8)])

/-- Half a disc with a slot that passes the chord of its arc. -/
def slottedHalf : Solid :=
  extrudePath (5, 0) [.arc (0, 0) true (-5, 0), .to (-1, 0), .to (-1, 3), .to (1, 3), .to (1, 0), .to (5, 0)] 0 2

/-- Three quarters of a disc, and beside it a block whose corner a concave arc takes off. The centre of that arc is
inside the disc. -/
def discAndBlock : Solid :=
  extrudePath (0, -5) [.arc (0, 0) true (-5, 0), .arc (-2, 4) false (-7, 4), .to (-10, 4), .to (-10, -5), .to (0, -5)]
    0 2

/-- A block with a round cavity, open on one side, and a tongue that reaches into the cavity past the chord of its
arc. -/
def tongued : Solid :=
  extrudePath (-6, -6) [.to (9, -6), .to (9, 1), .to (0, 1), .to (0, -1), .to (7, -1), .to (7, -3), .to (4, -3),
    .arc (0, 0) false (4, 3), .to (6, 3), .to (6, 6), .to (-6, 6), .to (-6, -6)] 0 2

/-- A round table with a thin lip on a quarter of its rim, beside an arch. The centre of the arch's arc is on the radius
of the table where the lip ends. -/
def lippedTable : Solid :=
  extrudePath (3, -4) [.arc (0, 0) true (-3, -4), .to (-3, -12), .to (-8, -12), .to (-8, 1),
    .arc (0, 1) false (ratio (-24) 5, ratio 37 5), .to (ratio (-24) 5, 13), .to (-12, 13), .to (-12, -16), .to (3, -16),
    .to (3, -4)] 0 2 ∪
  extrudePath (5, 0) [.to (ratio 11 2, 0), .arc (0, 0) true (0, ratio 11 2), .to (0, 5), .arc (0, 0) false (5, 0)] 0 4

/-- An outline whose corners, joined by straight sides, enclose as much one way round as the other. -/
def crossedChords : Solid :=
  extrudePath (2, 0) [.to (1, 2), .to (2, 3), .arc (1, 1) true (0, 3), .to (1, 3), .arc (3, 2) true (2, 0)] 0 2

/-- A bowl whose side is an arc of a hyperbola, of weight² 9/8, up to `z = 1/4`. The other sheet of the hyperbola,
turned, is below `z = -1`. -/
def bowl : Res Solid :=
  revolvePath (0, 0) [.bend (ratio 1 3, 0) (ratio 9 8) (ratio 3 4, ratio 1 4), .to (0, ratio 1 4), .to (0, 0)]

/-- Volumes of such solids, worked out by hand. The five sides and the chords of the first enclose 16, and its half
circles 16 π. The first moment of its area about the line x = 0 is 32 π - 8/3, and, 5 further out, 5 (16 + 16 π) more.
By Pappus's theorem, 2 π times that is the turned volume. A wide arc's segment is `40 acos (3/5) - 32`. Shrunk, the
first is what is `1/8` or more from its outline, `3/4` high: we worked its area out from the offset sides, arcs and
rounds, as 60.8666118. The areas of the other two shrunk plates are 117.0979526 and 76.2521297. -/
def pathChecks : List (String × Res Solid × Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let up := fun ((s, l) : P2 × List Leg) => extrudePath s l 0 1
  let q := fun (x : Rat) => Surd.ofRat x
  [("two half circles and a side between their centres", .ok (up (twoHalves 0)), n 16 + n 16 * π),
   ("the same, drawn clockwise", .ok (extrudePath (0, 8) [.to (2, 8), .to (0, 4), .to (4, 0), .to (8, 2), .to (8, 0),
     .arc (4, 0) false (0, 0), .arc (0, 4) false (0, 8)] 0 1), n 16 + n 16 * π),
   ("the same with wider arcs", .ok (up (twoHalves 0 true)), n 80 * Val.acos (ratio 3 5) - n 48),
   ("the same with half circles, turned", (fun (s, l) => revolvePath s l) (twoHalves 5),
     n (464 / 3) * π + n 224 * π * π),
   ("the same, shrunk", (up (twoHalves 0)).shrunk (q (1 / 8)),
     n (2979 / 256) + Val.ofSurd (ratio (-3) 8 * root 2 - ratio 93 256 * root 5) + n (11529 / 1024) * π -
       n (3 / 256) * Val.acos (ratio 1 10 * root 10)),
   ("a disc and a block with a concave arc about a point in the disc, shrunk", discAndBlock.shrunk (q (1 / 8)),
     n (16275 / 128) + Val.ofSurd (ratio 7 128 * root 105) + n (31927 / 1024) * π + n (7 / 512) * Val.acos (ratio 3 5) -
       n (11767 / 512) * Val.acos (q (4 / 205) + ratio 12 205 * root 105)),
   ("a cavity with a tongue in it, shrunk", tongued.shrunk (q (1 / 8)),
     n (7217 / 32) + Val.ofSurd (ratio 175 64 * root 66) - n (23541 / 512) * π +
       n (11767 / 512) * Val.acos (ratio 431 1681)),
   ("a bowl with a hyperbola for its side", bowl, n (13 / 192) * π),
   ("a block where the hyperbola's other sheet is, less the bowl",
     do return block (vec (-1) (-1) (-6)) (vec 1 1 (-5)) \ (← bowl), n 4),
   ("that block and the bowl", do return block (vec (-1) (-1) (-6)) (vec 1 1 (-5)) ∪ (← bowl), n 4 + n (13 / 192) * π),
   ("the bowl in a drum that holds the other sheet too",
     do return Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 9 ∩ (← bowl), n (13 / 192) * π)]

/-- Points that such solids hold and do not hold: the region over a slot stays free where a plate is grown, and a turned
hyperbola's other sheet is no part of the solid. -/
def pathPoints : List (String × Bool) :=
  let corners : List P2 := [(0, 8), (0, 0), (8, 0), (8, 2), (4, 0), (0, 4), (2, 8)]
  [("a polygon with two corners on its sides comes apart into parts that make it up",
      cutWhole corners ((convexParts corners.length corners).filter fun p => (twiceArea p).sign > 0)),
   ("a slotted plate, grown, leaves its slot open above", (slottedHalf.grown (ratio 1 8)).toOption.any fun s =>
      !s.holds (vec 0 (ratio 3 2) (ratio 33 16)) && s.holds (vec 0 4 (ratio 33 16)) &&
      s.holds (vec 3 2 (ratio 33 16)) && !s.holds (vec 0 4 (ratio 35 16))),
   ("a table with a lip on a quarter of its rim, shrunk, keeps off its top", (lippedTable.shrunk (ratio 3 4)).toOption.any
      fun s => !s.holds (vec (-2) 2 (ratio 13 8)) && s.holds (vec (-2) 2 1)),
   ("an outline whose chords cross, shrunk, keeps off its top", (crossedChords.shrunk (ratio 1 8)).toOption.any
      fun s => !s.holds (vec (ratio 7 5) (ratio 14 5) (ratio 31 16)) && s.holds (vec (ratio 7 5) (ratio 14 5) 1)),
   ("a turned hyperbola of one sheet", (revolvePath (0, -1) [.bend (2, 0) 4 (0, 1), .to (0, -1)]).toOption.any fun s =>
      s.holds (vec 1 0 0) && !s.holds (vec (ratio 29 7) 0 (ratio 1 9)))]

/-- A frustum and a pyramid of height 6, wide end down: circles of radius 6 and 4, and squares of sides 12 and 8. -/
def leaningIn : Solid × Solid :=
  (frustum (vec 0 0 0) (vec 0 0 6) 6 4, hull ([(6, 0), (4, 6)].flatMap fun ((r, z) : Surd × Surd) =>
    [vec (-r) (-r) z, vec r (-r) z, vec r r z, vec (-r) r z]))

/-- An L-shaped plate, 2 high with arms 1 wide, one to `y = 4` and one to `x = 4`, and its mirror image in `x = 0`. The
corner between its arms is 1 from the side `x = 0`. -/
def arms : Solid × Solid :=
  (block (vec 0 0 0) (vec 4 4 2) \ block (vec 1 1 (-1)) (vec 5 5 3),
   block (vec (-4) 0 0) (vec 0 4 2) \ block (vec (-5) 1 (-1)) (vec (-1) 5 3))

/-- Half a cone about the z axis, where `x` has the sign that `left` says, from a radius of 3 at `z = 0` up to `z = h`.
Its tip is at `z = 4`. -/
def halfCone (h : Surd) (left : Bool) : Solid :=
  frustum (vec 0 0 0) (vec 0 0 h) 3 (3 - 3 * h / 4) ∩ halfSpace (vec (if left then 1 else -1) 0 0) 0

/-- A block 8 wide and 6 high, from `y = 0` to `y = w`, and in its lower third half a bore of radius 2 along z, about
the middle of its side `y = 0`. With `w = 2` the bore touches the side opposite along a line. When `back` holds, the
block and the bore are mirrored in `y = 0`. -/
def boredHalf (w : Surd) (back : Bool := false) : Solid :=
  (if back then block (vec (-4) (-w) 0) (vec 4 0 6) else block (vec (-4) 0 0) (vec 4 w 6)) \
    Solid.cylinder (vec 0 0 (-1)) (vec 0 0 2) 2

/-- A pyramid of five corners, whose tip is 6 up, or down, and its side through the x axis. -/
def fourSided (down : Bool := false) : Solid × Surf :=
  let h : Surd := if down then -6 else 6
  (hull [vec 0 1 h, vec (-4) 0 0, vec 4 0 0, vec 1 3 0, vec (-1) 3 0], .plane (vec 0 (-6) (if down then -1 else 1)) 0)

/-- Shells with an opening, and solids grown. The walls of a shell end square to their own faces there, or run on to the
opening where that leaves a gap. We worked the volumes out by hand. Outside a convex solid, a kept face adds its area,
an edge between two kept faces a sector of the angle between their normals, and a vertex of kept faces that part of a
ball. Inside the frustum, what is left out is a smaller frustum. -/
def shellChecks : List (String × Res Solid × Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let root10 := Val.ofSurd (root 10)
  let level := fun (z : Surd) (s : Surf) => (s.same (.plane (vec 0 0 1) z)).isSome
  let (cone, pyramid) := leaningIn
  let lean := Val.acos (ratio 3 10 * root 10)
  -- The pyramid's sides, and its four slanted edges.
  let sides := n 80 * root10 + n 4 * Val.ofSurd (root 11) * Val.acos (ratio 1 10)
  let touching := n (273 / 8) - n 4 * π + Val.ofSurd (ratio 49 16 * root 2 - ratio 7 16 * root 5) +
    n (567 / 64) * (Val.acos (ratio 1 9) - Val.acos (ratio 7 9))
  let slot := block (vec (-2) 0 0) (vec 2 3 4) \ block (vec (ratio (-1) 4) (-1) 2) (vec (ratio 1 4) 4 5)
  [("a frustum wrapped, its narrow end open", cone.wrapped 1 (level 6),
     (n 20 + n (1 / 15)) * root10 * π + n (128 / 3) * π + n 3 * π * π + n 6 * π * lean),
   ("a frustum wrapped, its wide end open", cone.wrapped 1 (level 0),
     (n 20 - n (1 / 15)) * root10 * π + n (68 / 3) * π + n 2 * π * π - n 4 * π * lean),
   ("a frustum hollowed, its narrow end open", cone.hollowed 1 (level 6), n (1 / 27) * π * (n 769 + n 435 * root10)),
   ("a frustum hollowed, its wide end open", cone.hollowed 1 (level 0), n (1 / 27) * π * (n 319 + n 465 * root10)),
   ("a pyramid wrapped, its narrow end open", pyramid.wrapped 1 (level 6),
     sides + n 144 + n 24 * Val.acos (ratio (-1) 10 * root 10) + n (8 / 3) * Val.acos (ratio (-1) 11 * root 11) -
       n (2 / 3) * π),
   ("a pyramid wrapped, its wide end open", pyramid.wrapped 1 (level 0),
     sides + n 64 + n 16 * Val.acos (ratio 1 10 * root 10) + n (8 / 3) * Val.acos (ratio 1 11 * root 11) -
       n (2 / 3) * π),
   ("a block wrapped, its top open", (block (vec 0 0 0) (vec 10 10 6)).wrapped 1 (level 6),
     n 340 + n 16 * π + n (2 / 3) * π),
   -- The slot is narrower than the shell is thick, so that what is near one side of it reaches past the other.
   ("a block with a slot wrapped, the slot's ends open",
     slot.wrapped 1 (fun s => (s.same (.plane (vec 0 1 0) 0)).isSome || (s.same (.plane (vec 0 1 0) 3)).isSome),
     n (99 / 2) + n 3 * π + n (3 / 16) * Val.ofSurd (root 15) + n 3 * Val.acos (ratio 1 4 * root 15)),
   -- The flat face runs on to the ball, five times as far as the face itself reaches.
   ("a ball cut near its pole, hollowed, its round face open",
     (ball (vec 0 0 0) 5 ∩ halfSpace (vec 0 0 1) (ratio 49 10)).hollowed 5 (· matches .sphere ..),
     n (5147 / 60) * π),
   -- The top goes on round its corner between the arms, so no part of a ball belongs there.
   ("an L-shaped plate wrapped, a side near its inner corner open",
     arms.1.wrapped (ratio 3 2) fun s => (s.same (.plane (vec 1 0 0) 0)).isSome, n 48 + n (81 / 4) * π),
   ("its mirror image wrapped", arms.2.wrapped (ratio 3 2) fun s => (s.same (.plane (vec 1 0 0) 0)).isSome,
     n 48 + n (81 / 4) * π),
   -- By Steiner's formula.
   ("half a cone cut off its tip, grown", (halfCone 2 true).grown 1,
     n 9 + n (67 / 3) * π + n (3 / 2) * π * Val.acos (ratio (-3) 5) + n (3 / 4) * π * Val.acos (ratio 3 5)),
   ("its mirror image grown", (halfCone 2 false).grown 1,
     n 9 + n (67 / 3) * π + n (3 / 2) * π * Val.acos (ratio (-3) 5) + n (3 / 4) * π * Val.acos (ratio 3 5)),
   -- The bore's wall has two arcs on each circle, one to each side of the line where it touches.
   ("a block with a bore that touches a side, hollowed", (boredHalf 2).hollowed (ratio 1 4) (level 2), touching),
   ("its mirror image hollowed", (boredHalf 2 true).hollowed (ratio 1 4) (level 2), touching),
   ("a block with a bore clear of its sides, hollowed", (boredHalf 3).hollowed (ratio 1 4) (level 2),
     n (327 / 8) - n 4 * π - Val.ofSurd (ratio 7 16 * root 5) + n (567 / 64) * Val.acos (ratio 1 9)),
   ("a pyramid grown",
     (hull [vec 0 0 4, vec 3 3 0, vec 3 (-3) 0, vec (-3) 3 0, vec (-3) (-3) 0]).grown 1,
     n 144 + n (4 / 3) * π + n 12 * Val.acos (ratio (-3) 5) + n 2 * Val.ofSurd (root 34) * Val.acos (ratio 9 25)),
   ("a block with a rounded edge, grown",
     do (← (block (vec 0 0 0) (vec 4 4 4)).filleted (fun p => p.x == 4 && p.z == 4) 1).grown (ratio 1 2),
     n 103 + n (31 / 6) * π + n (1 / 16) * π * π)]

/-- Points that such shells hold and do not hold. -/
def shellPoints : List (String × Bool) :=
  let top := fun (s : Surf) => (s.same (.plane (vec 0 0 1) 6)).isSome
  [("a frustum's shell ends at the rim of its open narrow end", ((leaningIn.1).wrapped 1 top).toOption.any fun s =>
      !s.holds (vec (ratio 11 5) 0 (ratio 121 10)) && s.holds (vec (ratio 53 10) 0 3)),
   ("a pyramid's shell ends at the rim of its open narrow end", ((leaningIn.2).wrapped 1 top).toOption.any fun s =>
      !s.holds (vec 0 (ratio 19991 2) 30006) && s.holds (vec (ratio 53 10) 0 3))]

/-- What the ball of radius 3 about the origin and the cylinder of radius 3/2 from `(1, 0, -2)` to `(1, 0, 2)` have in common. -/
def ballAndPost : Solid := .ball (vec 0 0 0) 3 ∩ .cylinder (vec 1 0 (-2)) (vec 1 0 2) (ratio 3 2)

/-- Volumes worked out by hand. -/
def handChecks : List (String × Res Solid × Val) :=
  let leaning : Solid := prim [(.cyl (vec 0 0 0) (vec 0 0 1) 9, false), (.plane (vec (-1) 0 (-1)) 10, false), (.plane (vec (-1) 0 1) 0, false)]
    (some ⟨(-3, -3, -13), (3, 3, 3)⟩)
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let p := fun (x y : Rat) => ((Surd.ofRat x, Surd.ofRat y) : P2)
  -- Its top rises along `y`, so that its edge at `x = y = 0` ends aslant at the top. The plane that limits a chamfer or
  -- a round of 4 there would lie, as a float, just short of where they reach.
  let sloped := block (vec 0 0 0) (vec 10 10 20) ∩ halfSpace (vec 0 (-1) 3) 27
  -- A cylinder cut flat at `y = 3`, under a steep slope. A chamfer or a round of its edge at `x = 4, y = 3` takes away a
  -- cross-section that bulges past its corners where the cylinder curves, and the plane that limits it must clear that
  -- bulge too, or it cuts the change short at the top.
  let steep := Solid.cylinder (vec 0 0 0) (vec 0 0 400) 5 ∩ halfSpace (vec 0 1 0) 3 ∩ halfSpace (vec (-30) (-10) 1) 200
  let rim := fun (p : P3) => p.x == 4 && p.y == 3
  let big := b (-9) (-9) (-9) 9 9 9
  let up := at_ 0 0 1
  let donut := ring (at_ 0 0 0) up 3 1
  let horn := ring (at_ 0 0 0) up 2 2
  let o := p 0 0
  -- These points lie 60° to either side of `-x`, on circles of radius 10 and 5.
  let gap := fun (r s : Rat) => ((Surd.ofRat (-r / 2), Surd.ofRat (s * r / 2) * root 3) : P2)
  let pie := [Leg.arc o true (p 10 0), .to o, .to (p 0 10)]
  let clip := [Leg.arc o false (gap 10 (-1)), .to (gap 5 (-1)), .arc o true (gap 5 1), .to (gap 10 1)]
  let slot := [Leg.arc o true (p (-5) 0), .to (p (-1) 0), .to (p (-1) 3), .to (p 1 3), .to (p 1 0), .to (p 5 0)]
  [("a chamfer stopped by a sloping face", bevelled sloped (fun p => p.x == 0 && p.y == 0) (fun _ => false) (.two 4 4),
     n (8920 / 9)),
   ("a round stopped by a sloping face", filleted sloped (fun p => p.x == 0 && p.y == 0) 4, n (8144 / 9) + n (124 / 3) * π),
   ("a chamfer of a curved edge stopped by a steep face", bevelled steep rim (fun _ => false) (.two (root 10) (root 10)),
     n 3540 - Val.ofSurd (525 * root 10) + n 2500 * π + n 2500 * Val.acos (ratio 4 5)),
   ("a round of a curved edge stopped by a steep face", filleted steep rim 3,
     n 1410 + n 3085 * π + n 2500 * Val.acos (ratio 4 5)),
   ("a ring and a bore that touches it, cut", .ok (cuts big [donut, c 0 0 (-9) 0 0 9 2]), n 5832 - n 72 * π - n 6 * π * π),
   ("a spheroid's parallel, turned, twice as large and moved", do
      (← (BrepBench.spheroid 6 3).grown 1).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2),
     8 * (144 * π + BrepBench.flatArea + BrepBench.flatBend + 4 * π / 3)),
   ("a spheroid grown in two steps", do (← (BrepBench.spheroid 6 3).grown (1 / 2)).grown (1 / 2),
     144 * π + BrepBench.flatArea + BrepBench.flatBend + 4 * π / 3),
   ("a spheroid grown and shrunk back", do (← (BrepBench.spheroid 6 3).grown 1).shrunk 1, 144 * π),
   ("what a ball and a cylinder have in common, opened by a radius at which only the cylinder counts", ballAndPost.opened 1,
     n (19 / 3) * π + n (1 / 2) * π * π),
   ("a block grown by 0", (b 0 0 0 4 4 4).grown 0, n 64), ("a block opened by 0", (b 0 0 0 4 4 4).opened 0, n 64),
   ("a cylinder grown by 0", (c 0 0 0 0 0 4 2).grown 0, n 16 * π), ("a cylinder filled by 0", (c 0 0 0 0 0 4 2).filled 0, n 16 * π),
   ("an angle grown by 0", (b 0 0 0 4 2 1 ∪ b 0 0 0 1 2 3).grown 0, n 12),
   ("an angle shrunk by 0", (b 0 0 0 4 2 1 ∪ b 0 0 0 1 2 3).shrunk 0, n 12),
   ("an angle filled by 0", (b 0 0 0 4 2 1 ∪ b 0 0 0 1 2 3).filled 0, n 12),
   ("a wall of no thickness in an angle", (b 0 0 0 4 2 1 ∪ b 0 0 0 1 2 3).hollowed 0 fun _ => false, 0),
   ("a wall of no thickness around a block", (b 0 0 0 4 4 4).wrapped 0 fun _ => false, 0),
   ("a slab as thin as a sliver", .ok (block (vec 0 0 0) (vec sliver 1 1)), Val.ofSurd sliver),
   ("an elliptic cylinder twice as large and turned, shrunk by 2", do
      (← (BrepBench.ovalDrum 5 3).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2)).shrunk 2,
     64 * (16 * π - BrepBench.oval 5 3)),
   ("an elliptic cylinder hollowed", do
      let s := BrepBench.ovalDrum 3 5
      return s \ (← s.shrunk 1), 150 * π - 8 * (16 * π - BrepBench.oval 5 3)),
   ("a cylinder cut aslant, turned and twice as large, grown by 2", do
      let h : Surd := root 2 / 2
      (← (BrepBench.slantCut h h).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2)).grown 2,
     8 * BrepBench.steiner (90 * π) (BrepBench.slantArea (root 2 / 2)) (BrepBench.slantBend (root 2 / 2)) 1),
   ("a cylinder cut aslant at both its ends, grown", leaning.grown 1,
     BrepBench.steiner (90 * π) (60 * π + (18 * root 2) * π) (10 * π + (1 / 2 : Surd) * π * BrepBench.oval (3 * root 2) 3) 1),
   ("an elliptic cylinder drawn by its shorter half axis, mirrored, with its upper rim cut back", do
      ((← (BrepBench.ovalDrum 3 5).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (4 / 5) (-(3 / 5)) 0) (vec 0 0 1)).bevelled
        (fun p => p.z == 13) (fun _ => false) (.two 1 1)),
     150 * π - n (1 / 2) * BrepBench.oval 5 3 + n (1 / 3) * π),
   ("an elliptic cylinder's rims cut back 1 in and 2 along it", (BrepBench.ovalDrum 5 3).bevelled (fun _ => true)
        (fun | .plane .. => true | _ => false) (.two 1 2),
     150 * π - n 2 * BrepBench.oval 5 3 + n (4 / 3) * π),
   ("an elliptic post on a plate, its root filled", do
      (b (-9) (-9) (-2) 9 9 0 ∪ BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 0 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0)
        (fun _ => false) (.two 1 1),
     n 648 + 150 * π + n (1 / 2) * BrepBench.oval 5 3 + n (1 / 3) * π),
   ("an elliptic cylinder drawn by its shorter half axis, mirrored, with its upper rim rounded", do
      ((← (BrepBench.ovalDrum 3 5).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (4 / 5) (-(3 / 5)) 0) (vec 0 0 1)).filleted (fun p => p.z == 13) 1),
     150 * π - ovalRound 1),
   ("a low elliptic cylinder, its rims rounded until they meet", (BrepBench.ovalDrum 5 3 ∩ halfSpace (vec 0 0 1) 2).filleted (fun _ => true) 1,
     30 * π - 2 * ovalRound 1),
   ("an elliptic pocket in a block, its floor's edge rounded and its rim too", do
      (← (b (-9) (-9) (-9) 9 9 8 \ BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 0 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0) 1).filleted
        (fun p => p.z == 8 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0) 1,
     n (18 * 18 * 17) - 120 * π + ovalRound 1 - ovalRound (-1)),
   ("a rod cut short of where its rim's elliptic round begins", do return (← BrepBench.pin 5 10 1 3) ∩ halfSpace (vec 0 0 1) 7, 175 * π),
   ("a hole with its rim rounded to a quarter of an ellipse, 1 across the top and 3 down", do
      (b (-9) (-9) 0 9 9 10 \ c 0 0 (-1) 0 0 11 5).blended (fun p => p.z == 10 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0)
        (fun | .plane .. => true | _ => false) (.two 1 3) (1 / 2),
     n 3240 - 250 * π - 2 * π * (15 * (1 - π / 4) + 3 * (5 / 6 - π / 4))),
   ("a wall that bends as a parabola, its poles as a circle's", do
     return extrudePath (5, 0) ((← Leg.conics ((5, 0), 1) [((5, 5), 1), ((0, 5), 1)]) ++ [Leg.to (0, 0)]) 0 1, n (125 / 6)),
   ("a notch's inner edge filled by a bevel that grows from 1 to 5 one way and is 2 the other", do
      (b 0 0 0 20 20 10 \ b 10 10 (-1) 21 21 11).bevelledTo (fun p => p.x == 10 && p.y == 10) (fun _ => false) (fun p => .two (1 + p.z * 2 / 5) 2),
     n 3030),
   ("a tipped cube, an edge of it bevelled from nothing to 2 and from 3 to 1", do
      ((← (b 0 0 0 10 10 10).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (-(4 / 5)) (3 / 5) 0) (vec 0 0 1)).bevelledTo
        (fun p => 3 * p.x + 4 * p.y == 61 && 3 * p.y - 4 * p.x == 52) (fun _ => false) (fun p => let z := p.z - 3; .two (z / 5) (3 - z / 5))),
     n 1000 - n (25 / 3)),
   ("what an elliptic cylinder and a round one as broad share", do
      return (← (BrepBench.ovalDrum 3 2).moved (vec 0 0 (-5))) ∩ c (-9) 0 0 9 0 0 2, n 64),
   ("a square of 60 blended into a disc over it", .ok (BrepBench.squareToRound (3 / 2)), n (28000 * 27 / 8) + n (2250 * 27 / 8) * π),
   ("what is under an arch of a cubic", arch (vec 0 0 1) 2, n (54 / 5)),
   ("the same under a slope", arch (vec (-1 / 3) 0 1) 1, n (81 / 10)),
   ("a tipped box with such an arch cut into it", do
      (b (-1) 0 0 4 3 2 \ (← arch (vec 0 0 1) 2)).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (-(4 / 5)) (3 / 5) 0) (vec 0 0 1),
     n (30 - 54 / 5)),
   ("a ring of elliptic section", ovalRing 10 0, 300 * π * π),
   ("a box with such a ring in it", do return b (-20) (-20) (-5) 20 20 5 \ (← ovalRing 10 0), n 16000 - 300 * π * π),
   ("half of such a ring", do return (← ovalRing 10 1) ∩ halfSpace (vec 0 0 1) 1, 150 * π * π),
   ("a quarter of an ellipse turned about its own axis", revolvePath (5, 0) [.bend (5, 3) (1 / 2) (0, 3), .to (0, 0), .to (5, 0)], 50 * π),
   ("an outline that a parabola is cut into, turned", revolvePath (10, 0) [.to (20, 0), .to (20, 5), .bend (15, 0) 1 (10, 5)], 1000 * π),
   ("a box with a grown elliptic cylinder in it", do return b (-9) (-9) (-9) 9 9 19 \ (← (BrepBench.ovalDrum 3 5).grown 1),
     n (18 * 18 * 28) - BrepBench.steiner (150 * π) (30 * π + 10 * BrepBench.oval 5 3) (10 * π + (1 / 2 : Surd) * π * BrepBench.oval 5 3) 1),
   ("a ring and a slab on it, cut", .ok (cuts big [donut, b (-9) (-9) 1 9 9 2]), n (5832 - 324) - n 6 * π * π),
   ("a ring and a plate on it, cut as one", .ok (big \ (donut ∪ c 0 0 1 0 0 2 5)), n 5832 - n 25 * π - n 6 * π * π),
   ("a ring and a plug in it, cut as one", .ok (big \ (donut ∪ c 0 0 0 0 0 1 2)), n 5832 - n 4 * π - n 6 * π * π),
   ("a ring with no hole, and a rod down its middle", .ok (horn ∩ c 0 0 (-3) 0 0 3 1),
     n (16 / 3) * π * π - Val.ofSurd (8 * root 3) * π),
   ("three quarters of a disc", .ok (extrudePath (p 0 10) pie 0 1), n 75 * π),
   ("a disc but for a third, less its middle", .ok (extrudePath (gap 10 1) clip 0 1), n 50 * π),
   ("a disc of two arcs, drawn clockwise", .ok (extrudePath (p 5 0) [.arc o false (p (-5) 0), .arc o false (p 5 0)] 0 1), n 25 * π),
   ("a disc of one arc", .ok (extrudePath (p 5 0) [.arc o true (p 5 0)] 0 1), n 25 * π),
   ("half a disc with a slot beyond its chord", .ok (extrudePath (p 5 0) slot 0 1), n (25 / 2) * π - n 6),
   ("three quarters of a disc about an axis out of it",
     revolvePath (p 20 10) [.arc (p 20 0) true (p 30 0), .to (p 20 0), .to (p 20 10)],
     -- By Pappus's theorem, this is the whole disc's volume less the quarter's, whose centroid is 40/3π out.
     n 2 * π * (n 1500 * π - n (1000 / 3))),
   -- This is the part of the disc past the axis, revolved. From `z` up it is `π ∫ (√(25 - z²) - 3)² dz`, up to 4.
   ("a lemon's top", .ok (ring (at_ 0 0 0) up (-3) 5 ∩ b (-9) (-9) 3 9 9 9),
     π * (n (34 - 37 / 3) - n 75 * (Val.acos (Surd.ofRat (3 / 5)) - Val.acos (Surd.ofRat (4 / 5))))),
   ("three quarters of a cylinder", .ok (sector (c 0 0 0 0 0 1 2) 0 (-1)), n 3 * π),
   -- This is a post drafted outward with `tan = 15/8`. At height `z` it is `1 + 15/4 z` wide, starting at `-15/8 z`.
   ("a post leaned far out, and a bar it comes to", do return (← (b 0 0 0 1 1 10).drafted (fun s => match s with | .plane n _ => n.z.isZero | _ => false)
       up 0 (Surd.ofRat (8 / 17)) (Surd.ofRat (-15 / 17))) ∩ b 10 0 8 11 1 9, n 1),
   -- At height `z` its arms are `2 z tan` narrower, and 15 and 20 long less `2 z tan`, where `tan = 20/99`.
   ("an L whose sides all lean in", (extrude [p 0 0, p 20 0, p 20 5, p 5 5, p 5 15, p 0 15] 0 4).drafted
       (fun s => match s with | .plane n _ => n.z.isZero | _ => false) up 0 (Surd.ofRat (99 / 101)) (Surd.ofRat (20 / 101)),
     n (600 - 70 * (20 / 99) * 8 + 4 * (400 / 9801) * (64 / 3))),
   ("a box in two halves, its sides leaning in", (b 0 0 0 5 10 4 ∪ b 5 0 0 10 10 4).drafted
       (fun s => match s with | .plane n _ => n.z.isZero | _ => false) up 0 (Surd.ofRat (4 / 5)) (Surd.ofRat (3 / 5)),
     n (400 - 40 * (3 / 4) * 8 + 4 * (9 / 16) * (64 / 3))),
   ("a cube with a side that only touches an edge, grown", (prim ([(at_ 1 0 0, 10), (at_ 0 1 0, 10), (at_ 0 0 1, 10), (at_ (-1) 0 0, 0), (at_ 0 (-1) 0, 0), (at_ 0 0 (-1), 0), (at_ 1 1 0, 20)].map
         fun (n, d) => (Surf.plane n d, false)) (some ⟨(0, 0, 0), (10, 10, 10)⟩)).sharply 1 fun _ => false, n 1728),
   ("a cone that widens", .ok (frustum (at_ 0 0 0) (at_ 0 0 3) 1 2), n 7 * π),
   ("a cone that does neither", .ok (frustum (at_ 0 0 0) (at_ 0 0 3) 2 2), n 12 * π),
   -- The two discs, about (1, 1) and (2, 2) in a section 4 wide, cross above the face between them.
   ("two edges of a face rounded by radii that together are wider than it",
     (b 0 0 0 4 6 4).rounded fun p => if p.z == 4 && p.x == 4 then some 3 else if p.z == 4 && p.x == 0 then some 2 else none,
     n 33 - Val.ofSurd (ratio 3 2 * root 23) + n 27 * Val.acos (ratio 7 12 - ratio 1 12 * root 23) +
       n 12 * Val.acos (ratio (-3) 8 + ratio 1 8 * root 23)),
   -- What is left of the cube of side 6 at the corner is an eighth of a ball, and three rods of a quarter disc, 4 long.
   ("the three edges at a cube's corner, rounded by more than half of each",
     (b 0 0 0 10 10 10).rounded fun p => if [p.x == 10, p.y == 10, p.z == 10].count true == 2 then some 6 else none,
     n 352 + n 144 * π),
   -- The strip x + z = 19 has no room for the ball, which rolls from the top onto the side. The rod beyond the strip
   -- touches nothing.
   ("a round across a narrow strip, with a rod beside the strip",
     narrowed.rounded stripRounds, n 960 + n 10 * π + n (4 / 25)),
   -- The sides of the slot, run on below its floor, meet under the block.
   ("a round across the floor of a slot, near the foot of the block",
     (b 0 0 1 20 10 8 \ wedged 40 (-40) (-1) 9 (-2) 11 1).rounded fun p => if p.z == 2 && p.y == 5 then some 2 else none,
     n 1400 - n 20 * π + n 20 * Val.acos (ratio 15 17)),
   ("a round across the top of a ridge, under a slab",
     (wedged 48 (-32) 1 6 0 10 0 ∪ b 0 0 7 20 10 12).rounded fun p => if p.z == 6 && p.y == 5 then some 2 else none,
     n 1000 + n 20 * π - n 20 * Val.acos (ratio 15 17)),
   ("an outline that repeats a point, drawn up", .ok (extrude [(0, 0), (1, 0), (0, 1), (0, 0)] 0 1), n (1 / 2)),
   ("an outline that repeats a point, turned", .ok (revolve [(1, 0), (2, 0), (2, 0), (2, 1), (1, 1)]), n 3 * π),
   -- The ball is wider than the step's front is high, so it rides the step's foot: it touches the top √3 back from the
   -- front, and takes away the triangle of sides √3 and 1 less the part of its disc beyond the chord of 60°.
   ("a round wider than its step's front, riding the step's foot",
     filleted (b 0 0 0 20 10 5 ∪ b 0 0 5 10 10 6) (fun p => p.x == 10 && p.z == 6) 2,
     n 1100 - Val.ofSurd (15 * root 3) + n (20 / 3) * π),
   -- The second ball keeps to the front's plane past where the first round ends the front, 1 above the foot, and the two
   -- rounds cut the slab back along a crease halfway up, each to its own disc.
   ("a slab's top and foot rounded in turn, more than half its height each", do
      filleted (← filleted (b 0 0 0 10 10 4) (fun p => p.x == 10 && p.z == 4) 3) (fun p => p.x == 10 && p.z == 0) 3,
     n 280 - Val.ofSurd (20 * root 2) + n 90 * Val.acos (ratio 1 3)),
   -- The ball is wider than the step's front is high, so it rides the front's top edge: its centre is √5 out from the
   -- front and 3 above the foot, and it fills the rectangle of sides √5 and 1 beside the front less its disc.
   ("a foot rounded higher than its step, riding the step's top edge",
     filleted (b 0 0 0 20 10 5 ∪ b 0 0 5 10 10 6) (fun p => p.x == 10 && p.z == 5) 3,
     n 1100 + Val.ofSurd (20 * root 5) - n 45 * Val.acos (ratio 2 3)),
   -- The same, the other way round: the step faces the other way along `x`, so that the ball rides its foot from the
   -- other side.
   ("a round wider than its step's front, riding the step's foot, the step turned the other way",
     filleted (b 0 0 0 20 10 5 ∪ b 10 0 5 20 10 6) (fun p => p.x == 10 && p.z == 6) 2,
     n 1100 - Val.ofSurd (15 * root 3) + n (20 / 3) * π),
   -- A wall 2 thick and 3 high on a plate, its foot rounded by 4: the ball rides the wall's top edge, √15 out from the
   -- wall and 4 above the plate. The plate's top runs on past the wall's other side, where the mirror image of the ball
   -- about the wall's face would touch it, as far from the foot.
   ("a thin wall's foot rounded wider than the wall is high",
     filleted (b (-10) 0 0 10 10 2 ∪ b (-1) 0 2 1 10 5) (fun p => p.x == 1 && p.z == 2) 4,
     n 460 + Val.ofSurd (35 * root 15) - n 80 * Val.acos (ratio 1 4)),
   -- The same about a post of radius 2 and height 3, rounded by 5: the ball rides the post's rim, √21 out from it.
   ("a post's foot rounded wider than the post is high",
     filleted (b (-10) (-10) 0 10 10 2 ∪ c 0 0 0 0 0 5 2) (fun p => p.z == 2 && (p.x * p.x + p.y * p.y - 4).isZero) 5,
     n 800 + Val.ofSurd (153 + 16 * root 21) * π - Val.ofSurd (50 + 25 * root 21) * π * Val.acos (ratio 2 5)),
   -- A wall whose sides lean out by 1/2 over its height of 3: the ball rides the wall's top edge, √15 out from it, and
   -- its mirror image about the plumb line there is the nearer to the foot.
   ("a leaning wall's foot rounded wider than the wall is high",
     filleted (b (-10) 0 0 10 2 10 ∪ extrude [(-1, 2), (1, 2), (3 / 2, 5), (-3 / 2, 5)] 0 10) (fun p => p.x == 1 && p.y == 2) 4,
     n (965 / 2) + Val.ofSurd (35 * root 15) - n 80 * Val.acos (ratio 1 4)),
   -- A wall standing on a drum of radius 10, one face through the drum's axis: the ball rides that face's top edge, at
   -- `(0, 13)`, and its centre lies 15 from the axis, at `(-√15939, 369) / 26`, where it touches the drum two thirds of
   -- the way out. Its mirror image about the face would touch the drum beyond the wall's other face. The value is that
   -- of the drum and the wall united with the block from the face to that touch less the drum and the ball.
   ("a wall's foot on a drum rounded wider than the wall is high",
     filleted (c 0 0 0 0 10 0 10 ∪ b 0 0 5 2 10 13) (fun p => p.x == 0 && p.z == 10) 5,
     n 260 - Val.ofSurd (40 * root 6) + Val.ofSurd (15 / 2 * root 1771) + n 1000 * π - n 125 * Val.acos (ratio 27 50) -
       n 500 * Val.acos (123 / 325 * root 6 - 1 / 650 * root 1771)),
   -- A wall 3 high that then leans back, on a floor 7/2 wide that then slopes down, its foot rounded by 4: the ball
   -- touches the leaning face just above the wall and rides the floor's end, at `(7/2, 0)`. The value is that of the
   -- solid united with the outline from the foot to both touches less the ball.
   ("a foot rounded past both its faces' ends, touching the face beyond the one and riding the end of the other",
     filleted (extrude [(-3, -5), (19 / 2, -5), (19 / 2, -2), (7 / 2, 0), (0, 0), (0, 3), (-1, 13), (-3, 13)] 0 10)
       (fun p => p.x == 0 && p.y == 0) 4,
     n (182695 / 202) + Val.ofSurd ((2560 / 101 + 320 / 101 * root 101) * (root 101 - 4).root?.getD 0) -
       n 80 * Val.acos (1 - 8 / 101 * root 101)),
   -- A wall 1 thick and 3 high on a ledge 1 wide, its foot rounded by 4: the ball rides the ledge's end, at `(1, 2)`, and
   -- touches the wall √7 above the ledge, short of the wall's top, which it would have to ride were the ledge wide.
   ("a wall's foot on a narrow ledge rounded wider than the ledge, touching the wall below its top",
     filleted (b (-10) 0 0 1 10 2 ∪ b (-1) 0 2 0 10 5) (fun p => p.x == 0 && p.z == 2) 4,
     n 250 + Val.ofSurd (25 * root 7) - n 80 * Val.acos (ratio 3 4)),
   -- The same with a wall 1 high, rounded by 3: the ball rides both the wall's top edge and the ledge's end, its centre
   -- beyond the line between them from the foot, and fills the triangle between them less its disc.
   ("a wall's foot on a narrow ledge rounded wider than both, riding the wall's top and the ledge's end",
     filleted (b (-10) 0 0 1 10 2 ∪ b (-1) 0 2 0 10 3) (fun p => p.x == 0 && p.z == 2) 3,
     n 235 + Val.ofSurd (5 * root 17) - n 45 * Val.acos (ratio 8 9)),
   -- A wall 2 high on a drum of radius 10 that is cut off 11/4 beside it, its foot rounded by 4: the ball rides the
   -- wall's top edge and touches the drum short of where it is cut off, which it would roll past were the wall high.
   -- Its centre is at `(√55/2, 27/2)`. The value is that of the solid united with the block from the wall to that touch
   -- less the drum and the ball.
   ("a wall's foot on a drum cut off beside it rounded wider than the wall is high, touching the drum",
     filleted ((c 0 0 0 0 10 0 10 ∩ block (vec (-20) 0 (-20)) (vec (11 / 4) 10 20)) ∪ b (-2) 0 5 0 10 12)
       (fun p => p.x == 0 && p.z == 10) 4,
     n 240 - Val.ofSurd (40 * root 6) + Val.ofSurd (30 * root 55 + 55 / 8 * root 1479) + n 500 * π -
       n 80 * Val.acos (ratio 17 28) + n 500 * Val.acos (11 / 200 + 3 / 100 * root 986) +
       n 500 * Val.acos (11 / 1120 * root 55 + 27 / 1120 * root 1479)),
   -- A ring of radii 4 and 1, `2 π² R r² = 8 π²` whole. Its crossings with a cylinder about its axis, with a plane
   -- through its axis, and with a plane or cylinders that only touch it are circles or points, and stay exact.
   ("a ring within a bar about its axis as wide as its middle",
     .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ Solid.cylinder (vec 0 0 (-2)) (vec 0 0 2) 4), n 4 * π * π - Val.ofSurd (ratio 4 3) * π),
   ("half a ring, cut through its axis", .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 0), n 4 * π * π),
   ("a ring within a half-space whose plane touches it", .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 5),
     n 8 * π * π),
   ("a ring less a bar beside it that touches it outside",
     .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1 \ Solid.cylinder (vec 8 0 (-2)) (vec 8 0 2) 3), n 8 * π * π),
   ("a ring less a bar in its hole that touches it inside",
     .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1 \ Solid.cylinder (vec 1 0 (-2)) (vec 1 0 2) 2), n 8 * π * π),
   -- A point that repeats the one before it is left out, so the corner it hides turns as it should.
   ("an L with its inner corner given twice", .ok (extrude [p 0 0, p 2 0, p 2 1, p 1 1, p 1 1, p 1 2, p 0 2] 0 1), n 3),
   ("an L with its inner corner given twice, turned", .ok (revolve [p 0 0, p 2 0, p 2 1, p 1 1, p 1 1, p 1 2, p 0 2]), n 5 * π),
   ("a star of four points with its inner corners each given twice",
     .ok (extrude [p 4 0, (ratio 1 2, ratio 1 2), (ratio 1 2, ratio 1 2), p 0 4, (ratio (-1) 2, ratio 1 2),
       (ratio (-1) 2, ratio 1 2), p (-4) 0, (ratio (-1) 2, ratio (-1) 2), (ratio (-1) 2, ratio (-1) 2), p 0 (-4),
       (ratio 1 2, ratio (-1) 2), (ratio 1 2, ratio (-1) 2)] 0 1), n 8),
   ("a lemon of a circular arc to the axis, turned", revolvePath (p 0 (-1)) [.arc (p (-1) 0) true (p 0 1), .to (p 0 (-1))],
     n (10 / 3) * π - π * π),
   ("an apple of a circular arc to the axis, turned", revolvePath (p 0 (-1)) [.arc (p 1 0) true (p 0 1), .to (p 0 (-1))],
     n (10 / 3) * π + n 3 * π * π),
   ("a conic arc from the axis back to it, drawn up", .ok (extrudePath (p 0 (-1)) [.bend (p 2 0) (ratio 1 4) (p 0 1), .to (p 0 (-1))] 0 1),
     n (-2 / 3) + Val.ofSurd (ratio 8 27 * root 3) * π),
   -- Its corners enclose nothing, and do not tell which way it turns.
   ("a whole circle drawn clockwise", .ok (extrudePath (p 1 0) [.arc o false (p 1 0)] 0 1), π),
   ("a whole circle drawn clockwise, turned", revolvePath (p 2 0) [.arc (p 3 0) false (p 2 0)], n 6 * π * π),
   ("a torus as a turned conic", .ok (prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, -4, 0, 3⟩, false)] none), n 4 * π * π),
   ("an ellipsoid of semi-axes 1, 2 and 3", .ok (prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3), false)] none), n 8 * π),
   ("a conic arc off the axis, turned", revolvePath (p 1 (-1)) [.bend (p 3 0) (ratio 1 4) (p 1 1), .to (p 1 (-1))],
     n (4 / 3) * π + Val.ofSurd (ratio 16 81 * root 3) * π * π),
   ("a conic arc off the axis between sides from the axis, turned",
     revolvePath (p 0 (-1)) [.to (p 1 (-1)), .bend (p 2 0) (ratio 1 4) (p 1 1), .to (p 0 1), .to (p 0 (-1))],
     n 2 * π + Val.ofSurd (ratio 16 81 * root 3) * π * π),
   -- A turned circle through its axis, and a block that stays clear of it, or within it.
   ("a block less a turned circle through its axis that it does not meet",
     .ok (b 10 10 10 11 11 11 \ prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, -1, 0, -1⟩, false)] none), n 1),
   ("a block within a turned circle through its axis, and that turned circle",
     .ok (block (vec 0 0 0) (vec (ratio 1 4) (ratio 1 4) (ratio 1 4)) ∩
       prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, -1, 0, -1⟩, false)] none), n (1 / 64)),
   -- Its face runs between two rims and stays clear of the axis.
   ("a turned circle through its axis, between two planes",
     .ok (prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, -1, 0, -1⟩, false)] none \
       (halfSpace (vec 0 0 (-1)) (ratio (-1) 2) ∪ halfSpace (vec 0 0 1) (ratio (-1) 2))),
     n (23 / 12) * π + n (5 / 8) * π * Val.acos (ratio 3 5)),
   -- The circle's centre is past the axis, so the face is on its smaller part, a lemon's.
   ("a lemon as a turned circle, between two planes that cut off its tips",
     .ok (prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, 6, 0, -16⟩, false)] (some ⟨(-3, -3, -5), (3, 3, 5)⟩) ∩
       halfSpace (vec 0 0 1) 3 ∩ halfSpace (vec 0 0 (-1)) 3), n 114 * π - n 150 * π * Val.acos (ratio 4 5)),
   -- Outlines past the axis, cut at it: a convex part wholly past the axis bounds nothing there and is left out.
   ("an outline across the axis with a step past it, cut at the axis and turned",
     .ok (revolveCut [p 1 0, p 1 2, p (-3) 2, p (-3) 1, p (-2) 1, p (-2) 0]), n 2 * π),
   ("an outline across the axis with a step past it below, cut at the axis and turned",
     .ok (revolveCut [p (-3) 0, p 1 0, p 1 1, p (-2) 1, p (-2) 2, p (-3) 2]), π),
   -- Hulls of points that span a solid keep their values.
   ("the hull of the corners of a tetrahedron", .ok (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1]), n (1 / 6)),
   ("a unit square slid off its plane", .ok (slidHull [at_ 0 0 0, at_ 1 0 0, at_ 1 1 0, at_ 0 1 0] (at_ 0 0 1)), n 1),
   ("the hull of the corners of a tetrahedron a millionth high",
     .ok (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, vec 0 0 (ratio 1 1000000)]), n (1 / 6000000)),
   -- Recipes without boxes whose sides give them an end keep their values.
   ("a tetrahedron of four half-spaces", .ok halvesTetra, n (1 / 6)),
   ("two tetrahedra of half-spaces joined at a face", .ok (halvesTetra ∪ halvesTetra'), n (1 / 3)),
   ("a cylinder cut by two planes, in a part with no box", .ok cappedBare, π),
   ("a ball in a part with no box", .ok (prim [(.sphere (at_ 0 0 0) 1, false)] none), n (4 / 3) * π),
   ("a block under two roofs that meet in a valley", .ok valley, n (5000 / 3)),
   ("a block under two roofs that meet in a valley, its corner cut off",
     .ok (valley ∩ halfSpace (at_ (-1) (-1) 0) (-1)), n (19909 / 12)),
   ("a paraboloid with its top moved down, rebuilt with no box", (quadric 0 1 0 0 2).edited (topScaled (ratio 1 2)),
     n (1 / 2) * π),
   ("a hyperboloid of one sheet with its top moved to its waist, rebuilt with no box",
     (quadric 1 0 1 (-1) 1).edited (topScaled 0), n (4 / 3) * π),
   ("a paraboloid cut across its axis, boxed from its boundary",
     boxed [(paraboloid, false), (.plane (at_ 0 0 1) 1, false)], n (1 / 2) * π),
   ("a paraboloid about an axis pointing down, cut across it", .ok (cutOnce (paraboloid true) (at_ 0 0 (-1)) 1),
     n (1 / 2) * π),
   ("a cone cut across its axis, in a part with no box", .ok (cutOnce (.cone (at_ 0 0 0) (at_ 0 0 1) 1) (at_ 0 0 1) 1),
     n (1 / 3) * π),
   ("a turned parabola cut across its axis, outside a cylinder, in a part with no box",
     .ok (prim [(turnedParabola, false), (.plane (at_ 0 0 1) 6, false), (.cyl (at_ 0 0 0) (at_ 0 0 1) 1, true)] none),
     n (35 / 6) * π),
   ("the solid under a saddle over a square, above its floor, in parts with no box",
     .ok (planesOnly [(1, 0, 0, 10), (-1, 0, 0, 0), (0, 1, 0, 10), (0, -1, 0, 0), (0, 0, -1, 0)] ∩
       prim [(.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1), false)] none), n 2500),
   ("the solid under a saddle over a square, rebuilt from its faces with no box",
     do described (← BrepBench.fill.coons_patch_of_four_lines.solid ()), n 750),
   ("a cylinder outside a hyperboloid of one sheet, in a part with no box",
     .ok (prim [(.cyl (at_ 0 0 0) (at_ 0 0 1) 4, false), (.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 1, true)] none),
     Val.ofSurd (4 * root 3) * π),
   ("an outline that a parabola is cut into, turned, edited without a change",
     do (← revolvePath (10, 0) [.to (20, 0), .to (20, 5), .bend (15, 0) 1 (10, 5)]).edited fun s => .ok (some s),
     n 1000 * π),
   -- A flat part turned sweeps a solid: the square, from 1 to 2 out, sweeps a quarter or a half of a ring of area 3π.
   -- An edge or a face of each of these lies on the axis.
   ("a block turned whole about one of its edges", (b 0 0 0 1 1 1).spin (at_ 0 0 0) (at_ 0 0 1), n 2 * π),
   ("a block turned whole about a line in one of its faces", (b 0 (-1) 0 1 1 1).spin (at_ 0 0 0) (at_ 0 0 1), n 2 * π),
   ("a wedge turned whole about its sharp edge",
     (extrude [(0, 0), (2, 0), (2, 1)] 0 1).spin (at_ 0 0 0) (at_ 0 0 1), n 5 * π),
   ("a cube's corner turned whole about one of its edges",
     (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1]).spin (at_ 0 0 0) (at_ 0 0 1), n (1 / 3) * π),
   ("a block turned a quarter about one of its edges", (b 0 0 0 1 1 1).turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (0, 1),
     n 1 + n (1 / 2) * π),
   ("a block turned a quarter about a line in one of its faces",
     (b 0 (-1) 0 1 1 1).turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (0, 1), n 1 + π),
   ("a block turned a half about one of its edges", (b 0 0 0 1 1 1).turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (-1, 0),
     n 1 + π),
   ("a flat triangle turned a quarter about one of its edges", flatTriangle.turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (0, 1),
     n (1 / 12) * π),
   ("a square turned a quarter about an axis in its plane", flatSquare.turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (0, 1),
     n (3 / 4) * π),
   ("a square turned a half about an axis in its plane", flatSquare.turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (-1, 0),
     n (3 / 2) * π),
   ("a square turned a quarter about an axis parallel to it, a unit away",
     flatSquare'.turn (at_ 0 0 0) (at_ 0 0 1) (1, 0) (0, 1), n (1 / 4) * π),
   -- A part without end that `boxed` makes has no box, so what a block cuts from it is measured whole.
   ("a cylinder with one end, cut by a block", do return (← cupOpen) ∩ b (-5) (-5) 0 5 5 10, n 10 * π),
   ("a block cut by a cylinder with one end", do return b (-5) (-5) 0 5 5 10 ∩ (← cupOpen), n 10 * π),
   ("a block cut by the outside of a ball", do return b (-2) (-2) (-2) 2 2 2 ∩ (← outsideBall), n 64 - n (4 / 3) * π),
   ("the outside of a ball cut by a block", do return (← outsideBall) ∩ b (-2) (-2) (-2) 2 2 2, n 64 - n (4 / 3) * π),
   -- Parts that `boxed` gives a box keep their values.
   ("the unit cube of six half-spaces, boxed", cubeBoxed, n 1),
   -- Parts where half-spaces cut off a cone, a quadric, a cubic cylinder or a turned cubic have an end without a box.
   ("a cone below z = 1, in a part with no box",
     .ok (prim [(.cone (at_ 0 0 0) (at_ 0 0 1) 1, false), (.plane (at_ 0 0 1) 1, false)] none), n (1 / 3) * π),
   -- Its base is the ellipse where the plane `2 z - x = 1` cuts the cone, of area `π √5 / (3 √3)`, `1 / √5` from
   -- the apex.
   ("a cone cut aslant, in a part with no box",
     .ok (prim [(.cone (at_ 0 0 0) (at_ 0 0 1) 1, false), (.plane (at_ (-1) 0 2) 1, false)] none),
     n (1 / 27) * Val.ofSurd (root 3) * π),
   ("a paraboloid below z = 4, in a part with no box",
     .ok (prim [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 1 0, false), (.plane (at_ 0 0 1) 4, false)] none), n 8 * π),
   ("the spire of the bench, in parts with no box", spireBare, n (329832 / 35)),
   ("the dome of the bench, in a part with no box", domeBare false, n (27459 / 35) * π),
   -- Quadrics that open, cut across their axis, have an end.
   ("a paraboloid with its top moved down, edited", (quadric 0 1 0 0 2).edited (moveTop 1), n (1 / 2) * π),
   ("a hyperboloid with its top moved down, edited", (quadric 1 0 1 (-1) 1).edited (moveTop 0), n (4 / 3) * π),
   -- A spheroid's parallel closes by itself. By Steiner's formula, the solid within `r` of a convex one is
   -- `V + S r + M r² + 4/3 π r³`.
   ("the unit ball grown by a half as a spheroid's parallel, with a box given",
     .ok (prim [(.husk (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1) false (1 / 2), false)]
       (some ⟨(-2, -2, -2), (2, 2, 2)⟩)),
     n (9 / 2) * π),
   ("a spheroid of semi-axes 2, 2 and 1 grown by 1, boxed", huskBoxed,
     n (50 / 3) * π + n (8 / 9) * Val.ofSurd (root 3) * π * π +
       n (4 / 3) * Val.ofSurd (root 3) * π * Val.acosh 2)] ++
  pathChecks ++ shellChecks ++
  closingParts.flatMap fun (name, s, v) =>
    [(name ++ ", boxed", s, v),
     (name ++ ", united with a block apart from it", do return b 20 20 20 21 21 21 ∪ (← s), n 1 + v)]

/-! ### Where a chamfer or a round along an edge ends -/

/-- Whether `p` is on the upright line through `(x, y)`. -/
def upright (x y : Surd) (p : P3) : Bool := p.x == x && p.y == y
/-- A block under a top as high as the greatest, over the lists in `l`, of the least of `10 + a x + b y` for the `(a, b)`
in the list. -/
def under (l : List (List (Surd × Surd))) : Solid := block (vec 0 0 0) (vec 10 10 20) ∩
  unions (l.map fun l => prim (l.map fun (a, b) => (.plane (vec (-a) (-b) 1) 10, false)) none)
/-- A floor `y ≤ 0`, and on it a wall `x ≤ 0` that from `y = 1` up curves back as a hollow of radius 5 about `(4, 4)`,
all of height `h` and under the slope `80 / k x + 20 / k y + z ≤ t`. A round of 4 at the wall's foot, about `(3, 4)`,
touches the hollow at `(-1, 4)`. -/
def hollowWall (h k t : Surd) : Solid := ((block (vec (-6) (-2) 0) (vec 6 0 h) ∪
  (block (vec (-6) 0 0) (vec 0 8 h) \ Solid.cylinder (vec 4 4 0) (vec 4 4 h) 5))) ∩ halfSpace (vec (80 / k) (20 / k) 1) t
/-- A drum of radius 10 and height 4, and its top rim. -/
def lowDrum : Solid := Solid.cylinder (vec 0 0 0) (vec 0 0 4) 10
def lowRim (p : P3) : Bool := p.z == 4 && p.x * p.x + p.y * p.y == 100
/-- A wall whose foot is at the origin, on a floor that rises for a short way, to the right for `m = 1` and to the left
for `m = -1`. -/
def risingFloor (m : Surd) : Solid :=
  extrude [(-9 * m, -12), (9 * m, -12), (9 * m, ratio 1 2), (3 * m, ratio 1 2), (0, 0), (0, 6), (-9 * m, 6)] 0 1
/-- A wall that leans back, whose foot at the origin is 2 from a ledge's end. Its outline is given from its `k`-th corner
on: the order in which the foot's two faces are taken depends on it. -/
def leaningWall (k : Nat) : Solid :=
  let l : List (Surd × Surd) := [(-10, -2), (2, -2), (2, 0), (0, 0), (ratio (-1) 2, 3), (ratio (-3) 2, 3), (-1, 0), (-10, 0)]
  extrude (l.drop k ++ l.take k) 0 1
/-- A wall's foot at the origin, on a ledge 1 wide and 1 above the next floor. -/
def lowLedge : Solid := extrude [(-9, -12), (9, -12), (9, -1), (1, -1), (1, 0), (0, 0), (0, 2), (-1, ratio 5 2), (-9, ratio 5 2)] 0 1

/-- A hollow 10 deep with a lip 1 high along one side, over the floor that the lip stands on: the edge at (10, 6) over the lip, and a
part that holds what stands on the hollow's far side in the way of a round there. -/
def lipped : Solid := block (vec (-5) (-5) 0) (vec 25 11 10) \ (block (vec 0 0 (-1)) (vec 20 5 11) ∪ block (vec 0 5 (-1)) (vec 10 6 11))
def lipFloor : Solid := block (vec 0 (-1) 0) (vec 20 5 10)
/-- A block of side 10 with a groove 5 deep, `w` wide from x = 4 on. -/
def groove (w : Surd) : Solid := block (vec 0 0 0) (vec 10 10 10) \ block (vec 4 (-1) 5) (vec (4 + w) 11 11)
/-- A floor `y ≤ 0`, on it a wall `x ≤ 0` that is `h` high, and one that is `h` high at its lower end and `h + 3` at the other. -/
def floorLow : Solid := block (vec (-5) (-6) 0) (vec 9 0 10)
def lowWall (h : Surd) : Solid := floorLow ∪ block (vec (-5) (-1) 0) (vec 0 h 10)
def risingWall (h : Surd) : Solid := floorLow ∪ (block (vec (-5) (-1) 0) (vec 0 20 10) ∩ halfSpace (vec 0 10 (-3)) (10 * h))
/-- A block whose top rises from the edge at the origin. -/
def rising : Solid := block (vec 0 0 0) (vec 10 10 40) ∩ halfSpace (vec (-1) 0 1) 10
/-- A plate with a boss on it, whose sloping top is 1/2 above the plate at its lowest, and the boss's foot. -/
def slopedBoss : Solid := block (vec 0 0 0) (vec 10 10 4) ∪ (Solid.cylinder (vec 5 5 0) (vec 5 5 12) 3 ∩ halfSpace (vec 2 0 2) 25)
def bossFoot (p : P3) : Bool := p.z == 4 && (p.x - 5) * (p.x - 5) + (p.y - 5) * (p.y - 5) == 9

/-- A plate 40 by 40 by 10, whose top falls by `t` along y, with a boss of radius 2 at its corner, which ends 5 above. -/
def bossedCorner (t : Surd) : Solid :=
  (block (vec 0 0 0) (vec 40 40 10) ∩ halfSpace (vec 0 t 1) 10) ∪ Solid.cylinder (vec 3 3 5) (vec 3 3 15) 2
/-- A pipe of radius 10 on a flange of radius 30, which is 5 thick. -/
def flanged : Solid := Solid.cylinder (vec 0 0 0) (vec 0 0 5) 30 ∪ Solid.cylinder (vec 0 0 0) (vec 0 0 30) 10
def pipeFoot (p : P3) : Bool := p.z == 5 && p.x * p.x + p.y * p.y == 100
/-- A block with a hole of three corners through it, one of which touches the block's upper edge at x = 10, at y = 8. One
of the walls that meet there is square to that edge. -/
def cornerHole : Solid := block (vec 0 0 0) (vec 10 20 10) \
  (halfSpace (vec 0 (-1) 0) (-8) ∩ halfSpace (vec 1 1 0) 18 ∩ halfSpace (vec (-1) 0 0) (-5))
/-- A plate 40 by 40 by 10. -/
def slab40 : Solid := block (vec 0 0 0) (vec 40 40 10)
/-- A bar with a neighbour `d` long in line with it, whose top is 1/2 lower, and the bar's upper edge. -/
def lowNeighbour (d : Surd) : Solid := block (vec 0 0 0) (vec 10 10 10) ∪ block (vec 10 0 0) (vec (10 + d) 10 (ratio 19 2))
def barEdge (p : P3) : Bool := p == vec 5 0 10
/-- The front half of a disc of radius 5 and height 4, and the arc of its upper rim. -/
def halfDrum : Solid := Solid.cylinder (vec 0 0 0) (vec 0 0 4) 5 ∩ halfSpace (vec 0 (-1) 0) 0
def drumRim (r h : Surd) (p : P3) : Bool := p.z == h && p.x * p.x + p.y * p.y == r * r
/-- A block with a pocket and a pin on the pocket's front wall. -/
def pinnedPocket : Solid := (block (vec 0 0 0) (vec 10 10 10) \ block (vec 1 1 5) (vec 9 9 11)) ∪
  Solid.cylinder (vec 5 (ratio 1 2) 9) (vec 5 4 9) (ratio 1 2)

/-- Chamfers and rounds along edges that end where faces meet in a valley, a ridge or a smooth seam, or that roll on past
the edge's own faces, with their volumes worked out by hand: that of the solid less, or with, the integral over the
cross-section of how far the solid goes on there. -/
def edgeEnds : List (String × Res Solid × Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let r := Val.ofSurd
  let π := Val.pi
  let flat := fun (_ : Surf) => false
  let foot := upright 0 0
  let one := Bevel.two 1 1
  let up := fun (p : P3) => foot p && p.z.sign > 0
  let plate := block (vec (-10) (-10) (-10)) (vec 10 10 10)
  let roof := halfSpace (vec (ratio (-1) 2) (ratio 1 2) 1) 0 ∩ halfSpace (vec (ratio 1 2) (ratio (-1) 2) 1) 0
  let ell := extrude [(0, 0), (10, 0), (10, 4), (4, 4), (4, 10), (0, 10)] 0 20 ∩
    (halfSpace (vec (ratio (-1) 2) (ratio 1 2) 1) 15 ∪ halfSpace (vec (ratio 1 2) (ratio (-1) 2) 1) 15)
  let notched := valley \ (halfSpace (vec (ratio (-1) 2) (ratio 1 2) 1) 2 ∩ halfSpace (vec (ratio 1 2) (ratio (-1) 2) 1) 2)
  let barrel := prim [(.cyl (vec 0 0 0) (vec 1 1 0) 100, false)] none
  let vault := block (vec 0 0 0) (vec 10 10 20) ∩ (barrel ∪ halfSpace (vec 1 (-1) 1) 10)
  -- Flat for `x ≤ y`, and beyond along a cylinder that touches the flat top there.
  let seam := block (vec 0 0 0) (vec 10 10 20) ∩ ((halfSpace (vec 0 0 1) 10 ∩ halfSpace (vec 1 (-1) 0) 0) ∪
    (barrel ∩ halfSpace (vec (-1) 1 0) 0))
  let mouth := lowDrum ∩ (halfSpace (vec 1 1 0) 2 ∪ halfSpace (vec 1 (-1) 0) 2)
  let half := lowDrum \ (halfSpace (vec (-1) 0 0) 0 ∩ halfSpace (vec 0 (-1) 0) 3)
  let slab := lowDrum ∩ halfSpace (vec 1 0 0) 5 ∩ halfSpace (vec (-1) 0 0) 6
  let leant := n (987 / 37) + r (ratio 36 37 * root 2 + ratio 9 37 * root 74) * r ((root 37 - 2).root?.getD 0) -
    n (9 / 2) * Val.acos (1 - ratio 4 37 * root 37)
  let rested := n (549 / 2) + r (ratio 31 8 * root 319) - n 50 * Val.acos (ratio 9 20)
  let tip := n (65240 / 3) + n 80 * π + n 1250 * Val.acos (ratio 4 5)
  let bored := Solid.cylinder (vec 0 0 0) (vec 0 0 400) 5
  let cut := halfSpace (vec 0 1 0) 3
  let steep := halfSpace (vec (-30) (-10) 1) 200
  [("a chamfer that ends in a valley", valley.bevelled foot flat one, n (19909 / 12)),
   ("a round that ends in a valley", valley.filleted foot 2, n (4808 / 3) + r (ratio 8 3 * root 2) + n 15 * π),
   ("a wide round that ends in a valley", valley.filleted foot 7, n (4561 / 6) + r (ratio 343 3 * root 2) + n (735 / 4) * π),
   ("a chamfer from a valley to a notch", notched.bevelled foot flat one, n (4772 / 3)),
   ("a chamfer that ends under a ridge beside a slope",
     (under [[(0, 1), (1, 0)], [(ratio 1 4, ratio 1 4)]]).bevelled foot flat one, n (195265 / 144)),
   ("a chamfer that ends under a level top and a ridge over it",
     (under [[(0, 0)], [(2, -1), (-1, 2)]]).bevelled foot flat one, n (41819 / 36)),
   ("a chamfer of a post that stands on a ridge",
     ((plate ∩ roof) ∪ block (vec 0 0 (-5)) (vec 5 5 20)).bevelled up flat one, n (38129 / 12)),
   ("a filled corner that ends in a valley", ell.bevelled (upright 4 4) flat one, n (4393 / 4)),
   ("a chamfer that ends in a valley between a cylinder and a plane", vault.bevelled foot flat one,
     n (1323 / 4) + r (ratio 1250 3 * root 2 - ratio 401 24 * root 398) + n 125 * r (root 2) * π -
       n 25 * r (root 2) * Val.acos (ratio 1 20 * root 398)),
   ("a chamfer that ends at a cylinder running on smoothly into a plane", seam.bevelled foot flat (.two 3 1),
     n (3865 / 12) + r (ratio 1250 3 * root 2 - ratio 401 16 * root 398) + n 125 * r (root 2) * π -
       n (75 / 2) * r (root 2) * Val.acos (ratio 1 20 * root 398)),
   -- Its end is an end of two hyperbolas too, which the point picks neither of.
   ("a chamfer that ends under a cone",
     (block (vec 0 0 0) (vec 10 10 40) ∩ prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none).bevelled foot flat one,
     n 2985 - r (125 * root 2 + ratio 49 6 * root 41) - r (ratio 243 8 * root 2) * Val.acosh (ratio 83 81) -
       n (125 / 3) * Val.acosh (ratio 4 5 + ratio 1 5 * root 82) - n (125 / 3) * Val.acosh 3),
   ("a drum's rim chamfered up to a mouth off its axis", mouth.bevelled lowRim flat one,
     n (382 / 3) - r (6 * root 158) + n (1171 / 3) * π -
       n (950 / 3) * Val.acos (ratio 7 25) + n (243 / 2) * Val.acos (ratio 2 81 * root 158) -
       r (ratio 2 3 * root 2) * Val.acosh (45 - ratio 7 2 * root 158)),
   ("a drum's rim chamfered from a mouth's one side to the other, one square to it", half.bevelled lowRim flat one,
     r (54 * root 2 - ratio 29 2 * root 91) + n (1171 / 6) * π -
       n (243 / 2) * Val.acos (ratio 1 3) + n (950 / 3) * Val.acos (ratio 3 10) +
       n (9 / 2) * Val.acosh (10 - ratio 2 3 * root 182)),
   ("one of a slab's two round rims chamfered", slab.bevelled (fun p => lowRim p && p.y.sign > 0) flat one,
     r (328 + ratio 1025 6 * root 3 - 54 * root 5 - 30 * root 14) - n (243 / 2) * Val.acos (ratio (-10) 27 + ratio 2 27 * root 70) +
       n (1550 / 3) * Val.acos (ratio (-3) 10 + ratio 2 5 * root 3) - n 36 * Val.acosh (ratio 5 2 - ratio 2 3 * root 5) -
       n (125 / 6) * Val.acosh (ratio 18 5 - ratio 2 5 * root 42)),
   -- The round's piece beside the hollow bulges past its corners toward where the slope lets it reach furthest.
   ("a round that rolls onto a hollow and ends at a steep slope", (hollowWall 400 1 300).filleted foot 4, tip),
   ("a round that rolls onto a hollow and ends at a steep slope, turned", do
     let turned ← (hollowWall 400 1 300).placed (vec 0 0 0) (vec (ratio 3 5) (ratio 4 5) 0) (vec (ratio (-4) 5) (ratio 3 5) 0) (vec 0 0 1)
     turned.filleted foot 4, tip),
   -- The slope and the top meet in a ridge through the edge's end, and the top stops the round where that is past the wall.
   ("a round that rolls onto a hollow, out from under the slope that its edge ends at", (hollowWall 40 10 40).filleted foot 4,
     n (138218 / 51) - n 64 * Val.acos (ratio 8 17) - n 320 * Val.acos (ratio 15 17)),
   -- The ball rides the ledge's end, 2 out from the foot, and touches the wall, which leans back.
   ("the foot of a wall that leans back, on a ledge narrower than the round", (leaningWall 0).filleted foot 3, leant),
   ("the foot of a wall that leans back, on a ledge narrower than the round, its outline begun at another corner",
     (leaningWall 5).filleted foot 3, leant),
   -- The ball rides the wall's top edge and rests on the level floor past the rise, whichever face the kernel lists first.
   ("a wall's foot on a floor that rises for a short way", (risingFloor 1).filleted foot 10, rested),
   ("a wall's foot on a floor that rises for a short way, in mirror image", (risingFloor (-1)).filleted foot 10, rested),
   -- The flat face first, and then the cylinder: a side's own arc counts whichever of the two faces it is on.
   ("a round between a flat face and a cylinder, the flat face first", (cut ∩ bored ∩ steep).filleted (upright 4 3) 3,
     n 1410 + n 3085 * π + n 2500 * Val.acos (ratio 4 5)),
   ("a chamfer between a flat face and a cylinder, the flat face first",
     (cut ∩ bored ∩ steep).bevelled (upright 4 3) flat (.two (root 10) (root 10)),
     n 3540 - r (525 * root 10) + n 2500 * π + n 2500 * Val.acos (ratio 4 5))]

/-- Bars 40 long whose walls a change along an outer edge can cut through: an angle iron with legs 40 long and 5 thick, its
like with legs 10 long and 1 thick, a channel with walls 2 thick, and a block with a slot from below that leaves a wall 1
thick. The factor `m` is 1, or -1 for the mirror image in the plane `x = 0`. The edges to change are at `x = 0`. -/
def slab (m x x' y z z' : Surd) : Solid := if m.sign > 0 then block (vec x 0 z) (vec x' y z') else block (vec (-x') 0 z) (vec (-x) y z')
def angleIron (m : Surd) : Solid := slab m 0 40 40 0 5 ∪ slab m 0 5 40 0 40
def thinIron (m : Surd) : Solid := slab m 0 10 10 0 1 ∪ slab m 0 1 10 0 10
def channel (m : Surd) : Solid := slab m 0 20 40 0 2 ∪ slab m 0 2 40 0 20 ∪ slab m 18 20 40 0 20
def slotted (m : Surd) : Solid := slab m 0 10 10 0 10 \ slab m 1 2 10 0 (ratio 17 2)
/-- Solids that a change can cut a part off away from the middle of its edge: an L-shaped plate with a quarter of a post of
radius `r` on its inner corner, where the ball of a round swings, a block with a slanting end, whose hook has its foot
over the end, and the block with a slot, with a pin of its own in the slot. -/
def brick (m x x' y y' z z' : Surd) : Solid :=
  if m.sign > 0 then block (vec x y z) (vec x' y' z') else block (vec (-x') y z) (vec (-x) y' z')
def posted (m r : Surd) : Solid :=
  (brick m 0 20 0 20 0 10 \ brick m 0 10 0 10 0 10) ∪ (Solid.cylinder (vec (m * 10) 10 9) (vec (m * 10) 10 15) r ∩ brick m 10 20 10 20 0 20)
def postRims (m : Surd) (p : P3) : Bool := p == vec (m * 10) 5 10 || p == vec (m * 5) 10 10
def hooked (m : Surd) : Solid :=
  (brick m 0 14 0 10 0 10 ∩ halfSpace (vec m 0 (ratio 1 2)) (ratio 25 2)) ∪
    brick m (ratio 38 5) 10 (-3) (ratio 3 10) (ratio 19 2) (ratio 97 10)
def pinned (m x x' z z' : Surd) : Solid := (brick m 0 10 0 10 0 10 \ brick m 1 2 0 10 0 (ratio 19 2)) ∪ brick m x x' 4 5 z z'
/-- A block with a cavity near its corner at the origin, and a cube with sides from 7/2 to `e` that hangs in the cavity's
corner. -/
def cavityCube (e : Surd) : Solid :=
  let c := ratio 7 2
  (block (vec 0 0 0) (vec 30 30 30) \ block (vec c c c) (vec 20 20 20)) ∪ block (vec c c c) (vec e e e)
def cavityEdges (p : P3) : Bool := p == vec 15 0 0 || p == vec 0 15 0 || p == vec 0 0 15
/-- Changes that cut a solid in two, or cut a part off. -/
def cutThrough : List (String × Res Solid) :=
  let at_ := fun (y z : Surd) (p : P3) => p == vec 0 y z
  let flat := fun (_ : Surf) => false
  [((1 : Surd), ""), (-1, ", mirrored")].flatMap fun (m, more) => [
    ("an angle iron chamfered deeper than its legs are thick", (angleIron m).bevelled (at_ 20 0) flat (.two 12 12)),
    ("the same down to the inner corner", (angleIron m).bevelled (at_ 20 0) flat (.two 10 10)),
    ("the same, wider on one leg", (angleIron m).bevelled (at_ 20 0) flat (.two 8 20)),
    ("the same, wider on the other leg", (angleIron m).bevelled (at_ 20 0) flat (.two 20 8)),
    ("the same, wider towards one end", (angleIron m).bevelledTo (at_ 20 0) flat fun p => if p.y == 0 then .two 11 11 else .two 14 14),
    ("the same, with a conic", (angleIron m).blended (at_ 20 0) flat (.two 24 24) 1),
    ("a thin angle iron rounded", (thinIron m).filleted (at_ 5 0) 5),
    ("the same by `rounded`", (thinIron m).rounded fun p => if at_ 5 0 p then some 5 else none),
    ("a channel chamfered along a lower edge", (channel m).bevelled (at_ 20 0) flat (.two 5 5)),
    ("the same along both lower edges", (channel m).bevelled
      (fun p => p.y == 20 && p.z == 0 && (p.x == 0 || p.x == m * 20)) flat (.two 5 5)),
    ("a block chamfered over a slot from below", (slotted m).bevelled (at_ 5 10) flat (.two 3 3)),
    ("the same, wider towards one end", (slotted m).bevelledTo (at_ 5 10) flat fun p => if p.y == 0 then .two 3 3 else .two 4 4),
    ("a post left loose where a ball swings round an inner corner", (posted m 2).filleted (postRims m) 4),
    ("the same by `rounded`", (posted m 2).rounded fun p => if postRims m p then some 4 else none),
    ("a hook left loose at a slanting end", (hooked m).bevelled (· == vec (m * ratio 15 4) 0 10) flat (.two 1 1)),
    ("a chamfer that takes a loose pin away and parts the wall, so that there are two parts again",
      (pinned m (ratio 11 10) (ratio 7 5) (ratio 43 5) (ratio 46 5)).bevelled (at_ 5 10) flat (.two 3 3))].map
      fun (name, s) => (name ++ more, s)
/-- A disc over a ring groove from below, which leaves a wall 1 thick outside it. -/
def grooved : Solid :=
  Solid.cylinder (vec 0 0 0) (vec 0 0 10) 10 \ (Solid.cylinder (vec 0 0 0) (vec 0 0 (ratio 17 2)) 9 \ Solid.cylinder (vec 0 0 0) (vec 0 0 10) 8)

/-- A plate with a wall on it, whose foot is at x = 5, z = 5, and a hole of radius `r` through the plate, 4 from the wall in its middle. -/
def shelf (r : Surd) : Solid := (block (vec 0 0 0) (vec 20 20 5) ∪ block (vec 0 0 5) (vec 5 20 20)) \
  Solid.cylinder (vec 9 10 (-1)) (vec 9 10 6) r
def wallFoot (p : P3) : Bool := p.x == 5 && p.z == 5

/-- Rounds that are refused for where they end or what their ball runs into, each with its kind and words of its reason. -/
def edgeEndRefusals : List (String × Res Solid × Refusal.Kind × String) :=
  let foot := upright 0 0
  let sloped := block (vec 0 0 0) (vec 10 10 20) ∩ halfSpace (vec 0 (-1) 3) 27
  [("a round that grows along an edge that ends at a slope", sloped.eased foot (fun p => if p.z == 0 then 1 else 2),
     .unsupported, "one that grows along an edge that does not end square to it"),
   ("a wall's foot on a narrow ledge, whose round's ball would reach into the floor below", lowLedge.filleted foot 4,
     .invalid, "runs into another face"),
   ("a round that rolls onto a hollow and ends in a valley",
     (hollowWall 40 10 40 ∩ (halfSpace (vec 8 2 1) 30 ∪ halfSpace (vec 2 8 1) 30)).filleted foot 4,
     .unsupported, s!"a round that rolls on past its edge's faces: {untold}"),
   ("a round that rolls onto a lip, with the corner of a block in its ball's way",
     (lipped ∪ block (vec 6 (-1) 0) (vec (ratio 36 5) (ratio 13 5) 10)).filleted (upright 10 6) 2, .invalid, ballMeets),
   ("a round that rolls onto a lip, with a ball on the floor in its way halfway along",
     (lipped ∪ (lipFloor ∩ ball (vec 8 0 5) 3)).filleted (upright 10 6) 2,
     .invalid, ballMeets),
   ("a round that rolls onto a lip, with a ridge across the floor in its way halfway along",
     (lipped ∪ (lipFloor ∩ halfSpace (vec 0 1 1) 8 ∩ halfSpace (vec 0 1 (-1)) (-2))).filleted (upright 10 6) 2, .invalid, ballMeets),
   ("a conic drawn along an angle iron, just down to its inner corner",
     (angleIron 1).blended (· == vec 0 20 0) (fun _ => false) (.two 20 20) 1, .invalid, loose),
   ("a cube that hung in a cavity's corner, which a ball at the block's corner leaves loose",
     (cavityCube (ratio 9 2)).filleted cavityEdges 10, .unsupported, "which part of a sphere a hole is in is not told"),
   ("a chamfer that ends at a slope, close under a part that hangs over it",
     (rising ∪ block (vec 0 0 (ratio 21 2)) (vec 10 10 21)).bevelled (fun p => foot p && p.z == 5) (fun _ => false)
       (.two 1 1), .undecided, unended),
   ("a chamfer that ends at a slope beside a high pillar",
     (rising ∪ block (vec (ratio 1 2) 0 0) (vec 10 10 400)).bevelled (fun p => foot p && p.z == 5) (fun _ => false) (.two 1 1),
     .undecided, unended),
   ("a second round in a groove as wide as the first", do
     (← (groove 2).filleted (fun p => p.x == 4 && p.z == 5) 2).filleted (fun p => p.x == 6 && p.z == 5) 2, .invalid,
     "there is no room for it between the faces beside its edge"),
   -- The shaft's own face ends at the keyway, 5 above the collar; its ball runs into nothing.
   ("a shaft's foot rounded further up than a keyway in it begins",
     ((Solid.cylinder (vec 0 0 0) (vec 0 0 20) 10 ∪ Solid.cylinder (vec 0 0 (-10)) (vec 0 0 0) 25) \
       block (vec 7 (-2) 5) (vec 11 2 25)).filleted (fun p => p.z == 0 && p.x * p.x + p.y * p.y == 100) 6,
     .invalid, "it does not fit a face beside its edge, at (1120/113, 150/113, 5)"),
   ("the foot of a wall with a hole through it that the round would cover",
     ((lowWall 6) \ Solid.cylinder (vec (-9) 1 5) (vec 9 1 5) (ratio 1 2)).filleted foot 2, .invalid, covered),
   ("a wall's foot rounded over a part of a hole's mouth in the floor", (shelf 2).filleted wallFoot 3, .invalid, covered),
   ("the same filled by a chamfer", (shelf 2).bevelled wallFoot (fun _ => false) (.two 3 3), .invalid, covered),
   ("the same by a radius that grows", (shelf 2).eased wallFoot (fun p => if p.y == 0 then 2 else 4), .invalid, covered),
   ("the same by `rounded`", (shelf 2).rounded (fun p => if wallFoot p then some 3 else none), .invalid, covered),
   ("a wall's foot rounded over the whole mouth of a hole", (shelf 1).filleted wallFoot 6, .invalid, covered),
   ("a pipe's foot rounded over a part of a bolt hole, away from where the foot is marked",
     (flanged \ Solid.cylinder (vec 0 20 (-1)) (vec 0 20 6) 3).filleted pipeFoot 9, .invalid, covered),
   ("the foot of a pipe that crosses another, which is no circle",
     (Solid.cylinder (vec (-60) 0 0) (vec 60 0 0) 24 ∪ Solid.cylinder (vec 0 0 0) (vec 0 0 57) 17).filleted
       (fun p => p.x * p.x + p.y * p.y == 289 && p.z != 57) 4,
     .unsupported, "the edge between a cylinder and a cylinder is neither straight nor a circle nor an ellipse"),
   ("a chamfer up to where a hole's corner touches the edge, the wall there square to it",
     cornerHole.bevelled (· == vec 10 4 10) (fun _ => false) (.two 1 1), .unsupported, untold),
   ("a chamfer from there on", cornerHole.bevelled (· == vec 10 14 10) (fun _ => false) (.two 1 1), .undecided, unended),
   ("a corner taken off under a block that stands on it alone and hangs over it",
     (slab40 ∪ block (vec (-1) (-1) 10) (vec 2 2 14)).bevelled foot (fun _ => false) (.two 5 5), .invalid, loose),
   ("a half disc's rim taken off under a block that stands on its flat side there, whose edge runs on from the rim",
     ((Solid.cylinder (vec 0 0 0) (vec 0 0 10) 10 ∩ halfSpace (vec 0 (-1) 0) 0) ∪
       block (vec (ratio 39 4) (-3) (ratio 39 4)) (vec 10 0 10)).bevelled
         (fun p => p.z == 10 && p.x * p.x + p.y * p.y == 100) (fun _ => false) (.two 2 2), .invalid, loose),
   ("a corner rounded by a radius that grows, under a boss that stands on it",
     (slab40 ∪ Solid.cylinder (vec 1 1 5) (vec 1 1 15) (ratio 1 2)).eased foot (fun p => if p.z == 0 then 8 else 10),
     .unsupported, "a change that varies along its edge, with something past the edge's end"),
   -- The edge runs on into the first one, so the round would go on there.
   ("a round from there on", cornerHole.filleted (· == vec 10 14 10) 1, .unsupported, untold),
   ("the same corner under that block, where the chamfer opens a small cavity too",
     ((slab40 ∪ block (vec (-1) (-1) 10) (vec 2 2 14)) \ block (vec 1 1 4) (vec 2 2 6)).bevelled foot (fun _ => false) (.two 5 5),
     .invalid, loose),
   ("a corner taken off under a table whose one leg stands there", table.bevelled foot (fun _ => false) (.two 7 7), .invalid, loose),
   ("the same corner rounded", table.filleted foot 7, .invalid, loose),
   ("the same rounded by a radius that grows", table.eased foot (fun p => if p.z == 0 then 6 else 7), .invalid, loose),
   ("a corner taken off under a small block, with a larger one beside it that reaches beyond",
     (slab40 ∪ block (vec (ratio 1 2) (ratio 1 2) 10) (vec (ratio 3 2) (ratio 3 2) 15) ∪ block (vec 2 2 10) (vec 10 10 15)).bevelled
       foot (fun _ => false) (.two 5 5), .undecided, unended),
   ("the edge of a pocket's wall chamfered through the root of a pin behind it",
     pinnedPocket.bevelled barEdge (fun _ => false) (.two 3 3), .invalid, loose),
   ("the front edge of a wall that is thin on a part of its length, through the root of a pin behind that",
     (block (vec 0 0 0) (vec 10 1 10) ∪ block (vec 0 0 0) (vec 4 10 10) ∪
       Solid.cylinder (vec 7 (ratio 1 2) 9) (vec 7 4 9) (ratio 1 2)).bevelled barEdge (fun _ => false) (.two 3 3), .invalid, loose),
   ("a rim up to a slanting side that a lug stands on, a little inside the rim",
     ((Solid.cylinder (vec 0 0 0) (vec 0 0 4) 5 ∩ halfSpace (vec (-1) 0 (ratio 1 2)) 2) ∪
       (block (vec (-3) 3 0) (vec 1 (ratio 49 10) (ratio 39 10)) ∩ halfSpace (vec 1 0 (ratio (-1) 2)) (-2))).bevelled
         (drumRim 5 4) (fun _ => false) (.two 1 1), .undecided, unended)]
where
  table : Solid := slab40 ∪ block (vec 1 1 10) (vec 2 2 14) ∪ block (vec 1 1 14) (vec 20 20 16)
  ballMeets : String := "runs into another face"
  covered : String := "it would cover part of the mouth of a hole beside its edge"
  loose : String := "it cuts off a part of the solid"

/-- Chamfers and rounds along edges with a name, their volume to as many places as are given, and what they leave: the faces
of each kind, the edges and the vertices. Each has to be exact. Its volume is that of the solid less, or with, the integral
over the cross-section of how far the solid goes on there, in closed form or by another program. -/
def edgeEndShapes : List (String × Res Solid × String × List (String × Int) × Nat × Nat) :=
  let flat := fun (_ : Surf) => false
  let foot := upright 0 0
  let one := Bevel.two 1 1
  let tall := block (vec 0 0 0) (vec 10 10 40)
  let level := halfSpace (vec 0 0 1) 10
  let knob := ball (vec 2 2 9) 3
  let ell := block (vec (-12) (-12) 0) (vec 12 0 40) ∪ block (vec (-12) (-12) 0) (vec 0 12 40)
  let gutter := tall ∩ (halfSpace (vec 1 0 1) 10 ∪ halfSpace (vec 0 0 1) 9)
  -- Its straight side leans from (5, 0) to (4, 1/2), and is level from there on.
  let bent := Solid.cylinder (vec 0 0 0) (vec 0 0 4) 5 ∩
    (halfSpace (vec (ratio (-1) 2) (-1) 0) (ratio (-5) 2) ∪ halfSpace (vec 0 (-1) 0) (ratio (-1) 2))
  let halfDisc := fun (r h : Surd) => Solid.cylinder (vec 0 0 0) (vec 0 0 h) r ∩ halfSpace (vec 0 (-1) 0) 0
  let drilled := (Solid.cylinder (vec 0 0 0) (vec 0 0 10) 5 ∩ halfSpace (vec 0 1 0) 3) \
    Solid.cylinder (vec (ratio 997 200) 0 (-1)) (vec (ratio 997 200) 0 11) (ratio 1 100)
  let step := (block (vec 0 0 0) (vec 20 5 40) ∪ block (vec 0 5 0) (vec 10 6 40)) ∩ halfSpace (vec 0 (ratio (-1) 2) 1) 7
  [("a chamfer that ends under a ball grown out of the top", (tall ∩ (level ∪ knob)).bevelled foot flat one,
     "1021.1825812412", [("plane", 7), ("sphere", 1)], 18, 12),
   ("a chamfer that ends under a rod that lies in the top",
     (tall ∩ (level ∪ prim [(.cyl (vec 2 0 (ratio 17 2)) (vec 0 1 0) (ratio 25 4), false)] none)).bevelled foot flat one,
     "1022.7873608806", [("plane", 7), ("cylinder", 1)], 18, 12),
   ("a filled corner that ends under a ball grown out of the top", (ell ∩ (level ∪ knob)).bevelled foot flat one,
     "4328.1389501923", [("plane", 9), ("sphere", 1)], 24, 16),
   ("a filled corner that ends under a ball which falls away from it",
     (ell ∩ prim [(.sphere (vec (-4) (-4) 4) 68, false)] none).bevelled foot flat one,
     "1923.7524644", [("plane", 6), ("sphere", 1)], 11, 6),
   -- The corner of a notch touches the rim, and one of its walls there is square to it. The solid goes on whole below. What
   -- comes off is half a turn of a triangle of area 1/20, whose centroid is 301/60 from the axis. The top is a half disc and a
   -- sliver that touch at the notch's corner, and the wall's plane has the wall on one side and the end of the chamfer on the other.
   ("a cone's upper rim chamfered up to where the corner of a notch touches it",
     (Solid.frustum (vec 0 0 0) (vec 0 0 4) 8 5 ∩ (halfSpace (vec (-1) (-1) 0) (-5) ∪ halfSpace (vec 1 0 0) 0)).bevelled
       (· == vec (-4) (-3) 4) (fun s => s.side (vec 0 0 4) == 0) (.two (ratio 1 4) (ratio 1 2)),
     "359.97249311", [("cone", 2), ("plane", 6)], 16, 10),
   ("an angle iron chamfered almost down to the inner corner",
     (angleIron 1).bevelled (· == vec 0 20 0) flat (.two (ratio 99 10) (ratio 99 10)), "13039.8", [("plane", 9)], 21, 14),
   ("a thin angle iron rounded almost down to the inner corner",
     (thinIron 1).filleted (· == vec 0 5 0) (ratio 17 5), "165.1920276887", [("plane", 8), ("cylinder", 1)], 21, 14),
   ("a channel chamfered almost through its wall",
     (channel 1).bevelled (· == vec 0 20 0) flat (.two (ratio 39 10) (ratio 39 10)), "4175.8", [("plane", 11)], 27, 18),
   ("a block chamfered close above a slot from below",
     (slotted 1).bevelled (· == vec 0 5 10) flat (.two (ratio 12 5) (ratio 12 5)), "886.2", [("plane", 11)], 27, 18),
   ("a disc's rim chamfered close above a ring groove from below",
     grooved.bevelled (fun p => p.z == 10) flat (.two (ratio 12 5) (ratio 12 5)), "2521.153237",
     [("cylinder", 3), ("plane", 4), ("cone", 1)], 7, 0),
   ("a post on an inner corner, broader than the ball that swings round there is",
     (posted 1 5).filleted (postRims 1) 4, "3024.6832138249", [("plane", 12), ("cylinder", 3), ("torus", 1)], 36, 22),
   ("the same, mirrored",
     (posted (-1) 5).filleted (postRims (-1)) 4, "3024.6832138249", [("plane", 12), ("cylinder", 3), ("torus", 1)], 36, 22),
   ("a cube in a cavity's corner that a ball at the block's corner leaves hanging",
     (cavityCube 5).filleted cavityEdges 10, "20747.5212572747", [("plane", 15), ("cylinder", 3), ("sphere", 1)], 51, 33),
   ("a slotted block chamfered over a loose pin that stays a part of its own",
     (pinned 1 (ratio 6 5) (ratio 9 5) (ratio 1 2) 1).bevelled (· == vec 0 5 10) flat (.two (ratio 7 5) (ratio 7 5)),
     "895.5", [("plane", 17)], 39, 26),
   ("a bar chamfered beside a part of its own in the plane of its end",
     (block (vec 0 0 0) (vec 6 10 10) ∪ block (vec 6 (ratio 1 2) 9) (vec 18 2 10) ∪ block (vec 6 10 12) (vec 7 12 13)).bevelled
       (· == vec 3 0 10) flat one, "617.0", [("plane", 18)], 41, 27),
   ("a chamfer that ends under a bowl, where what the bowl keeps is not convex",
     (block (vec 0 0 0) (vec 10 10 20) \ ball (vec 5 5 30) 15).bevelled foot flat one,
     "1548.8253670672", [("plane", 6), ("sphere", 1)], 15, 10),
   ("a rim chamfered between two steep faces that lean each its own way",
     (Solid.cylinder (vec 0 0 0) (vec 0 0 4) 5 ∩ halfSpace (vec (-4) 3 (ratio 5 2)) 10 ∩ halfSpace (vec 1 2 (-1)) 1).bevelled
       (fun p => p.z == 4 && p.x * p.x + p.y * p.y == 25) flat (.two (ratio 1 2) (ratio 3 2)),
     "132.7929454929", [("cylinder", 1), ("plane", 4), ("cone", 1)], 12, 8),
   ("a chamfer that ends at a slope and a level top past it",
     gutter.bevelled foot flat (.two 3 3), "863.1666666667", [("plane", 8)], 18, 12),
   ("a chamfer that ends at a slope, short of the level top past it", gutter.bevelled foot flat (.two (ratio 1 2) (ratio 1 2)),
     "903.7708333333", [("plane", 8)], 18, 12),
   ("a rim chamfered up to a side that bends within the chamfer",
     bent.bevelled (fun p => p.z == 4 && p.x * p.x + p.y * p.y == 25) (fun s => s.side (vec 0 1 4) == 0) (.two 2 1),
     "125.27923578", [("cylinder", 1), ("plane", 4), ("cone", 1)], 12, 8),
   ("the straight upper edge of a tall half disc chamfered", (halfDisc 5 10).bevelled (fun p => p.y == 0 && p.z == 10) flat one,
     "387.7158157577", [("cylinder", 1), ("plane", 4)], 9, 6),
   ("the straight upper edge of a small half disc chamfered",
     (halfDisc 2 4).bevelled (fun p => p.y == 0 && p.z == 4) flat (.two (ratio 1 4) (ratio 1 4)),
     "25.0079042445", [("cylinder", 1), ("plane", 4)], 9, 6),
   ("a round whose end lies past the corners of its cross-section, beside a thin hole", drilled.filleted (upright 4 3) (ratio 16 5),
     "660.797916", [("cylinder", 4), ("plane", 3)], 15, 10),
   ("a round that rolls onto a lip", lipped.filleted (upright 10 6) 2, "3705.0368110896", [("plane", 11), ("cylinder", 1)], 30, 20),
   ("a step's upper edge rounded past the riser, up to a slope", step.filleted (upright 10 6) 2,
     "917.5338573175", [("plane", 7), ("cylinder", 1)], 18, 12),
   ("the foot of a wall whose top rises, rounded as far as the wall is high", (risingWall 3).filleted foot 3,
     "1084.3141652942", [("plane", 8), ("cylinder", 1)], 20, 13),
   ("the foot of a wall whose top rises, rounded by less", (risingWall 3).rounded (fun p => if foot p then some 2 else none),
     "1073.5840734641", [("plane", 8), ("cylinder", 1)], 21, 14),
   ("a wall's foot rounded short of a hole in the floor", (shelf 2).filleted wallFoot (ratio 3 2),
     "3446.8252295753", [("plane", 8), ("cylinder", 2)], 23, 14),
   ("a chamfer of a post that stands where the ground rises away from it",
     ((block (vec (-10) (-10) (-10)) (vec 10 10 10) ∩ halfSpace (vec (ratio (-1) 2) (ratio (-1) 2) 1) 0) ∪
       block (vec 0 0 (-8)) (vec 5 5 20)).bevelled foot flat one, "4427.6666666667", [("plane", 12)], 26, 17),
   ("a chamfer that ends at a slope which rises into a part over it",
     (rising ∪ block (vec 0 0 12) (vec 10 10 21)).bevelled (fun p => foot p && p.z == 5) flat one,
     "2074.8333333333", [("plane", 10)], 24, 16),
   -- Only air is beyond the narrow end of the face, so the round is cut off there.
   ("a round that is wider than one end of a face which narrows to it",
     (extrude [(0, 0), (5, 0), (1, 10), (0, 10)] 0 10).filleted (fun p => p.x == 0 && p.z == 10) 2,
     "291.4694087962", [("plane", 6), ("cylinder", 1)], 15, 10),
   ("the foot of a wall rounded by a radius that grows up to the wall's height",
     (lowWall 3).eased foot (fun p => if p.z == 0 then 1 else 3), "999.2994129194", [("plane", 8), ("oblique cone", 1)], 20, 13),
   ("the foot of a boss with a sloping top, rounded as far as it is high where it is lowest", slopedBoss.filleted bossFoot (ratio 1 2),
     "500.0091041125", [("plane", 7), ("cylinder", 1), ("torus", 1)], 15, 8),
   ("a groove's two edges rounded past each other", (groove 2).filleted (fun p => p.z == 5 && (p.x == 4 || p.x == 6)) 2,
     "915.4326060278", [("plane", 9), ("cylinder", 2)], 27, 18),
   ("the foot and the rim of a boss lower than two rounds, past which the other round slopes to the axis",
     (revolve [(0, 0), (10, 0), (10, 4), (5, 4), (5, 5), (0, 5)]).filleted (fun p => p.x * p.x + p.y * p.y == 25) (ratio 3 4),
     "1336.7263629916", [("plane", 3), ("cylinder", 1), ("torus", 2)], 5, 0),
   ("the foot of a pipe chamfered between four ribs",
     (flanged ∪ block (vec (-25) (-2) 5) (vec 25 2 20) ∪ block (vec (-2) (-25) 5) (vec 2 25 20)).bevelled pipeFoot flat one,
     "25631.6582074322", [("cylinder", 2), ("plane", 19), ("cone", 4)], 63, 40),
   ("the foot of a pipe chamfered between two keyways",
     (flanged \ (block (vec 7 (-2) 5) (vec 11 2 31) ∪ block (vec (-11) (-2) 5) (vec (-7) 2 31))).bevelled pipeFoot flat one,
     "21433.0007528979", [("cylinder", 3), ("plane", 9), ("cone", 2)], 32, 20),
   ("an inner edge filled up to a slanting slot across it",
     ((block (vec (-12) (-12) 0) (vec 12 0 20) ∪ block (vec (-12) (-12) 0) (vec 0 12 20)) \
       (halfSpace (vec (ratio 1 3) 1 (-1)) (-13) ∩ halfSpace (vec (ratio (-1) 3) (-1) 1) 15)).bevelled
         (fun p => foot p && p.z.lt 13) flat (.two (ratio 3 2) (ratio 3 2)), "7900.3750000000", [("plane", 18)], 42, 28),
   -- What stands on the corner goes with it, whether the top is level or not.
   ("a plate's corner taken off with the boss that stands on it", (bossedCorner 0).bevelled foot flat (.two 10 10),
     "15500.0000000000", [("plane", 7)], 15, 10),
   ("the same where the plate's top falls", (bossedCorner (ratio 1 100)).bevelled foot flat (.two 10 10),
     "15181.6666666667", [("plane", 7)], 15, 10),
   ("a plate's edge chamfered beside a boss that stands further in than the chamfer",
     (slab40 ∪ Solid.cylinder (vec 20 7 5) (vec 20 7 20) 4).bevelled (· == vec 20 0 10) flat (.two 2 2),
     "16422.6548245744", [("plane", 8), ("cylinder", 1)], 17, 10),
   ("a bar's edge chamfered beside a pipe that leans out of its side, further in than the chamfer",
     (block (vec (-5) (-5) 0) (vec 5 5 40) ∪ Solid.cylinder (vec 0 0 20) (vec 20 3 28) 2).bevelled (· == vec 5 (-5) 20) flat one,
     "4184.9753788518", [("plane", 8), ("cylinder", 1)], 17, 10),
   -- What reaches beyond the change's surface stays, by the rest of its foot.
   ("a bar's edge chamfered up to a lower neighbour", (lowNeighbour 5).bevelled barEdge flat one,
     "1470.0000000000", [("plane", 10)], 23, 15),
   ("the same, the neighbour long", (lowNeighbour 40).bevelled barEdge flat one, "4795.0000000000", [("plane", 10)], 23, 15),
   ("the same edge rounded", (lowNeighbour 5).rounded (fun p => if barEdge p then some 1 else none),
     "1472.8539816340", [("plane", 9), ("cylinder", 1)], 23, 15),
   ("the same by a radius that grows", (lowNeighbour 5).eased barEdge (fun p => if p.x == 10 then 1 else ratio 1 2),
     "1473.7481559532", [("plane", 9), ("oblique cone", 1)], 23, 15),
   ("the edges of two bars with a lower part between them, chamfered one after the other in one plane", do
     (← (lowNeighbour 5 ∪ block (vec 15 0 0) (vec 25 10 10)).bevelled barEdge flat one).bevelled (· == vec 20 0 10) flat one,
     "2465.0000000000", [("plane", 14)], 34, 22),
   ("a plate's corner taken off under a boss that reaches beyond", (slab40 ∪ Solid.cylinder (vec 6 6 5) (vec 6 6 20) 5).bevelled
     foot flat (.two 5 5), "16660.3981633974", [("plane", 9), ("cylinder", 1)], 20, 12),
   ("a half disc's rim chamfered up to a lower block", (halfDrum ∪ block (vec (-10) (-10) 0) (vec 0 0 (ratio 7 2))).bevelled
     (drumRim 5 4) flat one, "499.7492498211", [("cylinder", 1), ("plane", 8), ("cone", 1)], 23, 15),
   -- The chamfer's upper circle touches the flat in one point, which is a corner of the solid.
   ("the rim of a shaft with a flat, which a block narrower than the shaft has cut",
     (Solid.cylinder (vec 0 0 0) (vec 0 0 30) 5 \ block (vec 4 (-4) 10) (vec 14 4 31)).bevelled (drumRim 5 30) flat one,
     "2262.2710117471", [("cylinder", 1), ("plane", 4), ("cone", 1)], 9, 5),
   ("the foot of a low pad rounded beside a hole that the ball does not reach",
     ((block (vec (-20) (-20) 0) (vec 20 20 5) ∪ block (vec (-10) (-10) 5) (vec 10 10 6)) \
       Solid.cylinder (vec 0 14 (-1)) (vec 0 14 6) 2).filleted (· == vec 0 10 5) (ratio 3 2),
     "8344.8268990974", [("plane", 10), ("cylinder", 2)], 26, 16)]

/-- Chamfers that are right but not exact, with their volume to nine places by an integral or by hand. In the last two each
corner of the solid and of what is left of it is exact. What is not is that a boss at the edge's end stays: that is read from
a boundary with a corner that no square root gives. -/
def edgeEndsTraced : List (String × Res Solid × String) :=
  [("a flat's edge chamfered up to a ball off the axis",
     (Solid.cylinder (vec 0 0 0) (vec 0 0 20) 5 ∩ halfSpace (vec 0 1 0) 3 ∩
       prim [(.sphere (vec 3 (ratio (-1) 2) (ratio 8 3)) 256, false)] none).bevelled (upright 4 3) (fun _ => false) (.two 1 1),
     "1205.181709082"),
   ("the same up to a cone off the axis", (Solid.cylinder (vec 0 0 0) (vec 0 0 20) 5 ∩ halfSpace (vec 0 1 0) 3 ∩
     Solid.frustum (vec (ratio (-5) 2) (ratio (-18) 7) (-10)) (vec (ratio (-5) 2) (ratio (-18) 7) 19) 29 0).bevelled
       (upright 4 3) (fun _ => false) (.two 3 3), "945.780774533"),
   ("a plate's corner taken off under a boss with a rod across it that reaches beyond",
     (slab40 ∪ Solid.cylinder (vec 4 4 5) (vec 4 4 30) 3 ∪
       Solid.cylinder (vec (-4) (ratio 7 2) (ratio 239 10)) (vec 12 (ratio 47 10) (ratio 243 10)) 1).bevelled
         (upright 0 0) (fun _ => false) (.two 7 7), "16352.330120365"),
   ("a half disc's rim chamfered up to a bar with a pin in its top, which stands on the flat side and reaches beyond",
     (halfDrum ∪ block (vec (ratio 17 5) (-6) (ratio 5 2)) (vec (ratio 49 10) 0 (ratio 39 10)) ∪
       Solid.cylinder (vec (ratio 47 10) (ratio (-17) 10) (ratio 16 5)) (vec (ratio 118 25) (ratio (-33) 20) (ratio 397 100))
         (ratio 1 10)).bevelled (drumRim 5 4) (fun _ => false) (.two 1 1), "162.351454308")]

/-- Rounds wider than a face of their edge is at some place along it. Each is refused with that reason. -/
def tooWide : List (String × Res Solid) :=
  let foot := upright 0 0
  let by_ := fun (pick : P3 → Bool) (r : Surd) (p : P3) => if pick p then some r else none
  let two := floorLow ∪ block (vec (-5) (-1) 0) (vec 0 3 5) ∪ block (vec (-5) (-1) 5) (vec 0 6 10)
  let notched := (lowWall 6) \ block (vec (-9) 3 4) (vec 1 9 6)
  let studded := (lowWall 6) ∪ Solid.cylinder (vec (-1) 1 5) (vec 3 1 5) (ratio 1 2)
  -- Above the floor, which rises from y = 0 to y = 3, the riser at x = 10 gets lower along its edge.
  let sunk := block (vec 0 0 0) (vec 10 4 10) ∪ (block (vec 0 (-8) 0) (vec 30 30 10) ∩ halfSpace (vec 0 10 (-3)) 0)
  let grows := fun (a b : Surd) (p : P3) => if p.z == 0 then a else b
  let one := fun (x : Surd) => Bevel.two x x
  let flat := fun (_ : Surf) => false
  let cube := block (vec 0 0 0) (vec 10 10 10)
  let bossed := cube ∪ block (vec (-2) 1 4) (vec 1 2 6)
  let ledged := cube ∪ block (vec (-2) 2 4) (vec 1 10 10)
  let piped := Solid.cylinder (vec 0 0 0) (vec 0 0 20) 5 ∪ Solid.cylinder (vec 0 0 (ratio 37 2)) (vec 9 0 (ratio 37 2)) 1
  let rim := fun (p : P3) => p.z == 20 && p.x * p.x + p.y * p.y == 25
  let saddle := block (vec (-12) (-12) (-4)) (vec 12 12 0) ∪
    (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 6) 5 \ Solid.cylinder (vec (-20) 0 9) (vec 20 0 9) 8)
  [("a block's edge beside a pin on one of its faces, a round",
     (cube ∪ Solid.cylinder (vec 1 (ratio 3 2) 5) (vec (-2) (ratio 3 2) 5) (ratio 1 2)).filleted foot 3),
   ("a block's edge beside a boss on one of its faces, a round", bossed.filleted foot 3),
   ("the same, rounded each edge by its own radius", bossed.rounded (by_ foot 3)),
   ("the same, a round that grows", bossed.eased foot (grows (ratio 5 2) 3)),
   ("the same, chamfered", bossed.bevelled foot flat (one 3)),
   ("the same, a blend", bossed.blended foot flat (one 3) 1),
   ("a rod's rim beside a pipe out of its side, a round", piped.filleted rim 3),
   ("the same, chamfered", piped.bevelled rim flat (one 3)),
   ("a block's edge beside a ledge along a part of it, chamfered", ledged.bevelled foot flat (one 3)),
   ("the foot of a post whose top a cylinder hollows, a fill past where the post is lowest",
     saddle.bevelled (fun p => p.z == 0 && p.x * p.x + p.y * p.y == 25) flat (one 2)),
   ("the foot of a wall in two heights, a round past the lower", two.rounded (by_ foot 4)),
   ("the foot of a wall with a notch, a round past the notch", notched.rounded (by_ foot 4)),
   ("the foot of a wall whose top rises, a round past its lower end", (risingWall 3).filleted foot 4),
   ("the foot of a wall whose top rises, rounded each edge by its own radius", (risingWall 3).rounded (by_ foot 4)),
   ("the foot of a wall with a stud beside it", studded.filleted foot 2),
   ("the foot of a wall, a round that grows past the wall's height", (lowWall 3).eased foot (grows 4 5)),
   ("the foot of a wall, a round that is as high as the wall partway", (lowWall 3).eased foot (grows 2 4)),
   ("an edge over a riser that gets lower along it, a round past the riser", sunk.filleted (upright 10 4) 2),
   ("an edge over a riser that gets lower along it, rounded each edge by its own radius", sunk.rounded (by_ (upright 10 4) 2)),
   ("an edge over a riser that gets lower along it, a round that grows past it", sunk.eased (upright 10 4) (grows 1 2)),
   ("the foot of a boss with a sloping top, a round past where it is lowest", slopedBoss.filleted bossFoot 1),
   ("the same boss, rounded each edge by its own radius", slopedBoss.rounded (by_ bossFoot 1))]

/-- The edges of a block under a ball and a cylinder that are marked at one of their ends. There ends another edge, and what
picks that one by its place would take both. -/
def markedAtEnds : Res Nat := do
  let round := prim [(.sphere (vec 4 4 4) 68, false), (.cyl (vec 3 0 6) (vec 0 1 0) 25, false)] none
  let b ← Brep.make (block (vec 0 0 0) (vec 10 10 40) ∩ round)
  return (b.edges.filter fun e => e.ends.any fun (x, y) => e.mark == e.curve.point x || e.mark == e.curve.point y).length

/-! ### Parts of a cone -/

/-- Solids with the number of separate parts that their faces on cones have. -/
def coneChecks : List (String × Bool) :=
  let half := halfSpace (vec (-1) 0 0) 0
  let cone := Solid.frustum (vec 0 0 0) (vec 0 0 10) 0 10
  let stump := Solid.frustum (vec 0 0 3) (vec 0 0 10) 3 10
  let notch := b 4 (-1) 5 9 1 6
  let slot := b (-1) (-20) (-1) 1 20 20
  -- What is between the heights `z` and `z'`, on the side of `n` or in the quarter between `n` and `m`.
  let part := fun (n m : P3) (z z' : Int) => halfSpace n 0 ∩ halfSpace m 0 ∩ b (-8) (-8) z 8 8 z'
  let (u, v) := (vec 3 4 0, vec (-3) (-4) 0)
  let (x, y, x', y') := (vec 1 0 0, vec 0 1 0, vec (-1) 0 0, vec 0 (-1) 0)
  let small := Solid.frustum (vec 0 0 (-3)) (vec 0 0 3) 0 3
  let wide := Solid.frustum (vec 0 0 0) (vec 0 0 6) 2 6
  let (w, w') := (vec 4 (-3) 0, vec (-4) 3 0)
  [("a block less all of a cone's lower third and a half of each of the others, one on either side", b (-4) (-4) (-4) 4 4 5 \
     (small ∩ unions [part u u 1 3, part v v (-1) 1, part u u (-3) (-1), part v v (-3) (-1)]), 2),
   ("a cone less all of its middle and three quarters of its top", small \ unions [part x y' 0 2, part y x 0 2, part y x (-2) 0,
     part x y' (-2) 0, part x' x' 0 2, part y x 2 3, part x' x' 2 3], 2),
   ("a cone's stump less a ring of it and a half on either side of that",
     wide \ unions [part w w 2 4, part w w 1 2, part w' w' 1 2, part w w 0 1], 2),
   ("half a cone", cone ∩ half, 1), ("half a cone with a notch in its side", (cone ∩ half) \ notch, 1),
   ("half a cone's stump with a notch in its side", (stump ∩ half) \ notch, 1), ("a cone with a notch in its side", cone \ notch, 1),
   ("a cone in two by a slot", cone \ slot, 2), ("a cone in two by a slot, with a notch in one side", cuts cone [slot, notch], 2),
   ("a cone in two levels, the upper one half", cone ∩ ((halfSpace (vec 0 0 1) 3 ∩ halfSpace (vec 0 0 (-1)) (-1)) ∪
     (halfSpace (vec 0 0 1) 8 ∩ halfSpace (vec 0 0 (-1)) (-5) ∩ half)), 2),
   -- The bore cuts the cone's wall from above and below, and leaves it a piece on either side.
   ("what a cone and a bore across it share",
     Solid.frustum (vec 2 2 2) (vec 6 2 2) 2 0 ∩ Solid.cylinder (vec 1 0 2) (vec 1 5 2) 2, 2)].map
    fun (name, s, n) => (name, (s.report.toOption.bind (·.faces.lookup "cone")) == some n)

/-! ### How exact the measures are -/

/-- Solids, with how their boundaries are found and so how their measures are (`Exactness`). The second has vertices
that no root expressible with square roots gives, but each is placed exactly on its surfaces. The third has places on
its curves that are not, and no edge ends at one. The fourth calls the tracer, though nothing it traces becomes an
edge. The fifth is a chamfer that ends at a curved face, where exact arithmetic checks the plane that floating point
places to limit it. The sixth has edges round its torus's tube, each exact, so that it is exact, though its torus's
face is not measured. The last keeps traced edges, a rod slanted through the tube, so that it is not measured. -/
def exactnessChecks : List (String × Res Solid × Exactness) :=
  [("a block less a ball", .ok (block (vec 0 0 0) (vec 4 4 4) \ ball (vec 4 4 4) 2), .exact),
   ("two cylinders crossing skew", BrepBench.boolean.skew_cylinders_united.solid (), .exact),
   ("an elbow tighter than its tube", BrepBench.boolean.elbow_tighter_than_its_tube.solid (), .exact),
   ("two linked tori", BrepBench.boolean.linked_tori.solid (), .approximate),
   ("a chamfer that ends under a dome",
     bevelled (block (vec 0 0 0) (vec 10 10 20) ∩ ball (vec 5 5 0) 15) (fun p => p.x == 0 && p.y == 0) (fun _ => false) (.two 1 1),
     .exact),
   ("a ring less a rod through its tube", .ok (ring (vec 0 0 0) (vec 0 0 1) 3 1 \ Solid.cylinder (vec 3 0 (-5)) (vec 3 0 5) (ratio 1 2)),
     .exact),
   ("a ring less a rod slanted through its tube",
     .ok (ring (vec 0 0 0) (vec 0 0 1) 3 1 \ Solid.cylinder (vec 3 0 (-5)) (vec 3 1 5) (ratio 1 2)), .approximate)]

/-- Angles in degrees, and whether `degrees` gives them exactly, also as the bench's cases take them. The exact
cosine and sine of an angle are checked against the series `sinCos`, within 10⁻²⁰ by exact signs: `π` is known to
better than 10⁻²⁵ and the series to 10⁻³⁸, while two different multiples of 3°/32 differ by more than 10⁻³ in their
cosine or their sine. -/
def angleChecks : List (String × Bool) :=
  let pi := (Iv.pi.lo + Iv.pi.hi) / 2
  let near := fun (x : Surd) (q : Rat) =>
    (x - Surd.ofRat (q - mkRat 1 (10 ^ 20))).sign > 0 && (Surd.ofRat (q + mkRat 1 (10 ^ 20)) - x).sign > 0
  -- The series is summed at the angle taken from -180° to 180°, where it converges fast.
  let right := fun (a : Rat) (cs : Surd × Surd) =>
    let (s, c) := sinCos (pi * (a - 360 * ((a + 180) / 360).floor) / 180)
    near cs.1 c && near cs.2 s
  -- Each multiple of 3°/32 below 90°, with its cosine and sine, worked out once for both checks.
  let pairs := (List.range 960).map fun k => let a := mkRat (3 * k : Nat) 32; (a, rooted a)
  [("every multiple of 3° below 90°, halved up to five times, has its own cosine and sine",
     pairs.all fun (a, r) => r.any (right a)),
   ("and they are exactly on the unit circle",
     pairs.all fun (_, r) => r.any fun (c, s) => (c * c + s * s - 1).isZero),
   ("47.25° has a sine larger than its cosine, and 42.75° the reverse",
     (rooted (189 / 4)).any (fun (c, s) => (s - c).sign > 0) && (rooted (171 / 4)).any (fun (c, s) => (c - s).sign > 0)),
   ("degrees gives 47.25° turned by each whole quarter turn its own cosine and sine",
     [0, 1, 2, 3].all fun q => let a := 189 / 4 + 90 * q; right a (degrees a)),
   ("rooted gives -47.25°, and 47.25° and two whole turns, their own cosine and sine, and -1° none",
     [-189 / 4, 189 / 4 + 720].all (fun a => (rooted a).any (right a)) && (rooted (-1)).isNone),
   ("3° is exact", degreesExactness 3 == .exact),
   ("so are a quarter of 3°, 93° and -87°", [3 / 4, 93, -87].all (degreesExactness · == .exact)),
   ("1° and 20° are rounded", [1, 20].all (degreesExactness · == .rounded)),
   ("a value is as exact as the least exact of what it comes from",
     Exactness.exact.min (degreesExactness 20) == .rounded && Exactness.approximate.min .rounded == .approximate),
   ("cases that turn by 0.001°, by 20° and 140°, or from -140° take a rounded angle",
     ["tangent/cube-turned-a-hair", "swept/bar-turned-facing-the-axis", "swept/drum-swung-partway-into-ring-sector"].all
       BrepBench.foundRounded.contains),
   ("cases chamfered at 45°, or drilled at multiples of 60°, do not",
     ["chamfer/ball-in-conical-seat-distance-1-angle-45", "parts/flange"].all (!BrepBench.foundRounded.contains ·)),
   ("an angle of 20° is rounded, and one of 30° exact",
     (Angle.ofDegrees 20).mark == .rounded && (Angle.ofDegrees 30).mark == .exact),
   ("a case that turns a cube by 1.2° is measured as rounded",
     ((BrepBench.all.find? (·.name == "tangent/small-cube-turned-about-its-edge-common")).bind (·.report.toOption)).map
       (·.exactness) == some .rounded)]

/-! ### Curves round a torus's tube -/

/-- The ring of radii 4 and 1 about `z` that the checks of curves round a torus's tube cut. -/
def tube : Solid := ring (vec 0 0 0) (vec 0 0 1) 4 1

/-- The torus of `tube`. -/
def tubeSurf : Surf := .torus (vec 0 0 0) (vec 0 0 1) 4 1

/-- The numbers of edges, of vertices and of curves round a torus's tube among the edges of the boundary of `s`, whether
it is closed, and how exact it is. -/
def tubedShape (s : Solid) : Option (Nat × Nat × Nat × Bool × Exactness) := do
  let b ← (Brep.make s).toOption
  let f ← b.faces.toOption
  return (b.edges.length, (b.vertices f).length, (b.edges.filter (·.curve matches .tubed ..)).length, b.closed, b.exactness)

/-- Whether each edge of the boundary of `s` that is a curve round a torus's tube runs the way its tangent points: at
each end, the chord to the point a quarter of the way along, or from the point three quarters of the way, has a positive
product with the tangent there. There is one such edge at least. -/
def tubedWays (s : Solid) : Bool :=
  match Brep.make s with
  | .ok b =>
    let l := b.edges.filterMap fun e => match e.curve, e.ends with
      | g@(.tubed ..), some (x@(.on cx sx r _), y@(.on cy sy _ _)) => some (g, x, y, (cx, sx), (cy, sy), r)
      | _, _ => none
    !l.isEmpty && l.all fun (g, x, y, p, q, r) =>
      let mid := fun (p q : Turn) => if r then between p q else between q p
      -- A whole loop starts and ends at one angle, and runs through the opposite one.
      let whole := (p.1 - q.1).isZero && (p.2 - q.2).isZero
      match (if whole then some (-p.1, -p.2) else mid p q) with
      | some m => match mid p m, mid m q with
        | some a, some c =>
          let at_ := fun (t : Turn) => g.point (.on t.1 t.2 r none)
          ((at_ a - g.point x).dot (g.way x)).sign > 0 && ((g.point y - at_ c).dot (g.way y)).sign > 0
        | _, _ => false
      | none => false
  | .error _ => false

/-- The point at the rational half-angle tangent `q` round the tube. -/
def onCircle (q : Rat) : Surd × Surd := (Surd.ofRat ((1 - q * q) / (1 + q * q)), Surd.ofRat (2 * q / (1 + q * q)))

/-- Whether the curve where the torus `s` meets `t` lies exactly on both at the angles round the tube whose half-angle
tangents are `qs`, on each root that is there, and is there at three of them at least. -/
def tubedOnBoth (s t : Surf) (qs : List Rat) : Bool :=
  match Surf.tubed s t with
  | .ok a =>
    let ps := qs.flatMap fun q => let (x, y) := onCircle q; [true, false].filterMap (a.at x y)
    ps.length ≥ 3 && ps.all fun p => (s.poly p).isZero && (t.poly p).isZero
  | .error _ => false

/-- Whether every point that the tracer finds where `tubeSurf` meets `t` lies within `10⁻⁶` of the exact curve round
the tube. Each point is compared with the curve's two roots at a rational angle round the tube near its own. -/
def tubedNearTraced (t : Surf) : Bool :=
  match Surf.tubed tubeSurf t with
  | .ok a =>
    let knots := ((traced tubeSurf t a.box).toOption.getD []).flatMap fun g => g.knots.map (·.1)
    !knots.isEmpty && knots.all fun p =>
      -- The angle round the tube: its cosine is `(ρ - 4)`, with `ρ` the distance from the axis, and its sine is `z`.
      let x := Iv.sqrtHi (Iv.ofSurd (p.x * p.x + p.y * p.y)).hi - 4
      let y := (Iv.ofSurd p.z).hi
      let (q, far) := if x ≥ 0 then (y / (1 + x), false) else (-y / (1 - x), true)
      let (c, s) := onCircle q
      let (c, s) := if far then (-c, -s) else (c, s)
      [true, false].any fun high => (a.at c s high).any fun e =>
        let d := e - p
        (d.dot d - Surd.ofRat (mkRat 1 (10 ^ 12))).sign < 0
  | .error _ => false

/-- Whether `p` satisfies the equation of each of `surfs` to within `10⁻⁶`: for a point that the kernel writes or draws
in floating point, and so near its surfaces but not on them. -/
def nearAll (surfs : List Surf) (p : P3) : Bool :=
  surfs.all fun s => ((s.poly p).abs - Surd.ofRat (mkRat 1 (10 ^ 6))).sign ≤ 0

/-- Whether each edge round a torus's tube of the boundary of `s` is drawn from its start to its end, to within
`10⁻⁶`, through points that satisfy the equations of `surfs` to within `10⁻⁶`, each less than `1/2` from the next.
There is one such edge at least. -/
def tubedDrawn (s : Solid) (surfs : List Surf) : Bool :=
  match Brep.make s with
  | .ok b =>
    let l := (b.edges.filter (·.curve matches .tubed ..)).filterMap fun e => e.ends.map fun (x, y) =>
      ((({ edge := e, fwd := true } : Coedge).trail).map F3.exact, e.curve.point x, e.curve.point y)
    let near := fun (p q : P3) (d : Rat) => ((q - p).dot (q - p) - Surd.ofRat d).sign < 0
    !l.isEmpty && l.all fun (t, x, y) => t.length ≥ 3 && t.all (nearAll surfs) &&
      t.head?.any (near x · (mkRat 1 (10 ^ 12))) && t.getLast?.any (near y · (mkRat 1 (10 ^ 12))) &&
      (t.zip (t.drop 1)).all fun (p, q) => near p q (1 / 4)
  | .error _ => false

/-- The rational number that a decimal written in a STEP file stands for. -/
def decimal? (s : String) : Option Rat := do
  let (m, e) ← match s.splitOn "E" with
    | [m] => some (m, (0 : Int))
    | [m, e] => e.toInt?.map (m, ·)
    | _ => none
  let (neg, m) := match m.splitOn "-" with
    | ["", m] => (true, m)
    | _ => (false, m)
  let [w, f] := m.splitOn "." | none
  let n ← (w ++ f).toNat?
  let q := mkRat n (10 ^ f.length) * (if e ≥ 0 then ((10 ^ e.toNat : Nat) : Rat) else mkRat 1 (10 ^ e.natAbs))
  return if neg then -q else q

/-- The splines that the STEP text `text` writes as curves, each with its degree, its control points and its knots, each
knot repeated as often as it counts. -/
def stepSplines (text : String) : List (Nat × List (Rat × Rat × Rat) × List Rat) :=
  let items : List (Nat × String) := (text.splitOn "\n").filterMap fun l => match l.splitOn "=" with
    | k :: rest => ((k.splitOn "#").getLast?.bind String.toNat?).map (·, "=".intercalate rest)
    | [] => none
  -- What stands within the `i`th bracket that opens in `s`, up to the first that closes.
  let inside := fun (s : String) (i : Nat) => (((s.splitOn "(").getD i "").splitOn ")").headD ""
  let point := fun (n : Nat) => do
    let [x, y, z] ← ((inside (← items.lookup n) 2).splitOn ",").mapM decimal? | none
    some (x, y, z)
  items.filterMap fun (_, body) => do
    guard (body.startsWith "B_SPLINE_CURVE_WITH_KNOTS(")
    let d ← ((inside body 1).splitOn ",").getD 1 "" |>.toNat?
    let poles ← ((inside body 2).splitOn ",").mapM fun r => ((r.splitOn "#").getLast?.bind String.toNat?).bind point
    let counts ← ((inside body 3).splitOn ",").mapM String.toNat?
    let knots ← ((inside body 4).splitOn ",").mapM decimal?
    some (d, poles, (knots.zip counts).flatMap fun (k, m) => List.replicate m k)

/-- The point at `t` of the spline of degree `d` with the control points `l` and the knots `k`, by de Boor's algorithm,
exactly. -/
def deBoor (d : Nat) (l : List (Rat × Rat × Rat)) (k : List Rat) (t : Rat) : Rat × Rat × Rat :=
  let s := ((List.range l.length).filter fun i => d ≤ i && k.getD i 0 ≤ t).getLast?.getD d
  let mix := fun (a : Rat) (p q : Rat × Rat × Rat) =>
    ((1 - a) * p.1 + a * q.1, (1 - a) * p.2.1 + a * q.2.1, (1 - a) * p.2.2 + a * q.2.2)
  let start := (List.range (d + 1)).map fun j => l.getD (j + s - d) (0, 0, 0)
  let last := (List.range d).foldl (init := start) fun acc r => (List.range (d + 1)).map fun j =>
    if j ≤ r then acc.getD j (0, 0, 0) else
      let i := j + s - d
      let den := k.getD (i + d - r) 0 - k.getD i 0
      mix (if den = 0 then 0 else (t - k.getD i 0) / den) (acc.getD (j - 1) (0, 0, 0)) (acc.getD j (0, 0, 0))
  last.getD d (0, 0, 0)

/-- Whether the STEP file of `s` writes one spline at least, and each of its splines satisfies the equations of `surfs`
to within `10⁻⁶` at three points of each of its spans. -/
def splinesOn (s : Solid) (surfs : List Surf) : Bool :=
  match s.step "ring" with
  | .ok text =>
    let l := stepSplines text
    !l.isEmpty && l.all fun (d, poles, k) =>
      let ends := (k.drop d).take (poles.length + 1 - d)
      (ends.zip (ends.drop 1)).all fun (a, b) => [1, 2, 3].all fun (j : Nat) =>
        let (x, y, z) := deBoor d poles k (a + (b - a) * mkRat j 4)
        nearAll surfs (vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z))
  | .error _ => false

/-- The exact curves where a torus meets a plane, a cylinder, a cone or a ball about an axis parallel to its own: the
edges and vertices they make, exact, the way their edges run, their points on both surfaces, and the tracer's points on
them. The crossings that are circles, and those with a torus that is no ring, are not taken round the tube. -/
def tubedChecks : List (String × Bool) :=
  let plane := fun (k : Int) => Surf.plane (vec 1 0 0) (Surd.ofRat k)
  let qs : List Rat := [0, 1 / 3, -1 / 2, 1, -1, 2 / 7, -3 / 5, 5 / 4, 7, -9]
  [("a ring cut through its tube by a plane: one loop that turns back twice, exact",
     tubedShape (tube ∩ halfSpace (vec 1 0 0) 4) == some (2, 2, 2, true, .exact)),
   ("a ring cut through its hole by a plane: two loops, exact",
     tubedShape (tube ∩ halfSpace (vec 1 0 0) 1) == some (2, 2, 2, true, .exact)),
   ("a ring cut by a plane that touches it inside: a figure eight, exact",
     tubedShape (tube ∩ halfSpace (vec 1 0 0) 3) == some (2, 2, 2, true, .exact)),
   ("a ring less a bar through its tube, as wide as the tube: two curves that cross twice, exact",
     tubedShape (tube \ Solid.cylinder (vec 4 0 (-2)) (vec 4 0 2) 1) == some (4, 4, 4, true, .exact)),
   ("a ring less a bar through its tube off its middle: two loops, exact",
     tubedShape (tube \ Solid.cylinder (vec 4 1 (-2)) (vec 4 1 2) 1) == some (2, 2, 2, true, .exact)),
   -- The plane `y = 1` cuts the curve of `x = 4` on one root only, and the vertices there, at a rational angle near
   -- the root, lie off that plane, as do those where the line of the two planes meets the torus.
   ("a ring cut by two planes, one of them across the curve of the other on one root",
     tubedShape (tube ∩ halfSpace (vec 1 0 0) 4 ∩ halfSpace (vec 0 1 0) 1) == some (6, 5, 5, true, .approximate)),
   ("a ring cut by a slanted plane, exact", (tubedShape (tube ∩ halfSpace (vec 1 0 1) 4)).any (·.2.2.2 == (true, .exact))),
   ("a ring less a ball on its tube, exact", (tubedShape (tube \ ball (vec 4 0 1) 1)).any (·.2.2.2 == (true, .exact))),
   ("a ring less a cone through its tube, exact",
     (tubedShape (tube \ Solid.frustum (vec 4 0 (-2)) (vec 4 0 2) 2 0)).any (·.2.2.2 == (true, .exact))),
   ("the edges round a ring's tube where planes cut it run the way their tangents point",
     [tube ∩ halfSpace (vec 1 0 0) 4, tube ∩ halfSpace (vec 1 0 0) 1, tube ∩ halfSpace (vec 1 0 0) 3,
       tube ∩ halfSpace (vec 1 0 1) 4, tube ∩ halfSpace (vec 1 0 0) 4 ∩ halfSpace (vec 0 1 0) 1].all tubedWays),
   ("the edges round a ring's tube where bars, a ball and a cone cut it run the way their tangents point",
     [tube \ Solid.cylinder (vec 4 0 (-2)) (vec 4 0 2) 1, tube \ Solid.cylinder (vec 4 1 (-2)) (vec 4 1 2) 1,
       tube \ ball (vec 4 0 1) 1, tube \ Solid.frustum (vec 4 0 (-2)) (vec 4 0 2) 2 0].all tubedWays),
   ("the curve of a ring and a plane through its tube lies on both", tubedOnBoth tubeSurf (plane 4) qs),
   ("the curve of a ring and a plane through its hole lies on both", tubedOnBoth tubeSurf (plane 1) qs),
   ("the curve of a ring and a plane that touches it inside lies on both", tubedOnBoth tubeSurf (plane 3) qs),
   ("the curve of a ring and a slanted plane lies on both", tubedOnBoth tubeSurf (.plane (vec 1 2 3) 5) qs),
   ("the curve of a ring and a bar through its tube lies on both",
     tubedOnBoth tubeSurf (.cyl (vec 4 0 0) (vec 0 0 1) 1) qs),
   ("the curve of a ring and a bar through its hole lies on both",
     tubedOnBoth tubeSurf (.cyl (vec 1 0 0) (vec 0 0 1) 9) qs),
   ("the curve of a ring and a cone lies on both", tubedOnBoth tubeSurf (.cone (vec 4 1 (-2)) (vec 0 0 1) (ratio 1 4)) qs),
   ("the curve of a ring and a ball lies on both", tubedOnBoth tubeSurf (.sphere (vec 4 1 1) 2) qs),
   ("the tracer's points where a ring meets a plane through its tube lie on the exact curve", tubedNearTraced (plane 4)),
   ("the tracer's points where a ring meets a plane through its hole lie on the exact curve", tubedNearTraced (plane 1)),
   ("the tracer's points where a ring meets a bar through its tube lie on the exact curve",
     tubedNearTraced (.cyl (vec 4 0 0) (vec 0 0 1) 1)),
   ("the tracer's points where a ring meets a ball lie on the exact curve", tubedNearTraced (.sphere (vec 4 1 1) 2)),
   ("the edges round a ring's tube where planes cut it are drawn through points on both, close together",
     [((1 : Rat), tube ∩ halfSpace (vec 1 0 0) 1), (4, tube ∩ halfSpace (vec 1 0 0) 4), (7 / 2, tube ∩ halfSpace (vec 1 0 0) (ratio 7 2)),
       (3, tube ∩ halfSpace (vec 1 0 0) 3)].all fun (k, s) => tubedDrawn s [tubeSurf, .plane (vec 1 0 0) (Surd.ofRat k)]),
   ("the edges round a ring's tube where a bar and a ball cut it are drawn through points on both, close together",
     tubedDrawn (tube \ Solid.cylinder (vec 4 1 (-2)) (vec 4 1 2) 1) [tubeSurf, .cyl (vec 4 1 0) (vec 0 0 1) 1] &&
       tubedDrawn (tube \ ball (vec 4 0 1) 1) [tubeSurf, .sphere (vec 4 0 1) 1]),
   ("the splines written to STEP for the edges round a ring's tube where planes cut it lie on both",
     [((1 : Rat), tube ∩ halfSpace (vec 1 0 0) 1), (4, tube ∩ halfSpace (vec 1 0 0) 4), (7 / 2, tube ∩ halfSpace (vec 1 0 0) (ratio 7 2))].all
       fun (k, s) => splinesOn s [tubeSurf, .plane (vec 1 0 0) (Surd.ofRat k)]),
   ("the splines written to STEP for the edges round a ring's tube where a bar cuts it lie on both",
     splinesOn (tube \ Solid.cylinder (vec 4 1 (-2)) (vec 4 1 2) 1) [tubeSurf, .cyl (vec 4 1 0) (vec 0 0 1) 1]),
   ("a plane across a torus's axis is not taken round its tube", (Surf.tubed tubeSurf (.plane (vec 0 0 1) 0)).toOption.isNone),
   ("a bar about a torus's axis is not taken round its tube",
     (Surf.tubed tubeSurf (.cyl (vec 0 0 0) (vec 0 0 1) 16)).toOption.isNone),
   ("a horn torus is not taken round its tube",
     (Surf.tubed (.torus (vec 0 0 0) (vec 0 0 1) 2 2) (plane 1)).toOption.isNone),
   ("a bar aslant a torus's axis is not taken round its tube",
     (Surf.tubed tubeSurf (.cyl (vec 4 0 0) (vec 0 1 1) 1)).toOption.isNone)]

/-- Parts without end that `boxed` makes, or that an edit leaves. Each is refused as having no end. -/
def endlessBoxed : List (String × Res Solid) :=
  [("the outside of a ball, boxed", outsideBall),
   ("the outside of a ring, boxed", boxed [(.torus (at_ 0 0 0) (at_ 0 0 1) 3 1, true)]),
   ("the outside of a ball above z = 0, boxed",
     boxed [(.sphere (at_ 0 0 0) 1, true), (.plane (at_ 0 0 (-1)) 0, false)]),
   ("a cylinder with one end, boxed", cupOpen),
   ("a cone above z = 1, boxed", boxed [(.cone (at_ 0 0 0) (at_ 0 0 1) 1, false), (.plane (at_ 0 0 (-1)) (-1), false)]),
   ("a paraboloid open upward, boxed", boxed [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 1 0, false)]),
   ("a block less a ball, its planes deleted", (b (-2) (-2) (-2) 2 2 2 \ ball (at_ 0 0 0) 1).edited fun s =>
     match s with | .plane .. => .ok none | s => .ok (some s)),
   ("a quarter of the spire between one of its planes only", spireQuarter false),
   ("the outside of the dome of the bench above its base", domeBare true),
   ("a paraboloid above z = 1, where it opens, boxed", paraboloidOpen)]

/-- Inputs that are not valid solids, or are not supported. Each must be refused, with no value given for it. -/
def refusals : List (String × Res Solid) :=
  let tall := c 0 0 0 0 0 10 5
  [("a wall along a cubic that goes evenly one way", do return prim [← cubicWall (vec 0 0 0) (vec 1 0 0) (vec 2 3 0) (vec 3 3 0) (vec 0 0 1) (vec 1 3 0)] none),
   ("a wall along a cubic on through where it crosses itself", do
     return prim [← cubicWall (vec 0 0 0) (vec 9 6 0) (vec (-6) 6 0) (vec 3 0 0) (vec 0 0 1) (vec 1 1 0)] none),
   ("a spheroid's parallel cut through its middle", do return (← (BrepBench.spheroid 6 3).grown 1) ∩ halfSpace (vec 0 0 1) 0),
   ("two spheroids' parallels that overlap", do
     let s ← (BrepBench.spheroid 6 3).grown 1
     return s ∪ (← s.moved (vec 3 0 0))),
   ("an elliptic cylinder's parallel cut aslant", do return (← (BrepBench.ovalDrum 5 3).shrunk 1) ∩ halfSpace (vec 1 0 1) 4),
   ("an elliptic cylinder's parallel and a rod along it", do
     return (← (BrepBench.ovalDrum 5 3).shrunk 1) \ Solid.cylinder (vec 0 0 (-1)) (vec 0 0 11) 1),
   ("a grown elliptic cylinder cut aslant by its end", do return (← (BrepBench.ovalDrum 5 3).grown 1) ∩ halfSpace (vec 1 0 1) 10),
   ("an elliptic rim cut back past where its normals meet", (BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 10) (fun _ => false) (.two 2 2)),
   ("an elliptic rim rounded wider than where it bends the most", (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 2),
   ("an elliptic cylinder with its rim rounded, cut across the round", do
     return (← (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 1) ∩ halfSpace (vec 0 0 1) (19 / 2)),
   ("an elliptic cylinder with its rim rounded, cut through its middle", do
     return (← (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 1) ∩ halfSpace (vec 1 0 0) 0),
   ("an elliptic cylinder with its rim cut back, cut through its middle", do
     return (← (BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 10) (fun _ => false) (.two 1 1)) ∩ halfSpace (vec 1 0 0) 0),
   ("a cylinder cut aslant, grown, and less itself", do
     let s := BrepBench.slantCut (root 2 / 2) (root 2 / 2)
     return (← s.grown 1) \ s),
   ("a spheroid shrunk past its least bend", (BrepBench.spheroid 6 3).shrunk 2),
   ("a hyperbola turned", revolvePath (5, 0) [.bend (5, 5) 4 (0, 5), .to (0, 0)]),
   ("a hyperbola drawn up", .ok (extrudePath (5, 0) [.bend (5, 5) 4 (0, 5), .to (0, 0)] 0 1)),
   ("a ring of elliptic section cut upright", do return (← ovalRing 10 0) ∩ halfSpace (vec 1 0 0) 0),
   ("a rod with its rim rounded to a quarter of an ellipse, halved", do return (← BrepBench.pin 5 10 1 3) ∩ halfSpace (vec 1 0 0) 0),
   ("such a rod grown", do (← BrepBench.pin 5 10 1 3).grown 1),
   ("a bevel that grows round a rim", tall.bevelledTo (fun p => p.z == 10) (fun _ => false) (fun p => .two (1 + p.x / 10) 1)),
   ("a bevel that grows until it is wider than its faces", (b 0 0 0 4 4 10).bevelledTo (fun p => p.x == 0 && p.y == 0) (fun _ => false) (fun p => .two (1 + p.z) 1)),
   ("a ball of radius 0", .ok (ball (at_ 0 0 0) 0)),
   ("a block less a cylinder of no length", .ok (b 0 0 0 1 1 1 \ c 0 0 0 0 0 0 1)),
   ("a rim rounded wider than its cylinder", filleted tall (fun p => p.z == 10) 6),
   -- Its corner fillets are bounded by planes that are not faces, and do not move with the walls.
   ("a rounded pocket with its walls moved and not its planes between", do
      let p := fun (x y : Rat) => ((Surd.ofRat x, Surd.ofRat y) : P2)
      let (start, legs) ← rounding [(p 10 10, 3), (p 40 10, 3), (p 40 30, 3), (p 10 30, 3)]
      (b 0 0 0 50 40 20 \ extrudePath start legs 5 20).edited fun s => match s with
        | .cyl c a _ => .ok (some (.cyl c a 16))
        | .plane n d =>
          let x := (d / (n.x + n.y + n.z)).abs
          if !n.z.isZero || x == 0 || x == 50 || (x == 40 && n.x.isZero) then .ok (some s)
          else .ok (some (.plane n ((if x == 10 then 9 else x + 1) * (n.x + n.y))))
        | _ => .ok (some s)),
   -- `filleted` rolls the ball on past the face's end. `rounded` does not, and the first would come out as 620 - 40 π.
   ("a wall's foot, rounded by radii of its edges wider than the wall is high",
     (b (-10) (-2) 0 10 0 10 ∪ b (-2) 0 0 0 3 10).rounded fun p => if p.x == 0 && p.y == 0 then some 4 else none),
   ("a step's edge, rounded by radii of its edges wider than its front",
     (b 0 0 0 20 5 10 ∪ b 0 5 0 10 6 10).rounded fun p => if p.x == 10 && p.y == 6 then some 2 else none),
   ("a block's edges all rounded wider than half of it", filleted (b 0 0 0 10 10 10) (fun _ => true) 6),
   ("a round of a radius below nothing", filleted (b 0 0 0 10 10 10) (fun _ => true) (-1)),
   ("an edge cut back past its face's other end", bevelled (b 0 0 0 4 10 10) (fun p => p.x == 0 && p.z == 10) (fun _ => false) (.two 6 6)),
   ("a solid that turns in, its edges all cut back", chamferAll (extrude [(0, 0), (20, 0), (20, 5), (5, 5), (5, 15), (0, 15)] 0 4) 1 false),
   ("a chamfer wider than its step's front, which would meet the front's plane below the step",
     bevelled (b 0 0 0 20 10 5 ∪ b 0 0 5 10 10 6) (fun p => p.x == 10 && p.z == 6) (fun _ => false) (.two 2 2)),
   -- Recipes without end.
   ("a half-space alone", .ok (halfSpace (at_ 1 0 0) 0)),
   ("a parabolic cylinder alone", .ok (parabolic (0, 0) (1, 1) (2, 0))),
   ("the outside of a ball, in a part with no box", .ok (prim [(.sphere (at_ 0 0 0) 1, true)] none)),
   ("a block and a half-space", .ok (b 0 0 0 1 1 1 ∪ halfSpace (at_ 0 0 1) (-5))),
   ("a half-space less a block", .ok (halfSpace (at_ 0 0 1) 5 \ b 0 0 0 2 2 2)),
   ("a slab of two half-spaces cut together", .ok (halfSpace (at_ 0 0 1) 1 ∩ halfSpace (at_ 0 0 (-1)) 0)),
   ("a cylinder cut on one side, in a part with no box",
     .ok (cutOnce (.cyl (at_ 0 0 0) (at_ 0 0 1) 1) (at_ 0 0 1) 1)),
   ("a cylinder cut on one side by a half-space",
     .ok (prim [(.cyl (at_ 0 0 0) (at_ 0 0 1) 1, false)] none ∩ halfSpace (at_ 0 0 1) 1)),
   ("a paraboloid cut on the side where it opens", .ok (cutOnce paraboloid (at_ 0 0 (-1)) (-1))),
   ("a paraboloid about an axis pointing down, cut on the side where it opens",
     .ok (cutOnce (paraboloid true) (at_ 0 0 1) 1)),
   ("a parallel with collinear axes between two planes outside a cylinder",
     .ok (prim [(collinearHusk, false), (.plane (at_ 0 0 1) 1, false), (.plane (at_ 0 0 (-1)) 1, false),
       (.cyl (at_ 0 0 0) (at_ 0 0 1) 1, true)] none)),
   ("a parallel with collinear axes inside a cylinder and outside a hyperboloid across it",
     .ok (prim [(collinearHusk, false), (.cyl (at_ 0 0 0) (at_ 0 1 0) 1, false),
       (.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 1, true)] none)),
   ("a hyperboloid of one sheet cut on one side",
     .ok (cutOnce (.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 1) (at_ 0 0 1) 1)),
   ("a cone cut on the side where it opens",
     .ok (cutOnce (.cone (at_ 0 0 0) (at_ 0 0 1) 1) (at_ 0 0 (-1)) (-1))),
   ("a turned parabola cut on the side where it opens", .ok (cutOnce turnedParabola (at_ 0 0 (-1)) (-2))),
   ("a saddle over a square, with no floor",
     .ok (planesOnly [(1, 0, 0, 10), (-1, 0, 0, 0), (0, 1, 0, 10), (0, -1, 0, 0)] ∩
       prim [(.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1), false)] none)),
   ("a paraboloid that opens downwards, cut below its tip, outside a cylinder along its axis the other way",
     .ok (prim [(paraboloid true, false), (.plane (at_ 0 0 1) (-1), false), (.cyl (at_ 0 0 0) (at_ 0 0 1) 1, true)]
       none)),
   ("a saddle over a strip, with a floor", .ok (planesOnly [(1, 0, 0, 10), (-1, 0, 0, 0), (0, 0, -1, 0)] ∩
     prim [(.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1), false)] none)),
   ("a bowl of half-spaces without end, slid", bowlOpen.slid (at_ 0 0 1)),
   ("a bowl of half-spaces without end, turned whole", bowlOpen.spin (at_ 10 0 0) (at_ 0 0 1)),
   ("a bowl of half-spaces without end, turned a quarter", bowlOpen.turn (at_ 10 0 0) (at_ 0 0 1) (1, 0) (0, 1)),
   ("an octant slid", octantOpen.slid (at_ 1 1 1)),
   ("an octant turned whole", octantOpen.spin (at_ 10 0 0) (at_ 0 0 1)),
   ("an octant turned a quarter", octantOpen.turn (at_ 10 0 0) (at_ 0 0 1) (1, 0) (0, 1))] ++ endlessBoxed

/-! ### Rounds that need one place on a face -/

/-- The cube of side 10 with its upper edges at `x = 10`, `y = 10`, `x = 0` and `y = 0` cut back by 1. -/
def cutRim : Solid := [(at_ 1 0 1, 19), (at_ 0 1 1, 19), (at_ (-1) 0 1, 9), (at_ 0 (-1) 1, 9)].foldl
  (fun s ((n, d) : P3 × Surd) => s ∩ halfSpace n d) (b 0 0 0 10 10 10)

/-- A block with its upper rim cut back by 1. -/
def chamferedRim : Res Solid := (b 0 0 0 20 12 10).bevelled (fun p => p.z == 10) (fun _ => false) (.two 1 1)

/-- Two ribs 8 high and 1 wide at the top that cross, one along each axis. -/
def crossedRibs : Solid := wedged 10 10 1 8 0 10 10 ∪
  prim [(.plane (vec 0 4 1) 10, false), (.plane (vec 0 (-4) 1) 10, false), (.plane (vec 0 0 1) 8, false),
    (.plane (vec 0 0 (-1)) 0, false), (.plane (vec 1 0 0) 10, false), (.plane (vec (-1) 0 0) 10, false)] none

/-- A cube with a hollow of a quarter circle of radius 1 along an upper edge. -/
def coved : Solid := b 0 0 0 10 10 10 \ cylinder (vec 10 (-1) 10) (vec 10 11 10) 1

/-- The outline of a step 1 high. -/
def lowStep : List (Surd × Surd) := [(0, 0), (10, 0), (10, 4), (5, 4), (5, 5), (0, 5)]

/-- A step whose front rises from 1 high at `y = 0` to 3 at `y = 10`. -/
def risingStep : Solid := b 0 0 0 10 10 4 ∪ (b 0 0 4 5 10 10 ∩ halfSpace (vec 0 (-1) 5) 25)

/-- A post of radius 2 on a plate, `c` along the way to the plate's upper edge at `x = 10`. -/
def postOn (c : Surd) : Solid := b (-10) (-10) 0 10 10 4 ∪ cylinder (vec c 0 4) (vec c 0 9) 2

/-- A step's floor with a hole of radius 2 in it, about `x = c`. -/
def holeBy (c : Surd) : Solid := (b 0 (-10) 0 20 10 4 ∪ b 0 (-10) 4 4 10 10) \ cylinder (vec c 0 (-1)) (vec c 0 5) 2

/-- A block with a hole of radius 3 whose floor is at `z = 2`. -/
def blindHole : Solid := b (-10) (-10) 0 10 10 10 \ cylinder (vec 0 0 2) (vec 0 0 12) 3

/-- `s` with a round of radius `r` along each edge that `pick` holds for. -/
def roundedBy (s : Solid) (pick : P3 → Bool) (r : Surd) : Res Solid := s.rounded fun p => if pick p then some r else none

/-- Whether `p` is on the circle about the axis through `x = c` with the radius `r`. -/
def onRim (c r : Surd) (p : P3) : Bool := (p.x - c) * (p.x - c) + p.y * p.y == r * r

/-- The upper edges of `crossedRibs` along its first rib, or along both. -/
def ribEdges (both : Bool) (p : P3) : Bool :=
  let h := ratio 1 2
  p.z == 8 && (p.x == h || p.x == -h || both && (p.y == h || p.y == -h))

/-- Rounds that meet across narrow faces, or that just leave each other room. Each volume is worked out apart from the
kernel, by integrating the sections' areas over the height. -/
def meetingRounds : List (String × Res Solid × String) :=
  let rim := fun (p : P3) => p.z == 10 || p.z == 9
  let one := fun (p : P3) => (p.x == 9 && p.z == 10) || (p.x == 10 && p.z == 9)
  let step := extrude lowStep 0 3
  let front := fun (p : P3) => p.x == 5 && (p.y == 4 || p.y == 5)
  let turned := revolve lowStep
  let round := fun (p : P3) => (p.z == 4 || p.z == 5) && onRim 0 5 p
  let corner := b 0 0 0 10 10 10 ∩ halfSpace (vec 1 0 1) 19 ∩ halfSpace (vec 0 1 1) 19
  [("a block's chamfered rim rounded across the chamfer", do roundedBy (← chamferedRim) rim 2, "2348.129780706"),
   ("a pocket's, at its ceiling", roundedBy (b (-5) (-5) 1 15 15 12 \ cutRim)
     (fun p => rim p && !(p.x == -5 || p.x == 15 || p.y == -5 || p.y == 15)) 2, "3531.268442981"),
   ("one of two strips that meet", roundedBy corner one 2, "986.912245427"),
   ("two strips that meet, each by its own radius", corner.rounded fun p => if one p then some 2 else
     if (p.y == 9 && p.z == 10) || (p.y == 10 && p.z == 9) then some 3 else none, "973.477240993"),
   ("one of two ribs that cross", roundedBy crossedRibs (ribEdges false) 1, "846.108941390"),
   ("two ribs that cross, with room", roundedBy crossedRibs (ribEdges true) (ratio 1 4), "876.771578810"),
   ("the two edges of a hollow of a quarter circle, with room", roundedBy coved one 2, "988.364682201"),
   ("a step's upper edge and foot, which just fit", roundedBy step front (ratio 1 2), "135.000000000"),
   ("the same turned", roundedBy turned round (ratio 1 2), "1335.252174165"),
   ("a step's upper edge and foot, the second ball rolling over the first round", step.filleted front (ratio 3 4),
     "135.128679656"),
   ("the same turned, one after the other", turned.filleted round (ratio 3 4), "1336.726362992"),
   ("the floor of a hole rounded up to its axis", roundedBy blindHole (·.z == 2) 3, "3802.079662824")]

/-- An upright edge under a ball, and one under a cone, rounded by 1, 2 and 3. The round ends in a crossing. The volumes are
integrals over the square, computed by another program. -/
def roundsUnderTops : List (String × Res Solid × String) :=
  let dome := block (vec 0 0 0) (vec 10 10 20) ∩ ball (vec 5 5 0) 15
  let roof := block (vec 0 0 0) (vec 10 10 40) ∩ prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none
  let row := fun (name : String) (s : Solid) (r : Surd) (want : String) =>
    (s!"an edge under {name}, rounded by {r}", s.filleted (fun p => p.x == 0 && p.y == 0) r, want)
  [row "a dome" dome 1 "1440.033983066", row "a dome" dome 2 "1431.287496975", row "a dome" dome 3 "1416.506418148",
   row "a cone" roof 1 "2612.414662019", row "a cone" roof 2 "2597.192845687", row "a cone" roof 3 "2571.369778989"]

/-- Rounds that need one place on a face, and where nothing says what is to be there. Each is refused with that reason. -/
def crowdedRounds : List (String × Res Solid × String) :=
  let one := fun (p : P3) => (p.x == 9 && p.z == 10) || (p.x == 10 && p.z == 9)
  let place := "that need one place on a face"
  let low := fun (p : P3) => p.x == 5 && !(p.y == 0) && !(p.y == 10)
  let pin := prim [(.plane (vec 1 0 1) 21, false), (.plane (vec (-1) 0 (-1)) (-18), false), (.plane (vec 1 0 (-1)) (ratio 1 4), false),
    (.plane (vec (-1) 0 1) (ratio 1 4), false), (.plane (vec 0 1 0) 6, false), (.plane (vec 0 (-1) 0) (-4), false)] none
  let boss := b 0 0 0 20 20 4 ∪ b 5 5 4 15 15 10
  let bossed := fun (p : P3) => (p.x == 15 && p.y == 15) || (p.z == 4 && ((p.x == 15 && p.y == 10) || (p.y == 15 && p.x == 10)))
  let edge := fun (x : Surd) (p : P3) => p.z == 4 && p.x == x
  let wall := (Solid.cylinder (vec 0 0 0) (vec 0 0 10) 10 \ b (-11) (-11) (-1) 0 0 11) \
    (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 11) 9 ∩ halfSpace (vec 0 1 0) 0 ∩ halfSpace (vec (-24) (-7) 0) 0)
  [("two ribs that cross, with no room", roundedBy crossedRibs (ribEdges true) 1, "whose two edges do not start and stop together"),
   ("the two edges of a hollow of a quarter circle, with no room", roundedBy coved one 3, "which is curved"),
   ("a strip with a pin on it", roundedBy (b 0 0 0 10 10 10 ∩ halfSpace (vec 1 0 1) 19 ∪ pin) one 2,
     "which does not run from one edge to the other"),
   ("a step's upper edge and foot", roundedBy (extrude lowStep 0 3) (fun p => p.x == 5 && (p.y == 4 || p.y == 5)) (ratio 3 4), place),
   ("the same turned", roundedBy (revolve lowStep) (fun p => (p.z == 4 || p.z == 5) && onRim 0 5 p) (ratio 3 4), place),
   ("a step whose upper edge's round takes all of its front", (extrude lowStep 0 3).rounded fun p => if p.x == 5 && p.y == 5 then
     some 1 else if p.x == 5 && p.y == 4 then some (ratio 1 4) else none, place),
   ("a foot and an upper edge that meet at a corner, the upper edge's round taking all of the height",
     (b 0 0 0 20 20 4 ∪ b 5 5 4 15 15 6).rounded fun p => if p.z == 4 && p.y == 5 && p.x == 10 then some 1 else
       if p.z == 6 && p.x == 15 then some 2 else none, place),
   ("a step that rises, at its low end", roundedBy risingStep low (ratio 3 4), place),
   ("an upright edge of a boss and its foot", roundedBy boss bossed 1, place),
   ("a post's foot and the plate's edge beside it", roundedBy (postOn (ratio 13 2)) (fun p => edge 10 p || p.z == 4 && onRim (ratio 13 2) 2 p) 1,
     place),
   ("a wall's foot and the rim of a hole beside it", roundedBy (holeBy (ratio 15 2)) (fun p => edge 4 p || p.z == 4 && onRim (ratio 15 2) 2 p) 1,
     place),
   ("the edges of a web 1 thick beside a slot, one longer than the other", (b 0 0 0 14 11 9 \ b 2 (-1) 1 4 12 10).rounded fun p =>
     if p == vec 7 0 0 || p == vec 3 0 1 then some 1 else none, "there is no room for it between the faces"),
   ("both edges of a bar's chamfer, with a wall on a part of the top", ((b 0 0 0 40 10 10 ∩ halfSpace (vec 0 1 1) 19) ∪
     b 10 0 10 40 9 15).rounded fun p => if p == vec 5 9 10 || p == vec 20 10 9 then some 2 else none,
     "whose two edges do not start and stop together"),
   -- The inner arc is near one end of the outer one, so that the tangent there has all of it on the far side.
   ("the two arcs of a wall's upper rim, 1 apart, the inner one shorter", wall.rounded fun p =>
     if drumRim 10 10 p || drumRim 9 10 p then some 1 else none, "there is no room for it between the faces"),
   ("the floor of a hole, wider than the hole", roundedBy blindHole (·.z == 2) 4, "does not fit a face beside its edge"),
   ("the same by a fillet", blindHole.filleted (·.z == 2) 4, "does not fit a face beside its edge")]

/-- Inputs that are not valid solids, each refused by a check of its own. Each must be refused, and the reason must
contain the words given, so that it is that check which refuses it. -/
def reasons : List (String × Res Solid × String) :=
  let numbers := "whose numbers are not those of a surface of its kind"
  [("a block cut by a half-space with no normal", .ok (b 0 0 0 1 1 1 ∩ halfSpace (at_ 0 0 0) 0), s!"a plane ((0, 0, 0) · x = 0) {numbers}"),
   ("a block of no height", .ok (b 0 0 0 1 1 0), "a block with a side of no length"),
   ("a block with its corners in the other order", .ok (b 1 1 1 0 0 0),
     "a block whose corners are in the other order along x, from 1 down to 0"),
   ("a block with its corners in the other order along one axis", .ok (b 0 0 5 1 1 2),
     "a block whose corners are in the other order along z, from 5 down to 2"),
   ("a block less one with its corners in the other order", .ok (b 0 0 0 4 4 4 \ b 3 3 3 1 1 1),
     "a block whose corners are in the other order along x, from 3 down to 1"),
   ("a block with its corners in the other order along y", .ok (b 0 5 0 1 2 1),
     "a block whose corners are in the other order along y, from 5 down to 2"),
   ("an outline drawn up to below where it starts", .ok (extrude [(1, 1), (3, 1), (3, 3), (1, 3)] 4 0),
     "an outline drawn up whose heights are in the other order, from 4 down to 0"),
   ("an outline of legs drawn up to below where it starts", .ok (extrudePath (1, 1) [.to (3, 1), .to (3, 3), .to (1, 3)] 4 0),
     "an outline drawn up whose heights are in the other order, from 4 down to 0"),
   ("a block less an outline drawn up to below where it starts",
     .ok (b 0 0 0 4 4 4 \ extrude [(1, 1), (3, 1), (3, 3), (1, 3)] 5 (-1)),
     "an outline drawn up whose heights are in the other order, from 5 down to -1"),
   ("an elliptic cylinder up to below where it starts", .ok (ellipticCylinder 2 1 4 0),
     "an elliptic cylinder whose heights are in the other order, from 4 down to 0"),
   ("a quadric up to below where it starts", .ok (quadric 1 0 0 2 0),
     "a quadric whose heights are in the other order, from 2 down to 0"),
   ("a round across a narrow face that is curved",
     (narrowed ∪ (cylinder (vec 8 0 8) (vec 8 10 8) (root 5) ∩ b 0 0 0 10 10 10)).rounded stripRounds, "which is curved"),
   ("a round across a narrow face in two strips, with a groove between them",
     (narrowed \ prim [(.plane (vec 1 0 (-1)) (ratio 1 5), false), (.plane (vec (-1) 0 1) (ratio 1 5), false),
       (.plane (vec (-1) 0 (-1)) (-18), false)] none).rounded stripRounds, "which does not run from one edge to the other"),
   ("a round across a narrow face with a notch in one of its edges",
     (narrowed \ block (vec (ratio 47 5) (-1) 0) (vec 11 3 (ratio 48 5))).rounded stripRounds,
     "whose two edges do not start and stop together"),
   -- Where they cross, one of the points along the crossing is on no fibre of the cone.
   ("a cone and an elliptic cylinder that cross in a curve lost on the way",
     .ok (frustum (vec 0 0 (-3)) (vec 1 1 3) 1 2 ∪ ellipticCylinder 1 2 (-1) 1), "is lost on the way along it"),
   ("a lemon whose disc does not reach its axis", .ok (ring (at_ 0 0 0) (at_ 0 0 1) (-2) 1), s!"-2 and 1) {numbers}"),
   ("a quadric of no points", .ok (quadric (-1) 0 0 0 1), s!"a quadric {numbers}"),
   ("a quadric of only its axis", .ok (quadric 0 0 0 0 1), s!"a quadric {numbers}"),
   ("a quadric of no height", .ok (quadric 1 0 0 1 1), "a quadric of no height"),
   ("an elliptic cylinder of no width", .ok (ellipticCylinder 0 1 0 1), "an elliptic cylinder with no width or no height"),
   ("an elliptic cylinder of no height", .ok (ellipticCylinder 1 1 1 1), "an elliptic cylinder with no width or no height"),
   ("a block cut by a parabola through three points on a line", .ok (b 0 0 0 1 1 1 ∩ parabolic (0, 0) (1, 1) (2, 2)),
     "a parabola through three points on a line"),
   ("an outline drawn up by no height", .ok (extrude [(0, 0), (1, 0), (0, 1)] 1 1), "an outline drawn up by no height"),
   ("a path drawn up by no height", .ok (extrudePath (0, 0) [.to (1, 0), .to (0, 1)] 1 1), "an outline drawn up by no height"),
   ("an outline of three points on a line", .ok (extrude [(0, 0), (1, 0), (2, 0)] 0 1), "an outline whose signed area is zero"),
   ("an outline of three points on a line, turned", .ok (revolve [(1, 0), (2, 0), (3, 0)]), "an outline whose signed area is zero"),
   -- Its two loops go round opposite ways.
   ("an outline that crosses itself into two equal loops", .ok (extrude [(0, 0), (1, 1), (1, 0), (0, 1)] 0 1),
     "an outline whose signed area is zero"),
   ("a sector of no angle", .ok (sector (c 0 0 0 0 0 1 1) 0 0), "a sector of no angle"),
   ("a cylinder grown by minus its radius", (c 0 0 0 0 0 1 1).grown (-1), "its size is below 0"),
   ("a ring grown by minus its tube", (ring (at_ 0 0 0) (at_ 0 0 1) 3 1).grown (-1), "its size is below 0"),
   ("a block and what is outside a cone of no slope", .ok (b 2 2 2 3 3 3 ∩ prim [(.cone (at_ 0 0 0) (at_ 0 0 1) 0, true)] none),
     s!"tan² = 0) {numbers}"),
   ("a block and what is outside a cylinder of no radius", .ok (b 2 2 2 3 3 3 ∩ prim [(.cyl (at_ 0 0 0) (at_ 0 0 1) 0, true)] none),
     s!"r² = 0) {numbers}"),
   ("a block and an elliptic cylinder of two axes along one line",
     .ok (b 0 0 0 1 1 1 ∩ prim [(.tube (at_ 0 0 0) (at_ 1 0 0) (at_ 2 0 0), false)] none), s!"an elliptic cylinder {numbers}"),
   ("a block and a turned conic that does not vary",
     .ok (b 0 0 0 1 1 1 ∩ prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨0, 0, 0, 0, 0, 1⟩, false)] none), s!"a turned conic {numbers}"),
   ("a ring cut through its tube by a plane", .ok (tube ∩ halfSpace (vec 1 0 0) 4), "a torus's face with a crossing for an edge is not measured"),
   ("a ring cut through its hole by a plane", .ok (tube ∩ halfSpace (vec 1 0 0) 1), "a torus's face with a crossing for an edge is not measured"),
   ("a ring cut by a plane that touches it inside", .ok (tube ∩ halfSpace (vec 1 0 0) 3), "a torus's face with a crossing for an edge is not measured"),
   ("a ring less a bar through its tube", .ok (tube \ Solid.cylinder (vec 4 0 (-2)) (vec 4 0 2) 1), "a torus's face with a crossing for an edge is not measured"),
   -- Its flat face has one outline, of two edges round the tube that meet at its two vertices.
   ("a ring cut through its tube by a plane, hollowed with its round face open",
     (tube ∩ halfSpace (vec 1 0 0) 4).hollowed (ratio 1 4) (· matches .torus ..), "a flat face with an edge that is no line or circle"),
   ("a pyramid of four sides wrapped, one of them open",
     (let (s, side) := fourSided; s.wrapped 1 fun f => (f.same side).isSome),
     "a shell at a corner where an opening meets two edges between kept faces"),
   ("its mirror image wrapped", (let (s, side) := fourSided true; s.wrapped 1 fun f => (f.same side).isSome),
     "a shell at a corner where an opening meets two edges between kept faces"),
   -- What is nearest to its tip is bounded by every line of the cone, not by the two edges alone.
   ("half a cone, grown", (halfCone 4 true).grown 1, "the region about a cone's tip that edges run to"),
   ("the other half, grown", (halfCone 4 false).grown 1, "the region about a cone's tip that edges run to"),
   ("a block with half a cone for a cavity, shrunk",
     (block (vec (-6) (-6) (-3)) (vec 6 6 8) \ halfCone 4 true).shrunk (ratio 1 2),
     "the region about a cone's tip that edges run to"),
   ("a bowl hollowed with its flat face open, which leans in over the round one",
     (ball (at_ 0 0 0) 5 ∩ halfSpace (at_ 0 0 1) 2).hollowed 1 (· matches .plane ..),
     "a shell's wall that runs on past a curved face to an opening"),
   ("an outline whose sides cross", .ok (extrude [(0, 0), (2, 2), (2, 0), (0, 1)] 0 1),
     "an outline that crosses or touches itself: its sides from (0, 0) to (2, 2) and from (2, 0) to (0, 1) meet"),
   ("an outline whose sides cross, turned", .ok (revolve [(1, 0), (3, 2), (3, 0), (1, 1)]), "an outline that crosses or touches itself"),
   ("a star of five points drawn in one line", .ok (extrude [(0, 3), (2, -3), (-3, 1), (3, 1), (-2, -3)] 0 1),
     "an outline that crosses or touches itself"),
   ("a square with a slit", .ok (extrude [(0, 0), (2, 0), (2, 2), (1, 2), (1, 1), (1, 2), (0, 2)] 0 1),
     "an outline that crosses or touches itself: its sides from (2, 2) to (1, 2) and from (1, 1) to (1, 2) meet"),
   ("a square with a slit, as a path", .ok (extrudePath (0, 0) [.to (2, 0), .to (2, 2), .to (1, 2), .to (1, 1), .to (1, 2), .to (0, 2)] 0 1),
     "an outline that crosses or touches itself: its side from (2, 2) to (1, 2) and side from (1, 1) to (1, 2) meet"),
   ("a square with a slit, turned", .ok (revolve [(1, 0), (3, 0), (3, 2), (2, 2), (2, 1), (2, 2), (1, 2)]), "an outline that crosses or touches itself"),
   ("a square with a slit, turned as a path", revolvePath (1, 0) [.to (3, 0), .to (3, 2), .to (2, 2), .to (2, 1), .to (2, 2), .to (1, 2)],
     "an outline that crosses or touches itself"),
   ("an L with a slit", .ok (extrude [(0, 0), (4, 0), (4, 2), (2, 2), (1, 1), (2, 2), (2, 4), (0, 4)] 0 1), "an outline that crosses or touches itself"),
   ("a square with a spike out of it", .ok (extrude [(0, 0), (2, 0), (2, 2), (1, 2), (1, 3), (1, 2), (0, 2)] 0 1),
     "an outline that crosses or touches itself"),
   ("two squares that touch at a corner", .ok (extrude [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (1, 2), (1, 1), (0, 1)] 0 1),
     "an outline that crosses or touches itself: its sides from (1, 0) to (1, 1) and from (1, 2) to (1, 1) meet"),
   ("an outline that touches itself, one part of it a sheet", .ok (extrude [(2, 0), (0, 2), (1, 0), (0, 1), (0, 0)] 0 1),
     "an outline that crosses or touches itself"),
   ("a path that crosses itself", .ok (extrudePath (0, 0) [.to (1, 1), .to (1, 0), .to (0, 1)] 0 1), "an outline that crosses or touches itself"),
   ("a path that crosses itself, turned", revolvePath (1, 0) [.to (2, 1), .to (2, 0), .to (1, 1)], "an outline that crosses or touches itself"),
   ("a path of three points on a line", .ok (extrudePath (0, 0) [.to (1, 0), .to (2, 0)] 0 1), "an outline that crosses or touches itself"),
   ("a side that crosses an arc", .ok (extrudePath (0, 0) [.arc (1, 0) true (2, 0), .to (0, -2), .to (0, 0)] 0 1),
     "an outline that crosses or touches itself: its arc from (0, 0) to (2, 0) and side from (2, 0) to (0, -2) meet"),
   ("a side that crosses a conic arc", .ok (extrudePath (0, 0) [.bend (2, 4) 1 (4, 0), .to (0, 1), .to (0, 0)] 0 1),
     "an outline that crosses or touches itself: its conic arc from (0, 0) to (4, 0) and side from (4, 0) to (0, 1) meet"),
   ("an arc that touches a conic arc", .ok (extrudePath (0, 0) [.bend (2, 4) 1 (4, 0), .arc (2, 0) true (0, 0)] 0 1),
     "an outline that crosses or touches itself: its conic arc from (0, 0) to (4, 0) and arc from (4, 0) to (0, 0) meet"),
   ("two whole circles, one inside the other, through one point",
     .ok (extrudePath (0, 0) [.arc (1, 0) true (0, 0), .arc (2, 0) true (0, 0)] 0 1),
     "an outline that crosses or touches itself: its arc from (0, 0) to (0, 0) ends where it starts, among other legs"),
   ("three whole circles through one point", .ok (extrudePath (0, 0) [.arc (1, 0) true (0, 0), .arc (2, 0) true (0, 0),
     .arc (-1, 0) true (0, 0)] 0 1), "an outline that crosses or touches itself: its arc from (0, 0) to (0, 0) ends where it starts"),
   ("two whole circles, one inside the other, through one point, turned",
     revolvePath (0, 0) [.arc (1, 0) true (0, 0), .arc (2, 0) true (0, 0)], "ends where it starts, among other legs"),
   ("a path with no legs", .ok (extrudePath (0, 0) [] 0 1), "an outline with no legs"),
   ("a path of one point", .ok (extrudePath (0, 0) [.to (0, 0)] 0 1), "an outline with no legs"),
   ("an arc that ends off its circle", .ok (extrudePath (1, 0) [.arc (0, 0) true (0, 2), .to (1, 0)] 0 1),
     "an arc that ends off its circle"),
   ("a conic arc of weight zero", .ok (extrudePath (0, 0) [.bend (1, 1) 0 (2, 0)] 0 1), "a conic arc whose weight is not above zero"),
   ("a conic arc whose pole is between its ends", .ok (extrudePath (0, 0) [.bend (1, 0) 1 (2, 0), .to (1, 1)] 0 1),
     "a conic arc whose pole is on the line through its ends"),
   ("a triangle behind the axis, turned", .ok (revolve [(-3, 0), (-1, 0), (-1, 1)]),
     "an outline that reaches past the axis, to ρ below 0"),
   ("a square behind the axis, turned", .ok (revolve [(-2, 0), (-1, 0), (-1, 1), (-2, 1)]), "an outline that reaches past the axis"),
   ("a square that touches the axis from behind, turned", .ok (revolve [(-1, 0), (0, 0), (0, 1), (-1, 1)]),
     "an outline that reaches past the axis"),
   ("a three-quarter disc that reaches past the axis, turned", revolvePath (0, 0) [.to (1, 0), .arc (0, 0) false (0, 1), .to (0, 0)],
     "an outline that reaches past the axis"),
   ("an arc behind the axis, turned", revolvePath (0, -1) [.arc (1, 0) false (0, 1), .to (0, -1)], "an outline that reaches past the axis"),
   ("a conic arc that reaches past the axis, turned", revolvePath (1, -1) [.bend (-2, 0) 1 (1, 1), .to (1, -1)],
     "an outline that reaches past the axis"),
   ("a ball as a turned circle", .ok (prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, 0, 0, -1⟩, false)] none), s!"a turned conic {numbers}"),
   ("a ball as a turned circle, in its box",
     .ok (prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, 0, 0, -1⟩, false)] (some ⟨(-1, -1, -1), (1, 1, 1)⟩)), s!"a turned conic {numbers}"),
   ("a spheroid as a turned ellipse", .ok (prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 4, 0, 0, -1⟩, false)] none),
     s!"a turned conic {numbers}"),
   ("a block and a turned conic of no points", .ok (b 0 0 0 1 1 1 ∩ prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 0, 0, 0, 1⟩, false)] none),
     s!"a turned conic {numbers}"),
   ("a block and a turned conic of only its axis",
     .ok (b 0 0 0 1 1 1 ∩ prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 0, 0, 0, 0⟩, false)] none), s!"a turned conic {numbers}"),
   ("a block and a turned conic of a line given twice",
     .ok (b 0 0 0 1 1 1 ∩ prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 0, -2, 0, 1⟩, false)] none), s!"a turned conic {numbers}"),
   ("a block and an ellipsoid whose axes are not square to each other",
     .ok (b (-2) (-2) (-2) 2 2 2 ∩ prim [(.egg (at_ 0 0 0) (at_ 1 0 0) (at_ 1 1 0) (at_ 0 1 1), false)] none), s!"an ellipsoid {numbers}"),
   ("such an ellipsoid slid", (prim [(.egg (at_ 0 0 0) (at_ 1 0 0) (at_ 1 1 0) (at_ 0 1 1), false)] none).slid (at_ 1 0 0),
     s!"an ellipsoid {numbers}"),
   ("a conic arc from the axis back to it, turned", revolvePath (0, -1) [.bend (2, 0) (1 / 4) (0, 1), .to (0, -1)],
     "a turned conic's face that reaches its axis is not measured"),
   ("a parabola from the axis back to it, turned", revolvePath (0, -1) [.bend (2, 0) 1 (0, 1), .to (0, -1)],
     "a turned conic's face that reaches its axis is not measured"),
   ("a hyperbola from the axis back to it, turned", revolvePath (0, -1) [.bend (2, 0) 4 (0, 1), .to (0, -1)],
     "a turned conic's face that reaches its axis is not measured"),
   ("a conic arc from the axis to a side, turned", revolvePath (0, -1) [.bend (2, 0) (1 / 4) (1, 1), .to (0, 1), .to (0, -1)],
     "a turned conic's face that reaches its axis is not measured"),
   -- Each face of these runs between two rims, and past the axis on the way.
   ("a turned circle through its axis, above one plane and below another",
     .ok (prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, -1, 0, -1⟩, false)] none ∩
       (halfSpace (at_ 0 0 (-1)) (ratio (-1) 2) ∪ halfSpace (at_ 0 0 1) (ratio (-1) 2))),
     "a turned conic's face that reaches its axis is not measured"),
   ("a turned parabola through its axis, within a cylinder",
     .ok (prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨0, 0, 1, -1, 0, -1⟩, false)] none ∩
       Solid.cylinder (vec 0 0 (ratio (-3) 2)) (vec 0 0 (ratio 3 2)) 3),
     "a turned conic's face that reaches its axis is not measured"),
   ("a square behind the axis, cut at the axis and turned", .ok (revolveCut [(-2, 0), (-1, 0), (-1, 1), (-2, 1)]),
     "an outline with no point off the axis at ρ above 0"),
   ("the hull of two points", .ok (hull [at_ 0 0 0, at_ 1 0 0]), "a hull of points that span no solid"),
   ("the hull of three points on a line", .ok (hull [at_ 0 0 0, at_ 1 0 0, at_ 2 0 0]), "a hull of points that span no solid"),
   ("the hull of four points in one plane", .ok (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 1 1 0]),
     "a hull of points that span no solid"),
   ("the hull of no points", .ok (hull []), "a hull of points that span no solid"),
   ("a point slid", .ok (slidHull [at_ 0 0 0] (at_ 1 0 0)), "a hull of points that span no solid"),
   ("a square slid within its plane", .ok (slidHull [at_ 0 0 0, at_ 1 0 0, at_ 1 1 0, at_ 0 1 0] (at_ 1 1 0)),
     "a hull of points that span no solid"),
   ("a block cut by the hull of two points", .ok (b 0 0 0 1 1 1 ∩ hull [at_ 0 0 0, at_ 1 0 0]),
     "a hull of points that span no solid"),
   ("a block and the hull of two points", .ok (b 0 0 0 1 1 1 ∪ hull [at_ 0 0 0, at_ 1 0 0]),
     "a hull of points that span no solid"),
   ("a loft of two squares in one plane",
     loft [at_ 0 0 0, at_ 40 0 0, at_ 40 40 0, at_ 0 40 0] [at_ 10 10 0, at_ 30 10 0, at_ 30 30 0, at_ 10 30 0],
     "a hull of points that span no solid")]

/-- The refusal that stands in place of `r`, if there is one. -/
def refusalOf {α : Type} (r : Res α) : Option Refusal :=
  match r with
  | .error why => some why
  | .ok _ => none

/-- Refusals of each kind, told apart by their kinds and not by their sentences, and what some of them are about. -/
def kindChecks : List (String × Bool) :=
  let refusal := fun (s : Res Solid) => refusalOf (s.bind report)
  let flat := Surf.plane (vec 0 0 1) 0
  let thin := Val.acos (ratio 1 3) - Val.acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 600)))
  let parallel : Res Solid := do return (← (BrepBench.spheroid 6 3).grown 1) ∩ halfSpace (vec 0 0 1) 0
  -- A torus that a ball cuts, and one that a bar crosses aslant, where the kernel has no exact curve for the crossing.
  let cut : Res Solid := .ok (ring (at_ (-1) 2 1) (at_ 0 1 0) 5 3 ∪ ball (at_ 2 (-1) 2) 2)
  let crossed : Res Solid := .ok (Solid.cylinder (at_ (-1) (-4) 1) (at_ 0 6 1) 3 ∪ ring (at_ (-2) 2 1) (at_ 0 1 0) 4 2)
  -- An elliptic drum with a round boss on its top, its rim nearer the boss than a round of 5/2 reaches.
  let bossed : Res Solid := .ok (BrepBench.ovalDrum 5 (Surd.ofRat (9 / 2)) ∪ c 0 0 0 0 0 12 3)
  let given : Refusal := { kind := .noRoot, why := "x", operands := [.number 1] }
  -- Each surface a refusal is about is a surface of the recipe: where the boundary is not built, in the recipe's own
  -- numbers, and where it is not measured, not always in the same numbers.
  let ofRecipe := fun (s : Res Solid) (r : Refusal) => s.toOption.any fun s => r.surfs.all s.surfsOf.contains
  let alike := fun (s : Res Solid) (r : Refusal) =>
    s.toOption.any fun s => r.surfs.all fun t => s.surfsOf.any fun u => (t.same u).isSome
  [("a sentence thrown is a refusal of no kind, written as that sentence",
     (refusalOf (throw "no reason" : Res Unit)).map (fun r => (r.kind, toString r)) == some (.unclassified, "no reason")),
   ("a ball of radius 0 is not a solid, and the refusal is about its radius",
     (refusal (.ok (ball (vec 0 0 0) 0))).map (fun r => (r.kind, r.numbers)) == some (.invalid, [0])),
   ("a block cut by a half-space with no normal is not a solid, and the refusal is about that plane",
     (refusal (.ok (block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec 0 0 0) 0))).map (fun r => (r.kind, r.surfs)) ==
       some (.invalid, [.plane (vec 0 0 0) 0])),
   ("a block with its corners in the other order is not a solid, and the refusal is about the corners",
     (refusal (.ok (b 1 1 1 0 0 0))).map (fun r => (r.kind, r.operands)) ==
       some (.invalid, [.point (at_ 1 1 1), .point (at_ 0 0 0)])),
   -- The strip's own tag is not on it, though the strip is a face of both edges.
   ("a round across a narrow strip carries the tags of the faces that it runs between",
     (narrowed.rounded stripRounds).toOption.any fun s =>
       (s.surfTags.filter fun (f, _) => f matches .cyl ..).map (·.2) == [["block"]]),
   -- Worked out by integrating the section over the height. The two rounds meet at a corner of the top alone.
   ("an upright edge rounded by 1 beside an edge of the top rounded by 6",
     ((b 0 0 0 20 20 10).rounded fun p => if p.x == 20 && p.y == 20 then some 1 else if p.x == 20 && p.z == 10 then some 6 else
       none).toOption.any fun s => (s.report.toOption.bind (·.volume.decimal? 12)) == some "3844.315421479549"),
   ("a round of a radius below nothing is not a solid, and the refusal is about its radius",
     (refusalOf (filleted (block (vec 0 0 0) (vec 10 10 10)) (fun _ => true) (-1))).map (fun r => (r.kind, r.numbers)) ==
       some (.invalid, [-1])),
   ("a spheroid's parallel cut through its middle is not supported, and the refusal is about two of its surfaces",
     (refusal parallel).any fun r => r.kind == .unsupported && r.surfs.length == 2 && ofRecipe parallel r),
   ("six planes that end past the box they are given bound the whole cube",
     (report (prim [(.plane (vec 1 0 0) 1, false), (.plane (vec (-1) 0 0) 1, false), (.plane (vec 0 1 0) 1, false),
       (.plane (vec 0 (-1) 0) 1, false), (.plane (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 1, false)]
       (some ⟨(0, 0, 0), (1, 1, 1)⟩))).toOption.any fun r => r.exactness == .exact && (r.volume - Val.ofSurd (Surd.ofRat 8)).isZero),
   ("two copies of one plane touch too closely to be told apart, and the refusal is about both and the point",
     (refusalOf (Brep.usesAt [flat, flat] (.or (.lit 0 false) (.lit 1 false)) [0, 1] (vec 0 0 0) (vec 1 0 0))).map
       (fun r => (r.kind, r.operands)) == some (.tooClose, [.surf flat, .surf flat, .point (vec 0 0 0)])),
   ("where a chamfer ends at a slope beside a high pillar is not decided",
     (refusal (bevelled (rising ∪ block (vec (ratio 1 2) 0 0) (vec 10 10 400)) (fun p => p.x == 0 && p.y == 0 && p.z == 5)
       (fun _ => false) (.two 1 1))).map (·.kind) == some .undecided),
   ("the sign of two arcs all but equal is not decided, and the refusal is about their difference",
     (refusalOf (signOf "a sign" thin)).map (fun r => (r.kind, r.operands)) == some (.undecided, [.measure thin])),
   ("the root of a number below zero is not given",
     (refusalOf (rootOf "a number" (-1))).map (·.kind) == some .noRoot),
   ("digits that an enclosure does not determine are not written",
     (refusalOf ((Step.real ⟨0, 1⟩).run' {})).map (·.kind) == some .digits),
   ("a rounded pocket with its walls moved and not its planes between does not close",
     ((refusals.lookup "a rounded pocket with its walls moved and not its planes between").bind refusal).map (·.kind) ==
       some .unclosed),
   ("a refusal passed on with more words keeps its kind and what it is about",
     let r := given.reworded (· ++ ", on a line")
     (r.kind, r.why, r.operands) == (.noRoot, "x, on a line", [.number 1])),
   ("a refusal made about more keeps its kind, and its own operands first",
     let r := given.about [.number 2, .point (vec 1 2 3)]
     (r.kind, r.why, r.operands) == (.noRoot, "x", [.number 1, .number 2, .point (vec 1 2 3)])),
   ("a refusal about a solid scaled by one half is about the solid: its points twice as far out, its numbers left out",
     let r := ({ given with operands := [.point (vec 1 2 3), .number 5] } : Refusal).scaledBy 2
     (r.kind, r.operands) == (.noRoot, [.point (vec 2 4 6)])),
   ("a cylinder of no length is not a solid, and the refusal is about its ends and its radius",
     (refusal (.ok (c 0 0 0 0 0 0 1))).map (fun r => (r.kind, r.operands)) ==
       some (.invalid, [.point (at_ 0 0 0), .point (at_ 0 0 0), .number 1])),
   ("a rim rounded wider than its cylinder is not a solid, and the refusal is about the point where it is too wide",
     ((refusals.lookup "a rim rounded wider than its cylinder").bind refusal).map (fun r => (r.kind, r.operands)) ==
       some (.invalid, [.point (vec 0 (-1) 10)])),
   ("a torus's face that a ball cuts is not measured, and the refusal is about that torus",
     (refusal cut).any fun r => r.kind == .unsupported && r.surfs.length == 1 && r.surfs.all (· matches .torus ..) && ofRecipe cut r),
   ("where a bar and a torus cross aslant is not measured, and the refusal is about both",
     (refusal crossed).any fun r => r.kind == .unsupported && r.surfs.length == 2 && alike crossed r),
   ("a round of an elliptic rim that would roll on past its face is not supported, and the refusal is about the next face",
     let rounded := bossed.bind fun s => filleted s (fun p => p.z == 10 && (p.x * p.x + p.y * p.y - 9).sign > 0) (ratio 5 2)
     (refusal rounded).any fun r =>
       r.kind == .unsupported && r.surfs.length == 1 && r.surfs.all (· matches .cyl ..) && alike bossed r),
   ("a chamfer wider than its step's front is not a solid, and the refusal is about where it would meet the front's plane",
     ((refusals.lookup "a chamfer wider than its step's front, which would meet the front's plane below the step").bind
       refusal).map (fun r => (r.kind, r.operands)) == some (.invalid, [.point (vec 10 5 4)])),
   ("outlines that are not simple, or reach past the axis, are not solids",
     ["an outline whose sides cross", "an outline whose sides cross, turned", "a star of five points drawn in one line",
       "a square with a slit", "a square with a slit, as a path", "a square with a slit, turned",
       "a square with a slit, turned as a path", "an L with a slit", "a square with a spike out of it",
       "two squares that touch at a corner", "an outline that touches itself, one part of it a sheet",
       "a path that crosses itself", "a path that crosses itself, turned", "a path of three points on a line",
       "a side that crosses an arc",
       "a side that crosses a conic arc", "an arc that touches a conic arc",
       "two whole circles, one inside the other, through one point", "three whole circles through one point",
       "two whole circles, one inside the other, through one point, turned", "a path with no legs", "a path of one point",
       "an arc that ends off its circle", "a conic arc of weight zero", "a conic arc whose pole is between its ends",
       "a triangle behind the axis, turned", "a square behind the axis, turned",
       "a square that touches the axis from behind, turned", "a three-quarter disc that reaches past the axis, turned",
       "an arc behind the axis, turned", "a conic arc that reaches past the axis, turned",
       "a square behind the axis, cut at the axis and turned"].all fun name =>
       ((reasons.lookup name).bind fun (s, _) => refusal s).any (·.kind == .invalid)),
   ("an outline whose sides cross is refused about the point where they cross",
     ((reasons.lookup "an outline whose sides cross").bind fun (s, _) => refusal s).map (·.operands) ==
       some [.point (vec (ratio 2 3) (ratio 2 3) 0)]),
   ("a square with a slit is refused about the point where the slit meets the square",
     ((reasons.lookup "a square with a slit").bind fun (s, _) => refusal s).map (·.operands) == some [.point (vec 1 2 0)]),
   ("a path whose side crosses an arc is refused about the point where they cross",
     ((reasons.lookup "a side that crosses an arc").bind fun (s, _) => refusal s).map (·.operands) == some [.point (vec 1 (-1) 0)]),
   ("a path whose side crosses a conic arc is refused about the point where they cross",
     ((reasons.lookup "a side that crosses a conic arc").bind fun (s, _) => refusal s).map (·.operands) ==
       some [.point (vec (ratio 1 2) (ratio 7 8) 0)]),
   ("a path whose arc touches a conic arc is refused about the point where they touch",
     ((reasons.lookup "an arc that touches a conic arc").bind fun (s, _) => refusal s).map (·.operands) == some [.point (vec 2 2 0)]),
   ("a path of whole circles through one point is refused about that point, placed in space",
     ["two whole circles, one inside the other, through one point", "three whole circles through one point",
       "two whole circles, one inside the other, through one point, turned"].all fun name =>
       ((reasons.lookup name).bind fun (s, _) => refusal s).map (·.operands) == some [.point (vec 0 0 0)]),
   ("an outline behind the axis is refused about its first point there, placed in space",
     ((reasons.lookup "a triangle behind the axis, turned").bind fun (s, _) => refusal s).map (·.operands) ==
       some [.point (vec (-3) 0 0)]),
   ("turned conics and ellipsoids that are not surfaces of their kind are not solids, and the refusal is about them",
     ["a ball as a turned circle", "a ball as a turned circle, in its box", "a spheroid as a turned ellipse",
       "a block and a turned conic of no points", "a block and a turned conic of only its axis",
       "a block and a turned conic of a line given twice", "a block and an ellipsoid whose axes are not square to each other",
       "such an ellipsoid slid"].all fun name =>
       ((reasons.lookup name).bind fun (s, _) => refusal s).any fun r =>
         r.kind == .invalid && r.surfs.length == 1 && r.surfs.all (· matches .spun .. | .egg ..)),
   ("a turned conic's face that reaches its axis is not supported, and the refusal is about that turned conic",
     ["a conic arc from the axis back to it, turned", "a parabola from the axis back to it, turned",
       "a hyperbola from the axis back to it, turned", "a conic arc from the axis to a side, turned",
       "a turned circle through its axis, above one plane and below another",
       "a turned parabola through its axis, within a cylinder"].all fun name =>
       ((reasons.lookup name).bind fun (s, _) => refusal s).any fun r =>
         r.kind == .unsupported && r.surfs.length == 1 && r.surfs.all (· matches .spun ..)),
   ("points that span no solid have no hull, and the refusal is about the points as given",
     let about := fun (name : String) (l : List P3) =>
       ((reasons.lookup name).bind fun (s, _) => refusal s).map (fun r => (r.kind, r.operands)) ==
         some (.invalid, l.map .point)
     about "the hull of two points" [at_ 0 0 0, at_ 1 0 0] &&
     about "the hull of three points on a line" [at_ 0 0 0, at_ 1 0 0, at_ 2 0 0] &&
     about "the hull of four points in one plane" [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 1 1 0] &&
     about "the hull of no points" [] &&
     about "a block cut by the hull of two points" [at_ 0 0 0, at_ 1 0 0] &&
     about "a block and the hull of two points" [at_ 0 0 0, at_ 1 0 0]),
   ("a slid hull of points that span no solid is refused about the points and the points moved",
     ((reasons.lookup "a point slid").bind fun (s, _) => refusal s).map (fun r => (r.kind, r.operands)) ==
       some (.invalid, [.point (at_ 0 0 0), .point (at_ 1 0 0)])),
   ("a loft of sections in one plane passes on the refusal of their hull, about their vertices",
     ((reasons.lookup "a loft of two squares in one plane").bind fun (s, _) => refusal s).map
       (fun r => (r.kind, r.operands.length)) == some (.invalid, 8)),
   ("a recipe without end is refused as unclosed, about the surfaces of its parts that have none",
     let about := fun (k : String) (l : List Surf) =>
       ((refusals.lookup k).bind refusal).map (fun r => (r.kind, r.operands)) == some (.unclosed, l.map .surf)
     about "a half-space alone" [.plane (at_ 1 0 0) 0] &&
     about "the outside of a ball, in a part with no box" [.sphere (at_ 0 0 0) 1] &&
     about "a block and a half-space" [.plane (at_ 0 0 1) (-5)] &&
     about "a half-space less a block" [.plane (at_ 0 0 1) 5] &&
     about "a slab of two half-spaces cut together" [.plane (at_ 0 0 1) 1, .plane (at_ 0 0 (-1)) 0] &&
     about "a cylinder cut on one side, in a part with no box" [.cyl (at_ 0 0 0) (at_ 0 0 1) 1, .plane (at_ 0 0 1) 1] &&
     about "a cylinder cut on one side by a half-space" [.cyl (at_ 0 0 0) (at_ 0 0 1) 1, .plane (at_ 0 0 1) 1] &&
     about "a paraboloid cut on the side where it opens" [paraboloid, .plane (at_ 0 0 (-1)) (-1)] &&
     about "a paraboloid about an axis pointing down, cut on the side where it opens"
       [paraboloid true, .plane (at_ 0 0 1) 1] &&
     about "a hyperboloid of one sheet cut on one side" [.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 1, .plane (at_ 0 0 1) 1] &&
     about "a cone cut on the side where it opens" [.cone (at_ 0 0 0) (at_ 0 0 1) 1, .plane (at_ 0 0 (-1)) (-1)] &&
     about "a turned parabola cut on the side where it opens" [turnedParabola, .plane (at_ 0 0 (-1)) (-2)] &&
     about "a saddle over a strip, with a floor" ((planesOnly [(1, 0, 0, 10), (-1, 0, 0, 0), (0, 0, -1, 0)]).surfsOf ++
       [.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1)]) &&
     about "a saddle over a square, with no floor"
       ((planesOnly [(1, 0, 0, 10), (-1, 0, 0, 0), (0, 1, 0, 10), (0, -1, 0, 0)]).surfsOf ++
         [.saddle (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1)]) &&
     about "a paraboloid that opens downwards, cut below its tip, outside a cylinder along its axis the other way"
       [paraboloid true, .plane (at_ 0 0 1) (-1), .cyl (at_ 0 0 0) (at_ 0 0 1) 1] &&
     ((refusals.lookup "a parabolic cylinder alone").bind refusal).map (·.kind) == some .unclosed),
   ("a parallel with collinear axes gives no bound and is refused as invalid",
     let invalid := fun (name : String) => (refusals.lookup name).any fun s =>
       s.toOption.any (fun t => !t.bounded) &&
         (refusal s).any fun r => r.kind == .invalid && r.operands == [.surf collinearHusk]
     invalid "a parallel with collinear axes between two planes outside a cylinder" &&
     invalid "a parallel with collinear axes inside a cylinder and outside a hyperboloid across it"),
   ("opposite half-spaces with proportional normals give an empty intersection only at the tighter bound",
     let loose := (at_ 2 0 2, (2 : Surd))
     let tight := (at_ 1 0 1, (0 : Surd))
     let opposed := (at_ (-1) 0 (-1), (-1 : Surd))
     halvesBounded [loose, tight, opposed] && halvesBounded [opposed, tight, loose] && !halvesBounded [loose, opposed]),
   ("only the extreme slopes bound a coordinate after the last elimination",
     let rows := [(at_ 0 0 1, (1 : Surd)), (at_ 0 0 (-1), 1), (at_ 1 0 2, 1), (at_ (-1) 0 2, 1),
       (at_ 0 1 0, 1), (at_ 0 (-1) 0, 1)]
     halvesBounded rows && halvesBounded rows.reverse),
   ("hulls that span a solid keep their areas and their faces",
     let has := fun (s : Solid) (area : Option Val) (f e v : Nat) => match s.report with
       | .ok r => (area.all fun a => r.area.any fun x => (x - a).isZero) &&
         r.faces.foldl (fun k p => k + p.2) 0 == (f : Int) && r.edges == e && r.vertices == v
       | .error _ => false
     has (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1])
       (some (Val.ofSurd (ratio 3 2) + Val.ofSurd (ratio 1 2) * Val.ofSurd (root 3))) 4 6 4 &&
     has (slidHull [at_ 0 0 0, at_ 1 0 0, at_ 1 1 0, at_ 0 1 0] (at_ 0 0 1)) (some (Val.ofSurd 6)) 6 12 8 &&
     has (hull [at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, vec 0 0 (ratio 1 1000000)]) none 4 6 4),
   ("the sides of a part with no box give it its area",
     let area := fun (s : Solid) (v : Val) => match s.report with
       | .ok r => r.area.any fun a => (a - v).isZero
       | .error _ => false
     area halvesTetra (Val.ofSurd (ratio 3 2) + Val.ofSurd (ratio 1 2) * Val.ofSurd (root 3)) &&
     area cappedBare (Val.ofSurd 4 * Val.pi)),
   ("a part without end slid or turned is refused as unclosed, about its planes",
     let about := fun (k : String) (s : Solid) =>
       ((refusals.lookup k).bind refusal).map (fun r => (r.kind, r.operands)) == some (.unclosed, s.surfsOf.map .surf)
     about "a bowl of half-spaces without end, slid" bowlOpen &&
     about "a bowl of half-spaces without end, turned whole" bowlOpen &&
     about "a bowl of half-spaces without end, turned a quarter" bowlOpen &&
     about "an octant slid" octantOpen && about "an octant turned whole" octantOpen &&
     about "an octant turned a quarter" octantOpen),
   ("a recipe with a surface that is not proper has no bounds on its volume, though it has a box",
     let flawed := b 0 0 0 1 1 1 ∩ prim [(.plane (at_ 0 0 0) 1, false)] none
     flawed.volumeBetween 4 == none && (flawed.volumeBetweenUnchecked 4).isSome),
   ("where a bar and a torus cross aslant is not measured, and the refusal is about the bar and the torus",
     let pair : Res Solid := .ok (Solid.cylinder (at_ (-1) (-4) 1) (at_ 0 6 1) 3 ∪ ring (at_ (-2) 2 1) (at_ 0 1 0) 4 2)
     (refusal pair).any fun r => r.surfs.any (· matches .cyl ..) && r.surfs.any (· matches .torus ..)),
   ("an elliptic cylinder's parallel and a rod along it are refused about a cylinder of the recipe",
     match refusals.lookup "an elliptic cylinder's parallel and a rod along it" with
     | some s => (refusal s).any fun r => r.surfs.any (· matches .cyl ..) && ofRecipe s r
     | none => false),
   ("a crossing cut short at a corner is not measured, and the refusal is about the cone and the torus that cross",
     let pair : Res Solid := .ok (frustum (at_ 2 0 2) (at_ 2 2 2) 1 3 ∪ ring (at_ 1 2 (-1)) (at_ 1 0 0) 5 1)
     (refusal pair).any fun r => r.surfs.length == 2 && r.surfs.any (· matches .cone ..) &&
       r.surfs.any (· matches .torus ..) && alike pair r),
   ("faces around an edge too close to be told apart are refused about what the caller names",
     match Brep.byWedge [.number 7] (fun (_ _ _ : Unit) => false) [(⟨0, false, true⟩, ()), (⟨1, false, true⟩, ()),
       (⟨2, false, true⟩, ())] with
     | Except.error r => r.kind == .tooClose && r.operands == [.number 7]
     | Except.ok _ => false),
   ("shapes and operations that refuse their values are about them, in the order given",
     (match frustum (at_ 0 0 0) (at_ 0 0 1) (-2) 1 with
       | .refused r => r.operands == [.point (at_ 0 0 0), .point (at_ 0 0 1), .number (-2), .number 1]
       | _ => false) &&
     (refusalOf ((b 0 0 0 1 1 1).spin (at_ 0 0 0) (at_ 0 0 0))).map (·.operands) == some [.point (at_ 0 0 0)] &&
     (refusalOf ((b 0 0 0 1 1 1).turn (at_ 0 0 0) (at_ 0 0 1) (1, 1) (0, 1))).map (·.operands) ==
       some [.number 1, .number 1] &&
     (refusalOf ((b 0 0 0 1 1 1).placed (at_ 0 0 0) (at_ 1 0 0) (at_ 0 2 0) (at_ 0 0 1))).map (·.operands) ==
       some [.point (at_ 1 0 0), .point (at_ 0 2 0), .point (at_ 0 0 1)] &&
     (refusalOf (Leg.conic ((0, 0), 0) ((1, 1), 1) ((2, 0), 1))).map (·.operands) ==
       some [.number 0, .number 1, .number 1]),
   ("the outside of a ball, as boxed makes it, has no box and goes on without end, about its sphere",
     outsideBall.toOption.any (·.boxes.isEmpty) &&
       (refusal outsideBall).any fun r => r.kind == .unclosed && r.surfs == [.sphere (at_ 0 0 0) 1]),
   ("a cylinder with one end, as boxed makes it, has no box and goes on without end, about its surfaces",
     cupOpen.toOption.any (·.boxes.isEmpty) &&
       (refusal cupOpen).any fun r => r.kind == .unclosed && r.surfs.length == 2 && ofRecipe cupOpen r),
   ("parts without end that boxed makes, or that an edit leaves, go on without end",
     endlessBoxed.all fun (_, s) => (refusal s).any (·.kind == .unclosed))]

/-- A bad frame is refused before a box is given, even if the planes alone would give one. A
supplied box, a translation or another part of the recipe must not hide the offending surface. -/
def invalidFrame (s : Surf) : Bool :=
  let bad := fun (r : Option Refusal) => r.any fun r => r.kind == .invalid && r.surfs == [s]
  let sides := [(s, false)]
  let cube := b 40 40 40 41 41 41
  let part := prim sides (some ⟨(-16, -16, -16), (16, 16, 16)⟩)
  let planes := planeSides [(1, 0, 0, 8), (-1, 0, 0, 8), (0, 1, 0, 8), (0, -1, 0, 8), (0, 0, 1, 8), (0, 0, -1, 8)]
  !s.proper && bad (refusalOf (boxed sides)) && bad (refusalOf (boxed (planes ++ [(s, true)]))) &&
    [prim sides none, part, cube ∪ part, part ∩ cube, cube \ part].all (fun t =>
      bad (refusalOf t.report) && (t.volumeBetween 8).isNone) &&
    (part.moved (at_ 30 20 10)).toOption.any fun t =>
      (refusalOf t.report).any fun r => r.kind == .invalid && r.surfs == t.surfsOf

/-- Offset inward by one, a spheroid with a bad frame can become a proper quadric, and any bad surface can be left out.
Each way of offsetting a part refuses it for that surface, whichever way it goes and whatever else is in the part. -/
def invalidOffset (s : Surf) : Bool :=
  let bad := fun (r : Res Solid) => (refusalOf r).any fun r => r.kind == .invalid && r.surfs == [s]
  let part := prim [(s, false)] (some ⟨(-6, -6, -6), (6, 6, 6)⟩)
  let still := fun (_ : Surf) => false
  let ways : List (Solid → Res Solid) :=
    [(·.shrunk 1), (·.shrunk (ratio 1 2)), (·.sharply (-1) still), (·.sharply 1 still), (·.shell 1 still),
     (·.grown 1), (·.hollowed 1 still)]
  ways.all fun f => bad (f part) && bad (f (b (-6) (-6) (-6) 6 6 6 ∩ part)) && bad (f (.note { tags := ["part"] } part))

/-- In each pair the side test holds the point, but the radius read from the first or last
axis would give a box missing it. The test of the frame has to come first. -/
def missedByRadius : List (String × Surf × P3) :=
  let (o, x, y, z) := (at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1)
  [("unequal equatorial radii", .husk o x (at_ 0 2 0) z false 1, at_ 0 3 0),
   ("the longest axis marked short", .husk o x y (at_ 0 0 2) false (1/2), vec 0 0 (7/4)),
   ("skew plate axes", .plate o (at_ 2 0 0) (at_ 1 1 0) (1/2), at_ 2 (-4) 0),
   ("skew plate axes of equal length", .plate o x (vec (4/5) (3/5) 0) 1, at_ 0 3 0),
   ("the shorter plate axis first", .plate o x (at_ 0 2 0) (1/2), vec 0 (7/4) 0)]

/-- Each row breaks a condition on the frame, the offset or the width of a round. -/
def badParallels : List (String × Surf) :=
  let (o, x, y, z) := (at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1)
  [("a short second equatorial radius", .husk o x (vec 0 (1/10) 0) z false 1),
   ("skew equatorial axes", .husk o x (vec (4/5) (3/5) 0) z true 1),
   ("the first axis skew to the pole", .husk o x y (at_ 1 0 1) true 1),
   ("the second axis skew to the pole", .husk o x y (at_ 0 1 1) true 1),
   ("the shortest axis marked long", .husk o (at_ 2 0 0) (at_ 0 2 0) z true 1),
   ("a ball moved in past its centre", .husk o x y z false (-2)),
   ("a long spheroid moved in too far", .husk o x y (at_ 0 0 2) true (-1/3)),
   ("a flat spheroid moved in too far", .husk o (at_ 2 0 0) (at_ 0 2 0) z false (-1/3)),
   ("a cylinder measured from the shorter axis", .husk o (at_ 2 0 0) o y true 1),
   ("a cylinder with the shorter axis first", .husk o x o (at_ 0 2 0) true 1),
   ("a cylinder moved in too far", .husk o (at_ 2 0 0) o y false (-1/3)),
   ("a plate of zero thickness", .plate o x y 0),
   ("a plate of negative thickness", .plate o x y (-1)),
   -- Between z = 0 and 1/2, or 1/8, the skew ones would measure as nothing.
   ("a slope round an ellipse of skew axes", .eave o (at_ 2 0 0) (at_ 1 1 0) (at_ 0 0 2)),
   ("a slope round an ellipse with the shorter axis first", .eave o x (at_ 0 2 0) z),
   ("a slope round an ellipse that rises aslant", .eave o (at_ 2 0 0) y (at_ 1 0 1)),
   ("a slope round an ellipse that rises aslant the other way", .eave o (at_ 2 0 0) y (at_ 0 1 1)),
   ("a slope round an ellipse that does not rise", .eave o (at_ 2 0 0) y o),
   ("a round along an ellipse of skew axes", .bead o (at_ 2 0 0) (at_ 1 1 0) (vec 0 0 (1/8)) false),
   ("a round along an ellipse with the shorter axis first", .bead o x (at_ 0 2 0) (vec 0 0 (1/8)) true),
   ("a round along an ellipse that rises aslant", .bead o (at_ 2 0 0) y (vec (1/8) 0 (1/8)) false),
   ("a round along an ellipse, wider than its tightest bend", .bead o (at_ 2 0 0) y (vec 0 0 (51/100)) false),
   ("a round along the outside of an ellipse, wider than its tightest bend", .bead o (at_ 2 0 0) y (vec 0 0 (51/100)) true),
   ("a round along an ellipse that rises aslant the other way", .bead o (at_ 2 0 0) y (vec 0 (1/8) (1/8)) false),
   ("a round along an ellipse that does not rise", .bead o (at_ 2 0 0) y o false)]

/-- A point known to be in a parallel is inside its computed box. Check both measures,
including for a translated or reflected frame, with and without a supplied box. -/
def measuredParallel (s : Surf) (p : P3) (volume area : Val) : Bool :=
  let sides := [(s, false)]
  let same := fun (t : Solid) => t.report.toOption.any fun r =>
    r.exactness == .exact && (r.volume - volume).isZero && r.area.any fun a => (a - area).isZero
  (boxed sides).toOption.any fun t =>
    t.holds p && (t.extent.any fun b => b.join (Box.point p) == b) && same t &&
      same (prim sides (some ⟨(-16, -16, -16), (16, 16, 16)⟩))

/-- The offset can be zero or reach the first meeting of normals. For axes 1, 1 and 2
or 2, 2 and 1 this is half a unit inwards, a quarter of the longest semi-axis. -/
def parallelChecks : List (String × Bool) :=
  let (o, x, y, z) := (at_ 0 0 0, at_ 1 0 0, at_ 0 1 0, at_ 0 0 1)
  let m := at_ 6 7 8
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let a := Val.ofSurd (root 3) * π * π
  let h := Val.ofSurd (root 3) * π * Val.acosh 2
  [("a spheroid at zero offset",
     measuredParallel (.husk o x y (at_ 0 0 2) true 0) (vec 0 0 (7/4))
       (n (8/3) * π) (2 * π + n (8/9) * a)),
   ("a long spheroid on reversed equatorial axes at its inward limit",
     measuredParallel (.husk m y x (at_ 0 0 2) true (-1/4)) (m + vec 0 0 (3/2))
       (n (5/2) * π - n (4/9) * a + n (1/6) * h) (-π + n (8/9) * a - n (2/3) * h)),
   ("a flat spheroid at its inward limit",
     measuredParallel (.husk m (at_ 2 0 0) (at_ 0 2 0) z false (-1/4)) (m - vec (3/2) 0 0)
       (n (5/3) * π + n (2/9) * a - n (2/3) * h) (7 * π - n (8/9) * a + n (4/3) * h)),
   ("a ball of radius two moved in by one, with the polar axis marked long",
     measuredParallel (.husk m (at_ 0 0 2) (at_ 0 2 0) (at_ 2 0 0) true (-1/2)) (m + x)
       (n (4/3) * π) (4 * π)),
   ("a ball moved in to its centre", measuredParallel (.husk o x y z false (-1)) o 0 0),
   ("a translated disc with its normal reversed, grown by one",
     measuredParallel (.plate m (at_ 0 0 (-2)) (at_ 0 2 0) (1/2)) (m + x)
       (n (28/3) * π + 2 * π * π) (12 * π + 4 * π * π)),
   -- A half turn of the ellipse has length the integral of √(25 - 21 cos² θ).
   ("a tilted plate of semi-axes five and two grown by one",
     (Val.swing .one (-21) 0 25 (-1) 1).toOption.any fun l =>
       measuredParallel (.plate m (at_ 3 0 4) (at_ 0 (-2) 0) (1/5)) (m + at_ 3 0 4)
         (n (64/3) * π + π * l) (24 * π + 2 * π * l)),
   ("an elliptic cylinder of height one and semi-axes two and one grown sideways by two",
     let s := boxed ((.husk o (at_ 2 0 0) o y false 1, false) :: planeSides [(0, 0, -1, 0), (0, 0, 1, 1)])
     (Val.swing .one (-3) 0 4 (-1) 1).toOption.any fun l =>
       (s.bind report).toOption.any fun r =>
         r.exactness == .exact && (r.volume - (4 * l + 6 * π)).isZero &&
           r.area.any fun area => (area - (10 * l + 16 * π)).isZero)]

/-- Parts that no single side ends: each is ended by its sides together, whose directions at infinity leave none in common (`Solid.closedAtInfinity`, `Solid.coned`). With each, its volume,
where the kernel measures it. -/
def endedTogether : List (String × List (Surf × Bool) × Option Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let along := fun (x y z : Int) (r2 : Surd) => ((.cyl (at_ 0 0 0) (at_ x y z) r2, false) : Surf × Bool)
  let tube := fun (u w : P3) => ((.tube (at_ 0 0 0) u w, false) : Surf × Bool)
  [("a double cone between z = 0 and z = 1", (.horn (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1), false) ::
     planeSides [(0, 0, -1, 0), (0, 0, 1, 1)], some (n (1 / 3) * Val.pi)),
   ("a parabolic cylinder between three planes", (.trough (at_ 0 0 0) (at_ 1 0 0) (at_ 0 0 1), false) ::
     planeSides [(0, 0, 1, 1), (0, -1, 0, 0), (0, 1, 0, 1)], some (n (4 / 3))),
   -- In polar coordinates about its axis the cone has the volume `1/6 ∫ dθ / (1 + |cos θ|)²`.
   ("a cone that two half-spaces cut off only together", (.cone (at_ 0 0 0) (at_ 0 0 1) 1, false) :: planeSides [(1, 0, 1, 1), (-1, 0, 1, 1)],
     some (n (4 / 9))),
   ("a cone that a wider one takes the top of", [(.cone (at_ 0 0 0) (at_ 0 0 1) 1, false), (.cone (at_ 0 0 1) (at_ 0 0 1) 4, true)],
     some (n (4 / 3) * Val.pi)),
   ("two crossed cylinders", [along 1 0 0 1, along 0 1 0 1], some (n (16 / 3))),
   ("two oblique cylinders", [along 1 0 0 1, along 1 1 0 1], none),
   ("two crossed elliptic cylinders", [tube (at_ 0 5000 0) (at_ 0 0 1), tube (at_ 5000 0 0) (at_ 0 0 1)], none)]

/-- Whether a recipe has a report marked exact with the volume `v`. -/
def exactly (s : Solid) (v : Val) : Bool :=
  (report s).toOption.any fun r => r.exactness == .exact && (r.volume - v).isZero

/-- Parts that their sides end only together have an end, at each size, and none where one of the sides is taken away. -/
def togetherChecks : List (String × Bool) :=
  endedTogether.flatMap fun (name, sides, v) =>
    [(s!"{name}: shown to have an end, at sizes from 1/1000 to 1000000", [ratio 1 1000, 1, 1000000].all fun k =>
       ((prim sides none).scaled k).toOption.any (·.bounded)),
     (s!"{name}: no end without one of its sides", (List.range sides.length).all fun i => !Solid.boundedBy (sides.eraseIdx i)),
     (s!"{name}: its volume", v.all fun v => (boxed sides).toOption.any (exactly · v))]

/-- Recipes with boxes that do not hold their parts, given by hand. The kernel builds them as if they had none, or marks the report approximate. -/
def heldChecks : List (String × Bool) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let bore := fun (box : Option Box) => prim [(.cyl (at_ 5 5 0) (at_ 0 0 1) 4, false)] box
  let drum := fun (box : Box) => prim ((.cyl (at_ 0 0 0) (at_ 0 0 1) 1, false) :: planeSides [(0, 0, -1, 0), (0, 0, 1, 1)]) (some box)
  let small : Box := ⟨(4, 4, 4), (6, 6, 6)⟩
  -- Two bowls, of a parabola and of a hyperbola centred on the axis; the neck of a hyperboloid; and two outlines with an arc of a hyperbola centred off the axis.
  let bowl := revolvePath (0, 0) [.bend (1, 0) 1 (2, 1), .to (0, 1), .to (0, 0)]
  let deep := revolvePath (0, 0) [.bend (1 / 2, 0) 2 (2, 1), .to (0, 1), .to (0, 0)]
  let neck : Res Solid := .ok (prim ((.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 3, false) :: planeSides [(0, 0, -1, 1), (0, 0, 1, 1)]) (some ⟨(-2, -2, -1), (2, 2, 1)⟩))
  let off := [revolvePath (0, 0) [.bend (1, 0) 4 (2, 1), .to (0, 1), .to (0, 0)], revolvePath (0, -2) [.to (2, -2), .bend (1, 0) 4 (2, 2), .to (0, 2)]]
  let measured := fun (s : Res Solid) (v : Val) => s.toOption.any (exactly · v)
  -- Whether each part with a turned conic is kept in the box given with it.
  let rec turnedKept : Solid → Bool := fun
    | .prim sides box => sides.all (fun (s, _) => match s with | .quad .. | .spun .. => false | _ => true) || box.all (Solid.inBox sides)
    | .union a b | .inter a b | .diff a b => turnedKept a && turnedKept b
    | .note _ s => turnedKept s
    | .refused _ => false
  let tilted := fun (s : Solid) => s.placed (at_ 1 2 3) (at_ 1 0 0) (vec 0 (3 / 5) (4 / 5)) (vec 0 (-4 / 5) (3 / 5))
  [("a bore whose box is a small cube within the block", exactly (b 0 0 0 10 10 10 \ bore (some small)) (n 1000 - n 40 * π)),
   ("a bore whose box lies beside it", exactly (b 0 0 0 10 10 10 \ bore (some ⟨(100, 100, 100), (101, 101, 101)⟩)) (n 1000 - n 40 * π)),
   ("a rod in a block whose box is a small cube within the block", exactly (b 0 0 0 10 10 10 ∩ bore (some small)) (n 40 * π)),
   ("a drum whose box holds a quarter of it", exactly (drum ⟨(0, 0, 0), (1, 1, 1)⟩) π),
   ("a drum whose box touches it all round is kept", (drum ⟨(-1, -1, 0), (1, 1, 1)⟩).owned.boxes == [⟨(-1, -1, 0), (1, 1, 1)⟩]),
   ("a drum whose box is short by a little is not kept", (drum ⟨(-1, -1, 0), (1, 1, 1 - 1 / 10 ^ 30)⟩).owned.boxes != [⟨(-1, -1, 0), (1, 1, 1 - 1 / 10 ^ 30)⟩]),
   ("a rod without end whose box is a cube has no exact report", (report (bore (some small))).toOption.all (·.exactness != .exact)),
   -- Each kind of surface whose reach is tested, in a box that touches it and in one that is short of it.
   ("a surface is kept in the box that touches it, and not in one that is short on a side",
     let across := planeSides [(0, 0, -1, 1), (0, 0, 1, 1)]
     [([((.sphere (at_ 0 0 0) 4, false) : Surf × Bool)], (2, 2, 2)), ([(.torus (at_ 0 0 0) (at_ 0 0 1) 3 1, false)], (4, 4, 1)),
      ([(.egg (at_ 0 0 0) (at_ 1 0 0) (at_ 0 2 0) (at_ 0 0 3), false)], (1, 2, 3)), ((.cyl (at_ 0 0 0) (at_ 0 0 1) 4, false) :: across, (2, 2, 1)),
      ([(.quad (at_ 0 0 0) (at_ 0 0 1) 4 0 (Surd.ofRat (-1 / 4)), false)], (2, 2, 4)),
      ((.tube (at_ 0 0 0) (at_ 3 0 0) (at_ 0 2 0), false) :: across, (3, 2, 1)), ([(.plate (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0) 1, false)], (4, 3, 2)),
      ([(.husk (at_ 0 0 0) (at_ 2 0 0) (at_ 0 2 0) (at_ 0 0 1) false 1, false)], (4, 4, 3)),
      -- An eave is farthest out at its lower end.
      ((.eave (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0) (at_ 0 0 2), false) :: across, (3, 2, 1))].all fun (sides, (x, y, z)) =>
        let box := fun (d : Rat × Rat × Rat) => (⟨(-x, -y, -z), (x - d.1, y - d.2.1, z - d.2.2)⟩ : Box)
        Solid.inBox sides (box (0, 0, 0)) && [(1 / 100, 0, 0), (0, 1 / 100, 0), (0, 0, 1 / 100)].all fun d => !Solid.inBox sides (box d)),
   ("a turned parabola above its vertex, a hyperboloid of one sheet and one of two between planes are kept in the boxes that touch them",
     [((.quad (at_ 0 0 0) (at_ 0 0 1) 0 4 0, false) :: planeSides [(0, 0, 1, 1)], (⟨(-2, -2, 0), (2, 2, 1)⟩ : Box)),
      ((.quad (at_ 0 0 0) (at_ 0 0 1) 1 0 3, false) :: planeSides [(0, 0, -1, 1), (0, 0, 1, 1)], ⟨(-2, -2, -1), (2, 2, 1)⟩),
      ((.quad (at_ 0 0 0) (at_ 0 0 1) (-3) 0 3, false) :: planeSides [(0, 0, -1, 0), (0, 0, 1, 2)], ⟨(-3, -3, 1), (3, 3, 2)⟩)].all fun (sides, box) =>
        Solid.inBox sides box && !Solid.inBox sides { box with hi := (box.hi.1 - 1 / 100, box.hi.2) } &&
          !Solid.inBox sides { box with lo := (box.lo.1, box.lo.2.1, box.lo.2.2 + 1 / 100) } &&
          !Solid.inBox sides { box with hi := (box.hi.1, box.hi.2.1, box.hi.2.2 - 1 / 100) }),
   ("a turned parabola without its lid is not kept in a box, and neither is the outside of one",
     !Solid.inBox [(.quad (at_ 0 0 0) (at_ 0 0 1) 0 4 0, false)] ⟨(-2, -2, 0), (2, 2, 1)⟩ &&
       !Solid.inBox ((.quad (at_ 0 0 0) (at_ 0 0 1) 0 4 0, true) :: planeSides [(0, 0, 1, 1)]) ⟨(-2, -2, 0), (2, 2, 1)⟩),
   ("the bowls of a turned parabola and of a turned hyperbola and a hyperboloid's neck, each alone, tilted and on a block, are exact",
     [(bowl, n 2 * π), (deep, n (5 / 3) * π), (neck, n 4 * π)].all fun (s, v) =>
       measured s v && measured (s.bind tilted) v && measured (s.map (· ∪ b (-3) (-3) 1 3 3 2)) (n 36 + v)),
   ("each turned conic of those, and of a ring of four parabolas, is kept in the box it is given",
     ([bowl, deep, neck, BrepBench.geometry.periodic_bspline_ring.solid ()] ++ off).all fun s => s.toOption.any turnedKept),
   ("a cone is kept between its apex and its rim", Solid.inBox ((.cone (at_ 0 0 0) (at_ 0 0 1) 4, false) :: planeSides [(0, 0, 1, 1)]) ⟨(-2, -2, 0), (2, 2, 1)⟩ &&
     !Solid.inBox ((.cone (at_ 0 0 0) (at_ 0 0 1) 4, false) :: planeSides [(0, 0, 1, 1)]) ⟨(-2, -2, 1 / 100), (2, 2, 1)⟩),
   ("half a parabolic cylinder is kept in the box of its edges",
     let half := fun (x : Rat) => Solid.inBox ((.trough (at_ 0 0 0) (at_ 1 0 0) (at_ 0 0 1), false) ::
       planeSides [(0, 0, 1, 1), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 1, 0, 1)]) ⟨(0, 0, 0), (x, 1, 1)⟩
     half 1 && !half (99 / 100)),
   ("a sixth of a drum is kept in its own box", Solid.inBox ((.cyl (at_ 0 0 0) (at_ 0 0 1) 25, false) ::
     planeSides [(0, 0, -1, 0), (0, 0, 1, 1), (0, -1, 0, 0), (-4, 3, 0, 0)]) ⟨(0, 0, 0), (5, 4, 1)⟩ && Solid.inBox ((.cyl (at_ 0 0 0) (at_ 0 0 1) 25, false) ::
     planeSides [(0, 0, -1, 0), (0, 0, 1, 1), (0, -1, 0, 0), (4, -3, 0, 0), (0, 1, 0, 4)]) ⟨(-5, 0, 0), (3, 4, 1)⟩),
   ("a segment of a drum cut along a chord is kept in its own box, and not in a shorter one",
     let within := fun (x : Rat) => Solid.inBox ((.cyl (at_ 0 0 0) (at_ 0 0 1) 25, false) ::
       planeSides [(0, 0, -1, 0), (0, 0, 1, 1), (-1, 0, 0, -3)]) ⟨(3, -4, 0), (5, x, 1)⟩
     within 4 && !within (399 / 100)),
   -- Around a disc of radius 2, a ball, and a spheroid of semi-axes 2, 2 and 1, each grown by half its longest semi-axis, and
   -- a circle of radius 2 with a slope, in a box that is too small for each: alone, and taken from a cube.
   ("a round plate, half of it, a ball, a grown spheroid and a slope are measured whole in a small box",
     let (o, x, y, z, half) := (at_ 0 0 0, at_ 2 0 0, at_ 0 2 0, at_ 0 0 1, (1 / 2 : Surd))
     [([((.plate o x y half, false) : Surf × Bool)], n (28 / 3) * π + n 2 * π * π),
      ((.plate o x y half, false) :: planeSides [(0, 0, 1, 0)], n (14 / 3) * π + π * π),
      ([(.husk o (at_ 1 0 0) (at_ 0 1 0) z false half, false)], n (9 / 2) * π),
      ([(.husk o x y z false half, false)],
        n (50 / 3) * π + Val.ofSurd (Surd.ofRat (8 / 9) * root 3) * π * π + Val.ofSurd (Surd.ofRat (4 / 3) * root 3) * π * Val.acosh 2),
      ((.eave o x y (at_ 0 0 2), false) :: planeSides [(0, 0, -1, 1), (0, 0, 1, 1)], n (26 / 3) * π)].all fun (sides, v) =>
        let part := prim sides (some ⟨(-1, -1, -1 / 4), (1, 1, 1 / 4)⟩)
        exactly part v && exactly (b (-5) (-5) (-5) 5 5 5 \ part) (n 1000 - v)),
   ("a tetrahedron is kept in its box, and not in a smaller one", Solid.inBox (planeSides [(-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (1, 2, 3, 6)]) ⟨(0, 0, 0), (6, 3, 2)⟩ &&
     !Solid.inBox (planeSides [(-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (1, 2, 3, 6)]) ⟨(0, 0, 0), (6, 3, 199 / 100)⟩)]

/-- Boxes that `boxed` gives parts that have an end: the unit cube's exact, the others' those of their boundaries,
wider by `2⁻¹⁰⁰` where a radius is a square root; and none to a part without end, and whether parts are shown to have
an end. Turned cubics that close over their axis are refused. Each condition of `Solid.endsWithin` is needed for one of
the parts `oneShort`, which meet the others. -/
def boxChecks : List (String × Bool) :=
  let w : Rat := 1 + 1 / 2 ^ 100
  let boxesOf := fun (s : Res Solid) => s.toOption.map Solid.boxes
  let missing := fun (side : Surf → Bool) (s : Res Solid) =>
    (refusalOf (s.bind report)).any fun r => r.kind == .unsupported && r.surfs.length == 1 && r.surfs.all side
  let throughAxis := boxed [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, -1, 0, -1⟩, false)]
  -- The circle of radius `r` whose centre is `a` past the axis, turned: a lemon.
  let lemon := fun (a r : Int) => prim [(.spun (at_ 0 0 0) (at_ 0 0 1) ⟨1, 0, 1, ratio (2 * a) 1, 0, ratio (a * a - r * r) 1⟩, false)]
    (some ⟨(-300, -300, -300), (300, 300, 300)⟩)
  let parallel := fun (z : Int) =>
    boxed ((.husk (at_ 0 0 0) (at_ 2 0 0) (at_ 0 0 0) (at_ 0 1 0) false 0, false) ::
      planeSides [(0, 0, 2, 2 * z + 1), (0, 0, -2, 1 - 2 * z)])
  [("the unit cube of six half-spaces has the box [0, 1]³", boxesOf cubeBoxed == some [⟨(0, 0, 0), (1, 1, 1)⟩]),
   ("the unit ball has the box [-1, 1]³", boxesOf ballBoxed == some [⟨(-w, -w, -w), (w, w, w)⟩]),
   ("a cylinder with both ends has the box [-1, 1]² × [0, 1]", boxesOf drumBoxed == some [⟨(-w, -w, 0), (w, w, 1)⟩]),
   ("a cone below z = 1 has the box [-1, 1]² × [0, 1]", boxesOf coneBoxed == some [⟨(-w, -w, 0), (w, w, 1)⟩]),
   ("the dome of the bench has the box of its cubic's poles turned",
     boxesOf (BrepBench.spline.revolved_cubic_dome.solid ()) ==
       some [⟨(-27 / 2, -27 / 2, -17), (27 / 2, 27 / 2, 47 / 2)⟩]),
   ("the quarters of the spire of the bench have the boxes of their edges",
     boxesOf (BrepBench.loft.square_spire_on_four_guides.solid ()) == some [⟨(0, -15, 0), (15, 15, 24)⟩,
       ⟨(-15, 0, 0), (15, 15, 24)⟩, ⟨(-15, -15, 0), (0, 15, 24)⟩, ⟨(-15, -15, 0), (15, 0, 24)⟩]),
   ("a paraboloid cut where it opens has no box", paraboloidOpen.toOption.any (·.boxes.isEmpty)),
   ("a quarter of the spire is shown to have an end between both its planes, and not between one",
     (spireQuarter true).toOption.any (·.bounded) && (spireQuarter false).toOption.any fun s => !s.bounded),
   ("a plate grown and a spheroid's parallel get the boxes of their boundaries",
     [plateBoxed, huskBall, huskBoxed].all fun s => s.toOption.any (!·.boxes.isEmpty)),
   -- The boundary of a turned cubic that closes over its axis has no edge on it, and its face is not measured.
   ("a spindle, alone, refused as not supported", missing (· matches .lathe ..) (do boxed [← spindle])),
   ("the cubic of the dome of the bench, alone, refused as not supported",
     missing (· matches .lathe ..) (do boxed [← domeCubic])),
   ("the cubic of the dome of the bench below the plane on its top, refused as not supported",
     missing (· matches .lathe ..) (do boxed ((← domeCubic) :: planeSides [(0, 0, 1, 10)]))),
   ("a block and a spindle apart from it, refused as not supported",
     missing (· matches .lathe ..) (do return b 20 20 20 21 21 21 ∪ (← boxed [← spindle]))),
   ("a turned ellipse through its axis is refused", missing (· matches .spun ..) throughAxis),
   ("a turned ellipse through its axis united with a block apart from it is refused",
     missing (· matches .spun ..) (do return b 20 20 20 21 21 21 ∪ (← throughAxis))),
   ("a lemon as a turned circle is refused, thick or thin, whole, halved, offset or beside a block",
     [(3, 5), (32512, 32513)].all fun (a, r) => [.ok (lemon a r), .ok (lemon a r ∩ halfSpace (vec 0 0 1) 0),
       (lemon a r).shrunk (ratio 1 2), .ok (b 400 400 400 401 401 401 ∪ lemon a r)].all (missing (· matches .spun ..))),
   -- A zero offset of an elliptic cylinder whose rims are missing, also far from its origin.
   ("an elliptic cylinder's parallel with no rims is refused",
     missing (· matches .husk ..) (parallel 0)),
   ("a slice of the same parallel far from its origin is refused",
     missing (· matches .husk ..) (parallel 100)),
   ("the parallel united with a block apart from it is refused",
     missing (· matches .husk ..) (do return b 20 20 20 21 21 21 ∪ (← parallel 0))),
   -- Elimination is cut off past a budget, and then the bound is not shown.
   ("sixteen general half-spaces bound the height, within the budget, and not within a budget of eight",
     Solid.boundedAbove (at_ 0 0 1) (Solid.halvesOf sixteenPlanes) &&
       !Solid.boundedAbove (at_ 0 0 1) (Solid.halvesOf sixteenPlanes) 8),
   ("a cubic wall with sixteen general half-spaces is shown to have an end",
     (cubicWall (at_ 9 0 0) (at_ 15 0 8) (at_ 12 0 19) (at_ 0 0 24) (at_ 0 1 0) (at_ 1 0 1)).toOption.any fun w =>
       Solid.endsWithin (w :: sixteenPlanes))] ++
  parallelChecks ++
  (missedByRadius.map fun (name, s, p) =>
    (name, (prim [(s, false)] none).holds p && invalidFrame s)) ++
  (badParallels.map fun (name, s) => (name, invalidFrame s)) ++
  (badParallels.map fun (name, s) => (s!"{name}, offset", invalidOffset s)) ++
  [("a round along an ellipse as wide as its tightest bend, and a slope round one, are proper",
     [Surf.bead (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0) (vec 0 0 (ratio 1 2)) false, .bead (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0) (vec 0 0 (ratio 1 2)) true,
       .eave (at_ 0 0 0) (at_ 2 0 0) (at_ 0 1 0) (at_ 0 0 (-3))].all (·.proper)),
   ("a ball of radius two, as a parallel of one of radius one, offset inward by one",
     let ball := prim [(.husk (at_ 0 0 0) (at_ 1 0 0) (at_ 0 1 0) (at_ 0 0 1) false 1, false)]
       (some ⟨(-6, -6, -6), (6, 6, 6)⟩)
     [ball.shrunk 1, ball.sharply (-1) fun _ => false].all fun s => (s.bind report).toOption.any fun r =>
       r.exactness == .exact && (r.volume - Val.ofSurd (ratio 4 3) * Val.pi).isZero),
   -- What lies between two planes goes on without end, and the block cuts it off.
   ("a part without end, in a recipe that has one, offset inward by one",
     [(·.shrunk 1), (·.sharply (-1) fun _ => false)].all fun (f : Solid → Res Solid) =>
       ((f (b 0 0 0 8 8 8 ∩ prim (planeSides [(1, 0, 0, 6), (-1, 0, 0, -2)]) none)).bind report).toOption.any fun r =>
         r.exactness == .exact && (r.volume - 72).isZero)] ++
  oneShort.map fun (name, s) => (s!"{name} is not shown to have an end, gets no box, and is refused as without end",
    s.toOption.any fun s => !Solid.boundedBy s && (boxed s).toOption.any (·.boxes.isEmpty) &&
      (refusalOf (report (prim s none))).any (·.kind == .unclosed))

/-! ### Notes on parts of a recipe -/

/-- A note as a user who names a part gives it: tags, and an exact mark. One tag holds a line break and a right-to-left
override, which nothing reads. -/
def taggedNote : Note := { tags := ["bracket", "left\n\u202Eside"] }

/-- A note that marks the numbers of a part as rounded, as an angle in degrees that `degrees` rounds makes them. -/
def roundedNote : Note := { mark := .rounded, tags := ["turned"] }

/-- `s` with the note `n` on one of its parts: the first of a union or an intersection, the part taken away from a
difference, or else the whole. -/
def notedInside (n : Note) : Solid → Solid
  | .union a b => .union (.note n a) b
  | .inter a b => .inter (.note n a) b
  | .diff a b => .diff a (.note n b)
  | s@(.prim ..) | s@(.refused _) | s@(.note ..) => .note n s

/-- Whether two reports agree in every field, each measure exactly. -/
def sameReport (r q : Report) : Bool :=
  (r.volume - q.volume).isZero && (match r.area, q.area with
    | some a, some b => (a - b).isZero
    | none, none => true
    | _, _ => false) && r.faces == q.faces && r.edges == q.edges && r.vertices == q.vertices && r.exactness == q.exactness

/-- Whether two outcomes agree: reports that agree in every field, or refusals of one kind, in one sentence, about the
same operands. -/
def sameOutcome (x y : Res Report) : Bool :=
  match x, y with
  | .ok r, .ok q => sameReport r q
  | .error r, .error q => r.kind == q.kind && r.why == q.why && r.operands == q.operands
  | _, _ => false

/-- The recipes of the lists above. Each must give the same report, or the same refusal, with a note around the whole of
it and with one around one of its parts (`notedInside`). -/
def notedRecipes : List (String × Res Solid) :=
  handChecks.map (fun (name, s, _) => (name, s)) ++ exactnessChecks.map (fun (name, s, _) => (name, s)) ++ refusals ++
    reasons.map fun (name, s, _) => (name, s)

/-- Operations given a recipe with notes in it. A note changes no value: each must give what it gives for the bare
recipe. It keeps the notes on what it returns, so that a mark below `exact` reaches the report. -/
def noteChecks : List (String × Bool) :=
  let same := fun (x y : Res Solid) => sameOutcome (x.bind report) (y.bind report)
  let mark := fun (s : Res Solid) => (s.bind report).toOption.map (·.exactness)
  let marks := fun (bare noted : Res Solid) => mark bare == some .exact && mark noted == some .rounded
  let (o, z) := (at_ 0 0 0, at_ 0 0 1)
  let cube := b 1 0 0 2 1 1
  let two := b 1 0 0 2 1 1 ∪ b 3 0 0 4 2 1
  let cut := b 1 0 0 3 2 2 ∩ halfSpace (at_ 1 1 0) 4
  let rod := c 0 0 0 0 0 10 2
  let (start, stop) : (Surd × Surd) × (Surd × Surd) := ((1, 0), (0, 1))
  let post := b 0 0 0 10 10 4
  let walls := fun (s : Surf) => match s with | .plane n _ => n.z.isZero | _ => false
  let drafted := fun (s : Solid) => s.drafted walls z 0 (Surd.ofRat (4 / 5)) (Surd.ofRat (3 / 5))
  let frame := fun (s : Solid) => s.placed (at_ 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (-(4 / 5)) (3 / 5) 0) z
  -- The three ways out of `Brep.make`: a recipe with no box, one whose box is built at its own size (a side of 20),
  -- and one scaled to that size first (the unit block).
  let ways : List (String × Solid) :=
    [("a ball with no box", prim [(.sphere o 16, false)] none), ("a block of side 20", b 0 0 0 20 20 20),
     ("the unit block", b 0 0 0 1 1 1)]
  -- The test's approximate input is the first recipe that `exactnessChecks` lists as approximate.
  let rough := (exactnessChecks.find? (·.2.2 == .approximate)).bind (·.2.1.toOption)
  let found := fun (s : Solid) => (Brep.make s).toOption.map (·.exactness)
  [("the less exact is the smaller", decide (Exactness.approximate < .rounded ∧ Exactness.rounded < .exact) &&
     !decide (Exactness.exact ≤ .rounded) && Exactness.rounded.min .exact == .rounded),
   ("a tagged block turns whole as the bare one does", same (spin cube o z) (spin (.note taggedNote cube) o z)),
   ("and keeps its note", (spin (.note taggedNote cube) o z).toOption.any (·.peeled.1 == [taggedNote])),
   ("a tagged union of two blocks turns whole", same (spin two o z) (spin (.note taggedNote two) o z)),
   ("and partway", same (turn two o z start stop) (turn (.note taggedNote two) o z start stop)),
   ("a block cut by a tagged half-space turns whole", same (spin cut o z) (spin (notedInside taggedNote cut) o z)),
   ("and partway", same (turn cut o z start stop) (turn (notedInside taggedNote cut) o z start stop)),
   ("a tagged block slides", same (slid cube (at_ 0 0 3)) (slid (.note taggedNote cube) (at_ 0 0 3))),
   ("a tagged rod grows", same (rod.grown 1) ((Solid.note taggedNote rod).grown 1)),
   ("as a rod, which keeps its note", ((Solid.note taggedNote rod).grown 1).toOption.any (·.peeled.1 == [taggedNote])),
   ("a tagged block shrinks", same (cube.shrunk (ratio 1 4)) ((Solid.note taggedNote cube).shrunk (ratio 1 4))),
   ("a block cut by a tagged half-space shrinks", same (cut.shrunk (ratio 1 4)) ((notedInside taggedNote cut).shrunk (ratio 1 4))),
   ("a tagged block is offset with sharp edges",
     same (cube.sharply 1 fun _ => false) ((Solid.note taggedNote cube).sharply 1 fun _ => false)),
   ("a tagged post is drafted", same (drafted post) (drafted (.note taggedNote post))),
   ("a tagged block is placed", same (frame cube) (frame (.note taggedNote cube))),
   ("and refused alike by a frame that is not square",
     same (cube.placed o (at_ 1 0 0) (at_ 0 2 0) z) ((Solid.note taggedNote cube).placed o (at_ 1 0 0) (at_ 0 2 0) z)),
   ("blocks that touch, one tagged, are kept apart as the bare ones are",
     ((unite [.note taggedNote (b 0 0 0 1 1 1), b 1 0 0 2 1 1] false).toOption.map (·.length)) == some 2),
   ("and lies between the same bounds", (Solid.note taggedNote cut).volumeBetween 6 == cut.volumeBetween 6),
   ("a rounded block turned whole is rounded", marks (spin cube o z) (spin (.note roundedNote cube) o z)),
   ("and one cut by a rounded half-space", marks (spin cut o z) (spin (notedInside roundedNote cut) o z)),
   ("and turned partway", marks (turn cut o z start stop) (turn (notedInside roundedNote cut) o z start stop)),
   ("a rounded block slid is rounded", marks (slid cube (at_ 0 0 3)) (slid (.note roundedNote cube) (at_ 0 0 3))),
   ("a rounded rod grown is rounded", marks (rod.grown 1) ((Solid.note roundedNote rod).grown 1)),
   ("a rounded block offset is rounded", marks (cube.sharply 1 fun _ => false) ((Solid.note roundedNote cube).sharply 1 fun _ => false)),
   ("a rounded block placed is rounded", marks (frame cube) (frame (.note roundedNote cube))),
   ("a rounded block turned partway is rounded",
     marks (turn cube o z start stop) (turn (.note roundedNote cube) o z start stop)),
   ("a rounded block shrunk is rounded", marks (cube.shrunk (ratio 1 4)) ((Solid.note roundedNote cube).shrunk (ratio 1 4))),
   ("a rounded post drafted is rounded", marks (drafted post) (drafted (.note roundedNote post))),
   ("a rounded part taken away where it takes nothing still counts",
     marks (.ok (b 0 0 0 2 2 2)) (.ok (b 0 0 0 2 2 2 \ .note roundedNote (b 5 5 5 6 6 6))) &&
       ((b 0 0 0 2 2 2 \ .note roundedNote (b 5 5 5 6 6 6)).report.toOption.any fun r => (r.volume - 8).isZero)),
   ("an approximate boundary stays approximate under a rounded note",
     rough.any fun s => found s == some .approximate && found (.note roundedNote s) == some .approximate)] ++
  ways.map fun (name, s) => (s!"{name}, rounded, is rounded", marks (.ok s) (.ok (.note roundedNote s)))

/-! ### Marks that operations pass on -/

/-- A block and two linked rings, all disjoint. The tracer checks the rings against each other,
so the boundary is approximate. It is an approximate input of `markOps`. -/
def roughBlock : Solid :=
  b (-1) (-1) (-1) 1 1 1 ∪ ring (at_ 0 0 0) (at_ 0 0 1) 6 1 ∪ ring (at_ 6 0 0) (at_ 0 1 0) 3 1

/-- A block cut by two cylinders that cross and by a plane that meets their crossing at corners that no roots give, so
that the boundary is approximate. It is an approximate input of `markOps`. -/
def roughCut : Solid :=
  block (vec (-4) (-4) (-4)) (vec 4 4 4) ∩ Solid.cylinder (vec 0 0 (-5)) (vec 0 0 5) 2 ∩
    Solid.cylinder (vec (-5) (ratio 1 2) 0) (vec 5 (ratio 1 2) 0) 3 ∩ halfSpace (vec 1 1 1) (ratio 1 3)

/-- One part with the sides of two cylinders that cross and of two planes, one of which meets their crossing at corners that
no roots give, so that the boundary is approximate. It is an approximate input of `markOps`. -/
def roughPart : Solid :=
  prim [(.cyl (vec 0 0 0) (vec 0 0 1) 4, false), (.cyl (vec 0 (ratio 1 2) 0) (vec 1 0 0) 9, false),
    (.plane (vec 1 1 1) (ratio 1 3), false), (.plane (vec 0 0 (-1)) 4, false)] none

/-- The sides of two elliptic cylinders that cross at right angles, half axes 5000 and 4000 about the z-axis and 3000
and 6000 about the x-axis, inside a cube of planes at 100000. Floating point traces their crossing, so the boundary
of all the sides is approximate, while that of the planes alone is exact. It is an approximate input of `markChecks`.
The box `boxed` takes from that boundary ends at about x = 4999.963, short of the point (4999.99, 0, 0) of the part. -/
def crossedTubes : List (Surf × Bool) :=
  [(.tube (vec 0 0 0) (vec 5000 0 0) (vec 0 4000 0), false), (.tube (vec 0 0 0) (vec 0 3000 0) (vec 0 0 6000), false),
   (.plane (vec 1 0 0) 100000, false), (.plane (vec (-1) 0 0) 100000, false),
   (.plane (vec 0 1 0) 100000, false), (.plane (vec 0 (-1) 0) 100000, false),
   (.plane (vec 0 0 1) 100000, false), (.plane (vec 0 0 (-1)) 100000, false)]

/-- Whether `s` is a recipe that its own notes mark `approximate` (`Solid.exactness`), with a boundary, and a report
where it has one, marked so. -/
def markedRough (s : Res Solid) : Bool := match s with
  | .ok s => s.exactness == .approximate && (Brep.make s).toOption.any (·.exactness == .approximate) &&
    s.report.toOption.all (·.exactness == .approximate)
  | .error _ => false

/-- Whether `s` is a recipe with no mark below `exact` in it, and with a report marked `exact`. -/
def markedExact (s : Res Solid) : Bool := match s with
  | .ok s => s.exactness == .exact && s.report.toOption.any (·.exactness == .exact)
  | .error _ => false

/-- Operations that read the boundary of what they are given, each with an input whose boundary is approximate and one
whose boundary is exact. What each makes from the first must be marked approximate (`markedRough`), and what it makes
from the second exact (`markedExact`). -/
def markOps : List (String × Solid × Solid × (Solid → Res Solid)) :=
  let cube := block (vec (-1) (-1) (-1)) (vec 1 1 1)
  let edge := fun (p : P3) => p.z == 1 && p.y == 1
  let walls := fun (s : Surf) => match s with | .plane n _ => n.z.isZero | _ => false
  let top := facing (vec 0 0 1) 1
  let lift : Surf → Res (Option Surf) := fun t =>
    pure (some (if (t.same (.plane (vec 0 0 1) 1)).isSome then .plane (vec 0 0 1) (ratio 3 2) else t))
  [("chamfered", roughBlock, cube, (·.bevelled edge (fun _ => false) (.two (ratio 1 4) (ratio 1 4)))),
   ("chamfered by a bevel that grows", roughBlock, cube,
     (·.bevelledTo edge (fun _ => false) fun p => .two (ratio 1 4 + p.x * ratio 1 16) (ratio 1 4))),
   ("blended", roughBlock, cube, (·.blended edge (fun _ => false) (.two (ratio 1 4) (ratio 1 4)) (ratio 1 2))),
   ("filleted", roughBlock, cube, (·.filleted edge (ratio 1 4))),
   ("eased", roughBlock, cube, (·.eased edge fun p => ratio 1 8 + p.x * ratio 1 32)),
   ("rounded", roughBlock, cube, (·.rounded fun p => if edge p then some (ratio 1 4) else none)),
   ("drafted", roughBlock, cube, (·.drafted walls (vec 0 0 1) 0 (ratio 4 5) (ratio 3 5))),
   ("grown", roughBlock, cube, (·.grown (ratio 1 4))),
   ("shrunk", roughBlock, cube, (·.shrunk (ratio 1 4))),
   ("opened", roughBlock, cube, (·.opened (ratio 1 4))),
   ("filled", roughBlock, cube, (·.filled (ratio 1 4))),
   ("hollowed", roughBlock, cube, (·.hollowed (ratio 1 4) top)),
   ("wrapped", roughBlock, cube, (·.wrapped (ratio 1 4) top)),
   ("thickened as a sheet", roughBlock, cube, fun s => ({ of := s } : Sheet).thickened (ratio 1 4) 0),
   ("with its top moved, where it has one", roughCut, cube, (·.edited lift)),
   ("offset with sharp edges", roughPart, cube, (·.sharply (ratio (-1) 4) fun _ => false)),
   ("shelled", roughPart, cube, (·.shell (ratio 1 4) fun _ => false)),
   ("united with a block it meets, apart from what only touches", ring (vec 0 0 0) (vec 0 0 1) 4 1, cube, fun s => do
     let l ← unite [s, block (vec 3 (-1) (-1)) (vec 5 1 1), block (vec 6 (-1) (-1)) (vec 7 1 1)] false
     return unions l)]

/-- The marks of recipes that say how exact they are themselves, with `Solid.withMark`, and of operations that keep
them. -/
def markChecks : List (String × Bool) :=
  let cube := block (vec 0 0 0) (vec 1 1 1)
  let mark := fun (s : Res Solid) => (s.bind report).toOption.map (·.exactness)
  let rounded := cube.withMark .rounded
  let (c, z) := (vec 5 0 0, vec 0 0 1)
  [("a block marked rounded is rounded", mark (.ok rounded) == some .rounded),
   ("and has the volume of the bare block", (rounded.report.toOption.map (·.volume.toString)) ==
     (cube.report.toOption.map (·.volume.toString))),
   ("a block marked exact is the block", reprStr (cube.withMark .exact) == reprStr cube),
   ("a rounded block marked exact stays rounded", mark (.ok (rounded.withMark .exact)) == some .rounded),
   ("a rounded block marked approximate is approximate",
     mark (.ok (rounded.withMark .approximate)) == some .approximate),
   ("a rounded block marked rounded again gets no second note", reprStr (rounded.withMark .rounded) == reprStr rounded),
   ("a rounded block and an exact one, united, are rounded",
     mark (.ok (rounded ∪ block (vec 2 0 0) (vec 3 1 1))) == some .rounded),
   ("a block marked rounded, turned whole about a line beside it, is rounded",
     mark (spin rounded c z) == some .rounded),
   ("a block turned by an angle of 20° is rounded", mark (cube.turnedBy (Angle.ofDegrees 20)) == some .rounded),
   ("and by one of 30° exact", mark (cube.turnedBy (Angle.ofDegrees 30)) == some .exact),
   ("a ring's sector to 350° is rounded, and to 345° exact",
     mark (.ok ((ring (vec 0 0 0) z 10 2).sectorBy (Angle.ofDegrees 350))) == some .rounded &&
       mark (.ok ((ring (vec 0 0 0) z 10 2).sectorBy (Angle.ofDegrees 345))) == some .exact),
   ("a block swept from 20° to 30° about a line beside it is rounded",
     mark (cube.turnBy c z (Angle.ofDegrees 20) (Angle.ofDegrees 30)) == some .rounded),
   ("and from 30° to 20° rounded, and from 30° to 45° exact",
     mark (cube.turnBy c z (Angle.ofDegrees 30) (Angle.ofDegrees 20)) == some .rounded &&
       mark (cube.turnBy c z (Angle.ofDegrees 30) (Angle.ofDegrees 45)) == some .exact),
   ("a block with its sides drafted by 20° is rounded, and by 30° exact",
     [(20, Exactness.rounded), (30, .exact)].all fun (a, m) =>
       mark (cube.draftedBy (fun s => match s with | .plane n _ => n.z.isZero | _ => false) z 0 (Angle.ofDegrees a))
         == some m),
   ("a block with an edge chamfered at 20° is rounded, and at 45° exact",
     [(20, Exactness.rounded), (45, .exact)].all fun (a, m) =>
       mark (cube.bevelled (fun p => p.z == 1 && p.y == 1) (fun _ => false)
         (.angled (ratio 1 4) (Angle.ofDegrees a))) == some m),
   ("and so with a bevel that grows",
     [(20, Exactness.rounded), (45, .exact)].all fun (a, m) =>
       mark (cube.bevelledTo (fun p => p.z == 1 && p.y == 1) (fun _ => false)
         fun _ => .angled (ratio 1 4) (Angle.ofDegrees a)) == some m),
   ("and with an angle of its own at each end, whichever is rounded",
     [(45, 20, Exactness.rounded), (20, 45, .rounded), (45, 30, .exact)].all fun (a, a', m) =>
       mark (cube.bevelledTo (fun p => p.z == 1 && p.y == 1) (fun _ => false)
         fun p => .angled (ratio 1 4) (Angle.ofDegrees (if p.x.isZero then a else a'))) == some m),
   ("and with a blend",
     [(20, Exactness.rounded), (45, .exact)].all fun (a, m) =>
       mark (cube.blended (fun p => p.z == 1 && p.y == 1) (fun _ => false)
         (.angled (ratio 1 4) (Angle.ofDegrees a)) (ratio 1 2)) == some m),
   ("crossing elliptic cylinders, boxed, are approximate, and so is their tip past x = 4999.97",
     markedRough (boxed crossedTubes) &&
       markedRough (do return (← boxed crossedTubes) ∩ halfSpace (vec (-1) 0 0) (ratio (-499997) 100))),
   ("their planes alone, boxed, are exact", markedExact (boxed (planarSides crossedTubes))),
   -- Only the second tube's centre moves. With it at (6, 7) the walls pass so close to each other that the kernel does not show
   -- them apart, so that the solid the edit makes and checks is approximate although the one it is given is exact.
   ("two elliptic cylinders, one moved until they nearly meet, are marked as the boundary made to check the edit",
     [((6, 7), Exactness.approximate), ((7, 12), .exact)].all fun ((x, y), m) => (do
       let s := ellipticCylinder 5 4 (-10) 10 ∪ (← (ellipticCylinder 3 6 (-11) 11).moved (vec 0 16 0))
       let t ← s.edited fun f => pure (some (match f with
         | .tube c u w => .tube (if c.y.isZero then c else vec x y c.z) u w
         | f => f))
       return (Brep.make s).toOption.any (·.exactness == .exact) && t.exactness == m &&
         t.report.toOption.any fun r => r.exactness == m &&
           (m != .exact || (r.volume - 796 * Val.pi).isZero) : Res Bool).toOption.getD false),
   ("a solid described by the faces of an approximate boundary is approximate",
     [false, true].all fun all => markedRough do
       return (← roughCut.fromFaces (← Brep.make roughCut) [] all).1),
   ("a block offset by 0 or by 1/4 keeps a mark of its recipe", [Exactness.rounded, .approximate].all fun m => [(0 : Surd), ratio 1 4].all fun t =>
     [(·.grown t), (·.shrunk t), (·.opened t), (·.filled t), (·.hollowed t fun _ => false), (·.wrapped t fun _ => false),
       fun s => ({ of := s } : Sheet).thickened t t].all fun (f : Solid → Res Solid) =>
         (f (cube.withMark m)).toOption.any (·.exactness == m)),
   -- The two surfaces cross in a curve that no root gives. Shrunk side by side, the ball is out of reach of the cylinder.
   ("what a ball and a cylinder have in common is approximate, and exact where it is opened by 1",
     mark (.ok ballAndPost) == some .approximate && mark (ballAndPost.opened 1) == some .exact),
   ("an approximate sheet thickened by nothing is approximate",
     markedRough (({ of := roughBlock } : Sheet).thickened 0 0))]

/-! ### Tags of faces and edges -/

/-- A plate with two holes, the plate and each hole tagged, the right hole of radius `r` at `x`. -/
def holed (x : Int) (r : Surd) : Solid :=
  .diff (.diff ((b 0 0 0 10 6 1).tagged "plate") ((c 3 3 (-1) 3 3 2 1).tagged "left"))
    ((Solid.cylinder (at_ x 3 (-1)) (at_ x 3 2) r).tagged "right")

/-- The kind, side and tags of each face of the boundary of `s`, in the order of `Brep.faces`. -/
def faceNames (s : Solid) : Option (List (String × Bool × List String)) := do
  let b ← (Brep.make s).toOption
  return (b.faceTags s).map fun f => (((b.surfs[f.surf]?).map Surf.kind).getD "", f.out, f.tags)

/-- The tags of each face of the boundary of `s` that lies on the surface `t`. -/
def tagsOnSurf (s : Solid) (t : Surf) : Option (List (List String)) := do
  let b ← (Brep.make s).toOption
  return ((b.faceTags s).filter fun f => (b.surfs[f.surf]?).any fun u => (u.same t).isSome).map (·.tags)

/-- The tags of each face of the boundary of `s` on a surface that none of `l` is, as an operation makes. -/
def tagsOffSurfs (s : Solid) (l : List Surf) : Option (List (List String)) := do
  let b ← (Brep.make s).toOption
  return ((b.faceTags s).filter fun f => (b.surfs[f.surf]?).any fun u => !l.any fun t => (u.same t).isSome).map (·.tags)

/-- The surface of the side of a cylinder from `at_ x 3 _`, as `Solid.cylinder` writes it. -/
def bore (x : Int) (r : Surd) : Surf := .cyl (at_ x 3 0) (at_ 0 0 1) (r * r)

/-- A block of two halves stacked, each tagged: the lower `low`, the upper `high`. -/
def stacked : Solid := (b 0 0 0 2 2 1).tagged "low" ∪ (b 0 0 1 2 2 2).tagged "high"

/-- Whether what an operation gave for a tagged recipe, `tagged`, is what it gave for the bare one, `bare`: the same
report, or the same refusal, and without its notes the same recipe, so that a later operation takes it alike. -/
def sameBare (bare tagged : Res Solid) : Bool :=
  sameOutcome (bare.bind report) (tagged.bind report) &&
    match bare, tagged with
    | .ok s, .ok t => reprStr s.bare == reprStr t.bare
    | .error _, .error _ => true
    | _, _ => false

/-- Operations given a recipe with tagged parts. Each must give what it gives for the bare recipe (`sameBare`): tags
change no value. -/
def taggedOps : List (String × Solid × (Solid → Res Solid)) :=
  let top := fun (p : P3) => p.z == 2
  let rim := fun (p : P3) => p.z == 1 && ((p.x - 3) * (p.x - 3) + (p.y - 3) * (p.y - 3)) == 1
  let lift := fun (t : Surf) => if (t.same (.plane (at_ 0 0 1) 2)).isSome then pure (some (.plane (at_ 0 0 1) 3))
    else pure (some t)
  [("the top edges of two stacked halves, chamfered", stacked, (·.bevelled top (fun _ => false) (.two 1 1))),
   ("filleted", stacked, (·.filleted top (ratio 1 2))),
   ("blended", stacked, (·.blended top (fun _ => false) (.two 1 1) (ratio 1 2))),
   ("rounded", stacked, (·.rounded fun p => if top p then some (ratio 1 2) else none)),
   ("eased", stacked, (·.eased top fun p => ratio 1 4 + (p.x + p.y) * ratio 1 16)),
   ("cut back by a bevel that grows", stacked,
     (·.bevelledTo top (fun _ => false) fun p => .two (ratio 1 4 + p.x * ratio 1 8) (ratio 1 4))),
   ("their top face lifted", stacked, (·.edited lift)),
   ("grown", stacked, (·.grown (ratio 1 4))),
   ("shrunk", stacked, (·.shrunk (ratio 1 4))),
   ("hollowed", stacked, (·.hollowed (ratio 1 4) (facing (at_ 0 0 1) 2))),
   ("wrapped", stacked, (·.wrapped (ratio 1 4) (facing (at_ 0 0 1) 2))),
   ("the rim of a plate's tagged hole, chamfered", holed 7 1,
     (·.bevelled rim (fun _ => false) (.two (ratio 1 4) (ratio 1 4))))]

/-- Operations on what `edited` gives for recipes with tagged parts, and on that described by its faces. Each must give what it
gives for the bare recipe (`sameBare`). -/
def editedThen : List (String × Solid × (Solid → Res Solid)) :=
  let raise : Surf → Res (Option Surf) := fun t =>
    if (t.same (.plane (at_ 0 0 1) 2)).isSome then pure (some (.plane (at_ 0 0 1) 3)) else pure (some t)
  let inputs : List (String × Solid × (Surf → Res (Option Surf))) := [
    ("two stacked halves, their top lifted", stacked, raise),
    ("two stacked halves", stacked, fun t => pure (some t)),
    ("a block less a tagged ball", (b 0 0 0 4 4 4).tagged "block" \ (Solid.ball (at_ 4 4 4) 2).tagged "ball",
      fun t => pure (some t)),
    ("a block and a cylinder tagged apart", (b 0 0 0 4 4 4).tagged "block" ∩ (c 2 2 (-1) 2 2 5 2).tagged "rod",
      fun t => pure (some t)),
    ("a plate with two tagged holes", holed 7 1, fun t => pure (some t)),
    ("a block cut by a tagged half-space", (b 0 0 0 4 4 4).tagged "block" ∩ (halfSpace (at_ 1 1 1) 6).tagged "cut",
      fun t => pure (some t)),
    ("a block tagged once, its top lifted", (b 0 0 0 2 2 2).tagged "block", raise)]
  let ops : List (String × (Solid → Res Solid)) := [
    ("offset out with sharp edges", (·.sharply (ratio 1 4) fun _ => false)),
    ("offset in with sharp edges", (·.sharply (ratio (-1) 4) fun _ => false)),
    ("shelled", (·.shell (ratio 1 4) fun _ => false)),
    ("drafted", (·.drafted (fun t => (t.same (.plane (at_ 1 0 0) 2)).isSome) (at_ 0 0 1) 0 (ratio 4 5) (ratio 3 5))),
    ("grown", (·.grown (ratio 1 4))),
    ("shrunk", (·.shrunk (ratio 1 4)))]
  inputs.flatMap fun (name, s, change) => ops.flatMap fun (op, f) => [
    (s!"{name}, edited, then {op}", s, fun s => do f (← s.edited change)),
    (s!"{name}, edited and described by its faces, then {op}", s, fun s => do f (← described (← s.edited change)))]

def tagChecks : List (String × Bool) :=
  let plate := List.replicate 6 ("plane", true, ["plate"])
  let cube := (b 0 0 0 2 2 2).tagged "cube"
  let cubeSurfs := surfsOf (b 0 0 0 2 2 2)
  let top := fun (p : P3) => p.z == 2 && p.x == 2
  let halves := (b 0 0 0 1 1 1).tagged "a" ∪ (b 1 0 0 2 1 1).tagged "b"
  let lift := fun (t : Surf) => if (t.same (.plane (at_ 0 0 1) 1)).isSome then pure (some (.plane (at_ 0 0 1) 2))
    else pure (some t)
  let raise : Surf → Res (Option Surf) := fun t =>
    if (t.same (.plane (at_ 0 0 1) 2)).isSome then pure (some (.plane (at_ 0 0 1) 3)) else pure (some t)
  let half := Solid.cylinder (at_ 0 0 0) (at_ 0 0 2) 1 ∩ halfSpace (at_ 1 0 0) 0
  let odd := "a\nline\u202Eback"
  let dot := (Solid.prim [(.sphere (at_ 0 0 0) 0, false)] none).tagged "dot"
  [("every face of a plate with two tagged holes carries the name of its part",
     faceNames (holed 7 1) == some (plate ++ [("cylinder", false, ["left"]), ("cylinder", false, ["right"])])),
   ("the right hole made wider, the left hole keeps its name", tagsOnSurf (holed 7 (ratio 3 2)) (bore 3 1) == some [["left"]]),
   ("and the plate its own", tagsOnSurf (holed 7 (ratio 3 2)) (.plane (at_ 0 0 1) 1) == some [["plate"]]),
   ("and the right hole its own", tagsOnSurf (holed 7 (ratio 3 2)) (bore 7 (ratio 3 2)) == some [["right"]]),
   ("the right hole moved, the left hole keeps its name", tagsOnSurf (holed 8 1) (bore 3 1) == some [["left"]]),
   ("a slot cut first, the holes and the plate keep their names",
     let slotted := cuts ((b 0 0 0 10 6 1).tagged "plate")
       [b 4 (-1) (-1) 6 1 2, (c 3 3 (-1) 3 3 2 1).tagged "left", (c 7 3 (-1) 7 3 2 1).tagged "right"]
     tagsOnSurf slotted (bore 3 1) == some [["left"]] && tagsOnSurf slotted (bore 7 1) == some [["right"]] &&
       tagsOnSurf slotted (.plane (at_ 0 0 1) 1) == some [["plate"]]),
   ("two tagged halves that share a face have no face between them",
     (Brep.make halves).toOption.map (fun bh => (bh.faceTags halves).length) == some 6 &&
       tagsOnSurf halves (.plane (at_ 1 0 0) 1) == some []),
   ("and measure as the bare halves", sameOutcome halves.report (b 0 0 0 1 1 1 ∪ b 1 0 0 2 1 1).report),
   ("and their shared top face carries both names", tagsOnSurf halves (.plane (at_ 0 0 1) 1) == some [["a", "b"]]),
   ("a tag with a line break and a right-to-left override passes through as written",
     faceNames ((b 0 0 0 1 1 1).tagged odd) == some (List.replicate 6 ("plane", true, [odd]))),
   ("a chamfer's face carries the tags of both faces of its edge",
     tagsOffSurfs ((cube.bevelled top (fun _ => false) (.two 1 1)).toOption.getD cube) cubeSurfs == some [["cube"]]),
   ("a round's face too", tagsOffSurfs ((cube.filleted top 1).toOption.getD cube) cubeSurfs == some [["cube"]]),
   ("a chamfer between faces of two parts carries no tag, and adds none to them",
     ((holed 7 1).bevelled (fun p => p.z == 1 && ((p.x - 3) * (p.x - 3) + (p.y - 3) * (p.y - 3)) == 1)
       (fun _ => false) (.two (ratio 1 4) (ratio 1 4))).toOption.any fun s =>
         tagsOnSurf s (bore 3 1) == some [["left"]] && tagsOnSurf s (.plane (at_ 0 0 1) 1) == some [["plate"]] &&
           (faceNames s).any fun l => l.any (·.1 == "cone") && l.all fun (k, _, t) => k != "cone" || t.isEmpty),
   ("a block tagged once keeps its name on every face, edited with its top moved or with no change",
     [raise, fun t => pure (some t)].all fun change =>
       ((cube.edited change).toOption.bind faceNames).any fun l => l.length == 6 && l.all (·.2.2 == ["cube"])),
   ("a plate edited keeps on every face the plate's name, and the name of each of its parts",
     (((holed 7 1).tagged "part").edited lift).toOption.any fun s =>
       (faceNames s).any fun l => l.length == 8 && l.all (·.2.2.contains "part") &&
         ["plate", "left", "right"].map (fun t => (l.filter (·.2.2.contains t)).length) == [6, 1, 1] &&
         l.all (·.2.2.length == 2)),
   ("and each face of the stacked halves its own: the sides that they share both",
     ((stacked.edited fun t => pure (some t)).toOption.bind faceNames).any fun l =>
       l.length == 6 && (l.map (·.2.2)).mergeSort (toString · ≤ toString ·) ==
         [["high"], ["low", "high"], ["low", "high"], ["low", "high"], ["low", "high"], ["low"]]),
   ("a grown block's faces, edges and corners carry its name",
     ((cube.grown (ratio 1 4)).toOption.bind faceNames).any fun l => l.length == 26 && l.all (·.2.2 == ["cube"])),
   ("a block turned whole from two parts that carry one tag keeps it",
     ((spin ((b 1 0 0 3 2 2).tagged "t" ∩ (halfSpace (at_ 1 1 0) 4).tagged "t") (at_ 0 0 0) (at_ 0 0 1)).toOption.bind
       faceNames).any fun l => !l.isEmpty && l.all (·.2.2 == ["t"])),
   ("and a tag of only one of them reaches only its two ends, which stay in place",
     ((spin ((b 1 0 0 3 2 2).tagged "t" ∩ halfSpace (at_ 1 1 0) 4) (at_ 0 0 0) (at_ 0 0 1)).toOption.bind
       faceNames).any fun l => (l.filter (·.1 == "plane")).map (·.2.2) == [["t"], ["t"]] &&
         l.any (·.1 != "plane") && l.all fun (k, _, t) => k == "plane" || t.isEmpty),
   ("two faces that meet in two edges name them first and second",
     (Brep.make half).toOption.any fun bh =>
       let kind := fun (f : FaceTags) => ((bh.surfs[f.surf]?).map Surf.kind).getD ""
       ((bh.edgeTags half).filter fun e => (e.faces.map kind).mergeSort (· ≤ ·) == ["cylinder", "plane"] &&
         e.faces.any fun f => (bh.surfs[f.surf]?).any fun u => (u.same (.plane (at_ 1 0 0) 0)).isSome).map (·.nth) ==
         [0, 1]),
   ("a bevel that grows along an edge of one part adds no tag to the faces of another where it ends",
     (((b (-1) 0 0 3 2 2).tagged "x" ∩ (b 0 (-1) (-1) 2 3 3).tagged "y").bevelledTo (fun p => p.y == 2 && p.z == 2)
       (fun _ => false) fun p => .two (ratio 1 4 + p.x * ratio 1 8) (ratio 1 4)).toOption.any fun s =>
         tagsOnSurf s (.plane (at_ 1 0 0) 2) == some [["y"]] && tagsOnSurf s (.plane (at_ (-1) 0 0) 0) == some [["y"]]),
   ("a hollowed plate's own faces gain no name of its holes",
     ((holed 7 1).hollowed (ratio 1 4) (facing (at_ 0 0 (-1)) 0)).toOption.any fun s =>
       tagsOnSurf s (.plane (at_ 0 0 1) 1) == some [["plate"]] && tagsOnSurf s (bore 3 1) == some [["left"]]),
   ("a block less a half-space it does not reach keeps its six named faces, and the plane none",
     let cut := (b 0 0 0 2 2 2).tagged "cube" \ (halfSpace (at_ 0 0 (-1)) (-3)).tagged "air"
     (Brep.make cut).toOption.any fun br => br.surfs.length == 7 &&
       (br.faceTags cut).map (·.tags) == List.replicate 6 ["cube"]),
   ("a ball's one whole face carries its name",
     let ball := (Solid.ball (at_ 0 0 0) 1).tagged "ball"
     (Brep.make ball).toOption.any fun br => br.faceTags ball == [⟨0, true, ["ball"]⟩]),
   ("two blocks that touch along an edge give both sides of a plane they share both names",
     let touch := (b 0 0 0 1 1 1).tagged "a" ∪ (b 1 1 0 2 2 1).tagged "b"
     (Brep.make touch).toOption.any (fun br => (br.faceTags touch).length == 10) &&
       tagsOnSurf touch (.plane (at_ 1 0 0) 1) == some [["a", "b"], ["a", "b"]] &&
       tagsOnSurf touch (.plane (at_ 1 0 0) 0) == some [["a"]] && tagsOnSurf touch (.plane (at_ 1 0 0) 2) == some [["b"]]),
   ("a refusal names the tags of its surfaces",
     match Brep.make dot with
     | .error r => r.tagsIn dot == [["dot"]]
     | .ok _ => false)]

/-- The errors the kernel gives for what it does not support yet. These are counted, and are not failures. -/
def known : List String := [
  "'s face with a crossing for an edge is not measured",
  "a cone's face with a crossing and more than one loop is not measured",
  "a crossing with no round cylinder in it is not measured",
  ", not of the second degree, is not measured",
  "a crossing that is not alike on two sides is not measured",
  "a crossing cut short at a corner that no roots say is not measured",
  "a crossing cut short on a bore through a ball's middle is not measured"]

-- These generated pairs stop at the union, before any other report is requested.
-- Both the printed inputs and the actual primitives must match, in order.
private structure OpenUnion where
  index : Nat
  left : String
  right : String
  first : Solid
  second : Solid
  reason : String

private def openUnions : List OpenUnion := [
  ⟨51, "cone (-1, (1, -1)) + 1 along y, r 1 to 1", "ring (-1, (0, -2)) about y, 2 and 2",
    frustum (at_ (-1) 1 (-1)) (at_ (-1) 2 (-1)) 1 1, ring (at_ (-1) 0 (-2)) (at_ 0 1 0) 2 2,
    "a loop is open about (-1.002636, 2.000000, -0.000003)"⟩,
  ⟨183, "cone (-1, (-1, -1)) + 3 along y, r 2 to 2", "ring (1, (2, 1)) about x, 4 and 2",
    frustum (at_ (-1) (-1) (-1)) (at_ (-1) 2 (-1)) 2 2, ring (at_ 1 2 1) (at_ 1 0 0) 4 2,
    "a loop is open at (-1, 2, -3)"⟩,
  ⟨223, "cylinder (0, (2, 1)) + (4, (0, 0)) r 1", "ring (1, (0, 0)) about y, 1 and 3",
    c 0 2 1 4 2 1 1, ring (at_ 1 0 0) (at_ 0 1 0) 1 3,
    "a loop is open about (1.000214, 3.000000, 1.000000)"⟩,
  ⟨306, "cylinder (-1, (2, -1)) + (2, (0, 0)) r 1", "ring (2, (0, -1)) about x, 1 and 1",
    c (-1) 2 (-1) 1 2 (-1) 1, ring (at_ 2 0 (-1)) (at_ 1 0 0) 1 1,
    "a loop is open about (1.000000, 1.000005, -0.996838)"⟩,
  ⟨525, "cylinder (0, (-1, 0)) + (0, (0, 5)) r 2", "ring (2, (0, 0)) about x, 1 and 2",
    c 0 (-1) 0 0 (-1) 5 2, ring (at_ 2 0 0) (at_ 1 0 0) 1 2,
    "a loop is open about (0.000000, 1.000000, 0.000290)"⟩,
  ⟨589, "cylinder (1, (-2, -2)) + (0, (0, 4)) r 1", "ring (2, (-1, -1)) about y, 2 and 1",
    c 1 (-2) (-2) 1 (-2) 2 1, ring (at_ 2 (-1) (-1)) (at_ 0 1 0) 2 1,
    "a loop is open about (0.000000, -2.000000, -0.999710)"⟩,
  ⟨659, "cone (1, (-1, -1)) + 1 along z, r 1 to 0", "ring (-2, (-1, 1)) about z, 2 and 2",
    frustum (at_ 1 (-1) (-1)) (at_ 1 (-1) 0) 1 0, ring (at_ (-2) (-1) 1) (at_ 0 0 1) 2 2,
    "a loop is open about (0.000012, -1.004896, -1.000000)"⟩,
  ⟨803, "ring (-2, (-1, 0)) about x, 4 and 1", "cylinder (-1, (0, 2)) + (0, (0, 5)) r 1",
    ring (at_ (-2) (-1) 0) (at_ 1 0 0) 4 1, c (-1) 0 2 (-1) 0 7 1,
    "a loop is open about (-1.000000, -1.000000, 4.000001)"⟩,
  ⟨901, "ring (-2, (-1, 2)) about y, 4 and 2", "cylinder (-1, (0, 0)) + (0, (0, 5)) r 3",
    ring (at_ (-2) (-1) 2) (at_ 0 1 0) 4 2, c (-1) 0 0 (-1) 0 5 3,
    "a loop is open about (1.830948, 0.992843, 2.000001)"⟩]

private def samePrimitive : Solid → Solid → Bool
  | .prim sides box, .prim other extent => sides == other && box == extent
  | _, _ => false

private def OpenUnion.accepts (u : OpenUnion) (m n : String) (p q : Solid) (error : Option Refusal) : Bool :=
  m == u.left && n == u.right && samePrimitive p u.first && samePrimitive q u.second &&
    error.any (fun e => e.kind == .unclosed && e.why == u.reason) &&
    let s := (p ∪ q).bare
    Brep.fewSurfs (Brep.tabled s).1 && Brep.fewSurfs (Brep.tabled s.owned).1

private def openUnionControls (u : OpenUnion) : Bool :=
  let e : Refusal := { kind := .unclosed, why := u.reason }
  let accepts := u.accepts u.left u.right u.first u.second
  accepts (some e) && !accepts none && !accepts (some { e with why := e.why ++ "!" }) &&
    !accepts (some { e with kind := .unsupported }) &&
    !u.accepts u.right u.left u.second u.first (some e) &&
    !u.accepts u.left u.right (b 0 0 0 1 1 1) u.second (some e)

/-- `backToBack p q` is `true` when the two solids may touch back to back, that is, when a face of each lies on the
same surface, facing opposite ways. -/
def backToBack (p q : Solid) : Res Bool := do
  let (l, m) := (← (← Brep.make p).faces, ← (← Brep.make q).faces)
  return l.any fun f => m.any fun g => (f.surf.same g.surf).any fun turned => (f.out == g.out) == turned

def isZero (x : Iv) : Bool := x.hasZero && x.hi - x.lo < mkRat 1 (10 ^ 15)

/-- Solids whose edges are traced in floating point, scaled by `k`. -/
def followed (k : Rat) : List (String × Solid) :=
  let at_ := fun (x y z : Rat) => vec (Surd.ofRat (k * x)) (Surd.ofRat (k * y)) (Surd.ofRat (k * z))
  let long := fun (x : Rat) => Surd.ofRat (k * x)
  [("a ring less a bar", Solid.ring (at_ 0 0 0) (vec 0 0 1) (long 10) (long 3) \ Solid.cylinder (at_ 10 0 (-9)) (at_ 10 1 9) (long 2)),
   ("two skew bars", Solid.cylinder (at_ (-9) 0 0) (at_ 9 0 0) (long 3) ∪ Solid.cylinder (at_ 0 (1 / 2) (-9)) (at_ 0 (1 / 2) 9) (long 2)),
   ("half a ball less a skew bar", (Solid.ball (at_ 0 0 0) (long 5) \ Solid.cylinder (at_ 1 2 (-9)) (at_ 1 1 9) (long 2))
     \ Solid.block (at_ 0 (-9) (-9)) (at_ 9 9 0))]

/-- The numbers of edges, faces and vertices of a solid. -/
def counts (s : Solid) : Res (Nat × Nat × Nat) := do
  let b ← Brep.make s
  let f ← b.faces
  if !b.closed then throw "not closed"
  return (b.edges.length, f.length, (b.vertices f).length)

/-- A solid scaled down by a factor of a thousand million, or up by as much, is the same solid. -/
def sizeChecks : List (String × Bool) :=
  (followed 1).zipIdx.flatMap fun ((name, s), i) =>
    let same := (counts s).toOption
    [-9, -4, -1, 1, 2, 5, 9].map fun (e : Int) =>
      (s!"{name}, 10^{e} times as large", same.isSome && ((followed ((10 : Rat) ^ e))[i]?.bind fun (_, s) => (counts s).toOption) == same)

/-- Balls in a bore and in a cone, centred on the wall and beside it, and a cone with its apex on a bore's wall. No sum
of other measures would catch a part that is half a ball too large, so we check each between two bounds that do not use
the boundary. -/
def borne : List (String × Solid) :=
  let bore := Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 2
  let cone := fun (top wide : Surd) => Solid.frustum (vec 0 0 0) (vec 0 0 top) 0 wide
  let down := Solid.frustum (vec 0 0 (-4)) (vec 0 0 0) 4 0
  [("a small ball on a bore's wall", bore ∩ ball (vec 2 0 0) 1), ("a ball on a bore's wall", bore ∩ ball (vec 2 0 0) 3),
   ("a large ball on a bore's wall", bore ∩ ball (vec 2 0 0) 5), ("a small ball on a cone's wall", cone 10 5 ∩ ball (vec 3 0 6) 1),
   ("a ball on a wide cone's wall", cone 30 60 ∩ ball (vec 10 0 5) 2), ("a ball on a narrow cone's wall", cone 30 3 ∩ ball (vec 1 0 10) 5),
   ("a ball centred beyond a cone's apex", down ∩ ball (vec (ratio 1 2) 0 1) 2),
   ("a ball centred beyond a cone's apex, less the cone", ball (vec (ratio 1 2) 0 1) 2 \ down),
   ("a ball centred on a cone's wall beyond its apex", down ∩ ball (vec 1 0 1) 2),
   ("a ball centred beyond a cone's apex, cut short", down ∩ ball (vec (ratio 1 2) 0 1) 2 ∩ block (vec (-9) (-9) (-9)) (vec (ratio 1 4) 9 9)),
   ("and its other part", down ∩ ball (vec (ratio 1 2) 0 1) 2 ∩ block (vec (ratio 1 4) (-9) (-9)) (vec 9 9 9)),
   ("a ball in a cone", cone 10 5 ∩ ball (vec 1 0 6) 2), ("a ball about a cone's apex", cone 10 5 ∩ ball (vec (ratio 1 2) 0 1) 3),
   ("a ball through a cone and its base", cone 10 5 ∩ ball (vec 3 0 9) 2),
   ("a cone with its apex on a bore's wall", Solid.frustum (vec (-1) (-1) 0) (vec 0 (-1) 0) 1 0 ∩ Solid.cylinder (vec 0 2 0) (vec 0 2 1) 3)]

/-! ### Reports that the kernel checks against bounds itself -/

/-- What `Report.checked` or `Solid.checkedReport` gives, without the report: `between`, `undecided` or `unbounded`, or the
kind of the refusal. -/
def outcome (c : Res Checked) : String :=
  match c with
  | .ok (.between ..) => "between"
  | .ok (.undecided ..) => "undecided"
  | .ok (.unbounded _) => "unbounded"
  | .error why => (reprStr why.kind).splitOn "." |>.getLastD ""

/-- Checks of each outcome of comparing a report with bounds. The kernel gives no report with a volume below zero, so the
reports with one are written out. -/
def checkedChecks : List (String × Bool) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let given := fun (volume : Val) (area : Option Val) => (⟨volume, area, [], 0, 0, .exact⟩ : Report)
  let block := block (vec 0 0 0) (vec 1 1 1)
  let unit := (Surf.sphere (vec 0 0 0) 1, false)
  -- Two arcs so nearly equal that nothing tells their difference from zero.
  let thin := Val.acos (ratio 1 3) - Val.acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 600)))
  let refusal := fun (c : Res Checked) => (refusalOf c).map fun r => (r.kind, r.operands)
  [("the volume of a unit block is between its bounds", match block.checkedReport 4 with
     | .ok (.between r lo hi) => (r.volume - n 1).isZero && lo ≤ 1 && 1 ≤ hi && hi - lo ≤ 1 / 16
     | _ => false),
   ("the volume of a unit ball is between its bounds", outcome ((ball (vec 0 0 0) 1).checkedReport 8) == "between"),
   ("a volume that is one of the bounds is between them", outcome ((given (n 1) (n 6)).checked (some (1, 2))) == "between" &&
     outcome ((given (n 2) (n 6)).checked (some (1, 2))) == "between"),
   ("a volume above its bounds is refused, about it and them",
     refusal ((given (n 3) (n 6)).checked (some (1, 2))) == some (.contradicted, [.measure (n 3), .number 1, .number 2])),
   ("a volume below its bounds is refused, about it and them",
     refusal ((given 0 (n 6)).checked (some (1, 2))) == some (.contradicted, [.measure 0, .number 1, .number 2])),
   ("a volume below zero is refused with no bounds",
     refusal ((given (n (-1)) (n 6)).checked none) == some (.contradicted, [.measure (n (-1))])),
   ("a volume below zero is refused as one below zero, though it lies outside the bounds too",
     (refusalOf ((given (-Val.pi) (n 6)).checked (some (1, 2)))).any fun r =>
       r.operands == [.measure (-Val.pi), .number 1, .number 2] && (r.why.splitOn "below zero").length == 2),
   ("an area below zero is refused, though the volume is between its bounds",
     refusal ((given (n 1) (n (-6))).checked (some (1, 2))) == some (.contradicted, [.measure (n (-6))])),
   ("a volume so near a bound that nothing tells the two apart is not decided",
     outcome ((given thin none).checked (some (0, 1))) == "undecided"),
   ("nor is a volume that is not a well-formed number, 1/2 + √(-1), though its enclosure lies between the bounds",
     outcome ((given (Val.ofSurd (.ext (ratio 1 2) 1 (-1))) none).checked (some (0, 1))) == "undecided"),
   ("a wrong volume between its bounds passes: 63999 for a cube of side 40 with a ball of radius 1 taken out",
     outcome ((given (n 63999) none).checked (((Solid.block (vec 0 0 0) (vec 40 40 40)) \
       ball (vec 20 20 20) 1).volumeBetween 12)) == "between"),
   ("a ball with no box is not checked", outcome ((prim [unit] none).checkedReport 8) == "unbounded"),
   ("nor is a ball with a box that is inside out",
     outcome ((prim [unit] (some ⟨(1, 1, 1), (-1, -1, -1)⟩)).checkedReport 8) == "unbounded"),
   ("the outside of a ball, given the ball's box, is refused as below zero, and the sentence names the box",
     (refusalOf ((prim [(unit.1, true)] (some ⟨(-1, -1, -1), (1, 1, 1)⟩)).checkedReport 8)).any fun r =>
       r.kind == .contradicted && (r.why.splitOn "below zero").length == 2 &&
         (r.why.splitOn "a box given by hand").length == 2),
   ("a ball given a box that cuts it is refused, its volume being outside the bounds over that box",
     outcome ((prim [unit] (some ⟨(0, 0, 0), (1, 1, 1)⟩)).checkedReport 8) == "contradicted"),
   ("a recipe that is refused is refused for its own reason",
     outcome ((ball (vec 0 0 0) 0).checkedReport 8) == "invalid"),
   ("a report that passes is the report itself, with its mark", match (block.withMark .rounded).checkedReport 4 with
     | .ok (.between r ..) => r.exactness == .rounded && r.faces == [("plane", 6)]
     | _ => false)]

/-- Solids that are hard to measure, with the volume of each to within `10⁻²`, found by numerical integration outside the
kernel: rounds written as differences under a cone and a dome, balls about a cone's apex centred beyond it, surfaces that
all but touch, and pieces of two rings. Whatever `Solid.report` makes of them, `Solid.checkedReport` gives no volume that is wrong: it gives
the right one, or refuses. -/
def hardSolids : List (String × Solid × Rat) :=
  let big := block (vec 0 0 0) (vec 10 10 40)
  let cone := prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none
  let roof := big ∩ cone
  let corner := fun (r h : Surd) => block (vec 0 0 0) (vec r r h) \ Solid.cylinder (vec r r 0) (vec r r h) r
  let dome := block (vec 0 0 0) (vec 10 10 20) ∩ ball (vec 5 5 0) 15
  let spike := Solid.frustum (vec 0 0 (-4)) (vec 0 0 0) 4 0
  let half := ratio 1 2
  let bore := Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 2
  let off := fun (n : Nat) => Surd.ofRat (mkRat 1 (10 ^ n))
  let (left, right) := (halfSpace (vec 1 0 0) 0, halfSpace (vec (-1) 0 0) (-1))
  let (ringA, ringB) := (ring (vec 0 0 0) (vec 0 0 1) 2 half, ring (vec 2 0 0) (vec 0 0 1) 2 half ∩ right)
  [("half a ring, cut twice, and a piece of another", (ringA ∩ halfSpace (vec 1 0 0) 1 ∩ left) ∪ ringB, 11.519712),
   ("the same in the other order", ringB ∪ (ringA ∩ halfSpace (vec 1 0 0) 1 ∩ left), 11.519712),
   ("half a ring, cut once, and a piece of another", (ringA ∩ left) ∪ ringB, 11.519712),
   ("a roof with a rounded edge", roof \ corner 3 40, 2571.37), ("what the round takes from the roof", corner 3 40 ∩ roof, 46.03),
   ("a dome with a rounded edge", dome \ corner 3 20, 1416.507),
   ("a ball about a cone's apex, centred beyond it", spike ∩ ball (vec half 0 1) 2, 0.677007),
   ("such a ball that hardly reaches the cone", spike ∩ ball (vec half 0 1) (ratio 6 5), 0.000986),
   ("a ball that reaches 10^-14 beyond a bore", bore ∩ ball (vec (1 + off 14) 0 0) 1, 4.188790),
   ("a ball that reaches 10^-50 beyond a bore", bore ∩ ball (vec (1 + off 50) 0 0) 1, 4.188790),
   ("two bars whose radii differ by 10^-50",
     Solid.cylinder (vec 0 0 (-3)) (vec 0 0 3) 1 ∩ Solid.cylinder (vec (-3) 0 0) (vec 3 0 0) (1 - off 50), 5.333333)]

/-- What is wrong, if anything, with the checked report of a solid whose volume is `want` to within `10⁻²`. -/
def hardWrong (s : Solid) (want : Rat) : Option String :=
  match s.checkedReport boundsDepth with
  | .error _ => none
  | .ok (.between r ..) | .ok (.undecided r ..) | .ok (.unbounded r) =>
    let v := r.volume.enclose
    if want - 1 / 100 ≤ v.lo && v.hi ≤ want + 1 / 100 then none else
      some s!"a volume of {places v.lo false}, not {places want false}, got through the check"

/-- Prints a line immediately, even when output is not a terminal and would otherwise be buffered until the end. -/
def say (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-! ### Faces in several parts -/

/-- Solids with a curved face in several parts, or with a hole, the surface's kind, how many parts there are, and the
volume, worked out by hand. -/
def partChecks : List (String × Solid × String × Int × Val) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let half := halfSpace (vec 1 0 0) 0
  let bar := fun (lo hi : Surd) => Solid.cylinder (vec 0 0 lo) (vec 0 0 hi) 1
  let oval := fun (lo hi : Surd) => ellipticCylinder 1 2 lo hi
  let waist := fun (lo hi : Surd) => quadric 1 0 1 lo hi
  let bowl := fun (lo hi : Surd) => quadric 0 1 0 lo hi
  -- A window half as deep as the bar is wide, and a plug that stands free in it. Each is as deep as the bar's side.
  let wide := Solid.cylinder (vec 0 0 0) (vec 0 0 6) 5
  let window := wide \ block (vec 0 (-4) 1) (vec 9 4 5)
  let plug := wide ∩ block (vec 0 (-3) 2) (vec 9 3 4)
  let notch := block (vec (-9) (-3) 2) (vec 1 3 4)
  -- The part of the disc of radius 5 with `x ≥ 0` and `|y| ≤ k`, for `(k, m)` of length 5.
  let strip := fun (k m : Surd) => Val.ofSurd (k * m) + n 25 * (Val.pi * n (1 / 2) - Val.acos (k / 5))
  let rod := fun (r : Surd) => Solid.cylinder (vec 0 0 (-2)) (vec 0 0 2) r
  let above := prim [(.saddle (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1), true)] none
  let pipe := rod 1 \ rod (ratio 2 3)
  [("a bar and half a bar over it", bar 0 1 ∪ (bar 2 3 ∩ half), "cylinder", 2, n (3 / 2) * Val.pi),
   ("a bar and two halves", bar 0 1 ∪ (bar 2 3 ∩ half) ∪ (bar 4 5 ∩ half), "cylinder", 3, n 2 * Val.pi),
   ("a bar with a window", window, "cylinder", 1, n 150 * Val.pi - n 4 * strip 4 3),
   ("a bar with a plug in its window", window ∪ plug, "cylinder", 2, n 150 * Val.pi - n 4 * strip 4 3 + n 2 * strip 3 4),
   ("half a bar with a notch in its side", (wide ∩ half) \ notch, "cylinder", 1, n 75 * Val.pi - n 2 * strip 3 4),
   ("an elliptic bar and half of one", oval 0 1 ∪ (oval 2 3 ∩ half), "elliptic cylinder", 2, n 3 * Val.pi),
   ("half an elliptic bar with a notch in its side", (oval 0 6 ∩ half) \ block (vec (-2) (-1) 2) (vec 1 1 4),
     "elliptic cylinder", 1, n 6 * Val.pi - n 2 * (Val.ofSurd (Surd.sqrtRat (3 / 4)) + n 2 * (Val.pi * n (1 / 2) - Val.acos (ratio 1 2)))),
   ("a cone and half of one", frustum (vec 0 0 0) (vec 0 0 1) 2 3 ∪ (frustum (vec 0 0 2) (vec 0 0 3) 4 5 ∩ half), "cone", 2,
     n (19 / 3 + 61 / 6) * Val.pi),
   ("a hyperboloid and half of one", waist 0 1 ∪ (waist 2 3 ∩ half), "quadric", 2, n (4 / 3 + 11 / 3) * Val.pi),
   ("a paraboloid and half of one", bowl 0 1 ∪ (bowl 2 3 ∩ half), "quadric", 2, n (1 / 2 + 5 / 4) * Val.pi),
   ("a double cone", quadric 0 0 1 (-3) 3, "quadric", 2, n 18 * Val.pi),
   ("a rod and a pipe round it above a saddle", (rod (ratio 1 3) ∪ pipe) ∩ above, "saddle", 2, n (4 / 3) * Val.pi),
   ("a quarter of them", ((rod (ratio 1 3) ∪ pipe) ∩ above).sector 0 1, "saddle", 2, n (1 / 3) * Val.pi - n (11 / 108)),
   ("the pipe alone", pipe ∩ above, "saddle", 1, n (10 / 9) * Val.pi),
   ("a torus that reaches its axis, less its middle and a quarter of one cap",
     (ring (vec 0 0 0) (vec 0 0 1) 1 2 \ block (vec (-9) (-9) (-1)) (vec 9 9 1)) \
       (ring (vec 0 0 0) (vec 0 0 1) 1 2 ∩ block (vec 0 0 1) (vec 9 9 (ratio 3 2))), "torus", 2,
     -- `π (1 + √(4 - z²))²` over the heights of each cap, less `π (1 - √(4 - z²))²` where the torus dips towards its axis,
     -- above √3, and less a quarter of the first up to 3/2.
     n 2 * (n (5 - 7 / 3) * Val.pi + n 2 * Val.pi * capHalf 1 2) -
       n 2 * (Val.ofSurd (Surd.ofRat (22 / 3) - 4 * Surd.sqrtRat 3) * Val.pi - n 2 * Val.pi * capHalf (Surd.sqrtRat 3) 2) - n (1 / 4) * (n (5 / 2 - 19 / 24) * Val.pi + n 2 * Val.pi * capHalf 1 (ratio 3 2)))]
where
  /-- `∫ √(4 - z²) dz` from `lo` to `hi`. -/
  capHalf (lo hi : Surd) : Val :=
    let to := fun (z : Surd) => Val.ofSurd (z / 2 * (rootOf "a cap" (4 - z * z)).toOption.getD 0) +
      2 * (Val.pi * Val.ofSurd (ratio 1 2) - Val.acos (z / 2))
    to hi - to lo

/-- Between the heights `-k³` and `k³`, the solid of the cubic `ρ = 2 - t²`, `h = t³`, turned. Its cusp is at `t = 0`, halfway
along. The volume is `3 π ∫ (2 - t²)² t² dt` from `-k` to `k`. -/
def cuspChecks : List (String × Bool) :=
  [((1 : Rat), (142 / 35 : Rat)), (1 / 2, 1919 / 2240)].map fun (k, want) =>
    let h := Surd.ofRat (k * k * k)
    (s!"a turned cubic with a cusp, up to {h}", ((do
      let side ← turnedCubic (1, -1) (ratio 7 3, 1) (ratio 7 3, -1) (1, 1) (vec 0 0 0) (vec 0 0 1) (vec 0 0 0)
      (prim [side, (.plane (vec 0 0 1) h, false), (.plane (vec 0 0 (-1)) h, false)] none).report) : Res Report).toOption.any fun r =>
        (r.volume - Val.ofSurd (Surd.ofRat want) * Val.pi).isZero)

/-- Two cubics turned, each with its control points in both orders, which is the same solid. `ρ = t (t + 2) (t + 3)`,
`h = (t + 2)²` closes in a lens between `t = -3` and `t = -2`, below the bowl it goes on in from `t = 0`. So does
`ρ = -(t + 1) (t + 2) (t + 3)`, `h = t²` between `t = -2` and `t = -1`, with a bowl from `t = -3`. With both in the solid, with
a part of the lens, and with one of them alone: how many parts the face has, and the volume `π ∫ ρ² dh`. -/
def lensChecks : List (String × Bool) :=
  let first : List (Surd × Surd) := [(0, 4), (2, ratio 16 3), (ratio 17 3, 7), (12, 9)]
  let second : List (Surd × Surd) := [(-6, 0), (ratio (-29) 3, 0), (ratio (-46) 3, ratio 1 3), (-24, 1)]
  let cut := fun (points : List (Surd × Surd)) (inner lo hi : Surd) => (do
    let [p, q, r, s] := points | throw "not four points"
    let side ← turnedCubic p q r s (vec 0 0 0) (vec 0 0 1) (vec 0 0 inner)
    return prim [side] none ∩ halfSpace (vec 0 0 1) hi ∩ halfSpace (vec 0 0 (-1)) (-lo) : Res Solid)
  let rows := fun (one two : List (Surd × Surd)) => ([
    ("with a lens below its bowl", cut one 8 (-1) 5, 2, 3.574703814367), ("the same, moved", (do (← cut one 8 (-1) 5).moved (vec 1 2 3)), 2, 3.574703814367),
    ("the same, twice as large", (do (← cut one 8 (-1) 5).scaled 2), 2, 28.597630514936), ("without its lens", cut one 8 3 5, 1, 2.879065441073),
    ("with a longer lens", cut two 10 (-1) 16, 2, 194.075626), ("with a part of its longer lens", cut two 10 2 16, 2, 193.806532),
    ("with a longer lens and little of its bowl", cut two 10 (-1) 10, 2, 0.854443488)] : List (String × Res Solid × Int × Rat))
  let ended := (rows first.reverse second.reverse).map fun (name, row) => (name ++ ", from its other end", row)
  (rows first second ++ ended).map fun (name, s, parts, volume) =>
    (s!"a turned cubic {name}", (s.bind report).toOption.any fun r => r.faces.lookup "turned cubic" == some parts &&
      (let v := r.volume.enclose; volume - mkRat 1 (10 ^ 6) < v.lo && v.hi < volume + mkRat 1 (10 ^ 6)))

/-- The STEP file of a solid with a face in several parts has a face for each, with its holes in it, or is refused. -/
def partFileChecks : List (String × Bool) :=
  let half := halfSpace (vec 1 0 0) 0
  let bar := fun (lo hi : Surd) => Solid.cylinder (vec 0 0 lo) (vec 0 0 hi) 1
  let oval := fun (lo hi : Surd) => ellipticCylinder 1 2 lo hi
  let waist := fun (lo hi : Surd) => quadric 1 0 1 lo hi
  let through := block (vec (-9) (ratio (-1) 2) (ratio 1 4)) (vec 9 (ratio 1 2) (ratio 3 4))
  let (corner, opposite) := (half ∩ halfSpace (vec 0 1 0) 0, halfSpace (vec (-1) 0 0) 0 ∩ halfSpace (vec 0 (-1) 0) 0)
  let faces := fun (s : Solid) => (s.step "parts").toOption.map fun text => (text.splitOn "ADVANCED_FACE(").length - 1
  [("a bar and half a bar over it", faces (bar 0 1 ∪ (bar 2 3 ∩ half)) == some 7),
   ("a hyperboloid and half of one", faces (waist 0 1 ∪ (waist 2 3 ∩ half)) == some 7),
   ("half a bar with a hole through it", faces ((bar 0 1 ∩ half) \ through) == some 8),
   ("half an elliptic bar with a hole through it", faces ((oval 0 1 ∩ half) \ through) == some 8),
   ("two opposite quarters of a torus with a point for its hole", faces (ring (vec 0 0 0) (vec 0 0 1) 2 2 ∩ (corner ∪ opposite)) == some 6),
   ("two opposite quarters of a lemon", faces (ring (vec 0 0 0) (vec 0 0 1) (-1) 2 ∩ (corner ∪ opposite)) == some 6),
   ("an elliptic bar and half of one", (refusalOf ((oval 0 1 ∪ (oval 2 3 ∩ half)).step "parts")).any (·.kind == .unsupported))]

/-- Solids inside a cone given by its foot, on both sides of its apex: the volume, the area and how many parts the
cone's face has. A round cone of slope 1/2 and height 2 has the area `√5 π` round its side. -/
def apexChecks : List (String × Solid × Val × Val × Int) :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let inside := prim [(.horn (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 2), false)] none
  let between := fun (lo hi : Surd) => inside ∩ block (vec (-20) (-20) lo) (vec 20 20 hi)
  let half := halfSpace (vec 0 1 0) 0
  let side := Val.ofSurd (Surd.sqrtRat 5) * Val.pi
  [("above its apex", between 0 2, n (2 / 3) * Val.pi, side + Val.pi, 1),
   ("below its apex", between (-2) 0, n (2 / 3) * Val.pi, side + Val.pi, 1),
   ("on both sides", between (-2) 2, n (4 / 3) * Val.pi, 2 * side + 2 * Val.pi, 2),
   ("on both sides, unevenly", between (-1) 2, n (3 / 4) * Val.pi, n (5 / 4) * side + n (5 / 4) * Val.pi, 2),
   ("in two pieces apart", between 1 2 ∪ between (-2) (-1), n (7 / 6) * Val.pi, n (3 / 2) * side + n (5 / 2) * Val.pi, 2),
   ("half of both sides", between (-2) 2 ∩ half, n (2 / 3) * Val.pi, side + Val.pi + 4, 2),
   ("one side and half the other", between 0 2 ∪ (between (-2) 0 ∩ half), Val.pi, n (3 / 2) * (side + Val.pi) + 2, 2),
   ("taken out of a block", block (vec (-2) (-2) (-2)) (vec 2 2 2) \ inside, n 64 - n (4 / 3) * Val.pi,
     n 96 - 2 * Val.pi + 2 * side, 2)]

/-! ### Faces pinched to a point where two of their edges touch -/

/-- A solid with an edge that touches another inside both: its orders, its volume and area, its faces of each kind, its edges and its
vertices, and whether that is known exactly. -/
structure Pinched where
  name : String
  orders : List Solid
  volume : Val
  area : Val
  faces : List (String × Int)
  edges : Nat
  vertices : Nat
  exact : Bool := true

/-- Solids with a face that is pinched to a point where two edges touch, and controls, where one edge is clear of the other. The
face is two there, or still one if it goes on round. Volumes and areas are worked out by hand. An edge that touches with the
curvature of the other leaves open on which side it lies, and the count is approximate. -/
def pinchedSolids : List Pinched :=
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let pi := fun (x : Rat) => n x * Val.pi
  let bar := block (vec (-2) 0 0) (vec 2 2 2)
  let wide := block (vec (-2) 0 0) (vec 2 3 2)
  let post := Solid.cylinder (vec 0 1 2) (vec 0 1 3) 1
  let spike := frustum (vec 0 1 2) (vec 0 1 3) 1 0
  let disc := fun (x r : Surd) => Solid.cylinder (vec x 0 0) (vec x 0 1) r
  let (tube, low) := (Solid.cylinder (vec 0 0 1) (vec 0 0 5) 1, halfSpace (vec 1 0 1) 2)
  let oval := ellipticCylinder 2 1 0 1
  let root2 := Val.ofSurd (Surd.sqrtRat 2)
  let o : P3 := vec 0 0 0
  [⟨"a post as wide as its bar", [bar ∪ post, post ∪ bar], 16 + pi 1, 40 + pi 2, [("plane", 8), ("cylinder", 1)], 17, 10, true⟩,
   ⟨"a cone as wide as its bar", [bar ∪ spike, spike ∪ bar], 16 + pi (1 / 3), 40 + (root2 - 1) * Val.pi, [("plane", 7), ("cone", 1)], 16, 10, true⟩,
   ⟨"a ball's socket as wide as its bar", [bar \ ball (vec 0 1 2) 1], 16 - pi (2 / 3), 40 + pi 1, [("plane", 7), ("sphere", 1)], 16, 10, true⟩,
   ⟨"a post that touches one side of its bar", [wide ∪ post, post ∪ wide], 24 + pi 1, 52 + pi 2, [("plane", 7), ("cylinder", 1)], 15, 9, true⟩,
   ⟨"a post clear of the sides of its bar", [block (vec (-2) (-1) 0) (vec 2 3 2) ∪ post, post ∪ block (vec (-2) (-1) 0) (vec 2 3 2)],
     32 + pi 1, 64 + pi 2, [("plane", 7), ("cylinder", 1)], 14, 8, true⟩,
   ⟨"a cylinder cut to nothing at one point of its end", [tube ∩ low, low ∩ tube], pi 1, (root2 + 3) * Val.pi, [("cylinder", 1), ("plane", 2)], 2, 0, true⟩,
   ⟨"a disc with a hole that touches its rim", [disc 0 2 \ disc 1 1], pi 3, pi 12, [("cylinder", 2), ("plane", 2)], 8, 6, true⟩,
   ⟨"a disc with two holes that touch each other and its rim", [disc 0 2 \ (disc 1 1 ∪ disc (-1) 1), (disc 0 2 \ disc (-1) 1) \ disc 1 1],
     pi 2, pi 12, [("cylinder", 6), ("plane", 4)], 18, 12, true⟩,
   ⟨"a disc with two holes that touch each other", [disc 0 3 \ (disc 1 1 ∪ disc (-1) 1)], pi 7, pi 24, [("cylinder", 3), ("plane", 2)], 10, 6, true⟩,
   ⟨"an oval with a hole that touches its end with the same curvature", [oval \ disc (ratio 3 2) (ratio 1 2)], pi (7 / 4),
     (ellipticCylinder 2 1 0 1).report.toOption.bind (·.area) |>.elim 0 (· + pi (1 / 2)), [("elliptic cylinder", 1), ("cylinder", 1), ("plane", 2)], 4, 0, false⟩,
   ⟨"a ball without two caps that touch", [ball o 5 ∩ halfSpace (vec 0 0 1) 3 ∩ halfSpace (vec 1 0 0) 4, ball o 5 ∩ halfSpace (vec 0 1 0) 4 ∩ halfSpace (vec 0 0 1) 3],
     pi (434 / 3), pi 95, [("sphere", 1), ("plane", 2)], 2, 0, true⟩]

/-- Whether `s` is refused with the words `why`. -/
def refusedFor (s : Solid) (why : String) : Bool :=
  match s.report with
  | .ok _ => false
  | .error e => (e.why.splitOn why).length == 2

/-- A cylinder and the same one given as an elliptic cylinder: one on the other they are one solid, and where they overlap the
refusal names the cause. A corner at the centre of a torus whose tube touches itself there does too. And the places within an edge
that ends where it starts, and within one on one of a crossing's two roots. Two equal rings side by side cross in two curves that meet, and their union has a
face on each. -/
def rimChecks : List (String × Bool) :=
  let (bar, oval) := (Solid.cylinder (vec 0 0 0) (vec 0 0 1) 1, fun (lo hi : Surd) => ellipticCylinder 1 1 lo hi)
  let pi := fun (x : Rat) => Val.ofSurd (Surd.ofRat x) * Val.pi
  let o : P3 := vec 0 0 0
  let wedge := fun (m n : P3) => halfSpace m 0 ∩ halfSpace n 0 ∩ block (vec (-5) (-5) 0) (vec 5 5 (ratio 3 2))
  let holed := fun (r : Surd) => ellipticCylinder 2 1 0 1 \ Solid.cylinder (vec (2 - r) 0 0) (vec (2 - r) 0 1) r
  let alike := fun (s : Res Solid) => match s.bind (·.step "alike") with
    | .error e => (e.why.splitOn "touch and bend alike").length == 2
    | .ok _ => false
  let placed := fun (a b : Curve.At) => Brep.inside ⟨.circle o (vec 0 0 1) (vec 1 0 0) (vec 0 1 0) 1, some (a, b), [], none⟩
  let right := fun (s : Res Solid) (volume area : Rat) => (s.bind report).toOption.any fun r => r.exactness == .exact &&
    (r.volume - pi volume).isZero && r.area.any fun a => (a - pi area).isZero
  [("one on the other", right (.ok (bar ∪ oval 1 2)) 2 6), ("the other on the one", right (.ok (oval 1 2 ∪ bar)) 2 6),
   ("three in a stack", right (.ok (oval (-1) 0 ∪ (bar ∪ oval 1 2))) 3 8),
   ("overlapping", refusedFor (bar ∪ oval 0 2) "are one surface, written in two ways"),
   ("moved", right ((bar ∪ oval 1 2).moved (vec (ratio 1 3) 2 (-1))) 2 6),
   ("a horn torus's centre", refusedFor (ring o (vec 0 0 1) 2 2 \ (wedge (vec 1 0 0) (vec (ratio (-4) 5) (ratio (-3) 5) 0) ∪
       wedge (vec (ratio (-3) 5) (ratio 4 5) 0) (vec (ratio (-3) 5) (ratio 4 5) 0)))
     "a corner at the centre of a torus whose tube touches itself there"),
   ("the file of an ellipsoid without two caps that touch", ((prim [(.egg o (vec 10 0 0) (vec 0 5 0) (vec 0 0 5), false)] none ∩
       halfSpace (vec 0 0 1) 3 ∩ halfSpace (vec 1 0 0) 8).step "touching").toOption.isNone),
   ("the file of an oval with a hole that bends as its end does", alike (.ok (holed (ratio 1 2)))),
   ("the same, a quarter turn", alike ((holed (ratio 1 2)).placed o (vec 0 1 0) (vec (-1) 0 0) (vec 0 0 1))),
   ("the file of an oval with a smaller hole that touches its end", ((holed (ratio 1 4)).step "touching").toOption.isSome),
   ("within a closed edge", placed (.turn 1 0) (.turn 1 0) [.turn 0 (-1), .turn 1 0, .turn 0 1] == [.turn 0 1, .turn 0 (-1)]),
   ("within an arc", placed (.turn 1 0) (.turn (-1) 0) [.turn 0 (-1), .turn (-1) 0, .turn 0 1] == [.turn 0 1]),
   ("within a root's arc", placed (.on 1 0 true none) (.on 1 0 true none) [.on 0 1 false none, .on 0 1 true none] == [.on 0 1 true none]),
   ("two equal rings side by side", (counts (ring o (vec 0 0 1) 4 1 ∪ ring (vec 5 0 0) (vec 0 0 1) 4 1)).toOption.any (·.2.1 == 2))]

/-! ### STEP files over all kinds of surface and of curve -/

/-- A solid with a face on a surface of the kind `kind`. It reaches from the height 0 or below to the height 3/2 or above, on every
side of the `z` axis. -/
structure FileSolid where
  kind : String
  name : String
  solid : Res Solid

/-- Solids with a face on each kind of surface, in each form that is written in its own way. -/
def fileSolids : List FileSolid :=
  let o := vec 0 0 0
  let z := vec 0 0 1
  let within := fun (s : Surf) => prim [(s, false)] none ∩ block (vec (-4) (-4) (-2)) (vec 4 4 2)
  let drum := ellipticCylinder 3 2 0 2
  let rim := fun (p : P3) => (p.z - 2).isZero
  [⟨"plane", "block", .ok (block (vec (-2) (-3) (-2)) (vec 2 3 2))⟩,
   ⟨"sphere", "ball", .ok (ball o 2)⟩,
   ⟨"cylinder", "bar", .ok (Solid.cylinder (vec 0 0 (-2)) (vec 0 0 2) 1)⟩,
   ⟨"cone", "cone", .ok (frustum (vec 0 0 (-1)) (vec 0 0 2) 2 0)⟩,
   ⟨"cone", "frustum", .ok (frustum (vec 0 0 (-1)) (vec 0 0 2) 2 1)⟩,
   ⟨"torus", "ring", .ok (ring o z 4 2)⟩,
   ⟨"torus", "horn-torus", .ok (ring o z 2 2)⟩,
   ⟨"torus", "apple", .ok (ring o z 1 2)⟩,
   ⟨"torus", "lemon", .ok (ring o z (-1) 3)⟩,
   ⟨"quadric", "spheroid", .ok (quadric 9 0 (-2) (-3) 3)⟩,
   ⟨"quadric", "paraboloid", .ok (quadric 1 1 0 (-1) 2)⟩,
   ⟨"quadric", "one-sheet", .ok (quadric 1 0 1 (-2) 2)⟩,
   ⟨"quadric", "sheet", .ok (quadric (-1) 3 2 0 2)⟩,
   ⟨"quadric", "double-cone", .ok (quadric 0 0 1 (-2) 2)⟩,
   ⟨"elliptic cylinder", "oval-bar", .ok (ellipticCylinder 3 2 (-2) 2)⟩,
   ⟨"parabolic cylinder", "trough", .ok (within (.trough (vec 0 (-2) 0) (vec 1 0 0) (vec 0 1 0)))⟩,
   ⟨"cubic cylinder", "wall", do
     let wall ← cubicWall (vec (-3) (-1) 0) (vec (-1) 5 0) (vec 2 4 0) (vec 3 (-1) 0) z o
     return prim [wall] none ∩ block (vec (-3) (-1) (-2)) (vec 3 4 2)⟩,
   ⟨"oblique cone", "funnel", .ok (prim [(.horn (vec 0 0 (-1)) (vec 1 0 0) (vec 0 1 0) (vec (ratio 1 4) 0 1), false)] none ∩
     block (vec (-9) (-9) (-1)) (vec 9 9 2))⟩,
   ⟨"ellipsoid", "ellipsoid", .ok (prim [(.egg o (vec 3 0 0) (vec 0 2 0) (vec 0 0 (ratio 5 2)), false)] none)⟩,
   ⟨"parallel of an ellipse", "husk", .ok (prim [(.husk o (vec 2 0 0) (vec 0 2 0) (vec 0 0 1) false (1 / 2), false)] none)⟩,
   ⟨"parallel of an elliptic plate", "plate", .ok (prim [(.plate o (vec 3 0 0) (vec 0 2 0) (2 / 3), false)] none)⟩,
   ⟨"slope round an ellipse", "bevelled-drum", drum.bevelled rim (fun _ => false) (.two (ratio 1 2) (ratio 1 2))⟩,
   ⟨"round along an ellipse", "rounded-drum", drum.filleted rim (ratio 1 2)⟩,
   ⟨"turned conic", "turned-ellipse", .ok (prim [(.spun o z ⟨1, 0, 2, -6, 0, 5⟩, false)] none)⟩,
   ⟨"turned conic", "turned-circle-across-its-axis", .ok (prim [(.spun o z ⟨1, 0, 1, -2, 0, -3⟩, false)] none)⟩,
   ⟨"turned conic", "turned-parabola", .ok (prim [(.spun o z ⟨1, 0, 0, 1, 1, -2⟩, false), (.plane (vec 0 0 (-1)) 0, false)] none)⟩,
   ⟨"turned cubic", "dome", do
     let (dome, flip) ← turnedCubic (3, 0) (4, 1) (3, 2) (0, 2) o z (vec 0 0 1)
     return prim [(dome, flip), (.plane (vec 0 0 (-1)) 0, false)] none⟩,
   ⟨"saddle", "saddle", .ok (block (vec (-1) (-1) (-2)) (vec 1 1 2) ∩ prim [(.saddle (vec 0 0 (ratio 1 2)) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1), false)] none)⟩]

/-- Every kind of surface has a solid in `fileSolids`. A new constructor of `Surf` leaves this without a proof. -/
theorem fileSolids_complete (s : Surf) : s.kind ∈ fileSolids.map (·.kind) := by
  cases s <;> simp [fileSolids, Surf.kind]

/-- The ways to cut a solid of `fileSolids`: along the axis, across it, and both, with the axis inside, on the edge and outside of
what is left. -/
def fileCuts : List (String × (Solid → Res Solid)) :=
  let half := fun (x y : Surd) => halfSpace (vec x y 0) 0
  let quarter := half (-1) 0 ∩ half 0 (-1)
  let above := halfSpace (vec 0 0 (-1)) (-1)
  let slab := halfSpace (vec 0 0 1) 1 ∩ halfSpace (vec 0 0 (-1)) (ratio (-1) 2)
  [("whole", .ok), ("half", fun s => .ok (s ∩ half (-1) 0)), ("quarter", fun s => .ok (s ∩ quarter)),
   ("quarter-aslant", fun s => .ok (s ∩ (half (ratio (-3) 5) (ratio (-4) 5) ∩ half (ratio 4 5) (ratio (-3) 5)))),
   ("three-quarters", fun s => .ok (s \ quarter)), ("opposite-quarters", fun s => .ok (s ∩ (quarter ∪ (half 1 0 ∩ half 0 1)))),
   ("cap", fun s => .ok (s ∩ above)), ("quarter-cap", fun s => .ok (s ∩ (above ∩ quarter))),
   ("less-quarter-cap", fun s => .ok (s \ (above ∩ quarter))), ("slab", fun s => .ok (s ∩ slab)),
   ("quarter-slab", fun s => .ok (s ∩ (slab ∩ quarter))), ("less-window", fun s => .ok (s \ (slab ∩ quarter))),
   ("less-quarter-cap-turned", fun s => (s \ (above ∩ quarter)).placed (vec (ratio 1 3) (-2) 5) (vec (ratio 1 3) (ratio 2 3) (ratio 2 3))
     (vec (ratio (-2) 3) (ratio 2 3) (ratio (-1) 3)) (vec (ratio (-2) 3) (ratio (-1) 3) (ratio 2 3)))]

/-- The name of the constructor of a curve. -/
def curveKind : Curve → String
  | .line .. => "line" | .circle .. => "circle" | .ellipse .. => "ellipse" | .bow .. => "bow" | .cube .. => "cube"
  | .beside .. => "beside" | .crossed .. => "crossed" | .tubed .. => "tubed" | .traced .. => "traced"

/-- Solids with an edge of each kind of curve. -/
def fileCurves : List (String × String × Res Solid) :=
  let o := vec 0 0 0
  let bar := Solid.cylinder (vec 0 0 (-3)) (vec 0 0 3) 1
  let across := fun (r y : Surd) => Solid.cylinder (vec (-4) y 0) (vec 4 y 0) r
  let cone := frustum (vec 0 0 (-3)) (vec 0 0 3) 3 0
  let tyre := ring o (vec 0 0 1) 3 1
  [("line", "prism", .ok (block o (vec 1 2 3))),
   ("circle", "disc", .ok (Solid.cylinder o (vec 1 2 2) 2)),
   ("ellipse", "slanted-end", .ok (bar ∩ halfSpace (vec 1 1 2) 1)),
   ("bow", "cone-cut-steeply", .ok (cone ∩ halfSpace (vec 1 0 0) 1)),
   ("cube", "cubic-end", do
     let wall ← cubicWall (vec (-3) (-1) 0) (vec (-1) 5 0) (vec 2 4 0) (vec 3 (-1) 0) (vec 0 0 1) o
     return prim [wall] none ∩ block (vec (-3) (-1) (-2)) (vec 3 4 2)),
   ("beside", "bevelled-oval", (ellipticCylinder 3 2 0 2).bevelled (fun p => (p.z - 2).isZero) (fun _ => false) (.two (ratio 1 2) (ratio 1 2))),
   ("crossed", "crossed-bars", .ok (across 2 0 ∪ bar)), ("crossed", "crossed-bars-aside", .ok (across 2 (ratio 1 2) ∪ bar)),
   ("crossed", "bored-bar", .ok (across 2 (ratio 1 2) \ bar)), ("crossed", "bars-near-in-width", .ok (across (ratio 101 100) 0 ∪ bar)),
   ("crossed", "bored-ball", .ok (ball o 3 \ Solid.cylinder (vec 1 0 (-4)) (vec 1 0 4) 1)),
   ("crossed", "bored-cone", .ok (cone \ Solid.cylinder (vec 0 (-4) (-1)) (vec 0 4 (-1)) 1)),
   ("traced", "bored-cone-aside", .ok (cone \ Solid.cylinder (vec (ratio 1 2) (-4) (-1)) (vec (ratio 1 2) 4 (-1)) 1)),
   ("tubed", "ring-cut-aslant", .ok (tyre ∩ halfSpace (vec 1 0 2) 1)),
   ("tubed", "ring-and-a-post", .ok (tyre ∪ Solid.cylinder (vec 3 0 0) (vec 3 0 3) (ratio 1 2))),
   ("tubed", "ring-and-a-ball", .ok (tyre ∪ ball (vec 3 0 0) (ratio 3 2))),
   ("traced", "ring-with-a-bar", .ok (tyre ∪ Solid.cylinder (vec 3 (-3) (-1)) (vec 3 3 1) (ratio 1 2))),
   ("traced", "two-cones", .ok (cone ∪ frustum (vec (-4) 0 (-1)) (vec 4 0 0) 1 (ratio 1 2)))]

/-- Every kind of curve has a solid in `fileCurves`. A new constructor of `Curve` leaves this without a proof. -/
theorem fileCurves_complete (g : Curve) : curveKind g ∈ fileCurves.map (·.1) := by
  cases g <;> simp [fileCurves, curveKind]

/-- The cuts of `fileSolids` that the kernel refuses, or whose file it refuses: for two solids those named, and for the others all but
those named. -/
def filesRefused : List String :=
  let all := fileCuts.map (·.1)
  let named := fun (solid : String) (l : List String) => l.map (s!"kind-{solid}-{·}")
  let allBut := fun (solid : String) (l : List String) => named solid (all.filter (!l.contains ·))
  allBut "double-cone" ["whole", "cap", "quarter-cap", "slab", "quarter-slab"] ++ allBut "wall" ["whole", "cap", "slab"] ++
  allBut "husk" ["whole"] ++ allBut "plate" ["whole"] ++ allBut "bevelled-drum" ["whole", "cap", "slab"] ++
  allBut "rounded-drum" ["whole", "cap", "slab"] ++ allBut "turned-ellipse" ["cap"] ++
  allBut "turned-circle-across-its-axis" ["cap", "slab"] ++ allBut "turned-parabola" ["whole", "cap", "slab"] ++ allBut "dome" ["whole"] ++
  ["pinched-10-1"]

/-- Each solid of `fileSolids` in a mirror, with one of the cuts that are written: the first of those listed here. The axes that a
surface is given by are a left-handed frame there. -/
def fileMirrors : List (String × Res Solid) :=
  fileSolids.filterMap fun f => do
    let cut ← ["less-quarter-cap", "quarter-cap", "cap", "whole"].find? fun cut => !filesRefused.contains s!"kind-{f.name}-{cut}"
    let change ← fileCuts.lookup cut
    return (s!"mirror-{f.name}-{cut}",
      (f.solid.bind change).bind (·.placed (vec 0 0 0) (vec (-1) 0 0) (vec 0 1 0) (vec 0 0 1)))

/-- Troughs with holes in the parabolic wall, and a block with holes in its groove, as they are and in a mirror. -/
def fileHoles : List (String × Res Solid) :=
  let parabola := prim [(.trough (vec 0 (-1) 0) (vec 1 0 0) (vec 0 1 0), false)] none
  let trough := parabola ∩ block (vec (-3) (-3) 0) (vec 3 1 3)
  let mirror := fun (s : Solid) => s.placed (vec 0 0 0) (vec (-1) 0 0) (vec 0 1 0) (vec 0 0 1)
  let sides := trough \ block (vec (-5) (ratio (-1) 4) 1) (vec 5 (ratio 1 4) 2)
  let two := block (vec (ratio (-1) 2) (-5) (ratio 1 2)) (vec (ratio 1 2) 5 1) ∪
    block (vec (ratio (-1) 2) (-5) 2) (vec (ratio 1 2) 5 (ratio 5 2))
  let groove := (block (vec (-3) (-3) 0) (vec 3 2 3) \ parabola) \ two
  [("holes-trough-through-both-sides", .ok sides), ("holes-trough-through-both-sides-mirrored", mirror sides),
   ("holes-trough-round", .ok (trough \ Solid.cylinder (vec 0 (-5) (ratio 3 2)) (vec 0 5 (ratio 3 2)) (ratio 1 2))),
   ("holes-trough-two", .ok (trough \ two)), ("holes-groove", .ok groove), ("holes-groove-mirrored", mirror groove)]

/-- Solids with a face on a cone whose outline goes through the tip and that also has a hole. No other outline goes round the axis,
and a seam from the tip would cut the face in two. -/
def fileTips : List (String × Res Solid) :=
  let o := vec 0 0 0
  let pointed := fun (a : P3) (k : Surd) => prim [(.cone o a k, false)] none ∩ ball o 5
  let up := pointed (vec 0 0 1) 1
  let hole := (up ∩ halfSpace (vec 0 1 0) 0) \ ball (vec 0 (-2) 2) (ratio 1 2)
  [("tip-half-cone", .ok hole), ("tip-half-cone-with-two-holes", .ok (hole \ ball (vec (-2) (-1) 2) (ratio 1 2))),
   ("tip-two-cones", .ok ((pointed (vec 0 0 1) 4 ∩ pointed (vec 1 0 0) 4) \ ball (vec 3 0 (ratio 3 2)) (ratio 1 2))),
   ("tip-cone-in-cone", .ok ((up \ pointed (vec 0 (-1) 1) (ratio 1 50)) \ ball (vec 0 2 2) (ratio 1 2)))]

/-- Separate pieces of one ring in one file, whose volumes the kernel does not know, as bodies and as hollows. -/
def torusPieces : List (String × Bool) :=
  let ring := ring (vec 0 0 0) (vec 0 0 1) 3 1
  let piece := fun (x : Surd) => ring ∩ Solid.cylinder (vec x 0 (-5)) (vec x 0 5) (ratio 1 2)
  let (two, big) := (piece 3 ∪ piece (-3), b (-9) (-9) (-9) 9 9 9)
  -- How many bodies without and with hollows its file has, and how many hollows, where the file is checked.
  let bodies := fun (s : Solid) => match (Brep.make s).bind fun b => Step.fileChecked "pieces" [b] with
    | .ok (t, v) => if v.left.isEmpty then
        ["=MANIFOLD_SOLID_BREP(", "=BREP_WITH_VOIDS(", "=ORIENTED_CLOSED_SHELL("].map fun w => (t.splitOn w).length - 1 else []
    | .error _ => []
  [("two pieces of a ring are two bodies", bodies two = [2, 0, 0]),
   ("a block with a hollow that is a piece of a ring", bodies (big \ piece 3) = [0, 1, 1]),
   ("a block with two such hollows", bodies (big \ two) = [0, 1, 2]),
   ("the two pieces in the hollow of a box", bodies ((big \ b (-8) (-8) (-8) 8 8 8) ∪ two) = [2, 1, 1]),
   ("a small block with such a hollow, beside another block", bodies ((b 1 (-2) (-2) 5 2 2 \ piece 3) ∪ b 9 0 0 13 4 4) = [1, 1, 1])]

/-- Faces of a torus in several parts. Where one part has a hole, or they are bands round the tube, the file is refused, since a
reader would not tell the parts apart. -/
def torusPartChecks : List (String × Bool) :=
  let ring := ring (vec 0 0 0) (vec 0 0 1) 3 1
  let bar := fun (low r : Surd) => Solid.cylinder (vec 3 0 low) (vec 3 0 5) r
  let drill := fun (low : Surd) => bar low (ratio 1 2) \ bar (low - 1) (ratio 1 4)
  let refused := fun (s : Solid) => match s.step "torus" with
    | .error why => (why.why.splitOn "which loops bound one part of a torus").length > 1
    | .ok _ => false
  let written := fun (s : Solid) => (s.step "torus").toOption.isSome
  [("a ring less an annular drill", refused (ring \ drill (-5))), ("one halfway into it", refused (ring \ drill 0)),
   ("a ring cut in two by a bar thicker than its tube", refused (ring \ Solid.cylinder (vec (-9) 0 0) (vec 9 0 0) (ratio 5 4))),
   ("two bands of a ring", refused (ring ∩ (bar (-5) (ratio 5 4) ∪ Solid.cylinder (vec (-3) 0 (-5)) (vec (-3) 0 5) (ratio 5 4)))),
   ("a ring cut open by a bar thicker than its tube", written (ring \ Solid.cylinder (vec 0 0 0) (vec 9 0 0) (ratio 5 4))),
   ("a ring less a bar", written (ring \ bar (-5) (ratio 1 2))),
   ("a ring in common with a bar", written (ring ∩ bar (-5) (ratio 1 2))),
   ("each end of that bar is a face of its own", ((ring ∩ bar (-5) (ratio 1 2)).step "torus").toOption.any fun t =>
     (t.splitOn "=ADVANCED_FACE(").length = 4),
   ("a patch of a ring with a hole in it", written (ring ∩ drill 0))] ++ torusPieces

/-- The volume of a recipe by counting, for one that the kernel does not measure and that is within 9 of the origin along each axis:
how many of 13859 points spread evenly over a box around it lie in it. The second number is how far that may be off, for which we take
a hundredth of the box. The points are in no rows along the axes, where a flat face could pass between two rows. The box is found from
a grid. The boundary has no part in this, so it tells a face that is written with its other side. -/
def counted (s : Solid) : Float × Float := Id.run do
  let holds := fun (x y z : Rat) => s.holds (vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z))
  let rows : List Rat := (List.range 36).map fun (i : Nat) => mkRat (2 * i + 1) 4 - 9
  let all := rows.flatMap fun x => rows.flatMap fun y => (rows.filter (holds x y)).map ((x, y, ·))
  let span := fun (of : Rat × Rat × Rat → Rat) => match all.map of with
    | [] => (0, 0)
    | x :: l => (l.foldl min x - 1, l.foldl max x + 1)
  let ((x, x'), (y, y'), (z, z')) := (span (·.1), span (·.2.1), span (·.2.2))
  let n : Nat := 13859
  let share := fun (i : Nat) => mkRat (2 * (i % n) + 1) (2 * n)
  let within := (List.range n).countP fun (i : Nat) =>
    holds (x + (x' - x) * share i) (y + (y' - y) * share (i * 9300)) (z + (z' - z) * share (i * 7618))
  let size := Surd.float (Surd.ofRat ((x' - x) * (y' - y) * (z' - z)))
  return (size * within.toFloat / n.toFloat, size / 100)

/-- A solid's STEP file by its name, and what a reader of the file must find: the volume, the area and the number of faces, or `-` for
what the kernel does not measure. A volume that is counted instead (`counted`) is followed by how far it may be off. The file is not there where the kernel refuses it, for the reason given. -/
def fileRow (name : String) (s : Res Solid) (kind : Brep → Bool) : Except String (String × String) := do
  let told := fun {α : Type} (x : Res α) => x.mapError toString
  let s ← told s
  let b ← told (Brep.make s)
  if !kind b then throw "no face or edge of its kind"
  let text ← told (s.step name)
  let digits := fun (v : Val) => let x := v.enclose; toString (Surd.float (Surd.ofRat ((x.lo + x.hi) / 2)))
  let found := match s.report with
    | .ok r =>
      -- The file has the flat sides of a plate's parallel as faces of their own.
      let sides := 2 * (r.faces.lookup "parallel of an elliptic plate").getD 0
      [digits r.volume, (r.area.map digits).getD "-", toString ((r.faces.map (·.2)).sum + sides)]
    | .error _ => let (volume, error) := counted s; [s!"{volume}±{error}", "-", "-"]
  return (text, "\t".intercalate (name :: found))

/-! ### STEP files of another solid -/

/-- `lineChanged kind i change text` is the entities `text` with the `i`th line of the type `kind` changed. -/
def lineChanged (kind : String) (i : Nat) (change : String → String) (text : String) : String :=
  let lines := text.splitOn "\n"
  let at_ := (lines.zipIdx.filter fun (l, _) => (l.splitOn "=")[1]?.any (·.startsWith (kind ++ "("))).map (·.2)
  "\n".intercalate (lines.zipIdx.map fun (l, k) => if at_[i]? == some k then change l else l)

/-- The last list of numbers of a line, turned round. -/
def lastListReversed (l : String) : String :=
  let parts := l.splitOn "("
  let last := (parts.getLast?.getD "").splitOn ")"
  "(".intercalate (parts.dropLast ++ [")".intercalate (",".intercalate ((last.headD "").splitOn ",").reverse :: last.drop 1)])

/-- Changes to the entities that a STEP file of a solid of `fileCurves` has. Each makes it a file of another solid, or of none, which
`Step.fileChecked` refuses as `contradicted`. -/
def fileChanges : List (String × String × (String → String)) :=
  let refs := fun (l : String) => ((l.splitOn "#").drop 2).map fun r => "#" ++ (r.takeWhile (·.isDigit)).toString
  let first := fun (l : String) => l.replace ("," ++ (refs l)[2]?.getD "") ("," ++ (refs l)[0]?.getD "")
  let onePoint := fun (l : String) => (refs l).foldl (fun l r => (l.replace (r ++ ",") ((refs l).headD "" ++ ",")).replace (r ++ ")") ((refs l).headD "" ++ ")")) l
  [("an edge with the curve of another", "crossed-bars", fun t =>
      let curves := (t.splitOn "\n").filter fun l => (l.splitOn "B_SPLINE_CURVE").length > 1
      let number := fun (i : Nat) => ((curves[i]?.getD "").splitOn "=").headD ""
      t.replace ("," ++ number 1 ++ ",.T.);") ("," ++ number 0 ++ ",.T.);")),
   ("a vertex for the curve of an edge", "prism", lineChanged "EDGE_CURVE" 0 first),
   ("a spline with all its points in one", "crossed-bars", lineChanged "B_SPLINE_CURVE_WITH_KNOTS" 0 onePoint),
   ("knots that go back", "crossed-bars", lineChanged "B_SPLINE_CURVE_WITH_KNOTS" 0 lastListReversed),
   ("a radius that is a millionth larger", "crossed-bars", lineChanged "CYLINDRICAL_SURFACE" 0 fun l => l.replace ",2.0000" ",2.000001"),
   ("a torus of another radius", "ring-cut-aslant", lineChanged "TOROIDAL_SURFACE" 0 fun l => l.replace ",3.0000" ",3.000001"),
   ("a face with the plane of another", "prism", fun t =>
      let planes := (t.splitOn "\n").filter fun l => (l.splitOn "=PLANE(").length > 1
      lineChanged "PLANE" 1 (fun l => (l.splitOn "=").headD "" ++ "=" ++ (((planes.headD "").splitOn "=")[1]?.getD "")) t),
   ("a face turned round", "prism", lineChanged "ADVANCED_FACE" 0 fun l => l.replace ".T.)" ".F.)"),
   ("a direction longer than one", "prism", lineChanged "DIRECTION" 0 fun l => l.replace "1.0000" "1.0010"),
   ("an edge along which a loop runs the wrong way", "prism", lineChanged "ORIENTED_EDGE" 0 fun l =>
      if (l.splitOn ".T.").length > 1 then l.replace ".T." ".F." else l.replace ".F." ".T."),
   ("a blank before a name", "prism", lineChanged "ADVANCED_FACE" 0 fun l => l.replace "=" "= "),
   ("a name that is no entity's", "ring-cut-aslant", lineChanged "TOROIDAL_SURFACE" 0 fun l => l.replace "TOROIDAL_SURFACE" "TOROIDAL"),
   ("a file in metres", "prism", fun t => t.replace "SI_UNIT(.MILLI.," "SI_UNIT($,"),
   ("a file with a better accuracy than it has", "prism", fun t => t.replace "MEASURE(1.E-7)" "MEASURE(1.E-8)"),
   ("no text", "prism", fun _ => "")]

/-- What is wrong with how the files of `fileChanges` are refused, and with what a right file says of its check: a file whose check
leaves nothing open says to what accuracy it was checked, and one that is not decided is written and says what is open. -/
def fileChangeFaults : List String :=
  let brep := fun (name : String) => ((fileCurves.find? (·.2.1 == name)).elim (throw "no such solid") (·.2.2)).bind Brep.make
  let says := fun (name about : String) (b : Res Brep) => match b.bind fun b => Step.file name [b] with
    | .ok text => if (text.splitOn s!"FILE_DESCRIPTION(('{about}").length = 2 then [] else [s!"{name}: its file does not say: {about}"]
    | .error e => [s!"{name}: refused: {e.why}"]
  fileChanges.flatMap (fun (why, name, change) => match brep name with
    | .error e => [s!"{why}: {e.why}"]
    | .ok b => match Step.fileChecked name [b] change change with
      | .ok _ => [s!"{why}: the file is written"]
      | .error e => if e.kind == .contradicted && e.operation == some "step" then [] else [s!"{why}: {e.why}"]) ++
  says "crossed-bars" "compared with its boundary within 1.E-7'" (brep "crossed-bars") ++
  says "a lemon" "not checked: whether an edge is on its torus" (((fileSolids.find? (·.name == "lemon")).elim (throw "no such solid") (·.solid)).bind Brep.make)

/-- The numbers of the entities that a line of a STEP file refers to, each after its `#`. -/
def entityRefs (l : String) : List String := ((l.splitOn "#").drop 2).map fun r => "#" ++ (r.takeWhile (·.isDigit)).toString

/-- The lines of the type `kind` that refer to at least `few` entities. -/
def entityLines (kind : String) (few : Nat) (t : String) : List String :=
  (t.splitOn "\n").filter fun l => (l.splitOn ("=" ++ kind ++ "(")).length > 1 && (entityRefs l).length ≥ few

/-- The line of the entity that the line `l` refers to at the place `i`. -/
def entityAt (t l : String) (i : Nat) : String :=
  ((entityRefs l)[i]?.bind fun r => (t.splitOn "\n").find? (·.startsWith (r ++ "="))).getD ""

/-- What a line says of its entity, after its number. -/
def entityBody (l : String) : String := "=".intercalate ((l.splitOn "=").drop 1)

/-- The entities of these pairs of lines each become the other one, with the number that it had. -/
def bodiesTraded (l : List (String × String)) (t : String) : String :=
  let l := l ++ l.map fun (a, b) => (b, a)
  "\n".intercalate <| (t.splitOn "\n").map fun a => match l.find? (·.1 == a) with
    | some (_, b) => (a.splitOn "=").headD "" ++ "=" ++ entityBody b
    | none => a

/-- The first two faces that have several loops and lie on surfaces written alike trade the edges of the loops at `i` in the one and
`k` in the other, of which there are as many. -/
def loopsTraded (i k : Nat) (t : String) : String :=
  let surface := fun (l : String) => entityBody (entityAt t l ((entityRefs l).length - 1))
  let faces := entityLines "ADVANCED_FACE" 3 t
  match faces.findSome? fun l => (faces.find? fun m => m != l && surface m == surface l).map (l, ·) with
  | none => t
  | some (l, m) =>
    let edges := fun (l : String) (i : Nat) => let loop := entityAt t (entityAt t l i) 0; (List.range (entityRefs loop).length).map (entityAt t loop)
    bodiesTraded ((edges l i).zip (edges m k)) t

/-- The first two bodies with a hollow trade their hollows. -/
def hollowsTraded (t : String) : String :=
  match entityLines "BREP_WITH_VOIDS" 2 t with
  | l :: m :: _ => bodiesTraded [(entityAt t (entityAt t l 1) 0, entityAt t (entityAt t m 1) 0)] t
  | _ => t

/-- The first body with a hollow has it for its outside, and its outside for the hollow. -/
def hollowOutside (t : String) : String :=
  match entityLines "BREP_WITH_VOIDS" 2 t with
  | l :: _ => bodiesTraded [(entityAt t l 0, entityAt t (entityAt t l 1) 0)] t
  | _ => t

/-- Changes to what belongs together in the STEP file of a solid, with each edge and surface left as it is: which loops are of one
face, and which shells of one body. `Step.fileChecked` writes the file of the solid as checked, and refuses the changed one for the
reason that comes with it. -/
def nestChanges : List (String × Solid × (String → String) × String) :=
  let square := fun (x : Int) => b (x + 1) 1 (-2) (x + 3) 3 3
  let round := fun (x : Int) => cylinder (at_ (x + 2) 2 1) (at_ (x + 2) 2 3) 1
  let towers := fun (hole : Int → Solid) => (b 0 0 (-1) 12 4 0 ∪ b 0 0 0 4 4 2 ∪ b 8 0 0 12 4 2) \ (hole 0 ∪ hole 8)
  let box := fun (x : Int) => b x 0 0 (x + 4) 4 4 \ b (x + 1) 1 1 (x + 2) 2 2
  let shaft := cylinder (vec 0 0 0) (vec 0 0 9) 3 \ (cylinder (vec 0 0 4) (vec 0 0 5) 4 \ cylinder (vec 0 0 3) (vec 0 0 6) 2)
  let belts := ring (vec 0 0 0) (vec 0 0 1) 6 2 ∩ b (-9) (-9) (-1) 9 9 1
  [("a hole in the face of another tower", towers round, loopsTraded 1 1, "a plane with a hole of another"),
   ("two outlines as one face, and two holes as another", towers square, loopsTraded 1 0, "a plane with a hole of another"),
   ("one end of a part of a shaft for that of another part", shaft, loopsTraded 1 0, "a cylinder with a hole of another"),
   ("one rim of a ring's inside for that of its outside", belts, loopsTraded 1 0, "a torus with a hole of another"),
   ("a hollow in another box", box 0 ∪ box 9, hollowsTraded, "a hollow outside its body"),
   ("a hollow for its body, and the body for the hollow", box 0, hollowOutside, "a hollow outside its body")]

/-- What is wrong with how the files of `nestChanges` are written and refused. -/
def nestFaults : List String :=
  nestChanges.flatMap fun (why, s, change, reason) => match Brep.make s with
    | .error e => [s!"{why}: {e.why}"]
    | .ok b =>
      (match Step.fileChecked "nest" [b] with
        | .ok (_, v) => if v.left.isEmpty then [] else [s!"{why}: the right file is not checked: {v.left}"]
        | .error e => [s!"{why}: the right file is refused: {e.why}"]) ++
      match Step.fileChecked "nest" [b] change with
      | .ok (_, v) => [s!"{why}: the file is written, {v.left}"]
      | .error e => if e.kind == .contradicted && (e.why.splitOn reason).length > 1 then [] else [s!"{why}: {e.why}"]

/-- A number to 20 decimals, as it stands in a STEP file. -/
def decimal (x : Rat) : String :=
  let n := (x.abs * (10 ^ 20 : Nat)).floor.toNat
  let digits := toString (n % 10 ^ 20)
  (if x < 0 then "-" else "") ++ toString (n / 10 ^ 20) ++ "." ++ "".pushn '0' (20 - digits.length) ++ digits

/-- The points of the entities that the line `l` refers to, and the file with others in their places. -/
def polesOf (t l : String) : List (V3 Rat) :=
  match Reread.Text.read Step.first t with
  | .ok read => (entityRefs l).filterMap fun r => read.point (r.drop 1).toNat!
  | .error _ => []
def withPoles (t l : String) (new : List (V3 Rat)) : String :=
  ((entityRefs l).zip new).foldl (init := t) fun t (r, p) => "\n".intercalate <| (t.splitOn "\n").map fun a =>
    if a.startsWith (r ++ "=") then s!"{r}=CARTESIAN_POINT('',({decimal p.x},{decimal p.y},{decimal p.z}));" else a

/-- The point at `t` on the way from `p` to `q`. -/
def onWay (p q : V3 Rat) (t : Rat) : V3 Rat := ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y), p.z + t * (q.z - p.z)⟩

/-- The file `t` where a straight edge goes on, back by a thirty-second of its length and on again, within one piece of a spline. It turns
at a quarter and at a half of the piece, which are places where it is halved. The entities of its line become the points that the spline
needs, so it is one whose line has them for itself. -/
def edgeBackAndForth (t : String) : String :=
  let lines := t.splitOn "\n"
  let used := fun (r : String) => ((lines.map fun l => ((entityRefs l).filter (· == r)).length).sum)
  let number := fun (r : String) => (r.drop 1).toNat!
  let changed := (entityLines "EDGE_CURVE" 3 t).findSome? fun k => do
    let [a, b, c] := entityRefs k | none
    let line ← lines.find? (·.startsWith (c ++ "=LINE("))
    let [o, v] := entityRefs line | none
    let e ← (entityRefs (entityAt t line 1)).head?
    let [p] := polesOf t (entityAt t k 0) | none
    let [q] := polesOf t (entityAt t k 1) | none
    let r ← (entityRefs (entityAt t k 1)).head?
    guard (a != b && number r < number c && used v = 1 && used e = 1 && (used o = 1 || polesOf t line == [p]))
    let point := fun (r : String) (p : V3 Rat) => (r, s!"{r}=CARTESIAN_POINT('',({decimal p.x},{decimal p.y},{decimal p.z}));")
    return [(c, s!"{c}=B_SPLINE_CURVE_WITH_KNOTS('',3,({o},{e},{v},{r}),.UNSPECIFIED.,.F.,.F.,(4,4),(0.,1.),.UNSPECIFIED.);"),
      point o p, point e (onWay p q (1 / 2)), point v (onWay p q (-1 / 2))]
  match changed with
  | some l => "\n".intercalate (lines.map fun a => ((l.find? fun (r, _) => a.startsWith (r ++ "=")).map (·.2)).getD a)
  | none => t

/-- Changes to the STEP file of a solid that leave each curve and surface where it is, but not as much of it as there should be. A
file changed so may not be said to be checked. -/
def shortChanges : List (String × Res Solid × (String → String)) :=
  let of := fun (name : String) => (fileSolids.find? (·.name == name)).elim (throw "no such solid") (·.solid)
  let on := fun (kind : String) (few : Nat) (f : String → String → String) (t : String) => (entityLines kind few t).head?.elim t (f t)
  [("a parabola that a wall is drawn from, but for its ends", of "trough", on "SURFACE_OF_LINEAR_EXTRUSION" 2 fun t l =>
      let l := entityAt t l 0
      match polesOf t l with
      | [p, q, r] =>
        let on := fun (x y : Rat) => onWay (onWay p q x) (onWay q r x) y
        withPoles t l [on (3 / 10) (3 / 10), on (3 / 10) (7 / 10), on (7 / 10) (7 / 10)]
      | _ => t),
   ("half of a hyperbola that a sheet is turned from", of "sheet", on "SURFACE_OF_REVOLUTION" 2 fun t l =>
      let l := entityAt t l 0
      let weight := ((l.splitOn "RATIONAL_B_SPLINE_CURVE((1.,")[1]?.getD "").splitOn "," |>.headD ""
      match polesOf t l, Reread.Text.read 1 s!"#1=DIRECTION('',({weight},0.,0.));" with
      | [p, q, r], .ok read => match read.get 1 with
        | some [(_, [_, .list (.real w :: _)])] =>
          let middle := onWay (onWay p q (w / (1 + w))) (onWay q r (1 / (1 + w))) (1 / 2)
          (withPoles t l [p, onWay p q (w / (1 + w)), middle]).replace s!"(1.,{weight},1.)" s!"(1.,{decimal ((1 + w) / 2)},{decimal ((1 + w) / 2)})"
        | _ => t
      | _, _ => t),
   ("the half of an oblique cone next to its apex", of "funnel", on "(BOUNDED_SURFACE()B_SPLINE_SURFACE" 2 fun t l =>
      match polesOf t l with
      | p :: l' => withPoles t l (p :: l'.map fun q => onWay p q (1 / 2))
      | _ => t),
   ("the middle of a saddle", of "saddle", on "B_SPLINE_SURFACE_WITH_KNOTS" 4 fun t l =>
      match polesOf t l with
      | [p, q, r, s] => let on := fun (x y : Rat) => onWay (onWay p q y) (onWay r s y) x
        withPoles t l [on (2 / 5) (2 / 5), on (2 / 5) (3 / 5), on (3 / 5) (2 / 5), on (3 / 5) (3 / 5)]
      | _ => t),
   ("a spheroid half round and back", of "spheroid", on "(BOUNDED_SURFACE()B_SPLINE_SURFACE" 2 fun t l =>
      let rows := (((l.splitOn "((")[1]?.getD "").splitOn ")),").headD ""
      let new := match rows.splitOn "),(" with
        | [a, b, c, d, e, _, _, _, _] => "),(".intercalate [a, b, c, d, e, d, c, b, a]
        | _ => rows
      t.replace l (l.replace rows new)),
   ("a spheroid with a seam from a pole to itself", of "spheroid", on "EDGE_CURVE" 3 fun t l =>
      t.replace l (l.replace ((entityRefs l)[1]?.getD "" ++ ",") ((entityRefs l).headD "" ++ ","))),
   ("a ring with one seam in the place of both", .ok (ring (vec 0 0 0) (vec 0 0 1) 3 1), fun t =>
      match entityLines "EDGE_CURVE" 3 t with
      | [k, l] => t.replace l (l.replace ((entityRefs l)[2]?.getD "") ((entityRefs k)[2]?.getD ""))
      | _ => t),
   ("a straight edge that goes on, back and on again", .ok (prim [(.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
      (.plane (vec 0 0 (-1)) 0, false), (.plane (vec 6 4 3) 12, false)] none), edgeBackAndForth),
   ("an edge that goes round its closed curve once more", ((fileCurves.find? (·.2.1 == "ring-cut-aslant")).elim (throw "no such solid") (·.2.2)), fun t =>
      match entityLines "B_SPLINE_CURVE_WITH_KNOTS" 9 t with
      | k :: l :: _ =>
        let (a, b) := (entityRefs k, entityRefs l)
        let degree := (((l.splitOn "'',")[1]?.getD "").splitOn ",").headD "" |>.toNat!
        let all := b ++ a.drop 1 ++ b.drop 1
        let pieces := (all.length - 1) / degree
        let times := (List.range (pieces + 1)).map fun i => toString (if i = 0 || i = pieces then degree + 1 else degree)
        let knots := (List.range (pieces + 1)).map fun i => s!"{i}."
        t.replace l s!"{(l.splitOn "=").headD ""}=B_SPLINE_CURVE_WITH_KNOTS('',{degree},({",".intercalate all}),.UNSPECIFIED.,.F.,.F.,({",".intercalate times}),({",".intercalate knots}),.UNSPECIFIED.);"
      | _ => t)]

/-- A quarter of the accuracy that `courseFaults` asks for. -/
def hair : Rat := mkRat 1 (4 * 10 ^ 7)

/-- From the point `p`, `n` times: a piece just wider than what `Extent.fine` takes for small, two small ones that lead back by as much as may be,
and the same with the axes exchanged. The whole leads back, 15 quarters of the accuracy each time. -/
def sawtooth : Nat → Rat × Rat → List (List (Rat × Rat))
  | 0, _ => []
  | n + 1, p =>
    let step := fun ((x, y) : Rat × Rat) (a b : Rat) => (x + a * hair, y + b * hair)
    let q := [(25, 8), (-12, -12), (-12, -12), (8, 25), (-12, -12), (-12, -12)].foldl (fun l (a, b) => step (l.headD p) a b :: l) [p] |>.reverse
    (q.zip (q.drop 1)).map (fun (a, b) => [a, b]) ++ sawtooth n (q.getLastD p)

/-- Curves in a plane by the control points of their pieces, and whether they run once between their ends, as an edge does. The last
closes on itself and goes round twice, by its start in the middle. -/
def courses : List (String × List (List (Rat × Rat)) × Bool) := [
  ("straight on, in two pieces", [[(0, 0), (1, 0)], [(1, 0), (3, 0)]], true),
  ("round a corner", [[(0, 0), (2, 0)], [(2, 0), (3, 1)]], true),
  ("out in one piece and back in the next", [[(0, 0), (2, 0)], [(2, 0), (1, 0)]], false),
  ("out and back in one piece", [[(0, 0), (1, 0), (0, 0)]], false),
  ("out, back and out again in the middle one of three pieces", [[(-2, 0), (0, 0)], [(0, 0), (3, 0), (-2, 0), (1, 0)], [(1, 0), (3, 0)]], false),
  ("twice round a square, and to its end ever more slowly", [[(0, 0), (1, 0)], [(1, 0), (1, 1)], [(1, 1), (0, 1)], [(0, 1), (0, 0)],
    [(0, 0), (1, 0)], [(1, 0), (1, 1)], [(1, 1), (0, 1)], [(0, 1), (0, 0), (0, 0)]], false),
  ("on, back a little and on again in one piece", [[(0, 0), (1 / 2, 0), (-1 / 2, 0), (1, 0)]], false),
  ("on, back and on again, turning in hairpins of a quarter of the accuracy", [[(0, 0), (7, 0)], [(7, 0), (8, 0), (8, hair), (7, hair)],
    [(7, hair), (3, hair)], [(3, hair), (2, hair), (2, 2 * hair), (3, 2 * hair)], [(3, 2 * hair), (10, 0)]], false),
  ("the same with shorter turns", [[(0, 0), (8, 0)], [(8, 0), (8 + hair, 0), (8 + hair, hair), (8, hair)], [(8, hair), (2, hair)],
    [(2, hair), (2 - hair, hair), (2 - hair, 2 * hair), (2, 2 * hair)], [(2, 2 * hair), (10, 0)]], false),
  ("on, back and on again, while it drifts to the side", [[(0, 0), (8, hair)], [(8, hair), (2, 2 * hair)], [(2, 2 * hair), (10, 3 * hair)]], false),
  ("the same with turns in two pieces", [[(0, 0), (7, 0)], [(7, 0), (8, hair / 2)], [(8, hair / 2), (7, hair)], [(7, hair), (3, hair)],
    [(3, hair), (2, hair / 2)], [(2, hair / 2), (3, 0)], [(3, 0), (10, 0)]], false),
  ("on, back in 700 pieces shorter than the accuracy, and on again", [[(0, 0), (1, 0)]] ++
    ((List.range 700).map fun (i : Nat) => [(1 - 2 * hair * i, 0), (1 - 2 * hair * (i + 1 : Nat), 0)]) ++ [[(1 - 1400 * hair, 0), (10, 0)]], false),
  ("on and back in pieces some accuracies long, with turns as wide as two curves can be apart", [[(0, 0), (1, 0)], [(1, 0), (1 + 14 * hair, 14 * hair)],
    [(1 + 14 * hair, 14 * hair), (1, 14 * hair)], [(1, 14 * hair), (1 / 2, 14 * hair)]], false),
  ("on in long steps and further back in short ones", [[(0, 0), (1, 1)]] ++ sawtooth 40 (1, 1), false),
  ("once round in one piece", [[(0, 0), (3, 0), (0, 3), (0, 0)]], true),
  ("twice round in one piece", [[(45, 0), (-75, 180), (-387, -432), (765, 0), (-387, 432), (-75, -180), (45, 0)]], false)]

/-- The curves of `courses` that are taken for the other kind. -/
def courseFaults : List String :=
  courses.filterMap fun (name, l, once) =>
    let l := l.map fun p => Patch.curve (p.map fun (x, y) => .of ⟨.ofRat x, .ofRat y, .ofRat 0⟩)
    let d := mkRat 1 (10 ^ 7)
    if (Extent.ahead d l && Extent.once d l) == once then none else some s!"a curve that goes {name}"

/-- The rim of a cap of a ball as a spline in place of its circle: `left` says which way round it goes, and `hidden` whether it starts with
less than half the accuracy the other way and back. Gives whether the file, changed so, is said to be checked. The points are new entities
before the circle, so that all later numbers move, in the list of what the entities stand for too. -/
def rimChecked (left hidden : Bool) : Option Bool := do
  let cap := ball (at_ 0 0 0) 2 ∩ halfSpace (at_ 0 0 (-1)) (-1)
  let (t, book) ← ((Brep.make cap).bind fun b => Step.entities "cap" (Step.body b)).toOption
  let rim ← (entityLines "EDGE_CURVE" 3 t).head?
  let [p] := polesOf t (entityAt t rim 0) | none
  let circle ← (entityRefs rim)[2]?
  let at_ := (circle.drop 1).toNat!
  -- The rim is about the axis `z`. The parts of a quarter end where the tangent of half the angle is a multiple of a sixteenth.
  let spot := fun (q k : Nat) => (List.range q).foldl (fun ((x, y) : Rat × Rat) _ => (-y, x))
    (let u := mkRat k 16; ((1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)))
  let sense : Rat := if left then 1 else -1
  let put := fun ((c, s) : Rat × Rat) => (⟨c * p.x - sense * s * p.y, c * p.y + sense * s * p.x, p.z⟩ : V3 Rat)
  let arcs := (List.range 4).flatMap fun q => (List.range 16).flatMap fun k =>
    let ((c, s), (c', s')) := (spot q k, spot q (k + 1))
    -- `m` is `4/3` of the tangent of a quarter of the arc's angle, of which `u` is the tangent of half.
    let u := mkRat 1 16 / (1 + mkRat (k * (k + 1)) 256)
    let m := 4 / 3 * (u / 2 - u * u * u / 8 + u * u * u * u * u / 16)
    [put (c - m * s, s + m * c), put (c' + m * s', s' - m * c'), put (c', s')]
  let back := put (1, -mkRat 1 (4 * 10 ^ 7))
  let points := p :: ((if hidden then [back, back, p] else []) ++ arcs)
  let (n, pieces) := (points.length, (points.length - 1) / 3)
  let number := fun (m : Nat) => if m ≥ at_ then m + n else m
  let moved := fun (l : String) => "#".intercalate (match l.splitOn "#" with
    | [] => []
    | a :: l => a :: l.map fun s =>
      let digits := String.ofList (s.toList.takeWhile Char.isDigit)
      toString (number digits.toNat!) ++ (s.drop digits.length).toString)
  let row := fun (f : Nat → String) => ",".intercalate ((List.range (pieces + 1)).map f)
  let spline := points.zipIdx.map (fun (q, i) => s!"#{at_ + i}=CARTESIAN_POINT('',({decimal q.x},{decimal q.y},{decimal q.z}));") ++
    [s!"#{at_ + n}=B_SPLINE_CURVE_WITH_KNOTS('',3,({",".intercalate ((List.range n).map fun i => s!"#{at_ + i}")}),.UNSPECIFIED.,.F.,.F.,(" ++
      row (fun i => if i = 0 || i = pieces then "4" else "3") ++ "),(" ++ row (fun i => s!"{i}.") ++ "),.UNSPECIFIED.);"]
  let text := "\n".intercalate ((t.splitOn "\n").flatMap fun l => if l.startsWith (circle ++ "=") then spline else [moved l])
  let book : Reread.Ledger := { edges := book.edges.map fun (m, e) => (number m, e), faces := book.faces.map fun (m, f) => (number m, f),
                                solids := book.solids.map (·.map number) }
  return (Reread.check Step.first text book).toOption.any (·.left.isEmpty)

/-- What is wrong with how a rim is checked that goes round one way or the other (`rimChecked`): one way is right, also where it starts with a
little of the other way. -/
def rimFaults : List String :=
  let all := [true, false].map fun left => (rimChecked left false, rimChecked left true)
  let (yes, no) := ((some true, some true), (some false, some false))
  if all == [yes, no] || all == [no, yes] then []
  else [s!"the rim of a cap as a spline, one way and the other, and each with a little of the other way before it: checked {all}"]

/-- What the check says of a block's file in which one face has two outlines, one on each side of a diagonal: the kind of its refusal,
if it is refused. The sides of the face are 3 and 4 long. -/
def halvedFace : Option Refusal.Kind := do
  let block := block (vec 0 0 0) (vec 3 4 3)
  let (t, book) ← ((Brep.make block).bind fun b => Step.entities "block" (Step.body b)).toOption
  let face ← (entityLines "ADVANCED_FACE" 2 t).getLast?
  let bound := entityAt t face 0
  let sides := entityRefs (entityAt t bound 0)
  let [_, _, _, _] := sides | none
  -- Where the side `i` of the face starts.
  let start := fun (i : Nat) => do
    let side ← (t.splitOn "\n").find? (·.startsWith ((sides[i]?.getD "") ++ "="))
    let ends := entityRefs (entityAt t side 0)
    ends[if (side.splitOn ".T.").length > 1 then 0 else 1]?
  let (p, q) := (← start 0, ← start 2)
  let spot := fun (v : String) => do
    let v ← (t.splitOn "\n").find? (·.startsWith (v ++ "="))
    let [x] := polesOf t v | none
    return (x, (entityRefs v)[0]?.getD "")
  let ((a, origin), (b, _)) := (← spot p, ← spot q)
  let at_ := ((entityRefs bound)[0]?.getD "").drop 1 |>.toNat!
  let n := fun (i : Nat) => s!"#{at_ + i}"
  let way := fun (f : V3 Rat → Rat) => decimal ((f b - f a) / 5)
  let two := [s!"DIRECTION('',({way (·.x)},{way (·.y)},{way (·.z)}))", s!"VECTOR('',{n 0},1.)", s!"LINE('',{origin},{n 1})",
    s!"EDGE_CURVE('',{p},{q},{n 2},.T.)", s!"ORIENTED_EDGE('',*,*,{n 3},.T.)", s!"ORIENTED_EDGE('',*,*,{n 3},.F.)",
    s!"EDGE_LOOP('',({sides[0]!},{sides[1]!},{n 5}))", s!"EDGE_LOOP('',({n 4},{sides[2]!},{sides[3]!}))",
    s!"FACE_BOUND('',{n 6},.T.)", s!"FACE_BOUND('',{n 7},.T.)"]
  -- The ten take the places of the loop and its bound.
  let number := fun (m : Nat) => if m > at_ + 1 then m + 8 else m
  let moved := fun (l : String) => "#".intercalate (match l.splitOn "#" with
    | [] => []
    | a :: l => a :: l.map fun s =>
      let digits := String.ofList (s.toList.takeWhile Char.isDigit)
      toString (number digits.toNat!) ++ (s.drop digits.length).toString)
  let text := "\n".intercalate ((t.splitOn "\n").flatMap fun l =>
    if l.startsWith (n 0 ++ "=") then two.zipIdx.map fun (l, i) => s!"{n i}={l};"
    else if l.startsWith (n 1 ++ "=") then []
    else if l == face then [(moved l).replace s!"({n 1})" s!"({n 8},{n 9})"] else [moved l])
  let book : Reread.Ledger := { edges := book.edges, faces := book.faces.map fun (m, f) => (number m, f),
                                solids := book.solids.map (·.map number) }
  match Reread.check Step.first text book with
  | .ok _ => none
  | .error e => e.kind

/-- What is wrong with how a face with an outline on each side of an edge is checked (`halvedFace`): it is two regions. -/
def halvedFaults : List String :=
  if halvedFace == some .contradicted then [] else
    [s!"a face cut in two along an edge: {(halvedFace.map fun _ => "refused for another reason").getD "not refused"}"]

/-- What `Patch.lies` says of two points of the axis under the dimple of an apple, whose tube meets the axis at a slight angle, so that
the surface is seven times as far from such a point as the tube's circle is. One is within `d` of the surface, and the other is not. -/
def dimpleFaults : List String :=
  let d := mkRat 1 (10 ^ 4)
  let apple := Surf.torus (vec 0 0 0) (vec 0 0 1) (Surd.ofRat (99 / 100)) 1
  -- The surface meets the axis at `√0.0199`, which is 0.141067….
  [("within the accuracy", 141067 / 1000000 - d / 4, true), ("three times the accuracy away", 141067 / 1000000 - 3 * d, false)].filterMap
    fun ((name, h, near) : String × Rat × Bool) =>
      if ((Patch.lies apple d 8 [.dot (.of ⟨.ofRat 0, .ofRat 0, .ofRat h⟩)] (10 ^ 6)).1 == some true) == near then none
      else some s!"a point of the axis {name} under an apple's dimple"

/-- What is wrong with how the files of `shortChanges` are checked. -/
def shortFaults : List String :=
  shortChanges.flatMap fun (why, s, change) => match s.bind Brep.make with
    | .error e => [s!"{why}: {e.why}"]
    | .ok b =>
      (match Step.fileChecked "short" [b] with
        | .ok (_, v) => if v.left.isEmpty then [] else [s!"{why}: the right file is not checked: {v.left}"]
        | .error e => [s!"{why}: the right file is refused: {e.why}"]) ++
      match Step.fileChecked "short" [b] change with
      | .ok (_, v) => if v.left.isEmpty then [s!"{why}: the file is said to be checked"] else []
      | .error e => if e.kind == .contradicted then [] else [s!"{why}: {e.why}"]

/-- Balls cut by circles that touch each other, where a loop has a cusp: it turns by half a turn, to the left at a sharp point of
the face and to the right where the face goes round one. Each comes with its volume, its area where that is worked out, both by
hand, and its faces, but for the flat one that a bore touches along a line. A cap of height `h` has volume `π h² (3 r - h) / 3`
and area `2 π r h`. -/
def ballCusps : List (String × Solid × Val × Option Val × List (String × Int)) :=
  let r := Surd.sqrtRat 2
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let v := fun (x y : Surd) => Val.ofSurd x + Val.ofSurd y * Val.pi
  let o := vec 0 0 0
  let half := fun (x y z d : Int) => halfSpace (at_ x y z) (Surd.ofRat d)
  let (cube, round, five) := (b (-1) (-1) (-1) 1 1 1, ball o r, ball o 5)
  let bar := fun (a : P3) => Solid.cylinder (a.smul (-9)) (a.smul 9)
  let (x, y, z) := (vec 1 0 0, vec 0 1 0, vec 0 0 1)
  let two := five ∩ half 0 0 1 3 ∩ half 1 0 0 4
  let cut := 10 - Surd.ofRat (16 / 3) * r
  let side := 12 * r - 16
  let slant := Surd.sqrtRat (3 / 4)
  [("a ball and a cube that its edges touch, in common", cube ∩ round, v 0 cut, some (v 0 (side + 6)), [("sphere", 8), ("plane", 6)]),
   ("the same in the other order", round ∩ cube, v 0 cut, some (v 0 (side + 6)), [("sphere", 8), ("plane", 6)]),
   ("a ball less that cube", round \ cube, v 0 (Surd.ofRat (8 / 3) * r - cut), none, [("sphere", 6), ("plane", 6)]),
   ("a cube less that ball", cube \ round, v 8 (-cut), some (v 24 (side - 6)), [("sphere", 8), ("plane", 24)]),
   -- Of the small cube's faces, the three through the ball's centre are squares within it, and each of the others holds a quarter
   -- of a disc.
   ("an eighth of the ball in that cube", round ∩ b 0 0 0 1 1 1, v 0 (cut / 8), some (v 3 ((side + 6) / 8)), [("sphere", 1), ("plane", 6)]),
   ("a ball less that eighth", round \ b 0 0 0 1 1 1, v 0 (Surd.ofRat (8 / 3) * r - cut / 8), some (v 3 (8 - side / 8 + Surd.ofRat (3 / 4))),
     [("sphere", 1), ("plane", 6)]),
   ("a block less that eighth", b (-2) (-2) (-2) 2 2 2 \ (round ∩ b 0 0 0 1 1 1), v 64 (-(cut / 8)), some (v 99 ((side + 6) / 8)),
     [("sphere", 1), ("plane", 12)]),
   ("a ball less four caps in a ring", two ∩ half 0 0 (-1) 3 ∩ half (-1) 0 0 4, n (368 / 3) * Val.pi, some (n 90 * Val.pi),
     [("sphere", 2), ("plane", 4)]),
   ("a ball less two caps that touch, halved through the place", two ∩ half 0 (-1) 0 0, n (217 / 3) * Val.pi, some (n 60 * Val.pi + n 24),
     [("sphere", 1), ("plane", 3)]),
   ("a ball in a square tube that touches it with its edges", round ∩ b (-1) (-1) (-9) 1 1 9, v 0 ((20 - 8 * r) / 3), some (v 0 (8 * r - 4)),
     [("sphere", 2), ("plane", 4)]),
   ("a ball in a tube with three sides, their rims touching", ball o 1 ∩ halfSpace x (ratio 1 2) ∩ halfSpace (vec (ratio (-1) 2) slant 0) (ratio 1 2) ∩
     halfSpace (vec (ratio (-1) 2) (-slant) 0) (ratio 1 2), n (17 / 24) * Val.pi, some (n (13 / 4) * Val.pi), [("sphere", 2), ("plane", 3)]),
   ("a ball bored through, and cut where the bore's rims are touched", (five \ bar z 3) ∩ half 1 0 0 3, n 68 * Val.pi, some (n 124 * Val.pi),
     [("sphere", 1), ("cylinder", 1)]),
   ("a ball bored two ways, the rims touching", (round \ bar z 1) \ bar y 1, v (Surd.ofRat (16 / 3)) ((8 - 8 * r) / 3), some (v (-16) (8 * r)),
     [("sphere", 2), ("cylinder", 8)]),
   ("a ball bored three ways, the rims touching", ((round \ bar z 1) \ bar y 1) \ bar x 1, v (8 * r) ((12 - 16 * r) / 3), none,
     [("sphere", 8), ("cylinder", 24)])]

/-- The solids of `ballCusps`, two whose volume was not worked out, and a loop along an arc and back, which turns neither way. -/
def ballCuspChecks : List (String × Bool) :=
  let faces := fun (r : Report) (l : List (String × Int)) => l.all fun (k, n) => r.faces.lookup k == some n
  let five := ball (vec 0 0 0) 5 ∩ halfSpace (vec 0 0 1) 3 ∩ halfSpace (vec 1 0 0) 4
  let more : List (String × Solid × List (String × Int)) := [
    ("a ball less two caps that touch, cut beside the place", five ∩ halfSpace (vec 0 (-1) 0) 1, [("sphere", 2), ("plane", 3)]),
    ("a ball's zone less a bar as wide through its middle",
      (ball (vec 0 0 0) 3 ∩ b (-9) (-9) (-1) 9 9 1) \ Solid.cylinder (vec (-9) 0 0) (vec 9 0 0) 1, [("sphere", 2), ("cylinder", 2), ("plane", 4)])]
  ballCusps.map (fun (name, s, volume, area, l) => (name, s.report.toOption.any fun t => t.exactness == .exact && (t.volume - volume).isZero &&
    area.all (fun a => t.area.any fun x => (x - a).isZero) && faces t l)) ++
  more.map (fun (name, s, l) => (name, s.report.toOption.any fun t => t.exactness == .exact && faces t l)) ++
  [("a slit in a ball", match slit with
    | .error why => why.kind == .unsupported && (why.why.splitOn "slit").length > 1
    | .ok _ => false)]
where
  slit : Res Face.Part :=
    let g := Curve.circle (vec 0 0 0) (vec 0 0 1) (vec 1 0 0) (vec 0 1 0) 1
    let e : Edge := { curve := g, ends := some (.turn 1 0, .turn 0 1), uses := [] }
    Face.measure ⟨.sphere (vec 0 0 0) 1, true, [[⟨e, true⟩, ⟨e, false⟩]]⟩

/-- Solids whose measures are elliptic integrals with two zeros under the root that nearly meet, each with its volume to within
`10⁻⁴`: two crossed bars of radii 1 and `1 - e`, and a ball that reaches `e` beyond a bore. The bars have in common
`8 ∫₀ʳ √(1 - y²) √(r² - y²) dy` for `r = 1 - e`, which is `16/3 - 8 e` but for terms in `e² ln e`. -/
def nearlyDouble : List (String × Solid × Rat) :=
  let bars := ([none, some 3, some 6, some 9, some 50] : List (Option Nat)).flatMap fun n =>
    let e := (n.map fun n => mkRat 1 (10 ^ n)).getD 0
    let r := 1 - e
    let wide := Solid.cylinder (vec 0 0 (-3)) (vec 0 0 3) 1
    let bar := Solid.cylinder (vec (-3) 0 0) (vec 3 0 0) (Surd.ofRat r)
    let pi : Rat := 3.14159265
    let common := 16 / 3 - 8 * e
    let name := (n.map fun n => s!"radii 1 and 1 - 10^-{n}").getD "equal radii"
    [(s!"what two bars of {name} have in common", wide ∩ bar, common), (s!"two bars of {name}", wide ∪ bar, 6 * pi * (1 + r * r) - common),
     (s!"a bar less another, {name}", wide \ bar, 6 * pi - common), (s!"a bar less a wider one, {name}", bar \ wide, 6 * pi * r * r - common)]
  bars ++ ([6, 9, 50] : List Nat).map fun n => (s!"a ball that reaches 10^-{n} beyond a bore",
    Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 2 ∩ ball (vec (Surd.ofRat (1 + mkRat 1 (10 ^ n))) 0 0) 1, 4.18879)

/-- What is wrong, if anything, with a solid of `nearlyDouble`. It can be refused, where a sign is not told. -/
def nearlyDoubleWrong (s : Solid) (volume : Rat) : Option String :=
  match s.report with
  | .error why => if why.kind == .undecided || why.kind == .tooClose then none else some s!"refused: {why}"
  | .ok r =>
    let v := r.volume.enclose
    if volume - 1 / 10000 ≤ v.lo && v.hi ≤ volume + 1 / 10000 then none else some s!"{r.volume}, not {Surd.float (Surd.ofRat volume)}"

/-- Two crossed bars a thousand and a hundred thousand times larger than those of radii 1 and 1/2, whose volumes, integrals, are told
to twenty places. -/
def largeChecks : List (String × Bool) :=
  [(1000 : Rat), 100000].map fun k => (s!"the volume of crossed bars {k} times larger, to twenty places",
    let n := fun (x : Rat) => Surd.ofRat (k * x)
    let s := Solid.cylinder (vec (n (-5)) 0 0) (vec (n 5) 0 0) (n 1) ∪ Solid.cylinder (vec 0 (n (-5)) 0) (vec 0 (n 5) 0) (n (1 / 2))
    s.report.toOption.any fun r => (r.volume.decimal? 20).isSome)

/-- Balls with a bore whose edge on the ball goes all the way round it, and is touched at one place alone. The volumes are the
integrals of the ball's height over the bores' discs, and the areas those of its slope, to within `10⁻⁶`. -/
def touchedOnce : List (String × Solid × Rat × Rat × List (String × Int)) :=
  let round := ball (vec 0 0 0) 3
  let bore := fun (x r : Surd) => Solid.cylinder (vec x 0 (-5)) (vec x 0 5) r
  let blind := fun (x r : Surd) => Solid.cylinder (vec x 0 0) (vec x 0 5) r
  [("a ball with two bores that touch", (round \ bore 1 1) \ bore (-1) 1, 78.7695273, 165.3724725, [("cylinder", 2), ("sphere", 1)]),
   ("a ball with two bores of two sizes that touch", (round \ bore 1 1) \ bore (ratio (-1) 2) (ratio 1 2), 91.3207904, 155.9442795,
     [("cylinder", 2), ("sphere", 1)]),
   ("a ball with a bore aside, a slot that touches it", (round \ blind 1 1) \ block (vec (-1) (ratio (-1) 2) 0) (vec 0 (ratio 1 2) 9),
     101.5861257, 140.8842820, [("cylinder", 1), ("plane", 6), ("sphere", 1)]),
   ("a ball with a bore aside, cut where it starts", (round \ bore 1 1) ∩ halfSpace (vec 1 0 0) 2, 87.5558510, 136.0933114,
     [("cylinder", 1), ("sphere", 1)]),
   ("a ball with a bore from the middle and one that touches it", (round \ blind 0 1) \ blind (ratio 3 2) (ratio 1 2), 101.9212039,
     138.6242917, [("cylinder", 2), ("plane", 2), ("sphere", 1)])]

def touchedOnceChecks : List (String × Bool) :=
  touchedOnce.map fun (name, s, volume, area, faces) => (name, s.report.toOption.any fun r =>
    let near := fun (a : Val) (x : Rat) => let v := a.enclose; x - 1 / 1000000 ≤ v.lo && v.hi ≤ x + 1 / 1000000
    near r.volume volume && r.area.any (near · area) && faces.all fun (k, n) => r.faces.lookup k == some n)

/-- Solids on a table. A plate with a round rim, the parallel of a flat ellipse, that stands on the table with its flat side is
refused, since no curve bounds what the two share. One that a plane touches with its rim, or that stands clear, is not. -/
def tableChecks : List (String × Bool) :=
  let half := ratio 1 2
  let table := fun (z : Surd) => block (vec (-5) (-5) (z - 3)) (vec 5 5 z)
  let plate := prim [(.plate (vec 0 0 1) (vec 2 0 0) (vec 0 1 0) (ratio 1 4), false)] none
  let near := fun (a : Val) (x : Rat) => let v := a.enclose; x - 1 / 100000 ≤ v.lo && v.hi ≤ x + 1 / 100000
  let measured := fun (s : Res Solid) (volume area : Rat) => (s.bind report).toOption.any fun r =>
    r.exactness == .exact && near r.volume volume && r.area.any (near · area)
  let refused := fun (s : Res Solid) => match s.bind report with
    | .error why => why.kind == .unsupported && (why.why.splitOn "where they cross is not told").length > 1
    | .ok _ => false
  let oval := grown (ellipticCylinder 2 1 0 1) half
  let round := grown (Solid.cylinder (vec 0 0 0) (vec 0 0 1) 1) half
  [("an elliptic cylinder grown", measured oval 22.524236 43.756583),
   ("an elliptic cylinder grown, on a table", refused (do return table (-half) ∪ (← oval))),
   ("the same in the other order", refused (do return (← oval) ∪ table (-half))),
   ("an elliptic cylinder grown, above a table", measured (do return table (-1) ∪ (← oval)) 322.524236 363.756583),
   ("a cylinder grown, on a table", ((do return table (-half) ∪ (← round) : Res Solid).bind report).toOption.any fun r =>
     r.area.any (near · 342.435975)),
   ("a plate on a table", refused (.ok (table half ∪ plate))),
   ("a plate less a block that touches its flat side", refused (.ok (plate \ table half))),
   ("a plate above a table", measured (.ok (table 0 ∪ plate)) 310.611428802 350.926542145)]

/-! ### Quadrics closed at both ends of their axis -/

/-- Parts of the ball of radius 2, from the part `o lo hi` of it between two heights. -/
def ballParts (o : Surd → Surd → Solid) : List (String × Solid) :=
  let low := (o (-2) (-1)).sector 0 1
  [("whole", o (-2) 2), ("two caps", o (-2) (-1) ∪ o 1 2), ("two caps, one of them large", o (-2) (ratio 1 2) ∪ o 1 2),
   ("all but a band", o (-2) 2 \ o (-1) 1), ("two caps and a band", o (-2) (-1) ∪ o 0 (ratio 1 2) ∪ o 1 2),
   ("all but a quarter of the lower cap", o (-2) 2 \ low), ("all but half the upper cap", o (-2) 2 \ (o 1 2).sector (-1) 0),
   ("all but a part of its side", o (-2) 2 \ (o 0 1).sector 0 1),
   ("all but two parts of its side", o (-2) 2 \ ((o 0 1).sector 0 1 ∪ (o (-1) (ratio (-1) 2)).sector (-1) 0)),
   ("all but a part of each cap", o (-2) 2 \ (low ∪ (o 1 2).sector (-1) 0)), ("a part of each cap", low ∪ (o 1 2).sector (-1) 0),
   ("all but a quarter of its lower part", o (-2) 2 \ (o (-2) 1).sector 0 1),
   ("three quarters of a cap, and a part of the side", (o (-2) 0 \ low) ∪ (o 1 (ratio 3 2)).sector 0 1),
   ("half of it and a band", (o (-2) 2).sector (-1) 0 ∪ o 0 1),
   ("a quarter of it and three quarters of a band", (o (-2) 2).sector 0 1 ∪ (o 0 1).sector 0 (-1))]

/-- A sphere given as a quadric is measured as the ball is, in volume, area and faces, and so where it is cut out of a
block. The ball's own faces are measured by the **Gauss–Bonnet theorem**. The caps of a spheroid are worked out by hand. -/
def closedChecks : List (String × Bool) :=
  let cube := block (vec (-3) (-3) (-3)) (vec 3 3 3)
  let same := fun (s t : Solid) => match s.report, t.report with
    | .ok x, .ok y => x.exactness == .exact && (x.volume - y.volume).isZero &&
      (x.area.any fun a => y.area.any fun b => (a - b).isZero) && x.faces.lookup "quadric" == y.faces.lookup "sphere" &&
      x.faces.lookup "plane" == y.faces.lookup "plane"
    | _, _ => false
  let o := quadric 4 0 (-1)
  let ballBetween := fun (lo hi : Surd) => ball (vec 0 0 0) 2 ∩ block (vec (-3) (-3) lo) (vec 3 3 hi)
  let flat := quadric 4 0 (-2)
  let top := Surd.sqrtRat 2
  let caps := flat (-top) (-1) ∪ flat 1 top
  ("the caps of a spheroid", caps.report.toOption.any fun r => r.faces.lookup "quadric" == some 2 &&
      -- `2 π ∫ (4 - 2 z²) dz` from 1 to √2.
      (r.volume - Val.ofSurd (Surd.ofRat (16 / 3) * top - Surd.ofRat (20 / 3)) * Val.pi).isZero) ::
    ((ballParts o).zip (ballParts ballBetween)).flatMap fun ((name, s), (_, t)) =>
      [(s!"a ball as a quadric, {name}", same s t), (s!"and that cut out of a block, {name}", same (cube \ s) (cube \ t))]

/-! ### Cones with one apex -/

/-- Cones that share their apex and cross nowhere else, or share more than that on one axis, or touch with a tip on a wall: the
volume, worked out by hand as a third of base times height, and the faces of each kind. The tip is no edge. Each comes in the
orders that its parts can have. -/
def tipChecks : List (String × List Solid × Val × List (String × Int)) :=
  let o := vec 0 0 0
  let pi := fun (x : Surd) => Val.ofSurd x * Val.pi
  let half := ratio 1 2
  let slim := frustum (vec 0 0 2) o half 0
  let aside := frustum (vec 2 0 2) o half 0
  let (up, down) := (frustum (vec 0 0 2) o 1 0, frustum (vec 1 1 (-2)) o 1 0)
  let leaning := fun (r : Surd) => prim [(.horn o (vec r 0 0) (vec 0 r 0) (vec half 0 1), false)] none
  let funnel := frustum (vec 0 0 2) o 4 0
  let low := block (vec (-9) (-9) (-9)) (vec 9 9 1)
  let double := quadric 0 0 1 (-2) 2
  let across := frustum (vec 3 0 0) o 1 0
  let (wide, narrow) := (frustum (vec 0 0 2) o 2 0, frustum (vec 0 0 2) o 1 0)
  let quarter := block o (vec 9 9 1)
  let root := fun (n : Rat) => Surd.sqrtRat n
  [("two slim cones", [slim ∪ aside, aside ∪ slim], pi ((1 + root 2) / 6), [("cone", 2), ("plane", 2)]),
   ("two cones tip to tip, askew", [up ∪ down, down ∪ up], pi ((2 + root 6) / 3), [("cone", 2), ("plane", 2)]),
   ("those cut by a block", [(up ∪ down) ∩ low, (up ∩ low) ∪ down, low ∩ (down ∪ up)], pi (ratio 1 12 + root 6 / 3), [("cone", 2), ("plane", 2)]),
   ("a round funnel less a leaning cone", [funnel \ leaning 1], pi 8, [("cone", 1), ("oblique cone", 1), ("plane", 1)]),
   ("a leaning funnel less a round cone", [(leaning 2 ∩ block (vec (-9) (-9) 0) (vec 9 9 2)) \ up], pi 10, [("oblique cone", 1), ("cone", 1), ("plane", 1)]),
   ("a double cone and a cone beside it", [double ∪ across, across ∪ double], pi (ratio 19 3), [("quadric", 2), ("cone", 1), ("plane", 3)]),
   ("two slopes on one axis, one inside the other", [wide \ narrow], pi 2, [("cone", 2), ("plane", 1)]),
   ("a quarter of that cut by a block", [(wide \ narrow) ∩ quarter, (wide ∩ quarter) \ narrow, quarter ∩ (wide \ narrow)], pi (ratio 1 16),
     [("cone", 2), ("plane", 3)]),
   ("a cone with its tip on another's wall", [frustum (vec 5 0 2) (vec 1 0 2) 1 0 ∪ frustum o (vec 0 0 4) 2 0,
      frustum o (vec 0 0 4) 2 0 ∪ frustum (vec 5 0 2) (vec 1 0 2) 1 0], pi (ratio 20 3), [("cone", 2), ("plane", 2)]),
   ("a cone with its tip on a spheroid's wall", [frustum (vec 5 1 1) (vec 2 0 0) half 0 ∪ quadric 4 0 (ratio (-1) 4) (-4) 4],
      pi (ratio 64 3 + root 11 / 12), [("cone", 1), ("plane", 1), ("quadric", 1)]),
   ("two slim cones, moved and turned", [((slim ∪ aside).placed (vec (ratio 1 3) (-2) 5) (vec (ratio 1 3) (ratio 2 3) (ratio 2 3)) (vec (ratio 2 3) (ratio 1 3) (ratio (-2) 3))
     (vec (ratio (-2) 3) (ratio 2 3) (ratio (-1) 3))).toOption.getD slim], pi ((1 + root 2) / 6), [("cone", 2), ("plane", 2)])]

/-- Solids whose parts cross and are small beside another part of the recipe, with their volume to `1/100`: a block around them, or
one far away that is cut off. Each is refused, or measured with its crossing, and never as if there were none. The volumes were
found by counting along rays through the solids. -/
def besideHuge : List (String × Solid × Rat) :=
  let tube := ring (vec 0 0 0) (vec 0 0 1) 3 1
  let bar := Solid.cylinder (vec 3 (-3) (-1)) (vec 3 3 1) (ratio 1 2)
  let (cone, slim) := (frustum (vec 0 0 0) (vec 0 0 4) 2 0, frustum (vec 1 0 0) (vec 1 0 4) 1 0)
  let round := quadric 4 0 (ratio (-1) 4) (-4) 4
  let rod := Solid.cylinder (vec (-3) (ratio 1 3) 1) (vec 3 (ratio 1 3) 1) (ratio 1 2)
  let inside := fun (n : Surd) (s : Solid) => block (vec (-n) (-n) (-n)) (vec n n n) ∩ s
  let beside := fun (n : Surd) (s : Solid) => s \ block (vec n n n) (vec (2 * n) (2 * n) (2 * n))
  [("a ring less a bar", tube \ bar, 55.779), ("a bar less a ring", bar \ tube, 1.529), ("a ring and a bar", tube ∪ bar, 60.746),
    ("what a ring and a bar share", tube ∩ bar, 3.439), ("a cone less a cone", cone \ slim, 13.467), ("two cones", cone ∪ slim, 17.655),
    ("a spheroid less a rod", round \ rod, 64.057)].flatMap fun (name, s, volume) =>
      [((1000 : Surd), "a thousand"), (1000000, "a million"), (30000000, "3e7"), (100000000, "1e8"), (2000000000, "2e9"), (10000000000, "1e10")].flatMap
        fun (n, size) => [(s!"{name} in a block of {size}", inside n s, volume), (s!"{name} less a block {size} away", beside n s, volume)]

/-- Parts that touch, and parts whose crossing is known exactly, beside a block of `10¹⁰`: they are measured as they are without it. -/
def exactBesideHuge : List (String × Solid × Val) :=
  let n : Surd := 10000000000
  let pi := fun (x : Rat) => Val.ofSurd (Surd.ofRat x) * Val.pi
  let inside := fun (s : Solid) => block (vec (-n) (-n) (-n)) (vec n n n) ∩ s
  let post := Solid.cylinder (vec 0 0 0) (vec 0 0 2) 1
  [("two balls that touch", inside (ball (vec 0 0 0) 1 ∪ ball (vec 2 0 0) 1), pi (8 / 3)),
   ("a ball that crosses a ball", inside (ball (vec 0 0 0) 1 ∩ ball (vec 1 0 0) 1), pi (5 / 12)),
   ("a post with a cone on it", inside (post ∪ frustum (vec 0 0 2) (vec 0 0 3) 1 0), pi (7 / 3)),
   ("a post with a ball in its end", inside (post \ ball (vec 0 0 2) 1), pi (4 / 3))]

/-- Two parts side by side whose boxes touch along an edge alone, while the parts themselves are apart. The place where they could
meet is as thin as one beside a huge part, and yet they are measured. -/
def sideBySide : List (String × Solid × Val) :=
  let pi := fun (x : Rat) => Val.ofSurd (Surd.ofRat x) * Val.pi
  let wide := frustum (vec (-2) 2 (-2)) (vec (-2) 2 3) 2 3
  let slim := frustum (vec 2 (-2) (-1)) (vec 2 (-2) 3) 1 0
  [("two cones, their boxes touching", wide ∪ slim, pi 33), ("the one less the other", wide \ slim, pi (95 / 3))]

/-- A solid whose crossing the tracer does not follow is refused, with what crosses. -/
def strayArcs : List (String × Solid) :=
  let half := fun (x y : Rat) => halfSpace (vec (Surd.ofRat x) (Surd.ofRat y) 0) 0
  let cut := (half (3 / 5) (-4 / 5) ∩ half (-4 / 5) (3 / 5)) ∪ (half (4 / 5) (3 / 5) ∩ half (-3 / 5) (-4 / 5))
  [("a round bowl cut along its axis", quadric 0 0 1 0 3 ∩ cut)]

/-! ### Crossings cut at one corner by two surfaces -/

/-- The corner of height `h` about the `z` axis that a round of radius `r` takes off. Each flat side of it touches the
bore where the end of the other cuts it. -/
def roundOff (r h : Surd) : Solid := block (vec 0 0 0) (vec r r h) \ Solid.cylinder (vec r r 0) (vec r r h) r

/-- Solids of a dome, a cone or a block under a ball, and a rounded corner, each written in several orders, with their
volume, area and numbers of edges, faces and vertices. The volumes and areas are integrals over the square, computed by
another program. A corner that is found twice, once by each surface there, would show in the counts, and in the volume
by half a ball or more. -/
def orderChecks : List (String × List Solid × Rat × Rat × (Nat × Nat × Nat)) :=
  let (tall, low) := (block (vec 0 0 0) (vec 10 10 40), block (vec 0 0 0) (vec 10 10 20))
  let (cone, dome) := (Solid.frustum (vec 5 5 (-10)) (vec 5 5 30) 40 0, ball (vec 5 5 0) 15)
  let long := block (vec 0 0 (-1)) (vec 3 3 50) \ Solid.cylinder (vec 3 3 (-1)) (vec 3 3 50) 3
  let above := ball (vec (ratio 8 3) 6 25) 9
  let round := block (vec (-1) (-1) (-1)) (vec 2 2 21) \ Solid.cylinder (vec 2 2 (-2)) (vec 2 2 22) 2
  [("a cone's square less a corner",
     [(tall ∩ cone) \ roundOff 3 40, (tall \ roundOff 3 40) ∩ cone, cone ∩ (tall \ roundOff 3 40),
      (tall \ roundOff 3 40) \ (tall \ cone), (tall ∩ cone) \ long],
     2571.369778988563, 1178.673993179257, (15, 7, 10)),
   ("the corner of a cone's square",
     [(tall ∩ cone) ∩ roundOff 3 40, roundOff 3 40 ∩ (tall ∩ cone), (roundOff 3 40 ∩ cone) ∩ tall],
     46.032362779331, 262.400123588502, (9, 5, 6)),
   ("a dome's square less a corner",
     [(low ∩ dome) \ roundOff 3 20, (low \ roundOff 3 20) ∩ dome, dome ∩ (low \ roundOff 3 20), (low ∩ dome) \ long],
     1416.506418147980, 737.023951935512, (15, 7, 10)),
   ("the corner of a dome's square", [(low ∩ dome) ∩ roundOff 1 20, roundOff 1 20 ∩ (low ∩ dome)],
     2.873532117291, 48.442563374465, (9, 5, 6)),
   ("a block under a ball, less a corner",
     [((low \ above) ∩ halfSpace (vec 0 0 (-1)) (-4)) \ round, ((low ∩ halfSpace (vec 0 0 (-1)) (-4)) \ above) \ round,
      (block (vec 0 0 4) (vec 10 10 20) \ above) \ round],
     -- The top is in two parts, which `counts` takes as one.
     1332.741234650, 781.958489838, (21, 8, 14))]

/-- Two solids of revolution `ρ² ≤ 1 + s (h² - 1)` between the heights `-1` and `1`, for the pairs of eleven surfaces in
their several kinds. All of them pass through the same two circles, written here as circles and there as ellipses. What two
of them have in common is the one with the greater `s`, of volume `π (2 - 4 s / 3)`. -/
def rimPairs : List (String × Solid × Val) :=
  let (o, z, half) := (vec 0 0 0, vec 0 0 1, ratio 1 2)
  let round := fun (r : Rat) => ((vec 1 0 0).smul (Surd.sqrtRat r), (vec 0 1 0).smul (Surd.sqrtRat r))
  let egg := fun (r h : Rat) => Surf.egg o (round r).1 (round r).2 (z.smul (Surd.sqrtRat h))
  let forms : List (String × Rat × Surf) := [
    ("a cylinder", 0, .cyl o z 1), ("an elliptic cylinder", 0, .tube o (vec 1 0 0) (vec 0 1 0)), ("a quadric rod", 0, .quad o z 1 0 0),
    ("a ball", -1, .sphere o 2), ("a round ellipsoid", -1, egg 2 2), ("a quadric ball", -1, .quad o z 2 0 (-1)),
    ("an ellipsoid", -2, egg 3 (3 / 2)), ("a quadric spheroid", -2, .quad o z 3 0 (-2)), ("a hyperboloid", 1 / 2, .quad o z half 0 half),
    ("an elliptic cone", 1, .horn o (vec 1 0 0) (vec 0 1 0) z), ("a quadric cone", 1, .quad o z 0 0 1)]
  let lids := [(Surf.plane z 1, false), (Surf.plane (-z) 1, false)]
  forms.flatMap fun (n, s, f) => forms.flatMap fun (m, t, g) =>
    let want := Val.ofSurd (Surd.ofRat (2 - 4 * max s t / 3)) * Val.pi
    let solo := prim ((f, false) :: lids) none
    [(s!"{n} and {m}, one part", prim ((f, false) :: (g, false) :: lids) none, want),
     (s!"{n} and {m}, two parts", solo ∩ prim ((g, false) :: lids) none, want),
     (s!"{n} and {m}, within", solo ∩ prim [(g, false)] none, want)]

/-- What is wrong with a solid of `orderChecks`. The volume and the area are compared to within 10⁻⁹. -/
def orderWrong (s : Solid) (volume area : Rat) (count : Nat × Nat × Nat) : Option String :=
  let near := fun (v : Val) (q : Rat) => let x := v.enclose; q - mkRat 1 (10 ^ 9) < x.lo && x.hi < q + mkRat 1 (10 ^ 9)
  match s.report, counts s with
  | .ok r, .ok n =>
    if !near r.volume volume then some s!"a volume of {r.volume}"
    else if !r.area.any (near · area) then some s!"an area of {r.area}"
    else if n != count then some s!"{n} edges, faces and vertices" else none
  | .error e, _ | _, .error e => some s!"refused: {e}"

/-- Solids with a curve that three or more surfaces have in common, where some of those surfaces matter only on two sides of
a plane that the curve touches, or none do; and blocks that touch. Each comes in both orders of its parts, moved, turned and
scaled, with its volume, its area and its numbers of edges, faces and vertices as it stands, and the factor of each copy. Two bodies that touch have each their own
edges and vertices there.
Volumes and areas are worked out by hand, but for the three with crossings, whose integrals another program computed. -/
def sharedChecks : List (String × List (Rat × Res Solid) × (Rat × Rat) × (Nat × Nat × Nat)) :=
  let pi : Rat := (Iv.piTo 100).lo
  let root2 : Rat := (Iv.ofSurd (Surd.sqrtRat 2)).lo
  let copies := fun (parts : List Solid) =>
    let join := fun (l : List Solid) => l.tail.foldl (· ∪ ·) (l.headD (block (vec 0 0 0) (vec 1 1 1)))
    let (s, t) := (join parts, join parts.reverse)
    [((1 : Rat), .ok s), (1, .ok t), (1, t.moved (vec (ratio 1 3) (-2) 5)), (1, s.placed (vec 1 0 2) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0)),
      (1, t.placed (vec 0 0 0) (vec (ratio 3 5) (ratio 4 5) 0) (vec (ratio (-4) 5) (ratio 3 5) 0) (vec 0 0 1)), (3, s.scaled 3), (1 / 7, t.scaled (ratio 1 7))]
  let cone := Solid.frustum (vec 0 0 0) (vec 0 0 6) 0 6
  let peg := fun (lo hi : Surd) => Solid.cylinder (vec 7 0 lo) (vec 7 0 hi) 1
  let elbow := fun (a : P3) => Solid.cylinder (vec 0 0 0 - a.smul 3) (a.smul 3) 1
  let cube := fun (x y z : Surd) => block (vec x y z) (vec (x + 1) (y + 1) (z + 1))
  [("a crossing on a cone that ends below it", copies [cone, peg 6 10 ∩ ball (vec 14 0 0) 10],
     (229.615673995616, 287.144546127676), (3, 5, 1)),
   ("a crossing on a cone whose rim it touches", copies [Solid.frustum (vec 0 0 0) (vec 0 0 10) 0 10,
       Solid.cylinder (vec 17 0 10) (vec 17 0 30) 7 ∩ ball (vec 34 0 0) 26],
     (2393.583626045964, 1473.818890766309), (3, 5, 1)),
   ("a traced curve on a cylinder and two cones",
     copies [peg 6 8 ∩ Solid.frustum (vec 0 0 7) (vec 0 0 8) 7 8, Solid.frustum (vec (ratio 48 7) 0 6) (vec (ratio 48 7) 0 (ratio 13 2)) (ratio 6 7) (ratio 13 14)],
     (3.700090499275, 18.976518077901), (7, 7, 3)),
   ("a circle of a cone, a cylinder and a ball",
     copies [cone, Solid.cylinder (vec 0 0 6) (vec 0 0 8) 6, ball (vec 0 0 8) 6 ∩ halfSpace (vec 0 0 (-1)) (-8)],
     (288 * pi, (36 * root2 + 96) * pi), (2, 3, 0)),
   ("an ellipse of two cylinders", copies [elbow (vec 1 0 0) ∩ halfSpace (vec 1 0 1) 0, elbow (vec 0 0 1) ∩ halfSpace (vec (-1) 0 (-1)) 0],
     (6 * pi, 14 * pi), (3, 4, 0)),
   ("a line of a cylinder and two planes",
     copies [cube 0 0 0, Solid.cylinder (vec 0 0 0) (vec 0 0 1) (Surd.sqrtRat 2) ∩ halfSpace (vec (-1) 0 0) (-1)],
     (pi / 2, pi + 4 + root2 * pi / 2), (15, 7, 10)),
   ("blocks that touch in a face", copies [cube 0 0 0, cube 1 0 0], (2, 10), (12, 6, 8)),
   ("blocks that touch in an edge", copies [cube 0 0 0, cube 1 1 0], (2, 12), (24, 10, 16)),
   ("blocks that touch in a point", copies [cube 0 0 0, cube 1 1 1], (2, 12), (24, 12, 16))]

/-- The boundary of two parts of rings that have a flat face and a section of both rings in common, in either order: the
section is one edge between the rings, and the flat face that only one part has is there. -/
def ringChecks : List (String × Bool) :=
  let part := fun (x : Surd) (sides : List (P3 × Surd)) =>
    sides.foldl (fun s (n, d) => s ∩ halfSpace n d) (ring (vec x 0 0) (vec 0 0 1) 2 (ratio 1 2))
  let hook := part 0 [(vec 1 0 0, 1), (vec 0 (-1) 0, 0)]
  let bow := part 2 [(vec (-1) 0 0, -1)]
  [("one part and the other", hook ∪ bow), ("the other and the one", bow ∪ hook)].map fun (name, s) =>
    (s!"two parts of rings that meet in a plane, {name}", ((do
      let b ← Brep.make s
      let faces ← b.faces
      return b.closed && b.edges.length == 3 && (faces.map (·.surf.kind)).mergeSort (· ≤ ·) == ["plane", "plane", "torus", "torus"]) :
        Res Bool).toOption == some true)

/-- A part of a cylinder under a cone's wall, whose face has two parts that meet in a point: one ends there in a cusp between
a circle and a crossing. Each order of the operands gives its counts and its volume, an integral another program computed.
And curvatures of crossings, against those of the circles that they are. -/
def cornerCuspChecks : List (String × Bool) :=
  let pillar := Solid.cylinder (vec (ratio 1 2) 0 (-9)) (vec (ratio 1 2) 0 9) (ratio 1 2) ∩ Solid.frustum (vec 0 0 0) (vec 0 0 10) 0 (ratio 10 3)
  let beyond := block (vec (ratio 16 25) (-20) (-20)) (vec 2 20 5)
  let (below, right) := (block (vec (-20) (-20) (-20)) (vec 20 20 3), block (vec (-20) 0 (-20)) (vec 20 20 20))
  let volume : Rat := 0.389666592087
  let across := fun (s t : Surf) (p k : P3) => (Curve.crossingBend s t p).any (· == k)
  let ball : Surf := .sphere (vec 0 0 0) 25
  [("a cusp of a circle and a crossing", .ok (pillar ∩ beyond ∩ (below ∪ right))),
    ("a cusp of a circle and a crossing, the other order", .ok (pillar ∩ beyond ∩ (right ∪ below))),
    ("a cusp of a circle and a crossing, moved", (pillar ∩ beyond ∩ (right ∪ below)).moved (vec 1 2 3))].map (fun ((name, s) : String × Res Solid) =>
      (name, (s.bind report).toOption.any fun r => r.faces.lookup "cylinder" == some 2 && r.edges == 13 && r.vertices == 8 &&
        (let v := r.volume.enclose; volume - mkRat 1 (10 ^ 9) < v.lo && v.hi < volume + mkRat 1 (10 ^ 9)))) ++
  [("the curvature of a ball's circle on a cylinder", across ball (.cyl (vec 0 0 0) (vec 0 0 1) 9) (vec 3 0 4) (vec (ratio (-1) 3) 0 0)),
   ("the curvature of a ball's circle in a plane", across (.plane (vec 0 0 1) 4) ball (vec 3 0 4) (vec (ratio (-1) 3) 0 0)),
   ("the curvature of a torus's circle round its tube", across (.torus (vec 0 0 0) (vec 0 0 1) 3 1) (.plane (vec 0 1 0) 0) (vec 4 0 0) (vec (-1) 0 0)),
   ("the curvature of a torus's circle about its axis", across (.torus (vec 0 0 0) (vec 0 0 1) 3 1) (.plane (vec 0 0 1) 0) (vec 4 0 0) (vec (ratio (-1) 4) 0 0)),
   ("surfaces that touch have no curvature of a crossing", (Curve.crossingBend ball (.plane (vec 0 0 1) 5) (vec 0 0 5)).isNone)]

/-- Rings of radii 3 and 1 with windows in their side and parts that stand free: how many parts the torus has, and the volume,
an integral over the height worked out by hand. -/
def windowChecks : List (String × Bool) :=
  let t := ring (vec 0 0 0) (vec 0 0 1) 3 1
  let far := Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 3
  let window := t ∩ block (vec 0 0 (ratio (-1) 2)) (vec 9 9 (ratio 1 2))
  let plug := (t.sector (ratio 3 5) (ratio 4 5) \ t.sector (ratio 4 5) (ratio 3 5)) ∩ block (vec (-9) (-9) (ratio (-1) 4)) (vec 9 9 (ratio 1 4))
  let above := t ∩ halfSpace (vec 0 0 (-1)) (ratio (-1) 2)
  ([("a window halfway in and a plug in it", (t \ (window \ far)) ∪ (plug \ far), 2, 54.480437490313),
    ("a window through and a plug in it", (t \ window) ∪ plug, 3, 51.044204341018),
    ("its upper part and a plug below that", above ∪ plug, 3, 12.419540367679),
    ("a window halfway in", t \ (window \ far), 1, 53.989752705053)] : List (String × Solid × Int × Rat)).map fun (name, s, parts, volume) =>
      (s!"a ring, {name}", s.report.toOption.any fun r => r.faces.lookup "torus" == some parts &&
        (let v := r.volume.enclose; volume - mkRat 1 (10 ^ 9) < v.lo && v.hi < volume + mkRat 1 (10 ^ 9)))

/-- Solids of revolution cut by planes through their axis. The four parts between two planes add up to the whole in volume,
and so do those of two other planes, whose areas come to the same, since each plane shows the same section. For these the
quarters are equal too. Two opposite parts have the curved face in two, and the solid less a quarter has it in one. -/
def sectorChecks : List (String × Bool) :=
  let (o, z) := (vec 0 0 0, vec 0 0 1)
  let near := fun (x y : Val) => let d := (x - y).enclose; -(mkRat 1 (10 ^ 12)) < d.lo && d.hi < mkRat 1 (10 ^ 12)
  let parts := fun (s : Solid) (u v : P3) => [(u, v), (u, -v), (-u, -v), (-u, v)].map fun (u, v) => s ∩ halfSpace u 0 ∩ halfSpace v 0
  let foot := prim [(.horn o (vec 1 0 0) (vec 0 1 0) z, false)] none ∩ block (vec (-9) (-9) (-1)) (vec 9 9 2)
  let bodies : List (String × Solid × String × Int) := [("a ring", ring o z 3 1, "torus", 1), ("a horn torus", ring o z 2 2, "torus", 1),
    ("an apple", ring o z 1 2, "torus", 1), ("a lemon", ring o z (-1) 2, "torus", 1), ("a lemon's cap", ring o z (-1) 2 ∩ halfSpace (vec 0 0 (-1)) (-1), "torus", 1),
    ("a ball", ball o 2, "sphere", 1), ("a paraboloid", quadric 0 1 0 0 2, "quadric", 1),
    ("a hyperboloid", quadric 1 0 1 (-1) 2, "quadric", 1), ("a double cone", foot, "oblique cone", 2),
    ("a cylinder", Solid.cylinder o z 2, "cylinder", 1), ("a cone", Solid.frustum o z 0 2, "cone", 1), ("a frustum", Solid.frustum o z 1 2, "cone", 1)]
  bodies.map fun (name, s, kind, count) => (s!"the sectors of {name}", ((do
    let whole ← s.report
    let quarters ← (parts s (vec 1 0 0) (vec 0 1 0)).mapM report
    let others ← (parts s (vec 3 4 0) (vec 5 (-12) 0)).mapM report
    let volume := fun (l : List Report) => Val.sum (l.map (·.volume))
    let area := fun (l : List Report) => Val.sum (l.filterMap (·.area))
    let pair := (parts s (vec 1 0 0) (vec 0 1 0))
    let opposite ← ((pair.headD s) ∪ (pair[2]?.getD s)).report
    let across ← ((pair[1]?.getD s) ∪ (pair[3]?.getD s)).report
    let less ← (s \ pair.headD s).report
    return near (volume quarters) whole.volume && near (volume others) whole.volume && near (area quarters) (area others) &&
      quarters.all (fun r => near (4 * r.volume) whole.volume && r.faces.lookup kind == some count) &&
      [opposite, across].all (fun r => near (2 * r.volume) whole.volume && r.faces.lookup kind == some (2 * count)) &&
      near (Val.ofSurd (ratio 4 3) * less.volume) whole.volume && less.faces.lookup kind == some count) : Res Bool).toOption == some true)

/-- Two sectors of a solid of revolution that have only its axis in common, in both orders: the curved face is in as many parts
as in both alone, with as many vertices, and the volume is theirs. At a cone's apex and at a torus's poles, the surface has no
normal that could tell which edge a loop goes on along. The axis of a double cone's sector runs on through the apex without a
vertex, so its vertices are not compared. -/
def poleChecks : List (String × Bool) :=
  let (o, z) := (vec 0 0 0, vec 0 0 1)
  let wedge := fun (a b c d : Surd) => halfSpace (vec a b 0) 0 ∩ halfSpace (vec c d 0) 0
  let one := wedge 0 (-1) (-1) 0
  let others := [("opposite", wedge (ratio (-3) 5) (ratio 4 5) (ratio 4 5) (ratio (-3) 5)), ("beside it", wedge (-1) 0 (ratio 4 5) (ratio 3 5))]
  let bodies : List (String × Solid × String) := [("a cone", Solid.frustum o z 0 3, "cone"), ("a cone on its base", Solid.frustum z o 0 3, "cone"),
    ("an apple", ring o z 1 2, "torus"), ("an apple's top", ring o z 1 2 ∩ halfSpace (vec 0 0 (-1)) (-1), "torus"), ("a lemon", ring o z (-1) 2, "torus"),
    ("a ball", ball o 2, "sphere"),
    ("a double cone", prim [(.horn o (vec 1 0 0) (vec 0 1 0) z, false)] none ∩ block (vec (-9) (-9) (-1)) (vec 9 9 2), "oblique cone")]
  bodies.flatMap fun (name, s, kind) => others.flatMap fun (where_, two) =>
    [("", (s ∩ (one ∪ two))), (", the other first", (s ∩ (two ∪ one)))].map fun (order, both) => (s!"{name}, a sector and one {where_}{order}", ((do
      let (a, b, c) := (← (s ∩ one).report, ← (s ∩ two).report, ← both.report)
      let d := (a.volume + b.volume - c.volume).enclose
      return -(mkRat 1 (10 ^ 12)) < d.lo && d.hi < mkRat 1 (10 ^ 12) && c.edges == a.edges + b.edges && (kind == "oblique cone" || c.vertices == a.vertices + b.vertices) &&
        c.faces.lookup kind == some ((a.faces.lookup kind).getD 0 + (b.faces.lookup kind).getD 0)) : Res Bool).toOption == some true)

/-- Three cases of the bench where a surface's part is pinched to points: it is a face on each side of them. A ball that
touches the twelve edges of a cube leaves a face at each of its eight corners. A cylinder that touches four sides of a cube
leaves the four corners of both its ends, beside those sides and its own two ends. A level cut through the middle of a
saddle leaves two quarters of the saddle and two of the plane. Each has as many corners and faces, less its edges, as a
ball: 12 - 24 + 14, 16 - 30 + 16, and 5 - 8 + 5 with the cylinder and the circle below it left out, which add nothing. -/
def pinchedCaseChecks : List (String × Bool) :=
  let counts := fun (s : Res Solid) => (s.bind (·.report)).toOption.map fun r =>
    (["plane", "sphere", "cylinder", "saddle"].map fun k => (r.faces.lookup k).getD 0, r.edges, r.vertices)
  [("a ball that touches the edges of a cube has eight faces",
     counts (BrepBench.tangent.midsphere_common.solid ()) == some ([6, 8, 0, 0], 24, 12)),
   ("the ends of a cube are cut into four corners each by a cylinder that touches its sides",
     counts (BrepBench.tangent.cylinder_inscribed_through_a_cube.solid ()) == some ([14, 0, 2, 0], 30, 16)),
   ("a level cut through the middle of a saddle leaves two faces of it",
     counts (BrepBench.singular.saddle_drum_cut_level_through_its_saddle.solid ()) == some ([3, 0, 1, 2], 9, 5))]

/-- Solids with a face that is pinched to a point where a corner stands on its edge, in both orders: how many faces of each
kind, edges and vertices, and how many faces the STEP file has. A corner that divides a face makes it two, and one that
only touches the edge from outside leaves the edge whole. -/
def pinchChecks : List (String × Bool) :=
  let table := block (vec (-2) 0 0) (vec 2 2 2)
  let on := fun (y : Surd) => block (vec (-2) y 2) (vec 2 2 3)
  let wedge := on 0 ∩ halfSpace (vec 2 (-1) 0) 0 ∩ halfSpace (vec (-2) (-1) 0) 0
  let second := on 0 ∩ halfSpace (vec 4 (-1) 0) 4 ∩ halfSpace (vec (-4) (-1) 0) (-4)
  let outside := block (vec (-2) (-2) 0) (vec 2 0 2) ∩ halfSpace (vec 2 1 0) 0 ∩ halfSpace (vec (-2) 1 0) 0
  let pocket := halfSpace (vec 2 (-1) (-1)) (-2) ∩ halfSpace (vec (-2) (-1) (-1)) (-2) ∩ halfSpace (vec 0 1 (-1)) (ratio (-1) 2) ∩ halfSpace (vec 0 0 (-1)) (-1)
  let bar := cylinder (vec 0 0 0) (vec 0 0 2) 2
  let (up, down) := (halfSpace (vec (-1) 1 0) 2, halfSpace (vec (-1) (-1) 0) 2)
  let half := ball (vec 0 0 0) 3 ∩ halfSpace (vec 0 (-1) 0) 0
  let bowl := fun (lo hi : Surd) (n m : P3) => quadric 0 1 0 0 4 ∩ halfSpace n 0 ∩ halfSpace m 0 ∩ block (vec (-4) (-4) lo) (vec 4 4 hi)
  let bowls := bowl 0 (ratio 1 2) (vec (-1) 0 0) (vec 0 1 0) ∪ bowl (ratio 1 2) 1 (vec (-1) 0 0) (vec 0 1 0) ∪
    bowl (ratio 1 2) 1 (vec 1 0 0) (vec (-4) (-3) 0) ∪ bowl 0 (ratio 1 2) (vec 3 (-4) 0) (vec (-1) 0 0)
  let rows : List (String × Solid × Solid × List (String × Int) × Nat × Nat) := [
    ("a wedge whose tip is on a block's edge", table, wedge, [("plane", 10)], 22, 14),
    ("two wedges on a block", table ∪ second, wedge, [("plane", 13)], 29, 18),
    ("a prism in the middle of a block, a corner on its edge", table, wedge ∩ halfSpace (vec 0 1 0) 1, [("plane", 10)], 22, 14),
    ("a prism beside a block, a corner at its edge", table, outside, [("plane", 11)], 21, 14),
    ("a square on a disc, its corners on the rim", bar, on (-2) ∩ up ∩ down ∩ halfSpace (vec 1 1 0) 2 ∩ halfSpace (vec 1 (-1) 0) 2,
      [("plane", 10), ("cylinder", 1)], 17, 8),
    ("a triangle on a disc, a corner on the rim", bar, on (-2) ∩ up ∩ down ∩ halfSpace (vec 1 0 0) (-1), [("plane", 6), ("cylinder", 1)], 11, 6),
    ("a wedge on a half ball", half ∩ halfSpace (vec 0 0 1) 0, half ∩ halfSpace (vec 2 (-1) 0) 0 ∩ halfSpace (vec (-2) (-1) 0) 0 ∩ halfSpace (vec 0 0 (-1)) 0,
      [("plane", 5), ("sphere", 1)], 10, 6)]
  let counts := fun (s : Solid) (faces : List (String × Int)) (edges vertices : Nat) => s.report.toOption.any fun r =>
    r.exactness == .exact && faces.all (fun (kind, n) => r.faces.lookup kind == some n) && r.edges == edges && r.vertices == vertices
  let file := (table ∪ wedge).step "pinched"
  (rows.flatMap fun (name, s, t, faces, edges, vertices) =>
    [(name, counts (s ∪ t) faces edges vertices), (name ++ ", the other first", counts (t ∪ s) faces edges vertices)]) ++
    [("a pocket with a corner of its rim on a block's edge", counts (table \ pocket) [("plane", 9)] 19 12),
     ("two hollows from a paraboloid that touch at its lowest point",
       (block (vec (-4) (-4) (-4)) (vec 4 4 5) \ bowls).report.toOption.any fun r => r.faces.lookup "quadric" == some 3),
     ("the STEP file of a wedge on a block", file.toOption.any fun text => (text.splitOn "ADVANCED_FACE(").length == 11)]

/-- A boundary with an edge taken from it is refused, and not measured without it. -/
def lostChecks : List (String × Bool) :=
  let bar := Solid.cylinder (vec 0 0 0) (vec 0 0 2) 1
  let less := fun (s : Solid) (k : Nat) => (do let b ← Brep.make s; ({ b with edges := b.edges.eraseIdx k } : Brep).measure : Res Report)
  [("a bar", bar), ("an elliptic bar", ellipticCylinder 1 2 0 2), ("a hyperboloid", quadric 1 0 1 0 2),
    ("a bar cut by a ball", bar ∩ ball (vec 1 0 0) (ratio 7 4))].flatMap fun (name, s) =>
    (List.range (counts s |>.toOption.map (·.1) |>.getD 1)).map fun k =>
      (s!"{name} without its edge {k} is refused", match less s k with | .error e => e.kind == .unclosed | .ok _ => false)

/-- Quadrics written in two ways are told to be one surface, and a quadric near another is not taken for it. -/
def twiceChecks : List (String × Bool) :=
  let p := fun (s : Surf) => prim [(s, false)] none
  let (x, y, z, o) := (vec 1 0 0, vec 0 1 0, vec 0 0 1, vec 0 0 0)
  let slab := block (vec (-3) (-3) 0) (vec 3 3 2)
  let tilted : Surf := .egg (vec 1 2 3) (vec 3 4 0) (vec (-4) 3 0) (vec 0 0 5)
  let refusedAs := fun (s : Solid) => (refusalOf s.report).any fun e => e.kind == .tooClose && (e.why.splitOn "written in two ways").length == 2
  ([("a ball and an ellipsoid", ball o 1, p (.egg o x y z)), ("a ball and a turned ellipsoid", ball (vec 1 2 3) 5, p tilted),
    ("an ellipsoid and a quadric", p (.egg o x y z), p (.quad o z 1 0 (-1))),
    ("a cone and a cone given by its foot", p (.cone o z 1) ∩ slab, p (.horn o x y z) ∩ slab)].flatMap fun (name, s, t) =>
      [(s!"{name} that are one surface", refusedAs (s ∪ t)), (s!"{name} that are one surface, the other first", refusedAs (t ∩ s))]) ++
    [("a ball in an ellipsoid it touches", (ball o 1 ∪ p (.egg o x y (vec 0 0 2))).report.toOption.any fun r =>
      (r.volume - Val.ofSurd (ratio 8 3) * Val.pi).isZero)]

/-- Corners of a crossing given by roots, placed at angles, and a corner too close to another to be one vertex. -/
def cornerChecks : List (String × Bool) :=
  let at_ := fun (x : Alg) => (Curve.At.on 1 0 true none, some (false, Num.root x))
  let sines := fun (l : List Alg) => ((Curve.turnPlaces [] (l.map at_)).toOption.getD []).filterMap fun
    | .on _ s _ _ => some s | _ => none
  -- `√2 - 1` as a root of two polynomials, and a number less than `2⁻⁶⁰` above it.
  let one := nthRoot (ints [-1, 2, 1]) 1
  let same := nthRoot (ints [-1, 5, -6, -1, 1]) 2
  let after := (one.add (Alg.ofRat (mkRat 1 (2 ^ 61)))).getD one
  [("two roots that are one number are placed at one angle", one.cmp same == 0 && match sines [one, same] with
     | [s, t] => (s - t).isZero | _ => false),
   ("two roots closer than 2⁻⁶⁰ are placed in their order, whichever comes first",
     [[one, after], [after, one]].all fun l => match l.zip (sines l) with
       | [(x, s), (_, t)] => (s - t).sign == (if x.cmp one == 0 then -1 else 1) | _ => false),
   -- The ball reaches 10⁻²⁰ through the wall, on a loop with two corners `4 · 10⁻¹⁰` apart, both of them exact.
   ("a ball that reaches just through a cylinder's wall is measured, and what it leaves of the cylinder",
     let rod := Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 2
     let ball := ball (vec (1 + Surd.ofRat (mkRat 1 (10 ^ 20))) 0 0) 1
     match (rod ∩ ball).report, (rod \ ball).report with
     | .ok r, .ok s => r.exactness == .exact && s.exactness == .exact && (r.volume + s.volume - 72 * Val.pi).isZero &&
       r.faces.lookup "sphere" == some 1 && r.faces.lookup "cylinder" == some 1 &&
       (r.volume.decimal? 30) == ((Val.ofSurd (ratio 4 3) * Val.pi).decimal? 30)
     | _, _ => false),
   -- The bore's wall comes 10⁻⁹ short of touching the plane, and cuts it in two corners that are taken for one.
   ("an edge of a crossing between two corners taken for one is refused",
     refusalOf (((block (vec 0 0 0) (vec 10 10 20) ∩ ball (vec 5 5 0) 15) \ (block (vec 0 0 (-1)) (vec 3 3 23) \
       Solid.cylinder (vec (3 - ratio 1 1000000000) 3 (-1)) (vec (3 - ratio 1 1000000000) 3 23) 3)).report) |>.any (·.kind == .tooClose))]

/-! ### A memo of curves, against building afresh -/

/-- Whether two outcomes of building a boundary agree: boundaries written alike, or refusals of one kind, in one
sentence, about the same operands. -/
def sameBrep (x y : Res Brep) : Bool :=
  match x, y with
  | .ok p, .ok q => reprStr p == reprStr q
  | .error r, .error q => r.kind == q.kind && r.why == q.why && r.operands == q.operands
  | _, _ => false

/-- What is wrong, if anything, with building the recipe `s` from the memo `m` that other recipes left, and then again
from the memo that this gives, against building it without a memo; and the memo to pass on. -/
def memoWrong (m : Brep.Memo) (s : Solid) : Option String × Brep.Memo :=
  let want := Brep.make s
  match Brep.makeWith m s with
  | .error e => (if sameBrep want (.error e) then none else some s!"refused with a memo: {e}", m)
  | .ok (b, m') =>
    if !sameBrep want (.ok b) then (some "not what it builds without a memo", m') else
    match Brep.makeWith m' s with
    | .ok (b', _) => (if sameBrep want (.ok b') then none else some "not what it builds again from its own memo", m')
    | .error e => (some s!"refused again from its own memo: {e}", m')

/-- The keys of the memo `m`, from the latest read or written. -/
def memoKeys (m : Brep.Memo) : List Brep.Memo.Key :=
  ((m.map.toList.mergeSort fun x y => x.2.1 ≥ y.2.1).map (·.1))

/-- Checks of what a memo keeps when it is full. -/
def memoChecks : List (String × Bool) :=
  let key := fun (d : Int) => (⟨(.plane (vec 1 0 0) (Surd.ofRat d), []), (.plane (vec 0 1 0) 0, [])⟩ : Brep.Memo.Key)
  let put := fun (m : Brep.Memo) (l : List Int) => m.keep (l.map fun d => (key d, .ok ([], false)))
  let m := put { limit := 2 } [1, 2, 3]
  [("a memo of two keeps the last two answers", memoKeys m == [key 3, key 2]),
   ("an answer read again is kept over one read before it", memoKeys (put m [2, 4]) == [key 4, key 2]),
   ("a memo of none keeps none", (put { limit := 0 } [1]).map.isEmpty),
   ("a key written with other numbers, though equal, finds nothing",
     let one := Surd.ext (Surd.ofRat 1) (Surd.ofRat 0) (Surd.ofRat 2)
     let other : Brep.Memo.Key := ⟨(.plane (vec 1 0 0) one, []), (.plane (vec 0 1 0) 0, [])⟩
     one == Surd.ofRat 1 && (put { limit := 2 } [1]).map[other]?.isNone),
   ("keys differ in their regions",
     (⟨(.plane (vec 1 0 0) 1, [⟨none, []⟩]), (.plane (vec 0 1 0) 0, [])⟩ : Brep.Memo.Key) != key 1)]

/-! ### Random combinations of blocks, against a grid -/

/-- A combination by union, difference and intersection of `n + 1` blocks whose corners are small integers and
halves, so that they often share a face, an edge or a corner, with the corners of the blocks. -/
def blocksOf : Nat → StateM UInt64 (Solid × List (Rat × Rat × Rat))
  | 0 => do
    let place := return (mkRat ((← draw 9 : Int) - 4) 2)
    let size := return (mkRat ((← draw 6 : Int) + 1) 2)
    let (x, y, z) := (← place, ← place, ← place)
    let (u, v, w) := (← size, ← size, ← size)
    let p := fun (x y z : Rat) => vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
    return (block (p x y z) (p (x + u) (y + v) (z + w)), [(x, y, z), (x + u, y + v, z + w)])
  | n + 1 => do
    let (s, l) ← blocksOf n
    let (t, m) ← blocksOf 0
    let made := match ← draw 5 with
      | 0 | 1 => s ∪ t | 2 => s \ t | 3 => t \ s | _ => s ∩ t
    return (made, l ++ m)

/-- The volume of a combination `s` of blocks with the corners `l`, and the area of its boundary: the coordinates of the
corners cut space into a grid of boxes, and each box is in `s` just where its centre is. A side of a box is on the
boundary where the box beyond it is not in `s`. This reads the recipe alone, never the boundary the kernel builds. -/
def gridMeasures (s : Solid) (l : List (Rat × Rat × Rat)) : Rat × Rat :=
  -- The boxes along an axis: the centre, the length, and the centres of the boxes before and after.
  let cells := fun (c : Rat × Rat × Rat → Rat) =>
    let cuts := ((l.map c).mergeSort (· ≤ ·)).eraseDups
    let ends := (cuts.head?.map (· - 1)).toList ++ cuts ++ (cuts.getLast?.map (· + 1)).toList
    let mids := (ends.zip (ends.drop 1)).map fun (a, b) => (a + b) / 2
    ((cuts.zip (cuts.drop 1)).zip (mids.zip (mids.drop 2))).map fun ((a, b), (p, q)) => ((a + b) / 2, b - a, p, q)
  let holds := fun (x y z : Rat) => s.holds (vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z))
  let bare := fun (inside : Bool) => if inside then (0 : Rat) else 1
  (cells (·.1)).foldl (init := (0, 0)) fun sum (x, u, x0, x1) =>
    (cells (·.2.1)).foldl (init := sum) fun sum (y, v, y0, y1) =>
      (cells (·.2.2)).foldl (init := sum) fun (volume, area) (z, w, z0, z1) =>
        if !holds x y z then (volume, area) else
          (volume + u * v * w, area + v * w * (bare (holds x0 y z) + bare (holds x1 y z)) +
            u * w * (bare (holds x y0 z) + bare (holds x y1 z)) + u * v * (bare (holds x y z0) + bare (holds x y z1)))

/-- What is wrong with the kernel's report of the combination `s` of blocks with the corners `l`, if anything: it must
be exact and hold the volume and the area of the grid. -/
def blocksWrong (s : Solid) (l : List (Rat × Rat × Rat)) : Option String :=
  match s.report with
  | .error why => some s!"refused: {why}"
  | .ok r =>
    let (v, a) := gridMeasures s l
    let same := fun (x : Val) (q : Rat) => (x - Val.ofSurd (Surd.ofRat q)).isZero
    if !same r.volume v then some s!"volume {r.volume}, not {v}"
    else if !r.area.any (same · a) then some s!"area {r.area}, not {a}"
    else if r.exactness != .exact then some s!"reported {r.exactness}, not exact" else none

/-- What is wrong with the report of a ball of radius 2 without its middle, if anything. The ball is written as a
quadric of revolution. It leaves two caps of height 1, which have the volume `10π/3` together. -/
def capsWrong : Option String :=
  match (Solid.quadric 4 0 (-1) (-2) 2 \ block (vec (-3) (-3) (-1)) (vec 3 3 1)).report with
  | .error why => some s!"refused: {why}"
  | .ok r => if (r.volume - Val.ofSurd (ratio 10 3) * Val.pi).isZero && r.exactness == .exact then none else
    some s!"volume {r.volume}, reported {r.exactness}"

def main (args : List String) : IO UInt32 := do
  -- The STEP files go to `out/`, which git ignores, unless a directory is given.
  let dir := args.headD "out"
  -- This is how many random pairs of solids to test, 1000 unless given. CI passes fewer to keep the run short.
  let many := (args[1]?.bind String.toNat?).getD 1000
  -- This is how many of those pairs are built from a memo as well, 25 unless given.
  let memoMany := (args[2]?.bind String.toNat?).getD 25
  let start ← IO.monoMsNow
  -- Each section's summary line shows the time since the previous one.
  let since ← IO.mkRef start
  let took : IO String := do
    let now ← IO.monoMsNow
    let ms := now - (← since.swap now)
    return s!", {ms / 1000}.{(ms % 1000) / 100} s"
  IO.FS.createDirAll dir
  let mut failed := 0
  for t in contacts do
    for merge in [true, false] do
      if let some why ← t.wrong dir merge then
        failed := failed + 1
        say s!"FAILED {t.name}, merge {merge}: {why}"
  say s!"{2 * contacts.length} unions of parts that touch{← took}"
  for (name, ok) in rootChecks ++ sumChecks ++ ivChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED: {name}"
  say s!"{rootChecks.length} checks of roots told exactly, {sumChecks.length} of their sums and products, {ivChecks.length} of enclosures{← took}"
  -- Each of these has a limit on its time, since a question without an end would hold up all the others.
  let nearly := nearlyDouble.map fun (name, s, volume) => (name, Task.spawn fun _ => nearlyDoubleWrong s volume)
  let limit := (← IO.monoMsNow) + 120000
  for (name, wrong) in nearly do
    while !(← IO.hasFinished wrong) do
      if (← IO.monoMsNow) > limit then
        say s!"FAILED {name}: not done after two minutes"
        IO.Process.exit 1
      IO.sleep 20
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  say s!"{nearly.length} solids with integrals whose root nearly has a corner{← took}"
  for (name, ok) in zeroChecks ++ surdChecks ++ sizeChecks ++ coneChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{zeroChecks.length} checks of what is nothing, {surdChecks.length} of exact numbers, {sizeChecks.length} of sizes, \
    {coneChecks.length} of parts of a cone{← took}"
  for (name, ok) in peakChecks do
    let t ← IO.monoMsNow
    let right := ok ()
    -- We read the clock again only once the answer is there.
    let stop ← if right then IO.monoMsNow else pure t
    if !right || stop - t > peakLimit then
      failed := failed + 1
      say s!"FAILED {name}{if right then s!": {stop - t} ms, more than {peakLimit}" else ""}"
  say s!"{peakChecks.length} checks of narrow peaks and of numbers not well formed{← took}"
  for (name, ok) in tubedChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{tubedChecks.length} checks of curves round a torus's tube{← took}"
  for (name, s, kind, parts, want) in partChecks do
    let wrong := match s.report with
      | .error e => some s!"refused: {e}"
      | .ok r =>
        if !(r.volume - want).isZero then some s!"{r.volume}, not {want}"
        else if r.faces.lookup kind != some parts then some s!"faces {r.faces}, not {parts} of a {kind}" else none
    if let some why := wrong then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  for (name, s, volume, area, parts) in apexChecks do
    let ok := s.report.toOption.any fun r => (r.volume - volume).isZero && (r.area.any fun a => (a - area).isZero) &&
      r.faces.lookup "oblique cone" == some parts
    if !ok then
      failed := failed + 1
      say s!"FAILED a cone given by its foot, {name}"
  for (name, ok) in partFileChecks.map (fun (name, ok) => (s!"the STEP file of {name}", ok)) ++ cuspChecks ++ ballCuspChecks ++ largeChecks ++ torusPartChecks ++ touchedOnceChecks ++ tableChecks ++ closedChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{partChecks.length} solids with faces in several parts, {apexChecks.length} parts of a cone given by its foot, {closedChecks.length} parts of quadrics{← took}"
  let tips := tipChecks.flatMap fun (name, l, volume, faces) => l.zipIdx.map fun (s, i) =>
    (s!"cones with one apex: {name}, order {i + 1}", Task.spawn fun _ => match s.report with
      | .error e => some s!"refused: {e}"
      | .ok r => if !(r.volume - volume).isZero then some s!"{r.volume}, not {volume}"
        else if faces.any (fun (k, n) => r.faces.lookup k != some n) || r.faces.length != faces.length then some s!"faces {r.faces}" else none)
  for (name, wrong) in tips do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  let small := besideHuge.map fun (name, s, volume) => (name, Task.spawn fun _ => match s.report with
    | .ok r => let v := r.volume.enclose; if volume - 1 / 100 < v.lo && v.hi < volume + 1 / 100 then none else some s!"a volume of {r.volume}"
    | .error _ => none)
  let exactly := (exactBesideHuge ++ sideBySide).map fun (name, s, volume) => (name, Task.spawn fun _ => match s.report with
    | .ok r => if (r.volume - volume).isZero then none else some s!"a volume of {r.volume}"
    | .error e => some s!"refused: {e}")
  let stray := strayArcs.map fun (name, s) => (name, Task.spawn fun _ =>
    if (refusalOf s.report).any fun e => (e.why.splitOn "is not followed closely enough").length == 2 then none else some "not refused for its crossing")
  for (name, wrong) in small ++ exactly ++ stray do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  say s!"{small.length + exactly.length} small solids beside a huge block or side by side, {stray.length} crossing not followed{← took}"
  say s!"{tips.length} solids of cones with one apex{← took}"
  let orders := orderChecks.flatMap fun (name, l, volume, area, count) => l.zipIdx.map fun (s, i) =>
    (s!"{name}, order {i + 1}", Task.spawn fun _ => orderWrong s volume area count)
  for (name, wrong) in orders do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  let rims := rimPairs.map fun (name, s, want) => (name, Task.spawn fun _ => match s.report with
    | .ok r => some (if r.exactness != Exactness.exact then some s!"marked {r.exactness}"
        else if (r.volume - want).isZero then none else some s!"a volume of {r.volume}, not {want}")
    | .error _ => none)
  let measuredRims := (rims.filter (·.2.get.isSome)).length
  for (name, wrong) in rims do
    if let some (some why) := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  if measuredRims < 240 then
    failed := failed + 1
    say s!"FAILED surfaces through two circles: {measuredRims} pairs measured, not 240"
  say s!"{measuredRims} pairs of surfaces through the same two circles, and {rims.length - measuredRims} refused{← took}"
  for (name, ok) in cornerChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  let shared := sharedChecks.flatMap fun (name, l, (volume, area), count) => l.zipIdx.map fun ((k, s), i) =>
    (s!"{name}, copy {i + 1}", Task.spawn fun _ => match s with
      | .ok s => orderWrong s (k * k * k * volume) (k * k * area) count
      | .error e => some s!"refused: {e}")
  for (name, wrong) in shared do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  let others := pinchChecks ++ pinchedCaseChecks ++ poleChecks ++ sectorChecks ++ cornerCuspChecks ++ ringChecks ++ windowChecks ++ lensChecks ++ lostChecks ++ twiceChecks
  for (name, ok) in others do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{orders.length} orders of Booleans with crossings, {cornerChecks.length} checks of their corners, {shared.length} copies of solids with a curve on three surfaces, {others.length} checks of lost edges and surfaces written twice{← took}"
  let pinched := pinchedSolids.flatMap fun p => (p.orders.map (fun s => (.ok s : Res Solid)) ++ p.orders.map fun (s : Solid) =>
      s.placed (vec 1 0 2) (vec (ratio 3 5) (ratio 4 5) 0) (vec 0 0 1) (vec (ratio 4 5) (ratio (-3) 5) 0)).zipIdx.map fun (s, i) =>
    (s!"{p.name}, copy {i + 1}", Task.spawn fun _ => match (s.bind report : Res Report) with
      | .error e => some s!"refused: {e}"
      | .ok r => if !(r.volume - p.volume).isZero then some s!"a volume of {r.volume}, not {p.volume}"
        else if !r.area.any fun a => (a - p.area).isZero then some s!"an area of {r.area}, not {p.area}"
        else if r.faces.length != p.faces.length || p.faces.any fun (k, n) => r.faces.lookup k != some n then some s!"faces {r.faces}"
        else if (r.edges, r.vertices) != (p.edges, p.vertices) then some s!"{r.edges} edges and {r.vertices} vertices"
        else if r.exactness != (if p.exact then Exactness.exact else .approximate) then some "marked otherwise" else none)
  for (name, wrong) in pinched do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  for (name, ok) in rimChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED edges and corners: {name}"
  say s!"{pinched.length} solids with edges that touch, {rimChecks.length} checks of edges and corners{← took}"
  for (name, s, want) in exactnessChecks do
    let brep := (s.bind Brep.make).map (·.exactness)
    let report := (s.bind report).map (·.exactness)
    if brep.toOption != some want || report.toOption.any (· != want) then
      failed := failed + 1
      say s!"FAILED {name}: found {brep.toOption}, measured {report.toOption}, not {want}"
  for (name, ok) in angleChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{exactnessChecks.length} solids and {angleChecks.length} angles checked for how exact they are{← took}"
  for (name, ok) in sheetChecks ++ patchChecks ++ saddleChecks ++ saddleCutChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{sheetChecks.length + patchChecks.length} checks of hyperboloids of two sheets and {saddleChecks.length + saddleCutChecks.length} of saddles{← took}"
  for (name, s, want) in sheetExports do
    match s.step name with
    | .error e =>
      failed := failed + 1
      say s!"FAILED {name}: {e.why}"
    | .ok text =>
      IO.FS.writeFile s!"{dir}/sheet-{name}.step" text
      let solids := solidCount text
      if solids != want then
        failed := failed + 1
        say s!"FAILED {name}: {solids} bodies, not {want}"
  say s!"{sheetExports.length} STEP exports of hyperboloids{← took}"
  let files := (fileSolids.flatMap fun f => fileCuts.map fun (cut, change) => (s!"kind-{f.name}-{cut}", Task.spawn fun _ =>
      fileRow s!"kind-{f.name}-{cut}" (f.solid.bind change) fun b => cut != "whole" || b.surfs.any (·.kind == f.kind))) ++
    (fileCurves.map fun (kind, name, s) => (s!"curve-{name}", Task.spawn fun _ =>
      fileRow s!"curve-{name}" s fun b => b.edges.any (curveKind ·.curve == kind))) ++
    ((fileMirrors ++ fileHoles ++ fileTips).map fun (name, s) => (name, Task.spawn fun _ => fileRow name s fun _ => true)) ++
    pinchedSolids.zipIdx.flatMap fun (p, i) => p.orders.zipIdx.map fun (s, k) => (s!"pinched-{i + 1}-{k + 1}", Task.spawn fun _ =>
      fileRow s!"pinched-{i + 1}-{k + 1}" (.ok s) fun _ => true)
  let mut table : List String := []
  for (name, row) in files do
    match row.get, filesRefused.contains name with
    | .ok (text, line), false =>
      IO.FS.writeFile s!"{dir}/{name}.step" text
      table := line :: table
    | .error _, true => pure ()
    | .error why, false =>
      failed := failed + 1
      say s!"FAILED {name}: refused: {why}"
    | .ok _, true =>
      failed := failed + 1
      say s!"FAILED {name}: written, and listed as refused"
  IO.FS.writeFile s!"{dir}/expected.tsv" (String.join (table.reverse.map (· ++ "\n")))
  say s!"{table.length} STEP files over {fileSolids.length} solids, {fileCuts.length} cuts of each, {fileMirrors.length} in a mirror, {fileHoles.length} with holes in a parabolic wall, {fileTips.length} with a hole beside a cone's tip, and {fileCurves.length} solids for the kinds of curve; {filesRefused.length} refused{← took}"
  for why in fileChangeFaults ++ nestFaults ++ shortFaults ++ courseFaults ++ rimFaults ++ halvedFaults ++ dimpleFaults do
    failed := failed + 1
    say s!"FAILED {why}"
  say s!"{fileChanges.length + nestChanges.length + shortChanges.length} STEP files changed into ones of other solids{← took}"
  for (name, s, want) in cavityExports do
    match s.step name with
    | .error e =>
      failed := failed + 1
      say s!"FAILED {name}: {e.why}"
    | .ok text =>
      IO.FS.writeFile s!"{dir}/cavity-{name}.step" text
      let counts := cavityCounts text
      if counts != some want then
        failed := failed + 1
        say s!"FAILED {name}: faces and cavities {repr counts}, expected {repr want}"
  say s!"{cavityExports.length} STEP exports with cavities{← took}"
  -- Each solid is measured on a task of its own, and the outcomes are printed in the order of the lists.
  let measured := (handChecks ++ edgeEnds).map (fun (name, s, want) => (name, Task.spawn fun _ => match s.bind report with
      | .ok r => if (r.volume - want).isZero then s.toOption.bind (contradiction · r (boxless := true)) else some s!"{r.volume}, not {want}"
      | .error why => some s!"refused: {why}")) ++
    edgeEndShapes.map (fun (name, s, want, faces, edges, vertices) => (name, Task.spawn fun _ =>
      let digits := ((want.splitOn ".")[1]?.map (·.length)).getD 0
      match s.bind report with
      | .ok r =>
        let volume := (r.volume.decimal? digits).getD "?"
        if volume != want || r.exactness != Exactness.exact then some s!"{volume}, {repr r.exactness}, not {want}"
        else if (r.faces, r.edges, r.vertices) != (faces, edges, vertices) then some s!"{r.faces}, {r.edges} edges, {r.vertices} vertices"
        else s.toOption.bind (contradiction · r (boxless := true))
      | .error why => some s!"refused: {why}")) ++
    borne.map (fun (name, s) => (name, Task.spawn fun _ => match s.report with
      | .ok r => contradiction s r
      | .error why => some s!"refused: {why}")) ++
    hardSolids.map fun (name, s, want) => (name, Task.spawn fun _ => hardWrong s want)
  for (name, wrong) in measured do
    if let some why := wrong.get then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  if markedAtEnds.toOption != some 0 then
    failed := failed + 1
    say s!"FAILED edges marked at an end: {markedAtEnds.toOption}"
  for (name, ok) in checkedChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  for (name, s) in refusals do
    match s.bind report with
    | .ok r =>
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
    | .error why =>
      if why.kind == .unclassified then
        failed := failed + 1
        say s!"FAILED {name}: refused without a kind: {why}"
  for (name, s, words) in reasons ++ crowdedRounds do
    match s.bind report with
    | .ok r =>
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
    | .error why =>
      if !why.says words || why.kind == .unclassified then
        failed := failed + 1
        say s!"FAILED {name}: refused, but not with {words}: {why}"
  let ringed := grooved.bevelled (fun p => p.z == 10) (fun _ => false) (.two 3 3)
  for (name, s) in cutThrough ++ [("a disc's rim chamfered over a ring groove from below", ringed)] do
    match s.bind report with
    | .ok r =>
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
    | .error why =>
      if why.kind != .invalid || !why.says edgeEndRefusals.loose then
        failed := failed + 1
        say s!"FAILED {name}: refused with {why}"
  for (name, s, kind, words) in edgeEndRefusals do
    match s.bind report with
    | .ok r =>
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
    | .error why =>
      if why.kind != kind || !why.says words then
        failed := failed + 1
        say s!"FAILED {name}: refused, but not with {words}: {why}"
  for (name, s) in tooWide do
    match s.bind report with
    | .ok r =>
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
    | .error why =>
      if why.kind != .invalid || !why.says "it does not fit a face beside its edge" && !why.says edgeEndRefusals.ballMeets then
        failed := failed + 1
        say s!"FAILED {name}: refused, but not for its width: {why}"
  -- These are two skew bars, which the kernel does not measure. The value is the integral of what they share, computed
  -- by another program. Their union is more than the thicker bar, `162 π`, and less than both bars together, `234 π`.
  let bars := Solid.cylinder (vec (-9) 0 0) (vec 9 0 0) 3 ∪ Solid.cylinder (vec 0 (ratio 1 2) (-9)) (vec 0 (ratio 1 2) 9) 2
  match bars.volumeBetween 16 with
  | some (lo, hi) =>
    if !(lo ≤ 665.5147 && 665.5148 ≤ hi && lo > 162 * Iv.pi.hi && hi < 234 * Iv.pi.lo) then
      failed := failed + 1
      say s!"FAILED two skew bars are between {lo.floor} and {hi.ceil}"
  | none => failed := failed + 1; say "FAILED two skew bars are in no box"
  say s!"{handChecks.length + edgeEnds.length + edgeEndShapes.length} volumes worked out by hand, {
    refusals.length + reasons.length + crowdedRounds.length + cutThrough.length + 1 +
      edgeEndRefusals.length + tooWide.length} refusals{← took}"
  for (name, s, want, mark) in meetingRounds.map (fun (n, s, w) => (n, s, w, Exactness.exact)) ++
      edgeEndsTraced.map (fun (n, s, w) => (n, s, w, Exactness.approximate)) do
    match s.bind report with
    | .error e => failed := failed + 1; say s!"FAILED {name}: {e.why}"
    | .ok r => if r.exactness != mark || r.volume.decimal? 9 != some want then
        failed := failed + 1
        say s!"FAILED {name}: {r.volume.decimal? 9} ({r.exactness}), not {want}"
  for (name, s, want) in roundsUnderTops do
    match s.bind report with
    | .error e => failed := failed + 1; say s!"FAILED {name}: {e.why}"
    | .ok r => if r.volume.decimal? 9 != some want then
        failed := failed + 1
        say s!"FAILED {name}: {r.volume.decimal? 9}, not {want}"
  say s!"{meetingRounds.length + roundsUnderTops.length} volumes of rounds that meet, just fit or end under a top, {edgeEndsTraced.length} that are not exact{← took}"
  for (name, ok) in kindChecks ++ boxChecks ++ togetherChecks ++ heldChecks ++ pathPoints ++ shellPoints do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{kindChecks.length} refusals told apart by their kinds, \
    {boxChecks.length + togetherChecks.length + heldChecks.length + pathPoints.length + shellPoints.length} checks of boxes and points{← took}"
  -- Each recipe is measured three times, so the recipes are measured side by side.
  let noted := notedRecipes.map fun (name, s) => (name, Task.spawn fun _ =>
    let bare := s.bind report
    [s.map (Solid.note taggedNote), s.map (notedInside taggedNote)].all fun t => sameOutcome bare (t.bind report))
  for (name, ok) in noted do
    if !ok.get then
      failed := failed + 1
      say s!"FAILED {name}, with a note: not what it gives bare"
  for (name, ok) in noteChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{noted.length} recipes with notes on them, {noteChecks.length} checks of notes{← took}"
  -- Each operation is run on both its inputs side by side.
  let marked := markOps.map fun (name, rough, exact, f) =>
    (name, Task.spawn fun _ => (markedRough (f rough), markedExact (f exact)))
  for (name, ok) in marked do
    let (rough, exact) := ok.get
    if !rough then
      failed := failed + 1
      say s!"FAILED {name}, from an approximate boundary: not marked approximate"
    if !exact then
      failed := failed + 1
      say s!"FAILED {name}, from an exact boundary: not marked exact"
  for (name, ok) in markChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{marked.length} operations that read a boundary, {markChecks.length} checks of marks{← took}"
  let ops := (taggedOps ++ editedThen).map fun (name, s, f) => (name, Task.spawn fun _ => sameBare (f s.bare) (f s))
  for (name, ok) in ops do
    if !ok.get then
      failed := failed + 1
      say s!"FAILED {name}, of tagged parts: not what it gives bare"
  for (name, ok) in tagChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{ops.length} operations on tagged parts, {tagChecks.length} checks of tags{← took}"
  failed := failed + (← NameTests.run say)
  failed := failed + (← FeatureTests.run say)
  failed := failed + (← CuttingTests.run say)
  failed := failed + (← FewerTests.run say)
  failed := failed + (← HoleTests.run say)
  failed := failed + (← MarkTests.run say)
  failed := failed + (← OverlapTests.run say)
  failed := failed + (← CopyTests.run say)
  failed := failed + (← DatumTests.run say)
  failed := failed + (← MovingTests.run say)
  failed := failed + (← ResizedTests.run say)
  failed := failed + (← RefusalTests.run say)
  failed := failed + (← TurnedTests.run say)
  failed := failed + (← CrossHoleTests.run say)
  failed := failed + (← StepVolumeTests.run say)
  failed := failed + (← CrossedTests.run say)
  failed := failed + (← DressedTests.run say)
  failed := failed + (← SetbackTests.run say)
  failed := failed + (← GearTests.run say)
  failed := failed + (← GearSpecTests.run say)
  failed := failed + (← GearRollTests.run say)
  failed := failed + (← EditedTests.run say)
  -- Each case is printed as it finishes, with how long it took, so that slow ones stand out. We use as many workers as
  -- `LEAN_NUM_THREADS` gives, or as the machine has threads, with each case alone on one so that the time is its own.
  let cases := BrepBench.all
  let next ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let threads := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let workers ← (List.range (max 1 threads)).mapM fun _ =>
    IO.asTask (prio := .dedicated) do
      repeat
        let i ← next.modifyGet fun i => (i, i + 1)
        let some c := cases[i]? | break
        let t ← IO.monoMsNow
        let why ← IO.lazyPure fun _ => wrong c
        let ms := (← IO.monoMsNow) - t
        match why with
        | some why => bad.modify (· + 1); say s!"FAILED {c.name}: {why}"
        | none => say s!"  {c.name} {ms / 1000}.{(ms % 1000) / 100} s"
  for w in workers do
    if let .error e := w.get then failed := failed + 1; say s!"FAILED {e}"
  failed := failed + (← bad.get)
  say s!"{cases.length} cases of brep-bench, by their formulas{← took}"
  -- A case file not listed in `BrepBench.lean` would otherwise be skipped silently.
  let files := (← System.FilePath.walkDir "BrepBench").filter fun f => f.extension == some "lean" &&
    f.fileStem != some "util" && f.fileStem != some "angles"
  if files.size != cases.length then
    failed := failed + 1
    say s!"FAILED {files.size} files of cases, but {cases.length} in BrepBench.lean"
  for u in openUnions do
    unless openUnionControls u do
      failed := failed + 1
      say s!"FAILED controls for open union {u.index}"
  let mut state : UInt64 := 88172645463325252
  let mut held := 0
  let mut refused := 0
  let mut pairs := #[]
  let mut memoPairs := #[]
  for i in [0:many] do
    let (((m, p), (n, q)), next) := (do return (← shape, ← shape) : StateM UInt64 _).run state
    state := next
    -- The union is built from the memo that building one of the pair left, which holds some of its pairs of surfaces.
    if i < memoMany then
      memoPairs := memoPairs.push (m, n, Task.spawn fun _ =>
        let (first, memo) := memoWrong { limit := 4096 } p
        first <|> (memoWrong memo (p ∪ q)).1)
    if let some u := openUnions.find? (·.index == i) then
      let error := refusalOf (p ∪ q).report
      if u.accepts m n p q error then
        refused := refused + 1
        say s!"Recognized union {i}, {m}, {n}, no spatial filter, unclosed: {u.reason}"
      else
        failed := failed + 1
        let got := error.map fun e => s!"{repr e.kind} {e.why}"
        say s!"FAILED expected open union {i}, {m}, {n}: {got.getD "union succeeded"}"
      continue
    pairs := pairs.push (m, n, Task.spawn fun _ => (do
      -- Each volume is checked against its bounds as well, since a part that is wrong in all alike would still add up.
      let v := fun (s : Solid) => do
        let r ← s.report
        let some a := r.area | throw "no area"
        if let some why := contradiction s r then throw why
        return (r.volume.enclose, a.enclose)
      let (vu, au) ← v (p ∪ q); let (vi, ai) ← v (p ∩ q); let (vp, ap) ← v p; let (vq, aq) ← v q
      let (vd, _) ← v (p \ q)
      -- Areas add up too, except where the solids touch. That area is in neither, so the sum comes out short by twice
      -- that.
      let skin := ap + aq - au - ai
      return isZero (vp + vq - vu - vi) && isZero (vd + vi - vp) &&
        (isZero skin || skin.lo > 0 && (← backToBack p q)) : Res Bool))
  for (m, n, sums) in pairs do
    match sums.get with
    | .ok true => held := held + 1
    | .ok false => failed := failed + 1; say s!"FAILED volumes or areas do not add up: {m}, {n}"
    | .error why =>
      if !why.why.contains "a loop is open" && (known.any fun k => (why.why.splitOn k).length > 1) then refused := refused + 1
      else failed := failed + 1; say s!"FAILED {m}, {n}: {why}"
  say s!"{many} pairs: volumes and areas add up for {held}, {refused} refused as known{← took}"
  failed := failed + (← TightTests.run say threads)
  failed := failed + (← AccountTests.run say)
  failed := failed + (← LoftTests.run say)
  failed := failed + (← LoftKindTests.run say)
  failed := failed + (← LoftBuiltTests.run say)
  let mut drawn : UInt64 := 0x9E3779B97F4A7C15
  let combinations := min many 200
  let mut right := 0
  for i in [0:combinations] do
    let ((s, l), next) := (blocksOf (i % 4 + 1)).run drawn
    drawn := next
    match blocksWrong s l with
    | none => right := right + 1
    | some why =>
      failed := failed + 1
      say s!"FAILED blocks with the corners {l}: {why}"
  if let some why := capsWrong then
    failed := failed + 1
    say s!"FAILED a ball without its middle: {why}"
  say s!"{right} of {combinations} combinations of blocks have the volume and the area of a grid{← took}"
  for (name, ok) in memoChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  -- Each worker passes its memo from one case to the next, so that a case is built from a memo that others left, but
  -- every third case, and the first of each worker, from an empty one. `memoWrong` then builds each case again from
  -- the memo it left, which holds that case's own pairs. The memo keeps 4096 answers, fewer than some cases need.
  let next ← IO.mkRef 0
  bad.set 0
  let workers ← (List.range (max 1 threads)).mapM fun _ =>
    IO.asTask (prio := .dedicated) do
      let mut memo : Brep.Memo := { limit := 4096 }
      repeat
        let i ← next.modifyGet fun i => (i, i + 1)
        let some c := cases[i]? | break
        let some s := (c.solid ()).toOption | continue
        let (why, m) ← IO.lazyPure fun _ => memoWrong (if i % 3 == 0 then { limit := 4096 } else memo) s
        memo := m
        if let some why := why then bad.modify (· + 1); say s!"FAILED {c.name}, from a memo: {why}"
  for w in workers do
    if let .error e := w.get then failed := failed + 1; say s!"FAILED {e}"
  for (m, n, why) in memoPairs do
    if let some why := why.get then failed := failed + 1; say s!"FAILED {m}, {n}, from a memo: {why}"
  failed := failed + (← bad.get)
  say s!"{memoChecks.length} checks of a memo, {cases.length} cases and {memoPairs.size} pairs built from one{← took}"
  say s!"{failed} failed"
  return if failed = 0 then 0 else 1
