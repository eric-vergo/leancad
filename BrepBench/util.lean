import LeanKernel.Plainer
import LeanKernel.Edit
import LeanKernel.Bounds
import LeanKernel.Alg
import LeanKernel.Carried
import LeanKernel.Lofted
import LeanKernel.Slide

/-!
# Shapes shared by benchmark cases

In this file we define the shapes that several cases start from, with the notation and the closed-form integrals their
expected measures are written with.

## Tags

benchmark, test shape, expected measure
-/

open LeanKernel Solid

namespace BrepBench

/-! ### Notation for the expected measures -/

instance : Pow Surd Nat := ⟨fun x n => n.repeat (· * x) 1⟩
instance : Pow Val Nat := ⟨fun x n => n.repeat (· * x) 1⟩
instance : OfScientific Val := ⟨fun m neg e => Val.ofSurd (OfScientific.ofScientific m neg e)⟩
/-- Division by a constant only. No other quotient of measures occurs, and dividing by `π` or an arc cosine gives 0. -/
instance : Div Val := ⟨fun a b => match b.terms with
  | [(⟨0, [], []⟩, c)] => a * Val.ofSurd c.inv
  | _ => 0⟩
scoped notation "π" => Val.pi
/-- The square root of a nonnegative number. -/
def sqrt (x : Surd) : Surd := (x.root?).getD 0
scoped prefix:max "√" => sqrt
def acos (x : Surd) : Val := Val.acos x
def asin (x : Surd) : Val := π / 2 - acos x
def ln (y : Surd) : Val := if y.lt 1 then -Val.acosh ((y + y.inv) / 2) else Val.acosh ((y + y.inv) / 2)
def arsinh (x : Surd) : Val := ln (x + √(x * x + 1))
/-- Trigonometric functions of an angle in degrees, as the kernel computes them. -/
def cosd (a : Rat) : Surd := (degrees a).1
def sind (a : Rat) : Surd := (degrees a).2
def tand (a : Rat) : Surd := sind a / cosd a
def cotd (a : Rat) : Surd := cosd a / sind a

/-! ### Shapes -/

def o : P3 := vec 0 0 0
def zAxis : P3 := vec 0 0 1
def washerOutline : List P2 := [(6, 0), (10, 0), (10, 4), (6, 4)]
def cube (a : Surd) : Solid := block o (vec a a a)
def blockA : Solid := block o (vec 10 10 10)
def blockB : Solid := block (vec 5 5 0) (vec 15 15 10)
def drill (x y r lo hi : Surd) : Solid := Solid.cylinder (vec x y lo) (vec x y hi) r
def chainOfThreeBalls : Solid := ball o 5 ∪ ball (vec 7 0 0) 4 ∪ ball (vec 10 4 0) 3
def bars : Solid × Solid := (Solid.cylinder (vec (-15) 0 0) (vec 15 0 0) 5, Solid.cylinder (vec 0 (-15) 0) (vec 0 15 0) 5)
def octahedron (a : Surd) : Solid :=
  let s : List Surd := [1, -1]
  prim (s.flatMap fun x => s.flatMap fun y => s.map fun z => (.plane (vec x y z) a, false))
    (some ((Box.point o).grow (up a)))

/-- The spheroid with radius `a` around the z axis and semi-axis `c` along it. -/
def spheroid (a c : Surd) : Solid :=
  let r := up a
  prim [(.quad o zAxis (a * a) 0 (-(a * a) / (c * c)), false)] (some ⟨(-r, -r, -(up c)), (r, r, up c)⟩)

/-- `pinArc m a b` is `∫₀^(π/2) (m + a cos θ) √(a² sin² θ + b² cos² θ) dθ`, where `a` is the smaller of `a` and `b`. We
compute the first part with the sine in place of the cosine, and the other as `∫₀¹ √(b² - (b² - a²) x²) dx`, with `x` the
sine. -/
def pinArc (m a b : Surd) : Val :=
  let c := √(b * b - a * a)
  Val.ofSurd m * (Val.swing .one (-(c * c)) 0 (b * b) 0 1).toOption.getD 0 + Val.ofSurd (a * a / 2) + Val.ofSurd (a * b * b / (2 * c)) * asin (c / b)

/-- The elliptic cylinder with semi-axis `a` along x and semi-axis `b`, 10 high. -/
def ovalDrum (a b : Surd) : Solid :=
  prim [(.tube o (vec a 0 0) (vec 0 b 0), false), (.plane zAxis 10, false), (.plane (-zAxis) 0, false)] (some ⟨(-(up a), -(up b), 0), (up a, up b, 10)⟩)
/-- The perimeter of the ellipse with semi-axes `a` and `b`. -/
def oval (a b : Surd) : Val := 2 * (Val.swing .one (b * b - a * a) 0 (a * a) (-1) 1).toOption.getD 0

/-- The volume of a convex solid offset by `d`, from its volume `v`, its area `s` and its mean curvature integral `m` over its
edges and faces, by the **Steiner formula**. -/
def steiner (v s m : Val) (d : Surd) : Val := v + d * s + (d * d) * m + (4 * d * d * d / 3) * π
def steinerArea (s m : Val) (d : Surd) : Val := s + (2 * d) * m + (4 * d * d) * π

/-- The cylinder of radius 3 from z = -10 up to the plane through the origin tilted by the angle with cosine `cos` and sine
`sin`. -/
def slantCut (cos sin : Surd) : Solid :=
  prim [(.cyl o zAxis 9, false), (.plane (-zAxis) 10, false), (.plane (vec (-sin) 0 cos) 0, false)] (some ⟨(-3, -3, -10), (3, 3, 9)⟩)
/-- The area of `slantCut`, and its mean curvature integral. The integral is 10 π from the wall, 3 π² / 2 from the bottom
rim, and, from the slanted rim, half the integral along it of the angle between the outward normals of the two faces. A point
and the one opposite it together make half a turn, so that last part is `π / 4` times the length of the rim. -/
def slantArea (cos : Surd) : Val := 69 * π + (9 / cos) * π
def slantBend (cos : Surd) : Val := 10 * π + (3 / 2 : Surd) * π * π + (1 / 4 : Surd) * π * oval (3 / cos) 3

/-- The area of the oblate spheroid that is 6 around and 3 along the axis, and the integral over it of half its two principal
curvatures. `longArea` and `longBend` are the same for the prolate spheroid, 3 around and 6 along the axis. -/
def flatArea : Val := 72 * π + 12 * √3 * π * ln (2 + √3)
def flatBend : Val := 6 * π + 8 * √3 * π * π / 3
def longArea : Val := 18 * π + 8 * √3 * π * π
def longBend : Val := 12 * π + 2 * √3 * π * ln (2 + √3)

/-- The first 60° of a ring of square cross-section between radii 8 and 12, from z = -1 to 1. -/
def ringPart : Solid := (revolve [(8, -1), (12, -1), (12, 1), (8, 1)]).sector (cosd 60) (sind 60)
/-- The profile of a drum up one side, with its base at the origin. -/
def drum (r h : Surd) : List Leg := [.to (r, 0), .to (r, h), .to (0, h)]
/-- What remains of `ringPart` after a tool 10 from its axis comes in from where the ring starts to halfway through it,
at 30°. The tool starts where the cosine and sine of -140° put it, rounded as `degrees` rounds them. -/
def swungIn (start : P2) (legs : List Leg) : Res Solid := do
  let tool ← carried start legs (vec (10 * cosd (-140)) (10 * sind (-140)) 0)
    [.round (0, 0) true (10 * cosd 30, 10 * sind 30)]
  return ringPart \ tool.withMark (degreesExactness (-140))

/-- The area and the perimeter of a closed counter-clockwise profile. The area is that of the polygon of its vertices, plus on
every arc the area beyond its chord, `r² (φ - sin φ) / 2`. -/
def outlined (start : P2) (legs : List Leg) : Val × Val :=
  ((start :: legs.map Leg.stop).zip legs).foldl (init := ((0 : Val), (0 : Val))) fun (A, L) (p, l) =>
    let q := l.stop
    let A := A + (p.1 * q.2 - p.2 * q.1) / 2
    match l with
    | .to _ => (A, L + √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 : Surd))
    -- None of the profiles this is used on has one.
    | .bend .. => (A, L)
    | .arc c ccw _ =>
      let a : P2 := (p.1 - c.1, p.2 - c.2); let b : P2 := (q.1 - c.1, q.2 - c.2)
      let r2 := a.1 ^ 2 + a.2 ^ 2
      let way : Surd := if ccw then 1 else -1
      let sin := (a.1 * b.2 - a.2 * b.1) / r2 * way
      let turn := acos ((a.1 * b.1 + a.2 * b.2) / r2)
      let turn := if sin.sign ≥ 0 then turn else 2 * π - turn
      (A + way * (r2 / 2) * (turn - sin), L + √r2 * turn)

/-- The box that many shell and offset cases start from. -/
def bench10 : Solid := block o (vec 10 8 6)
/-- A flat face pointing straight up. -/
def top : Surf → Bool
  | .plane n _ => n.x.isZero && n.y.isZero && n.z.sign > 0
  | _ => false
def smallCube (z : Surd) : Solid := block (vec 0 0 z) (vec 0.0015 0.0015 (0.0015 + z))
def smallPost (x r z : Surd) : Solid := drill x 0 r z (0.0015 + z)
/-- The upper half of a ball of radius 5, shelled outward and open at its dome. Its flat face is grown under it. -/
def hemisphereOut (t : Surd) : Res Solid := do
  let half := ball o 5 ∩ halfSpace (-zAxis) 0
  return (← half.sharply t fun s => s.kind = "sphere") \ half
/-- The L-shaped plate, 20 by 15, with legs 5 wide. -/
def lBlock (h : Surd) : Solid := extrude [(0, 0), (20, 0), (20, 5), (5, 5), (5, 15), (0, 15)] 0 h
/-- The L-shaped block open at its step. It is 20 high, and its outline is cut back to x ≥ 15 above y = 5. -/
def stepBlock : Solid := (block o (vec 20 20 20)).diff (halfSpace (vec 1 0 0) 15 ∩ halfSpace (vec 0 (-1) 0) (-5))
/-- The square plate from `-s` to `s`, `h` high, drilled through with radius `r`. -/
def drilled (s h r : Surd) : Solid := block (vec (-s) (-s) 0) (vec s s h) \ drill 0 0 r (-1) (h + 1)
def plus : List P2 := [(3, 0), (6, 0), (6, 3), (9, 3), (9, 6), (6, 6), (6, 9), (3, 9), (3, 6), (0, 6), (0, 3), (3, 3)]
def dumbbell : Solid :=
  extrude [(0, 0), (10, 0), (10, 4), (14, 4), (14, 0), (24, 0), (24, 10), (14, 10), (14, 6), (10, 6), (10, 10), (0, 10)] 0 6
/-- A revolved profile with its corners filleted. -/
def turnedRound (l : List (P2 × Surd)) : Res Solid := do let (s, legs) ← rounding l; revolvePath s legs
/-- An extruded profile with its corners filleted. -/
def drawnRound (l : List (P2 × Surd)) (lo hi : Surd) : Res Solid := do let (s, legs) ← rounding l; return extrudePath s legs lo hi
def window (lo hi : Surd) : Res Solid := drawnRound [((-10, -7), 2), ((10, -7), 2), ((10, 7), 2), ((-10, 7), 2)] lo hi
def tray : Res Solid := drawnRound [((0, 0), 2), ((20, 0), 2), ((20, 14), 2), ((0, 14), 2)] 0 10
def roundedFrustum (foot head : Surd) : Res Solid := turnedRound [((0, 0), 0), ((6, 0), foot), ((3, 6), head), ((0, 6), 0)]
def puck (foot head : Surd) : Res Solid := turnedRound [((0, 0), 0), ((6, 0), foot), ((6, 10), head), ((0, 10), 0)]
def turnedPost (r : Surd) : Res Solid := turnedRound [((0, 0), 0), ((5, 0), 0), ((5, 6), r), ((2, 10), 0), ((0, 10), 0)]
def coneBoss (r : Surd) : Res Solid :=
  turnedRound [((0, -2), 0), ((8, -2), 0), ((8, 0), 0), ((4, 0), r), ((1, 6), 0), ((0, 6), 0)]
/-- The interior of a cup, made of its floor, its fillet of radius `r` around a circle of radius `R`, and its wall up to `h`. -/
def cup (R r h : Surd) : Res Solid := turnedRound [((0, 0), 0), ((R + r, 0), r), ((R + r, h), 0), ((0, h), 0)]
/-- The plate with a ball standing out of it, filleted to radius `r`. -/
def ballOnPlate (r : Surd) : Res Solid := do
  -- The centre of the fillet is `r` above the plate and `3 + r` from the centre of the ball, `(0, 1)`.
  let x ← rootOf "the fillet's centre" ((3 + r) * (3 + r) - (r - 1) * (r - 1))
  let k := 3 / (3 + r)
  revolvePath (0, -2) [.to (8, -2), .to (8, 0), .to (x, 0), .arc (x, r) false (x * k, 1 + (r - 1) * k), .arc (0, 1) true (0, 4)]
def ballTipped : Res Solid :=
  let t := root 5
  revolvePath (0, 0) [.to (6, 0), .to (2 / t, 12 - 4 / t), .arc (0, 12 - t) true (0, 13 - t)]
def roundedHemisphere : Res Solid :=
  let x := root 15
  revolvePath (0, 0) [.to (x, 0), .arc (x, 1) true (5 * x / 4, 1.25), .arc (0, 0) true (0, 5)]

/-! ### Sheets -/
/-- Every point between the heights `lo` and `hi`. -/
def slice (lo hi : Surd) : Solid := halfSpace (-zAxis) (-lo) ∩ halfSpace zAxis hi
def halfPipe : Sheet := ⟨drill 0 0 5 (-1) 11, slice 0 10 ∩ halfSpace (vec 0 (-1) 0) 0⟩
/-- The floor and the wall from the crease along y. -/
def bracket : Sheet := ⟨halfSpace (-zAxis) 0 ∩ halfSpace (vec (-1) 0 0) 0, block (vec (-1) 0 (-1)) (vec 10 8 10)⟩
/-- The floor and the walls, extended past the open top. -/
def openBox : Sheet := ⟨block o (vec 10 10 11), slice (-1) 10⟩
def openCup (R r h : Surd) : Res Sheet := do return ⟨← cup R r (h + 1), slice (-1) h⟩
/-- The floor, the bend and the wall, extended past their ends. -/
def flange : Res Sheet := do
  let bent ← (extrudePath (-11, 0) [.to (0, 0), .arc (0, 2) true (2, 2), .to (2, 13), .to (-11, 13)] (-9) 1).upright
  return ⟨bent, block (vec (-10) 0 (-1)) (vec 3 8 12)⟩

/-! ### Edge and face selections -/
abbrev Faces := Surf → Bool
/-- The union of two face selections. -/
infixl:60 " +++ " => fun (f g : Faces) => (fun s => f s || g s : Faces)
/-- The faces in a plane, whichever way their outward normal points. -/
def lying (n : P3) (d : Surd) : Faces := fun s => ((Surf.plane n d).same s).isSome
def atHeight (z : Surd) : P3 → Bool := fun p => p.z = z
/-- `domed a b h` is `∫₀ᵃ ∫₀ᵇ √(x² + y² + h²) dy dx`, where none of `a`, `b` and `h` is negative. -/
def domed (a b h : Surd) : Val :=
  let s := √(a * a + b * b + h * h)
  let part := fun (a b : Surd) => Val.ofSurd (a * (a * a + 3 * h * h) / 6) * ln ((b + s) / √(a * a + h * h))
  Val.ofSurd (a * b * s / 3) + part a b + part b a - Val.ofSurd (h ^ 3 / 3) * (π / 2 - acos (a * b / √((a * a + h * h) * (b * b + h * h))))
/-- Everything between a square of side `40 k` and a horizontal disc of radius `15 k` centred `30 k` above it. Its sides are
walls from the sides of the square to where the disc is nearest them, and oblique cones at the corners. -/
def squareToRound (k : Surd) : Solid :=
  let turn := fun (p : P3) => vec (-p.y) p.x p.z
  let half := fun (p q r s : P3) => let n := (q - p).cross (r - p); ((.plane n (n.dot p), decide ((n.dot (s - p)).sign > 0)) : Surf × Bool)
  let up := vec 0 0 (30 * k)
  let round := fun (a : P3) => (a, turn a, turn (turn a), turn (turn (turn a)))
  let (a, b, c, d) := round (vec (20 * k) (20 * k) 0)
  let (p, q, r, s) := round (up + vec (15 * k) 0 0)
  let level := [((.plane (vec 0 0 1) (30 * k), false) : Surf × Bool), (.plane (vec 0 0 1) 0, true)]
  let frame := prim ([half d a p o, half a b q o, half b c r o, half c d s o] ++ level) (some ⟨(-up' k, -up' k, 0), (up' k, up' k, up' k)⟩)
  -- At each corner we cut away what lies beyond its two points on the disc, except for the cone.
  let cut := fun (a p q : P3) => let (s, f) := half a p q up
    prim [(s, !f)] none \ prim [(.horn a (p - up) (q - up) (up - a), false)] none
  frame \ (cut a p q ∪ cut b q r ∪ cut c r s ∪ cut d s p)
where up' (k : Surd) : Rat := (Iv.ofSurd (40 * k)).hi
/-- The area of `squareToRound 1`. The four walls give `4 √37 · 100`, and each cone gives `½ ∫ |x × dx|` around its quarter,
with integrand `√(900 + (15 - 20 √2 cos ψ)²)` and `ψ` measured from the middle. -/
def squareToRoundArea : Val :=
  1600 + 225 * π + Val.ofSurd (400 * √37) + 60 * (Val.swing .one 800 (-600 * √2) 1125 (√2 / 2) 1).toOption.getD 0

/-- A rod of radius `r` along the z axis, its top rim blended to a quarter ellipse, `a` across the top and `b` down the side. -/
def pin (r h a b : Surd) : Res Solid :=
  (Solid.cylinder o (vec 0 0 h) r).blended (atHeight h) (fun | .plane .. => true | _ => false) (.two a b) (1 / 2)
def planes : Faces := fun s => s.kind = "plane"
def cylinders : Faces := fun s => s.kind = "cylinder"
def cones : Faces := fun s => s.kind = "cone"
def tori : Faces := fun s => s.kind = "torus"
def smallTori (r : Surd) : Faces := fun s => match s with | .torus _ _ _ r' => r' = r | _ => false
def rounds : Faces := fun s => s.kind = "cylinder" || s.kind = "sphere"
/-- The four vertical flat sides, and any other vertical flat faces. -/
def upright : Faces := fun s => match s with | .plane n _ => n.z.isZero | _ => false
/-- A chamfer by a distance and an angle in degrees. -/
def bevel (d : Surd) (angle : Rat) : Bevel := .angled d (Angle.ofDegrees angle)
/-- The faces `pick` selects, tilted inward by `angle` degrees as they rise from the height `level`. -/
def lean (pick : Faces) (level : Surd) (angle : Rat) (s : Solid) : Res Solid :=
  s.draftedBy pick zAxis level (Angle.ofDegrees angle)
def without (pick : Faces) : Surf → Res (Option Surf) := fun s => .ok (if pick s then none else some s)
/-- One flat face moved outward by the distance `by_`. -/
def moving (n : P3) (d by_ : Surd) : Surf → Res (Option Surf) := fun s =>
  .ok (some (if ((Surf.plane n d).same s).isSome then .plane n (d + by_) else s))
def widening (by_ : Surd) : Surf → Res (Option Surf) := fun s => if cylinders s then Surf.out s by_ else .ok (some s)
def onHole (p : P3) : Bool := (p.x - 10) * (p.x - 10) + (p.y - 5) * (p.y - 5) = 4

def hemisphere : Solid := ball o 5 ∩ halfSpace (-zAxis) 0
/-- The ball in its seat, with the concave edge between them chamfered from the seat. -/
def conicalSeat (d : Surd) (angle : Rat) : Res Solid :=
  (revolve [(0, -6), (8, -6), (8, 5), (0, 1)] ∪ ball o 5).bevelled (fun p => p.x * p.x + p.y * p.y = 16 && p.z = 3) cones (bevel d angle)
def cappedFrustum (d : Surd) (angle : Rat) : Res Solid :=
  (revolve [(0, 0), (2, 0), (4, 3), (0, 3)] ∪ (ball o 5 ∩ halfSpace (-zAxis) (-3))).bevelled (atHeight 3) cones (bevel d angle)
def ballRim (d : Surd) (angle : Rat) : Res Solid :=
  (drill 0 0 8 (-6) 0 ∪ ball o 5).bevelled (fun p => p.x * p.x + p.y * p.y = 25) planes (bevel d angle)
/-- The part of a ball of radius 5 inside a cone from its centre, with its rim chamfered from the cone. -/
def ballSector (tan2 d : Surd) (angle : Rat) : Res Solid :=
  (ball o 5 ∩ prim [(.cone o zAxis tan2, false)] none).bevelled (fun _ => true) cones (bevel d angle)
def knifeGroove : Solid := block o (vec 10 10 30) \ Solid.cylinder (vec 5 (-1) 30) (vec 5 11 30) 5
/-- The L in the xz plane, extruded along y. -/
def insideL : Solid := block o (vec 10 10 3) ∪ block o (vec 3 10 10)
def domedPost : Res Solid :=
  -- The fillet's centre is 3 from the axis and 4 from the ball's centre.
  let h := root 7
  revolvePath (0, 0) [.to (4, 0), .to (4, 3 + h), .arc (3, 3 + h) true (3.75, 3 + 1.25 * h), .arc (0, 3) true (0, 8)]
def doubleFrustum : Res Solid := turnedRound [((0, 0), 0), ((3, 0), 0), ((5, 4), 1), ((2, 8), 0), ((0, 8), 0)]
def halfRing (both : Bool) : Res Solid :=
  (ring o zAxis 6 2 ∩ halfSpace (-zAxis) 0).filleted (fun p => p.x * p.x + p.y * p.y = 64 || both && p.x * p.x + p.y * p.y = 16) 0.5

/-! ### The curved surface both enclosures are made of -/
/-- A row of control points `(r, z)` with its degree and knots, revolved as a spline about the z axis through `c`. We use
the nine control points of a circle around the axis. -/
def turnedSpline (c : P3) (d : Nat) (ks : Array Rat) (l : Array (P2 × Surd)) : Spline :=
  let h := root 2 / 2
  let round : Array (P2 × Surd) := #[((1, 0), 1), ((1, 1), h), ((0, 1), 1), ((-1, 1), h), ((-1, 0), 1), ((-1, -1), h), ((0, -1), 1), ((1, -1), h), ((1, 0), 1)]
  ⟨2, d, #[0, 0, 0, 1/4, 1/4, 1/2, 1/2, 3/4, 3/4, 1, 1, 1], ks,
    round.map fun ((x, y), w) => l.map fun ((r, z), k) => (c + vec (r * x) (r * y) z, w * k)⟩
/-- The ball of radius 5 about `c` as one spline. Its control points are those of two quarter circles up the axis. -/
def splineBall (c : P3) : Spline :=
  let h := root 2 / 2
  turnedSpline c 2 #[0, 0, 0, 1/2, 1/2, 1, 1, 1] #[((0, -5), 1), ((5, -5), h), ((5, 0), 1), ((5, 5), h), ((0, 5), 1)]


/-!
### Shapes where two walls intersect

Their measures are the integrals the bench defines them by.
-/
/-- `within r R c` is `∫ √(R² - (r cos θ - c)²) dθ` over the angles from 0 to `π` where the root is real, both plain and
times `cos θ`. Along a wall of radius `r`, the integrand is half the length of each line inside a wall of radius `R` whose axis
is `c` from this one's. -/
def within (r R c : Surd) : Val × Val :=
  let lo := if (-1 : Surd).lt ((c - R) / r) then (c - R) / r else -1
  let hi := if ((c + R) / r).lt 1 then (c + R) / r else 1
  let of := fun (w : Weight) => ((Val.swing w (-r * r) (2 * r * c) (R * R - c * c) lo hi).toOption.getD 0)
  (of .one, of .cos)
/-- The intersection of two round bars whose axes are `c` apart at their closest, with `sin` the sine of the angle between
them. The result is its volume, and the part of the wall of each bar inside the other. The wall of the first bar has `4 r` of
those halves, since each line holds two and each angle counts on both sides. The volume is a third of `∮ x · n`, about a point
on the axis of the first bar. On the wall of the first bar this is `r` times its area. On the wall of the second it is the same
plus `c` times the integral of its normals, which is the integral of the first with the sign reversed. -/
def crossedBars (r R c sin : Surd) : Val × Val × Val :=
  let (s, cos) := within r R c
  let (t, _) := within R r c
  let a := 4 * r / sin * s; let b := 4 * R / sin * t
  (Val.ofSurd (Surd.ofRat (1 / 3)) * (r * a + R * b - c * (4 * r / sin * cos)), a, b)
def saddleDrum : Solid :=
  drill 0 0 8 0 15 ∩ prim [(.saddle (vec 0 0 10) (vec 10 0 0) (vec 0 10 0) (vec 0 0 12.5), false)] none

/-- The perimeter of the ellipse whose squared semi-axes are `a2` and `b2`, which is `∫ √(a² sin² θ + b² cos² θ) dθ` all the
way around. -/
def ellipseLength (a2 b2 : Surd) : Val := 2 * (Val.swing .one (b2 - a2) 0 a2 (-1) 1).toOption.getD 0

def egg : Solid := prim [(.egg o (vec 6 0 0) (vec 0 4 0) (vec 0 0 3), false)] (some ⟨(-6, -4, -3), (6, 4, 3)⟩)
/-- The area of `egg`, by **Legendre's formula** `2 π c² + 2 π a b / sin φ (E sin² φ + F cos² φ)`, with `φ` 60° and the
squared modulus 7/12. -/
def eggArea : Val :=
  let E := (Val.secondKind (7 / 12) (√3 / 2)).toOption.getD 0; let F := (Val.firstKind (7 / 12) (√3 / 2)).toOption.getD 0
  18 * π + 48 / (√3 / 2) * π * (3 / 4 * E + 1 / 4 * F)

/-- `easedArc s k c` is `∫ √(1 + s² (1 - k cos θ)²) dθ` over the angles out to cosine `c` on either side. It is how much more
than its radius a round that grows by `s` for so much along has to show, about the middle of it. -/
def easedArc (s k c : Surd) : Val := 2 * (Val.swing .one (s * s * k * k) (-2 * s * s * k) (1 + s * s) c 1).toOption.getD 0

/-- The area of a sphere of radius `R` outside a bore of radius `r` whose axis is `d` from its centre, where `d < r`. Each
cap the bore removes is `∮ R (R - z) dφ` around its rim, with `φ` the angle about the centre. Against the bore's own angle `θ`,
`φ` advances at half of `1 + (r² - d²) / (r² + d² + 2 r d cos θ)`, and `z = √(R² - r² - d² - 2 r d cos θ)`. -/
def ballPastBore (R r d : Surd) : Val :=
  let of := fun w => (Val.swing w 0 (-2 * r * d) (R * R - r * r - d * d) (-1) 1).toOption.getD 0
  let rim := of .one + (r * r - d * d) / (2 * r * d) * of (.over ((r * r + d * d) / (2 * r * d)))
  4 * Val.pi * R * R - 2 * (2 * Val.pi * R * R - R * rim)

end BrepBench
