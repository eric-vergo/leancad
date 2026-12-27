import LeanKernel.Bezier
import LeanKernel.Gear
import LeanKernel.LoftBuilt
import LeanKernel.Patch

/-!
# The numbers of a gear

In this file we define one record for the numbers of a gear of any type, the sizes that follow from them, the reasons for which such numbers
are refused, and the place of a second gear in mesh with a first. No surface is built here.

All sizes are enclosures, to as many bits as are asked for. Only the contact ratio and the tip of a pointed tooth come from the rack that cuts the
gear (`Gear.Rack`), whose numbers are rounded to about eighteen places.

## Conventions

* The axis of a gear is the `z` axis, and the gear stands on `z = 0`. The middle of its first tooth is on `+x`, at `z = 0` where the teeth are
  twisted. The teeth are counted counterclockwise seen from `+z`. The teeth of a ring are counted in the same way.
* A worm has the middle of its first thread on `+x` at half its length, and a worm wheel the middle of its first tooth at half its width.
* A bevel gear has the apex of its cones at the origin and lies along `+z`, with its large end up. The middle of its first tooth is on the side of
  `+x`, half way along its width where the teeth are spiral.
* A rack lies along the `x` axis with its pitch line on `y = 0` and its teeth towards `+y`, and stands on `z = 0`. Its middle is at `x = 0`: the
  middle of a tooth if their number is odd, and of a space if it is even. Its first tooth is the one with the least `x`.
* The module and the pressure angle are those of the section square to a tooth. Those of a bevel gear are taken at its large end, the module across
  the axis. Those of a worm are of the section through its axis, and those of its wheel of the section across the wheel's axis.
* The backlash is the play of a pair along the pitch circles. Each of the two gears gives half of it.

## Stricter than need be

Two rules refuse some gears that would run with the right mate. A ring has to have spaces at least 1/20 of the module wide at their roots, which a
cutter can still reach, though the tips of its mate need less: this refuses rings with few teeth or a pressure angle near 30 degrees. And a gear has
to have one tooth in contact on average with a rack, whatever it is to run with, though some pairs with shifts far below 0 have one with each other.

## Main definitions

* `LeanKernel.Gear.Spec`: the numbers of a gear.
* `LeanKernel.Gear.Spec.round`, `LeanKernel.Gear.Spec.flat`, `LeanKernel.Gear.Spec.cone`, `LeanKernel.Gear.Spec.screw`: its sizes.
* `LeanKernel.Gear.Spec.cutForMate`: by how much its tips are cut for its mate.
* `LeanKernel.Gear.Spec.checked`: the numbers, or the reason why there is no such gear.
* `LeanKernel.Gear.Spec.meets`: the place of a second gear, or the reason why the two do not fit.
* `LeanKernel.Gear.shiftFor`: the profile shift that a small number of teeth needs.

## References

The formulas are those of textbooks on gears with involute teeth.

## Tags

gear, helical, herringbone, ring gear, rack, bevel gear, worm, profile shift, contact ratio
-/

namespace LeanKernel

namespace Iv

/-- `quot a c n` is `a / c` rounded outward to `n` bits, for `c` above 0. -/
def quot (a c : Iv) (n : Nat := bits) : Iv :=
  ⟨down (a.lo / (if a.lo ≥ 0 then c.hi else c.lo)) n, up (a.hi / (if a.hi ≥ 0 then c.lo else c.hi)) n⟩

/-- `x.sinCos n` encloses the sine and the cosine of `x`, in radians. -/
def sinCos (x : Iv) (n : Nat := bits) : Iv × Iv :=
  let (s, c) := (Fix.ofIv n x).sinCos n
  (s.toIv n, c.toIv n)

/-- The lower end of `atan x n`, without the upper one. -/
def atanLo (x : Rat) (n : Nat) : Rat :=
  let half := fun (x : Rat) => down (x / (1 + sqrtHi (1 + x * x) n)) n
  4 * (atanSmall (half (half x)) n).lo

/-- The upper end of `atan x n`, without the lower one. -/
def atanHi (x : Rat) (n : Nat) : Rat :=
  let half := fun (x : Rat) => up (x / (1 + sqrtLo (1 + x * x) n)) n
  4 * (atanSmall (half (half x)) n).hi

theorem atanLo_eq (x : Rat) (n : Nat) : atanLo x n = (atan x n).lo := rfl
theorem atanHi_eq (x : Rat) (n : Nat) : atanHi x n = (atan x n).hi := rfl

/-- `t.arctan n` encloses the arc tangent of any number. Each end of `t` gives one end of it. -/
def arctan (t : Iv) (n : Nat := bits) : Iv :=
  ⟨if t.lo < 0 then -most (-t.lo) else least t.lo, if t.hi < 0 then -least (-t.hi) else most t.hi⟩
where
  /-- A lower and an upper bound of the arc tangent of a number from 0 up. -/
  least (q : Rat) : Rat := if q ≤ 1 then atanLo q n else (piTo n).lo / 2 - atanHi q⁻¹ n
  most (q : Rat) : Rat := if q ≤ 1 then atanHi q n else (piTo n).hi / 2 - atanLo q⁻¹ n

/-- `x.arccos n` encloses the arc cosine of a number between -1 and 1. -/
def arccos (x : Iv) (n : Nat := bits) : Iv :=
  let low := fun (q : Rat) => (quot (sqrtOfSquare (ofRat (1 - q)) n) (sqrtOfSquare (ofRat (1 + q)) n) n).arctan n
  ⟨if x.hi ≥ 1 then 0 else 2 * (low x.hi).lo, if x.lo ≤ -1 then (piTo n).hi else 2 * (low x.lo).hi⟩

/-- The larger one of two enclosed numbers. -/
def larger (x y : Iv) : Iv := ⟨max x.lo y.lo, max x.hi y.hi⟩
/-- The smaller one of two enclosed numbers. -/
def smaller (x y : Iv) : Iv := ⟨min x.lo y.lo, min x.hi y.hi⟩

end Iv

namespace Gear
open Iv (quot ofRat)

/-! ### The involute function -/

/-- `involuteAngle t n` is `t - arctan t`: the angle about the axis from the start of an involute to the point of it where the tangent of the
pressure angle is `t`. -/
def involuteAngle (t : Iv) (n : Nat := Iv.bits) : Iv := t - t.arctan n

/-- `rollOf v n` is the `t ≥ 0` with `involuteAngle t = v`, for `v ≥ 0`. Newton's method finds it, going down from above, since the function is
convex. Then two numbers beside it are taken, farther and farther from it, until the function there is shown to be below and above `v`. -/
def rollOf (v : Iv) (n : Nat := Iv.bits) : Iv := Id.run do
  let aim := max 0 v.mid
  let mut t := Iv.up (aim + 2) n
  for _ in [0:2 * n] do
    let next := Iv.up (t - ((involuteAngle (ofRat t) n).mid - aim) * (1 + t * t) / (t * t)) n
    if next ≤ 0 || next ≥ t then break
    t := next
  let mut lo := 0
  let mut hi := v.hi + 2
  for i in [0:n] do
    let off := mkRat (2 ^ i) (2 ^ n)
    if t ≤ off then break
    if (involuteAngle (ofRat (t - off)) n).hi ≤ v.lo then lo := t - off; break
  for i in [0:n] do
    let far := t + mkRat (2 ^ i) (2 ^ n)
    if (involuteAngle (ofRat far) n).lo ≥ v.hi then hi := far; break
  return ⟨lo, hi⟩

/-! ### The record -/

/-- The type of a gear, with the numbers that only this type has. -/
inductive Kind where
  /-- Teeth on the outside of a cylinder: a spur gear, or a helical or herringbone one. -/
  | external
  /-- Teeth on the inside of a ring of the outer diameter `outer`. -/
  | ring (outer : Surd)
  /-- A straight rack, with the height `under` below the spaces of its teeth. -/
  | rack (under : Surd)
  /-- Teeth on a cone, for two axes that meet at the angle `shaft`, in degrees. -/
  | bevel (shaft : Rat := 90)
  /-- A worm of the pitch diameter `across`. Its number of teeth is that of its starts, and its width its length. -/
  | worm (across : Surd)
  /-- The wheel of a worm with `starts` threads and the pitch diameter `across`. -/
  | wheel (starts : Nat) (across : Surd)
deriving BEq, Repr, Inhabited

/-- What a gear has to know of the one that it runs with, so that its tips are cut to the right height. -/
structure Mate where
  teeth : Nat
  shift : Rat := 0
  /-- Whether it is a ring. -/
  ring : Bool := false
deriving BEq, Repr, Inhabited

/-- The numbers of a gear. Lengths are in one unit, and angles in degrees. What they mean for each type, and where the gear stands, is told at the
head of this file. -/
structure Spec where
  kind : Kind := .external
  /-- The number of teeth, or of the starts of a worm. -/
  teeth : Nat
  module : Surd
  /-- The width of the teeth along the axis, along the cone for a bevel gear, or the length of a worm. -/
  width : Surd
  /-- The diameter of the hole along the axis, 0 for none. -/
  bore : Surd := 0
  pressure : Rat := 20
  backlash : Surd := 0
  /-- How far the rack is moved out from the axis, in modules. For a ring this makes the spaces deeper and the teeth thinner. -/
  shift : Rat := 0
  /-- The helix angle at the pitch circle, or the spiral angle of a bevel gear: 0 for straight teeth. A worm has none here, since it follows from
  the other numbers. -/
  angle : Rat := 0
  hand : Approx.Hand := .right
  /-- Whether the upper half of the teeth is the mirror image of the lower one, which has the hand `hand`. -/
  double : Bool := false
  mate : Option Mate := none
deriving BEq, Repr, Inhabited

/-- The largest number of teeth that is made. -/
def mostTeeth : Nat := 200
/-- The smallest number of teeth that is made, with a profile shift. A gear of 5 teeth and one of 20 have less than one tooth in contact on average
with a pressure angle of 20 degrees. -/
def fewestTeeth : Nat := 6
/-- How far a tooth reaches above the pitch circle, in modules. -/
def above : Rat := 1
/-- How far a space reaches below the pitch circle, in modules. -/
def below : Rat := 5 / 4
/-- The least width of a space at its root, in modules. It is a choice: a pair runs with any width above 0. -/
def leastSpace : Rat := 1 / 20

/-- A profile shift as it is told: as a decimal where three places give it exactly. -/
def shown (x : Rat) : String := if (x * 1000).den = 1 then Iv.decimalOf x 3 else toString x

/-- `radians a n` is the angle `a`, in degrees, in radians. -/
def radians (a : Rat) (n : Nat := Iv.bits) : Iv := Iv.mul (Iv.piTo (n + 10)) (ofRat (a / 180)) n

/-- The section across the axis of a gear with helical teeth, for a module of 1 square to a tooth. -/
structure Across where
  /-- The pressure angle square to a tooth and the helix angle, in degrees. -/
  pressure : Rat
  helix : Rat
  /-- The cosine and the tangent of the helix angle. -/
  cosHelix : Iv
  tanHelix : Iv
  /-- The tangent of the pressure angle square to a tooth. -/
  square : Iv
  /-- The pressure angle in this section, in radians, with its tangent, sine and cosine. -/
  angle : Iv
  tan : Iv
  sin : Iv
  cos : Iv
deriving Repr, Inhabited

/-- `Across.of pressure helix n` is that section for two angles in degrees: `tan αₜ = tan α / cos β`. -/
def Across.of (pressure helix : Rat) (n : Nat := Iv.bits) : Across :=
  let (sh, ch) := if helix = 0 then (ofRat 0, ofRat 1) else (radians helix n).sinCos n
  let (s, c) := (radians pressure n).sinCos n
  let square := quot s c n
  let tan := if helix = 0 then square else quot square ch n
  let long := (ofRat 1 + tan * tan).sqrtOfSquare n
  { pressure, helix, cosHelix := ch, tanHelix := quot sh ch n, square, tan, angle := if helix = 0 then radians pressure n else tan.arctan n,
    sin := if helix = 0 then s else quot tan long n, cos := if helix = 0 then c else quot (ofRat 1) long n }

/-- The rack that cuts a gear with this section, for a module of 1 across the axis. The play and the shift are given for a module of 1 square to a
tooth. -/
def Across.rack (x : Across) (teeth : Nat) (play shift : Rat := 0) : Rack :=
  let c := cut x.cosHelix.mid
  Rack.set teeth (cut x.angle.mid) (cut x.sin.mid) (cut x.cos.mid) (play * c) (shift * c) (above * c) (below * c)

/-- `x.start teeth play shift n` is where the flank of a gear begins on the line of contact, from the foot of the perpendicular from the axis, for a module of 1
across the axis: where the straight side of the rack ends, or, where the rack's corner has cut into the flank, where that ends. There the angles
about the axis of the corner's curve and of the involute are compared at points of the corner, in enclosures. The radius of the corner is enclosed too,
where `x.rack` has a rounded number. That the curve of the corner comes nearer to the axis all the way, and crosses the involute once, is not proved. -/
def Across.start (x : Across) (teeth : Nat) (play : Iv) (shift : Rat) (n : Nat := Iv.bits) : Iv := Id.run do
  let k := n + 32
  let r := (Across.of x.pressure x.helix).rack teeth play.mid shift
  let y := Across.of x.pressure x.helix k
  let mul := fun (a b : Iv) => Iv.mul a b k
  let long := ofRat r.pitch
  let half := mul (Iv.piTo k) (ofRat (1 / 4)) + mul y.cosHelix (play * ofRat (1 / 4)) - mul (mul y.cosHelix (ofRat shift)) y.tan
  -- The rack's tooth and its corner, as in `Rack.set`: half the width at the end, and the tangent of half the angle there.
  let low := half - mul (mul y.cosHelix (ofRat (below - shift))) y.tan
  let slant := quot y.cos (ofRat 1 + y.sin) k
  let round := (quot (mul y.cosHelix (ofRat (below - above))) (ofRat 1 - y.sin) k).smaller (quot (mul low (ofRat (19 / 20))) slant k)
  let centre := round - mul y.cosHelix (ofRat (below - shift))
  let beside := low - mul round slant
  let plain := mul long y.sin + quot (centre - mul round y.sin) y.sin k
  if plain.lo ≥ 0 then return plain
  let base := mul long y.cos
  -- The square of the distance along the line of contact of the point of the corner at the angle `b`, and its angle from the middle of the space.
  let point := fun (b : Rat) =>
    let (s, c) := (ofRat b).sinCos k
    let up := centre - mul round s
    let across := -(quot (mul up c) s k)
    let far := long + up
    (mul across across + mul far far - mul base base,
      quot (beside + mul round c - across) long k + (quot across far k).arctan k)
  -- Whether the corner has cut off the involute at this point, where the enclosures tell it.
  let first := quot half long k - involuteAngle y.tan k
  let takes := fun (b : Rat) =>
    let (d, angle) := point b
    if d.hi < 0 then some true else if d.lo < 0 then none else
      let involute := first + involuteAngle (quot (d.sqrtOfSquare k) base k) k
      (angle - involute).signOf.map (· == 1)
  let along := fun (b : Rat) => ((point b).1.larger (ofRat 0)).sqrtOfSquare k
  let near := r.foot.2
  for i in [0:8] do
    -- The rack's own numbers give the place to about twelve places.
    let off := mkRat (16 ^ i) (2 ^ 44)
    let mut lo := near - off
    let mut hi := near + off
    if takes lo == some false && takes hi == some true then
      for _ in [0:n] do
        let m := (lo + hi) / 2
        match takes m with
        | some true => hi := m
        | some false => lo := m
        | none => break
      return ⟨(along hi).lo, (along lo).hi⟩
  return ⟨0, (mul long y.sin).hi⟩

/-- The smallest number of teeth that needs no profile shift with this section, by the rule of `fits`. The search begins with `first` teeth, where it is
known that fewer do not fit. -/
def Across.least (x : Across) (first : Nat := 5) : Nat :=
  ((List.range 60).find? fun z => first ≤ z && (x.rack z).runs (cut x.cosHelix.mid)).getD 60

/-- Whether `x.least ≤ teeth`. The search goes down from `teeth`, so it ends at once where that many teeth run evenly. -/
def Across.enough (x : Across) (teeth : Nat) : Bool :=
  60 ≤ teeth || (List.range (teeth + 1)).reverse.any fun z => 5 ≤ z && (x.rack z).runs (cut x.cosHelix.mid)

/-- The least shift, in modules, with which the straight side of the rack does not cut into the foot of the flank:
`1 - z sin² αₜ / (2 cos β)`, rounded up to thousandths. -/
def Across.clears (x : Across) (teeth : Nat) : Rat :=
  let s := ofRat above - quot (Iv.mul (ofRat (teeth / 2)) (x.sin * x.sin) Iv.bits) x.cosHelix
  (s.hi * 1000).ceil / 1000

/-- `shiftFor teeth pressure helix` is the profile shift, in modules, that a gear of `teeth` teeth is given where none is asked for: 0 where it runs
evenly without, and else the least with which the rack does not cut into the foot of the flank. -/
def shiftFor (teeth : Nat) (pressure : Rat := 20) (helix : Rat := 0) : Rat :=
  let x := Across.of pressure helix
  if x.enough teeth then 0 else max 0 (x.clears teeth)

/-- Two gears whose axes are parallel, for a module of 1 square to a tooth: the distance of their axes, and the tangent, the sine and the cosine of the
pressure angle at which they run. -/
structure Working where
  distance : Iv
  tan : Iv
  sin : Iv
  cos : Iv
deriving Repr, Inhabited

/-- `x.workingInv z s n` is `inv αₜ + 2 s tan α / z`, the involute function of the pressure angle at which two gears run whose teeth and shifts sum or
differ as `working` has it. They run without play at some distance where it is above 0. -/
def Across.workingInv (x : Across) (z : Nat) (s : Rat) (n : Nat := Iv.bits) : Iv :=
  involuteAngle x.tan n + Iv.mul x.square (ofRat (2 * s / z)) n

/-- `x.working z s n` is how two gears run whose teeth sum to `z`, or differ by `z` for a gear in a ring, and whose shifts sum to `s`, or differ by
`s`, that of the ring less that of the gear: `inv α' = inv αₜ + 2 s tan α / z` and `C = z cos αₜ / (2 cos β cos α')`. It is `none` where they cannot
run without play at any distance, or where `n` bits do not tell whether they can. -/
def Across.working (x : Across) (z : Nat) (s : Rat) (n : Nat := Iv.bits) : Option Working :=
  let plain := quot (ofRat (z / 2)) x.cosHelix n
  if s = 0 then some ⟨plain, x.tan, x.sin, x.cos⟩ else
    let v := x.workingInv z s n
    if z = 0 || v.lo ≤ 0 then none else
      let t := rollOf v n
      let long := (ofRat 1 + t * t).sqrtOfSquare n
      some ⟨Iv.mul (Iv.mul plain x.cos n) long n, t, quot t long n, quot (ofRat 1) long n⟩

/-- `x.clear start w n` is where on the line of contact, from the foot of the perpendicular from its own axis, the flank of a ring has to end
at the latest, for a module of 1 square to a tooth: where that of the gear begins that runs in it as `w` tells, which is at `start` on that gear's
own line (`Across.start`). Farther in, the ring's tips would run into the curve of the gear's roots. -/
def Across.clear (x : Across) (start : Iv) (w : Working) (n : Nat := Iv.bits) : Iv :=
  Iv.mul w.distance w.sin n + quot start x.cosHelix n

/-- `x.farthest teeth start w n` is how far from its axis a gear of `teeth` teeth may reach, for a module of 1 square to a tooth, so that its tips do not
run into the curve of the roots of its mate, a gear whose flank begins at `start` (`Across.start`), where the two run as `w` tells. -/
def Across.farthest (x : Across) (teeth : Nat) (start : Iv) (w : Working) (n : Nat := Iv.bits) : Iv :=
  let base := Iv.mul (quot (ofRat (teeth / 2)) x.cosHelix n) x.cos n
  let line := (Iv.mul w.distance w.sin n - quot start x.cosHelix n).larger (ofRat 0)
  (base * base + line * line).sqrtOfSquare n

/-! ### Sizes -/

/-- The sizes of a gear or a ring with its teeth on a cylinder, or of a worm wheel in the middle of its width. Lengths are in the unit of the
gear's numbers, and angles in radians. -/
structure Round where
  across : Across
  /-- The module across the axis. -/
  module : Iv
  /-- The radii of the pitch circle, the base circle, the circle of the tips and that of the roots. -/
  pitch : Iv
  base : Iv
  tip : Iv
  root : Iv
  /-- Half the angle that a tooth takes up on the pitch circle, with its share of the play taken off. -/
  half : Iv
  /-- The angle by which the teeth turn for each unit of height, counterclockwise above 0. For a herringbone gear this is that of the lower half. -/
  twist : Iv
deriving Repr, Inhabited

/-- The sizes of a rack. The heights are over its pitch line. -/
structure Flat where
  /-- From one tooth to the next, along the rack. -/
  pitch : Iv
  tip : Iv
  /-- Below 0. -/
  root : Iv
  /-- Half the width of a tooth on the pitch line, along the rack, with its share of the play taken off. -/
  half : Iv
  /-- How much wider a tooth gets on each side for each unit of height that is lost: the tangent of the pressure angle along the rack. -/
  slope : Iv
  /-- How far a tooth moves along `+x` for each unit of height on the `z` axis. -/
  lean : Iv
deriving Repr, Inhabited

/-- The sizes of a bevel gear. Angles are in radians, and those of the cones are from the axis to the side. -/
structure Cone where
  pitch : Iv
  /-- The base cone: `sin γ = sin δ cos αₜ`. -/
  base : Iv
  tip : Iv
  root : Iv
  /-- The cone distance: from the apex to the pitch circle at the large end. -/
  distance : Iv
  /-- The pressure angle on a sphere about the apex, square to the axis for spiral teeth. -/
  across : Across
  /-- Half the angle about the axis that a tooth takes up on the pitch cone, with its share of the play taken off. -/
  half : Iv
  /-- The section of the tooth at the distance `ρ` from the apex is turned by `spiral · ln (ρ / ρ₀)`, where `ρ₀` is half way along the width:
  `spiral = tan β / sin δ`, above 0 for a right-handed gear. -/
  spiral : Iv
deriving Repr, Inhabited

/-- The sizes of a worm. -/
structure Screw where
  /-- The radii. -/
  pitch : Iv
  tip : Iv
  root : Iv
  /-- How far a thread goes along the axis in one turn, below 0 for a left-handed worm. -/
  lead : Iv
  /-- The tangent of the angle between a thread on the pitch cylinder and the plane across the axis. -/
  slope : Iv
  /-- Half the width of a thread along the axis on the pitch cylinder, with its share of the play taken off. -/
  half : Iv
deriving Repr, Inhabited

/-- Numbers of a gear, or of its mate, that its sizes and its contact come from and that take long to find. Each is found when it is first asked
for, and then passed on: a function that is given none of them as `k` finds them itself (`Spec.known`). In a pair the two gears share them. -/
structure Known where
  /-- Where the flank of the gear begins, and that of its mate with the play of this gear (`Across.start`). -/
  start : Thunk Iv
  mateStart : Thunk Iv
  /-- How the gear runs with its mate, `none` where it has none. -/
  working : Thunk (Option Working)

namespace Spec
variable (g : Spec)

/-- What the gear is called in a sentence. -/
def told : String := match g.kind with
  | .external => if g.double && g.angle ≠ 0 then "a herringbone gear" else if g.angle ≠ 0 then "a helical gear" else "a spur gear"
  | .ring _ => "a toothed ring"
  | .rack _ => "a rack"
  | .bevel _ => if g.angle ≠ 0 then "a spiral bevel gear" else "a bevel gear"
  | .worm _ => "a worm"
  | .wheel .. => "a worm wheel"

/-- The names of the faces of the gear, which stand after that of its feature: `gear1.flank.3.left`. `left` is the side towards the next
tooth. The root `k` lies between the tooth `k` and the next. All tips are the one face `tip`, but those of a worm, a wheel and a bevel gear also have
one name. A flank of several faces has a number after its name, from the tip inwards. The two halves of a herringbone gear are `lower` and
`upper`, after that. -/
def faceNames : List String :=
  let halves := if g.double && g.angle ≠ 0 then [".lower", ".upper"] else [""]
  let roots := if let .rack _ := g.kind then g.teeth - 1 else g.teeth
  let teeth := halves.flatMap fun h => (List.range roots).map (fun k => s!"root.{k + 1}{h}") ++
    (List.range g.teeth).flatMap fun k => [s!"flank.{k + 1}.left{h}", s!"flank.{k + 1}.right{h}"]
  let bore := if g.bore.isZero then [] else ["bore"]
  ["top", "bottom", "tip"] ++ (match g.kind with
    | .ring _ => ["outside"]
    | .rack _ => ["back", "start", "end"]
    | .bevel _ => ["large", "small"] ++ bore
    | _ => bore) ++ teeth

/-- The hand as a sign: 1 for right-handed, -1 for left-handed. -/
def sign : Rat := if g.hand == .right then 1 else -1

/-- The backlash for a module of 1, rounded, for the numbers that come from the rack. -/
def play : Rat := cut (Iv.ofSurd (g.backlash / g.module)).mid

/-- The backlash for a module of 1, enclosed. -/
def playWithin (n : Nat := Iv.bits) : Iv := quot (Iv.ofSurd g.backlash n) (Iv.ofSurd g.module n) n

/-- The angle between the axes of a bevel gear and its mate, in degrees, and else 0. -/
def shaft : Rat := if let .bevel a := g.kind then a else 0

/-- The section of the gear across its axis. The threads of a worm have straight sides in the section through its axis, where it has the module and the
pressure angle that are given. So its wheel has them in the section across its own axis. -/
def across (n : Nat := Iv.bits) : Across := match g.kind with
  | .worm _ | .wheel .. => .of g.pressure 0 n
  | _ => .of g.pressure g.angle n

/-- `g.known n` are these numbers to `n` bits. -/
def known (n : Nat := Iv.bits) : Known where
  start := .mk fun _ => (g.across n).start g.teeth (g.playWithin (n + 32)) g.shift n
  mateStart := .mk fun _ => match g.mate with
    | some m => (g.across n).start m.teeth (g.playWithin (n + 32)) m.shift n
    | none => ofRat 0
  working := .mk fun _ => g.mate.bind fun m =>
    if g.kind matches .ring _ then (g.across n).working (g.teeth - m.teeth) (g.shift - m.shift) n
    else if m.ring then none else (g.across n).working (g.teeth + m.teeth) (g.shift + m.shift) n

/-- `g.pointed x tall` is how far above the pitch circle, in modules, the teeth reach where they may reach `tall`. They end below that where they would
be narrower there than 1/5 of the module, to within a thousandth. -/
def pointed (x : Across) (tall : Rat) : Rat :=
  let c := cut x.cosHelix.mid
  let r := x.rack g.teeth g.play g.shift
  let wide := fun (h : Rat) => c / 10 ≤ { r with tip := h * c }.tipHalf
  if wide tall then tall else
    -- Each step halves the stretch in which the teeth get too narrow.
    ((List.range 10).foldl (init := (tall - 1, tall)) fun (lo, hi) _ => let m := (lo + hi) / 2; if wide m then (m, hi) else (lo, m)).1

/-- How far above the pitch circle the teeth of an external gear would reach if they could not be pointed, in modules: one module and the shift, less
what the distance to its mate is shorter than the two shifts together would make it, `x₁ + x₂ - (C - C₀) / m`. So the room between a tip and the root
of the other gear stays 1/4 of the module. Where the two shifts sum below 0, the rack that cuts the mate is nearer to its axis than this gear's
tips allow for, and they end where the flank of the mate begins: at most at `√(r_b² + (C sin α' - l)²)` from the axis (`Across.start`). -/
def tall (x : Across) (n : Nat := Iv.bits) (k : Known := g.known n) : Iv :=
  let full := ofRat (above + g.shift)
  match g.mate with
    | some ⟨z, s, false⟩ =>
      let sum := g.shift + s
      match k.working.get with
      | some w =>
        let tall := full - (ofRat sum - (w.distance - quot (ofRat ((g.teeth + z : Nat) / 2)) x.cosHelix n)).larger (ofRat 0)
        if sum ≥ 0 then tall else
          let r := quot (ofRat (g.teeth / 2)) x.cosHelix n
          tall.smaller (x.farthest g.teeth k.mateStart.get w n - r)
      | none => full
    | _ => full

/-- The height above the pitch circle, in modules, at which teeth with a shift end that would be pointed if they were `tall`, and `none` where they
would not be. It is one rational number, whatever number of bits other sizes are taken to, and is by definition where such teeth end. `k` are the
numbers to `Iv.bits`. -/
def blunt (k : Known := g.known) : Option Rat :=
  if g.shift ≤ 0 then none else
    let x := g.across
    let tall := (g.tall x (k := k)).mid
    let most := g.pointed x tall
    if most < tall then some most else none

/-- How far above the pitch circle the teeth of an external gear reach, in modules: `tall`, or less for teeth that would be pointed (`blunt`). -/
def reach (x : Across) (n : Nat := Iv.bits) (k : Known := g.known n) : Iv := match g.blunt (if n = Iv.bits then k else g.known) with
  | some h => ofRat h
  | none => g.tall x n k

/-- Whether `n` bits tell if the gear and its mate can run without play at some distance. -/
def mateTold (x : Across) (n : Nat := Iv.bits) : Bool := match g.kind, g.mate with
  | .external, some ⟨z, s, false⟩ => g.shift + s = 0 || (x.workingInv (g.teeth + z) (g.shift + s) n).signOf.isSome
  | .ring _, some m => g.shift = m.shift || g.teeth ≤ m.teeth || (x.workingInv (g.teeth - m.teeth) (g.shift - m.shift) n).signOf.isSome
  | _, _ => true

/-- Half the angle that a tooth takes up on the pitch circle, where the rack that would cut it is moved out by `s`, with its share of the play taken off. -/
def halfTooth (x : Across) (s : Rat) (n : Nat := Iv.bits) : Iv :=
  quot (Iv.mul (Iv.piTo n) (ofRat (1 / 2)) n + Iv.mul x.square (ofRat (2 * s)) n) (ofRat g.teeth) n -
    quot (quot (Iv.ofSurd (g.backlash / 4) n) (Iv.ofSurd g.module n) n) (quot (ofRat (g.teeth / 2)) x.cosHelix n) n

/-- Half the angle that a tooth of a ring takes up at the distance `r` from the axis, in modules, which is not below its base circle. -/
def ringTooth (x : Across) (r : Iv) (n : Nat := Iv.bits) : Iv :=
  let base := Iv.mul (quot (ofRat (g.teeth / 2)) x.cosHelix n) x.cos n
  g.halfTooth x (-g.shift) n + involuteAngle (quot ((r * r - base * base).sqrtOfSquare n) base n) n - involuteAngle x.tan n

/-- How wide the spaces of a ring are at the distance `r` from the axis, in modules. -/
def ringSpace (x : Across) (r : Iv) (n : Nat := Iv.bits) : Iv :=
  Iv.mul (ofRat 2 * r) (quot (Iv.piTo n) (ofRat g.teeth) n - g.ringTooth x r n) n

/-- The root circle of a ring 5/4 outside of the pitch circle and the shift, in modules. -/
def ringFull (x : Across) (n : Nat := Iv.bits) : Iv := quot (ofRat (g.teeth / 2)) x.cosHelix n + ofRat (below + g.shift)

/-- The gear that runs in a ring with the mate `m`, with the ring's numbers for what both share. -/
def pinion (m : Mate) : Spec := { g with kind := .external, teeth := m.teeth, shift := m.shift, mate := some ⟨g.teeth, g.shift, true⟩ }

/-- The circle 1/4 of the module outside of the tips of the mate of a ring, in modules. -/
def ringNear (x : Across) (n : Nat := Iv.bits) (k : Known := g.known n) : Option Iv := do
  let m ← g.mate
  let w ← k.working.get
  return w.distance + quot (ofRat (m.teeth / 2)) x.cosHelix n + (g.pinion m).reach x n + ofRat (below - above)

/-- Whether the roots of a ring are on `ringNear`: where a space would be narrower than `leastSpace` on `ringFull`, and `ringNear` is nearer. This compares
middles of enclosures, always at `Iv.bits`, so it does not depend on the number of bits for the sizes. `near` is `ringNear` to that many. -/
def ringShallow (near : Option Iv := g.ringNear g.across) : Bool :=
  let x := g.across
  let full := g.ringFull x
  near.any fun near => (g.ringSpace x full).mid < leastSpace && near.mid < full.mid

/-- The root circle of a ring, in modules: 5/4 outside of the pitch circle and the shift. Where a space would be narrower there than `leastSpace`, it
ends 1/4 of the module outside of the tips of the mate, if that is nearer (`ringShallow`). -/
def ringRoot (x : Across) (n : Nat := Iv.bits) (k : Known := g.known n) : Iv :=
  match g.ringNear x n k with
  | some near => if g.ringShallow (if n = Iv.bits then some near else g.ringNear g.across) then near else g.ringFull x n
  | none => g.ringFull x n

/-- `g.scaled x n` is `x` modules as a length. -/
def scaled (x : Iv) (n : Nat := Iv.bits) : Iv := Iv.mul (Iv.ofSurd g.module n) x n

/-- The sizes of an external gear, a ring or a worm wheel. It is `none` for other types, and where `n` bits do not tell the pitch radius from 0 or
whether the gear can run with its mate. The radii are `m z / (2 cos β)` for the pitch circle, `cos αₜ`
times this for the base circle, and those of the tips and the roots 1 module above and 5/4 below, moved by the shift. The tips of a ring are shorter
where they would reach below the foot of its mate's flank: they are no nearer to the axis than `√(r_b² + (C sin α' + l)²)`, where that flank begins
at `l` on the line of contact (`Across.start`). Its roots are nearer to the axis where its spaces would close (`ringRoot`). `k` are the numbers
`g.known n`, where they are at hand. -/
def round (n : Nat := Iv.bits) (k : Known := g.known n) : Option Round :=
  let x := g.across n
  let r := quot (ofRat (g.teeth / 2)) x.cosHelix n
  let base := Iv.mul r x.cos n
  let twist := fun (slope : Iv) => quot (Iv.mul slope (ofRat g.sign) n) (g.scaled r n) n
  let half := fun (s : Rat) => g.halfTooth x s n
  let made := fun (tip root half slope : Iv) => some
    ({ across := x, module := g.scaled (quot (ofRat 1) x.cosHelix n) n, pitch := g.scaled r n, base := g.scaled base n, tip := g.scaled tip n,
       root := g.scaled root n, half, twist := twist slope } : Round)
  if g.teeth = 0 || g.module.sign ≤ 0 || (g.scaled r n).lo ≤ 0 || !g.mateTold x n then none else
  match g.kind with
  | .external => made (r + g.reach x n k) (r - ofRat (below - g.shift)) (half g.shift) x.tanHelix
  | .ring _ =>
    let tip := r - ofRat (above - g.shift)
    let tip := match g.mate with
      | some _ => match k.working.get with
        | some w =>
          let line := x.clear k.mateStart.get w n
          tip.larger ((base * base + line * line).sqrtOfSquare n)
        | none => tip
      | none => tip
    made tip (g.ringRoot x n k) (half (-g.shift)) x.tanHelix
  | .wheel starts across => made (r + ofRat above) (r - ofRat below) (half 0) (Iv.ofSurd (g.module * Surd.ofRat starts / across) n)
  | _ => none

/-- By how much the tips of a gear or a ring are cut for its mate, as a length to about twenty places: how much farther its teeth would reach if it were
made for none, and 0 where they would reach no farther. It is `none` where `round` is. Where the teeth would be pointed without the mate it is known to
within a thousandth of the module (`pointed`). -/
def cutForMate : Option Rat := do
  let s ← g.round
  let t ← { g with mate := none }.round
  let more := if g.kind matches .ring _ then s.tip - t.tip else t.tip - s.tip
  return if more.signOf == some 1 then cut more.mid else 0

/-- The sizes of a rack, and nothing for other types. Along the rack the pitch is `π m / cos β`. -/
def flat (n : Nat := Iv.bits) : Option Flat :=
  let x := g.across n
  let pitch := g.scaled (quot (Iv.piTo n) x.cosHelix n) n
  match g.kind with
  | .rack _ => some
    { pitch, tip := g.scaled (ofRat above) n, root := g.scaled (ofRat (-below)) n, slope := x.tan
      half := Iv.mul pitch (ofRat (1 / 4)) n - quot (Iv.ofSurd (g.backlash / 4) n) (ofRat 1) n
      lean := Iv.mul x.tanHelix (ofRat (-g.sign)) n }
  | _ => none

/-- `coneOf z z' shaft n` is the angle from the axis of a bevel gear of `z` teeth to its pitch cone, where its mate has `z'` teeth and the axes meet at
the angle `shaft`: `tan δ = sin Σ / (z' / z + cos Σ)`. It is `none` where it is not below a quarter turn. -/
def coneOf (z z' : Nat) (shaft : Rat) (n : Nat := Iv.bits) : Option Iv :=
  let (s, c) := (radians shaft n).sinCos n
  let below := ofRat (z' / z) + c
  if z = 0 || below.lo ≤ 0 then none else some ((quot s below n).arctan n)

/-- The sizes of a bevel gear, and nothing for other types or where the teeth of its mate are not given. At the large end the tips are 1 module above
the pitch cone and the roots 5/4 below it, square to that cone. -/
def cone (n : Nat := Iv.bits) : Option Cone := do
  let .bevel shaft := g.kind | none
  let mate ← g.mate
  if g.module.sign ≤ 0 then none else
  let pitch ← coneOf g.teeth mate.teeth shaft n
  let (s, _) := pitch.sinCos n
  let x := g.across n
  let r := ofRat (g.teeth / 2)
  let far := quot r s n
  let base := Iv.mul s x.cos n
  return { pitch, across := x, distance := g.scaled far n
           base := (quot base ((ofRat 1 - base * base).sqrtOfSquare n) n).arctan n
           tip := pitch + (quot (ofRat above) far n).arctan n
           root := pitch - (quot (ofRat below) far n).arctan n
           half := quot (Iv.mul (Iv.piTo n) (ofRat (1 / 2)) n) (ofRat g.teeth) n - quot (Iv.ofSurd (g.backlash / 4) n) (g.scaled r n) n
           spiral := Iv.mul (quot x.tanHelix s n) (ofRat g.sign) n }

/-- `g.flattened z pitch` is the spur gear that the teeth of a bevel gear of `z` teeth with the pitch cone `pitch` are like at its large end, where the module of
the gear is measured across the axis: it has `z / cos δ` teeth, and the pressure angle there. -/
def flattened (z : Nat) (pitch : Iv) : Spec :=
  let x := g.across
  { teeth := (quot (ofRat z) (pitch.sinCos).2).lo.floor.toNat, module := g.module, width := 1, backlash := g.backlash,
    pressure := cut (quot (x.angle * ofRat 180) (Iv.piTo Iv.bits)).mid }

/-- The sizes of a worm, and nothing for other types. A thread goes `π m` along the axis for each start in one turn. -/
def screw (n : Nat := Iv.bits) : Option Screw := match g.kind with
  | .worm across =>
    let r := Iv.ofSurd (across / 2) n
    let pitch := g.scaled (Iv.piTo n) n
    some { pitch := r, tip := r + g.scaled (ofRat above) n, root := r - g.scaled (ofRat below) n
           lead := Iv.mul pitch (ofRat (g.sign * g.teeth)) n
           slope := Iv.ofSurd (g.module * Surd.ofRat g.teeth / across) n
           half := Iv.mul pitch (ofRat (1 / 4)) n - Iv.ofSurd (g.backlash / 4) n }
  | _ => none

/-! ### Contact -/

/-- Where the flank of a gear begins and ends on the line of contact, from the foot of the perpendicular from the axis, for a module of 1 across the
axis: at the distance `R` from the axis this is `√(R² - r_b²)`. `sizes` are those of the gear, where they are at hand. -/
def flankWithin (n : Nat := Iv.bits) (k : Known := g.known n) (sizes : Option Round := g.round n k) : Option (Iv × Iv) := do
  let s ← sizes
  let along := fun (r : Iv) => let (r, b) := (quot r s.module n, quot s.base s.module n); (r * r - b * b).sqrtOfSquare n
  match g.kind with
  | .ring _ => return (along s.tip, along s.root)
  | _ => return (k.start.get, along s.tip)

/-- The middles of `flankWithin`, to about twenty places. -/
def flank (k : Known := g.known) (sizes : Option Round := g.round (k := k)) : Option (Rat × Rat) :=
  (g.flankWithin (k := k) (sizes := sizes)).map fun (a, b) => (cut a.mid, cut b.mid)

/-- How many teeth of `g` and `h` are in contact on average in a section across their axes, where the pair runs as `w` tells, for two external gears, a
gear and a ring, or a gear and a rack. The numbers of a rack are not used. `one` and `two` are the flanks of the gears, where they are at hand. -/
def ratio (g h : Spec) (w : Option Working) (one : Option (Rat × Rat) := g.flank) (two : Thunk (Option (Rat × Rat)) := .mk fun _ => h.flank) :
    Option Rat := do
  let (low, high) ← one
  let x := g.across
  let c := cut x.cosHelix.mid
  let step := 2 * quarterTurn * x.cos.mid
  match h.kind, w with
  | .external, some w =>
    let (low', high') ← two.get
    let long := (Iv.mul w.distance w.sin Iv.bits).mid * c
    return (min high (long - low') - max low (long - high')) / step
  | .ring _, some w =>
    let (low', high') ← two.get
    let long := (Iv.mul w.distance w.sin Iv.bits).mid * c
    return (min high (high' - long) - max low (low' - long)) / step
  | _, _ =>
    -- The tips of a rack, or of a worm in the section through its axis, are 1 module below its pitch line, which the shift moves out.
    let s := x.sin.mid
    return (high - max low (g.teeth / 2 * s + (g.shift - above) * c / s)) / step

/-! ### Refusals -/

/-- `g.checked` is `g` where a gear with these numbers can be made and run, and else the reason why it cannot, which names the number and tells what
would fit. `k` are the numbers `g.known`, and `sizes` the sizes `g.round`, where they are at hand. -/
def checked (k : Known := g.known) (sizes : Thunk (Option Round) := .mk fun _ => g.round (k := k)) : Res Spec := do
  if g.module.sign ≤ 0 then refuse .invalid s!"{g.told} with the module {g.module}: it has to be above 0" [.number g.module]
  if g.width.sign ≤ 0 then
    let what := if let .worm _ := g.kind then "length" else "width"
    refuse .invalid s!"{g.told} of the {what} {g.width}: it has to be above 0" [.number g.width]
  if g.pressure < 14 || 30 < g.pressure then
    refuse .invalid s!"a pressure angle of {g.pressure} degrees: gears are made with 14 to 30, most with 20" [.number (.ofRat g.pressure)]
  if g.backlash.sign < 0 then refuse .invalid s!"a backlash of {g.backlash}: below 0 the teeth would jam" [.number g.backlash]
  if g.bore.sign < 0 then refuse .invalid s!"a bore of the diameter {g.bore}: it cannot be below 0" [.number g.bore]
  if g.angle < 0 || 45 < g.angle then
    refuse .invalid (s!"an angle of {g.angle} degrees between the teeth and the axis: 0 to 45 are made; " ++
      "the hand tells which way the teeth wind") [.number (.ofRat g.angle)]
  if g.teeth > mostTeeth then
    refuse .unsupported s!"{g.told} of {g.teeth} teeth: up to {mostTeeth} are made" [.number (.ofRat g.teeth)]
  if g.double && g.angle = 0 then refuse .invalid "teeth in two mirrored halves have to be at an angle to the axis; 25 degrees fits" [.number 0]
  -- A tooth with straight sides is `π / 2 - play / 2 - 2 tan α` wide at its tip, and is to be at least 1/5 wide there, as in `Rack.runs`.
  let most := 2 * quarterTurn - 4 * (Across.of g.pressure 0).tan.mid - 2 / 5
  if most < g.play then
    refuse .invalid s!"a backlash of {g.backlash}: above about {Iv.decimalOf (g.scaled (ofRat most)).lo 3} the teeth would be pointed" [.number g.backlash]
  -- Then two gears with this backlash turn by less than half a pitch to each side. This asks for certainty, where the limit above takes a rounded number.
  if (Iv.piTo Iv.bits).lo * (Iv.ofSurd g.module).lo ≤ (Iv.ofSurd g.backlash).hi then
    refuse .undecided s!"it is not told that a backlash of {g.backlash} is below the pitch of the teeth" [.number g.backlash]
  match g.kind with
  | .external => external g k sizes
  | .ring outer => inside g outer k sizes
  | .rack under =>
    if g.teeth = 0 then refuse .invalid "a rack of 0 teeth: it has to have at least 1" [.number 0]
    if under.sign ≤ 0 then
      refuse .invalid s!"a rack with the height {under} under its teeth: it has to be above 0" [.number under]
    unmoved g
    unless g.bore.isZero do refuse .invalid s!"a bore of the diameter {g.bore} in a rack, which has no axis; give 0" [.number g.bore]
  | .bevel shaft => conical g shaft
  | .worm across =>
    if g.teeth = 0 then refuse .invalid "a worm of 0 starts: it has to have at least 1" [.number 0]
    straight g
    unmoved g
    let most := across - g.module * Surd.ofRat (2 * below)
    if most.sign ≤ 0 then
      let least := g.module * Surd.ofRat (2 * below)
      refuse .invalid s!"a worm of the pitch diameter {across}: nothing is left inside its threads; it has to be above {least}" [.number across]
    bored g most
  | .wheel starts across =>
    if starts = 0 then refuse .invalid "a wheel for a worm of 0 starts: it has to have at least 1" [.number 0]
    if across.sign ≤ 0 then
      refuse .invalid s!"a wheel for a worm of the pitch diameter {across}: it has to be above 0" [.number across]
    straight g
    unmoved g
    let least := (g.across).least
    if g.teeth < least then
      refuse .invalid (s!"a worm wheel of {g.teeth} teeth: with a pressure angle of {g.pressure} degrees the worm would cut away too much of so few " ++
        s!"teeth; {least} fits") [.number (.ofRat least)]
    bored g (g.module * Surd.ofRat (g.teeth - 2 * below))
  return g
where
  /-- A type without profile shift. -/
  unmoved (g : Spec) : Res Unit := do
    unless g.shift = 0 do
      refuse .invalid s!"{g.told} with a profile shift of {shown g.shift}: only gears and rings on a cylinder have one; give 0" [.number (.ofRat g.shift)]
  /-- A type whose teeth have no angle of their own. -/
  straight (g : Spec) : Res Unit := do
    unless g.angle = 0 do
      refuse .invalid s!"{g.told} with an angle of {g.angle} degrees: it follows from the starts and the pitch diameter of the worm; give 0"
        [.number (.ofRat g.angle)]
  /-- A bore below the diameter `most` of the root circle. -/
  bored (g : Spec) (most : Surd) : Res Unit := do
    unless g.bore.lt most do
      refuse .invalid s!"a bore of the diameter {g.bore}: it has to be below that of the root circle, {most}" [.number g.bore]
  external (g : Spec) (k : Known) (sizes : Thunk (Option Round)) : Res Unit := do
    let x := g.across
    if g.teeth < fewestTeeth then
      refuse .invalid s!"a gear of {g.teeth} teeth: too few of them would be in contact; {fewestTeeth} fits" [.number (.ofRat fewestTeeth)]
    let clears := x.clears g.teeth
    -- The least number of teeth takes a long search, so it is looked for only where it is told.
    if g.shift < clears && !x.enough g.teeth then
      let least := x.least (first := max 5 (g.teeth + 1))
      refuse .invalid (s!"a gear of {g.teeth} teeth with a profile shift of {shown g.shift}: with a pressure angle of {g.pressure} degrees so much of so few " ++
        s!"teeth is cut away in the root that they do not run evenly; a shift of {shown clears} fits, or {least} teeth") [.number (.ofRat clears)]
    if g.shift < -1 || 1 < g.shift then
      refuse .invalid s!"a profile shift of {shown g.shift} modules: -1 to 1 are made" [.number (.ofRat g.shift)]
    let c := cut x.cosHelix.mid
    if g.shift ≤ 0 && (x.rack g.teeth 0 g.shift).tipHalf < c / 10 then
      let least := x.least
      refuse .invalid (s!"a gear of {g.teeth} teeth with a pressure angle of {g.pressure} degrees and a profile shift of {shown g.shift}: its teeth " ++
        s!"would be pointed; {least} teeth fit, or a smaller pressure angle") [.number (.ofRat least), .number (.ofRat g.pressure)]
    if g.shift ≤ 0 && (x.rack g.teeth g.play g.shift).tipHalf < c / 10 then
      refuse .invalid s!"a backlash of {g.backlash}: the teeth would be pointed" [.number g.backlash]
    match g.ratio { g with kind := .rack 1 } none (g.flank k sizes.get) with
    | some e => if e < 1 then
        refuse .invalid (s!"a gear of {g.teeth} teeth with a profile shift of {shown g.shift} and a backlash of {g.backlash}: less than one tooth would be " ++
          "in contact on average with a rack, and every gear made here has to run with one; take a shift nearer to 0, less backlash or more teeth") [.number (.ofRat g.shift), .number g.backlash]
    | none => pure ()
    let some s := sizes.get | refuse .undecided "the sizes of the gear are not found"
    unless (Iv.ofSurd (g.bore / 2)).hi < s.root.lo do
      refuse .invalid s!"a bore of the diameter {g.bore}: it has to be below that of the root circle, about {Iv.decimalOf (2 * s.root.lo) 3}" [.number g.bore]
  inside (g : Spec) (outer : Surd) (k : Known) (sizes : Thunk (Option Round)) : Res Unit := do
    unless g.bore.isZero do refuse .invalid s!"a bore of the diameter {g.bore} in a ring, which is open inside; give 0" [.number g.bore]
    let some m := g.mate
      | refuse .invalid "a toothed ring needs the number of teeth of the gear that runs in it, since its tips are cut to suit that"
    if m.ring then refuse .invalid "a toothed ring that runs with another ring: only an external gear fits into it"
    if m.teeth < fewestTeeth then
      refuse .invalid s!"a toothed ring for a gear of {m.teeth} teeth: {fewestTeeth} fits" [.number (.ofRat fewestTeeth)]
    if g.teeth ≤ m.teeth then
      refuse .invalid s!"a toothed ring of {g.teeth} teeth for a gear of {m.teeth}: it has to have more than that" [.number (.ofRat g.teeth)]
    if g.shift < -1 || 1 < g.shift then
      refuse .invalid s!"a profile shift of {shown g.shift} modules: -1 to 1 are made" [.number (.ofRat g.shift)]
    if k.working.get.isNone then
      refuse .invalid s!"a toothed ring with a profile shift of {shown g.shift} for a gear with {shown m.shift}: they do not run at any distance; give both the same"
        [.number (.ofRat g.shift), .number (.ofRat m.shift)]
    let some s := sizes.get | refuse .undecided "the sizes of the ring are not found"
    unless s.tip.hi < s.root.lo do
      refuse .invalid s!"a toothed ring of {g.teeth} teeth for a gear of {m.teeth}: nothing is left of its teeth; take more teeth"
        [.number (.ofRat g.teeth)]
    let x := g.across
    if (g.ringSpace x (g.ringRoot x (k := k))).mid < leastSpace then
      refuse .invalid (s!"a toothed ring of {g.teeth} teeth for a gear of {m.teeth}, with a pressure angle of {g.pressure} degrees and a profile shift of " ++
        s!"{shown g.shift}: its spaces would close at their roots, or be narrower than 1/20 of the module; take more teeth, a smaller pressure angle or a smaller shift")
        [.number (.ofRat g.teeth), .number (.ofRat g.pressure), .number (.ofRat g.shift)]
    let tip := quot s.tip (Iv.ofSurd g.module)
    if (2 * tip.mid) * (g.ringTooth x tip).mid < 1 / 5 then
      refuse .invalid (s!"a toothed ring of {g.teeth} teeth with a profile shift of {shown g.shift} and a backlash of {g.backlash}: its teeth would be pointed; " ++
        "take a smaller shift or less backlash") [.number (.ofRat g.shift), .number g.backlash]
    unless s.root.hi < (Iv.ofSurd (outer / 2)).lo do
      refuse .invalid s!"a toothed ring of the outer diameter {outer}: it has to be above that of its root circle, about {
        Iv.decimalOf (2 * s.root.hi + 1 / 1000) 3}" [.number outer]
  conical (g : Spec) (shaft : Rat) : Res Unit := do
    unmoved g
    if g.double then refuse .invalid "a bevel gear with teeth in two mirrored halves: they are made straight or spiral" []
    if shaft ≤ 0 || 180 ≤ shaft then
      refuse .invalid s!"a bevel gear for an angle of {shaft} degrees between the axes: it has to be above 0 and below 180; 90 is usual" [.number (.ofRat shaft)]
    let some m := g.mate
      | refuse .invalid "a bevel gear needs the number of teeth of the gear that it runs with, since that gives its cone"
    if m.teeth > mostTeeth then
      refuse .unsupported s!"a bevel gear for one of {m.teeth} teeth: up to {mostTeeth} are made" [.number (.ofRat m.teeth)]
    if g.teeth < fewestTeeth || m.teeth < fewestTeeth then
      refuse .invalid s!"bevel gears of {g.teeth} and {m.teeth} teeth: {fewestTeeth} is the least that is made" [.number (.ofRat fewestTeeth)]
    let (some one, some two) := (coneOf g.teeth m.teeth shaft, coneOf m.teeth g.teeth shaft)
      | refuse .invalid (s!"bevel gears of {g.teeth} and {m.teeth} teeth with {shaft} degrees between the axes: one of them would have its teeth inside; " ++
          "take a smaller angle or numbers of teeth nearer to each other") [.number (.ofRat shaft)]
    let tan := g.across.tan.mid
    let told := s!"with a pressure angle of {g.pressure} degrees and a spiral angle of {g.angle}"
    -- The space of a rack at its root, `π / 2 - 5/2 tan αₜ` wide.
    if quarterTurn - 2 * below * tan < leastSpace then
      refuse .invalid s!"a bevel gear {told}: its spaces would close at their roots, or be narrower than 1/20 of the module; take a smaller angle" [.number (.ofRat g.pressure), .number (.ofRat g.angle)]
    let across := (g.flattened g.teeth one).across
    for (z, d) in [(g.teeth, one), (m.teeth, two)] do
      let like := fun (z : Nat) => (g.flattened z d).teeth
      if !across.enough (like z) then
        let least := across.least (first := max 5 (like z + 1))
        let fit := ((List.range (least + 1)).find? fun k => z ≤ k && least ≤ like k).getD least
        refuse .invalid (s!"a bevel gear of {z} teeth: {told} too few of them would be in contact; " ++
          s!"about {fit} fit") [.number (.ofRat fit)]
      let flat := g.flattened z d
      if (flat.across.rack flat.teeth g.play).tipHalf < 1 / 10 then
        refuse .invalid s!"a backlash of {g.backlash}: the teeth of a bevel gear of {z} would be pointed" [.number g.backlash]
    let some s := g.cone | refuse .undecided "the cones of the gear are not found"
    let width := Iv.ofSurd g.width
    unless width.hi < s.distance.lo do
      refuse .invalid (s!"a bevel gear of the width {g.width}: its teeth would reach the point where the axes meet, {Iv.decimalOf s.distance.lo 3} from the " ++
        s!"large end; a third of that, {Iv.decimalOf (s.distance.lo / 3) 3}, is usual") [.number g.width]
    -- The root circle at the small end.
    let most := 2 * (Iv.mul (s.distance - width) (s.root.sinCos).1 Iv.bits).lo
    unless (Iv.ofSurd g.bore).hi < most do
      refuse .invalid (s!"a bore of the diameter {g.bore}: it has to be below that of the root circle at the small end, about " ++
        s!"{Iv.decimalOf most 3}") [.number g.bore]

/-! ### Pairs -/

/-- Where the second gear of a pair stands, and how the two run. -/
structure Place where
  /-- The distance between the axes, or from the axis of a gear to the pitch line of a rack. It is 0 for bevel gears, whose axes meet. -/
  distance : Iv
  /-- How many teeth are in contact on average, with the overlap of teeth at an angle, which for a spiral bevel gear is that along its spiral. For bevel gears the
  rest is that of the flat gears that their teeth are like at the large end (`Spec.flattened`). -/
  contact : Rat
  /-- The frame in which the second gear stands. Its directions are of length 1 and square to each other exactly. They are turned from the right ones by
  less than `2 ^ -40`, and its origin is as near for a unit of the length 1. -/
  seat : Loft.Seat
deriving Repr, Inhabited

/-- `seated o i j k turn` is the frame at `o` that is turned about `k` by `turn` degrees from `i` towards `j`. -/
def seated (o : Rat × Rat × Rat) (i j k : Rat × Rat × Rat) (turn : Rat) : Loft.Seat :=
  let (c, s) := turning (turn - 360 * (turn / 360).floor) (mkRat 1 (2 ^ 40))
  let of := fun (v : Rat × Rat × Rat) => vec (.ofRat v.1) (.ofRat v.2.1) (.ofRat v.2.2)
  let mix := fun (a b : Rat) => of (a * i.1 + b * j.1, a * i.2.1 + b * j.2.1, a * i.2.2 + b * j.2.2)
  { o := of o, i := mix c s, j := mix (-s) c, k := of k }

/-- Whether the teeth of `g` are on a cylinder, outside or inside. -/
def isRound : Bool := g.kind matches .external | .ring _

/-- Whether `g` is made for `h`, with the same play and the same section. Then what `g.known` has of the mate of `g` is what `h.known` has of `h`. -/
def madeFor (g h : Spec) : Bool :=
  g.isRound && h.isRound && g.mate == some ⟨h.teeth, h.shift, h.kind matches .ring _⟩ && g.pressure = h.pressure && g.angle = h.angle && g.module == h.module &&
    g.backlash == h.backlash

/-- How two gears on parallel axes run, of which one may be a ring. -/
def running (g h : Spec) : Option Working := match g.kind, h.kind with
  | .ring _, _ => (g.across).working (g.teeth - h.teeth) (g.shift - h.shift)
  | _, .ring _ => (g.across).working (h.teeth - g.teeth) (h.shift - g.shift)
  | _, _ => (g.across).working (g.teeth + h.teeth) (g.shift + h.shift)

/-- `g.knownFor h k start w` are the numbers `k` of `g`, with those that it shares with `h` where it is made for it: `start` is where the flank of `h`
begins, and `w` is how the two run. A gear does not ask how it runs in a ring. -/
def knownFor (h : Spec) (k : Known) (start : Thunk Iv) (w : Thunk (Option Working)) : Known :=
  if !g.madeFor h then k else if h.kind matches .ring _ then { k with mateStart := start } else { k with mateStart := start, working := w }

/-- `g.meets h` is where `h` stands in mesh with `g`, which stands as told at the head of this file, or the reason why the two do not fit. A second gear
stands on the side of `+x`, a ring about its gear on that of `-x`, and a gear stands above a rack, on the side of `+y`. The first
tooth of a gear goes into a space of the other. -/
def meets (g h : Spec) : Res Place := do
  -- What the numbers of both gears have in common is found once.
  let w : Thunk (Option Working) := .mk fun _ => g.running h
  let (a, b) := (g.known, h.known)
  let (a, b) := (g.knownFor h a b.start w, h.knownFor g b a.start w)
  let s : Thunk (Option Round) := .mk fun _ => g.round (k := a)
  let t : Thunk (Option Round) := .mk fun _ => h.round (k := b)
  let _ ← g.checked a s
  let _ ← h.checked b t
  unless g.module == h.module do
    refuse .invalid s!"gears of the modules {g.module} and {h.module} do not fit: both have to have one module" [.number g.module, .number h.module]
  unless g.pressure = h.pressure do
    refuse .invalid s!"gears with the pressure angles {g.pressure} and {h.pressure} do not fit: both have to have the same"
      [.number (.ofRat g.pressure), .number (.ofRat h.pressure)]
  match g.kind, h.kind with
  | .external, .external => apart g h a b s t w
  | .external, .ring _ => within g h a b s t w true
  | .ring _, .external => within h g b a t s w false
  | .external, .rack _ => along g h a s true
  | .rack _, .external => along h g b t false
  | .bevel a, .bevel b => conical g h a b
  | .worm across, .wheel starts across' => crossed g h across starts across' true
  | .wheel starts across', .worm across => crossed h g across starts across' false
  | _, _ => refuse .invalid s!"{g.told} and {h.told} do not run together"
where
  short (x : Rat) : Rat := cut x 60
  /-- Whether the angles of the teeth fit: `same` tells whether both have to have the same hand. -/
  angles (g h : Spec) (same : Bool) : Res Unit := do
    unless g.angle = h.angle do
      refuse .invalid s!"teeth at {g.angle} and {h.angle} degrees do not fit: both have to have the same angle"
        [.number (.ofRat g.angle), .number (.ofRat h.angle)]
    unless g.double == h.double do refuse .invalid "teeth in two mirrored halves fit only others of that kind"
    unless g.angle = 0 || (g.hand == h.hand) == same do
      refuse .invalid (if same then s!"{g.told} and {h.told} with different hands do not fit: both have to have the same"
        else s!"{g.told} and {h.told} with one hand do not fit: one has to be right-handed and the other left-handed")
  /-- The lower end of `h` where the middles of two herringbone gears are at one height. -/
  low (g h : Spec) : Rat := if g.double then short (Iv.ofSurd ((g.width - h.width) / 2)).mid else 0
  /-- How far teeth that go `lean` along for each unit of height, a length or an angle, come short of their place in a gear that stands at the height `up`.
  Both halves of a herringbone gear lack the same. -/
  late (lean : Iv) (up : Rat) : Iv := Iv.mul lean (ofRat up) Iv.bits
  /-- An angle in degrees. -/
  degrees (a : Iv) : Rat := short (quot (a * ofRat 180) (Iv.piTo Iv.bits)).mid
  /-- The contact ratio with the overlap `b sin β / (π m)` of the common width `b`, or half of it for a herringbone gear. `one` and `two` are
  the flanks. -/
  evenly (g h : Spec) (w : Option Working) (one : Option (Rat × Rat)) (two : Thunk (Option (Rat × Rat))) : Res Rat := do
    let some e := g.ratio h w one two | refuse .undecided "how many teeth are in contact is not found"
    let wide := min (Iv.ofSurd g.width).mid (Iv.ofSurd h.width).mid
    let x := g.across
    let over_ := wide * (x.tanHelix.mid * x.cosHelix.mid) / (2 * quarterTurn * (Iv.ofSurd g.module).mid)
    lasting g h e (if g.double then over_ / 2 else over_)
  /-- The contact ratio `e` of a section across the axes with the overlap `more` of teeth at an angle. Where the teeth do not touch in a section, `e` is not above
  0, and then they touch nowhere, however long they are: every section is like the others, but turned. -/
  lasting (g h : Spec) (e more : Rat) : Res Rat := do
    if e ≤ 0 then
      let slant := if g.angle = 0 then "" else ", and the angle of the teeth cannot make up for that"
      let near := if h.kind matches .ring _ then "each other" else "0"
      refuse .invalid (s!"{g.told} of {g.teeth} teeth and {h.told} of {h.teeth} with the profile shifts {shown g.shift} and {shown h.shift}: their teeth " ++
        s!"do not reach each other in any section across the axes{slant}; take shifts nearer to {near}, or more teeth")
        [.number (.ofRat g.shift), .number (.ofRat h.shift), .number (.ofRat g.teeth), .number (.ofRat h.teeth)]
    let e := cut (e + more)
    if e < 1 then
      refuse .invalid (s!"{g.told} of {g.teeth} teeth and {h.told} of {h.teeth}: only {Iv.decimalOf e 2} teeth would be in contact on average, " ++
        "and it takes 1 for an even motion; take more teeth") [.number (.ofRat g.teeth), .number (.ofRat h.teeth)]
    return e
  apart (g h : Spec) (k k' : Known) (sizes sizes' : Thunk (Option Round)) (w : Thunk (Option Working)) : Res Place := do
    angles g h false
    let some w := w.get
      | refuse .invalid s!"gears with the profile shifts {shown g.shift} and {shown h.shift}: their teeth would be too thin to touch at any distance"
          [.number (.ofRat g.shift), .number (.ofRat h.shift)]
    let (some s, some t) := (sizes.get, sizes'.get) | refuse .undecided "the sizes of the gears are not found"
    let far := g.scaled w.distance
    let free := g.scaled (ofRat (below - above))
    -- The flank of the second one begins there for its own play.
    for (a, b, one, two, start) in [(s, t, g, h, k'.start), (t, s, h, g, k.start)] do
      let deep := g.shift + h.shift < 0 &&
        (a.tip - g.scaled ((g.across).farthest one.teeth start.get w)).signOf == some 1
      if deep || (a.tip + b.root + free - far).signOf == some 1 then
        refuse .invalid (s!"the tips of the gear of {one.teeth} teeth reach too far into the other: make it for a mate of {two.teeth} teeth " ++
          s!"with the profile shift {shown two.shift}, so that they are cut to suit it") [.number (.ofRat two.teeth), .number (.ofRat two.shift)]
    let e ← evenly g h (some w) (g.flank k sizes.get) (.mk fun _ => h.flank k' sizes'.get)
    return ⟨far, e, seated (short far.mid, 0, low g h) (1, 0, 0) (0, 1, 0) (0, 0, 1) (180 + 180 / h.teeth + degrees (late t.twist (low g h)))⟩
  /-- The gear `g` in the ring `h`, where the ring is the second one if `last`. -/
  within (g h : Spec) (k k' : Known) (sizes sizes' : Thunk (Option Round)) (w : Thunk (Option Working)) (last : Bool) : Res Place := do
    angles g h true
    if h.teeth ≤ g.teeth then
      refuse .invalid s!"a gear of {g.teeth} teeth in a ring of {h.teeth}: the ring has to have more" [.number (.ofRat g.teeth), .number (.ofRat h.teeth)]
    let some w := w.get
      | refuse .invalid s!"a gear with the profile shift {shown g.shift} in a ring with {shown h.shift}: they do not run at any distance; give both the same"
          [.number (.ofRat g.shift), .number (.ofRat h.shift)]
    let (some s, some t) := (sizes.get, sizes'.get) | refuse .undecided "the sizes of the gears are not found"
    let far := g.scaled w.distance
    let line := g.scaled ((g.across).clear k.start.get w)
    if (t.base * t.base + line * line - t.tip * t.tip).signOf == some 1 then
      refuse .invalid (s!"the tips of the ring reach below the flanks of a gear of {g.teeth} teeth: make the ring for a mate of {g.teeth} teeth " ++
        s!"with the profile shift {shown g.shift} and the same backlash") [.number (.ofRat g.teeth), .number (.ofRat g.shift)]
    -- The next two are refused unless it is certain that there is room. Neither has equal sides for gears that are made for each other.
    unless (far + s.tip).hi < t.root.lo do
      refuse .invalid s!"the tips of the gear of {g.teeth} teeth reach into the roots of the ring; give both the same profile shift"
        [.number (.ofRat g.shift), .number (.ofRat h.shift)]
    -- Where the circles of the tips cross, the tip of the gear has to have left the space before the ring's tip gets there.
    let tan := fun (r b : Iv) => quot ((r * r - b * b).sqrtOfSquare) b
    let working := involuteAngle w.tan
    let one := (quot (t.tip * t.tip - s.tip * s.tip - far * far) (ofRat 2 * far * s.tip)).arccos + involuteAngle (tan s.tip s.base) - working
    let two := (quot (far * far + t.tip * t.tip - s.tip * s.tip) (ofRat 2 * far * t.tip)).arccos + involuteAngle (tan t.tip t.base) - working
    unless two.hi < (one * ofRat (g.teeth / h.teeth)).lo do
      refuse .invalid (s!"a gear of {g.teeth} teeth in a ring of {h.teeth}: their tips would run into each other beside the place of contact; " ++
        "take a ring with more teeth or a gear with fewer") [.number (.ofRat g.teeth), .number (.ofRat h.teeth)]
    let e ← evenly g h (some w) (g.flank k sizes.get) (.mk fun _ => h.flank k' sizes'.get)
    let at_ := if last then -short far.mid else short far.mid
    let up := if last then low g h else low h g
    return ⟨far, e, seated (at_, 0, up) (1, 0, 0) (0, 1, 0) (0, 0, 1)
      (180 / (if last then h.teeth else g.teeth) + degrees (late (if last then t else s).twist up))⟩
  /-- The gear `g` on the rack `h`, where the rack is the second one if `last`. -/
  along (g h : Spec) (k : Known) (sizes : Thunk (Option Round)) (last : Bool) : Res Place := do
    angles g h false
    let (some s, some t) := (sizes.get, h.flat) | refuse .undecided "the sizes of the gear and the rack are not found"
    let far := s.pitch + g.scaled (ofRat g.shift)
    let e ← evenly g h none (g.flank k sizes.get) (.pure none)
    -- The space of the rack that is nearest to its middle.
    let space := if h.teeth % 2 = 0 then 0 else short (t.pitch.mid / 2)
    let (d, up) := (short far.mid, if last then low g h else low h g)
    return ⟨far, e, if last then seated (d, short (late t.lean up).mid - space, up) (0, 1, 0) (-1, 0, 0) (0, 0, 1) 0
      else seated (space, d, up) (0, -1, 0) (1, 0, 0) (0, 0, 1) (degrees (late s.twist up))⟩
  conical (g h : Spec) (a b : Rat) : Res Place := do
    unless a = b do
      refuse .invalid s!"bevel gears for {a} and {b} degrees between the axes do not fit: both have to have one angle" [.number (.ofRat a), .number (.ofRat b)]
    for (one, two) in [(g, h), (h, g)] do
      if let some m := one.mate then unless m.teeth = two.teeth do
        refuse .invalid s!"a bevel gear made for a mate of {m.teeth} teeth does not fit one of {two.teeth}: their cones differ"
          [.number (.ofRat m.teeth), .number (.ofRat two.teeth)]
    angles g h false
    unless g.angle = 0 || g.width == h.width do
      refuse .invalid s!"spiral bevel gears of the widths {g.width} and {h.width} do not fit: both have to have one width" [.number g.width, .number h.width]
    let (some s, some t) := (g.cone, h.cone) | refuse .undecided "the cones of the gears are not found"
    let (one, two) := (g.flattened g.teeth s.pitch, g.flattened h.teeth t.pitch)
    let some e := one.ratio two ((one.across).working (one.teeth + two.teeth) 0) | refuse .undecided "how many teeth are in contact is not found"
    -- Between its ends a tooth turns by `spiral · ln (ρ / ρ')`, and `ln q` is the inverse hyperbolic cosine of `(q + 1 / q) / 2`.
    let small := s.distance - Iv.ofSurd g.width
    let long := Iv.acosh (quot (s.distance * s.distance + small * small) (ofRat 2 * s.distance * small)) Iv.bits
    let over_ := if g.angle = 0 then 0 else g.teeth * s.spiral.mid.abs * long.mid / (4 * quarterTurn)
    let e ← lasting g h e over_
    let (c, si) := turning a (mkRat 1 (2 ^ 40))
    return ⟨ofRat 0, e, seated (0, 0, 0) (c, 0, -si) (0, 1, 0) (si, 0, c) (180 + 180 / h.teeth)⟩
  /-- The worm `g` and the wheel `h`, where the wheel is the second one if `last`. -/
  crossed (g h : Spec) (across : Surd) (starts : Nat) (across' : Surd) (last : Bool) : Res Place := do
    unless g.teeth = starts && across == across' do
      refuse .invalid (s!"a wheel for a worm of {starts} starts and the pitch diameter {across'} does not fit one of {g.teeth} and {across}: " ++
        "both have to have the same") [.number (.ofRat starts), .number across', .number (.ofRat g.teeth), .number across]
    unless g.hand == h.hand do refuse .invalid "a worm and a wheel with different hands do not fit: both have to have the same"
    let far := Iv.ofSurd (across / 2 + g.module * Surd.ofRat (h.teeth / 2))
    let some e := h.ratio g none | refuse .undecided "how many teeth are in contact is not found"
    let (l, w) := ((Iv.ofSurd (g.width / 2)).mid, (Iv.ofSurd (h.width / 2)).mid)
    let d := short far.mid
    return ⟨far, cut e, if last then seated (d, -short w, short l) (-1, 0, 0) (0, 0, 1) (0, 1, 0) (180 / h.teeth)
      else seated (d, -short l, short w) (-1, 0, 0) (0, 0, 1) (0, 1, 0) (180 / g.teeth)⟩

end Spec
end Gear
end LeanKernel
