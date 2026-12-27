import LeanKernel.Feature
import LeanKernel.Ops

/-!
# Spur gears

In this file we define external spur gears with straight teeth, given by their module.

The space between two teeth is the one that a rack cuts as the gear rolls along it. The flank is an involute of a circle, which the kernel does
not have, so it is replaced by arcs through points of it, as many as keep it within a stated distance (`Gear.Rack.side`). The root is one arc
through the ends of the two flanks and the lowest point that the rack reaches. A gear is a cylinder with these spaces cut out of it. It is an
ordinary solid, marked as rounded, with the distance in its remarks.

With `m` for the module and `z` for the number of teeth, the pitch circle has the diameter `m z`, the tip circle `m (z + 2)` and the root
circle `m (z - 5 / 2)`. Two gears of one module and one pressure angle mesh where their axes are `m (z₁ + z₂) / 2` apart.

## Main definitions

* `LeanKernel.Gear.spur`: a spur gear, with a bore, and with its teeth thinner for some play.
* `LeanKernel.Gear.leastTeeth`: the smallest number of teeth for a pressure angle.
* `LeanKernel.Gear.Rack`: the rack that cuts a gear, for a module of 1.

## Tags

gear, spur gear, involute, module, rack, undercut
-/

namespace LeanKernel.Gear
open Solid

/-- A point of the plane with rational coordinates. -/
abbrev Q2 : Type := Rat × Rat

/-- `cut x` is `x` to about twenty places, below it. -/
def cut (x : Rat) (bits : Nat := 64) : Rat := mkRat (x * (2 ^ bits : Nat)).floor (2 ^ bits)

/-- `root x` is the square root of `x`, to about eighteen places, and 0 below 0. -/
def root (x : Rat) : Rat := if x ≤ 0 then 0 else Iv.sqrtLo x 64

/-- Half of the circle's number, to about thirty places. -/
def quarterTurn : Rat := (Iv.pi.lo + Iv.pi.hi) / 4

/-- `turning a near` is a rotation with rational cosine and sine, by `a` degrees to within `near`, in radians. Quarter turns are exact. The
numbers are as short as that allows. -/
def turning (a near : Rat) : Q2 :=
  let quarters := (a / 90).floor
  let rest := a - 90 * quarters
  let (s, c) := sinCos (quarterTurn * rest / 180)
  let (t, off) := (s / c, near / 2)
  let t := if t ≤ off then 0 else simplest 60 (t - off) (t + off)
  let (c, s) := ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
  match quarters % 4 with
  | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)

/-- The rack that cuts a gear of `teeth` teeth, for a module of 1. Its teeth have straight sides at the pressure angle and a round corner. They
reach 5/4 into the gear from its pitch circle, or less by the profile shift. Points of a space of the gear are given with the middle of the space on the `y` axis. The curves
are those of the side at `x > 0`; the other side is its mirror image. -/
structure Rack where
  teeth : Nat
  /-- The pressure angle in radians, with its sine and cosine. -/
  angle : Rat
  sin : Rat
  cos : Rat
  /-- Half the width of a tooth of the rack at the pitch line. -/
  half : Rat
  /-- The radius of the round corner. -/
  round : Rat
  /-- The centre of the round corner, from the middle of the tooth and from the pitch line. -/
  corner : Q2
  /-- How far the gear's teeth reach above its pitch circle. -/
  tip : Rat := 1

namespace Rack
variable (r : Rack)

/-- The radius of the pitch circle. -/
def pitch : Rat := r.teeth / 2

/-- `Rack.set teeth angle sin cos play shift above below` is the rack for gears of `teeth` teeth with the pressure angle `angle`, in radians, whose
sine and cosine are given. Two gears that it cuts have the play `play` along the pitch circle. The rack is moved out from the gear's axis by
`shift`. Its teeth would reach `below` into the gear, and those of the gear `above` out of it, where it is not moved. The round corner is as
large as it can be where a gear's tip needs the rack to be straight as far as `above` below its middle line, and where a flat is left between the
two corners. -/
def set (teeth : Nat) (angle sin cos play : Rat) (shift : Rat := 0) (above : Rat := 1) (below : Rat := 5 / 4) : Rack :=
  let half := quarterTurn / 2 + play / 4 - shift * sin / cos
  let low := half - (below - shift) * sin / cos
  -- The tangent of half the angle between the side and the end of the tooth.
  let t := cos / (1 + sin)
  let round := cut (min ((below - above) / (1 - sin)) (19 / 20 * low / t))
  { teeth, angle, sin, cos, half := cut half, round, corner := (cut (low - round * t), round - (below - shift)), tip := above + shift }

/-- `Rack.of teeth angle play` is the rack for gears of `teeth` teeth with the pressure angle `angle`, in degrees, that is not moved
(`Rack.set`). -/
def of (teeth : Nat) (angle play : Rat) : Rack :=
  let angle := cut (quarterTurn * angle / 90)
  let (s, c) := sinCos angle
  set teeth angle (cut s) (cut c) play

/-- `r.rolled x y f` is the point `x` beside the pitch point and `y` above it, in the plane of the gear, once this has rolled on by the angle `f`. -/
def rolled (x y f : Rat) : Q2 :=
  let (s, c) := sinCos f
  let y := r.pitch + y
  (cut (x * c + y * s), cut (y * c - x * s))

/-- `r.flank y` is the point of the involute that the rack's side cuts at the height `y` over the pitch line. -/
def flank (y : Rat) : Q2 :=
  r.rolled (-(y * r.cos / r.sin)) y (cut ((r.half + y * r.sin / r.cos + y * r.cos / r.sin) / r.pitch))

/-- `r.fillet b` is the point of the root that the rack's round corner cuts with the point of it whose normal is at the angle `b`, in radians, below
the pitch line: from the pressure angle, next to the flank, to a quarter turn, on the root circle. -/
def fillet (b : Rat) : Q2 :=
  let (s, c) := sinCos b
  let (x, y) := (r.corner.1 + r.round * c, r.corner.2 - r.round * s)
  let across := cut (-(y * c / s))
  r.rolled across y (cut ((x - across) / r.pitch))

/-- `r.heightAt d` is the height at which the rack's side cuts the point of the flank with the distance from the axis whose square is `d`. -/
def heightAt (d : Rat) : Rat :=
  let s := r.sin * r.sin
  cut (s * (root (r.pitch * r.pitch - (r.pitch * r.pitch - d) / s) - r.pitch))

/-- The height at which the rack's side cuts the tip of the flank. -/
def top : Rat := r.heightAt ((r.pitch + r.tip) * (r.pitch + r.tip))

/-- Where the flank ends in the root: the height at which the rack cuts that point, and the angle of the point of the round corner that cuts it.
Where the rack reaches below the foot of the involute, its corner cuts some of the flank off again, and the two curves cross. -/
def foot : Rat × Rat :=
  let y := r.corner.2 - r.round * r.sin
  if y ≥ -(r.pitch * r.sin * r.sin) then (y, r.angle) else
  let base := (r.pitch * r.cos) * (r.pitch * r.cos)
  -- Whether the corner bounds the tooth at the angle `b`: below the foot of the involute it does.
  let takes := fun (b : Rat) =>
    let p := r.fillet b
    let d := p.1 * p.1 + p.2 * p.2
    if d < base then true else
      let q := r.flank (r.heightAt d)
      q.1 * p.2 < p.1 * q.2
  -- We go from the pressure angle on, where the corner cuts farthest out, to the first point of the crossing.
  let at_ := fun (i : Nat) => r.angle + (quarterTurn - r.angle) * i / 256
  let b := match (List.range 257).find? fun i => takes (at_ i) with
    | none | some 0 => r.angle
    | some (i + 1) => ((List.range 40).foldl (init := (at_ i, at_ (i + 1))) fun (lo, hi) _ =>
      let b := cut ((lo + hi) / 2)
      if takes b then (lo, b) else (b, hi)).2
  let p := r.fillet b
  (r.heightAt (p.1 * p.1 + p.2 * p.2), b)

/-- How many teeth are in contact on average where the gear meshes with one of the same number of teeth. -/
def contact : Rat := 2 * min (-r.foot.1) r.top / (r.sin * r.cos * 2 * quarterTurn)

/-- Half the width of a tooth at the tip, as the sine of its angle at the axis times the radius. -/
def tipHalf : Rat :=
  let (s, c) := sinCos (2 * quarterTurn / r.teeth)
  let (x, y) := r.flank r.top
  s * y - c * x

end Rack

/-- Whether a gear that the rack `r` cuts runs evenly with one like it (`fits`), where `wide` is the module across a tooth. -/
def Rack.runs (r : Rack) (wide : Rat := 1) : Bool := 11 / 10 ≤ r.contact && wide / 10 ≤ r.tipHalf

/-- `fits teeth angle` is whether a gear of `teeth` teeth with the pressure angle `angle` runs evenly with one like it: at least 11 teeth in 10 are in
contact on average, and a tooth is at least 1/5 of the module wide at the tip. -/
def fits (teeth : Nat) (angle : Rat) : Bool :=
  (Rack.of teeth angle 0).runs

/-- `leastTeeth angle` is the smallest number of teeth for the pressure angle `angle`, in degrees. -/
def leastTeeth (angle : Rat) : Nat := ((List.range 60).find? fun z => 5 ≤ z && fits z angle).getD 60

/-! ### Circles in the place of a curve -/

/-- `onCircle radius p near` is a rational point on the circle about 0, in the direction of `p` to within `near`, in radians. Here `p` is above
the `x` axis and at `x ≥ 0`, and about as far from 0 as the circle. -/
def onCircle (radius : Rat) (p : Q2) (near : Rat) : Q2 :=
  let t := p.1 / (radius + p.2)
  let off := near / 2
  let t := if t ≤ off then 0 else simplest 60 (t - off) (t + off)
  (radius * 2 * t / (1 + t * t), radius * (1 - t * t) / (1 + t * t))

/-- A circle, with the square of its radius. -/
structure Circle where
  centre : Q2
  square : Rat

/-- `c.off p` is how far the point `p` is outside the circle `c`, for a point close to it. -/
def Circle.off (c : Circle) (p : Q2) : Rat :=
  let (x, y) := (p.1 - c.centre.1, p.2 - c.centre.2)
  let r := root c.square
  let d := root (x * x + y * y)
  d - r

/-- `c.holds p` is whether the circle `c` has the point `p` inside. -/
def Circle.holds (c : Circle) (p : Q2) : Bool :=
  let (x, y) := (p.1 - c.centre.1, p.2 - c.centre.2)
  x * x + y * y < c.square

/-- `circle p q near` is a circle through `p` and `q`, and nearly through `near`, or nothing where the three are on one line. Its centre has short
numbers. -/
def circle (p q near : Q2) : Option Circle :=
  let mid : Q2 := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  let up : Q2 := (p.2 - q.2, q.1 - p.1)
  let (x, y) := (near.1 - mid.1, near.2 - mid.2)
  -- The centre is `mid + k up`, as far from `near` as from `p`.
  let side := 2 * (x * up.1 + y * up.2)
  if side = 0 then none else
  let k := (x * x + y * y - (up.1 * up.1 + up.2 * up.2) / 4) / side
  let size := k.abs
  let k' := if size = 0 then 0 else simplest 60 (size * (1 - 1 / 5000)) (size * (1 + 1 / 5000))
  let k := if k < 0 then -k' else k'
  let centre : Q2 := (mid.1 + k * up.1, mid.2 + k * up.2)
  let (x, y) := (p.1 - centre.1, p.2 - centre.2)
  some ⟨centre, x * x + y * y⟩

/-- One side of a space between two teeth, for a module of 1, from the tip to the root. In the ring between the first two of `radii` about the axis
the flank is on the first of the circles `flank`, and so on. Inside the last of them the space is the inside of the circle `root`. -/
structure Side where
  radii : List Rat
  flank : List Circle
  root : Circle
  /-- How far the involute is from the circles of the flank. -/
  off : Rat

/-- `r.near within` is the angle, in radians, by which a point at the tip may be turned so that it moves by 1/20 of `within`. -/
def Rack.near (r : Rack) (within : Rat) : Rat := within / (20 * (r.pitch + 1))

/-- `r.side within` is the side of a space that the rack `r` cuts. As many circles are taken for the flank as keep 16 points of the involute on
each of them within `within`, at most 12. The root is one circle, through the ends of the two flanks and the lowest point that the rack cuts. It
stays within about 1/10 of the curve that the rack's round corner cuts, and leaves no more there for the tip of another gear to meet. -/
def Rack.side (r : Rack) (within : Rat) : Option Side := (List.range 12).findSome? fun n => do
  let (bottom, top) := (r.foot.1, r.top)
  let joints := (List.range (n + 2)).map fun (i : Nat) =>
    -- The radius of a joint is a short number, and the joint the point of the involute there.
    let p := r.flank (top - (top - bottom) * i / (n + 1 : Nat))
    let radius := if i = 0 then r.pitch + 1 else cut (root (p.1 * p.1 + p.2 * p.2)) 10
    let y := if i = 0 then top else r.heightAt (radius * radius)
    (y, radius, onCircle radius (r.flank y) (r.near within))
  let rings := joints.zip (joints.drop 1)
  let flank ← rings.mapM fun ((y, _, p), (z, _, q)) => circle p q (r.flank ((y + z) / 2))
  let off : List Rat := (flank.zip rings).flatMap fun (c, (y, _), (z, _)) => (List.range 17).map fun (j : Nat) =>
    (c.off (r.flank (y + (z - y) * j / 16))).abs
  let off := off.foldl max 0
  if off > within then none else
  let (_, _, x, y) ← joints.getLast?
  let low := r.pitch - 5 / 4
  -- The circle with its middle on the `y` axis through `(0, low)` and `(x, y)`.
  let radius := (x * x + (y - low) * (y - low)) / (2 * (y - low))
  return ⟨joints.map (·.2.1), flank, ⟨(0, low + radius), radius * radius⟩, off⟩

/-- `r.reach side` is how far into the teeth beside a space its two walls are set, as a share of half the angle from one space to the next. Beyond a
wall nothing is cut away, and between a wall and the flank there has to be the inside of the flank's circles alone. -/
def Rack.reach (r : Rack) (side : Side) : Option Rat := ([1, 7 / 8, 3 / 4, 5 / 8] : List Rat).find? fun share =>
  let (s, c) := sinCos (2 * quarterTurn / r.teeth * share)
  let rings := (side.radii.zip (side.radii.drop 1)).zip side.flank
  rings.all fun ((a, b), circle) => circle.holds (a * s, a * c) && circle.holds (b * s, b * c)

/-! ### Gears -/

/-- `gathered teeth space between` is all the spaces `space k`, for `k` below `teeth`, in one solid. Where some that follow each other lie in
less than half a turn, they are kept between the first wall of the first and the last wall of the last of them, `between a b`. This takes nothing
from them, and a point that is elsewhere is told not to be in any of them from two planes. -/
def gathered (teeth : Nat) (space : Nat → Solid) (between : Nat → Nat → Solid) : Solid := go teeth 0 teeth
where
  go : Nat → Nat → Nat → Solid
    | 0, a, n => unions ((List.range n).map fun k => space (a + k))
    | fuel + 1, a, n =>
      if n ≤ 1 then unions ((List.range n).map fun k => space (a + k)) else
      let both := go fuel a (n / 2) ∪ go fuel (a + n / 2) (n - n / 2)
      if 2 * n < teeth then between a (a + n - 1) ∩ both else both

/-- `fitting module teeth width bore pressure backlash beside` is the pressure angle and the play for a module of 1, where a gear with these
numbers can be made and run, and else the reason it cannot. -/
def fitting (module : Surd) (teeth : Nat) (width bore pressure backlash : Surd) (beside : Nat) : Res (Rat × Rat) := do
  let told := fun (x : Surd) => let i := Iv.ofSurd x; (i.lo + i.hi) / 2
  if module.sign ≤ 0 then refuse .invalid s!"a gear with the module {module}: it has to be above 0" [.number module]
  if width.sign ≤ 0 then refuse .invalid s!"a gear of the width {width}: it has to be above 0" [.number width]
  if pressure.lt 14 || Surd.lt 30 pressure then
    refuse .invalid s!"a pressure angle of {pressure} degrees: gears are made with 14 to 30, most with 20" [.number pressure]
  if backlash.sign < 0 then refuse .invalid s!"a backlash of {backlash}: below 0 the teeth would jam" [.number backlash]
  let angle := told pressure
  let least := if fits teeth angle && (beside = 0 || fits beside angle) then 0 else leastTeeth angle
  for n in [teeth, beside] do
    if n < least && (n = teeth || n > 0) then
      refuse .invalid (s!"a gear of {n} teeth: with a pressure angle of {pressure} degrees so much of so few teeth is cut away in the root, " ++
        s!"or at the tip, that they do not run evenly; {least} fits") [.number (Surd.ofRat least)]
  if teeth > 200 then refuse .unsupported s!"a gear of {teeth} teeth: up to 200 are made" [.number (Surd.ofRat teeth)]
  if bore.sign < 0 || !(bore / module).lt (Surd.ofRat (teeth - 5 / 2)) then
    let most := module * Surd.ofRat (teeth - 5 / 2)
    refuse .invalid s!"a bore of the diameter {bore}: it has to be below that of the root circle, {most}" [.number bore]
  let play := cut (told (backlash / module))
  if (Rack.of teeth angle play).tipHalf < 1 / 10 then
    refuse .invalid s!"a backlash of {backlash}: the teeth would be pointed" [.number backlash]
  return (angle, play)

/-- `spur module teeth width` is a spur gear with straight teeth: its axis is the `z` axis, it stands on `z = 0`, and the middle of its first tooth is
on `+x`. `module` is the pitch circle's diameter over the number of teeth. The teeth reach one module above the pitch circle and 5/4 below
it, and each space between them ends in one round.

`bore` is the diameter of a hole along the axis, 0 for none. `pressure` is the pressure angle in degrees, from 14 to 30. `backlash` is the play
along the pitch circle between two gears made with the same one: each gives half of it. Two gears with the same module and pressure angle run
together where their axes are `module * (z₁ + z₂) / 2` apart. With `beside := z₁` the gear stands in that place, on `+x`, beside a gear of `z₁`
teeth on the `z` axis and in mesh with it.

The flanks are arcs, within `within` of the involute in the unit of the other numbers, 0.005 unless it is given. This is measured, at 17 points
along each arc, and each space is turned to its place to within 1/20 of `within` at the tip. So the gear is marked as rounded, and its remarks
tell the distance. The arc in the root is within about 1/10 of the module of the rack's own curve, and leaves room for the tips of any other
gear. With few teeth the rack cuts into the foot of the flank, as it does where gears are cut. A gear is refused, with the smallest number of
teeth, where that or a pointed tooth would leave less than 11 teeth in 10 in contact with a gear like it.

The faces are `top`, `bottom`, `bore`, `tip`, which is one face for all teeth, `root.3` between the teeth 3 and 4, and `flank.3.left.1` and so on
from the tip inwards, `left` being the side towards the next tooth. -/
def spur (module : Surd) (teeth : Nat) (width : Surd) (bore : Surd := 0) (pressure : Surd := 20) (backlash : Surd := 0) (beside : Nat := 0)
    (within : Rat := 1 / 200) (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "spur" do
  let (angle, play) ← fitting module teeth width bore pressure backlash beside
  let r := Rack.of teeth angle play
  let size := (Iv.ofSurd module).hi
  let near := r.near (within / size)
  let some side := r.side (19 / 20 * within / size)
    | refuse .undecided s!"arcs do not follow the flank as closely as {within}; allow it to be farther off" [.number (Surd.ofRat within)]
  let some share := r.reach side
    | refuse .unsupported "the arcs of the flanks do not cover the teeth; allow them to be farther from the flank or nearer to it"
  let x₀ : Surd := if beside = 0 then 0 else module * Surd.ofRat ((teeth + beside : Nat) / 2)
  let ends := [(Surf.plane (vec 0 0 1) width, false), (Surf.plane (vec 0 0 (-1)) 0, false)]
  let round := fun (c : P2) (square : Surd) => Surf.cyl (vec c.1 c.2 0) (vec 0 0 1) square
  let about := fun (radius : Rat) => round (x₀, 0) (module * module * Surd.ofRat (radius * radius))
  let called := fun (names : List String) (sides : List (Surf × Bool)) (box : Option Box) =>
    note { sides := (sides.zip (names ++ ["top", "bottom"])).map fun ((t, _), n) => (t, [s!"{name}.{n}"]), named := true } (prim sides box)
  -- A box about the points `l`, given for a module of 1 from the gear's axis.
  let boxed := fun (l : List Q2) => joinBoxes <| l.map fun p =>
    let at_ := fun (z : Surd) => Box.point (vec (x₀ + module * Surd.ofRat p.1) (module * Surd.ofRat p.2) z)
    (at_ 0).join (at_ width)
  let step := (360 / teeth : Rat)
  let first := if beside = 0 then step / 2 else 180
  -- A wall of the space `k`, a plane through the axis with the space on its inner side.
  let wall := fun (k : Nat) (way : Rat) =>
    let (c, s) := turning (first + step * k + way * share * step / 2) near
    let n := vec (Surd.ofRat (-way * s)) (Surd.ofRat (way * c)) 0
    (Surf.plane n (n.dot (vec x₀ 0 0)), false)
  let space := fun (k : Nat) =>
    let angle := first + step * k
    let (c, s) := turning angle near
    let next := if k + 1 = teeth then 1 else k + 2
    let place := fun (x y : Rat) => ((y * c + x * s, y * s - x * c) : Q2)
    let at_ := fun (p : Circle) (x : Rat) =>
      let q := place (x * p.centre.1) p.centre.2
      round (x₀ + module * Surd.ofRat q.1, module * Surd.ofRat q.2) (module * module * Surd.ofRat p.square)
    -- The corners of a stretch of the space, its outer ones so far out that the arc between them is within.
    let corners := fun (a b : Rat) => [((-1 : Rat), a * 5 / 4), (1, a * 5 / 4), (-1, b * 3 / 4), (1, b * 3 / 4)].map fun (way, radius) =>
      let (c, s) := turning (angle + way * step / 2) near
      ((radius * c, radius * s) : Q2)
    let rings := ((side.radii.zip (side.radii.drop 1)).zip side.flank).zipIdx.map fun (((a, b), circle), i) =>
      called ["wall", "wall", "tip", "ring", s!"flank.{k + 1}.left.{i + 1}", s!"flank.{next}.right.{i + 1}"]
        ([wall k (-1), wall k 1, (about a, false), (about b, true), (at_ circle 1, true), (at_ circle (-1), true)] ++ ends) (boxed (corners a b))
    let low := side.radii.getLast?.getD 0
    unions <| rings ++ [called [s!"root.{k + 1}", "ring"] ([(at_ side.root 0, false), (about low, false)] ++ ends)
      (boxed (corners low (r.pitch - 5 / 4)))]
  let tools := gathered teeth space fun a b => called ["wall", "wall"] [wall a (-1), wall b 1] none
  let blank := called ["tip"] ([(about (r.pitch + 1), false)] ++ ends) (some (tubeBox (vec x₀ 0 0) (vec x₀ 0 width) (vec 0 0 1)
    (module * Surd.ofRat (r.pitch + 1))))
  let blank := if bore.isZero then blank else blank \ called ["bore"] ([(round (x₀, 0) (bore * bore / 4), false)] ++ ends)
    (some (tubeBox (vec x₀ 0 0) (vec x₀ 0 width) (vec 0 0 1) (bore / 2)))
  -- The distance as a decimal, rounded up, with 1/20 of `within` for where the spaces are turned to.
  let off := side.off * size + within / 20
  let digits := toString (off * 1000000).ceil.toNat
  let off := if digits.length > 6 then Flat.showRat off.ceil else "0." ++ "".pushn '0' (6 - digits.length) ++ digits
  return note { mark := .rounded, remarks := [s!"the flanks of the teeth are arcs, within {off} of the involute"] } (blank \ tools)

end LeanKernel.Gear
