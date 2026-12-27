import LeanKernel.GearVolume
import LeanKernel.Net

/-!
# The surfaces of a gear

In this file we make the surfaces of an external gear with straight, helical or herringbone teeth, each with the name of its face. The section across the axis is
bounded by the involutes that the rack's straight sides leave, the curves that its round corners cut, and arcs of the tip and the root circle. The gear is
what that section sweeps as it goes up and turns evenly, one way or, for a herringbone gear, one way and back. So the surfaces meet along whole borders, and none
has to be intersected with another.

All of it is computed in floating point. The sizes are those of `Gear.Spec.round`, and the foot of the flank and the corner of the rack those of `Gear.Rack`.

## Main definitions

* `LeanKernel.Gear.Half`: one side of a tooth and of the space beside it.
* `LeanKernel.Gear.Sheet`: one surface.
* `LeanKernel.Gear.Spec.sheets`: the surfaces of a gear.

## Tags

gear, helical, herringbone, involute, trochoid, undercut, floating point
-/

namespace LeanKernel.Gear
open Net (Pt Skin pi)
open scoped FloatConst

/-- A point of a section across the axis by its distance from the axis, and its angle about it from the middle of a tooth or of a space. -/
structure Polar where
  far : Float
  angle : Float
deriving Inhabited

/-- Half a tooth of an external gear with half the space beside it, in floating point. The angles are above 0. The other half is the mirror image. -/
structure Half where
  /-- The angle from the middle of a tooth to that of the next space. -/
  step : Float
  base : Float
  tip : Float
  root : Float
  /-- The radius of the bore, or 0. -/
  bore : Float
  /-- Half the angle of a tooth on the base circle, if its flank went on so far. -/
  start : Float
  /-- The tangents of the pressure angle where the flank begins and where it ends at the tip. -/
  low : Float
  high : Float
  /-- The module across the axis, in which the numbers after it are given. -/
  module : Float
  pitch : Float
  /-- The centre of the rack's round corner from the middle of its tooth and from the pitch line, and the radius. -/
  across : Float
  up : Float
  round : Float
  /-- The normal of the round corner at the point that cuts the foot of the flank, as an angle below the pitch line. -/
  foot : Float

namespace Half
variable (h : Half)

/-- The point of the flank where the tangent of the pressure angle is `t`. -/
def flankAt (t : Float) : Polar := ⟨h.base * (1 + t * t).sqrt, h.start - (t - t.atan)⟩

/-- The point that the rack's round corner cuts with the point of it whose normal is at the angle `b` below the pitch line (`Rack.fillet`). -/
def filletAt (b : Float) : Polar :=
  let y := h.up - h.round * b.sin
  let x := -(y * b.cos / b.sin)
  let y := h.pitch + y
  ⟨h.module * (x * x + y * y).sqrt, h.step - (h.across + h.round * b.cos - x) / h.pitch - Float.atan2 x y⟩

/-- The flank from the tip on, for `u` from 0 to 1. -/
def flank (u : Float) : Polar := h.flankAt (if u == 1 then h.low else h.high + (h.low - h.high) * u)

/-- The curve from the flank to the root circle, for `u` from 0 to 1. -/
def fillet (u : Float) : Polar := h.filletAt (if u == 1 then pi / 2 else h.foot + (pi / 2 - h.foot) * u)

/-- Half the angle of the tooth at its foot on the root circle. -/
def bottom : Float := h.step - h.across / h.pitch

/-- About how far a point at the distance `r` from the axis and at the angle `a` from the middle of the nearest tooth is outside the gear without its ends. -/
def off (r a : Float) : Float :=
  if r ≤ h.root then max (r - h.root) (h.bore - r) else
    let t := (max 0 (r * r / (h.base * h.base) - 1)).sqrt
    -- Square to an involute, it is as far to the next one as along the base circle.
    if r ≥ (h.flankAt h.low).far then max (r - h.tip) (h.base * (a - (h.flankAt (min t h.high)).angle)) else
      let (lo, hi) := (List.range 53).foldl (init := (h.foot, pi / 2)) fun (lo, hi) _ =>
        let b := (lo + hi) / 2; if (h.filletAt b).far > r then (b, hi) else (lo, b)
      let b := (lo + hi) / 2
      -- The angle between the normal and the circle through the point.
      let y := h.up - h.round * b.sin
      let lean := b + Float.atan2 (y * b.cos / b.sin) (h.pitch + y)
      r * (a - (h.filletAt b).angle) * lean.cos.abs

end Half

/-- The numbers of half a tooth of an external gear. -/
def Spec.halfTooth (g : Spec) : Option Half := do
  let s ← g.round
  let x := s.across
  let r := x.rack g.teeth g.play g.shift
  let f := fun (x : Iv) => Rat.float x.mid
  let (y, b) := r.foot
  let q := f s.tip / f s.base
  return { step := pi / g.teeth.toFloat, base := f s.base, tip := f s.tip, root := f s.root, bore := g.bore.float / 2
           start := f (s.half + involuteAngle x.tan), low := Rat.float (x.tan.mid + y / (r.pitch * r.sin * r.cos)), high := ((q - 1) * (q + 1)).sqrt
           module := f s.module, pitch := Rat.float r.pitch, across := Rat.float r.corner.1, up := Rat.float r.corner.2, round := Rat.float r.round
           foot := Rat.float b }

/-- What a surface of a gear is made from. -/
inductive Part where
  /-- A flank or the curve below it, on the side `way`: 1 towards the next tooth, or -1. -/
  | flank (way : Float)
  | fillet (way : Float)
  /-- A stretch of a circle about the axis, of the radius `r`, to the angle `a` on both sides. -/
  | arc (r a : Float)
  /-- The part of an end between the flanks of a tooth, or between the curves below them. -/
  | tooth
  | neck
  /-- The part of an end from the bore to a tooth or a space, to the angle `a` on both sides. -/
  | under (a : Float)
  | floor (a : Float)

/-- A surface of a gear: the part `part` about the angle `middle`, between two heights, where the section is turned by `turn`. The two ends have one height.

An end is cut along curves from one side of a tooth to the other at one distance from the axis, which cross no side twice. The root circle touches the sides of the
tooth, so there the curves go farther and farther in between their ends, half way to the bore at the most. -/
structure Sheet where
  half : Half
  frame : Net.Frame
  part : Part
  middle : Float
  height : Float × Float
  turn : Float × Float

/-- The point of a surface for `u` and `v` from 0 to 1. On a wall `v` goes up. The surfaces of a gear share its numbers, and many threads look at them at once,
so `s` is borrowed: nothing is counted that all of them would have to write to. -/
def Sheet.at_ (s : @& Sheet) (u v : Float) : Pt :=
  let h := s.half
  let dip := (h.root - h.bore) / 2 * (4 * v * (1 - v))
  let wide := fun (a : Float) => a * (2 * v - 1)
  let within := fun (r : Float) => h.bore + (r - h.bore) * u
  let p : Polar := match s.part with
    | .flank way => let p := h.flank u; ⟨p.far, way * p.angle⟩
    | .fillet way => let p := h.fillet u; ⟨p.far, way * p.angle⟩
    | .arc r a => ⟨r, a * (2 * u - 1)⟩
    | .tooth => let p := h.flank u; ⟨p.far, wide p.angle⟩
    | .neck => let p := h.fillet u; ⟨p.far - u * dip, wide p.angle⟩
    | .under a => ⟨within (h.root - dip), wide a⟩
    | .floor a => ⟨within h.root, wide a⟩
  let a := s.middle + p.angle + s.turn.1 + (s.turn.2 - s.turn.1) * v
  s.frame.at_ (p.far * a.cos) (p.far * a.sin) (s.height.1 + (s.height.2 - s.height.1) * v)

/-- The surfaces of a gear in the frame `f`, each with the name of its face, about how far a point is outside of it, and whether the surfaces are its whole
boundary and no more. -/
def Spec.sheets (g : Spec) (f : Net.Frame) : Res (Array (String × Skin) × (Pt → Float) × Bool) := do
  let g ← g.checked
  let .external := g.kind | g.notMade
  let (some h, some s) := (g.halfTooth, g.round) | g.notMade
  let wide := g.width.float
  let twist := Rat.float s.twist.mid
  let double := g.double && g.angle ≠ 0
  -- How far the section at the height `z` is turned.
  let turn := fun (z : Float) => twist * (if double then min z (wide - z) else z)
  let foot := h.bottom
  let tip := (h.flank 0).angle
  let made := fun (form : Net.Form) (part : Part) (middle z₀ z₁ : Float) =>
    ({ at_ := ({ half := h, frame := f, part, middle, height := (z₀, z₁), turn := (turn z₀, turn z₁) } : Sheet).at_, form } : Skin)
  let round := fun (r : Float) => Net.Form.cyl f.o f.z r
  let halves := if double then #[(".lower", 0.0, wide / 2), (".upper", wide / 2, wide)] else #[("", 0.0, wide)]
  let mut out : Array (String × Skin) := #[]
  for (name, lo, hi) in halves do
    -- No surface goes round a whole turn, where it would meet itself.
    let n := max 1 ((turn hi - turn lo).abs / (7 / 4 * pi)).ceil.toUInt64.toNat
    for i in [0:n] do
      let z := fun (i : Nat) => if i = n then hi else lo + (hi - lo) * i.toFloat / n.toFloat
      for k in [0:g.teeth] do
        let tooth := 2 * k.toFloat * h.step; let space := tooth + h.step
        let wall := fun (form : Net.Form) (part : Part) (middle : Float) => made form part middle (z i) (z (i + 1))
        out := out ++ #[(s!"flank.{k + 1}.right{name}", wall .spline (.flank (-1)) tooth), ("tip", wall (round h.tip) (.arc h.tip tip) tooth),
          (s!"flank.{k + 1}.left{name}", wall .spline (.flank 1) tooth), (s!"root.{k + 1}{name}", wall .spline (.fillet 1) tooth),
          (s!"root.{k + 1}{name}", wall (round h.root) (.arc h.root (h.step - foot)) space),
          (s!"root.{k + 1}{name}", wall .spline (.fillet (-1)) (space + h.step))]
        if h.bore > 0 then
          out := out ++ #[("bore", wall (round h.bore) (.arc h.bore foot) tooth), ("bore", wall (round h.bore) (.arc h.bore (h.step - foot)) space)]
  for (name, z) in #[("bottom", 0.0), ("top", wide)] do
    let plane := Net.Form.plane (f.at_ 0 0 z) f.z
    for k in [0:g.teeth] do
      let tooth := 2 * k.toFloat * h.step
      out := out ++ #[(Part.tooth, tooth), (.neck, tooth), (.under foot, tooth), (.floor (h.step - foot), tooth + h.step)].map fun (part, middle) =>
        (name, made plane part middle z z)
  let side := fun (p : Pt) =>
    let p := f.back p
    let a := Float.atan2 p.y p.x - turn (max 0 (min wide p.z))
    let a := (a - 2 * h.step * (a / (2 * h.step)).round).abs
    max (h.off (p.x * p.x + p.y * p.y).sqrt a) (max (-p.z) (p.z - wide))
  return (out, side, true)

end LeanKernel.Gear
