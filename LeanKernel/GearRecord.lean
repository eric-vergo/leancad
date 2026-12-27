import LeanKernel.Surd

/-!
# The record of a gear

In this file we define the one record that holds the numbers of a gear of any type, as they are given, and the names of its faces. What the numbers
mean, where the gear stands, and which numbers are refused is told in `LeanKernel/GearSpec.lean`.

## Main definitions

* `LeanKernel.Gear.Spec`: the numbers of a gear.
* `LeanKernel.Gear.Spec.faceNames`: the names of its faces.
* `LeanKernel.Approx.Hand`: which way teeth or a thread wind.

## Tags

gear, helical, herringbone, ring gear, rack, bevel gear, worm, face name
-/

namespace LeanKernel

namespace Approx

/-- Which way a thread winds: a right-handed one goes away from who turns it clockwise. -/
inductive Hand where
  | right
  | left
deriving BEq, DecidableEq, Repr, Inhabited

end Approx

namespace Gear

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
head of `LeanKernel/GearSpec.lean`. -/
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

end Spec
end Gear
end LeanKernel
