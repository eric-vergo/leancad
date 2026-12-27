import LeanKernel.Setback

/-!
# Parts and bodies scaled, and made thicker or thinner all round

In this file we define two features that change the size of a whole part, or of bodies of it:

    def rod : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 20) 3
    def fitted : Res Solid := feature do (← rod).offsetBy (-1 / 10)
    def big : Res Solid := feature do (← fitted).scaledAbout 2 (vec 0 0 0)

A scale multiplies every distance from its centre by one factor. An offset moves every face along its normals by one distance, out of
the solid or into it, so a hole gets narrower where the part gets thicker. The faces then run on to each other, and edges stay
sharp (`Solid.setBack`), or, where it is asked for, the new solid is all points within the distance of the old one, so an outer edge
becomes a round (`Solid.grown`, `Solid.shrunk`). Faces and bodies keep their names.

## Main definitions

* `LeanKernel.Solid.scaledAbout`, `LeanKernel.Bodies.scaledAbout`: a part or bodies scaled about a point.
* `LeanKernel.Solid.offsetBy`, `LeanKernel.Bodies.offsetBy`: a part or bodies thicker or thinner all round.

## Tags

scale, size, offset, thicken, clearance, body
-/

namespace LeanKernel

/-- `s.scaledAbout k centre` is the part `s` scaled by the factor `k` about the point `centre`, which stays where it is. The factor is
above 0. -/
def Solid.scaledAbout (s : Solid) (k : Surd) (centre : P3 := vec 0 0 0) : Res Solid := do
  if k.sign ≤ 0 then
    refuse .invalid s!"a scale by {k}: the factor has to be above 0; a mirror gives the other hand" [.number k]
  (s.placed (centre - centre.smul k) (vec k 0 0) (vec 0 k 0) (vec 0 0 k)).calledAs "scaledAbout" "placed"

/-- The refusal `why` of a set-back as one of an offset, whose distance has the other sign: the amount that fits is negated. -/
private def fitsOut (why : Refusal) : Refusal := match why.operands.getLast? with
  | some (.number x) => { why.reworded (·.replace s!"; {x} fits" s!"; {-x} fits") with operands := why.operands.dropLast ++ [.number (-x)] }
  | _ => why

/-- `s.offsetBy t` is the solid `s` with every face moved out of it by `t`, so that it gets thicker, or into it where `t` is below 0. The
faces run on until they meet, so that edges stay sharp, and every face and edge is still there; where one would vanish, it is refused, with
an amount that fits if one is found. With `rounded` it is the set of points within `t` of `s`, so that outer edges and corners become rounds, or
for `t` below 0 of the points that far from its outside. It is no more exact than the boundaries that are read for it. -/
def Solid.offsetBy (s : Solid) (t : Surd) (rounded : Bool := false) : Res Solid :=
    Res.asked "offsetBy" s!"an offset of {t}" do
  if t.isZero then refuse .invalid "its distance is 0, so nothing moves" [.number t]
  let b ← Brep.make s
  let made ← if rounded then (if t.sign < 0 then s.shrunk (-t) else s.grown t) else
    ((s.setBack b b.sided (-t)).mapError fitsOut).map fun (made, mark) => made.withMark mark
  if t.sign < 0 && (← (Body.of "" made).isEmpty) then
    refuse .invalid "nothing would be left of the part: it is thinner than twice the distance everywhere" [.number t]
  return made.withMark b.exactness

namespace Bodies

/-- `b.scaledAbout k centre only` is `b` with the bodies that `only` names, or all of them where it names none, scaled by `k` about the one
point `centre` (`Solid.scaledAbout`). -/
def scaledAbout (b : Bodies) (k : Surd) (centre : P3 := vec 0 0 0) (only : List String := []) : Res Bodies :=
  b.onEach (if only.isEmpty then b.names else only) (·.scaledAbout k centre)

/-- `b.offsetBy t only` is `b` with the bodies that `only` names, or all of them where it names none, made thicker by `t`, or thinner where `t` is
below 0 (`Solid.offsetBy`). Bodies that touched have some volume in common afterwards where they got thicker (`Bodies.overlaps`). -/
def offsetBy (b : Bodies) (t : Surd) (only : List String := []) (rounded : Bool := false) : Res Bodies :=
  b.onEach (if only.isEmpty then b.names else only) (·.offsetBy t rounded)

end Bodies
end LeanKernel
