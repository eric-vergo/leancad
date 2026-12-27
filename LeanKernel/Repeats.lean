import LeanKernel.Holes

/-!
# Holes repeated in a pattern

In this file we repeat what an earlier feature took away from a part, at the places of a pattern of copies:

    def core : Res Solid := feature do return ball (vec 0 0 0) 13 ∩ block (vec (-12) (-12) (-12)) (vec 12 12 12)
    def hole : Res Solid := feature do (← core).drilledOn (.face "core.piece2.top") [(0, 0)] (.blind 3 8)
    def holes : Res Solid := feature do (← hole).repeatedSixWays ["hole"]

The shapes that the feature took away are read from the recipe, by the names of their faces, and not from the boundary. So a new
diameter in `hole` changes all six. They stay in the recipe through later features that cut, join or split. An operation that writes a
new recipe, as one that moves a face can, may leave them out, and the repeat is then refused.

The feature itself is the first copy and stays as it is. The faces of the copy `3` that the feature `holes` makes of it are
`holes.3.wall`, or `holes.3.1.wall` where the holes had numbers of their own.

## Main definitions

* `LeanKernel.Solid.takenBy`: the shapes that a feature took away from a solid.
* `LeanKernel.Solid.repeated`, `LeanKernel.Bodies.repeated`: these shapes taken away again at the places of a pattern.
* `LeanKernel.Solid.repeatedAlong`, `LeanKernel.Solid.repeatedAround`, `LeanKernel.Solid.repeatedSixWays` and those of the same names
  for bodies: along directions, round an axis, and in all six directions.
* `LeanKernel.Solid.cutSixWays`: copies of a tool cut away in all six directions.

## Tags

hole, pattern, copy, repeat, name
-/

namespace LeanKernel

namespace Solid

/-- `s.isOf f` is whether the recipe `s` has names of faces, all of them of the feature `f`. -/
protected def isOf (s : Solid) (f : String) : Bool := !s.tags.isEmpty && s.tags.all (·.startsWith s!"{f}.")

/-- `s.takenBy f` is the solids that the feature `f` took away from the solid `s`, in the order of the recipe: those that the recipe
cuts away and whose faces all have names of `f`. Each has the marks of the notes around the place where it is cut away, since a number of
its own can be what they tell of. -/
protected def takenBy (s : Solid) (f : String) : List Solid := go .exact s
where
  /-- `mark` is the least mark of the notes around this part of the recipe. -/
  go (mark : Exactness) : Solid → List Solid
    | prim .. | refused _ => []
    | union a b | inter a b => go mark a ++ go mark b
    | diff a b => go mark a ++ if b.isOf f then [b.withMark mark] else []
    | note n s => go (mark.min n.mark) s

/-- The copies `l`, but for the first, of the solids that the features `features` took away from the solids `parts`. The feature `name`
makes them. A solid that was cut away from several parts is copied once. It is refused where a feature took nothing away. -/
protected def takenCopies (parts : List Solid) (features : List String) (l : List Copy) (name : String) : Res (List Solid) := do
  if features.isEmpty then refuse .invalid "no feature is given whose shape is to be repeated"
  let tools ← features.mapM fun f => do
    let taken := parts.flatMap (·.takenBy f)
    if taken.isEmpty then
      refuse .invalid s!"no shape that {f} took away is found in the part: it took none, or a later feature wrote the part anew"
    return taken.foldl (fun l t => if l.any fun u => u.bare.oriented == t.bare.oriented then l else l ++ [t]) []
  let copies := l.filter (!·.first)
  if copies.isEmpty then refuse .invalid "the pattern has no copy beside the first"
  -- The names of one feature give way to that of the copy, and those of several stay behind it.
  let made ← tools.flatten.mapM fun t => copies.mapM fun c => c.place (t.numberedBy name c.number (features.length == 1))
  return made.flatten

/-- `s.repeated features p` is `s` with the shapes that `features` took away from it taken away again at the places of the pattern `p`, but
for those whose numbers are in `without`. The first place is that of the shapes themselves. It is refused where a copy meets nothing of
`s`, and where nothing of `s` would be left. -/
protected def repeated (s : Solid) (features : List String) (p : Pattern) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.asked "repeated" "a repeated hole" do
  let tools ← Solid.takenCopies [s] features (← p.copiesFor (.unions (features.flatMap s.takenBy)) without) name
  let body := Body.of "" s
  for t in tools do
    match (← body.lies t).1 with
    | .through => pure ()
    | .clear => refuse .invalid "a copy of it meets nothing of the part"
    | .within => refuse .invalid "nothing would be left of the part"
  let rest := cuts s tools
  if ← (Body.of "" rest).isEmpty then refuse .invalid "nothing would be left of the part"
  return rest

/-- `s.repeatedAlong features dir distance count` repeats the shapes that `features` took away along one or two directions
(`Pattern.along`). -/
protected def repeatedAlong (s : Solid) (features : List String) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0)
    (distance2 : Surd := 1) (count2 : Nat := 1) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.repeated features (.along dir distance count dir2 distance2 count2) without name

/-- `s.repeatedAround features axis count` repeats the shapes that `features` took away round an axis (`Pattern.around`). -/
protected def repeatedAround (s : Solid) (features : List String) (axis : Axis) (count : Nat) (angle : Rat := 360 / count)
    (without : List String := []) (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.repeated features (.around axis count angle) without name

/-- `s.repeatedSixWays features` repeats the shapes that `features` took away in all six directions (`Pattern.sixWays`). -/
protected def repeatedSixWays (s : Solid) (features : List String) (centre : P3 := vec 0 0 0) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.repeated features (.sixWays centre) without name

/-- `s.cutSixWays tool` is `s` with copies of `tool` in all six directions cut away (`Pattern.sixWays`). -/
protected def cutSixWays (s tool : Solid) (centre : P3 := vec 0 0 0) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.cutCopies tool (.sixWays centre) without name

end Solid

namespace Bodies

/-- `b.repeated features p` is `b` with the shapes that `features` took away from its bodies taken away again at the places of the pattern
`p`, but for those whose numbers are in `without`. The bodies that `only` names get the copies, or, where it names none, those that a
shape of `features` was taken away from. It is refused where a copy meets none of them, and where nothing of a body would be left. -/
protected def repeated (b : Bodies) (features : List String) (p : Pattern) (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.asked "repeated" "a repeated hole" do
  let parts := b.list.map (·.solid)
  let taken := parts.flatMap fun s => features.flatMap s.takenBy
  let tools ← Solid.takenCopies parts features (← p.copiesFor (.unions taken) without) name
  let had := (b.list.filter fun x => features.any fun f => !(x.solid.takenBy f).isEmpty).map (·.name)
  b.cutByEach tools (if only.isEmpty then had else only) name

/-- `b.repeatedAlong features dir distance count` repeats the shapes that `features` took away along one or two directions
(`Pattern.along`). -/
protected def repeatedAlong (b : Bodies) (features : List String) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0)
    (distance2 : Surd := 1) (count2 : Nat := 1) (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.repeated features (.along dir distance count dir2 distance2 count2) only without name

/-- `b.repeatedAround features axis count` repeats the shapes that `features` took away round an axis (`Pattern.around`). -/
protected def repeatedAround (b : Bodies) (features : List String) (axis : Axis) (count : Nat) (angle : Rat := 360 / count)
    (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.repeated features (.around axis count angle) only without name

/-- `b.repeatedSixWays features` repeats the shapes that `features` took away in all six directions (`Pattern.sixWays`). -/
protected def repeatedSixWays (b : Bodies) (features : List String) (centre : P3 := vec 0 0 0) (only : List String := [])
    (without : List String := []) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.repeated features (.sixWays centre) only without name

end Bodies

end LeanKernel
