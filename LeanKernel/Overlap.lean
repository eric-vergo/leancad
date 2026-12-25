import LeanKernel.Several

/-!
# Bodies that overlap

In this file we tell of the bodies of a part which of them are shown to be apart, that is to have no volume in common. Two bodies may
overlap: a new body can stand in another one until a later feature makes room for it. The volume of the part is the sum of those of its
bodies only where all of them are shown to be apart.

Only the finished recipes are looked at, so it does not matter by which features the bodies were made. Two solids are shown to be apart
where one is a part of a solid that the other was cut by (`Solid.partsFrom`), as the bodies of a split are. Else boxes and cells tell
(`Solid.seenBy`), or else the boundary of what the two have in common. That is asked for where at most `Bodies.boundaries` pairs need it,
since it can take long. A pair that nothing tells about is not shown to be apart.

Everything is told of the recipes as they are written down, also where their numbers were rounded.

## Main definitions

* `LeanKernel.Solid.partsFrom`: whether the recipes of two solids show that they have no point in common.
* `LeanKernel.Solid.overlaps?`: whether two solids overlap, where no boundary is needed to tell.
* `LeanKernel.Overlap`: two bodies that are not shown to be apart.
* `LeanKernel.overlapsOf`, `LeanKernel.Bodies.overlaps`: these of a part.

## Tags

bodies, overlap, volume, sum
-/

namespace LeanKernel

deriving instance DecidableEq for Refusal.Operand, Refusal, Solid

namespace Solid

/-- `s.around` is solids that contain all points of the solid `s`, as its recipe shows. -/
def around : Solid → List Solid
  | .note _ s => s.around
  | .inter a b => (a.inter b).bare :: (a.around ++ b.around)
  | .diff a b => (a.diff b).bare :: a.around
  | s => [s.bare]

/-- `s.members` is solids all of whose points are in the solid `s`, as its recipe shows. -/
def members : Solid → List Solid
  | .note _ s => s.members
  | .union a b => (a.union b).bare :: (a.members ++ b.members)
  | s => [s.bare]

/-- `s.shut` is solids with which the solid `s` has no point in common, as its recipe shows. -/
def shut : Solid → List Solid
  | .note _ s => s.shut
  | .inter a b => a.shut ++ b.shut
  | .diff a b => b.members ++ a.shut
  | _ => []

/-- `s.partsFrom t` is whether the recipes of `s` and `t` show that they have no point in common: one of them lies in a solid that the
other was cut by. -/
def partsFrom (s t : Solid) : Bool := s.around.any (t.shut.contains ·) || t.around.any (s.shut.contains ·)

/-- `s.overlaps? t` is whether the solids `s` and `t` have some volume in common, or none where neither their recipes nor their boxes nor
4096 cells tell. No boundary is built. -/
def overlaps? (s t : Solid) : Option Bool :=
  if s.partsFrom t then some false else
  match s.extent, t.extent with
  | some a, some b => if (a.meet b).any (·.solid) then (s.seenBy t a).map (· != .clear) else some false
  | some a, none => (s.seenBy t a).map (· != .clear)
  | none, some b => (t.seenBy s b).map (· != .clear)
  | none, none => none

end Solid

/-- Two bodies of a part, by their names, that are not shown to be apart. -/
structure Overlap where
  one : String
  other : String
  /-- Whether the two are shown to have some volume in common. Else they may overlap, and may not. -/
  sure : Bool := true
deriving BEq, DecidableEq, Repr, Inhabited

/-- The most pairs of bodies whose boundary in common is asked for. -/
def Bodies.boundaries : Nat := 40

/-- `overlapsOf l` is the pairs of the solids of `l`, each with its name, that are not shown to be apart, in order. The boundary of what two
have in common is asked for where at most `boundaries` pairs need it, and else for none. Where `boxed` is false, the boxes in the recipes
are not known to hold their parts, and only `Solid.partsFrom` tells. -/
def overlapsOf (l : List (String × Solid)) (boundaries : Nat := Bodies.boundaries) (boxed : Bool := true) : List Overlap :=
  let tried := (Brep.pairs l).map fun (x, y) =>
    (x, y, Task.spawn fun _ => if boxed then x.2.overlaps? y.2 else if x.2.partsFrom y.2 then some false else none)
  let told := tried.map fun (x, y, t) => (x, y, t.get)
  let asks := boxed && (told.filter (·.2.2.isNone)).length ≤ boundaries
  let asked := told.map fun (x, y, r) => (x.1, y.1, if r.isSome || !asks then Task.pure r else Task.spawn fun _ =>
    match Brep.make (x.2 ∩ y.2) with
    -- What floating point tells shows nothing, neither that there is volume in common nor that there is none.
    | .ok b => if b.exactness == Exactness.approximate then none else some !(b.edges.isEmpty && b.whole.isEmpty)
    | .error _ => none)
  asked.filterMap fun (x, y, t) => match t.get with
    | some false => none
    | some true => some ⟨x, y, true⟩
    | none => some ⟨x, y, false⟩

/-- `b.overlaps` is the pairs of the bodies of `b` that are not shown to be apart. A body that is no exact solid is not looked at. -/
def Bodies.overlaps (b : Bodies) (boundaries : Nat := Bodies.boundaries) (boxed : Bool := true) : List Overlap :=
  overlapsOf ((b.list.filter (·.shown.isNone)).map fun x => (x.name, x.solid)) boundaries boxed

end LeanKernel
