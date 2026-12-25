import LeanKernel.Several
import Proofs.Meaning

/-!
# What a split does to a part

In this file we state what is true of a solid that is split by another, and of the bodies that a chain of splits leaves.
Each statement is a `Prop`, and the theorem named after it with `_holds` proves it (`Proofs/Split/Bodies.lean`).

A split of `s` by the tool `t` gives the recipes `s ∩ t` and `s \ t`. The statements are about the closed solids that these
recipes stand for (`Solid.regular`) in `EuclideanSpace ℝ (Fin 3)`, and about Mathlib's volume. They say nothing about the
numbers that the kernel reports.

The one condition is on the tool: its surfaces are tame (`Solid.Tame`), so that its boundary has no volume. Every
recipe that the kernel accepts has this, if its surfaces are planes, spheres, cylinders, cones, rings or of the other
kinds of `Surf.Tested` (`Solid.tame_of_accepted`). Nothing is asked of the solid that is split.

## Main definitions

* `LeanKernel.Bodies.Divide`: the bodies of a part make up a set, no two have an interior point in common, and their volumes
  add up to its volume.
* `LeanKernel.Bodies.From`: the parts that splits make of one solid.

## Main statements

* `LeanKernel.Spec.splitWhole`, `LeanKernel.Spec.splitApart`, `LeanKernel.Spec.splitVolume`, `LeanKernel.Spec.splitMissed`:
  one solid, split once.
* `LeanKernel.Spec.splitRuns`: which bodies `Bodies.split` gives.
* `LeanKernel.Spec.splitChain`: one solid, split as often as one likes.

## Tags

split, body, regularized set, volume, partition
-/

open MeasureTheory Set

namespace LeanKernel

/-- The bodies `b` divide the set `A` among them: together they are `A`, no two have an interior point in common, and
their volumes add up to the volume of `A`. A body can be empty. -/
structure Bodies.Divide (b : Bodies) (A : Set Space) : Prop where
  whole : ⋃ x ∈ b.list, x.solid.regular = A
  apart : b.list.Pairwise fun x y => Disjoint (interior x.solid.regular) (interior y.solid.regular)
  volume : (b.list.map fun x => volume x.solid.regular).sum = volume A

/-- A cutter is tame when each solid that it gives, and that the kernel accepts, is. A split by a solid that the kernel
does not accept is refused. -/
def Cutter.Tame (c : Cutter) : Prop := ∀ box t, c.solidFor box = .ok t → t.no = none → t.Tame

/-- `x.isWhole tool f` is whether the kernel finds the body `x` to be on one side of `tool`: boxes show it, or, where boxes
do not tell, one of the two halves has a boundary with no face. -/
def Body.isWhole (x : Body) (tool : Solid) (f : String) : Res Bool :=
  match x.box?.bind (x.solid.seenBy tool) with
  | some s => .ok (s != .through)
  | none => (x.halves tool f).anyM (·.isEmpty)

/-- How exact the box of the bodies that are exact solids is, which a cutter is made for. -/
def Bodies.bound (b : Bodies) : Exactness := (b.list.filter (·.shown.isNone)).foldl (fun m y => m.min y.boundMark) .exact

/-- `b.From s` says that the part `b` comes from the solid `s` by splits: it is `s` as its one body, or a split of such a
part by a tame tool, with the names of a feature or without. A split is `Bodies.split`, which looks for the bodies that the
tool goes through, or `Bodies.splitAs`, which is told. -/
inductive Bodies.From (s : Solid) : Bodies → Prop
  | one (name : String) : From s ⟨[.of name s]⟩
  | split {b c : Bodies} (tool : Cutter) (only : List String) (name : String) :
    From s b → tool.Tame → b.split tool only name = .ok c → From s c
  | splitAs {b : Bodies} (tool : Solid) (name : String) (through : List String) :
    From s b → tool.Tame → From s (b.splitAs tool name through)
  | feature {b c : Bodies} (name : String) : From s b → feature (.ok b) name = .ok c → From s c

namespace Spec

/-- The two bodies of a split are together the solid that was split. -/
def splitWhole : Prop := ∀ s t : Solid, t.Tame → (s ∩ t).regular ∪ (s \ t).regular = s.regular

/-- No point is interior to both bodies of a split. Nothing is asked of the two recipes. -/
def splitApart : Prop := ∀ s t : Solid, Disjoint (interior (s ∩ t).regular) (interior (s \ t).regular)

/-- The volumes of the two bodies of a split add up to that of the solid that was split. For a solid that is bounded all
three are finite. -/
def splitVolume : Prop := ∀ s t : Solid, t.Tame →
  MeasureTheory.volume (s ∩ t).regular + MeasureTheory.volume (s \ t).regular = MeasureTheory.volume s.regular ∧
  (Bornology.IsBounded s.points →
    MeasureTheory.volume (s ∩ t).regular < ⊤ ∧ MeasureTheory.volume (s \ t).regular < ⊤ ∧
      MeasureTheory.volume s.regular < ⊤)

/-- Where the tool and the solid have no interior point in common, and only there, the body inside the tool is empty, and
then the body outside it is the solid. -/
def splitMissed : Prop := ∀ s t : Solid, t.Tame →
  ((s ∩ t).regular = ∅ ↔ Disjoint (interior s.regular) (interior t.regular)) ∧
  ((s ∩ t).regular = ∅ → (s \ t).regular = s.regular)

/-- What `Bodies.split` gives, where it does not refuse. The cutter gives a tool that the kernel accepts, and each body `x`
of the part that is to be split stays, or is replaced by its two halves. It is replaced just when the
kernel finds that it is not on one side of the tool (`Body.isWhole`). What is there then is marked no more exact than what decided this:
the box of the bodies, and what tells on which side of the tool `x` is (`Body.cutMark`). A body that is not to be split stays the same
value: where no body is named, one that is no exact solid. -/
def splitRuns : Prop := ∀ (b c : Bodies) (tool : Cutter) (only : List String) (name : String),
  b.split tool only name = .ok c → ∃ box t, tool.solidFor box = .ok t ∧ t.no = none ∧
    c.list = b.list.flatMap fun x =>
      if (if only.isEmpty then x.shown.isNone else only.contains x.name) then
        (if x.isWhole (b.knife t name) name matches .ok false then x.halves (b.knife t name) name else [x]).map
          (·.marked (b.bound.min (x.cutMark (b.knife t name) (tool.carried box) (x.halves (b.knife t name) name))))
      else [x]

/-- One solid, split as often as one likes, with no other operation between the splits. The bodies divide the solid among
them: together they are the solid, no two have an interior point in common, and their volumes add up to its volume. Some
can be empty. If the solid is bounded, each of these volumes is finite. -/
def splitChain : Prop := ∀ (s : Solid) (b : Bodies), b.From s →
  b.Divide s.regular ∧ (Bornology.IsBounded s.points →
    MeasureTheory.volume s.regular < ⊤ ∧ ∀ x ∈ b.list, MeasureTheory.volume x.solid.regular < ⊤)

end Spec

end LeanKernel
