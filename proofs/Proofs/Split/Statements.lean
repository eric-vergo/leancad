import LeanKernel.Parting
import Mathlib.Data.List.Forall2
import Proofs.Meaning

/-!
# What a split does to a part

In this file we state what is true of a solid that is split by another, and of the bodies that a chain of splits leaves.
Each statement is a `Prop`, and the theorem named after it with `_holds` proves it (`Proofs/Split/Bodies.lean`,
`Proofs/Split/Steps.lean`).

A split of `s` by the tool `t` gives the recipes `s ∩ t` and `s \ t`. The statements are about the closed solids that these
recipes stand for (`Solid.regular`) in `EuclideanSpace ℝ (Fin 3)`, and about Mathlib's volume. They say nothing about the
numbers that the kernel reports.

The one condition is on the tool: its surfaces are tame (`Solid.Tame`), so that its boundary has no volume. Every
recipe that the kernel accepts has this, if its surfaces are planes, spheres, cylinders, cones, rings or of the other
kinds of `Surf.Tested` (`Solid.tame_of_accepted`). Nothing is asked of the solid that is split.

## Main definitions

* `LeanKernel.Bodies.Divide`: the bodies of a part make up a set, no two have an interior point in common, and their volumes
  add up to its volume.
* `LeanKernel.Bodies.Within`: they lie in a set, no two have an interior point in common, and their volumes add up
  to at most its volume.
* `LeanKernel.Bodies.From`: the parts that splits make of one solid.

## Main statements

* `LeanKernel.Spec.splitWhole`, `LeanKernel.Spec.splitApart`, `LeanKernel.Spec.splitVolume`, `LeanKernel.Spec.splitMissed`:
  one solid, split once.
* `LeanKernel.Spec.splitRuns`: which bodies `Bodies.split` gives.
* `LeanKernel.Spec.splitChain`: one solid, split as often as one likes, by one tool or several in a step.
* `LeanKernel.Spec.splitKept`: some of its bodies.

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

/-- The bodies `b` are within the set `A`: they lie in it, no two have an interior point in common, and their volumes add up to at most the
volume of `A`. That they are all of `A` is not said. -/
structure Bodies.Within (b : Bodies) (A : Set Space) : Prop where
  inside : ⋃ x ∈ b.list, x.solid.regular ⊆ A
  apart : b.list.Pairwise fun x y => Disjoint (interior x.solid.regular) (interior y.solid.regular)
  volume : (b.list.map fun x => volume x.solid.regular).sum ≤ volume A

/-- A cutter is tame when each solid that it gives, and that the kernel accepts, is. A split by a solid that the kernel
does not accept is refused. -/
def Cutter.Tame (c : Cutter) : Prop := ∀ box t, c.solidFor box = .ok t → t.no = none → t.Tame

/-- `x.isWhole tool f` is whether the kernel finds the body `x` to be on one side of `tool`: boxes show it, or, where boxes
do not tell, one of the two halves has a boundary with no face. -/
def Body.isWhole (x : Body) (tool : Solid) (f : String) : Res Bool :=
  match x.box?.bind (x.solid.seenBy tool) with
  | some s => .ok (s != .through)
  | none => (x.halves tool f).anyM (·.isEmpty)

/-- Every tool of the list `l` is tame. -/
def Cutter.AllTame (l : List (String × Cutter)) : Prop := ∀ p ∈ l, p.2.Tame

/-- How exact the box of the bodies that are exact solids is, which a cutter is made for. -/
def Bodies.bound (b : Bodies) : Exactness := (b.list.filter (·.shown.isNone)).foldl (fun m y => m.min y.boundMark) .exact

/-- `b.From s` says that the part `b` comes from the solid `s` by splits: it is `s` as its one body, or a split of such a
part by tame tools, with the names of a feature or without. A split is `Bodies.split`, which looks for the bodies that the
tool goes through, `Bodies.splitAs`, which is told, or `Bodies.splitEach`, which splits by several tools in one step. -/
inductive Bodies.From (s : Solid) : Bodies → Prop
  | one (name : String) : From s ⟨[.of name s]⟩
  | split {b c : Bodies} (tool : Cutter) (only : List String) (name : String) :
    From s b → tool.Tame → b.split tool only name = .ok c → From s c
  | splitAs {b : Bodies} (tool : Solid) (name : String) (through : List String) :
    From s b → tool.Tame → From s (b.splitAs tool name through)
  | splitEach {b c : Bodies} (tools : List (String × Cutter)) (only : List String) (name : String) :
    From s b → Cutter.AllTame tools → b.splitEach tools only name = .ok c → From s c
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
value: where no body is named, one that is no exact solid. Generated names are settled together. -/
def splitRuns : Prop := ∀ (b c : Bodies) (tool : Cutter) (only : List String) (name : String),
  b.split tool only name = .ok c → ∃ box t, tool.solidFor box = .ok t ∧ t.no = none ∧
    c.list = Bodies.cutList b.names (b.list.map fun x =>
      if (if only.isEmpty then x.shown.isNone else only.contains x.name) then
        (if x.isWhole (b.knife t name) name matches .ok false then x.halves (b.knife t name) name else [x]).map
          (·.marked (b.bound.min (x.cutMark (b.knife t name) (tool.carried box) (x.halves (b.knife t name) name))))
      else [x])

/-- A step records one flag per input. A true flag accounts for the inside
then the outside of that very body. A false flag accounts for one body,
unchanged where it was outside the selection. Names are settled afterwards. -/
def tracksChildren (step : Bodies → Cutter → List String → String → Res (Bodies × List Bool)) :
    Prop :=
  ∀ (b d : Bodies) (tool : Cutter) (only : List String) (f : String) (flags : List Bool),
    step b tool only f = .ok (d, flags) →
    ∃ (box : Option Box) (t : Solid) (gs : List (List Body)),
      tool.solidFor box = .ok t ∧ t.no = none ∧
      d.list = Bodies.cutList b.names gs ∧ flags = gs.map (·.length != 1) ∧
      List.Forall₂ (fun x g =>
        if (if only.isEmpty then x.shown.isNone else only.contains x.name) then
          ∃ k, g = [x.marked k] ∨ g = (x.halves (b.knife t f) f).map (·.marked k)
        else g = [x]) b.list gs

/-- The named operation records the children of its inputs in order. -/
def splitStepRuns : Prop := tracksChildren Bodies.splitStep

/-- Each selected slot either misses and stays one body, or gives the inside
and outside of its own body. An unselected slot passes through untouched.
The flags describe the groups consumed by the actual naming pass. -/
def positions (step : Bodies → Cutter → List Bool → String → Res (Bodies × List Bool)) :
    Prop :=
  ∀ (b d : Bodies) (tool : Cutter) (take : List Bool) (f : String) (flags : List Bool),
    step b tool take f = .ok (d, flags) →
    take.length = b.list.length ∧
    ∃ (box : Option Box) (t : Solid) (gs : List (List Body)),
      box = ((b.list.filter (·.shown.isNone)).mapM Body.box?).bind Solid.joinBoxes ∧
      tool.solidFor box = .ok t ∧ t.no = none ∧
      d.list = Bodies.cutList b.names gs ∧ flags = gs.map (·.length != 1) ∧
      List.Forall₂ (fun (p : Body × Bool) g =>
        let x := p.1
        if p.2 then
          ∃ whole, x.isWhole (b.knife t f) f = .ok whole ∧
            g = (if whole then [x] else x.halves (b.knife t f) f).map
              (·.marked (b.bound.min (x.cutMark (b.knife t f) (tool.carried box)
                (x.halves (b.knife t f) f))))
        else g = [x]) (b.list.zip take) gs

/-- The worker used by each cut returns exactly the groups described by its flags. -/
def splitMaskRuns : Prop := positions Bodies.splitMask

/-- After any successful sequence of tools, an unselected body is still there
with the same name, solid, boundary and measures. Without an explicit list,
the operation selects just the bodies that have no separate display shape. -/
def outsideSelection : Prop :=
  ∀ (b c : Bodies) (tools : List (String × Cutter)) (only : List String) (f : String),
    b.names.Nodup → b.splitEach tools only f = .ok c → ∀ x ∈ b.list,
      (if only.isEmpty then x.shown.isSome else !only.contains x.name) = true → x ∈ c.list

/-- One solid, split as often as one likes, by one tool or several in a step, with no other operation between. The bodies divide the solid among
them: together they are the solid, no two have an interior point in common, and their volumes add up to its volume. Some
can be empty. If the solid is bounded, each of these volumes is finite. -/
def splitChain : Prop := ∀ (s : Solid) (b : Bodies), b.From s →
  b.Divide s.regular ∧ (Bornology.IsBounded s.points →
    MeasureTheory.volume s.regular < ⊤ ∧ ∀ x ∈ b.list, MeasureTheory.volume x.solid.regular < ⊤)

/-- Some of the bodies of such a part: those that are named, or the others. They lie in the solid, no two have an interior point in
common, and their volumes add up to at most its volume. They need not be all of it. -/
def splitKept : Prop := ∀ (s : Solid) (b c : Bodies) (l : List String), b.From s → b.keep l = .ok c ∨ b.without l = .ok c →
  c.Within s.regular

end Spec

end LeanKernel
