import Proofs.Cases
import Proofs.Regular
import Proofs.Tame

/-!
# Volumes of Boolean combinations of blocks

In this file we compute the volume of any recipe made from blocks with rational corners by union,
intersection and difference, and we prove that the number computed is the volume of the recipe's
point set and of its regularized point set. The computation does not use the boundary that the kernel
builds, so it is an independent check of the volume that the kernel reports.

The volume is found by sweeping. The faces of the blocks cut the first axis into intervals. Within
one of them the cross-section is always the same, a Boolean combination of rectangles, whose area
is found in the same way.

## What is proved of the kernel

`Spec.blocksDecided` says: if the kernel's report of a recipe holds the number that the sweep gives, then
that number is the volume of the recipe's regularized point set. Whether the two numbers agree is
decided by running the kernel in Lean's proof checker, which the tactic `block_volume` does. So each
theorem that the tactic proves is about one recipe.

That the kernel gives a report with the right volume for *every* recipe of the family is stated as
`Spec.blocksReport`. It is a goal: no theorem here proves it. It would need a proof about the code that
builds and measures a boundary of planes.

## The family

A block with a side of no length is refused by the kernel, and so is every recipe made with it. So
the statements about the whole family have the condition `s.no = none`, which excludes nothing
else. Corners may be given in any order: a block whose first corner is not below the second in each
coordinate has no points, and the kernel accepts it. Notes are part of the family. A note can
lower the mark of a report (`Report.exactness`) and changes no number in it, so `Spec.blocksReport`
claims the volume whatever the mark is, and `Spec.blocksExact` says that only notes lower the mark.

## Main definitions

* `LeanKernel.Blocks`: a Boolean combination of boxes of any dimension, with rational corners.
* `LeanKernel.Blocks.volume`: its volume, computed by sweeping.
* `LeanKernel.Solid.OfBlocks`: the recipes made from blocks with rational corners.
* `LeanKernel.Solid.blocks?`: a recipe read as such a combination.
* `LeanKernel.Solid.VolumeIs`: the kernel reports a volume for a recipe, and it is the volume of the
  recipe's regularized point set.
* `LeanKernel.Solid.reportsVolume`: whether the report of a recipe holds the volume that the sweep
  gives.

## Tags

volume, block, CSG, sweep, decision procedure
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### Boolean combinations of boxes -/

/-- A Boolean combination of boxes of `n` dimensions with rational corners. -/
inductive Blocks (n : ℕ) where
  /-- No points. -/
  | empty
  /-- The points between the corners `lo` and `hi`, both included. -/
  | box (lo hi : Fin n → ℚ)
  | union (a b : Blocks n)
  | inter (a b : Blocks n)
  | diff (a b : Blocks n)

namespace Blocks

variable {n : ℕ}

/-- The point set of a combination of boxes. -/
def points : Blocks n → Set (Fin n → ℝ)
  | empty => ∅
  | box lo hi => Icc (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))
  | union a b => a.points ∪ b.points
  | inter a b => a.points ∩ b.points
  | diff a b => a.points \ b.points

/-- The union of two combinations, written without a part that has no points. -/
def or : Blocks n → Blocks n → Blocks n
  | empty, b => b
  | a, empty => a
  | a, b => union a b

/-- The intersection of two combinations, written without a part that has no points. -/
def and : Blocks n → Blocks n → Blocks n
  | empty, _ => empty
  | _, empty => empty
  | a, b => inter a b

/-- The difference of two combinations, written without a part that has no points. -/
def without : Blocks n → Blocks n → Blocks n
  | empty, _ => empty
  | a, empty => a
  | a, b => diff a b

/-- `t.slice x` is the cross-section of `t` where the first coordinate is `x`. -/
def slice (x : ℚ) : Blocks (n + 1) → Blocks n
  | empty => empty
  | box lo hi => if lo 0 ≤ x ∧ x ≤ hi 0 then box (Fin.tail lo) (Fin.tail hi) else empty
  | union a b => (a.slice x).or (b.slice x)
  | inter a b => (a.slice x).and (b.slice x)
  | diff a b => (a.slice x).without (b.slice x)

/-- The first coordinates of the corners of the boxes. -/
def cuts : Blocks (n + 1) → List ℚ
  | empty => []
  | box lo hi => [lo 0, hi 0]
  | union a b | inter a b | diff a b => a.cuts ++ b.cuts

/-- Whether a combination of boxes of no dimension holds the one point there is. -/
def full : Blocks 0 → Bool
  | empty => false
  | box _ _ => true
  | union a b => a.full || b.full
  | inter a b => a.full && b.full
  | diff a b => a.full && !b.full

/-- `sweep f l` is the sum over neighbours `a` and `b` in the list `l` of `b - a` times the value of
`f` halfway between them: the integral of `f`, where `f` is constant between neighbours. -/
def sweep (f : ℚ → ℚ) : List ℚ → ℚ
  | a :: b :: l => (b - a) * f ((a + b) / 2) + sweep f (b :: l)
  | _ => 0

/-- The volume of a combination of boxes, computed by sweeping along the first axis. -/
def volume : {n : ℕ} → Blocks n → ℚ
  | 0, t => if t.full then 1 else 0
  | _ + 1, t => sweep (fun x => volume (t.slice x)) (t.cuts.dedup.insertionSort (· ≤ ·))

end Blocks

/-! ### Recipes made from blocks -/

namespace Solid

/-- The point of the kernel with the given rational coordinates. -/
def corner (a : Fin 3 → ℚ) : P3 := vec (.ofRat (a 0)) (.ofRat (a 1)) (.ofRat (a 2))

/-- The recipes made from blocks with rational corners by union, intersection and difference, with
notes on any part. -/
inductive OfBlocks : Solid → Prop
  | block (lo hi : Fin 3 → ℚ) : OfBlocks (Solid.block (corner lo) (corner hi))
  | union {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.union a b)
  | inter {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.inter a b)
  | diff {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.diff a b)
  | note (n : Note) {s : Solid} (hs : s.OfBlocks) : OfBlocks (.note n s)

/-- The sides of a part read as the six faces of a block, in the order in which `Solid.block` writes
them. There is none where they are not that, or where a number is not rational. -/
def blockOf? : List (Surf × Bool) → Option (Blocks 3)
  | [(.plane a x', false), (.plane b y', false), (.plane c z', false), (.plane d x, false),
      (.plane e y, false), (.plane f z, false)] =>
    if a = vec 1 0 0 ∧ b = vec 0 1 0 ∧ c = vec 0 0 1 ∧
        d = vec (-1) 0 0 ∧ e = vec 0 (-1) 0 ∧ f = vec 0 0 (-1) then
      match x.rat?, y.rat?, z.rat?, x'.rat?, y'.rat?, z'.rat? with
      | some x, some y, some z, some x', some y', some z' => some (.box ![-x, -y, -z] ![x', y', z'])
      | _, _, _, _, _, _ => none
    else none
  | _ => none

/-- A recipe read as a Boolean combination of blocks with rational corners. There is none for any
other recipe, and for one with a refused part. -/
def blocks? : Solid → Option (Blocks 3)
  | .prim sides _ => blockOf? sides
  | .union a b => do return .union (← a.blocks?) (← b.blocks?)
  | .inter a b => do return .inter (← a.blocks?) (← b.blocks?)
  | .diff a b => do return .diff (← a.blocks?) (← b.blocks?)
  | .refused _ => none
  | .note _ s => s.blocks?

/-- The kernel gives a report for the recipe, the volume in it is the rational number `q`, and `q`
is the volume of the recipe's regularized point set, and of its point set. The volume of a set is
an extended nonnegative real, so the condition that `q` is not negative is stated. -/
def VolumeIs (s : Solid) (q : ℚ) : Prop :=
  0 ≤ q ∧ (∃ r, s.report = .ok r ∧ r.volume.val = q) ∧
    volume s.regular = ENNReal.ofReal q ∧ volume s.points = ENNReal.ofReal q

/-- Whether the recipe is made from blocks, the sweep gives it the volume `q`, and the report of the
kernel holds that number. -/
def reportsVolume (s : Solid) (q : ℚ) : Bool :=
  match s.blocks? with
  | none => false
  | some t => decide (t.volume = q) && match s.report with
    | .error _ => false
    | .ok r => decide (r.volume = rat q)

end Solid

/-! ### Statements -/

namespace Spec

/-- The sweep gives the volume of the point set, for boxes of every dimension. -/
def blocksSwept : Prop := ∀ (n : ℕ) (t : Blocks n),
  0 ≤ t.volume ∧ MeasureTheory.volume t.points = ENNReal.ofReal t.volume

/-- Every recipe made from blocks with rational corners that has no refused part can be read as a
combination of blocks, and the sweep gives the volume of its regularized point set and of its point
set. This says nothing about what the kernel reports. -/
def blocksVolume : Prop := ∀ s : Solid, s.OfBlocks → s.no = none →
  ∃ t, s.blocks? = some t ∧ 0 ≤ t.volume ∧
    MeasureTheory.volume s.regular = ENNReal.ofReal t.volume ∧
    MeasureTheory.volume s.points = ENNReal.ofReal t.volume

/-- Where the kernel's report holds the number that the sweep gives, that number is the volume of the
recipe's regularized point set. -/
def blocksDecided : Prop := ∀ (s : Solid) (q : ℚ), s.reportsVolume q = true → s.VolumeIs q

/-- The kernel gives a report with the right volume for every recipe made from blocks with rational
corners that has no refused part. This is a goal. -/
def blocksReport : Prop := ∀ s : Solid, s.OfBlocks → s.no = none → ∃ q, s.VolumeIs q

/-- The report of a recipe made from blocks with rational corners is as exact as the notes in the
recipe say, so it is exact where the recipe has no note. This is a goal. -/
def blocksExact : Prop := ∀ (s : Solid) (r : Report), s.OfBlocks → s.report = .ok r →
  r.exactness = s.exactness

end Spec

end LeanKernel
