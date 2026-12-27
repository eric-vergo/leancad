import Examples.DialTurn
import Proofs.Degrees
import Proofs.Similar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The positions of a dial

Each digit starts in a strip of width two on the positive x-axis. Move the strip out by
the number of positions, then rotate it. Distinct positions have disjoint strips, including
their edges. The result uses `Solid.points` of the placement made by the kernel.
-/

namespace LeanKernel.Dial

open Real

variable {n : ℕ}

/-- The part of the local face that can carry ink. The depth is unrestricted. -/
def cell (p : Space) : Prop := 0 ≤ p 0 ∧ |p 1| ≤ 1

/-- The angular position of the digit, in radians. -/
noncomputable def angle (k : Fin n) : ℝ := k.val * (2 * π / n)

/-- A point of the original mark in the dial's frame. -/
noncomputable def pose (k : Fin n) (p : Space) : Space :=
  WithLp.toLp 2 ![((n : ℝ) + p 0) * cos (angle k) - p 1 * sin (angle k),
    ((n : ℝ) + p 0) * sin (angle k) + p 1 * cos (angle k), p 2]

/-- The placement is exactly the image of the mark under the stated translation and rotation. -/
def Placed : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s t : Solid}, s.Fit → place k s = .ok t →
    t.points = pose k '' s.points

/-- No two positions can put material from the strip at the same point. -/
def Separate : Prop :=
  ∀ {n : ℕ} {i j : Fin n} {p q : Space}, cell p → cell q → pose i p = pose j q → i = j

/-- The kernel checks the frame independently of the placed surfaces. A frame accepted for
an empty list of constraints can carry every recipe with no refused part. -/
def Accepts : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s : Solid}, s.no = none →
    (place k (.prim [] none)).toOption.isSome → ∃ t, place k s = .ok t

end LeanKernel.Dial
