import Proofs.Classic.Ring
import Proofs.FeatureShapes

/-!
# The volume of a circle that is drawn and revolved

In this file we prove that a whole circle that `Solid.revolvePath` accepts, drawn as one arc back to its start, gives a solid
with the volume `π * r ^ 2 * (2 * π * R)`, where `r` is the radius of the circle and `R` the distance of its centre from the axis.
The circle may touch the axis; one that crosses it is refused.

## Main statements

* `LeanKernel.Classic.volume_revolvedCircle`: the volume of the revolved circle.
* `LeanKernel.Classic.oring_volume`: the O-ring of `Proofs/FeatureShapes.lean`, written as a feature, has the volume `6 * π ^ 2`.

## Tags

circle, solid of revolution, torus, volume, Pappus
-/

open MeasureTheory

namespace LeanKernel.Classic

/-- **The volume of a circle, revolved.** Let the kernel accept the whole circle about `c` that is drawn from `a` back to `a`, and
give the solid `s`. Then `s` has the area of the circle's disc, times the way of its centre, for its volume. -/
theorem volume_revolvedCircle {a c : Solid.P2} {ccw : Bool} {s : Solid} (a1 : a.1.Fit) (a2 : a.2.Fit) (c1 : c.1.Fit) (c2 : c.2.Fit)
    (ok : Solid.revolvePath a [.arc c ccw a] = .ok s) :
    volume s.regular = ENNReal.ofReal (Real.pi * Spec.radius c a ^ 2 * (2 * Real.pi * c.1.val)) := by
  obtain ⟨r0, rR, e, -⟩ := Spec.revolvedCircle_holds a c ccw s a1 a2 c1 c2 ok
  rw [e]
  exact volume_axial_disc c.2.val r0 rR

/-- The kernel accepts the O-ring, a circle of radius 1 whose centre is 3 from the axis, and its volume is `6 * π ^ 2`. -/
theorem oring_volume : ∃ s, Examples.Features.oring = .ok s ∧ s.no = none ∧ volume s.regular = ENNReal.ofReal (6 * Real.pi ^ 2) := by
  refine feature_carries_regular (P := fun A => volume A = ENNReal.ofReal (6 * Real.pi ^ 2)) "oring" (by decide +kernel) ?_
  have ok : (Solid.revolvePath (4, 0) [.arc (3, 0) true (4, 0)]).isOk = true := by decide +kernel
  cases e : Solid.revolvePath (4, 0) [.arc (3, 0) true (4, 0)] with
  | error => rw [e] at ok; cases ok
  | ok s =>
    refine ⟨s, rfl, (Planar.revolvePath_eq e).2.2.1, ?_⟩
    have v : ∀ q : ℚ, (Surd.ofRat q).val = q := Surd.val_ofRat
    have r : Spec.radius (3, 0) (4, 0) = 1 := by
      change √(((Surd.ofRat 4).val - (Surd.ofRat 3).val) ^ 2 + ((Surd.ofRat 0).val - (Surd.ofRat 0).val) ^ 2) = 1
      rw [v, v, v]; norm_num
    rw [volume_revolvedCircle (Surd.fit_ofRat 4) (Surd.fit_ofRat 0) (Surd.fit_ofRat 3) (Surd.fit_ofRat 0) e, r]
    change ENNReal.ofReal (Real.pi * 1 ^ 2 * (2 * Real.pi * (Surd.ofRat 3).val)) = _
    rw [v]; congr 1; push_cast; ring

end LeanKernel.Classic
