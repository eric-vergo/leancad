import Proofs.Specs

/-!
# Statements about reports that are false

In this file we keep forms of the volume and area statements that ask less of a recipe than
`Spec.volume` and `Spec.area` do, each with a proof that it is false. A change of `Spec.volume` or
`Spec.area` that drops a condition can be compared with them.

## Main definitions

* `LeanKernel.Refuted.volume`: the volume statement with no condition but fit numbers, for the
  point set in coordinates, read as a real number.
* `LeanKernel.Refuted.area`: the area statement with no condition but fit numbers, in the
  Hausdorff measure `μH[2]`, read as a real number.

## Tags

specification, counterexample, degenerate surface, bounding box, unbounded solid
-/

open MeasureTheory Set

namespace LeanKernel.Refuted

/-- The volume reported is the volume of the point set in coordinates, as a real number, for
every recipe with fit numbers. This is false. -/
def volume : Prop := ∀ (s : Solid) (r : Report), s.Fit → s.report = .ok r →
  r.volume.val = (MeasureTheory.volume s.body).toReal

/-- The area reported is the measure, in `μH[2]` and as a real number, of the boundary of the
closure of the interior of the point set in coordinates, for every recipe with fit numbers. This is
false. -/
def area : Prop := ∀ (s : Solid) (r : Report) (a : Val), s.Fit → s.report = .ok r →
  r.area = some a → a.val = (μH[2] (Spec.euclid '' frontier (closure (interior s.body)))).toReal

end LeanKernel.Refuted
