import Proofs.Specs

/-!
# The statement that a recipe with an end is bounded

The kernel refuses a recipe that does not pass its test of an end (`Solid.bounded`). In this file we state what that test
must show. It is proved in `Proofs/Infinity.lean`.

## Main definitions

* `LeanKernel.Spec.boundedPoints`: a fit recipe of proper surfaces that lies in its boxes and passes the test is bounded.

## Tags

specification, bounded, recipe
-/

namespace LeanKernel.Spec

/-- The kernel's test that a recipe has an end is right. Let the recipe `s` be fit, proper (`Solid.Proper`) and inside
its boxes (`Solid.Boxed`), and let the kernel's test `s.bounded` pass, as it does for every recipe the kernel reports
on (`Solid.bounded_of_report`). Then its point set is bounded. The test counts a part with a box as bounded, so the
condition that the recipe is inside its boxes is needed. -/
def boundedPoints : Prop := ∀ s : Solid, s.Fit → s.Proper → s.Boxed → s.bounded = true →
  Bornology.IsBounded s.points

end LeanKernel.Spec
