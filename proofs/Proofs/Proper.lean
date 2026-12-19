import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Proofs.Bounds
import Proofs.Meets

/-!
# Proper surfaces

In this file we state that every surface of a solid the kernel accepts is proper (`Surf.proper`): its numbers are those
of a surface of its kind, and its polynomial is not constant. So its polynomial has a point where its gradient is not
zero, and it is zero on no open set. This does not make its zero set a surface: that of a proper turned conic can still
be empty, a line, or a surface its polynomial only touches. A recipe with a surface that is not proper, such as a plane
with no normal or a cylinder of no radius, is refused (`Solid.no`).

The kernel checks a surface's numbers, and that its polynomial varies along one of a few lines (`Surf.varies`). Along a
line its polynomial is a polynomial in one variable, computed exactly, and one of positive degree takes two values.

## Main definitions

* `LeanKernel.Surf.fn`: the polynomial of a surface, as a function on space.

## Main statements

* `LeanKernel.Spec.accepted`: every surface of a recipe the kernel accepts is proper.
* `LeanKernel.Spec.varies`: the polynomial of a proper surface takes two values.
* `LeanKernel.Spec.thin`: the polynomial of a proper surface is zero on no open set.
* `LeanKernel.Spec.gradient`: the polynomial of a proper surface has a point where its gradient is not zero.

## Tags

implicit surface, degenerate surface, polynomial, gradient, analytic function
-/

open Set

namespace LeanKernel

/-- The polynomial of the surface `s`, as a function on space. -/
noncomputable def Surf.fn (s : Surf) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := s.poly (V3.at_ x.ofLp)

namespace Spec

/-- Every surface of a recipe that the kernel accepts is proper. -/
def accepted : Prop := ∀ s : Solid, s.no = none → ∀ f ∈ s.surfsOf, f.proper = true

/-- The polynomial of a proper surface whose numbers are fit takes two different values. -/
def varies : Prop := ∀ f : Surf, f.Fit → f.proper = true → ∃ x y, f.fn x ≠ f.fn y

/-- The polynomial of a proper surface whose numbers are fit is zero on no open set. -/
def thin : Prop := ∀ f : Surf, f.Fit → f.proper = true → interior {x | f.fn x = 0} = ∅

/-- The polynomial of a proper surface whose numbers are fit has a point where its gradient is not zero. -/
def gradient : Prop := ∀ f : Surf, f.Fit → f.proper = true → ∃ x, fderiv ℝ f.fn x ≠ 0

end Spec

end LeanKernel
