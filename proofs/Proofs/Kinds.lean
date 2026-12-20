import Proofs.Proper
import Proofs.Tame

/-!
# Proper surfaces of every kind are tame

In this file we state that the kernel's test of a surface (`Surf.proper`) is the condition `Surf.Proper` on its
numbers, for eleven of the twelve kinds of surface for which that condition is stated, so that the surfaces of those
kinds of a recipe the kernel accepts are proper. The twelfth kind is the ellipsoid: the kernel's test asks that its
three vectors are linearly independent, and the condition that they are mutually perpendicular.

## Main definitions

* `LeanKernel.Surf.Tested`: the kinds of surface for which the kernel's test is the condition `Surf.Proper`.

## Main statements

* `LeanKernel.Spec.properTest`: the kernel's test of a surface is the condition on its numbers.
* `LeanKernel.Spec.acceptedProper`: the surfaces of a recipe that the kernel accepts are proper.

## Tags

tame surface, proper surface, quadric, cylinder, cone, torus, ellipsoid, saddle, null set
-/

namespace LeanKernel

/-! ### The statements -/

/-- The kinds of surface for which the kernel's test of a surface is the condition `Surf.Proper`: every kind but an
ellipsoid (`egg`), whose vectors the test does not ask to be perpendicular, and the six kinds for which the condition
is not stated, an offset ellipsoid (`husk`), a plate, an eave, a bead, a turned conic (`spun`) and a turned cubic
(`lathe`). -/
def Surf.Tested : Surf → Prop
  | .egg .. | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. => False
  | .plane .. | .sphere .. | .cyl .. | .cone .. | .torus .. | .quad .. | .tube .. | .trough .. | .wall .. | .horn ..
  | .saddle .. => True

/-- Whether a surface is of a kind for which the kernel's test is the condition can be decided. -/
instance : DecidablePred Surf.Tested := fun f => by
  cases f <;> first | exact isTrue trivial | exact isFalse id

namespace Spec

/-- The kernel's test of a surface is the condition on its numbers. For a surface whose numbers are fit, of a kind
in `Surf.Tested`, the kernel's test `Surf.proper` holds just when the surface is proper. The kernel's test also
passes surfaces of the other kinds that are not proper (`Surf.exists_proper_not_proper`, `Surf.skewEgg_proper`). -/
def properTest : Prop := ∀ f : Surf, f.Fit → f.Tested → (f.proper = true ↔ f.Proper)

/-- The surfaces of a recipe that the kernel accepts are proper. Let the recipe `s` be fit, and let the kernel accept
it (`s.no = none`). Then each surface of `s` of a kind in `Surf.Tested` is proper. -/
def acceptedProper : Prop := ∀ s : Solid, s.Fit → s.no = none → ∀ f ∈ s.surfsOf, f.Tested → f.Proper

end Spec

end LeanKernel
