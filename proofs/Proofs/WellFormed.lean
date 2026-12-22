import Proofs.Bounds
import Proofs.Closed

/-!
# Tests that a number, a surface or a measure is well formed

Nearly every theorem about the kernel asks that the numbers it is about are well formed: `Surd.Fit`, `Surf.Fit`,
`Solid.Fit` and `Val.Fit`. The kernel tests this where a report or a sign rests on it. This file states that each of its
tests decides exactly that property.

## Main definitions

* `LeanKernel.Surd.FitsIff`, `LeanKernel.Surf.FitsIff`, `LeanKernel.Swing.FitsIff`, `LeanKernel.Val.FitsIff`: the
  statements that the tests of a number, a surface, an integral and a measure are right.

## Tags

well formed, square root, surface, measure, decision procedure
-/

namespace LeanKernel

/-- `Surd.fits` holds for a number just when it is well formed. -/
def Surd.FitsIff : Prop := ∀ x : Surd, x.fits = true ↔ x.Fit

/-- `Surf.fits` holds for a surface just when its numbers are well formed. -/
def Surf.FitsIff : Prop := ∀ f : Surf, f.fits = true ↔ f.Fit

/-- `Swing.fits` holds for an integral just when it is well formed. -/
def Swing.FitsIff : Prop := ∀ x : Swing, x.fits = true ↔ x.Fit

/-- `Val.fits` holds for a measure just when it is well formed. -/
def Val.FitsIff : Prop := ∀ a : Val, a.fits = true ↔ a.Fit

/-- Either side of the test of a number can hold: `√2` is well formed, and `√(-1)`, written by hand, is not. -/
example : (Surd.ext 0 1 2).fits = true ∧ (Surd.ext 0 1 (-1)).fits = false := by decide +kernel

end LeanKernel
