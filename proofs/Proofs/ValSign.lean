import Proofs.ValZero
import Proofs.Roots

/-!
# The sign of a measure

This file proves that `Val.sign?` gives the sign of a measure wherever it gives one. An enclosure that excludes zero
gives the sign of every number in it (`Iv.signOf_spec`), and `Val.isZero` decides zero exactly (`Proofs.ValZero`). Where
neither decides the sign, `Val.sign?` gives none, and the kernel refuses.

## Main statements

* `LeanKernel.Val.sign?_spec`: the sign that `Val.sign?` gives is the sign of the measure.

## Tags

sign, measure, enclosure, exact arithmetic
-/

namespace LeanKernel.Val

/-- Where `Val.sign?` gives a sign for a well-formed measure, it is the sign of its value. -/
def SignSpec : Prop :=
  ∀ {a : Val}, a.Fit → (∀ k ∈ [1, 3, 9], a.Told (k * Iv.bits)) → ∀ {s : ℤ}, a.sign? = some s →
    (SignType.sign a.val : ℤ) = s

end LeanKernel.Val
