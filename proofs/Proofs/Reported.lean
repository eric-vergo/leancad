import LeanKernel.Measure
import Proofs.ValSign
import Proofs.WellFormed

/-!
# What a report and a sign rest on

The theorems about the kernel's exact numbers, enclosures and closed forms ask that the numbers are well formed. This
file states that where the kernel gives a report, a sign or a part of a closed surface, it has tested that itself, so
that nothing is asked of the recipe there.

## Main definitions

* `LeanKernel.Solid.FitOfNo`: a recipe that `Solid.no` gives no reason against is well formed.
* `LeanKernel.Solid.FitOfReport`: a recipe with a report is well formed, and so are the volume and the area reported.
* `LeanKernel.Val.SignSpec`: the sign that `Val.sign?` gives is the sign of the measure, for every measure.
* `LeanKernel.OverWholeSpec`: `overWhole` gives the part of a closed surface that differs from a sum by the multiple of
  the whole that it says.

## Tags

report, well formed, sign, measure
-/

namespace LeanKernel

/-- A recipe that the kernel accepts is well formed. -/
def Solid.FitOfNo : Prop := ∀ s : Solid, s.no = none → s.Fit

/-- Where the kernel gives a report for a recipe, the recipe is well formed, and so are its volume and area. -/
def Solid.FitOfReport : Prop := ∀ (s : Solid) (r : Report), s.report = .ok r →
  s.Fit ∧ r.volume.Fit ∧ ∀ a, r.area = some a → a.Fit

/-- Where `Val.sign?` gives a sign for a measure, it is the sign of its value. -/
def Val.SignSpec : Prop := ∀ (a : Val) (s : ℤ), a.sign? = some s → (SignType.sign a.val : ℤ) = s

/-- Where `overWhole` reduces an area by `k` times that of the whole surface, what it gives is at least zero and less
than the whole. -/
def OverWholeSpec : Prop := ∀ (what : String) (whole sum part : Val) (k : ℤ), overWhole what whole sum = .ok (part, k) →
  part.val = sum.val - k * whole.val ∧ 0 ≤ part.val ∧ part.val < whole.val

end LeanKernel
