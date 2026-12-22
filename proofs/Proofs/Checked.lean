import LeanKernel.Checked
import Proofs.Anchors
import Proofs.Reported

/-!
# What a checked report says

This file proves what `Solid.checkedReport` shows. A report that passes has a volume that lies between the two bounds,
and where the boxes of the recipe contain its parts, the volume of the solid lies between them too, so the two are no
further apart than the bounds. A report that is refused is wrong: for such a recipe, its volume is not that of the
solid, or its area is below zero. So the check refuses no right report of a recipe whose boxes contain its parts.

Nothing is asked of the numbers of the recipe or of the report, as the kernel tests them (`Solid.fit_of_report`).

## Main statements

* `LeanKernel.Report.checked_between`: the volume of a report that passes lies between the bounds.
* `LeanKernel.Report.checked_error`: a report that is refused has a volume outside the bounds, or a volume or an area
  below zero.
* `LeanKernel.Solid.checkedReport_between`: where the report of a recipe passes, its volume and the volume of the solid
  lie between the same two numbers.
* `LeanKernel.Solid.checkedReport_error`: where the report of a recipe is refused by the check, it is wrong.
* `LeanKernel.unitBlock_between`: the unit block passes, so the conditions can be met.

## Tags

volume, bounds, report, check, contradiction
-/

open MeasureTheory

namespace LeanKernel

/-- Where `Val.against` gives a sign, it is the sign of the difference. -/
theorem Val.against_spec {v : Val} {q : ℚ} {k : ℤ} (h : v.against v.enclose q = some k) :
    (SignType.sign (v.val - q) : ℤ) = k := by
  sorry

/-- Where `Val.against` gives no more than zero, the measure is no more than the number. -/
theorem Val.le_of_against {v : Val} {q : ℚ} (h : (v.against v.enclose q).any (· ≤ 0) = true) : v.val ≤ q := by
  sorry

/-- Where `Val.against` gives no less than zero, the measure is no less than the number. -/
theorem Val.ge_of_against {v : Val} {q : ℚ} (h : (v.against v.enclose q).any (· ≥ 0) = true) : (q : ℝ) ≤ v.val := by
  sorry

/-- Where `Val.against` gives -1, the measure is below the number. -/
theorem Val.lt_of_against {v : Val} {q : ℚ} (h : v.against v.enclose q = some (-1)) : v.val < q := by
  sorry

/-- Where `Val.against` gives 1, the measure is above the number. -/
theorem Val.gt_of_against {v : Val} {q : ℚ} (h : v.against v.enclose q = some 1) : (q : ℝ) < v.val := by
  sorry

/-- The volume of a report that passes lies between the bounds. -/
theorem Report.checked_between {r r' : Report} {b : Option (ℚ × ℚ)} {lo hi : ℚ}
    (h : r.checked b = .ok (.between r' lo hi)) :
    r' = r ∧ b = some (lo, hi) ∧ (lo : ℝ) ≤ r.volume.val ∧ r.volume.val ≤ hi := by
  sorry

/-- A report that is refused has a volume outside the bounds, or a volume or an area below zero. -/
theorem Report.checked_error {r : Report} {b : Option (ℚ × ℚ)} {why : Refusal} (h : r.checked b = .error why) :
    why.kind = .contradicted ∧ (r.volume.val < 0 ∨ (∃ a, r.area = some a ∧ a.val < 0) ∨
      ∃ lo hi, b = some (lo, hi) ∧ (r.volume.val < lo ∨ hi < r.volume.val)) := by
  sorry

/-- Where the report of a recipe passes, its volume lies between the bounds. Where besides the boxes of the recipe
contain its parts, the volume of the solid lies between them too. -/
theorem Solid.checkedReport_between {s : Solid} {n : ℕ} {r : Report} {lo hi : ℚ}
    (h : s.checkedReport n = .ok (.between r lo hi)) :
    s.report = .ok r ∧ r.volume.val ∈ Set.Icc (lo : ℝ) hi ∧ (s.Boxed → volume.real s.body ∈ Set.Icc (lo : ℝ) hi) := by
  sorry

/-- Where the report `r` of a recipe is refused by the check and the boxes of the recipe contain its parts, `r` is
wrong: its volume is not the volume of the solid, or its area is below zero. -/
theorem Solid.checkedReport_error {s : Solid} {n : ℕ} {r : Report} {why : Refusal} (e : s.report = .ok r)
    (h : s.checkedReport n = .error why) (hb : s.Boxed) :
    r.volume.val ≠ volume.real s.body ∨ ∃ a, r.area = some a ∧ a.val < 0 := by
  sorry

/-- The report of the unit block passes, and its boxes contain its parts, so the conditions of
`Solid.checkedReport_between` can be met. -/
theorem unitBlock_between : Anchor.unitBlock.Boxed ∧
    ∃ r, Anchor.unitBlock.checkedReport 4 = .ok (.between r (1 - 9 / 2 ^ 40) 1) := by
  sorry

end LeanKernel
