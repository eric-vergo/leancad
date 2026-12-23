import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.NormNum

/-!
# The sign of a real number as an integer

The kernel gives a sign as one of the integers `-1`, `0` and `1`, and compares it with zero. Mathlib's sign of a real
number is a `SignType`. This file proves that the sign as an integer compares with zero as the number does.

## Main statements

* `LeanKernel.sign_cast_neg_iff`, `LeanKernel.sign_cast_pos_iff`, `LeanKernel.sign_cast_nonneg_iff`,
  `LeanKernel.sign_cast_nonpos_iff`, `LeanKernel.sign_cast_eq_zero_iff`, `LeanKernel.sign_cast_eq_one_iff`: one for each
  comparison.

## Tags

sign, real number, integer
-/

namespace LeanKernel

variable {v : ℝ}

/-- The sign of a number is `-1`, `0` or `1` as the number is below, at or above zero. -/
theorem sign_cast_cases (v : ℝ) : v < 0 ∧ ((SignType.sign v : SignType) : ℤ) = -1 ∨
    v = 0 ∧ ((SignType.sign v : SignType) : ℤ) = 0 ∨ 0 < v ∧ ((SignType.sign v : SignType) : ℤ) = 1 := by
  rcases lt_trichotomy v 0 with h | h | h
  · exact .inl ⟨h, by rw [_root_.sign_neg h]; rfl⟩
  · exact .inr (.inl ⟨h, by rw [h, sign_zero]; rfl⟩)
  · exact .inr (.inr ⟨h, by rw [_root_.sign_pos h]; rfl⟩)

/-- A sign is negative exactly where the number is negative. -/
theorem sign_cast_neg_iff : ((SignType.sign v : SignType) : ℤ) < 0 ↔ v < 0 := by
  rcases sign_cast_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [h, h.le]

/-- A sign is positive exactly where the number is positive. -/
theorem sign_cast_pos_iff : 0 < ((SignType.sign v : SignType) : ℤ) ↔ 0 < v := by
  rcases sign_cast_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [h, h.le]

/-- A sign is not negative exactly where the number is not negative. -/
theorem sign_cast_nonneg_iff : 0 ≤ ((SignType.sign v : SignType) : ℤ) ↔ 0 ≤ v := by
  rw [← not_lt, ← not_lt, sign_cast_neg_iff]

/-- A sign is not positive exactly where the number is not positive. -/
theorem sign_cast_nonpos_iff : ((SignType.sign v : SignType) : ℤ) ≤ 0 ↔ v ≤ 0 := by
  rw [← not_lt, ← not_lt, sign_cast_pos_iff]

/-- A sign is zero exactly where the number is zero. -/
theorem sign_cast_eq_zero_iff : ((SignType.sign v : SignType) : ℤ) = 0 ↔ v = 0 := by
  rw [le_antisymm_iff, sign_cast_nonpos_iff, sign_cast_nonneg_iff, le_antisymm_iff]

/-- A sign is one exactly where the number is positive. -/
theorem sign_cast_eq_one_iff : ((SignType.sign v : SignType) : ℤ) = 1 ↔ 0 < v := by
  rcases sign_cast_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [h, h.le]

end LeanKernel
