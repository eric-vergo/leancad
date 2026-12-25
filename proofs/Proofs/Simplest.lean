import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanKernel

/-!
# Simplest fractions

This file proves that the fraction chosen to represent an angle's decimal value lies in the interval it was searched
for in.

## Main statements

* `LeanKernel.simplest_mem`: for two positive bounds, `simplest n lo hi` lies between them.

## Tags

simplest fraction, continued fraction, rational approximation, angle
-/

namespace LeanKernel

/-- For bounds `0 < lo ≤ hi`, `simplest n lo hi` lies between `lo` and `hi`, whatever the step count `n`. -/
theorem simplest_mem (n : ℕ) : ∀ lo hi : ℚ, 0 < lo → lo ≤ hi → lo ≤ simplest n lo hi ∧ simplest n lo hi ≤ hi := by
  induction n with
  | zero => intro lo hi _ h; exact ⟨le_refl _, h⟩
  | succ n ih =>
    intro lo hi h0 h
    have hk : ((lo.floor : ℤ) : ℚ) ≤ lo := Rat.floor_le lo
    have hk' : lo < ((lo.floor : ℤ) : ℚ) + 1 := by exact_mod_cast Rat.lt_floor_add_one lo
    simp only [simplest]
    split_ifs with h1 h2
    · exact ⟨le_refl _, h⟩
    · exact ⟨hk'.le, h2⟩
    · have hl : 0 < lo - (lo.floor : ℤ) := sub_pos.mpr (lt_of_le_of_ne hk h1)
      have hh : 0 < hi - (lo.floor : ℤ) := by linarith
      obtain ⟨a, b⟩ := ih (1 / (hi - (lo.floor : ℤ))) (1 / (lo - (lo.floor : ℤ))) (by positivity)
        (one_div_le_one_div_of_le hl (by linarith))
      have hs : 0 < simplest n (1 / (hi - (lo.floor : ℤ))) (1 / (lo - (lo.floor : ℤ))) := lt_of_lt_of_le (by positivity) a
      constructor
      · have := (le_div_iff₀ hl).mp b
        have : lo - (lo.floor : ℤ) ≤ 1 / simplest n (1 / (hi - (lo.floor : ℤ))) (1 / (lo - (lo.floor : ℤ))) := by
          rw [le_div_iff₀ hs]; linarith
        linarith
      · have := (div_le_iff₀ hh).mp a
        have : 1 / simplest n (1 / (hi - (lo.floor : ℤ))) (1 / (lo - (lo.floor : ℤ))) ≤ hi - (lo.floor : ℤ) := by
          rw [div_le_iff₀ hs]; linarith
        linarith

end LeanKernel
