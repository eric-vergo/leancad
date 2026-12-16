/-
`Face.heightAlong`, the integral of the height of a plane above the section of an elliptic cylinder, over the length of the
section between two places on it.
-/
import Proofs.Swept
import Proofs.Squared

namespace LeanKernel
open Real Set

/-- Once round, the sine against what goes by the cosine comes to nothing. -/
theorem sin_whole {g : ℝ → ℝ} (hg : Continuous g) : ∫ θ in (0 : ℝ)..2 * π, sin θ * g (cos θ) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => sin θ * g (cos θ)) (2 * π)
  simp only [sin_two_pi_sub, cos_two_pi_sub, sub_zero, sub_self, neg_mul, intervalIntegral.integral_neg] at e
  linarith

/-- Once round, the cosine against what goes by its square comes to nothing. -/
theorem cos_whole {g : ℝ → ℝ} (hg : Continuous g) : ∫ θ in (0 : ℝ)..2 * π, cos θ * g (cos θ ^ 2) = 0 := by
  have per : Function.Periodic (fun θ => cos θ * g (cos θ ^ 2)) (2 * π) := fun θ => by simp only [cos_add_two_pi]
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => cos θ * g (cos θ ^ 2)) (3 * π)
  have c3 : ∀ θ, cos (3 * π - θ) = -cos θ := fun θ => by
    rw [show 3 * π - θ = (π - θ) + 2 * π by ring, cos_add_two_pi, cos_pi_sub]
  simp only [c3, neg_sq, neg_mul, intervalIntegral.integral_neg] at e
  rw [show 3 * π - 2 * π = 0 + π by ring, show 3 * π - 0 = 0 + π + 2 * π by ring,
    per.intervalIntegral_add_eq (0 + π) 0, zero_add] at e
  linarith

/-- Once round, what goes by the cosine comes to twice as much as over half the turn. -/
theorem half_whole {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..2 * π, g (cos θ) = 2 * ∫ θ in (0 : ℝ)..π, g (cos θ) := by
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun θ => g (cos θ)) MeasureTheory.volume a b :=
    fun a b => (hg.comp continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 π) (ii π (2 * π))]
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun θ => g (cos θ)) (2 * π)
  simp only [cos_two_pi_sub, sub_zero] at e
  rw [show 2 * π - π = π by ring] at e
  rw [← e]; ring

end LeanKernel
