import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Proofs.Swept

/-!
# Integrals of functions of the cosine over a full revolution

This file proves three symmetry identities for integrals over `[0, 2π]`, for a continuous `g`: the integral of
`sin θ * g (cos θ)` is zero, the integral of `cos θ * g (cos θ ^ 2)` is zero, and the integral of `g (cos θ)` is twice
its integral over `[0, π]`. They are used to integrate over the sections of elliptic cylinders.

## Main statements

* `LeanKernel.sin_whole`: the integral of `sin θ * g (cos θ)` over a full revolution is zero.
* `LeanKernel.cos_whole`: the integral of `cos θ * g (cos θ ^ 2)` over a full revolution is zero.
* `LeanKernel.half_whole`: the integral of `g (cos θ)` over `[0, 2π]` is twice its integral over `[0, π]`.

## Tags

integral, full revolution, symmetry, sine, cosine
-/

namespace LeanKernel
open Real Set

/-- The integral of `sin θ * g (cos θ)` over `[0, 2π]` is zero. -/
theorem sin_whole {g : ℝ → ℝ} (hg : Continuous g) : ∫ θ in (0 : ℝ)..2 * π, sin θ * g (cos θ) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => sin θ * g (cos θ)) (2 * π)
  simp only [sin_two_pi_sub, cos_two_pi_sub, sub_zero, sub_self, neg_mul, intervalIntegral.integral_neg] at e
  linarith

/-- The integral of `cos θ * g (cos θ ^ 2)` over `[0, 2π]` is zero. -/
theorem cos_whole {g : ℝ → ℝ} (hg : Continuous g) : ∫ θ in (0 : ℝ)..2 * π, cos θ * g (cos θ ^ 2) = 0 := by
  have per : Function.Periodic (fun θ => cos θ * g (cos θ ^ 2)) (2 * π) := fun θ => by simp only [cos_add_two_pi]
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => cos θ * g (cos θ ^ 2)) (3 * π)
  have c3 : ∀ θ, cos (3 * π - θ) = -cos θ := fun θ => by
    rw [show 3 * π - θ = (π - θ) + 2 * π by ring, cos_add_two_pi, cos_pi_sub]
  simp only [c3, neg_sq, neg_mul, intervalIntegral.integral_neg] at e
  rw [show 3 * π - 2 * π = 0 + π by ring, show 3 * π - 0 = 0 + π + 2 * π by ring,
    per.intervalIntegral_add_eq (0 + π) 0, zero_add] at e
  linarith

/-- The integral of `g (cos θ)` over `[0, 2π]` is twice its integral over `[0, π]`. -/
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
