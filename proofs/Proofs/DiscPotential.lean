import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The integral of the Cauchy kernel over a disc

In this file we integrate `(ζ - w)⁻¹` over the points `w` of a disc about `0` that has `ζ` in it. The kernel is not bounded, but
it is integrable, with a bound that does not depend on `ζ`.

## Main statements

* `LeanKernel.Planar.integrableOn_inv_sub`: the kernel is integrable over a disc.
* `LeanKernel.Planar.integral_norm_inv_sub_le`: a bound on the integral of its norm.
* `LeanKernel.Planar.integral_inv_sub`: its integral is `π` times the conjugate of `ζ`.

## Tags

Cauchy transform, disc, polar coordinates
-/

open Set MeasureTheory Metric Real
open scoped ENNReal ComplexConjugate

namespace LeanKernel.Planar

theorem lintegral_inv_ball (ρ : ℝ) : ∫⁻ w in ball (0 : ℂ) ρ, ‖w‖ₑ⁻¹ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  calc _ ≤ ∫⁻ p in polarCoord.target, (Ioo 0 ρ ×ˢ Ioo (-π) π).indicator (fun _ => 1) p := by
        refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp => ?_
        have h0 : 0 < p.1 := hp.1
        have e : ‖Complex.polarCoord.symm p‖ₑ = ENNReal.ofReal p.1 := by
          rw [← ofReal_norm, Complex.norm_polarCoord_symm, abs_of_pos h0]
        by_cases m : Complex.polarCoord.symm p ∈ ball (0 : ℂ) ρ
        · have k : p ∈ Ioo 0 ρ ×ˢ Ioo (-π) π := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos h0] at m
            exact ⟨⟨h0, m⟩, hp.2⟩
          rw [indicator_of_mem m, indicator_of_mem k, e, smul_eq_mul,
            ENNReal.mul_inv_cancel (by simpa using h0) ENNReal.ofReal_ne_top]
        · rw [indicator_of_notMem m]; simp
    _ ≤ ∫⁻ p : ℝ × ℝ, (Ioo 0 ρ ×ˢ Ioo (-π) π).indicator (fun _ => 1) p := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_one, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        congr 2 <;> ring

theorem lintegral_inv_sub {ζ : ℂ} {R : ℝ} (h : ‖ζ‖ < R) :
    ∫⁻ w in ball (0 : ℂ) R, ‖(ζ - w)⁻¹‖ₑ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * π) := by
  refine le_trans ?_ (lintegral_inv_ball (2 * R))
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_left_eq_self ((ball (0 : ℂ) (2 * R)).indicator fun w => ‖w‖ₑ⁻¹) ζ]
  refine lintegral_mono fun w => ?_
  by_cases m : w ∈ ball (0 : ℂ) R
  · have k : ζ - w ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff] at m ⊢
      exact (norm_sub_le _ _).trans_lt (by linarith)
    rw [indicator_of_mem m, indicator_of_mem k]
    rcases eq_or_ne (ζ - w) 0 with e | e
    · simp [e]
    · exact (eNorm_inv e).le
  · rw [indicator_of_notMem m]; exact zero_le

theorem measurable_inv_sub (ζ : ℂ) : Measurable fun w : ℂ => (ζ - w)⁻¹ := (measurable_const.sub measurable_id).inv

theorem integrableOn_inv_sub {ζ : ℂ} {R : ℝ} (h : ‖ζ‖ < R) : IntegrableOn (fun w : ℂ => (ζ - w)⁻¹) (ball 0 R) :=
  ⟨(measurable_inv_sub ζ).aestronglyMeasurable, (lintegral_inv_sub h).trans_lt (by finiteness)⟩

theorem integral_norm_inv_sub_le {ζ : ℂ} {R : ℝ} (h : ‖ζ‖ < R) :
    ∫ w in ball (0 : ℂ) R, ‖(ζ - w)⁻¹‖ ≤ 2 * R * (2 * π) := by
  have R0 : 0 < R := (norm_nonneg _).trans_lt h
  rw [integral_norm_eq_lintegral_eNorm (measurable_inv_sub ζ).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact lintegral_inv_sub h

/-- The mean of the kernel over a circle about `0`. -/
theorem integral_inv_sub_circle {ζ : ℂ} (h0 : ζ ≠ 0) {r : ℝ} (r0 : 0 < r) (ne : r ≠ ‖ζ‖) :
    ∫ θ in Ioo (-π) π, (ζ - circleMap 0 r θ)⁻¹ = if r < ‖ζ‖ then 2 * π / ζ else 0 := by
  have off : ∀ θ, ζ - circleMap 0 r θ ≠ 0 := fun θ e => ne (by
    rw [sub_eq_zero.1 e]; simp [abs_of_pos r0])
  have cont : Continuous fun θ => (ζ - circleMap 0 r θ)⁻¹ :=
    (continuous_const.sub (continuous_circleMap 0 r)).inv₀ off
  have per : Function.Periodic (fun θ => (ζ - circleMap 0 r θ)⁻¹) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 r θ]
  have shift : ∫ θ in Ioo (-π) π, (ζ - circleMap 0 r θ)⁻¹ = ∫ θ in (0 : ℝ)..2 * π, (ζ - circleMap 0 r θ)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have := per.intervalIntegral_add_eq (-π) 0
    rwa [zero_add, show -π + 2 * π = π by ring] at this
  have key : ζ * ∫ θ in (0 : ℝ)..2 * π, (ζ - circleMap 0 r θ)⁻¹ = 2 * π - (∮ w in C(0, r), (w - ζ)⁻¹) / Complex.I := by
    have e : (∮ w in C(0, r), (w - ζ)⁻¹) / Complex.I = -∫ θ in (0 : ℝ)..2 * π, circleMap 0 r θ * (ζ - circleMap 0 r θ)⁻¹ := by
      rw [circleIntegral, ← intervalIntegral.integral_neg, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have := off θ
      have : circleMap 0 r θ - ζ ≠ 0 := fun k => this (by rw [← neg_sub, k, neg_zero])
      simp only [deriv_circleMap, smul_eq_mul]
      field_simp [Complex.I_ne_zero, off θ]
      ring
    rw [e, sub_neg_eq_add, ← intervalIntegral.integral_const_mul]
    have c : (2 * π : ℂ) = ∫ _ in (0 : ℝ)..2 * π, (1 : ℂ) := by simp
    have ci : IntervalIntegrable (fun θ => circleMap 0 r θ * (ζ - circleMap 0 r θ)⁻¹) volume 0 (2 * π) :=
      ((continuous_circleMap 0 r).mul cont).intervalIntegrable _ _
    rw [c, ← intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ci]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := off θ
    field_simp
    ring
  rw [shift]
  split_ifs with c
  · have z : (∮ w in C(0, r), (w - ζ)⁻¹) = 0 := by
      refine DiffContOnCl.circleIntegral_eq_zero r0.le (DifferentiableOn.diffContOnCl fun w hw => ?_)
      rw [closure_ball _ r0.ne', mem_closedBall_zero_iff] at hw
      have : w - ζ ≠ 0 := fun e => by rw [sub_eq_zero.1 e] at hw; linarith
      fun_prop (disch := assumption)
    rw [z, zero_div, sub_zero] at key
    rw [← key]; field_simp
  · have m : ζ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_ne (not_lt.1 c) ne.symm
    rw [circleIntegral.integral_sub_inv_of_mem_ball m, mul_div_assoc, div_self Complex.I_ne_zero, mul_one, sub_self] at key
    exact (mul_eq_zero.1 key).resolve_left h0

/-- The integral of the Cauchy kernel over a disc about `0`. -/
theorem integral_inv_sub {ζ : ℂ} {R : ℝ} (h : ‖ζ‖ < R) : ∫ w in ball (0 : ℂ) R, (ζ - w)⁻¹ = π * conj ζ := by
  rcases eq_or_ne ζ 0 with rfl | h0
  · have e := integral_neg_eq_self ((ball (0 : ℂ) R).indicator fun w => (0 - w)⁻¹) volume
    rw [← integral_indicator measurableSet_ball]
    have : ∀ w, (ball (0 : ℂ) R).indicator (fun w => (0 - w)⁻¹) (-w) = -(ball (0 : ℂ) R).indicator (fun w => (0 - w)⁻¹) w := by
      intro w
      by_cases m : w ∈ ball (0 : ℂ) R
      · have k : -w ∈ ball (0 : ℂ) R := by simpa using m
        rw [indicator_of_mem m, indicator_of_mem k]; simp [inv_neg]
      · have k : -w ∉ ball (0 : ℂ) R := by simpa using m
        rw [indicator_of_notMem m, indicator_of_notMem k, neg_zero]
    simp only [this, integral_neg] at e
    simp only [map_zero, mul_zero]
    exact CharZero.neg_eq_self_iff.1 e
  set f := (ball (0 : ℂ) R).indicator fun w => (ζ - w)⁻¹ with hf
  have R0 : 0 < R := (norm_nonneg _).trans_lt h
  have fm : Measurable f := (measurable_inv_sub ζ).indicator measurableSet_ball
  have int : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) (Ioi 0 ×ˢ Ioo (-π) π) := by
    have pm : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    refine ⟨(measurable_fst.smul (fm.comp pm)).aestronglyMeasurable, ?_⟩
    have := Complex.lintegral_comp_polarCoord_symm fun w => ‖f w‖ₑ
    have fin : ∫⁻ w, ‖f w‖ₑ < ⊤ := ((integrableOn_inv_sub h).integrable_indicator measurableSet_ball).2
    rw [← this] at fin
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_) fin
    rw [eNorm_smul, smul_eq_mul, Real.eNorm_eq_ofReal (le_of_lt hp.1)]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have inner : ∀ r ∈ Ioi (0 : ℝ), r ≠ ‖ζ‖ → ∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ)) =
      (Ioo 0 ‖ζ‖).indicator (fun r => (r : ℂ) * (2 * π / ζ)) r := by
    intro r r0 ne
    have r0 : 0 < r := r0
    have c : ∀ θ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := fun θ => by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]; simp
    by_cases l : r < R
    · have m : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) R := fun θ => by simpa [abs_of_pos r0] using l
      simp only [c, hf, indicator_of_mem (m _)]
      rw [integral_smul, integral_inv_sub_circle h0 r0 ne]
      split_ifs with k
      · rw [indicator_of_mem (show r ∈ Ioo 0 ‖ζ‖ from ⟨r0, k⟩), Complex.real_smul]
      · rw [indicator_of_notMem (fun q : r ∈ Ioo 0 ‖ζ‖ => k q.2), smul_zero]
    · have m : ∀ θ, circleMap 0 r θ ∉ ball (0 : ℂ) R := fun θ => by simpa [abs_of_pos r0] using l
      simp only [c, hf, indicator_of_notMem (m _), smul_zero, integral_zero]
      rw [indicator_of_notMem (fun q : r ∈ Ioo 0 ‖ζ‖ => l (q.2.trans h))]
  have ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ)) =
      (Ioo 0 ‖ζ‖).indicator (fun r => (r : ℂ) * (2 * π / ζ)) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume ‖ζ‖)] with r m ne
    exact inner r m ne
  rw [integral_congr_ae ae, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self,
    integral_mul_const, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (norm_nonneg _), _root_.integral_id]
  have n : (ζ : ℂ) * conj ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have z : conj ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) / ζ := by rw [← n]; field_simp
  rw [z]; push_cast; ring

end LeanKernel.Planar
