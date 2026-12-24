import Proofs.Classic.Statements
import Proofs.Classic.RoundVolumes

/-!
# Two crossing cylinders

In this file we prove that the common part of two cylinders of one radius `r`, whose axes cross at a right angle, has the volume
`16 / 3 * r ^ 3` (`Classic.crossedCylinders`). The planes along both axes cut it in squares.

## Main statements

* `LeanKernel.Classic.volume_crossed`: the volume in coordinates.
* `LeanKernel.Classic.crossedCylinders_holds`: the volume for two cylinders of the kernel, in any place and direction.

## Tags

Steinmetz solid, bicylinder, volume, cylinder
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel.Classic

variable {r : ℝ}

theorem isClosed_crossed (r : ℝ) : IsClosed {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2} :=
  (isClosed_le (f := fun x : Fin 3 → ℝ => x 0 ^ 2 + x 1 ^ 2) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun x : Fin 3 → ℝ => x 0 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const)

/-- The common part of the two cylinders, by the heights along the two axes and square to both. -/
theorem volume_crossed (r0 : 0 ≤ r) :
    volume {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2} = ENNReal.ofReal (16 / 3 * r ^ 3) := by
  have hs : MeasurableSet {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2} :=
    (isClosed_crossed r).measurableSet
  rw [Slices.volume_eq_lintegral_cons hs]
  -- The section at the height `t` is a square.
  have slice : ∀ t : ℝ, volume {y : Fin 2 → ℝ | (Fin.cons t y : Fin 3 → ℝ) ∈
      {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2}} =
      (Icc (-r) r).indicator (fun t => ENNReal.ofReal (4 * (r ^ 2 - t ^ 2))) t := fun t => by
    have e : {y : Fin 2 → ℝ | (Fin.cons t y : Fin 3 → ℝ) ∈
        {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2}} =
        {y | t ^ 2 + y 0 ^ 2 ≤ r ^ 2 ∧ t ^ 2 + y 1 ^ 2 ≤ r ^ 2} := rfl
    rw [e]
    by_cases ht : t ∈ Icc (-r) r
    · have k : 0 ≤ r ^ 2 - t ^ 2 := sub_nonneg.2 (sq_le_sq' ht.1 ht.2)
      have b : {y : Fin 2 → ℝ | t ^ 2 + y 0 ^ 2 ≤ r ^ 2 ∧ t ^ 2 + y 1 ^ 2 ≤ r ^ 2} =
          Icc (fun _ => -√(r ^ 2 - t ^ 2)) (fun _ => √(r ^ 2 - t ^ 2)) := by
        ext y
        simp only [mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_two, ← le_sub_iff_add_le', Real.sq_le k]
        tauto
      rw [indicator_of_mem ht, b, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by
        have := Real.sqrt_nonneg (r ^ 2 - t ^ 2); linarith)]
      congr 1
      linear_combination 4 * Real.mul_self_sqrt k
    · rw [indicator_of_notMem ht]
      refine measure_mono_null (t := ∅) (fun y hy => ht (abs_le.1 (abs_le_of_sq_le_sq ?_ r0))) measure_empty
      nlinarith [hy.1, sq_nonneg (y 0)]
  have fc : Continuous fun t : ℝ => 4 * (r ^ 2 - t ^ 2) := by fun_prop
  rw [lintegral_congr slice, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    fc.continuousOn.integrableOn_Icc ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht =>
      mul_nonneg zero_le_four (sub_nonneg.2 (sq_le_sq' ht.1 ht.2)))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self r0), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  congr 1
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  ring

/-- Three mutually square directions, of which the last two are given. -/
theorem exists_basis {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (uv : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space, b 1 = u ∧ b 2 = v := by
  have o : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict ![0, u, v]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact hu
      · exact hv
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ ne
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl ne
      · exact uv
      · exact (real_inner_comm _ _).trans uv
      · exact absurd rfl ne
  obtain ⟨b, hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 1 (by simp), hb 2 (by simp)⟩

/-- The volume of the common part of two cylinders whose axes cross in `c`. -/
theorem volume_solidCylinder_inter {c p q p' q' : Space} (r0 : 0 < r) (hc : c ∈ segment ℝ p q) (hc' : c ∈ segment ℝ p' q')
    (sq : ⟪q - p, q' - p'⟫ = 0) (h1 : r ≤ dist p c) (h2 : r ≤ dist q c) (h1' : r ≤ dist p' c) (h2' : r ≤ dist q' c) :
    volume (solidCylinder p q r ∩ solidCylinder p' q' r) = ENNReal.ofReal (16 / 3 * r ^ 3) := by
  have ends : ∀ {p q : Space}, c ∈ segment ℝ p q → r ≤ dist p c → p ≠ q := fun hc hp e => by
    rw [e, segment_same, mem_singleton_iff] at hc
    rw [e, hc, dist_self] at hp
    exact hp.not_gt r0
  have ne := ends hc h1
  have ne' := ends hc' h1'
  obtain ⟨b, b1, b2⟩ := exists_basis (norm_direction ne) (norm_direction ne')
    (by rw [real_inner_smul_left, real_inner_smul_right, sq, mul_zero, mul_zero])
  have norm : ∀ y : Space, ‖y‖ ^ 2 = ⟪b 0, y⟫ ^ 2 + ⟪b 1, y⟫ ^ 2 + ⟪b 2, y⟫ ^ 2 := fun y => by
    rw [← b.sum_sq_inner_right y, Fin.sum_univ_three]
  have e : solidCylinder p q r ∩ solidCylinder p' q' r = (fun x => x - c) ⁻¹' (b.repr ⁻¹' ((WithLp.ofLp : Space → R3) ⁻¹'
      {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2})) := by
    ext x
    rw [mem_inter_iff, mem_solidCylinder_iff ne hc r0.le, mem_solidCylinder_iff ne' hc' r0.le, ← b1, ← b2, norm]
    simp only [mem_preimage, mem_ofPred_eq, b.repr_apply_apply]
    constructor
    · rintro ⟨⟨-, a⟩, -, a'⟩; constructor <;> linarith
    · rintro ⟨a, a'⟩
      have k1 := abs_le.1 (abs_le_of_sq_le_sq (show ⟪b 1, x - c⟫ ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg ⟪b 0, x - c⟫]) r0.le)
      have k2 := abs_le.1 (abs_le_of_sq_le_sq (show ⟪b 2, x - c⟫ ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg ⟪b 0, x - c⟫]) r0.le)
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hs : MeasurableSet {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 0 ^ 2 + x 2 ^ 2 ≤ r ^ 2} :=
    (isClosed_crossed r).measurableSet
  have m1 := hs.preimage (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  have m2 := b.repr.continuous.measurable m1
  rw [e, (measurePreserving_sub_right volume c).measure_preimage m2.nullMeasurableSet,
    b.repr.measurePreserving.measure_preimage m1.nullMeasurableSet,
    (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage hs.nullMeasurableSet, volume_crossed r0.le]

theorem crossedCylinders_holds : crossedCylinders := by
  intro c p q p' q' r fc fp fq fp' fq' fr r0 hc hc' sq far
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at far
  obtain ⟨h1, h2, h1', h2'⟩ := far
  have ends : ∀ {p q : Space}, c.toSpace ∈ segment ℝ p q → r.val ≤ dist p c.toSpace → p ≠ q := fun hc hp e => by
    rw [e, segment_same, mem_singleton_iff] at hc
    rw [e, hc, dist_self] at hp
    exact hp.not_gt r0
  rw [(Spec.cylinderRepresents_holds p q r fp fq fr (ends hc h1) r0).volume_inter
    (Spec.cylinderRepresents_holds p' q' r fp' fq' fr (ends hc' h1') r0)]
  exact volume_solidCylinder_inter r0 hc hc' sq h1 h2 h1' h2'

end LeanKernel.Classic
