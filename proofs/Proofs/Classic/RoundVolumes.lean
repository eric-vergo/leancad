import Proofs.RepresentsHolds
import Proofs.Slices

/-!
# Volumes of cylinders and cones, and of differences and intersections

In this file we compute the volume of a cylinder and of a truncated cone about any axis, by slices, and show that the volume
of a regularized difference or intersection of two solids is that of the difference or intersection of their sets.

## Main statements

* `LeanKernel.volume_solidFrustum`, `LeanKernel.volume_solidCylinder`, `LeanKernel.volume_solidCone`.
* `LeanKernel.Solid.Represents.volume_diff`, `LeanKernel.Solid.Represents.volume_inter`.

## Tags

volume, cylinder, cone, truncated cone, regularized set
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel

/-! ### Differences and intersections -/

namespace Solid.Represents

variable {s t : Solid} {A B : Set Space}

/-- A represented set and the point set of its recipe differ by a set of volume zero. -/
theorem ae_eq (h : s.Represents A) : s.points =ᵐ[volume] A := h.regular_eq ▸ (regular_ae_eq_points h.tame).symm

/-- The volume of a regularized difference is that of the difference. -/
theorem volume_diff (hs : s.Represents A) (ht : t.Represents B) : volume (s \ t).regular = volume (A \ B) := by
  have h := Spec.diffRepresents_holds s t A B hs ht
  rw [h.regular_eq, h.volume_eq]
  exact measure_congr (hs.ae_eq.diff ht.ae_eq)

/-- The volume of a regularized intersection is that of the intersection. -/
theorem volume_inter (hs : s.Represents A) (ht : t.Represents B) : volume (s ∩ t).regular = volume (A ∩ B) := by
  have h := Spec.interRepresents_holds s t A B hs ht
  rw [h.regular_eq, h.volume_eq]
  exact measure_congr (hs.ae_eq.inter ht.ae_eq)

end Solid.Represents

/-! ### The area under a graph -/

/-- A set of the plane whose slice over each `t` between `lo` and `hi` has the length `f t`, and that has no other points, has
the integral of `f` for its area. -/
theorem volume_eq_integral_slices {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) {lo hi : ℝ} (h : lo ≤ hi) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) (f0 : ∀ t ∈ Icc lo hi, 0 ≤ f t)
    (on : ∀ t ∈ Icc lo hi, volume (Prod.mk t ⁻¹' P) = ENNReal.ofReal (f t))
    (off : ∀ t ∉ Icc lo hi, volume (Prod.mk t ⁻¹' P) = 0) :
    volume P = ENNReal.ofReal (∫ t in lo..hi, f t) := by
  have e : ∀ t, volume (Prod.mk t ⁻¹' P) = (Icc lo hi).indicator (fun t => ENNReal.ofReal (f t)) t := fun t => by
    by_cases m : t ∈ Icc lo hi
    · rw [indicator_of_mem m, on t m]
    · rw [indicator_of_notMem m, off t m]
  rw [Measure.volume_eq_prod, Measure.prod_apply hP, lintegral_congr e, lintegral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall f0))).symm

/-! ### Directions -/

/-- A direction square to a given one. -/
theorem exists_unit_orthogonal (u : Space) : ∃ v : Space, ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  have : Nontrivial (ℝ ∙ u)ᗮ := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    have a := (ℝ ∙ u).finrank_add_finrank_orthogonal
    have b := finrank_span_le_card (R := ℝ) ({u} : Set Space)
    rw [toFinset_singleton, Finset.card_singleton] at b
    rw [finrank_euclideanSpace_fin] at a
    omega
  obtain ⟨v, hv⟩ := exists_norm_eq (ℝ ∙ u)ᗮ (zero_le_one' ℝ)
  exact ⟨v, hv, Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2⟩

/-! ### Cylinders and cones -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E}

/-- The direction from `p` to `q`, of length one. -/
theorem norm_direction (h : p ≠ q) : ‖‖q - p‖⁻¹ • (q - p)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 h.symm)

/-- The square of the distance from the line through two points, by the height along the line. -/
theorem sq_infDist_line (h : p ≠ q) (x : E) :
    infDist x line[ℝ, p, q] ^ 2 = ‖x - p‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ ^ 2 := by
  have n : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  rw [Spec.infDist_line h, dist_eq_norm, ← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, real_inner_comm]
  field_simp
  ring

/-- A truncated cone by the height along its axis and the square of the distance from it. -/
theorem mem_solidFrustum_iff (h : p ≠ q) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : E) :
    x ∈ solidFrustum p q r s ↔ ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ ∈ Icc 0 ‖q - p‖ ∧
      ‖x - p‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ ^ 2 ≤
        (r + ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ / ‖q - p‖ * (s - r)) ^ 2 := by
  have n : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  rw [← sq_infDist_line h]
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ := ⟨_, rfl⟩
  have e : ⟪x - p, q - p⟫ = t * ‖q - p‖ := by
    rw [ht, real_inner_smul_left, real_inner_comm]; field_simp
  rw [← ht]
  simp only [solidFrustum, mem_ofPred_eq, e, AffineMap.lineMap_apply_module', smul_eq_mul, mem_Icc, sq ‖q - p‖,
    mul_div_mul_right _ _ n.ne', mul_nonneg_iff_of_pos_right n, mul_le_mul_iff_of_pos_right n]
  refine and_congr_right fun m => ?_
  have k : 0 ≤ r + t / ‖q - p‖ * (s - r) := by
    have a := div_nonneg m.1 n.le
    have b := (div_le_one n).2 m.2
    nlinarith [mul_nonneg a hs, mul_nonneg (sub_nonneg.2 b) hr]
  rw [sq_le_sq₀ infDist_nonneg k, add_comm r]

/-- A cylinder, by the height along its axis from a point `c` of the axis and the square of the distance from it. -/
theorem mem_solidCylinder_iff (h : p ≠ q) {c : E} (hc : c ∈ segment ℝ p q) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    x ∈ solidCylinder p q r ↔ ⟪‖q - p‖⁻¹ • (q - p), x - c⟫ ∈ Icc (-dist p c) (dist q c) ∧
      ‖x - c‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - c⟫ ^ 2 ≤ r ^ 2 := by
  have n : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  have u1 := norm_direction h
  obtain ⟨u, hu⟩ : ∃ u, u = ‖q - p‖⁻¹ • (q - p) := ⟨_, rfl⟩
  have qp : q - p = ‖q - p‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ n.ne', one_smul]
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ p q ▸ hc : c ∈ AffineMap.lineMap p q '' Icc (0 : ℝ) 1)
  have e1 : dist p (AffineMap.lineMap p q t) = t * ‖q - p‖ := by
    rw [dist_left_lineMap, Real.norm_of_nonneg t0, dist_comm, dist_eq_norm]
  have e2 : dist q (AffineMap.lineMap p q t) = (1 - t) * ‖q - p‖ := by
    rw [dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.2 t1), dist_comm, dist_eq_norm]
  have e3 : x - p = (x - AffineMap.lineMap p q t) + (t * ‖q - p‖) • u := by
    rw [AffineMap.lineMap_apply_module', mul_smul, ← qp]; abel
  rw [← Spec.solidFrustum_self, mem_solidFrustum_iff h hr hr, ← hu, e1, e2, e3]
  rw [← hu] at u1
  have i : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, u1, one_pow]
  rw [inner_add_right, real_inner_smul_right, i, mul_one, norm_add_sq_real, real_inner_smul_right, norm_smul, u1, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm]
  simp only [mem_Icc, sub_self, mul_zero, add_zero]
  refine and_congr ?_ (iff_of_eq (by ring_nf))
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The volume of a truncated cone of the radii `r` and `s`. -/
theorem volume_solidFrustum (hE : Module.finrank ℝ E = 3) (h : p ≠ q) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume (solidFrustum p q r s) = ENNReal.ofReal (Real.pi / 3 * ‖q - p‖ * (r ^ 2 + r * s + s ^ 2)) := by
  have n : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  let f : ℝ → ℝ := fun t => (r + t / ‖q - p‖ * (s - r)) ^ 2
  have fc : Continuous f := by fun_prop
  let P : Set (ℝ × ℝ) := {z | z.1 ∈ Icc 0 ‖q - p‖ ∧ z.2 ≤ f z.1}
  have hP : MeasurableSet P :=
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_snd (fc.comp continuous_fst))).measurableSet
  have e : solidFrustum p q r s =
      {x : E | (⟪‖q - p‖⁻¹ • (q - p), x - p⟫, ‖x - p‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - p⟫ ^ 2) ∈ P} :=
    Set.ext (mem_solidFrustum_iff h hr hs)
  have slice : ∀ t ∈ Icc 0 ‖q - p‖, Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) = Icc 0 (f t) := fun t ht => by
    ext y; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨ht, k.2⟩, k.1⟩⟩
  rw [e, Slices.volume_round hE (norm_direction h) p hP, volume_eq_integral_slices
    (hP.inter (measurableSet_le measurable_const measurable_snd)) n.le fc.continuousOn (fun t _ => sq_nonneg _)
    (fun t ht => by rw [slice t ht, Real.volume_Icc, sub_zero])
    (fun t ht => by
      rw [show Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) = ∅ from eq_empty_of_forall_notMem fun y k => ht k.1.1, measure_empty]),
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  have i : ∫ t in (0 : ℝ)..‖q - p‖, f t = ‖q - p‖ * (r ^ 2 + r * s + s ^ 2) / 3 := by
    have d : ∀ t ∈ uIcc 0 ‖q - p‖, HasDerivAt
        (fun t => r ^ 2 * t + r * (s - r) / ‖q - p‖ * t ^ 2 + (s - r) ^ 2 / ‖q - p‖ ^ 2 / 3 * t ^ 3) (f t) t := fun t _ => by
      have := (((hasDerivAt_id t).const_mul (r ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (r * (s - r) / ‖q - p‖))).add
        ((hasDerivAt_pow 3 t).const_mul ((s - r) ^ 2 / ‖q - p‖ ^ 2 / 3))
      convert! this using 1
      simp only [f]; push_cast; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (fc.intervalIntegrable _ _)]
    field_simp; ring
  rw [i]; ring

/-- The volume of a cylinder. -/
theorem volume_solidCylinder (hE : Module.finrank ℝ E = 3) (h : p ≠ q) {r : ℝ} (hr : 0 ≤ r) :
    volume (solidCylinder p q r) = ENNReal.ofReal (Real.pi * r ^ 2 * ‖q - p‖) := by
  rw [← Spec.solidFrustum_self, volume_solidFrustum hE h hr hr]
  congr 1; ring

/-- The volume of a cone: a third of that of the cylinder on its base. -/
theorem volume_solidCone (hE : Module.finrank ℝ E = 3) (h : p ≠ q) {r : ℝ} (hr : 0 ≤ r) :
    volume (solidCone p q r) = ENNReal.ofReal (Real.pi / 3 * r ^ 2 * ‖q - p‖) := by
  rw [solidCone, volume_solidFrustum hE h hr le_rfl]
  congr 1; ring

end

end LeanKernel
