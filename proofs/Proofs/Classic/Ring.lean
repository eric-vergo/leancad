import Proofs.Classic.RoundVolumes
import Proofs.Profiles

/-!
# The volume of a ring

In this file we prove that the kernel's ring, a tube of radius `r` about a circle of radius `R`, has the volume
`2 * π ^ 2 * R * r ^ 2` where the tube does not reach past the axis. That is the area `π * r ^ 2` of its section times the way
`2 * π * R` of the centre of the section, as Pappus has it.

## Main statements

* `LeanKernel.Classic.mem_solidTorus_iff`: a solid torus by the height along its axis and the distance from it.
* `LeanKernel.Classic.volume_axial_disc`: the volume of a disc of the half-plane beside the z axis, turned about that axis.
* `LeanKernel.Classic.volume_ring`: the volume of `Solid.ring`, about any axis.

## Tags

torus, ring, volume, Pappus
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel.Classic

variable {c a : Space} {R r : ℝ}

/-- A point is in the solid torus where its distance from the axis and its height are in the disc of radius `r` about `(R, 0)`. -/
theorem mem_solidTorus_iff (ha : a ≠ 0) (hR : 0 < R) (hr : 0 ≤ r) (x : Space) : x ∈ solidTorus c a R r ↔
    (√(‖x - c‖ ^ 2 - ⟪‖a‖⁻¹ • a, x - c⟫ ^ 2) - R) ^ 2 + ⟪‖a‖⁻¹ • a, x - c⟫ ^ 2 ≤ r ^ 2 := by
  have n1 : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have an : a = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]
  have perp : ∀ u : Space, ⟪u, a⟫ = 0 ↔ ⟪‖a‖⁻¹ • a, u⟫ = 0 := fun u => by
    rw [real_inner_smul_left, real_inner_comm, mul_eq_zero_iff_left (inv_ne_zero (norm_ne_zero_iff.2 ha))]
  obtain ⟨n, hn⟩ : ∃ n, n = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  rw [← hn] at n1 perp ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪n, x - c⟫ := ⟨_, rfl⟩
  -- The part of `x - c` square to the axis.
  obtain ⟨v, hv⟩ : ∃ v, v = x - c - t • n := ⟨_, rfl⟩
  have xc : x - c = v + t • n := by rw [hv, sub_add_cancel]
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1, one_pow]
  have nv : ⟪n, v⟫ = 0 := by rw [hv, inner_sub_right, real_inner_smul_right, nn, ← ht]; ring
  have xn : ‖x - c‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
    rw [xc, norm_add_sq_real, real_inner_smul_right, real_inner_comm, nv, norm_smul, n1, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← ht, xn, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg v)]
  -- The square of the distance from a point of the circle.
  have far : ∀ u : Space, ⟪n, u⟫ = 0 → ‖u‖ = 1 → dist x (c + R • u) ^ 2 = ‖v‖ ^ 2 + t ^ 2 + R ^ 2 - 2 * R * ⟪v, u⟫ := fun u h0 h1 => by
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, xn, real_inner_smul_right, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, xc,
      inner_add_left, real_inner_smul_left, h0]
    ring
  have mem : x ∈ solidTorus c a R r ↔ ∃ u : Space, ⟪n, u⟫ = 0 ∧ ‖u‖ = 1 ∧ dist x (c + R • u) ≤ r := by
    rw [solidTorus, ← Spec.centreCircle_eq hR, (Solid.isCompact_centreCircle _ _ _).cthickening_eq_biUnion_closedBall hr]
    simp only [Solid.centreCircle, biUnion_image, mem_iUnion, mem_ofPred_eq, mem_closedBall, exists_prop, and_assoc, perp]
  rw [mem]
  constructor
  · rintro ⟨u, h0, h1, h⟩
    have k := pow_le_pow_left₀ dist_nonneg h 2
    rw [far u h0 h1] at k
    have := real_inner_le_norm v u
    rw [h1, mul_one] at this
    nlinarith
  · intro h
    by_cases v0 : v = 0
    · obtain ⟨u, h1, h0⟩ := exists_unit_orthogonal n
      refine ⟨u, h0, h1, (sq_le_sq₀ dist_nonneg hr).1 ?_⟩
      rw [far u h0 h1, v0, inner_zero_left]
      rw [v0, norm_zero] at h
      rw [norm_zero]
      linarith
    · have nz := norm_ne_zero_iff.2 v0
      have h0 : ⟪n, ‖v‖⁻¹ • v⟫ = 0 := by rw [real_inner_smul_right, nv, mul_zero]
      have h1 : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) v0
      refine ⟨_, h0, h1, (sq_le_sq₀ dist_nonneg hr).1 ?_⟩
      rw [far _ h0 h1, real_inner_smul_right, real_inner_self_eq_norm_sq, sq ‖v‖, inv_mul_cancel_left₀ nz]
      linarith

/-- Half the area of a disc of radius `r`, as the integral of the half chords. -/
theorem integral_half_chord (hr : 0 < r) : ∫ t in (-r)..r, √(r ^ 2 - t ^ 2) = Real.pi / 2 * r ^ 2 := by
  have e : ∀ t : ℝ, √(r ^ 2 - (r * t) ^ 2) = r * √(1 - t ^ 2) := fun t => by
    rw [show r ^ 2 - (r * t) ^ 2 = r ^ 2 * (1 - t ^ 2) by ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have h := intervalIntegral.mul_integral_comp_mul_left (a := -1) (b := 1) (f := fun t => √(r ^ 2 - t ^ 2)) (c := r)
  simp only [mul_neg, mul_one, e] at h
  rw [← h, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- The volume of a solid torus whose tube does not reach past the axis. -/
theorem volume_solidTorus (ha : a ≠ 0) (hr : 0 < r) (rR : r ≤ R) :
    volume (solidTorus c a R r) = ENNReal.ofReal (2 * Real.pi ^ 2 * R * r ^ 2) := by
  have R0 := hr.trans_le rR
  let P : Set (ℝ × ℝ) := {z | (√z.2 - R) ^ 2 + z.1 ^ 2 ≤ r ^ 2}
  have hP : MeasurableSet P :=
    (isClosed_le (f := fun z : ℝ × ℝ => (√z.2 - R) ^ 2 + z.1 ^ 2) (by fun_prop) continuous_const).measurableSet
  have e : solidTorus c a R r =
      {x : Space | (⟪‖a‖⁻¹ • a, x - c⟫, ‖x - c‖ ^ 2 - ⟪‖a‖⁻¹ • a, x - c⟫ ^ 2) ∈ P} := Set.ext (mem_solidTorus_iff ha R0 hr.le)
  -- The section at the height `t` is an annulus, between the squares of `R - w` and `R + w` for the half chord `w`.
  have slice : ∀ t ∈ Icc (-r) r, Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) =
      Icc ((R - √(r ^ 2 - t ^ 2)) ^ 2) ((R + √(r ^ 2 - t ^ 2)) ^ 2) := fun t ht => by
    have k : 0 ≤ r ^ 2 - t ^ 2 := sub_nonneg.2 (sq_le_sq' ht.1 ht.2)
    have w0 := Real.sqrt_nonneg (r ^ 2 - t ^ 2)
    have wR : √(r ^ 2 - t ^ 2) ≤ R := ((Real.sqrt_le_left hr.le).2 (sub_le_self _ (sq_nonneg t))).trans rR
    ext s
    have p1 : s ∈ Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) ↔ 0 ≤ s ∧ (√s - R) ^ 2 ≤ r ^ 2 - t ^ 2 :=
      ⟨fun h => ⟨h.2, le_sub_iff_add_le.2 h.1⟩, fun h => ⟨le_sub_iff_add_le.1 h.2, h.1⟩⟩
    rw [p1, Real.sq_le k, mem_Icc]
    constructor
    · rintro ⟨s0, h1, h2⟩
      rw [← Real.sq_sqrt s0]
      exact ⟨pow_le_pow_left₀ (sub_nonneg.2 wR) (by linarith) 2, pow_le_pow_left₀ (Real.sqrt_nonneg s) (by linarith) 2⟩
    · rintro ⟨h1, h2⟩
      have s1 := Real.le_sqrt_of_sq_le h1
      have s2 := (Real.sqrt_le_left (add_nonneg R0.le w0)).2 h2
      exact ⟨(sq_nonneg _).trans h1, by linarith, by linarith⟩
  have fc : Continuous fun t : ℝ => 4 * R * √(r ^ 2 - t ^ 2) := by fun_prop
  have n1 : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  rw [e, Slices.volume_round finrank_euclideanSpace_fin n1 c hP, volume_eq_integral_slices
    (hP.inter (measurableSet_le measurable_const measurable_snd)) (neg_le_self hr.le) fc.continuousOn
    (fun t _ => mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    (fun t ht => by rw [slice t ht, Real.volume_Icc]; ring_nf)
    (fun t ht => by
      refine measure_mono_null (t := ∅) (fun s hs => ht (abs_le.1 (abs_le_of_sq_le_sq ?_ hr.le))) measure_empty
      have : (√s - R) ^ 2 + t ^ 2 ≤ r ^ 2 := hs.1
      linarith [sq_nonneg (√s - R)]),
    ← ENNReal.ofReal_mul Real.pi_pos.le, intervalIntegral.integral_const_mul, integral_half_chord hr]
  congr 1; ring

/-- **The volume of a ring**, about any axis, where its tube does not reach past the axis: the area of the section times the
way of its centre. -/
theorem volume_ring {c a : P3} {R r : Surd} (fc : c.Fit) (fa : a.Fit) (fR : R.Fit) (fr : r.Fit) (a0 : a.toSpace ≠ 0)
    (r0 : 0 < r.val) (rR : r.val ≤ R.val) :
    volume (Solid.ring c a R r).regular = ENNReal.ofReal (Real.pi * r.val ^ 2 * (2 * Real.pi * R.val)) := by
  rw [(Spec.torusRepresents_holds c a R r fc fa fR fr a0 (r0.trans_le rR) r0).regular_eq, volume_solidTorus a0 r0 rR]
  congr 1; ring

/-- The volume of a disc beside the z axis that is turned about that axis, as a circle that is drawn and revolved gives it. The
disc may touch the axis. -/
theorem volume_axial_disc (h : ℝ) (r0 : 0 < r) (rR : r ≤ R) :
    volume (Solid.axial ⁻¹' {z | (z.1 - R) ^ 2 + (z.2 - h) ^ 2 ≤ r ^ 2}) =
      ENNReal.ofReal (Real.pi * r ^ 2 * (2 * Real.pi * R)) := by
  have n1 : ‖(EuclideanSpace.single 2 1 : Space)‖ = 1 := by simp
  have a0 : (EuclideanSpace.single 2 1 : Space) ≠ 0 := norm_ne_zero_iff.1 (n1.trans_ne one_ne_zero)
  have e : Solid.axial ⁻¹' {z | (z.1 - R) ^ 2 + (z.2 - h) ^ 2 ≤ r ^ 2} =
      solidTorus (EuclideanSpace.single 2 h) (EuclideanSpace.single 2 1) R r := by
    ext x
    rw [mem_solidTorus_iff a0 (r0.trans_le rR) r0.le, n1, inv_one, one_smul]
    have i : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), x - EuclideanSpace.single 2 h⟫ = x 2 - h := by
      simp [EuclideanSpace.inner_single_left]
    have n : ‖x - EuclideanSpace.single (2 : Fin 3) h‖ ^ 2 - (x 2 - h) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    rw [i, n]
    rfl
  rw [e, volume_solidTorus a0 r0 rR]
  congr 1; ring

end LeanKernel.Classic
