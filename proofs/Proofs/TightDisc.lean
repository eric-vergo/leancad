import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Proofs.TightDrawn

/-!
# The volume of a set of revolution

This file proves that the volume of a set of points that is told by the squared distance from an axis and the place along it is a multiple
of the area of a plane set.

## Main statements

* `LeanKernel.Tight.disc_volume`: the points of the plane whose squared distance from the origin is in a set have `π` times its length.
* `LeanKernel.Tight.round_volume`: the volume of a set of revolution, as that of a set one of whose coordinates does not matter.

## Tags

solid of revolution, cylindrical coordinates, Fubini's theorem
-/

namespace LeanKernel
namespace Tight

open MeasureTheory

/-! ### The plane -/

theorem disc_interval (a b : ℝ) : volume {z : ℂ | ‖z‖ ^ 2 ∈ Set.Ioo a b} = ENNReal.ofReal Real.pi * volume (Set.Ioo a b ∩ Set.Ici 0) := by
  have ball (r : ℝ) (h : 0 ≤ r) : volume (Metric.ball (0 : ℂ) √r) = ENNReal.ofReal Real.pi * ENNReal.ofReal r := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt h, mul_comm]
    congr 1
    exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
  rcases le_or_gt b 0 with hb | hb
  · have e1 : {z : ℂ | ‖z‖ ^ 2 ∈ Set.Ioo a b} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun _ => hb.trans (sq_nonneg _)
    have e2 : Set.Ioo a b ∩ Set.Ici 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      exact fun h => absurd (h.1.2.trans_le hb) (not_lt.2 h.2)
    rw [e1, e2]; simp
  rcases lt_or_ge a 0 with ha | ha
  · have e1 : {z : ℂ | ‖z‖ ^ 2 ∈ Set.Ioo a b} = Metric.ball 0 √b := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, mem_ball_zero_iff]
      rw [Real.lt_sqrt (norm_nonneg z)]
      exact and_iff_right (ha.trans_le (sq_nonneg _))
    have e2 : Set.Ioo a b ∩ Set.Ici 0 = Set.Ico 0 b := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [e1, e2, ball b hb.le, Real.volume_Ico, sub_zero]
  · rcases le_or_gt b a with ab | ab
    · rw [Set.Ioo_eq_empty (not_lt.2 ab)]; simp
    have e1 : {z : ℂ | ‖z‖ ^ 2 ∈ Set.Ioo a b} = Metric.ball 0 √b \ Metric.closedBall 0 √a := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
      rw [Real.lt_sqrt (norm_nonneg z), and_comm]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · have := Real.sqrt_lt_sqrt ha h
        rwa [Real.sqrt_sq (norm_nonneg z)] at this
      · have := mul_self_lt_mul_self (Real.sqrt_nonneg a) h
        rwa [Real.mul_self_sqrt ha, ← sq] at this
    have e2 : Set.Ioo a b ∩ Set.Ici 0 = Set.Ioo a b := Set.inter_eq_left.2 fun x h => (ha.trans_lt h.1).le
    have shut : volume (Metric.closedBall (0 : ℂ) √a) = ENNReal.ofReal Real.pi * ENNReal.ofReal a := by
      rw [← ball a ha, Complex.volume_closedBall, Complex.volume_ball]
    have sub : Metric.closedBall (0 : ℂ) √a ⊆ Metric.ball 0 √b := Metric.closedBall_subset_ball (Real.sqrt_lt_sqrt ha ab)
    rw [e1, e2, measure_sdiff sub measurableSet_closedBall.nullMeasurableSet (by rw [shut]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne),
      ball b hb.le, shut, Real.volume_Ioo, ENNReal.ofReal_sub b ha, ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top]

/-- The points of the plane whose squared distance from the origin is in a set have `π` times the length of what is not below zero in it. -/
theorem disc_volume {B : Set ℝ} (hB : MeasurableSet B) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ∈ B} = ENNReal.ofReal Real.pi * volume (B ∩ Set.Ici 0) := by
  have mf : Measurable fun z : ℂ => ‖z‖ ^ 2 := by fun_prop
  have key : (volume : Measure ℂ).map (fun z => ‖z‖ ^ 2) = ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ici 0) := by
    have on (a b : ℝ) : (volume : Measure ℂ).map (fun z => ‖z‖ ^ 2) (Set.Ioo a b) =
        (ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ici 0)) (Set.Ioo a b) := by
      rw [Measure.map_apply mf measurableSet_Ioo, smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul]
      exact disc_interval a b
    have : IsLocallyFiniteMeasure ((volume : Measure ℂ).map fun z => ‖z‖ ^ 2) := ⟨fun x =>
      ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
        rw [on, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_left).trans_lt measure_Ioo_lt_top)⟩⟩
    exact Real.measure_ext_Ioo_rat fun a b => on a b
  have e : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ∈ B} = Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | ‖z‖ ^ 2 ∈ B} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Complex.sq_norm, Complex.normSq_apply, Complex.measurableEquivRealProd_symm_apply]
    rw [sq, sq]
  rw [e, (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage (s := {z : ℂ | ‖z‖ ^ 2 ∈ B}) (mf hB).nullMeasurableSet]
  have := congrArg (· B) key
  rw [Measure.map_apply mf hB, smul_apply, Measure.restrict_apply hB, smul_eq_mul] at this
  exact this

/-! ### Space -/

/-- The vector product of `a` and `e`. -/
def cross_ (a e : R3) : R3 := ![a 1 * e 2 - a 2 * e 1, a 2 * e 0 - a 0 * e 2, a 0 * e 1 - a 1 * e 0]

/-- The product of two vectors. -/
def dot_ (a b : R3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The square of the distance from the line through `c` along `a`, as a share of that of `e` from 0. -/
noncomputable def off_ (c a e p : R3) : ℝ := dot_ (cross_ a (p - c)) (cross_ a (p - c)) / (dot_ a a * dot_ e e)

/-- The place along that line, as a multiple of `a` from `c`. -/
noncomputable def along_ (c a p : R3) : ℝ := dot_ a (p - c) / dot_ a a

/-- The volume of a set of points that is told by the distance from an axis and the place along it. -/
theorem round_volume {c a e : R3} (qa : 0 < dot_ a a) (qe : 0 < dot_ e e) (ae : dot_ a e = 0) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    volume {p : R3 | (off_ c a e p, along_ c a p) ∈ A} =
      ENNReal.ofReal (dot_ e e * √(dot_ a a)) * (ENNReal.ofReal Real.pi * volume (A ∩ Set.Ici 0 ×ˢ Set.univ)) := by
  set q := dot_ a a with hq
  set m := dot_ e e with hm
  have s0 : 0 < √q := Real.sqrt_pos.2 qa
  have ss : √q * √q = q := Real.mul_self_sqrt qa.le
  -- The coordinates along `e`, along a vector as long and perpendicular to both, and along `a`.
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![e 0, cross_ a e 0 / √q, a 0; e 1, cross_ a e 1 / √q, a 1; e 2, cross_ a e 2 / √q, a 2]
  have value (t : R3) (i : Fin 3) : Matrix.toLin' M t i = t 0 * e i + t 1 * (cross_ a e i / √q) + t 2 * a i := by
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [M] <;> ring
  have det : M.det = -(m * √q) ∨ M.det = m * √q := by
    have : M.det * √q = m * q ∨ M.det * √q = -(m * q) := by
      left
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, cross_]
      simp only [dot_] at ae hq hm
      field_simp
      rw [hq, hm]
      linear_combination (-(a 0 * e 0 + a 1 * e 1 + a 2 * e 2)) * ae
    rcases this with h | h
    · right; exact mul_right_cancel₀ s0.ne' (by rw [h, mul_assoc, ss])
    · left; exact mul_right_cancel₀ s0.ne' (by rw [h, neg_mul, mul_assoc, ss])
  have size : |LinearMap.det (Matrix.toLin' M)| = m * √q := by
    rw [LinearMap.det_toLin']
    rcases det with h | h
    · rw [h, abs_neg, abs_of_pos (mul_pos qe s0)]
    · rw [h, abs_of_pos (mul_pos qe s0)]
  have d0 : LinearMap.det (Matrix.toLin' M) ≠ 0 := fun h => by rw [h, abs_zero] at size; exact (mul_pos qe s0).ne size
  have back : Matrix.toLin' M ⁻¹' ((· + c) ⁻¹' {p : R3 | (off_ c a e p, along_ c a p) ∈ A}) =
      split 2 ⁻¹' {x | (x.2.1 ^ 2 + x.2.2 ^ 2, x.1) ∈ A} := by
    ext t
    have w : Matrix.toLin' M t + c - c = Matrix.toLin' M t := add_sub_cancel_right _ _
    have h1 : along_ c a (Matrix.toLin' M t + c) = t 2 := by
      rw [along_, w, ← hq, div_eq_iff qa.ne', hq]
      simp only [dot_, value, cross_, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [dot_] at ae
      field_simp
      linear_combination (√q * t 0) * ae
    have h2 : off_ c a e (Matrix.toLin' M t + c) = t 0 ^ 2 + t 1 ^ 2 := by
      rw [off_, w, ← hq, ← hm, div_eq_iff (mul_pos qa qe).ne']
      have hr : (√q)⁻¹ * (√q)⁻¹ * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) = 1 := by
        change _ * q = 1
        rw [← mul_inv, ss, inv_mul_cancel₀ qa.ne']
      rw [hq, hm]
      simp only [dot_, value, cross_, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv]
      simp only [dot_] at ae
      generalize (√q)⁻¹ = r at hr ⊢
      linear_combination (-(a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * (t 0 ^ 2 + t 1 ^ 2)) * ae +
        (t 1 ^ 2 * ((a 1 * e 2 - a 2 * e 1) ^ 2 + (a 2 * e 0 - a 0 * e 2) ^ 2 + (a 0 * e 1 - a 1 * e 0) ^ 2)) * hr
    change (off_ c a e (Matrix.toLin' M t + c), along_ c a (Matrix.toLin' M t + c)) ∈ A ↔ (t 0 ^ 2 + t 1 ^ 2, t 2) ∈ A
    rw [h1, h2]
  have mo : Measurable fun x : ℝ × ℝ × ℝ => (x.2.1 ^ 2 + x.2.2 ^ 2, x.1) := by fun_prop
  have whole := Measure.addHaar_preimage_linearMap (volume : Measure R3) d0 ((· + c) ⁻¹' {p : R3 | (off_ c a e p, along_ c a p) ∈ A})
  rw [back, measure_preimage_add_right, (split_preserving 2).measure_preimage (s := {x | (x.2.1 ^ 2 + x.2.2 ^ 2, x.1) ∈ A}) (mo hA).nullMeasurableSet, abs_inv, size] at whole
  have flat : volume {x : ℝ × ℝ × ℝ | (x.2.1 ^ 2 + x.2.2 ^ 2, x.1) ∈ A} = ENNReal.ofReal Real.pi * volume (A ∩ Set.Ici 0 ×ˢ Set.univ) := by
    have m1 : MeasurableSet (A ∩ Set.Ici 0 ×ˢ (Set.univ : Set ℝ)) := hA.inter (measurableSet_Ici.prod MeasurableSet.univ)
    rw [Measure.volume_eq_prod, Measure.prod_apply (s := {x : ℝ × ℝ × ℝ | (x.2.1 ^ 2 + x.2.2 ^ 2, x.1) ∈ A}) (mo hA), Measure.volume_eq_prod, Measure.prod_apply_symm m1, ← lintegral_const_mul]
    · refine lintegral_congr fun h => ?_
      have := disc_volume (B := {l | (l, h) ∈ A}) (hA.preimage (by fun_prop))
      refine this.trans ?_
      congr 2
      ext l; simp
    · exact measurable_measure_prodMk_right m1
  rw [← flat]
  have k := mul_pos qe s0
  rw [whole, ← mul_assoc, ← ENNReal.ofReal_mul k.le, mul_inv_cancel₀ k.ne', ENNReal.ofReal_one, one_mul]

end Tight
end LeanKernel
