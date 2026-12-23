import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Volume by slices

In this file we prove that a set's volume is the integral of the areas of its cross-sections along any axis, and that
the volume of a solid of revolution is `π` times the area of its profile, plotted by height and by squared distance
from the axis.

## Main statements

* `Slices.volume_eq_lintegral`: volume by slices, along any axis.
* `Slices.volume_eq_lintegral_cons`: volume by slices along the first coordinate.
* `Slices.map_norm_sq`: in a plane, the squared distance from a point is spread uniformly, with measure `π` per unit.
* `Slices.volume_round`: the volume of a solid of revolution about any axis.

## Implementation notes

We use the squared distance because discs then grow linearly: an annulus from `u` to `v` has area $\pi (v - u)$. So a
cylinder's profile is a rectangle, and the profiles of a cone, a ball and a spheroid lie under a parabola. None of
them is treated as a special case here.

## Tags

Cavalieri's principle, solid of revolution, volume, cross-section
-/

namespace Slices

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a : E}

/-- A height along an axis and a point in the perpendicular subspace give a point, and this map preserves volume. -/
theorem measurePreserving_stack (ha : ‖a‖ = 1) :
    MeasurePreserving fun p : ℝ × (ℝ ∙ a)ᗮ => p.1 • a + (p.2 : E) := by
  have h := ((ℝ ∙ a).orthogonalDecomposition.symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (ℝ ∙ a) (ℝ ∙ a)ᗮ)).comp
    ((LinearIsometryEquiv.toSpanUnitSingleton a ha).measurePreserving.prod (MeasurePreserving.id volume))
  convert h using 1
  ext p
  simp [Submodule.orthogonalDecomposition_symm_apply]

/-- **Cavalieri's principle**: the volume of a set is the integral of the areas of its slices along any axis. -/
theorem volume_eq_lintegral (ha : ‖a‖ = 1) {s : Set E} (hs : MeasurableSet s) :
    volume s = ∫⁻ t : ℝ, volume {y : (ℝ ∙ a)ᗮ | t • a + (y : E) ∈ s} := by
  have h := measurePreserving_stack ha
  rw [← h.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply (h.measurable hs)]
  rfl

/-- The volume of a set of points with `n + 1` coordinates is the integral of the volumes of its
cross-sections along the first. -/
theorem volume_eq_lintegral_cons {n : ℕ} {s : Set (Fin (n + 1) → ℝ)} (hs : MeasurableSet s) :
    volume s =
      ∫⁻ x : ℝ, volume {p : Fin n → ℝ | (Fin.cons x p : Fin (n + 1) → ℝ) ∈ s} := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← e.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (e.measurable hs)]
  refine lintegral_congr fun x => congrArg _ ?_
  ext p
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- In a plane, the squared distance from a point is spread uniformly, with measure `π` per unit. -/
theorem map_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hF : Module.finrank ℝ F = 2) :
    (volume : Measure F).map (fun y => ‖y‖ ^ 2) = ENNReal.ofReal Real.pi • volume.restrict (Ici 0) := by
  have hm : Measurable fun y : F => ‖y‖ ^ 2 := by fun_prop
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have disc (u : ℝ) : (volume : Measure F).map (fun y => ‖y‖ ^ 2) (Iic u) = ENNReal.ofReal Real.pi * ENNReal.ofReal u := by
    rw [Measure.map_apply hm measurableSet_Iic]
    rcases lt_or_ge u 0 with hu | hu
    · have : (fun y : F => ‖y‖ ^ 2) ⁻¹' Iic u = ∅ := by
        ext y; simpa using hu.trans_le (sq_nonneg ‖y‖)
      simp [this, ENNReal.ofReal_of_nonpos hu.le]
    · have : (fun y : F => ‖y‖ ^ 2) ⁻¹' Iic u = closedBall 0 √u := by
        ext y; simp [Real.le_sqrt (norm_nonneg y) hu]
      rw [this, InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by omega), hF, ← ENNReal.ofReal_pow (by positivity),
        Real.sq_sqrt hu, mul_comm]
      simp
  have flat (u : ℝ) : (ENNReal.ofReal Real.pi • (volume.restrict (Ici 0) : Measure ℝ)) (Iic u) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal u := by
    rw [smul_apply, Measure.restrict_apply measurableSet_Iic, inter_comm, Ici_inter_Iic, Real.volume_Icc, sub_zero,
      smul_eq_mul]
  have step (μ : Measure ℝ) {u v : ℝ} (h : u < v) (hu : μ (Iic u) ≠ ∞) : μ (Ioc u v) = μ (Iic v) - μ (Iic u) := by
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 h.le) measurableSet_Iic.nullMeasurableSet hu]
  have fin (u : ℝ) : ENNReal.ofReal Real.pi * ENNReal.ofReal u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ioc' _ _ (fun u v h => ?_) fun u v h => ?_
  · exact ne_top_of_le_ne_top (disc v ▸ fin v) (measure_mono Ioc_subset_Iic_self)
  · rw [step _ h (disc u ▸ fin u), step _ h (flat u ▸ fin u), disc, disc, flat, flat]

/-- The volume of a solid of revolution whose axis passes through the origin. -/
theorem volume_round_zero (hE : Module.finrank ℝ E = 3) (ha : ‖a‖ = 1) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    volume {x : E | (⟪a, x⟫, ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) ∈ P} = ENNReal.ofReal Real.pi * volume (P ∩ {p | 0 ≤ p.2}) := by
  have hF : Module.finrank ℝ (ℝ ∙ a)ᗮ = 2 := by
    have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at ha)
  have hs : MeasurableSet {x : E | (⟪a, x⟫, ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) ∈ P} := by
    have : Measurable fun x : E => (⟪a, x⟫, ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) := by fun_prop
    exact this hP
  have hP' : MeasurableSet (P ∩ {p : ℝ × ℝ | 0 ≤ p.2}) := hP.inter (measurableSet_le measurable_const measurable_snd)
  have hm : Measurable fun y : (ℝ ∙ a)ᗮ => ‖y‖ ^ 2 := by fun_prop
  rw [volume_eq_lintegral ha hs, Measure.volume_eq_prod, Measure.prod_apply hP',
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hP')]
  refine lintegral_congr fun t => ?_
  have hT : MeasurableSet (Prod.mk t ⁻¹' P) := measurable_prodMk_left hP
  have e : {y : (ℝ ∙ a)ᗮ | t • a + (y : E) ∈ {x : E | (⟪a, x⟫, ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) ∈ P}} =
      (fun y => ‖y‖ ^ 2) ⁻¹' (Prod.mk t ⁻¹' P) := by
    ext y
    have hy : ⟪a, (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    have h1 : ⟪a, t • a + (y : E)⟫ = t := by simp [inner_add_right, inner_smul_right, hy, ha]
    have h2 : ‖t • a + (y : E)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, hy, norm_smul, ha]; simp
    simp only [mem_ofPred_eq, mem_preimage, h1, h2, add_sub_cancel_left]
  rw [e, ← Measure.map_apply hm hT, map_norm_sq hF, smul_apply, Measure.restrict_apply hT, smul_eq_mul]
  rfl

/-- The volume of a solid of revolution about any axis is `π` times the area of its profile in height and squared
distance. -/
theorem volume_round (hE : Module.finrank ℝ E = 3) (ha : ‖a‖ = 1) (c : E) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    volume {x : E | (⟪a, x - c⟫, ‖x - c‖ ^ 2 - ⟪a, x - c⟫ ^ 2) ∈ P} =
      ENNReal.ofReal Real.pi * volume (P ∩ {p | 0 ≤ p.2}) := by
  rw [← volume_round_zero hE ha hP]
  have hm : Measurable fun x : E => (⟪a, x⟫, ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) := by fun_prop
  exact (measurePreserving_sub_right volume c).measure_preimage (hm hP).nullMeasurableSet

end Slices
