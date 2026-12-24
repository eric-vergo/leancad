import Proofs.ArcTurned
import Proofs.Classic.Statements
import Proofs.Reported
import Proofs.Similar
import Proofs.Slices

/-!
# Pappus: the volume of a solid of revolution

In this file we prove the theorem of Pappus on volumes, first for sets and then for the solids that `Solid.revolvePath` makes of
an outline of segments and circular arcs (`Classic.pappus`).

For any measurable set of the half-plane beside the axis, the volume of the solid that it sweeps is `2 * π` times the integral of
the distance from the axis over it. For a bounded measurable set beside the axis that has some area, that integral is the area times the
distance of the centroid from the axis.

## Main statements

* `LeanKernel.Classic.volume_revolved`: the volume by that integral, for any measurable set and about any axis.
* `LeanKernel.Classic.volume_revolved_eq_centroid`: the volume by the way of the centroid, for a bounded measurable set beside
  the axis that has some area.
* `LeanKernel.Classic.pappus_holds`: the volume of a revolved outline of segments and circular arcs.
* `LeanKernel.Classic.pappus_placed`: the same for such a solid that is placed by a frame that the kernel accepts, and so stands about another axis.

## Tags

Pappus, Guldinus, centroid, volume, solid of revolution
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel

/-! ### The volume of a set turned about an axis -/

namespace Classic

/-- The numbers from zero whose root is in a set have for their measure the integral of `2 * x` over it. -/
theorem volume_sqrt_preimage {A : Set ℝ} (hA : MeasurableSet A) :
    volume {s : ℝ | 0 ≤ s ∧ √s ∈ A} = ∫⁻ x in A, ENNReal.ofReal (2 * x) := by
  have e : {s : ℝ | 0 ≤ s ∧ √s ∈ A} = (fun x => x ^ 2) '' (A ∩ Ici 0) := by
    ext s
    constructor
    · rintro ⟨h0, h⟩; exact ⟨√s, ⟨h, Real.sqrt_nonneg s⟩, Real.sq_sqrt h0⟩
    · rintro ⟨x, ⟨h, h0⟩, rfl⟩
      refine ⟨sq_nonneg x, ?_⟩
      change √(x ^ 2) ∈ A
      rwa [Real.sqrt_sq h0]
  have d : ∀ x ∈ A ∩ Ici 0, HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * x) (A ∩ Ici 0) x := fun x _ => by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have mono : MonotoneOn (fun x : ℝ => x ^ 2) (A ∩ Ici 0) := fun x hx y _ h => pow_le_pow_left₀ hx.2 h 2
  rw [e, ← lintegral_deriv_eq_volume_image_of_monotoneOn (hA.inter measurableSet_Ici) d mono,
    ← lintegral_inter_add_sdiff (fun x => ENNReal.ofReal (2 * x)) A (measurableSet_Ici (a := (0 : ℝ))),
    setLIntegral_eq_zero (hA.diff measurableSet_Ici) fun x hx => ENNReal.ofReal_of_nonpos (by
      linarith [not_le.1 (show ¬ 0 ≤ x from hx.2)]), add_zero]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pappus, for sets.** The points whose distance from the axis through `c` in the direction `a`, with their height along it,
is in the set `P`, have the volume that `2 * π` times the integral of the distance over `P` gives. The points of `P` with a
distance below zero count nothing on either side. -/
theorem volume_revolved (hE : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) (c : E) {P : Set (ℝ × ℝ)}
    (hP : MeasurableSet P) : volume {x : E | (√(‖x - c‖ ^ 2 - ⟪a, x - c⟫ ^ 2), ⟪a, x - c⟫) ∈ P} =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in P, ENNReal.ofReal p.1 := by
  let Q : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ (√z.2, z.1) ∈ P}
  have hQ : MeasurableSet Q := (measurableSet_le measurable_const measurable_snd).inter
    ((show Measurable fun z : ℝ × ℝ => (√z.2, z.1) by fun_prop) hP)
  have e : {x : E | (√(‖x - c‖ ^ 2 - ⟪a, x - c⟫ ^ 2), ⟪a, x - c⟫) ∈ P} =
      {x : E | (⟪a, x - c⟫, ‖x - c‖ ^ 2 - ⟪a, x - c⟫ ^ 2) ∈ Q} := by
    ext x
    have k : 0 ≤ ‖x - c‖ ^ 2 - ⟪a, x - c⟫ ^ 2 := by
      have := abs_real_inner_le_norm a (x - c)
      rw [ha, one_mul] at this
      exact sub_nonneg.2 (sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2)
    exact ⟨fun h => ⟨k, h⟩, fun h => h.2⟩
  have sub : Q ∩ {z | 0 ≤ z.2} = Q := inter_eq_left.2 fun z hz => hz.1
  have hf : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 * p.1) := by fun_prop
  have slices : volume Q = ∫⁻ p in P, ENNReal.ofReal (2 * p.1) := by
    rw [← lintegral_indicator hP, Measure.volume_eq_prod, Measure.prod_apply hQ,
      lintegral_prod_symm _ (hf.indicator hP).aemeasurable]
    refine lintegral_congr fun t => ?_
    have m : MeasurableSet {x : ℝ | (x, t) ∈ P} := measurable_prodMk_right hP
    refine (volume_sqrt_preimage m).trans ?_
    rw [← lintegral_indicator m]
    rfl
  rw [e, Slices.volume_round hE ha c hQ, sub, slices]
  simp_rw [ENNReal.ofReal_mul zero_le_two]
  rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc, mul_comm (ENNReal.ofReal Real.pi)]

end

/-- The same about the z axis. -/
theorem volume_preimage_axial {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    volume (Solid.axial ⁻¹' P) = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in P, ENNReal.ofReal p.1 := by
  rw [← volume_revolved finrank_euclideanSpace_fin (a := (EuclideanSpace.single 2 1 : Space)) (by simp) 0 hP]
  congr 1
  ext x
  have n : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  simp only [mem_preimage, mem_ofPred_eq, Solid.axial, sub_zero, EuclideanSpace.inner_single_left, map_one, one_mul, n,
    add_sub_cancel_right]

/-! ### The centroid -/

section Centroid

variable {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (bd : Bornology.IsBounded P) (front : ∀ p ∈ P, 0 ≤ p.1)
include bd

theorem integrableOn_id : IntegrableOn (fun p : ℝ × ℝ => p) P := by
  obtain ⟨R, hR⟩ := bd.subset_closedBall 0
  exact (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR

/-- For a bounded set with some area, the area times the first coordinate of the centroid is the integral of the first coordinate. -/
theorem measureReal_mul_centroid (h0 : volume P ≠ 0) : volume.real P * (centroid P).1 = ∫ p in P, p.1 := by
  have h1 : volume.real P ≠ 0 := (measureReal_ne_zero_iff bd.measure_lt_top.ne).2 h0
  rw [centroid, setAverage_eq, Prod.smul_fst, smul_eq_mul, mul_inv_cancel_left₀ h1]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (integrableOn_id bd)).symm

include hP front

/-- The centroid of a bounded measurable set beside the axis that has some area is off the axis. -/
theorem centroid_pos (h0 : volume P ≠ 0) : 0 < (centroid P).1 := by
  have i : IntegrableOn (fun p : ℝ × ℝ => p.1) P := (integrableOn_id bd).fst
  have pos : 0 < ∫ p in P, p.1 := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hP).2 (.of_forall front)) i).2 ?_
    have axis : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
      have : {p : ℝ × ℝ | p.1 = 0} = {0} ×ˢ univ := by ext p; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have : volume (Function.support (fun p : ℝ × ℝ => p.1) ∩ P) = volume P := by
      have e : Function.support (fun p : ℝ × ℝ => p.1) ∩ P = P \ {p | p.1 = 0} := by
        ext p; exact and_comm
      rw [e, measure_sdiff_null axis]
    rw [this]
    exact h0.bot_lt
  rw [← measureReal_mul_centroid bd h0] at pos
  exact pos_of_mul_pos_right pos measureReal_nonneg

/-- **Pappus, for sets, by the centroid.** For a bounded measurable set beside the axis that has some area, the volume that it
sweeps is its area times the length of the way of its centroid. -/
theorem volume_revolved_eq_centroid (h0 : volume P ≠ 0) :
    volume (Solid.axial ⁻¹' P) = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) := by
  have i : IntegrableOn (fun p : ℝ × ℝ => p.1) P := (integrableOn_id bd).fst
  rw [volume_preimage_axial hP, ← ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' hP).2 (.of_forall front)),
    ← measureReal_mul_centroid bd h0, ← ofReal_measureReal bd.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul measureReal_nonneg]
  congr 1; ring

end Centroid

end Classic

/-! ### The region of an outline -/

namespace Planar

variable {ps : List Arch} (h : Ring ps)
include h

/-- A simple closed outline cuts off some points. -/
theorem Ring.nonempty_inside : (inside (curves ps)).Nonempty := by
  by_contra none
  -- Then the winding number is zero about every point off the outline, but it changes across a side.
  have zero : ∀ z ∉ web ps, turns ps z = 0 := fun z hz => by
    obtain ⟨τ, -, val⟩ := h.exists_turns
    exact (val z hz).2 fun k => none ⟨z, k⟩
  have thin := thin_web h.good
  obtain ⟨p, mp⟩ := List.exists_mem_of_length_pos h.pos
  have hp := h.side p mp
  obtain ⟨l, m, rfl⟩ := List.append_of_mem mp
  rcases hp with hp | hp
  · obtain ⟨y, hy, off, ya, yb⟩ := hp.exists_top
    obtain ⟨k, hk⟩ := turns_across h.good h.round (fun q mq => h.off_others (others_of_split mq) hy ya yb) off
    have in_ : y ∈ closure (interior p.cap) := by rw [hp.closure_interior]; exact hp.curve_sub hy
    have out : y ∈ closure p.capᶜ := by rw [closure_compl]; exact hp.curve_out y hy
    obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure isOpen_interior in_ hk
    obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure hp.closed_cap.isOpen_compl out hk
    have e1 := (e1 o1).1 (interior_subset c1)
    have e2 := (e2 o2).2 c2
    rw [zero _ o1] at e1
    rw [zero _ o2] at e2
    rcases hp.turned with t | t <;> omega
  · have mid := midpoint_mem_openSegment p.a p.b
    have ms := openSegment_subset_segment ℝ _ _ mid
    have ya : midpoint ℝ p.a p.b ≠ p.a := fun e => hp.ne (left_mem_openSegment_iff.1 (e ▸ mid))
    have yb : midpoint ℝ p.a p.b ≠ p.b := fun e => hp.ne (right_mem_openSegment_iff.1 (e ▸ mid))
    obtain ⟨k, hk⟩ := turns_beside_straight (fun q mq => h.good q (by
      rcases List.mem_append.1 mq with n | n
      · exact List.mem_append_left _ n
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ n))) h.round hp.cap_eq
      (fun q mq => h.off_others (others_of_split mq) (hp.curve_eq ▸ ms) ya yb) ms ya yb
    have y0 := cross2_eq_zero_of_mem ms
    obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure (isOpen_left p.a p.b 1) (mem_closure_left hp.ne y0 (by norm_num)) hk
    obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure (isOpen_left p.a p.b (-1)) (mem_closure_left hp.ne y0 (by norm_num)) hk
    simp only [mem_ofPred_eq] at c1 c2
    have e1 := e1 o1
    have e2 := e2 o2
    rw [zero _ o1, ite_eq_left (by linarith)] at e1
    rw [zero _ o2, ite_eq_right (by linarith)] at e2
    omega

/-- The points that a simple closed outline cuts off are bounded. -/
theorem Ring.isBounded_inside : Bornology.IsBounded (inside (curves ps)) := by
  obtain ⟨x, hx⟩ := h.nonempty_inside
  exact hx.2.subset fun y hy => h.one x hx y hy ▸ mem_connectedComponentIn hy.1

end Planar

/-! ### Revolved outlines -/

namespace Classic

theorem pappus_holds : pappus := by
  intro start legs s f1 f2 fl ar ok
  have fs : Planar.FitP start := ⟨f1, f2⟩
  obtain ⟨h, past, -⟩ := Planar.revolvePath_eq ok
  have ring := Planar.ring_of_notSimple fs fl ar h
  have cl := Planar.isClosed_curves ring.good
  have e : s.regular = Solid.axial ⁻¹' Spec.region start (legs ++ [.to start]) :=
    Spec.revolveArcs_holds start legs s f1 f2 fl ar ok
  have r := Planar.region_eq fs fl ar h
  dsimp only
  rw [e, r]
  have bd := ring.isBounded_inside.closure
  have hP : MeasurableSet (closure (Planar.inside (Planar.curves ((Solid.Leg.pieces start legs).map Planar.archOf)))) :=
    isClosed_closure.measurableSet
  have front : ∀ z ∈ closure (Planar.inside (Planar.curves ((Solid.Leg.pieces start legs).map Planar.archOf))), 0 ≤ z.1 :=
    fun z hz => closure_minimal (fun y hy => Planar.fst_nonneg_of_mem_inside (Planar.front_curves fs fl ar h past) hy)
      (isClosed_le continuous_const continuous_fst) hz
  have h0 := ((Planar.isOpen_inside cl).measure_pos volume ring.nonempty_inside).trans_le (measure_mono subset_closure)
  exact ⟨rfl, h0, bd.measure_lt_top, centroid_pos hP bd front h0.ne', volume_revolved_eq_centroid hP bd front h0.ne'⟩

/-- **Pappus about another axis.** Let `revolvePath` accept an outline of segments and circular arcs, and let the kernel place the
solid by the frame `i`, `j`, `k` at `o`. The volume is that of `pappus` times the cube of the length of `i`, which is one where
the frame moves the solid and does not scale it. -/
theorem pappus_placed (start : Solid.P2) (legs : List Solid.Leg) (s s' : Solid) (o i j k : P3) (f1 : start.1.Fit)
    (f2 : start.2.Fit) (fl : ∀ l ∈ legs, Spec.legFit l) (ar : ∀ l ∈ legs, Spec.IsArc l)
    (ok : Solid.revolvePath start legs = .ok s) (fo : o.Fit) (fi : i.Fit) (fj : j.Fit) (fk : k.Fit)
    (placed : s.placed o i j k = .ok s') :
    volume s'.regular = ENNReal.ofReal (‖i.toSpace‖ ^ 3) * (volume (Spec.region start (legs ++ [.to start])) *
      ENNReal.ofReal (2 * Real.pi * (centroid (Spec.region start (legs ++ [.to start]))).1)) := by
  obtain ⟨-, -, no, -⟩ := Planar.revolvePath_eq ok
  obtain ⟨f, -, -, -, hv, -⟩ := Spec.placedRegular_holds s s' o i j k (Solid.fit_of_no no) fo fi fj fk placed
  rw [hv, (pappus_holds start legs s f1 f2 fl ar ok).2.2.2.2]

end Classic

end LeanKernel
