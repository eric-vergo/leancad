import Proofs.Anchors

/-!
# Statements about reports that are false

In this file we keep forms of the volume and area statements that ask less of a recipe than
`Spec.volume` and `Spec.area` do, each with a proof that it is false. A change of `Spec.volume` or
`Spec.area` that drops a condition can be compared with them.

Three recipes show what the kernel reports where a condition fails. In each case the kernel gives
a report with the volume zero, and the regularized point set has a volume that is not zero.

* `Refuted.cut` is the unit block cut by the half-space whose normal is zero, which is all of
  space. Its point set is the unit block. It is not proper.
* `Refuted.misboxed` is the unit block with a box that does not hold it. It is not inside its box.
* `Refuted.half` is the half-space `x ≤ 0`. It is not bounded.

## Main definitions

* `LeanKernel.Refuted.volume`: the volume statement with no condition but fit numbers, for the
  point set in coordinates, read as a real number.
* `LeanKernel.Refuted.area`: the area statement with no condition but fit numbers, in the
  Hausdorff measure `μH[2]`, read as a real number.

## Main statements

* `LeanKernel.Refuted.not_volume`, `LeanKernel.Refuted.not_area`: the two statements are false.
* `LeanKernel.Refuted.volume_needs_proper`, `LeanKernel.Refuted.volume_needs_boxed`,
  `LeanKernel.Refuted.volume_needs_bounded`: `Spec.volume` without one of its conditions is
  false.

## Tags

specification, counterexample, degenerate surface, bounding box, unbounded solid
-/

open MeasureTheory Set

namespace LeanKernel.Refuted

/-- The volume reported is the volume of the point set in coordinates, as a real number, for
every recipe with fit numbers. This is false. -/
def volume : Prop := ∀ (s : Solid) (r : Report), s.Fit → s.report = .ok r →
  r.volume.val = (MeasureTheory.volume s.body).toReal

/-- The area reported is the measure, in `μH[2]` and as a real number, of the boundary of the
closure of the interior of the point set in coordinates, for every recipe with fit numbers. This is
false. -/
def area : Prop := ∀ (s : Solid) (r : Report) (a : Val), s.Fit → s.report = .ok r →
  r.area = some a → a.val = (μH[2] (Spec.euclid '' frontier (closure (interior s.body)))).toReal

private theorem val_zero : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_one : (1 : Surd).val = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)

private theorem val_nil : (⟨[]⟩ : Val).val = 0 := by simp [Val.val, Val.total]

/-! ### A recipe that is not proper -/

/-- The unit block cut by the half-space whose normal and offset are zero. -/
def cut : Solid := Anchor.unitBlock ∩ Solid.halfSpace (vec 0 0 0) 0

theorem cut_no : cut.no = none := by decide +kernel

theorem cut_volume? : cut.volume? = some ⟨[]⟩ := by decide +kernel

theorem cut_area? : cut.area? = some ⟨[]⟩ := by decide +kernel

theorem cut_fit : cut.Fit := by
  refine ⟨Anchor.unitBlock_fit, ?_⟩
  simp only [Solid.halfSpace, Solid.Fit, List.mem_singleton, forall_eq]
  exact ⟨by fit, by fit⟩

theorem cut_boxed : cut.Boxed := ⟨Anchor.unitBlock_boxed, fun _ h => nomatch h⟩

/-- The half-space whose normal and offset are zero is all of space, so the cut block is the
block. -/
theorem cut_body : cut.body = Anchor.unitBlock.body := by
  ext x
  show x ∈ Anchor.unitBlock.body ∩ (Solid.halfSpace (vec 0 0 0) 0).body ↔ _
  simp only [Solid.halfSpace, Solid.body, mem_inter_iff, mem_ofPred_eq, List.mem_singleton,
    forall_eq, Bool.false_eq_true, ite_false, and_iff_left_iff_imp]
  intro _
  rw [plane_side]
  simp [V3.real, V3.dot, V3.at_, vec, val_zero]

theorem cut_points : cut.points = Anchor.unitBlock.points := by
  rw [Solid.points_eq_preimage_body, Solid.points_eq_preimage_body, cut_body]

/-- The cut block is not proper: the normal of its cutting plane is zero. -/
theorem cut_not_proper : ¬ cut.Proper := fun h =>
  h (.plane (vec 0 0 0) 0) (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by
    ext i
    fin_cases i <;> simp [V3.toSpace, vec, val_zero])

theorem not_volume : ¬ volume := by
  intro h
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report Anchor.unitBlock_volume? Anchor.unitBlock_area?
  obtain ⟨r', hr', hv', -⟩ := Solid.exists_report cut_volume? cut_area?
  have k := h _ r Anchor.unitBlock_fit hr
  have k' := h cut r' cut_fit hr'
  rw [cut_body, ← k, hv, hv', rat_val (by norm_num), val_nil] at k'
  norm_num at k'

theorem not_area : ¬ area := by
  intro h
  obtain ⟨r, hr, -, ha⟩ := Solid.exists_report Anchor.unitBlock_volume? Anchor.unitBlock_area?
  obtain ⟨r', hr', -, ha'⟩ := Solid.exists_report cut_volume? cut_area?
  have k := h _ r _ Anchor.unitBlock_fit hr ha
  have k' := h cut r' _ cut_fit hr' ha'
  rw [cut_body, ← k, rat_val (by norm_num), val_nil] at k'
  norm_num at k'

/-- `Spec.volume` is false without the condition that the recipe is proper. -/
theorem volume_needs_proper : ∃ (s : Solid) (r : Report), s.Fit ∧ s.Boxed ∧
    Bornology.IsBounded s.points ∧ s.report = .ok r ∧
    MeasureTheory.volume s.regular ≠ ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report cut_volume? cut_area?
  refine ⟨cut, r, cut_fit, cut_boxed, cut_points ▸ Anchor.unitBlock_bounded, hr, ?_⟩
  rw [Solid.regular, cut_points, ← Solid.regular, Anchor.volume_unitBlock, hv, val_nil]
  simp

/-! ### A recipe that is not inside its box -/

/-- The unit block with a box that does not hold it. -/
def misboxed : Solid :=
  .prim [(.plane (vec 1 0 0) 1, false), (.plane (vec 0 1 0) 1, false),
    (.plane (vec 0 0 1) 1, false), (.plane (vec (-1) 0 0) (-0), false),
    (.plane (vec 0 (-1) 0) (-0), false), (.plane (vec 0 0 (-1)) (-0), false)]
    (some ⟨(100, 100, 100), (101, 101, 101)⟩)

theorem misboxed_points : misboxed.points = Anchor.unitBlock.points := rfl

theorem misboxed_volume? : misboxed.volume? = some ⟨[]⟩ := by decide +kernel

theorem misboxed_area? : misboxed.area? = some ⟨[]⟩ := by decide +kernel

/-- `Spec.volume` is false without the condition that each part of the recipe is inside its
box. -/
theorem volume_needs_boxed : ∃ (s : Solid) (r : Report), s.Fit ∧ s.Proper ∧
    Bornology.IsBounded s.points ∧ s.report = .ok r ∧
    MeasureTheory.volume s.regular ≠ ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report misboxed_volume? misboxed_area?
  refine ⟨misboxed, r, Anchor.unitBlock_fit, Anchor.unitBlock_proper, Anchor.unitBlock_bounded,
    hr, ?_⟩
  rw [Solid.regular, misboxed_points, ← Solid.regular, Anchor.volume_unitBlock, hv, val_nil]
  simp

/-! ### A recipe that is not bounded -/

/-- The half-space `x ≤ 0`. -/
def half : Solid := Solid.halfSpace (vec 1 0 0) 0

theorem half_points : half.points = {x : Space | x 0 ≤ 0} := by
  ext x
  simp only [half, Solid.halfSpace, Solid.points, List.mem_singleton, forall_eq,
    Bool.false_eq_true, ite_false, Surf.points, mem_ofPred_eq]
  rw [plane_side, sign_nonpos_iff]
  simp [V3.real, V3.dot, vec, coords, val_zero, val_one]

theorem half_fit : half.Fit := by
  simp only [half, Solid.halfSpace, Solid.Fit, List.mem_singleton, forall_eq]
  exact ⟨by fit, by fit⟩

theorem half_proper : half.Proper := by
  intro f hf
  simp only [half, Solid.halfSpace, Solid.surfsOf, List.map_cons, List.map_nil,
    List.mem_singleton] at hf
  subst hf
  exact fun e => by simpa [V3.toSpace, vec, val_one] using congrArg (· 0) e

theorem half_boxed : half.Boxed := fun _ h => nomatch h

theorem half_volume? : half.volume? = some ⟨[]⟩ := by decide +kernel

theorem half_area? : half.area? = some ⟨[]⟩ := by decide +kernel

/-- The regularized point set of the half-space holds a ball, so its volume is not zero. -/
theorem volume_half_ne_zero : MeasureTheory.volume half.regular ≠ 0 := by
  let c : Space := EuclideanSpace.single 0 (-2)
  have s : Metric.ball c 1 ⊆ half.points := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have k := (PiLp.norm_apply_le (x - c) 0).trans_lt hx
    have c0 : c 0 = -2 := by simp [c]
    rw [PiLp.sub_apply, Real.norm_eq_abs, c0] at k
    rw [half_points]
    show x 0 ≤ 0
    linarith [(abs_lt.1 k).2]
  have m : Metric.ball c 1 ⊆ half.regular :=
    (interior_maximal s Metric.isOpen_ball).trans subset_closure
  exact ((Metric.measure_ball_pos MeasureTheory.volume c one_pos).trans_le (measure_mono m)).ne'

/-- `Spec.volume` is false without the condition that the recipe is bounded: the kernel reports
the volume zero for a half-space. -/
theorem volume_needs_bounded : ∃ (s : Solid) (r : Report), s.Fit ∧ s.Proper ∧ s.Boxed ∧
    s.report = .ok r ∧ MeasureTheory.volume s.regular ≠ ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report half_volume? half_area?
  refine ⟨half, r, half_fit, half_proper, half_boxed, hr, ?_⟩
  rw [hv, val_nil, ENNReal.ofReal_zero]
  exact volume_half_ne_zero

end LeanKernel.Refuted
