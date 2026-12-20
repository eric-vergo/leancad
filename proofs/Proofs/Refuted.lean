import Proofs.Anchors

/-!
# Statements about reports that are false

In this file we keep forms of the volume and area statements that ask less of a recipe than
`Spec.volume` and `Spec.area` do, each with a proof that it is false. A change of `Spec.volume` or
`Spec.area` that drops a condition can be compared with them.

`Refuted.misboxed` is the unit block with a box that does not hold it. It is not inside its box
(`Refuted.misboxed_not_boxed`). The kernel gives it a report with the volume zero, and its
regularized point set has a volume that is not zero.

`Refuted.half` is the half-space `x ≤ 0`. It is not bounded (`Refuted.not_isBounded_half`), and its
regularized point set has a volume that is not zero (`Refuted.volume_half_ne_zero`). The kernel
refuses it (`Refuted.half_refused`), as it refuses every recipe that its test of an end
(`Solid.bounded`) does not pass, so it refutes no statement here. `Spec.volume` keeps the
condition that the recipe is bounded: the test counts a part with a box as bounded, which shows
its points bounded only where the part is inside its box (`Spec.boundedPoints`).

A third recipe is made by the kernel itself. `Refuted.outside` is the outside of the unit ball as
`Solid.boxed` makes it, with the box that the kernel computes from the part's boundary. The part has
no end, and its box ends: it is not inside its box (`Refuted.not_boxed_outside`). The kernel reports
the volume `-4π/3` for it.

What the kernel reports for these recipes is found by running the kernel inside Lean's proof
checker (`decide +kernel`), so these theorems are about the kernel as it is: if the kernel refused
the first or the third, measured the second, or gave the third no box, the theorems about that
recipe would not hold.

A fourth recipe shows why `Solid.Proper` and the kernel's own test of a surface ask that the
vectors of an ellipsoid are perpendicular. `Refuted.skewEgg` is an ellipsoid whose three vectors are
linearly independent and not perpendicular, within a block. Its volume is at least 5
(`Refuted.skewEgg_volume_ge`), while the triple product of its vectors, from which the kernel
measures an ellipsoid, gives `4π/3`. The kernel refuses it (`Refuted.skewEgg_refused`).

No theorem in this file shows that `Spec.volume` needs fit numbers or proper surfaces. The only
form of the area statement that is refuted is the one with no condition but fit numbers.

## Main definitions

* `LeanKernel.Refuted.volume`: the volume statement with no condition but fit numbers, for the
  point set in coordinates, read as a real number.
* `LeanKernel.Refuted.area`: the area statement with no condition but fit numbers, in the
  Hausdorff measure `μH[2]`, read as a real number.

## Main statements

* `LeanKernel.Refuted.not_volume`, `LeanKernel.Refuted.not_area`: the two statements are false.
* `LeanKernel.Refuted.volume_needs_boxed`: `Spec.volume` is false without the condition that the
  recipe is inside its boxes.
* `LeanKernel.Refuted.half_refused`: the kernel refuses a half-space, which has no end.
* `LeanKernel.Refuted.not_boxed_outside`: a part that `Solid.boxed` makes is not inside its box.
* `LeanKernel.Refuted.not_volume_of_outside`: the first statement is false also because the kernel
  reports a negative volume for that part.
* `LeanKernel.Refuted.skewEgg_refused`, `LeanKernel.Refuted.skewEgg_not_proper`,
  `LeanKernel.Refuted.skewEgg_volume_ge`: the kernel refuses an ellipsoid that is not proper, and
  its volume is at least 5.

## Tags

specification, counterexample, bounding box, unbounded solid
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

/-! ### A recipe that is not inside its box -/

/-- The unit block with a box that does not hold it: the six planes of the unit block, and the box
from `(100, 100, 100)` to `(101, 101, 101)`. -/
def misboxed : Solid :=
  .prim [(.plane (vec 1 0 0) 1, false), (.plane (vec 0 1 0) 1, false),
    (.plane (vec 0 0 1) 1, false), (.plane (vec (-1) 0 0) (-0), false),
    (.plane (vec 0 (-1) 0) (-0), false), (.plane (vec 0 0 (-1)) (-0), false)]
    (some ⟨(100, 100, 100), (101, 101, 101)⟩)

/-- The block with a box that does not hold it has the point set of the unit block. -/
theorem misboxed_points : misboxed.points = Anchor.unitBlock.points := rfl

/-- The block with a box that does not hold it has the point set in coordinates of the unit
block. -/
theorem misboxed_body : misboxed.body = Anchor.unitBlock.body := rfl

/-- The kernel reports the volume zero for the block with a box that does not hold it. -/
theorem misboxed_volume? : misboxed.volume? = some ⟨[]⟩ := by decide +kernel

/-- The kernel reports the area zero for the block with a box that does not hold it. -/
theorem misboxed_area? : misboxed.area? = some ⟨[]⟩ := by decide +kernel

/-- The block with a box that does not hold it is not inside its box: the centre of the unit block
is in the part, and not in the box. -/
theorem misboxed_not_boxed : ¬ misboxed.Boxed := by
  intro h
  have m : (fun _ => (1 / 2 : ℝ)) ∈ misboxed.body := by
    simp only [misboxed, Solid.body, List.forall_mem_cons, Bool.false_eq_true, ite_false,
      mem_ofPred_eq, Surf.sideAt, Solid.sign_le, Surf.poly, V3.dot, V3.of, V3.at_, vec, Arith.of,
      Surd.val_neg, val_zero, val_one]
    norm_num
  have k := (h _ rfl m).1.1
  simp only [Box.ivs, V3.at_] at k
  norm_num at k

/-- The volume statement with no condition but fit numbers is false: the kernel reports the volume
`1` for the unit block and the volume zero for the same block with a box that does not hold it,
and the two recipes have one point set. -/
theorem not_volume : ¬ volume := by
  intro h
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report Anchor.unitBlock_volume? Anchor.unitBlock_area?
  obtain ⟨r', hr', hv', -⟩ := Solid.exists_report misboxed_volume? misboxed_area?
  have k := h _ r Anchor.unitBlock_fit hr
  have k' := h misboxed r' Anchor.unitBlock_fit hr'
  rw [misboxed_body, ← k, hv, hv', rat_val (by norm_num), val_nil] at k'
  norm_num at k'

/-- The area statement with no condition but fit numbers is false: the kernel reports the area
`6` for the unit block and the area zero for the same block with a box that does not hold it, and
the two recipes have one point set. -/
theorem not_area : ¬ area := by
  intro h
  obtain ⟨r, hr, -, ha⟩ := Solid.exists_report Anchor.unitBlock_volume? Anchor.unitBlock_area?
  obtain ⟨r', hr', -, ha'⟩ := Solid.exists_report misboxed_volume? misboxed_area?
  have k := h _ r _ Anchor.unitBlock_fit hr ha
  have k' := h misboxed r' _ Anchor.unitBlock_fit hr' ha'
  rw [misboxed_body, ← k, rat_val (by norm_num), val_nil] at k'
  norm_num at k'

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

/-- The point set of the half-space `x ≤ 0` is the points whose first coordinate is not
positive. -/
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

/-- The half-space `x ≤ 0` is not bounded. -/
theorem not_isBounded_half : ¬ Bornology.IsBounded half.points := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  let x : Space := EuclideanSpace.single 0 (-(|C| + 1))
  have x0 : x 0 = -(|C| + 1) := by simp [x]
  have m : x ∈ half.points := by
    rw [half_points]
    show x 0 ≤ 0
    linarith [abs_nonneg C]
  have k := (PiLp.norm_apply_le x 0).trans (hC x m)
  rw [x0, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [abs_nonneg C])] at k
  linarith [le_abs_self C]

/-- The kernel refuses the half-space `x ≤ 0`, a recipe without end: it gives it no volume and no area. -/
theorem half_refused : half.volume? = none ∧ half.area? = none := by decide +kernel

/-- The kernel draws no picture of the half-space `x ≤ 0`, and refuses it as a recipe without end. -/
theorem half_not_drawn :
    (match half.picture (vec 1 1 1) 8 with | .error r => r.kind == .unclosed | .ok _ => false) = true := by
  decide +kernel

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

/-! ### A part that `boxed` makes outside its box -/

/-- The outside of the unit ball, as a part with the box that the kernel computes for it
(`Solid.boxed`). -/
def outside : Res Solid := Solid.boxed [(.sphere (vec 0 0 0) 1, true)]

set_option maxRecDepth 100000 in
/-- The kernel gives the outside of the unit ball a box that ends below `x = 2`. -/
theorem outside_eq : ∃ b : Box,
    outside = .ok (.prim [(.sphere (vec 0 0 0) 1, true)] (some b)) ∧ b.hi.1 < 2 := by
  have h : (match outside with
    | .ok (.prim l (some b)) =>
      decide (l = [(Surf.sphere (vec 0 0 0) 1, true)]) && decide (b.hi.1 < 2)
    | _ => false) = true := by decide +kernel
  revert h
  generalize outside = w
  intro h
  match w, h with
  | .ok (.prim l (some b)), h =>
    simp only [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨rfl, hb⟩ := h
    exact ⟨b, rfl, hb⟩

/-- The part that `Solid.boxed` makes of the outside of the unit ball is not inside its box: the
point `(3, 0, 0)` is in the part, and the box ends below `x = 2`. So `Solid.boxed` does not always
give a part inside its box. -/
theorem not_boxed_outside : ∃ s : Solid, outside = .ok s ∧ s.Fit ∧ ¬ s.Boxed := by
  obtain ⟨b, e, hb⟩ := outside_eq
  refine ⟨_, e, ?_, fun h => ?_⟩
  · simp only [Solid.Fit, List.mem_singleton, forall_eq]
    exact ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩, Surd.fit_ofRat 1⟩
  · have m : (![3, 0, 0] : R3) ∈ (Solid.prim [(.sphere (vec 0 0 0) 1, true)] (some b)).body := by
      simp only [Solid.body, List.forall_mem_cons, ite_true, mem_ofPred_eq, Surf.sideAt,
        Solid.sign_le, Surf.poly, V3.dot, V3.of, V3.at_, vec, Arith.of, val_zero, val_one, sub_x,
        sub_y, sub_z]
      norm_num
    have k := (h b rfl m).1.2
    simp only [Box.ivs, V3.at_] at k
    have hb' : (b.hi.1 : ℝ) < 2 := by exact_mod_cast hb
    norm_num at k
    linarith

set_option maxRecDepth 100000 in
/-- The kernel reports the volume `-4π/3` for the outside of the unit ball as `Solid.boxed` makes
it. -/
theorem outside_volume? : (match outside with | .ok s => s.volume? | _ => none) =
    some ⟨[(⟨1, [], []⟩, Surd.ofRat (-4 / 3))]⟩ := by decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel reports the area `4π` for the outside of the unit ball as `Solid.boxed` makes it. -/
theorem outside_area? : (match outside with | .ok s => s.area? | _ => none) =
    some ⟨[(⟨1, [], []⟩, Surd.ofRat 4)]⟩ := by decide +kernel

/-- The volume statement with no condition but fit numbers is false also for a part that
`Solid.boxed` makes: the kernel reports a negative volume for the outside of the unit ball, and no
set has one. -/
theorem not_volume_of_outside : ¬ volume := by
  intro h
  obtain ⟨b, e, -⟩ := outside_eq
  have hf : (Solid.prim [(.sphere (vec 0 0 0) 1, true)] (some b)).Fit := by
    simp only [Solid.Fit, List.mem_singleton, forall_eq]
    exact ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩, Surd.fit_ofRat 1⟩
  have v := outside_volume?
  have a := outside_area?
  rw [e] at v a
  obtain ⟨r, hr, hv, -⟩ := Solid.exists_report v a
  have k := h _ r hf hr
  have neg : (⟨[(⟨1, [], []⟩, Surd.ofRat (-4 / 3))]⟩ : Val).val < 0 := by
    simp only [Val.val, Val.total, Val.Mono.val, Surd.val_ofRat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.prod_nil, pow_one, mul_one, add_zero]
    have := Real.pi_pos
    push_cast
    linarith
  rw [hv] at k
  linarith [ENNReal.toReal_nonneg
    (a := MeasureTheory.volume (Solid.prim [(.sphere (vec 0 0 0) 1, true)] (some b)).body)]

/-! ### An ellipsoid that is not proper, which the kernel refuses -/

/-- The ellipsoid `Surf.skewEgg`, whose three vectors are not perpendicular, within a block that
holds it. -/
def skewEgg : Solid :=
  .inter (Solid.block (vec (Surd.ofRat (-3 / 2)) (Surd.ofRat (-5 / 2)) (Surd.ofRat (-7 / 2)))
    (vec (Surd.ofRat (3 / 2)) (Surd.ofRat (5 / 2)) (Surd.ofRat (7 / 2))))
    (.prim [(Surf.skewEgg, false)] none)

/-- Its numbers are fit. -/
theorem skewEgg_fit : skewEgg.Fit := by
  refine ⟨by fit, ?_⟩
  simp only [Solid.Fit, List.mem_singleton, forall_eq]
  exact Surf.skewEgg_refused.1

/-- It is inside its boxes. -/
theorem skewEgg_boxed : skewEgg.Boxed := ⟨by boxed, fun _ h => nomatch h⟩

set_option maxRecDepth 100000 in
/-- The kernel refuses it, and one of its surfaces does not pass the kernel's test. -/
theorem skewEgg_refused :
    skewEgg.no.isSome = true ∧ (skewEgg.surfsOf.all fun f => f.proper) = false := by decide +kernel

/-- The kernel draws no picture of it, and gives no bounds on its volume, as it refuses it. -/
theorem skewEgg_not_drawn : (skewEgg.picture (vec 1 1 1) 8).toOption.isNone = true ∧ skewEgg.volumeBetween 7 = none := by
  decide +kernel

/-- It is not proper: the vectors of its ellipsoid are not perpendicular. -/
theorem skewEgg_not_proper : ¬ skewEgg.Proper := fun h =>
  Surf.skewEgg_refused.2.2 (h _ (by simp [skewEgg, Solid.surfsOf]))

set_option maxRecDepth 100000 in
/-- The kernel's bounds on its volume, with seven bisections, run inside the proof checker. These are the bounds
without the kernel's checks: `volumeBetween` gives none for it, as the kernel refuses it. -/
theorem skewEgg_bounds :
    (skewEgg.volumeBetweenUnchecked 7).any (fun b => 5 ≤ b.1 && b.2 ≤ 45) = true := by decide +kernel

/-- The volume of the ellipsoid with vectors that are not perpendicular is at least 5. The triple
product of its three vectors gives `4π/3`, which is less than 4.2: the kernel measures an
ellipsoid from that triple product, which gives the volume only where the vectors are
perpendicular, and so it refuses this recipe (`skewEgg_refused`). -/
theorem skewEgg_volume_ge : 5 ≤ MeasureTheory.volume.real skewEgg.body := by
  obtain ⟨⟨a, b⟩, e, h⟩ := (Option.any_eq_true _ _).1 skewEgg_bounds
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  have k := Solid.volumeBetweenUnchecked_spec skewEgg_fit skewEgg_boxed e
  exact le_trans (by exact_mod_cast h.1) k.1

end LeanKernel.Refuted
