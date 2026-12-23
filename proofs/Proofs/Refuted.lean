import Proofs.Anchors

/-!
# Recipes at the limits of the statements about reports

In this file we keep recipes that do not meet a condition of `Spec.volume` and `Spec.area`, with proofs of what the kernel does with
them. A change of `Spec.volume` or `Spec.area` that drops a condition can be compared with them.

`Refuted.misboxed` is the unit block with a box that does not hold it. It is not inside its box
(`Refuted.misboxed_not_boxed`). The kernel builds a boundary only with boxes that it shows to hold the parts (`Solid.owned`), so it gives this
recipe the volume and the area of the block, marked exact, and both are right (`Refuted.misboxed_right`). `Spec.volume` keeps the condition that the
recipe is inside its boxes, which the bounds on a volume need (`Solid.volumeBetween`).

`Refuted.half` is the half-space `x ≤ 0`. It is not bounded (`Refuted.not_isBounded_half`), and its
regularized point set has a volume that is not zero (`Refuted.volume_half_ne_zero`). The kernel
refuses it (`Refuted.half_refused`), as it refuses every recipe that its test of an end
(`Solid.bounded`) does not pass, so it refutes no statement here. `Spec.volume` keeps the
condition that the recipe is bounded: the test counts a part with a box as bounded, which shows
its points bounded only where the part is inside its box (`Spec.boundedPoints`).

A third recipe is made by the kernel itself. `Refuted.outside` is the outside of the unit ball as
`Solid.boxed` makes it. Its sides do not pass the kernel's test of an end, so `Solid.boxed` gives it
no box (`Refuted.outside_eq`), where the box of its boundary, the unit sphere, would not hold it, and
the kernel refuses it (`Refuted.outside_refused`). So it refutes no statement here.

What the kernel reports for these recipes is found by running the kernel inside Lean's proof
checker (`decide +kernel`), so these theorems are about the kernel as it is: if the kernel refused
the first, measured the second or the third, or gave the third a box, the theorems about that
recipe would not hold.

A fourth recipe shows why `Solid.Proper` and the kernel's own test of a surface ask that the
vectors of an ellipsoid are perpendicular. `Refuted.skewEgg` is an ellipsoid whose three vectors are
linearly independent and not perpendicular, within a block. Its volume is at least 5
(`Refuted.skewEgg_volume_ge`), while the triple product of its vectors, from which the kernel
measures an ellipsoid, gives `4π/3`. The kernel refuses it (`Refuted.skewEgg_refused`).

No theorem in this file shows that `Spec.volume` needs one of its conditions.

## Main statements

* `LeanKernel.Refuted.misboxed_right`: the volume that the kernel reports for a block with a box that does not hold it is right.
* `LeanKernel.Refuted.half_refused`: the kernel refuses a half-space, which has no end.
* `LeanKernel.Refuted.outside_eq`, `LeanKernel.Refuted.outside_boxed`,
  `LeanKernel.Refuted.outside_refused`: `Solid.boxed` gives the outside of a ball no box, so it is
  inside its boxes, and the kernel refuses it, as it has no end.
* `LeanKernel.Refuted.skewEgg_refused`, `LeanKernel.Refuted.skewEgg_not_proper`,
  `LeanKernel.Refuted.skewEgg_volume_ge`: the kernel refuses an ellipsoid that is not proper, and
  its volume is at least 5.

## Tags

specification, counterexample, bounding box, unbounded solid
-/

open MeasureTheory Set

namespace LeanKernel.Refuted

private theorem val_zero : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_one : (1 : Surd).val = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)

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

/-- The kernel reports the volume `1` and the area `6` for the block with a box that does not hold it, and marks them
exact. -/
theorem misboxed_marked : misboxed.marked? = some (.exact, rat 1, some (rat 6)) := by decide +kernel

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

/-- The kernel reports the right volume for the block with a box that does not hold it. -/
theorem misboxed_right : ∃ r : Report, misboxed.report = .ok r ∧ r.exactness = .exact ∧
    MeasureTheory.volume misboxed.regular = ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hm, hv, -⟩ := Solid.exists_marked misboxed_marked
  refine ⟨r, hr, hm, ?_⟩
  rw [Solid.regular, misboxed_points, ← Solid.regular, Anchor.volume_unitBlock, hv, rat_val (by norm_num)]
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

/-! ### The outside of a ball, which `boxed` gives no box -/

/-- The outside of the unit ball, as `Solid.boxed` makes it. -/
def outside : Res Solid := Solid.boxed [(.sphere (vec 0 0 0) 1, true)]

/-- The kernel gives the outside of the unit ball no box: its sides do not pass the test of an end
(`Solid.boundedBy`), so `Solid.boxed` does not take the box of its boundary, the unit sphere, which
would not hold it. -/
theorem outside_eq : outside = .ok (.prim [(.sphere (vec 0 0 0) 1, true)] none) := by
  have h : (match outside with
    | .ok (.prim l none) => decide (l = [(Surf.sphere (vec 0 0 0) 1, true)])
    | _ => false) = true := by decide +kernel
  revert h
  generalize outside = w
  intro h
  match w, h with
  | .ok (.prim l none), h =>
    simp only [decide_eq_true_iff] at h
    rw [h]

/-- The part that `Solid.boxed` makes of the outside of the unit ball is inside its boxes, as it has
none. -/
theorem outside_boxed : ∃ s : Solid, outside = .ok s ∧ s.Fit ∧ s.Boxed := by
  refine ⟨_, outside_eq, ?_, fun _ h => nomatch h⟩
  simp only [Solid.Fit, List.mem_singleton, forall_eq]
  exact ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩, Surd.fit_ofRat 1⟩

/-- The kernel refuses the outside of the unit ball as `Solid.boxed` makes it, a recipe without end: it
gives it no volume and no area. -/
theorem outside_refused : (Solid.prim [(.sphere (vec 0 0 0) 1, true)] none).volume? = none ∧
    (Solid.prim [(.sphere (vec 0 0 0) 1, true)] none).area? = none := by decide +kernel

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
