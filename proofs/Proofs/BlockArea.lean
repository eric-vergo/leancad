import Proofs.BoxArea
import Proofs.RegularPrimitives

/-!
# The area of a block

In this file we prove that the boundary of the regularized point set of a block has the area that a
block has, in the two-dimensional Hausdorff measure `μHE[2]`, and that this is the area which the
kernel reports for the unit block. So the conclusion of `Spec.area` is proved for one recipe, and
with it that the measure in that statement has the right scale.

The regularized point set of a block is a box of coordinates (`Spec.regularBlock_holds`), and the
measure of the boundary of a box is computed in `Proofs/BoxArea.lean`.

## Main statements

* `LeanKernel.Spec.blockArea_holds`: the area of a block.
* `LeanKernel.Anchor.area_unitBlock`: the boundary of the unit block has area `6`.
* `LeanKernel.Anchor.unitBlock_area`: what `Spec.area` says of the unit block is true.
* `LeanKernel.Spec.areaNotDegenerate_holds`: the statement `Spec.areaNotDegenerate`.

## Tags

area, Hausdorff measure, block, box, boundary
-/

open MeasureTheory Set

namespace LeanKernel

/-- The area of the boundary of a box of coordinates, each of whose sides has a positive length. -/
theorem area_frontier_box {a b : R3} (h : ∀ i, a i < b i) :
    μHE[2] (frontier ((WithLp.ofLp : Space → R3) ⁻¹' Icc a b)) = ENNReal.ofReal
      (2 * ((b 0 - a 0) * (b 1 - a 1) + (b 1 - a 1) * (b 2 - a 2) +
        (b 2 - a 2) * (b 0 - a 0))) := by
  have h0 := (sub_pos.2 (h 0)).le
  have h1 := (sub_pos.2 (h 1)).le
  have h2 := (sub_pos.2 (h 2)).le
  have s00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have s01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have s10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have s11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have s20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have s21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  rw [EuclideanSpace.euclideanHausdorffMeasure_frontier_box h]
  refine (congrArg (2 * ·) (Fin.sum_univ_three _)).trans ?_
  simp only [Fin.prod_univ_two, s00, s01, s10, s11, s20, s21]
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  congr 2
  ring

theorem Spec.blockArea_holds : Spec.blockArea := by
  intro lo hi hl hh hno hx hy hz
  have n := Solid.ne_of_block hl hh hno
  rw [Spec.regularBlock_holds lo hi hl hh hno, area_frontier_box fun i => ?_]
  · rfl
  · fin_cases i
    exacts [lt_of_le_of_ne hx (n 0), lt_of_le_of_ne hy (n 1), lt_of_le_of_ne hz (n 2)]

namespace Anchor

/-- The boundary of the regularized point set of the unit block has area `6`. -/
theorem area_unitBlock : μHE[2] (frontier unitBlock.regular) = 6 := by
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have o : (1 : Surd).val = 1 := Surd.val_one
  rw [unitBlock, Spec.blockArea_holds (vec 0 0 0) (vec 1 1 1) (by fit) (by fit) (by decide +kernel)
    (by simp [vec, z, o]) (by simp [vec, z, o]) (by simp [vec, z, o])]
  simp only [vec, z, o]
  norm_num

/-- What `Spec.area` says of the unit block is true. -/
theorem unitBlock_area (r : Report) (a : Val) (h : unitBlock.report = .ok r)
    (ha : r.area = some a) :
    0 ≤ a.val ∧ μHE[2] (frontier unitBlock.regular) = ENNReal.ofReal a.val := by
  obtain ⟨r', a', hr', ha', -, hv⟩ := unitBlock_meets.2.2.2.2
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans h)
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  rw [hv, area_unitBlock]
  norm_num

end Anchor

theorem Spec.areaNotDegenerate_holds : Spec.areaNotDegenerate := by
  obtain ⟨hf, hp, hb, hd, r, a, hr, ha, -, hv⟩ := Anchor.unitBlock_meets
  exact ⟨_, r, a, hf, hp, hb, hd, hr, ha, by rw [hv]; norm_num, (Anchor.unitBlock_area r a hr ha).2⟩

end LeanKernel
