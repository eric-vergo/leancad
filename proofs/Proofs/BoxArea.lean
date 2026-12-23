import Mathlib.Geometry.Euclidean.Volume.Measure
import Proofs.Halves

/-!
# The area of the boundary of a box

In this file we compute the measure of the boundary of a box `a ≤ x ≤ b` of Euclidean space of
dimension `n + 1`, in the `n`-dimensional Hausdorff measure `μHE[n]` that Mathlib scales so that it
is the volume on a space of dimension `n`.

The boundary is the union of the `2 (n + 1)` faces, where one coordinate is at an end of its range.
A face is the image of a box of dimension `n` by the isometry that puts a constant coordinate in, so
its measure is the product of the other sides. Two opposite faces do not meet, and two others meet
in a set that is, by the same isometry, the image of a box with a side of no length: it has measure
zero.

## Main statements

* `EuclideanSpace.isometry_insertNth`: putting in a constant coordinate is an isometry.
* `EuclideanSpace.euclideanHausdorffMeasure_face`: the measure of a face of a box.
* `EuclideanSpace.frontier_box`: the boundary of a box is the union of its faces.
* `EuclideanSpace.euclideanHausdorffMeasure_frontier_box`: the measure of the boundary of a box.

## Tags

Hausdorff measure, area, box, frontier, isometry
-/

open MeasureTheory Set

namespace EuclideanSpace

variable {n : ℕ}

/-- Putting in a constant coordinate is an isometry of Euclidean spaces. -/
theorem isometry_insertNth (i : Fin (n + 1)) (c : ℝ) :
    Isometry fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (i.insertNth c x.ofLp : Fin (n + 1) → ℝ) :
        EuclideanSpace ℝ (Fin (n + 1))) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succAbove _ i]
  simp

/-- The volume of a box of Euclidean space is the product of its sides. -/
theorem volume_box (a b : Fin n → ℝ) :
    volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' Icc a b) =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [(PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

/-- The face of the box `a ≤ x ≤ b` where the coordinate `i` has the value `c`. -/
def face (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x.ofLp ∈ Icc a b ∧ x i = c}

/-- A face is the image of a box of one dimension less by the isometry that puts the constant
coordinate in. -/
theorem face_eq_image {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ} (hc : c ∈ Icc (a i) (b i)) :
    face a b i c = (fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (i.insertNth c x.ofLp : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin (n + 1)))) ''
        (WithLp.ofLp ⁻¹' Icc (fun j => a (i.succAbove j)) fun j => b (i.succAbove j)) := by
  ext x
  constructor
  · rintro ⟨⟨ha, hb⟩, hx⟩
    refine ⟨WithLp.toLp 2 fun j => x (i.succAbove j), ⟨fun j => ha _, fun j => hb _⟩, ?_⟩
    ext k
    refine Fin.succAboveCases i ?_ (fun j => ?_) k
    · simp [hx]
    · simp
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, by simp⟩
    · refine Fin.succAboveCases i ?_ (fun j => ?_) k
      · simpa using hc.1
      · simpa using ha j
    · refine Fin.succAboveCases i ?_ (fun j => ?_) k
      · simpa using hc.2
      · simpa using hb j

/-- The measure of a face of a box is the product of the other sides of the box. -/
theorem euclideanHausdorffMeasure_face {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ}
    (hc : c ∈ Icc (a i) (b i)) :
    μHE[n] (face a b i c) =
      ∏ j, ENNReal.ofReal (b (i.succAbove j) - a (i.succAbove j)) := by
  rw [face_eq_image hc, (isometry_insertNth i c).euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_eq_volume, volume_box]

/-- Two faces of a box where different coordinates are constant meet in a set of measure zero. -/
theorem euclideanHausdorffMeasure_face_inter {a b : Fin (n + 1) → ℝ} {i j : Fin (n + 1)}
    (hij : i ≠ j) {c d : ℝ} (hc : c ∈ Icc (a i) (b i)) :
    μHE[n] (face a b i c ∩ face a b j d) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hc' : c ∈ Icc (Function.update a (i.succAbove k) d i)
      (Function.update b (i.succAbove k) d i) := by
    rwa [Function.update_of_ne hij, Function.update_of_ne hij]
  refine measure_mono_null (t := face (Function.update a (i.succAbove k) d)
    (Function.update b (i.succAbove k) d) i c) ?_ ?_
  · rintro x ⟨⟨⟨ha, hb⟩, hx⟩, -, hd⟩
    refine ⟨⟨fun l => ?_, fun l => ?_⟩, hx⟩
    · rcases eq_or_ne l (i.succAbove k) with rfl | h
      · rw [Function.update_self]; exact hd.ge
      · rw [Function.update_of_ne h]; exact ha l
    · rcases eq_or_ne l (i.succAbove k) with rfl | h
      · rw [Function.update_self]; exact hd.le
      · rw [Function.update_of_ne h]; exact hb l
  · rw [euclideanHausdorffMeasure_face hc']
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- A face of a box is a closed set. -/
theorem isClosed_face (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) : IsClosed (face a b i c) :=
  (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).inter
    (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const)

/-- The boundary of a box is the union of its faces: the points of the box with a coordinate at an
end of its range. -/
theorem frontier_box (a b : Fin (n + 1) → ℝ) :
    frontier ((WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ) ⁻¹' Icc a b) =
      ⋃ p : Fin (n + 1) × Bool, face a b p.1 (if p.2 then b p.1 else a p.1) := by
  have h : interior ((WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ) ⁻¹' Icc a b) =
      WithLp.ofLp ⁻¹' univ.pi fun i => Ioo (a i) (b i) := by
    rw [← pi_univ_Icc]
    refine ((PiLp.homeomorph 2 fun _ : Fin (n + 1) => ℝ).preimage_interior _).symm.trans ?_
    rw [interior_pi_set finite_univ]
    simp only [interior_Icc]
    rfl
  rw [(isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).frontier_eq, h]
  ext x
  simp only [mem_sdiff, mem_preimage, mem_univ_pi, mem_iUnion, Prod.exists, Bool.exists_bool,
    Bool.false_eq_true, ↓reduceIte, face, mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨hx, i, hi⟩
    refine ⟨i, ?_⟩
    by_contra n
    rw [not_or, not_and, not_and] at n
    exact hi ⟨lt_of_le_of_ne (hx.1 i) (Ne.symm (n.1 hx)), lt_of_le_of_ne (hx.2 i) (n.2 hx)⟩
  · rintro ⟨i, ⟨hx, e⟩ | ⟨hx, e⟩⟩
    · exact ⟨hx, i, fun h => h.1.ne' e⟩
    · exact ⟨hx, i, fun h => h.2.ne e⟩

/-- The measure of the boundary of a box, each of whose sides has a positive length: twice the sum,
over the coordinates, of the product of the other sides. -/
theorem euclideanHausdorffMeasure_frontier_box {a b : Fin (n + 1) → ℝ} (h : ∀ i, a i < b i) :
    μHE[n] (frontier
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ) ⁻¹' Icc a b)) =
      2 * ∑ i, ∏ j, ENNReal.ofReal (b (Fin.succAbove i j) - a (Fin.succAbove i j)) := by
  have m : ∀ p : Fin (n + 1) × Bool, (if p.2 then b p.1 else a p.1) ∈ Icc (a p.1) (b p.1) := by
    rintro ⟨i, _ | _⟩
    · exact left_mem_Icc.2 (h i).le
    · exact right_mem_Icc.2 (h i).le
  rw [frontier_box,
    measure_iUnion₀ ?_ fun p => (isClosed_face _ _ _ _).measurableSet.nullMeasurableSet,
    tsum_fintype, Fintype.sum_prod_type]
  · simp only [euclideanHausdorffMeasure_face (m (_, _)), Fintype.sum_bool, ← two_mul,
      ← Finset.mul_sum]
  · rintro ⟨i, u⟩ ⟨j, v⟩ hne
    rcases eq_or_ne i j with rfl | hij
    · have e : u ≠ v := fun e => hne (by rw [e])
      refine (disjoint_left.2 ?_).aedisjoint
      rintro x ⟨-, hx⟩ ⟨-, hy⟩
      have := (h i).ne
      cases u <;> cases v <;> simp_all
    · exact euclideanHausdorffMeasure_face_inter hij (m (i, u))

end EuclideanSpace
