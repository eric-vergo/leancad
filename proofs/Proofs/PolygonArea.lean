import Proofs.OutlineArea
import Proofs.Rings

/-!
# The area inside a simple polygon

In this file we prove that the points that a simple polygon cuts off from far away have the area that the shoelace
formula gives, and that they are the points with a winding number other than zero, but for a set of no area.

## Main definitions

* `LeanKernel.Planar.turnsOf`: the winding number of a polygon with numbered corners.

## Main statements

* `LeanKernel.Planar.SimplePolygon.inside_ae`: the points inside, by the winding number.
* `LeanKernel.Planar.SimplePolygon.volume_inside`: their area.

## Tags

simple polygon, winding number, shoelace formula, area
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Planar

/-- The winding number about `z` of the polygon with the corners `v 0`, …, `v n`. -/
noncomputable def turnsOf (v : ℕ → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : ℤ := ∑ i ∈ Finset.range n, crossing z (v i) (v (i + 1))

/-- Twice the signed area of the polygon with the corners `v 0`, …, `v n`. -/
def twiceArea (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, area2 (v i) (v (i + 1))

theorem volume_line {a b : ℝ × ℝ} (ne : a ≠ b) : volume {z | cross2 a b z = 0} = 0 := by
  have sub : {z | cross2 a b z = 0} ⊆ (affineSpan ℝ {a, b} : Set (ℝ × ℝ)) := fun z hz => by
    have p : 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) := by
      by_contra q
      have h1 := mul_self_nonneg (b.1 - a.1)
      have h2 := mul_self_nonneg (b.2 - a.2)
      have e1 := mul_self_eq_zero.1 (by linarith : (b.1 - a.1) * (b.1 - a.1) = 0)
      have e2 := mul_self_eq_zero.1 (by linarith : (b.2 - a.2) * (b.2 - a.2) = 0)
      exact ne (Prod.ext (by linarith) (by linarith))
    have hz : (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1) = 0 := hz
    have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ)
      (((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) / ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2))) a b
    have e : z = AffineMap.lineMap (k := ℝ) a b
        (((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) / ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2))) := ?_
    · rw [e]; exact this
    refine Prod.ext ?_ ?_
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add, eq_div_iff p.ne']
      linear_combination (-(b.2 - a.2)) * hz
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add, eq_div_iff p.ne']
      linear_combination (b.1 - a.1) * hz
  have top : affineSpan ℝ {a, b} ≠ ⊤ := fun e => by
    have h := collinear_iff_finrank_le_one.1 (collinear_pair ℝ a b)
    rw [← direction_affineSpan, e, AffineSubspace.direction_top, finrank_top, Module.finrank_prod,
      Module.finrank_self] at h
    omega
  exact measure_mono_null sub (Measure.addHaar_affineSubspace volume _ top)

theorem volume_polygon (v : ℕ → ℝ × ℝ) (n : ℕ) : volume (polygon v n) = 0 :=
  (measure_biUnion_null_iff (Finset.range n).countable_toSet).2 fun _ _ => volume_segment _ _

theorem measurable_crossing (a b : ℝ × ℝ) : Measurable fun z => crossing z a b := by
  unfold crossing above
  have c : Measurable fun z => cross2 a b z * (b.2 - a.2) := (continuous_cross2 a b).measurable.mul_const _
  refine Measurable.ite (measurableSet_lt measurable_const c) (Measurable.sub ?_ ?_) measurable_const
  all_goals exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const

theorem measurable_turnsOf (v : ℕ → ℝ × ℝ) (n : ℕ) : Measurable (turnsOf v n) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_crossing _ _

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

/-- The integral of the winding number on the right of a vertical line that is on the left of all corners. -/
theorem integral_turnsOf {R : ℝ} (hR : ∀ i ≤ n, -R < (v i).1) (closed : v n = v 0) :
    ∫ z, (if -R < z.1 then (turnsOf v n z : ℝ) else 0) = twiceArea v n / 2 := by
  have e : (fun z : ℝ × ℝ => if -R < z.1 then (turnsOf v n z : ℝ) else 0) =
      fun z => ∑ i ∈ Finset.range n, strip R (v i) (v (i + 1)) z := by
    ext z
    unfold strip turnsOf
    split_ifs
    · push_cast; rfl
    · simp
  have s : ∀ i ∈ Finset.range n, _ := fun i hi =>
    have hi := Finset.mem_range.1 hi
    integral_strip (hR i hi.le) (hR (i + 1) hi)
  rw [e, integral_finsetSum _ fun i hi => (s i hi).1, Finset.sum_congr rfl fun i hi => (s i hi).2]
  have t := Finset.sum_range_sub (fun i => (v i).1 * (v i).2 / 2 + R * (v i).2) n
  rw [closed, sub_self] at t
  rw [twiceArea, Finset.sum_div, ← add_zero (∑ i ∈ Finset.range n, area2 (v i) (v (i + 1)) / 2), ← t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [area2]
  ring

namespace SimplePolygon

/-- The sides of a polygon, as an outline of straight sides. -/
def sides (v : ℕ → ℝ × ℝ) (n : ℕ) : List Arch := (List.range n).map fun i => straight (v i, v (i + 1))

theorem curves_sides : curves (sides v n) = polygon v n := by
  ext z
  simp [curves, sides, polygon, straight]

theorem turns_sides (z : ℝ × ℝ) : turns (sides v n) z = turnsOf v n z := by
  simp only [turns, sides, List.map_map, Function.comp_def, count_straight, turnsOf]
  rfl

theorem ring (h : SimplePolygon v n) : Ring (sides v n) := by
  have two := h.two_lt
  have get : ∀ {i : ℕ} {p : Arch}, (sides v n)[i]? = some p → i < n ∧ p = straight (v i, v (i + 1)) := fun {i p} e => by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp only [sides, List.length_map, List.length_range] at hi
    exact ⟨hi, by simp [sides]⟩
  have str : ∀ p ∈ sides v n, p.IsStraight := fun p mp => by
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 mp
    obtain ⟨hi, rfl⟩ := get e
    exact ⟨h.ne i hi, rfl, rfl, rfl⟩
  refine ⟨by simp [sides]; omega, ?_, fun p mp => .inr (str p mp), ?_, fun _ p mp => (str p mp).ne⟩
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [sides, List.length_map, List.length_range] at h1
    simp only [sides, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range, List.getElem_rotate,
      List.length_map, List.length_range, straight]
    rcases Nat.lt_or_ge (i + 1) n with k | k
    · rw [Nat.mod_eq_of_lt k]
    · rw [show i + 1 = n by omega, Nat.mod_self, h.closed]
  · intro i j p q ij e1 e2 z z1 z2
    obtain ⟨hi, rfl⟩ := get e1
    obtain ⟨hj, rfl⟩ := get e2
    rcases h.apart i j ij hj z z1 z2 with ⟨rfl, e⟩ | ⟨rfl, k, e⟩
    · exact .inl ⟨rfl, e⟩
    · exact .inr ⟨rfl, by simpa [sides] using k, e⟩

theorem volume_web (h : SimplePolygon v n) : volume (web (sides v n)) = 0 := by
  refine (measure_biUnion_null_iff (List.finite_toSet (sides v n)).countable).2 fun p mp => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show p ∈ (List.range n).map _ from mp)
  refine measure_union_null (volume_segment _ _)
    (measure_mono_null (fun z hz => hz.2) (volume_line (h.ne i (List.mem_range.1 hi))))

/-- Across a side the winding number changes by one. -/
theorem exists_jump (h : SimplePolygon v n) :
    ∃ x y, x ∉ web (sides v n) ∧ y ∉ web (sides v n) ∧ turnsOf v n x = turnsOf v n y + 1 := by
  have r := h.ring
  have two := h.two_lt
  have thin := thin_web r.good
  have mp : straight (v 0, v 1) ∈ sides v n := List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩
  simp only [← turns_sides]
  obtain ⟨l, m, e⟩ := List.append_of_mem mp
  rw [e] at r thin ⊢
  have ne : v 0 ≠ v 1 := h.ne 0 (by omega)
  have mid := midpoint_mem_openSegment (v 0) (v 1)
  have ms := openSegment_subset_segment ℝ _ _ mid
  have ya : midpoint ℝ (v 0) (v 1) ≠ v 0 := fun e => ne (left_mem_openSegment_iff.1 (e ▸ mid))
  have yb : midpoint ℝ (v 0) (v 1) ≠ v 1 := fun e => ne (right_mem_openSegment_iff.1 (e ▸ mid))
  obtain ⟨k, hk⟩ := turns_beside_straight (fun q mq => r.good q (by
    rcases List.mem_append.1 mq with n | n
    · exact List.mem_append_left _ n
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ n))) r.round rfl
    (fun q mq => r.off_others (others_of_split mq) ms ya yb) ms ya yb
  have y0 := cross2_eq_zero_of_mem ms
  obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure (isOpen_left (v 0) (v 1) 1) (mem_closure_left ne y0 (by norm_num)) hk
  obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure (isOpen_left (v 0) (v 1) (-1)) (mem_closure_left ne y0 (by norm_num)) hk
  refine ⟨z1, z2, o1, o2, ?_⟩
  simp only [mem_ofPred_eq] at c1 c2
  have g1 : 0 < cross2 (v 0) (v 1) z1 := by linarith
  have g2 : ¬ 0 < cross2 (v 0) (v 1) z2 := by linarith
  rw [e1 o1, e2 o2]
  simp only [straight, g1, g2, ite_true, ite_false]
  ring

/-- The winding number is one about the points inside, or less one, and zero about the others, but for a set of no area. -/
theorem exists_turnsOf (h : SimplePolygon v n) : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ᵐ z,
    (z ∈ inside (polygon v n) → turnsOf v n z = τ) ∧ (z ∉ inside (polygon v n) → turnsOf v n z = 0) := by
  obtain ⟨τ, t, k⟩ := h.ring.exists_turns
  refine ⟨τ, t, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.volume_web] with z hz
  have := k z hz
  rwa [curves_sides, turns_sides] at this

/-- The points inside are those with a winding number other than zero, but for a set of no area. -/
theorem inside_ae (h : SimplePolygon v n) : ∀ᵐ z, z ∈ inside (polygon v n) ↔ turnsOf v n z ≠ 0 := by
  obtain ⟨τ, t, k⟩ := h.exists_turnsOf
  filter_upwards [k] with z hz
  constructor
  · intro m
    rw [hz.1 m]
    rcases t with rfl | rfl <;> norm_num
  · exact fun m => by_contra fun q => m (hz.2 q)

theorem turnsOf_eventuallyEq {y : ℝ × ℝ} (closed : v n = v 0) (h : y ∉ polygon v n) :
    ∀ᶠ z in 𝓝 y, turnsOf v n z = turnsOf v n y := by
  have form : ∀ z, turnsOf v n z = ∑ i ∈ Finset.range n,
      (crossing z (v i) (v (i + 1)) - (aboveRight y z (v (i + 1)) - aboveRight y z (v i))) :=
    fun z => by rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => aboveRight y z (v i)), closed, sub_self, sub_zero]; rfl
  have k : ∀ᶠ z in 𝓝 y, ∀ i ∈ Finset.range n, _ := (Finset.eventually_all _).2 fun i hi =>
    crossing_eventuallyEq (y := y) (a := v i) (b := v (i + 1)) fun m => h (mem_iUnion₂.2 ⟨i, hi, m⟩)
  filter_upwards [k] with z hz
  rw [form z, form y]
  exact Finset.sum_congr rfl hz

/-- Off the sides, the points inside are those with a winding number other than zero. -/
theorem mem_inside_iff (h : SimplePolygon v n) {z : ℝ × ℝ} (hz : z ∉ polygon v n) :
    z ∈ inside (polygon v n) ↔ turnsOf v n z ≠ 0 := by
  obtain ⟨τ, t, k⟩ := h.ring.exists_turns
  simp only [curves_sides, turns_sides] at k
  have cl : IsClosed (polygon v n) := curves_sides (v := v) (n := n) ▸ isClosed_curves h.ring.good
  have near : ∀ᶠ w in 𝓝 z, w ∈ connectedComponentIn (polygon v n)ᶜ z :=
    (cl.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hz)
  obtain ⟨w, -, ⟨e, c⟩, o⟩ :=
    (thin_web h.ring.good).exists_of_mem_closure isOpen_univ (y := z) (by simp) ((turnsOf_eventuallyEq h.closed hz).and near)
  have same : w ∈ inside (polygon v n) ↔ z ∈ inside (polygon v n) := by
    simp only [inside, mem_ofPred_eq, connectedComponentIn_eq c, hz, connectedComponentIn_subset _ _ c, not_false_iff, true_and]
    exact ⟨fun a => a.2, fun a => ⟨connectedComponentIn_subset _ _ c, a⟩⟩
  rw [← same, ← e]
  constructor
  · intro m
    rw [(k w o).1 m]
    rcases t with rfl | rfl <;> norm_num
  · exact fun m => by_contra fun q => m ((k w o).2 q)

/-- The points inside a simple polygon have the area of the shoelace formula, which is not zero. -/
theorem volume_inside (h : SimplePolygon v n) :
    volume (inside (polygon v n)) = ENNReal.ofReal (|twiceArea v n| / 2) ∧ twiceArea v n ≠ 0 := by
  obtain ⟨τ, t, k⟩ := h.exists_turnsOf
  have cl : IsClosed (polygon v n) := curves_sides (v := v) (n := n) ▸ isClosed_curves h.ring.good
  have op := isOpen_inside cl
  have bd : Bornology.IsBounded (inside (polygon v n)) := by
    have b := isBounded_turns_ne_zero h.ring.good h.ring.round
    refine (b.closure).subset fun z hz => ?_
    obtain ⟨τ, t, k⟩ := h.ring.exists_turns
    rw [curves_sides] at k
    refine closure_mono (s := inside (polygon v n) ∩ (web (sides v n))ᶜ) (fun w hw => ?_)
      ((thin_web h.ring.good).dense.open_subset_closure_inter op hz)
    have e : turns (sides v n) w = τ := (k w hw.2).1 hw.1
    change turns _ w ≠ 0
    rw [e]
    rcases t with rfl | rfl <;> norm_num
  -- A vertical line on the left of the corners and of the points inside.
  obtain ⟨R, hv, hz⟩ : ∃ R : ℝ, (∀ i ≤ n, -R < (v i).1) ∧ ∀ z ∈ inside (polygon v n), -R < z.1 := by
    have b := bd.union ((Finset.range (n + 1)).finite_toSet.image v).isBounded
    obtain ⟨R, hR⟩ := b.subset_closedBall 0
    have in_ : ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) R, -(R + 1) < z.1 := fun z hz => by
      have a := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)
      linarith [(abs_le.1 (Real.norm_eq_abs _ ▸ a)).1]
    exact ⟨R + 1, fun i hi => in_ _ (hR (.inr ⟨i, by simp; omega, rfl⟩)), fun z hz => in_ _ (hR (.inl hz))⟩
  have e : (fun z : ℝ × ℝ => if -R < z.1 then (turnsOf v n z : ℝ) else 0) =ᵐ[volume]
      (inside (polygon v n)).indicator fun _ => (τ : ℝ) := by
    filter_upwards [k] with z q
    by_cases m : z ∈ inside (polygon v n)
    · rw [indicator_of_mem m, ite_eq_left (hz z m), q.1 m]
    · rw [indicator_of_notMem m, q.2 m]; simp
  have a := integral_turnsOf hv h.closed
  rw [integral_congr_ae e, integral_indicator op.measurableSet, setIntegral_const, smul_eq_mul] at a
  have fin : volume (inside (polygon v n)) ≠ ⊤ := bd.measure_lt_top.ne
  have r : volume.real (inside (polygon v n)) = |twiceArea v n| / 2 := by
    have n0 := measureReal_nonneg (μ := volume) (s := inside (polygon v n))
    rcases t with rfl | rfl
    · rw [show twiceArea v n = 2 * volume.real (inside (polygon v n)) by push_cast at a; linarith, abs_of_nonneg (by linarith)]
      ring
    · rw [show twiceArea v n = -(2 * volume.real (inside (polygon v n))) by push_cast at a; linarith, abs_neg,
        abs_of_nonneg (by linarith)]
      ring
  refine ⟨by rw [← r, ofReal_measureReal fin], fun z0 => ?_⟩
  -- There is a point inside, as the winding number is not zero everywhere.
  obtain ⟨x, y, hx, hy, j⟩ := h.exists_jump
  obtain ⟨τ, t, k⟩ := h.ring.exists_turns
  simp only [curves_sides, turns_sides] at k
  have ne : (inside (polygon v n)).Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty] at q
    rw [(k x hx).2 (by rw [q]; simp), (k y hy).2 (by rw [q]; simp)] at j
    norm_num at j
  have p := op.measure_pos volume ne
  rw [← ofReal_measureReal fin, r, z0] at p
  simp at p

end SimplePolygon

end LeanKernel.Planar
