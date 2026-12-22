import Proofs.Outline

/-!
# The winding number and the signed area

In this file we prove that the integral of the winding number of a closed outline of straight sides is its signed area.
So the winding number about each point off a simple polygon is zero where the signed area is.

A side counts one, or less one, on the strip to its left, between the heights of its ends. We cut the strips off at a
line on the left of the whole outline. Then each is the region between two lines, and its area is that of a trapezium.

## Main statements

* `LeanKernel.Planar.volume_trace`: the sides of an outline have no area.
* `LeanKernel.Planar.integral_winding`: the integral of the winding number is half the sum of the cross products of
  the ends of the sides.
* `LeanKernel.Planar.SimplePolygon.winding_eq_zero`: the winding number of a simple polygon whose signed area is zero.

## Tags

winding number, shoelace formula, signed area
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Planar

variable {ι : Type} {pos : ι → ℝ × ℝ} {l : List ι}

/-! ### The sides have no area -/

theorem volume_segment (a b : ℝ × ℝ) : volume (segment ℝ a b) = 0 := by
  have ne : affineSpan ℝ {a, b} ≠ ⊤ := fun e => by
    have h := collinear_iff_finrank_le_one.1 (collinear_pair ℝ a b)
    rw [← direction_affineSpan, e, AffineSubspace.direction_top, finrank_top, Module.finrank_prod,
      Module.finrank_self] at h
    omega
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume _ ne)
  rw [← convexHull_pair]
  exact convexHull_subset_affineSpan _

theorem volume_trace : volume (trace pos l) = 0 :=
  (measure_biUnion_null_iff (List.finite_toSet (Solid.sides l)).countable).2 fun _ _ => volume_segment _ _

/-- An open set of the plane is in the closure of what is left of it without a set of no area. -/
theorem subset_closure_sdiff {U N : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : volume N = 0) : U ⊆ closure (U \ N) := by
  have d : Dense Nᶜ := interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null h0)
  exact d.open_subset_closure_inter hU

/-! ### The area on the left of a side -/

/-- The count of a side, on the right of the vertical line at `-R`. -/
noncomputable def strip (R : ℝ) (a b y : ℝ × ℝ) : ℝ := if -R < y.1 then (crossing y a b : ℝ) else 0

private theorem strip_up {R : ℝ} {a b : ℝ × ℝ} (ha : -R < a.1) (hb : -R < b.1) (h : a.2 < b.2) :
    Integrable (strip R a b) ∧ ∫ y, strip R a b y = (b.2 - a.2) * ((a.1 + b.1) / 2 + R) := by
  have d : 0 < b.2 - a.2 := sub_pos.2 h
  set m := (b.1 - a.1) / (b.2 - a.2) with hm
  have md : m * (b.2 - a.2) = b.1 - a.1 := div_mul_cancel₀ _ d.ne'
  let X : ℝ → ℝ := fun t => a.1 + m * (t - a.2)
  have Xc : Continuous X := by fun_prop
  let T : Set (ℝ × ℝ) := regionBetween (fun _ => -R) X (Ico a.2 b.2)
  have Tm : MeasurableSet T := measurableSet_regionBetween measurable_const Xc.measurable measurableSet_Ico
  have e : strip R a b = (Prod.swap ⁻¹' T).indicator 1 := by
    ext y
    have c : cross2 a b y = (b.2 - a.2) * (X y.2 - y.1) := by
      simp only [cross2, X]
      linear_combination (-(y.2 - a.2)) * md
    have k : 0 < cross2 a b y * (b.2 - a.2) ↔ y.1 < X y.2 := by
      rw [mul_pos_iff_of_pos_right d, c, mul_pos_iff_of_pos_left d, sub_pos]
    by_cases hy : y ∈ Prod.swap ⁻¹' T
    · rw [indicator_of_mem hy]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
      dsimp only [Prod.fst_swap, Prod.snd_swap] at h1 h2 h3 h4
      simp [strip, h3, crossing, k.2 h4, above, h2, not_lt.2 h1]
    · rw [indicator_of_notMem hy]
      by_cases h3 : -R < y.1
      · have z : crossing y a b = 0 := by
          by_cases h1 : a.2 ≤ y.2
          · by_cases h2 : y.2 < b.2
            · exact ite_eq_right fun q => hy ⟨⟨h1, h2⟩, h3, k.1 q⟩
            · exact crossing_eq_zero_of_above (by simp [above, h2, not_lt.2 h1])
          · have h1 := not_le.1 h1
            exact crossing_eq_zero_of_above (by simp [above, h1, h1.trans h])
        simp [strip, z]
      · simp [strip, h3]
  have pre : volume (Prod.swap ⁻¹' T) = volume T :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage
      Tm.nullMeasurableSet
  have le : ∀ t ∈ Ico a.2 b.2, -R ≤ X t := fun t ht => by
    have c : (b.2 - a.2) * X t = (b.2 - t) * a.1 + (t - a.2) * b.1 := by
      simp only [X]
      linear_combination (t - a.2) * md
    have : 0 ≤ (b.2 - a.2) * (X t + R) := by
      have : (b.2 - a.2) * (X t + R) = (b.2 - t) * (a.1 + R) + (t - a.2) * (b.1 + R) := by linear_combination c
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith)) (mul_nonneg (by linarith [ht.1]) (by linarith))
    linarith [nonneg_of_mul_nonneg_right this d]
  have area : ∫ t in Ico a.2 b.2, (X - fun _ : ℝ => -R) t = (b.2 - a.2) * ((a.1 + b.1) / 2 + R) := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le]
    have D : ∀ t ∈ uIcc a.2 b.2,
        HasDerivAt (fun t => (a.1 + R) * t + m * (t - a.2) ^ 2 / 2) ((X - fun _ : ℝ => -R) t) t := fun t _ => by
      have k : HasDerivAt (fun t => (a.1 + R) * t + m * (t - a.2) ^ 2 / 2)
          ((a.1 + R) * 1 + m * (2 * (t - a.2) ^ 1 * 1) / 2) t :=
        ((hasDerivAt_id' t).const_mul (a.1 + R)).add
          (((((hasDerivAt_id' t).sub_const a.2).pow 2).const_mul m).div_const 2)
      convert k using 1
      simp only [X, Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D ((Xc.sub continuous_const).intervalIntegrable _ _)]
    linear_combination (b.2 - a.2) / 2 * md
  have vol : volume T = ENNReal.ofReal ((b.2 - a.2) * ((a.1 + b.1) / 2 + R)) := by
    rw [← area]
    exact volume_regionBetween_eq_integral ((continuous_const.integrableOn_Icc).mono_set Ico_subset_Icc_self)
      ((Xc.integrableOn_Icc).mono_set Ico_subset_Icc_self) measurableSet_Ico le
  have Sm : MeasurableSet (Prod.swap ⁻¹' T) := measurable_swap Tm
  rw [e]
  refine ⟨(integrable_indicator_iff Sm).2 (integrableOn_const (by rw [pre, vol]; exact ENNReal.ofReal_ne_top)), ?_⟩
  rw [integral_indicator_one Sm, measureReal_def, pre, vol,
    ENNReal.toReal_ofReal (mul_nonneg d.le (by linarith))]

/-- The integral of the count of a side over the points on the right of a vertical line that is on the left of the
side. -/
theorem integral_strip {R : ℝ} {a b : ℝ × ℝ} (ha : -R < a.1) (hb : -R < b.1) :
    Integrable (strip R a b) ∧ ∫ y, strip R a b y = (b.2 - a.2) * ((a.1 + b.1) / 2 + R) := by
  rcases lt_trichotomy a.2 b.2 with h | h | h
  · exact strip_up ha hb h
  · have e : strip R a b = 0 := by
      ext y
      simp [strip, crossing, h]
    rw [e]
    exact ⟨integrable_zero _ _ _, by simp [h]⟩
  · have e : strip R a b = -strip R b a := by
      ext y
      simp only [strip, crossing_swap y b a, Pi.neg_apply]
      split_ifs <;> simp
    obtain ⟨h1, h2⟩ := strip_up hb ha h
    rw [e]
    refine ⟨h1.neg, ?_⟩
    simp only [Pi.neg_apply]
    rw [integral_neg, h2]
    ring

private theorem integral_sum {α : Type*} {G : α → ℝ × ℝ → ℝ} {c : α → ℝ} : ∀ {L : List α},
    (∀ s ∈ L, Integrable (G s) ∧ ∫ y, G s y = c s) →
      Integrable (fun y => (L.map fun s => G s y).sum) ∧ ∫ y, (L.map fun s => G s y).sum = (L.map c).sum
  | [], _ => by simp
  | s :: L, h => by
    obtain ⟨h1, h2⟩ := h s (List.mem_cons_self ..)
    obtain ⟨k1, k2⟩ := integral_sum (L := L) fun s m => h s (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h1.add k1, by rw [integral_add h1 k1, h2, k2]⟩

/-! ### The winding number of an outline -/

/-- The winding number, on the right of the vertical line at `-R`. -/
noncomputable def windingFrom (R : ℝ) (pos : ι → ℝ × ℝ) (l : List ι) (y : ℝ × ℝ) : ℝ :=
  if -R < y.1 then (winding pos l y : ℝ) else 0

/-- Twice the signed area of a closed outline: the sum over its sides of the cross products of their ends. -/
def area2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The integral of the winding number is the signed area. -/
theorem integral_winding {R : ℝ} (h : ∀ p ∈ l, -R < (pos p).1) :
    Integrable (windingFrom R pos l) ∧
      ∫ y, windingFrom R pos l y = loop (fun a b => area2 (pos a) (pos b)) l / 2 := by
  have e : windingFrom R pos l = fun y => ((Solid.sides l).map fun s => strip R (pos s.1) (pos s.2) y).sum := by
    ext y
    have cast : ∀ L : List (ι × ι), (((L.map fun s => crossing y (pos s.1) (pos s.2)).sum : ℤ) : ℝ) =
        (L.map fun s => (crossing y (pos s.1) (pos s.2) : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons s L ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    unfold windingFrom winding loop strip
    split_ifs
    · exact cast _
    · simp
  rw [e]
  obtain ⟨h1, h2⟩ := integral_sum (L := Solid.sides l) (G := fun s => strip R (pos s.1) (pos s.2)) fun s ms =>
    integral_strip (h _ (mem_of_mem_sides ms).1) (h _ (mem_of_mem_sides ms).2)
  refine ⟨h1, h2.trans ?_⟩
  have z := loop_sub (fun p => (pos p).1 * (pos p).2 / 2 + R * (pos p).2) l
  have k : ∀ L : List (ι × ι),
      (L.map fun s => ((pos s.2).2 - (pos s.1).2) * (((pos s.1).1 + (pos s.2).1) / 2 + R)).sum =
        (L.map fun s => area2 (pos s.1) (pos s.2)).sum / 2 +
          (L.map fun s => ((pos s.2).1 * (pos s.2).2 / 2 + R * (pos s.2).2) -
            ((pos s.1).1 * (pos s.1).2 / 2 + R * (pos s.1).2)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, ih, area2]
      ring
  unfold loop at z ⊢
  rw [k, z, add_zero]

/-- The winding number about each point off a simple polygon is zero where the signed area of the polygon is. -/
theorem SimplePolygon.winding_eq_zero {v : ℕ → ℝ × ℝ} {n : ℕ} (h : SimplePolygon v n) (e : trace pos l = polygon v n)
    (zero : loop (fun a b => area2 (pos a) (pos b)) l = 0) {x : ℝ × ℝ} (hx : x ∉ trace pos l) :
    winding pos l x = 0 := by
  by_contra w
  obtain ⟨R, hR⟩ : ∃ R : ℝ, -R < x.1 ∧ ∀ p ∈ l, -R < (pos p).1 := by
    have : ∀ l : List ι, ∃ R : ℝ, -R < x.1 ∧ ∀ p ∈ l, -R < (pos p).1 := by
      intro l
      induction l with
      | nil => exact ⟨-x.1 + 1, by linarith, by simp⟩
      | cons a l ih =>
        obtain ⟨R, h1, h2⟩ := ih
        refine ⟨max R (-(pos a).1 + 1), by linarith [le_max_left R (-(pos a).1 + 1)], fun p mp => ?_⟩
        rcases List.mem_cons.1 mp with rfl | mp
        · linarith [le_max_right R (-(pos p).1 + 1)]
        · linarith [h2 p mp, le_max_left R (-(pos a).1 + 1)]
    exact this l
  obtain ⟨h1, h2⟩ := integral_winding hR.2
  rw [zero, zero_div] at h2
  -- Off the outline the winding number is zero or that about `x`.
  have one : ∀ y ∉ trace pos l, winding pos l y = 0 ∨ winding pos l y = winding pos l x := fun y hy => by
    by_cases wy : winding pos l y = 0
    · exact .inl wy
    · have by_ := (h.isBounded_iff e hx w hy).2 wy
      have bx := (h.isBounded_iff e hx w hx).2 w
      have k := h.component_unique (e ▸ hy) (e ▸ hx) (e ▸ by_) (e ▸ bx)
      refine .inr (winding_eq_of_mem_component ?_)
      rw [e, ← k]
      exact mem_connectedComponentIn (e ▸ hy)
  have nonneg : 0 ≤ᵐ[volume] fun y => (winding pos l x : ℝ) * windingFrom R pos l y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_trace (pos := pos) (l := l))] with y hy
    simp only [windingFrom, Pi.zero_apply]
    split_ifs
    · rcases one y hy with k | k <;> rw [k]
      · simp
      · exact mul_self_nonneg _
    · simp
  have all := (integral_eq_zero_iff_of_nonneg_ae nonneg (h1.const_mul _)).1 (by rw [integral_const_mul, h2, mul_zero])
  have near : ∀ᶠ y in 𝓝 x, winding pos l y = winding pos l x ∧ -R < y.1 :=
    (winding_eventuallyEq hx).and ((isOpen_lt continuous_const continuous_fst).mem_nhds hR.1)
  have pos := Measure.measure_pos_of_mem_nhds (volume : Measure (ℝ × ℝ)) near
  refine pos.ne' (measure_mono_null (fun y hy => ?_) all)
  change ¬ _ = _
  simp only [windingFrom, hy.1, hy.2, ite_eq_left, Pi.zero_apply]
  exact mul_self_ne_zero.2 (Int.cast_ne_zero.2 w)

end LeanKernel.Planar
