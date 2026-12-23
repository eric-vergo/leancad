import Proofs.LoftCurve

/-!
# The volume of a loft with a straight skin

In this file we prove that the volume of a loft with a straight skin through outlines of lines and arcs is between the kernel's
two numbers, for all closed outlines that its enclosures hold.

## Main statements

* `LeanKernel.Planar.ClosedCurve.mem_inside_iff`: the points inside are those with a winding number other than zero.
* `LeanKernel.Loft.measurableSet_filled`: what the cross-sections enclose, all together, is measurable.
* `LeanKernel.Loft.Made.within`: the volume.
* `LeanKernel.Spec.loftVolume_holds`: the same for each loft that `Loft.through` makes of outlines that are not tilted.

## Tags

loft, ruled surface, volume, enclosure
-/

open Set MeasureTheory

namespace LeanKernel

namespace Planar

/-- Off the curve, the points inside are those with a winding number other than zero. -/
theorem ClosedCurve.mem_inside_iff {γ γ' : ℕ → ℝ → ℝ × ℝ} {n : ℕ} (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) {z : ℝ × ℝ}
    (hz : z ∉ track γ n) : z ∈ inside (track γ n) ↔ windingAt γ γ' n z ≠ 0 := by
  obtain ⟨τ, t, -, val⟩ := h.exists_winding d
  refine ⟨fun m => ?_, fun m => by_contra fun k => m ((val z hz).2 k)⟩
  rw [(val z hz).1 m]
  rcases t with rfl | rfl <;> simp

/-- The winding number of a curve that depends on `u`, about a point, is measurable in both. -/
theorem measurable_windingAt {γ γ' : ℝ → ℕ → ℝ → ℝ × ℝ} (c : ∀ j, Continuous fun q : ℝ × ℝ => γ q.1 j q.2)
    (c' : ∀ j, Continuous fun q : ℝ × ℝ => γ' q.1 j q.2) (n : ℕ) :
    Measurable fun q : ℝ × (ℝ × ℝ) => windingAt (γ q.1) (γ' q.1) n q.2 := by
  unfold windingAt windingIntegral
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun j _ => ?_) _
  have clamp : Continuous fun s : ℝ => ((projIcc 0 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hold : ∀ {γ : ℝ → ℕ → ℝ → ℝ × ℝ}, (Continuous fun q : ℝ × ℝ => γ q.1 j q.2) →
      Continuous fun q : (ℝ × (ℝ × ℝ)) × ℝ => held (γ q.1.1 j) q.2 := fun {γ} c =>
    toC.continuous.comp (c.comp (continuous_fst.fst.prodMk (clamp.comp continuous_snd)))
  have m : Measurable fun q : (ℝ × (ℝ × ℝ)) × ℝ => held (γ' q.1.1 j) q.2 * (held (γ q.1.1 j) q.2 - toC q.1.2)⁻¹ :=
    (hold (c' j)).measurable.mul ((hold (c j)).sub (toC.continuous.comp continuous_fst.snd)).measurable.inv
  simp only [cauchy, intervalIntegral.integral_of_le zero_le_one]
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1))).measurable

/-- The points of a curve that depends on `u` are a closed set together with `u`. -/
theorem isClosed_piece {γ : ℝ → ℝ → ℝ × ℝ} (c : Continuous fun q : ℝ × ℝ => γ q.1 q.2) :
    IsClosed {q : ℝ × (ℝ × ℝ) | q.2 ∈ γ q.1 '' Icc 0 1} := by
  have k : IsClosed {q : Icc (0 : ℝ) 1 × (ℝ × (ℝ × ℝ)) | γ q.2.1 q.1 = q.2.2} :=
    isClosed_eq (c.comp (continuous_snd.fst.prodMk (continuous_subtype_val.comp continuous_fst))) continuous_snd.snd
  have := isClosedMap_snd_of_compactSpace _ k
  convert this using 1
  ext q
  simp only [mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, e⟩
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, e⟩

end Planar

namespace Loft

open Planar Tight

local notation "vol" => MeasureTheory.volume

theorem Piece.continuous_at (p : Piece) : Continuous p.at_ :=
  continuous_iff_continuousAt.2 fun x => (p.hasDerivAt_at x).continuousAt

theorem continuous_sect (c : ℕ → ℕ → Piece) (k j : ℕ) : Continuous fun q : ℝ × ℝ => sect c k q.1 j q.2 := by
  have h1 := (c k j).continuous_at; have h2 := (c (k + 1) j).continuous_at
  unfold sect; fun_prop

theorem continuous_sect' (c : ℕ → ℕ → Piece) (k j : ℕ) : Continuous fun q : ℝ × ℝ => sect' c k q.1 j q.2 := by
  have h1 := (c k j).continuous_rate; have h2 := (c (k + 1) j).continuous_rate
  unfold sect'; fun_prop

/-- What the cross-sections of a layer enclose, all together, is measurable, where each of them is a simple closed curve. -/
theorem measurableSet_filled {c : ℕ → ℕ → Piece} {k n : ℕ} (h : ∀ u ∈ Ioo (0 : ℝ) 1, ClosedCurve (sect c k u) n) :
    MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (curveAt n (c k) (c (k + 1)) q.1)} := by
  have e : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (curveAt n (c k) (c (k + 1)) q.1)} =
      Prod.fst ⁻¹' Ioo (0 : ℝ) 1 ∩ ((⋃ j ∈ Finset.range n, {q : ℝ × (ℝ × ℝ) | q.2 ∈ sect c k q.1 j '' Icc 0 1}) ∪
        {q | windingAt (sect c k q.1) (sect' c k q.1) n q.2 = 0}ᶜ) := by
    ext ⟨u, p⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union, mem_iUnion, mem_compl_iff]
    refine and_congr_right fun hu => ?_
    have m : p ∈ track (sect c k u) n ↔ ∃ j, ∃ _ : j ∈ Finset.range n, p ∈ sect c k u j '' Icc 0 1 :=
      by simp only [track, mem_iUnion]
    rw [← m, ← track_sect]
    by_cases k' : p ∈ track (sect c k u) n
    · simp only [filled, mem_union, k', true_or]
    · have := (h u hu).mem_inside_iff (smoothPieces_sect c k u n) k'
      simp only [filled, mem_union, k', false_or]
      exact this
  rw [e]
  refine (measurable_fst measurableSet_Ioo).inter (MeasurableSet.union ?_ ?_)
  · exact Finset.measurableSet_biUnion _ fun j _ => (isClosed_piece (γ := fun u => sect c k u j) (continuous_sect c k j)).measurableSet
  · exact (measurable_windingAt (continuous_sect c k) (continuous_sect' c k) n (measurableSet_singleton 0)).compl

/-! ### The integral round a cross-section -/

/-- Twice what two outlines add together to the area. -/
noncomputable def mixed (c : ℕ → ℕ → Piece) (n p q : ℕ) : ℝ := around2 (fun i j => (c i j).at_) (fun i j => (c i j).rate) n p q

theorem around_sect (c : ℕ → ℕ → Piece) (k n : ℕ) (u : ℝ) : Planar.around (sect c k u) (sect' c k u) n =
    (1 - u) * ((1 - u) * mixed c n k k + u * mixed c n k (k + 1)) +
      u * ((1 - u) * mixed c n (k + 1) k + u * mixed c n (k + 1) (k + 1)) := by
  simp only [Planar.around, mixed, around2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (c k j).continuous_at; have h2 := (c (k + 1) j).continuous_at
  have h3 := (c k j).continuous_rate; have h4 := (c (k + 1) j).continuous_rate
  have ii : ∀ {f g : ℝ → ℝ × ℝ}, Continuous f → Continuous g → IntervalIntegrable (fun x => swept (f x) (g x)) vol 0 1 :=
    fun hf hg => (by unfold swept; fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul (1 - u), ← intervalIntegral.integral_const_mul u,
    ← intervalIntegral.integral_const_mul (1 - u), ← intervalIntegral.integral_const_mul u,
    ← intervalIntegral.integral_add ((ii h1 h3).const_mul _) ((ii h1 h4).const_mul _),
    ← intervalIntegral.integral_add ((ii h2 h3).const_mul _) ((ii h2 h4).const_mul _),
    ← intervalIntegral.integral_const_mul (1 - u), ← intervalIntegral.integral_const_mul u,
    ← intervalIntegral.integral_add ((((ii h1 h3).const_mul _).add ((ii h1 h4).const_mul _)).const_mul _)
      ((((ii h2 h3).const_mul _).add ((ii h2 h4).const_mul _)).const_mul _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sect, sect', swept, area2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem around2_way (k : ℤ) (c : ℕ → ℕ → Piece) (n p q : ℕ) :
    around2 (way k c) (way' k c) n p q = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * mixed c n p q := by
  simp only [mixed, around2, Finset.mul_sum, ← intervalIntegral.integral_const_mul]
  refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_congr fun x _ => ?_
  simp only [way, way', swept, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {t : Loft} {c : ℕ → ℕ → Piece}

/-- The area of a cross-section by the forms, in the units of the loft, is half the integral round it. -/
theorem Made.sectionArea_eq (m : Made t) {k : ℕ} (hk : k + 1 < t.heights.size) (u : ℝ) :
    sectionArea t (way t.scale c) (way' t.scale c) k u =
      ((2 : ℝ) ^ t.scale)⁻¹ * ((2 : ℝ) ^ t.scale)⁻¹ * (Planar.around (sect c k u) (sect' c k u) t.around / 2) := by
  have ly := m.layers
  have hw : k < t.weights.size := by omega
  have one : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range t.heights.size,
      (if i = k then 1 - u else if i = k + 1 then u else 0) * g i = (1 - u) * g k + u * g (k + 1) := fun g => by
    rw [← sum_two hk (fun i => (1 - u) * g i) fun i => u * g i]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have e : sectionArea t (way t.scale c) (way' t.scale c) k u = ∑ i ∈ Finset.range t.heights.size,
      (if i = k then 1 - u else if i = k + 1 then u else 0) * ∑ j ∈ Finset.range t.heights.size,
        (if j = k then 1 - u else if j = k + 1 then u else 0) * (around2 (way t.scale c) (way' t.scale c) t.around i j / 2) := by
    rw [sectionArea, m.spans]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [m.weight hw (Finset.mem_range.1 hi), m.weight hw (Finset.mem_range.1 hj)]
    ring
  rw [e, one, one, one, around_sect]
  simp only [around2_way]
  ring

/-- The cross-sections of a loft with a straight skin, layer by layer. -/
theorem Made.stack (m : Made t) (fits : t.Fits c) :
    Stack t.heights.size (t.tips.1 = true) (t.tips.2 = true) (fun k => (t.heights[k]! : ℝ))
      (fun k u => Planar.around (sect c k u) (sect' c k u) t.around) fun k u =>
        filled (curveAt t.around (c k) (c (k + 1)) u) := by
  have two := m.two
  have s0 : (0 : ℝ) < ((2 : ℝ) ^ t.scale)⁻¹ := by positivity
  have hr : (if t.tips.1 then 1 else 0) < t.spans.size := by rw [m.spans]; split_ifs <;> omega
  have p := Fix.pos_of_holds (formsOf_spec (fits.rows m.spans) m.even hr hr) (m.forms ▸ m.real)
  rw [around2_way] at p
  have p := (mul_pos_iff_of_pos_left (mul_pos s0 s0)).1 p
  refine ⟨fun k hk => by exact_mod_cast m.rise k hk, m.both, fun k _ => ?_, fun k _ => ?_,
    fun k hk u o => (m.volume_filled fits hk o).2,
    fun l => ?_, fun l => ?_, fun k hk u hu => (m.volume_filled fits hk (open_of_mem hu)).1,
    fun k hk => measurableSet_filled fun u hu => m.closedCurve_sect fits hk (open_of_mem hu)⟩
  · simp only [around_sect]; fun_prop
  · simp only [around_sect]; ring
  · rw [ite_eq_left l] at p
    simp only [around_sect]; linarith
  · rw [ite_eq_right l] at p
    simp only [around_sect]; linarith

/-- The volume of a loft with a straight skin through outlines of lines and arcs, whatever closed outlines its numbers hold. -/
theorem Made.within (m : Made t) (fits : t.Fits c) : t.Within (t.body c) := by
  have ly := m.layers
  have s0 : (2 : ℝ) ^ t.scale ≠ 0 := by positivity
  have stack := m.stack fits
  have v := stack.volume_slabs
  have w := weighedVolume_spec (fits.rows m.spans) m.even m.forms m.flat
  have e : (∑ k ∈ Finset.range t.weights.size, ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
      sectionArea t (way t.scale c) (way' t.scale c) k u) * (2 : ℝ) ^ (t.scale * 2) =
      ∑ k ∈ Finset.range (t.heights.size - 1), ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
        Planar.around (sect c k u) (sect' c k u) t.around / 2 := by
    rw [show t.heights.size - 1 = t.weights.size by omega, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [m.sectionArea_eq (by omega), zpow_mul]
    norm_cast
    field_simp
  rw [e] at w
  have body : t.body c = {x : R3 | ∃ k, k + 1 < t.heights.size ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      x 2 = (1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ) ∧
      (x 0, x 1) ∈ filled (curveAt t.around (c k) (c (k + 1)) u)} := rfl
  rw [← body] at v
  have fin : vol (t.body c) ≠ ⊤ := by rw [v]; exact ENNReal.ofReal_ne_top
  have real := (congrArg ENNReal.toReal v).trans (ENNReal.toReal_ofReal stack.sum_nonneg)
  rw [← real] at w
  exact ⟨fin, w.1, w.2⟩

end Loft

/-- The volume of a loft with a straight skin through untilted outlines is finite and lies between the kernel's two numbers, for
all closed outlines of lines and arcs that its enclosures hold. -/
theorem Spec.loftVolume_holds : loftVolume := fun _ _ _ h _ fits =>
  (Loft.from_through h.flat h.made).1.within fits

end LeanKernel
