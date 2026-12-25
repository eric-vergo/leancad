import Proofs.LoftCurve

/-!
# The volume of a loft

In this file we prove that the volume of a loft through untilted outlines of lines and arcs, free or upright at its ends, is between the
kernel's two numbers, for all closed outlines that its enclosures hold.

## Main statements

* `LeanKernel.Planar.ClosedCurve.mem_inside_iff`: the points inside are those with a winding number other than zero.
* `LeanKernel.Loft.measurableSet_filled`: what the cross-sections enclose, all together, is measurable.
* `LeanKernel.Loft.Made.within`: the volume.
* `LeanKernel.Spec.loftVolume_holds`: the same for each loft with a straight skin that `Loft.through` makes of untilted outlines.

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

theorem continuous_sect (t : Loft) (c : ℕ → ℕ → Piece) (k j : ℕ) : Continuous fun q : ℝ × ℝ => sect t c k q.1 j q.2 := by
  unfold sect fig
  exact continuous_finsetSum _ fun i _ =>
    ((Cubic.continuous_at _).comp continuous_fst).smul ((c i j).continuous_at.comp continuous_snd)

theorem continuous_sect' (t : Loft) (c : ℕ → ℕ → Piece) (k j : ℕ) : Continuous fun q : ℝ × ℝ => sect' t c k q.1 j q.2 := by
  unfold sect' fig
  exact continuous_finsetSum _ fun i _ =>
    ((Cubic.continuous_at _).comp continuous_fst).smul ((c i j).continuous_rate.comp continuous_snd)

/-- What the cross-sections of a layer enclose, all together, is measurable, where each of them is a simple closed curve. -/
theorem measurableSet_filled {t : Loft} {c : ℕ → ℕ → Piece} {k n : ℕ} (h : ∀ u ∈ Ioo (0 : ℝ) 1, ClosedCurve (sect t c k u) n) :
    MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (track (sect t c k q.1) n)} := by
  have e : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (track (sect t c k q.1) n)} =
      Prod.fst ⁻¹' Ioo (0 : ℝ) 1 ∩ ((⋃ j ∈ Finset.range n, {q : ℝ × (ℝ × ℝ) | q.2 ∈ sect t c k q.1 j '' Icc 0 1}) ∪
        {q | windingAt (sect t c k q.1) (sect' t c k q.1) n q.2 = 0}ᶜ) := by
    ext ⟨u, p⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union, mem_iUnion, mem_compl_iff]
    refine and_congr_right fun hu => ?_
    have m : p ∈ track (sect t c k u) n ↔ ∃ j, ∃ _ : j ∈ Finset.range n, p ∈ sect t c k u j '' Icc 0 1 :=
      by simp only [track, mem_iUnion]
    rw [← m]
    by_cases k' : p ∈ track (sect t c k u) n
    · simp only [filled, mem_union, k', true_or]
    · have := (h u hu).mem_inside_iff (smoothPieces_sect t c k u n) k'
      simp only [filled, mem_union, k', false_or]
      exact this
  rw [e]
  refine (measurable_fst measurableSet_Ioo).inter (MeasurableSet.union ?_ ?_)
  · exact Finset.measurableSet_biUnion _ fun j _ =>
      (isClosed_piece (γ := fun u => sect t c k u j) (continuous_sect t c k j)).measurableSet
  · exact (measurable_windingAt (continuous_sect t c k) (continuous_sect' t c k) n (measurableSet_singleton 0)).compl

/-! ### The integral round a cross-section -/

/-- Twice what two outlines add together to the area. -/
noncomputable def mixed (c : ℕ → ℕ → Piece) (n p q : ℕ) : ℝ := around2 (fun i j => (c i j).at_) (fun i j => (c i j).rate) n p q

theorem around_sect (t : Loft) (c : ℕ → ℕ → Piece) (k n : ℕ) (u : ℝ) : Planar.around (sect t c k u) (sect' t c k u) n =
    ∑ i ∈ Finset.range (t.weights[k]!).size, ∑ j ∈ Finset.range (t.weights[k]!).size,
      ((t.weights[k]!)[i]!).at_ u * ((t.weights[k]!)[j]!).at_ u * mixed c n i j := by
  simp only [Planar.around, mixed, around2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ii : ∀ i j : ℕ, IntervalIntegrable (fun x => swept ((c i p).at_ x) ((c j p).rate x)) vol 0 1 := fun i j => by
    have h1 := (c i p).continuous_at; have h2 := (c j p).continuous_rate
    exact (by unfold swept; fun_prop : Continuous _).intervalIntegrable _ _
  simp only [← intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_finsetSum fun j _ => (ii i j).const_mul _).symm,
    ← intervalIntegral.integral_finsetSum fun i _ => ?_]
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [sect, sect', area2, fig_fst, fig_snd, swept]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have := fun j => (ii i j).const_mul (((t.weights[k]!)[i]!).at_ u * ((t.weights[k]!)[j]!).at_ u)
    have := IntervalIntegrable.sum (Finset.range (t.weights[k]!).size) fun j _ => this j
    simpa only [Finset.sum_fn] using this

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
      ((2 : ℝ) ^ t.scale)⁻¹ * ((2 : ℝ) ^ t.scale)⁻¹ * (Planar.around (sect t c k u) (sect' t c k u) t.around / 2) := by
  rw [around_sect, sectionArea, m.rows k (by have := m.layers; omega), Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [around2_way]; ring

/-- Where one outline has the weight one and the others zero, the integral round the cross-section is that round the outline. -/
theorem Made.around_own (m : Made t) {k : ℕ} (hk : k < t.weights.size) {u : ℝ} {a : ℕ} (ha : a < t.spans.size)
    (h : ∀ i < t.spans.size, ((t.weights[k]!)[i]!).at_ u = if i = a then 1 else 0) (n : ℕ) :
    Planar.around (sect t c k u) (sect' t c k u) n = mixed c n a a := by
  rw [around_sect, m.rows k hk, Finset.sum_eq_single a, Finset.sum_eq_single a]
  · rw [h a ha, ite_eq_left rfl]; ring
  · intro j hj q; rw [h j (Finset.mem_range.1 hj), ite_eq_right q]; ring
  · intro q; exact absurd (Finset.mem_range.2 ha) q
  · intro j hj q; simp only [h j (Finset.mem_range.1 hj), ite_eq_right q, zero_mul, Finset.sum_const_zero]
  · intro q; exact absurd (Finset.mem_range.2 ha) q

theorem Made.around_join (m : Made t) {k : ℕ} (hk : k + 1 < t.weights.size) (n : ℕ) :
    Planar.around (sect t c k 1) (sect' t c k 1) n = Planar.around (sect t c (k + 1) 0) (sect' t c (k + 1) 0) n := by
  have e : ∀ i < t.spans.size, ((t.weights[k]!)[i]!).at_ 1 = ((t.weights[k + 1]!)[i]!).at_ 0 := fun i hi => by
    rw [Cubic.at_one, Cubic.at_zero, m.joins k hk i hi]
  rw [around_sect, around_sect, m.rows k (by omega), m.rows (k + 1) hk]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [e i (Finset.mem_range.1 hi), e j (Finset.mem_range.1 hj)]

/-- The cross-sections of a loft, layer by layer. -/
theorem Made.stack (m : Made t) (fits : t.Keeps c) :
    Stack t.heights.size (t.tips.1 = true) (t.tips.2 = true) (fun k => (t.heights[k]! : ℝ))
      (fun k u => Planar.around (sect t c k u) (sect' t c k u) t.around) fun k u => filled (track (sect t c k u) t.around) := by
  have two := m.two
  have s0 : (0 : ℝ) < ((2 : ℝ) ^ t.scale)⁻¹ := by positivity
  have hr : (if t.tips.1 then 1 else 0) < t.spans.size := by have := m.many; split_ifs <;> omega
  have p := Fix.pos_of_holds (formsOf_spec fits.rows m.even hr hr) (m.forms ▸ m.real)
  rw [around2_way] at p
  have p := (mul_pos_iff_of_pos_left (mul_pos s0 s0)).1 p
  refine ⟨fun k hk => by exact_mod_cast m.rise k hk, m.both, fun k _ => ?_, fun k hk => ?_,
    fun k hk u o => (m.volume_filled fits hk o).2,
    fun l => ?_, fun l => ?_, fun k hk u hu => (m.volume_filled fits hk (open_of_mem hu)).1,
    fun k hk => measurableSet_filled fun u hu => m.closedCurve_sect fits hk (open_of_mem hu)⟩
  · simp only [around_sect]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((Cubic.continuous_at _).mul (Cubic.continuous_at _)).mul continuous_const
  · exact m.around_join (by have := m.layers; omega) _
  · rw [ite_eq_left l] at p
    rw [m.around_own (by have := m.layers; omega) (a := 1) (by have := m.many; omega) fun i hi => ?_]
    · exact p
    · rw [Cubic.at_one, m.second l i hi]; split_ifs <;> simp
  · rw [ite_eq_right l] at p
    rw [m.around_own (by have := m.layers; omega) (a := 0) (by have := m.many; omega) fun i hi => ?_]
    · exact p
    · rw [Cubic.at_zero, m.first i hi]; split_ifs <;> simp

/-- What the cross-sections of all layers enclose. -/
def stacked (t : Loft) (c : ℕ → ℕ → Piece) : Set R3 := {x | ∃ k, k + 1 < t.heights.size ∧ ∃ u ∈ Icc (0 : ℝ) 1,
  x 2 = (1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ) ∧ (x 0, x 1) ∈ filled (track (sect t c k u) t.around)}

/-- The volume of a loft through untilted outlines of lines and arcs, whatever closed outlines its numbers hold. -/
theorem Made.within (m : Made t) (fits : t.Keeps c) : t.Within (t.stacked c) := by
  have ly := m.layers
  have s0 : (2 : ℝ) ^ t.scale ≠ 0 := by positivity
  have stack := m.stack fits
  have v := stack.volume_slabs
  have w := weighedVolume_spec fits.rows m.even m.forms m.flat
  have e : (∑ k ∈ Finset.range t.weights.size, ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
      sectionArea t (way t.scale c) (way' t.scale c) k u) * (2 : ℝ) ^ (t.scale * 2) =
      ∑ k ∈ Finset.range (t.heights.size - 1), ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
        Planar.around (sect t c k u) (sect' t c k u) t.around / 2 := by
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
  change vol (t.stacked c) = _ at v
  have fin : vol (t.stacked c) ≠ ⊤ := by rw [v]; exact ENNReal.ofReal_ne_top
  have real := (congrArg ENNReal.toReal v).trans (ENNReal.toReal_ofReal stack.sum_nonneg)
  rw [← real] at w
  exact ⟨fin, w.1, w.2⟩

/-- For a straight skin these are the solid of the statements about it. -/
theorem Straight.stacked_eq (s : Straight t) (m : Made t) (c : ℕ → ℕ → Piece) : t.stacked c = t.straightBody c := by
  ext x
  refine exists_congr fun k => and_congr_right fun hk => exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ =>
    ?_
  rw [s.track_sect m c hk]

end Loft

/-- The volume of a loft with a straight skin through untilted outlines is finite and lies between the kernel's two numbers, for
all closed outlines of lines and arcs that its enclosures hold. -/
theorem Spec.loftVolume_holds : loftVolume := fun _ _ _ h c fits =>
  let ⟨m, s, _⟩ := Loft.from_through h.flat h.made
  s.stacked_eq m c ▸ m.within (fits.keeps s.1)

end LeanKernel
