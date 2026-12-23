import Proofs.LoftForms
import Proofs.TightDrawn

/-!
# Solids between closed curves that change evenly

In this file we find the volume of a solid from the areas of its cross-sections, layer by layer. The integral round the
cross-sections, twice their area up to a sign, is not zero, but for a point at either end, so it keeps its sign.

## Main definitions

* `LeanKernel.Loft.Stack`: the cross-sections, and what is asked of them.
* `LeanKernel.Loft.slab`: the solid in one layer.

## Main statements

* `LeanKernel.Loft.Stack.pos`: all cross-sections are gone round the same way.
* `LeanKernel.Loft.Stack.volume_slabs`: the volume.

## Tags

cross-section, volume, Fubini
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Loft

local notation "vol" => MeasureTheory.volume

/-! ### The volume between two heights -/

/-- The points at a height between `a` and `b`, at the share `u` of the way, that are in `F u`. -/
def slab (a b : ℝ) (F : ℝ → Set (ℝ × ℝ)) : Set R3 := {x | ∃ u ∈ Ioo (0 : ℝ) 1, x 2 = (1 - u) * a + u * b ∧ (x 0, x 1) ∈ F u}

theorem volume_slab {a b : ℝ} (ab : a < b) {F : ℝ → Set (ℝ × ℝ)}
    (m : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ F q.1})
    {A : ℝ → ℝ} (cA : Continuous A) (hA : ∀ u ∈ Ioo (0 : ℝ) 1, vol (F u) = ENNReal.ofReal (A u))
      (A0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ A u) :
    MeasurableSet (slab a b F) ∧ vol (slab a b F) = ENNReal.ofReal ((b - a) * ∫ u in (0 : ℝ)..1, A u) := by
  have d : 0 < b - a := sub_pos.2 ab
  let g : ℝ → ℝ := fun z => (z - a) / (b - a)
  have cg : Continuous g := by unfold g; fun_prop
  have hg : ∀ z, g z ∈ Ioo (0 : ℝ) 1 ↔ z ∈ Ioo a b := fun z => by
    simp only [g, mem_Ioo, lt_div_iff₀ d, div_lt_iff₀ d]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let T : Set (ℝ × (ℝ × ℝ)) := (fun q => (g q.1, q.2)) ⁻¹' {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ F q.1}
  have mT : MeasurableSet T := (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) => (g q.1, q.2)) m
  have e : slab a b F = Tight.split 2 ⁻¹' T := by
    ext x
    change (∃ u ∈ Ioo (0 : ℝ) 1, x 2 = (1 - u) * a + u * b ∧ (x 0, x 1) ∈ F u) ↔
      g (x 2) ∈ Ioo (0 : ℝ) 1 ∧ (x 0, x 1) ∈ F (g (x 2))
    constructor
    · rintro ⟨u, hu, hz, hx⟩
      have : g (x 2) = u := by simp only [g]; rw [hz, div_eq_iff d.ne']; ring
      rw [this]; exact ⟨hu, hx⟩
    · rintro ⟨hu, hx⟩
      exact ⟨_, hu, by simp only [g]; field_simp; ring, hx⟩
  refine ⟨e ▸ Tight.split_measurable 2 mT, ?_⟩
  rw [e, (Tight.split_preserving 2).measure_preimage mT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply mT]
  have s : ∀ z, vol (Prod.mk z ⁻¹' T) = (Ioo a b).indicator (fun z => ENNReal.ofReal (A (g z))) z := fun z => by
    have : Prod.mk z ⁻¹' T = {p | g z ∈ Ioo (0 : ℝ) 1 ∧ p ∈ F (g z)} := rfl
    rw [this]
    by_cases k : z ∈ Ioo a b
    · rw [indicator_of_mem k, ← hA _ ((hg z).2 k)]
      simp only [(hg z).2 k, true_and, ofPred_mem_eq]
    · rw [indicator_of_notMem k]
      simp [(hg z).not.2 k]
  simp only [s]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal ?_ ?_]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ab.le]
    have k := intervalIntegral.integral_comp_div_sub (a := a) (b := b) A d.ne' (a / (b - a))
    have e1 : ∀ z, g z = z / (b - a) - a / (b - a) := fun z => by simp only [g]; ring
    simp only [e1]
    rw [k, smul_eq_mul, show a / (b - a) - a / (b - a) = 0 by ring, show b / (b - a) - a / (b - a) = 1 by field_simp]
  · exact ((cA.comp cg).integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun z hz => A0 _ ((hg z).2 hz))

/-! ### The layers -/

/-- The shares of the layer `k` of `N - 1` at which the cross-section is no point, where the lowest outline is one if `low`
holds, and the highest if `high` does. -/
def Open (N : ℕ) (low high : Prop) (k : ℕ) (u : ℝ) : Prop :=
  u ∈ Icc (0 : ℝ) 1 ∧ (low → k = 0 → 0 < u) ∧ (high → k + 2 = N → u < 1)

theorem open_of_mem {N : ℕ} {low high : Prop} {k : ℕ} {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : Open N low high k u :=
  ⟨⟨h.1.le, h.2.le⟩, fun _ _ => h.1, fun _ _ => h.2⟩

/-- Sets `F k u` in the layers between the heights `h`, at the share `u` of the way from `h k` to the next, with the integrals `A
k u` round them, which are twice their areas up to a sign; that round one of the first two outlines is positive. -/
structure Stack (N : ℕ) (low high : Prop) (h : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (F : ℕ → ℝ → Set (ℝ × ℝ)) : Prop where
  rise : ∀ k, k + 1 < N → h k < h (k + 1)
  both : low → high → N ≠ 2
  cont : ∀ k, k + 1 < N → Continuous (A k)
  join : ∀ k, k + 2 < N → A k 1 = A (k + 1) 0
  ne : ∀ k, k + 1 < N → ∀ u, Open N low high k u → A k u ≠ 0
  tip : low → 0 < A 0 1
  first : ¬ low → 0 < A 0 0
  area : ∀ k, k + 1 < N → ∀ u ∈ Ioo (0 : ℝ) 1, vol (F k u) = ENNReal.ofReal (|A k u| / 2)
  meas : ∀ k, k + 1 < N → MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ F k q.1}

namespace Stack

variable {N : ℕ} {low high : Prop} {h : ℕ → ℝ} {A : ℕ → ℝ → ℝ} {F : ℕ → ℝ → Set (ℝ × ℝ)}

/-- All cross-sections are gone round counterclockwise, as one of the first two outlines is: the integral does not pass zero. -/
theorem pos (s : Stack N low high h A F) : ∀ k, k + 1 < N → ∀ u, Open N low high k u → 0 < A k u := by
  have keep : ∀ k, k + 1 < N → ∀ u₀, Open N low high k u₀ → 0 < A k u₀ → ∀ u, Open N low high k u → 0 < A k u := by
    intro k hk u₀ o₀ p₀ u o
    by_contra q
    obtain ⟨w, hw, e⟩ := intermediate_value_uIcc (a := u) (b := u₀) (s.cont k hk).continuousOn
      (mem_uIcc.2 (.inl ⟨not_lt.1 q, p₀.le⟩))
    have ow : Open N low high k w := by
      rcases mem_uIcc.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨o.1.1.trans h1, h2.trans o₀.1.2⟩, fun a b => (o.2.1 a b).trans_le h1, fun a b => h2.trans_lt (o₀.2.2 a b)⟩
      · exact ⟨⟨o₀.1.1.trans h1, h2.trans o.1.2⟩, fun a b => (o₀.2.1 a b).trans_le h1, fun a b => h2.trans_lt (o.2.2 a b)⟩
    exact s.ne k hk w ow e
  intro k
  induction k with
  | zero =>
    intro hk
    by_cases l : low
    · exact keep 0 hk 1 ⟨by simp, fun _ _ => one_pos, fun a b => absurd b.symm (s.both l a)⟩ (s.tip l)
    · exact keep 0 hk 0 ⟨by simp, fun a _ => absurd a l, fun _ _ => one_pos⟩ (s.first l)
  | succ k ih =>
    intro hk
    have := ih (by omega) 1 ⟨by simp, fun _ _ => one_pos, fun _ b => by omega⟩
    rw [s.join k hk] at this
    exact keep (k + 1) hk 0 ⟨by simp, fun _ b => by omega, fun _ _ => one_pos⟩ this

theorem volume_one (s : Stack N low high h A F) {k : ℕ} (hk : k + 1 < N) :
    MeasurableSet (slab (h k) (h (k + 1)) (F k)) ∧
      vol (slab (h k) (h (k + 1)) (F k)) = ENNReal.ofReal ((h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, A k u / 2) :=
  volume_slab (s.rise k hk) (s.meas k hk) ((s.cont k hk).div_const 2)
    (fun u hu => by rw [s.area k hk u hu, abs_of_pos (s.pos k hk u (open_of_mem hu))])
    fun u hu => by have := s.pos k hk u (open_of_mem hu); positivity

theorem mono (s : Stack N low high h A F) {i j : ℕ} (ij : i ≤ j) (hj : j < N) : h i ≤ h j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (s.rise j hj).le

theorem term_nonneg (s : Stack N low high h A F) :
    ∀ k ∈ Finset.range (N - 1), 0 ≤ (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, A k u / 2 := by
  intro k hk
  have hk : k + 1 < N := by have := Finset.mem_range.1 hk; omega
  refine mul_nonneg (sub_nonneg.2 (s.rise k hk).le) (intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_)
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  have z : vol ({0, 1} : Set ℝ) = 0 := (toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with u hu m
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu
  have := s.pos k hk u (open_of_mem ⟨lt_of_le_of_ne m.1 (Ne.symm hu.1), lt_of_le_of_ne m.2 hu.2⟩)
  change 0 ≤ A k u / 2
  positivity

theorem sum_nonneg (s : Stack N low high h A F) :
    0 ≤ ∑ k ∈ Finset.range (N - 1), (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, A k u / 2 :=
      Finset.sum_nonneg s.term_nonneg

/-- The volume of the solid between the polygons: a point is in it where the cross-section at its height encloses it. -/
theorem volume_slabs (s : Stack N low high h A F) :
    vol {x : R3 | ∃ k, k + 1 < N ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      x 2 = (1 - u) * h k + u * h (k + 1) ∧ (x 0, x 1) ∈ F k u} =
      ENNReal.ofReal (∑ k ∈ Finset.range (N - 1), (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, A k u / 2) := by
  let G := fun k => slab (h k) (h (k + 1)) (F k)
  have flat : ∀ c : ℝ, vol {x : R3 | x 2 = c} = 0 := fun c => Measure.pi_hyperplane (fun _ : Fin 3 => (vol : Measure ℝ)) 2 c
  have e : {x : R3 | ∃ k, k + 1 < N ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      x 2 = (1 - u) * h k + u * h (k + 1) ∧ (x 0, x 1) ∈ F k u}
      =ᵐ[vol] ⋃ k ∈ Finset.range (N - 1), G k := by
    have z : vol (⋃ k ∈ Finset.range N, {x : R3 | x 2 = h k}) = 0 :=
      (measure_biUnion_null_iff (Finset.range N).countable_toSet).2 fun k _ => flat _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x hx
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, u, hu, hz, m⟩
      refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), u,
        ⟨lt_of_le_of_ne hu.1 fun e => hx ?_, lt_of_le_of_ne hu.2 fun e => hx ?_⟩, hz, m⟩
      · exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), by change x 2 = _; rw [hz, ← e]; ring⟩
      · exact mem_iUnion₂.2 ⟨k + 1, Finset.mem_range.2 (by omega), by change x 2 = _; rw [hz, e]; ring⟩
    · intro m
      obtain ⟨k, hk, u, hu, hz, m⟩ := mem_iUnion₂.1 m
      have := Finset.mem_range.1 hk
      exact ⟨k, by omega, u, ⟨hu.1.le, hu.2.le⟩, hz, m⟩
  have in_ : ∀ {k : ℕ} {x : R3}, k + 1 < N → x ∈ G k → h k < x 2 ∧ x 2 < h (k + 1) := by
    rintro k x hk ⟨u, hu, hz, -⟩
    have := s.rise k hk
    rw [hz]
    constructor <;> nlinarith [hu.1, hu.2]
  rw [measure_congr e, measure_biUnion_finset ?_ fun k hk => (s.volume_one (by have := Finset.mem_range.1 hk; omega)).1,
    ENNReal.ofReal_sum_of_nonneg s.term_nonneg]
  · exact Finset.sum_congr rfl fun k hk => (s.volume_one (by have := Finset.mem_range.1 hk; omega)).2
  · intro i hi j hj ij
    have hi : i + 1 < N := by have := Finset.mem_range.1 hi; omega
    have hj : j + 1 < N := by have := Finset.mem_range.1 hj; omega
    refine Set.disjoint_left.2 fun x mi mj => ?_
    have a := in_ hi mi; have b := in_ hj mj
    rcases lt_or_gt_of_ne ij with l | l
    · linarith [s.mono (show i + 1 ≤ j from l) (by omega)]
    · linarith [s.mono (show j + 1 ≤ i from l) (by omega)]

end Stack

end LeanKernel.Loft
