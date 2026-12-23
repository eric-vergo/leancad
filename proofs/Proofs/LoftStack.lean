import Proofs.LoftForms
import Proofs.PolygonArea
import Proofs.TightDrawn

/-!
# Solids whose cross-sections are polygons that change evenly

In this file we find the volume of the solid between polygons with the same number of corners, one above the other, whose corners
are joined by straight lines. The polygons at all heights are taken to be simple, but for a point at either end.

## Main definitions

* `LeanKernel.Loft.Stack`: the polygons, and what is asked of them.
* `LeanKernel.Loft.slab`: the solid between two of them.

## Main statements

* `LeanKernel.Loft.Stack.pos`: all cross-sections are gone round the same way.
* `LeanKernel.Loft.Stack.volume_slabs`: the volume.

## Tags

simple polygon, volume, Fubini
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Loft

open Planar

local notation "vol" => MeasureTheory.volume

/-! ### Simple polygons from places -/

theorem simple_of_same {n : ℕ} {v : ℕ → ℝ × ℝ} (n0 : 0 < n) (closed : v n = v 0)
    (same : ∀ i < n, ∀ j < n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (1 - x) • v i + x • v (i + 1) = (1 - y) • v j + y • v (j + 1) → Same n i x j y) : SimplePolygon v n := by
  have third : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have thirds : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have ne : ∀ i < n, v i ≠ v (i + 1) := fun i hi e => by
    have := same i hi i hi _ third _ thirds (by rw [← e, ← add_smul, ← add_smul]; norm_num)
    rcases this with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h
  have two : 2 < n := by
    by_contra h
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact ne 0 (by omega) closed.symm
    · have := same 0 (by omega) 1 (by omega) _ third _ thirds (by rw [closed]; module)
      rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h
  refine ⟨two, closed, ne, fun i j ij hj z z1 z2 => ?_⟩
  rw [segment_eq_image] at z1 z2
  obtain ⟨x, hx, rfl⟩ := z1
  obtain ⟨y, hy, e⟩ := z2
  rcases same i (ij.trans hj) j hj x hx y hy e.symm with ⟨h, -⟩ | ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩
  · omega
  · rcases Nat.lt_or_ge (i + 1) n with k | k
    · rw [Nat.mod_eq_of_lt k] at h
      exact .inl ⟨h, by rw [h]; simp⟩
    · rw [show i + 1 = n by omega, Nat.mod_self] at h
      omega
  · rcases Nat.lt_or_ge (j + 1) n with k | k
    · rw [Nat.mod_eq_of_lt k] at h
      omega
    · have k : j + 1 = n := by omega
      rw [k, Nat.mod_self] at h
      exact .inr ⟨h, k, by rw [h]; simp⟩

/-! ### Measurable families of polygons -/

theorem isClosed_segments {a b : ℝ → ℝ × ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsClosed {q : ℝ × (ℝ × ℝ) | q.2 ∈ segment ℝ (a q.1) (b q.1)} := by
  have c : IsClosed {q : Icc (0 : ℝ) 1 × (ℝ × (ℝ × ℝ)) | (1 - (q.1 : ℝ)) • a q.2.1 + (q.1 : ℝ) • b q.2.1 = q.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have := isClosedMap_snd_of_compactSpace _ c
  convert this using 1
  ext q
  simp only [segment_eq_image, mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, e⟩
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, e⟩

theorem measurable_turns {v : ℝ → ℕ → ℝ × ℝ} (hv : ∀ j, Continuous fun u => v u j) (n : ℕ) :
    Measurable fun q : ℝ × (ℝ × ℝ) => turnsOf (v q.1) n q.2 := by
  unfold turnsOf
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have ha := hv j; have hb := hv (j + 1)
  have up : ∀ {a : ℝ → ℝ × ℝ}, Continuous a → Measurable fun q : ℝ × (ℝ × ℝ) => above q.2 (a q.1) := fun {a} ha =>
    Measurable.ite (measurableSet_lt (by fun_prop) (Continuous.measurable (by fun_prop))) measurable_const measurable_const
  unfold crossing
  refine Measurable.ite (measurableSet_lt measurable_const (Continuous.measurable ?_)) ((up hb).sub (up ha)) measurable_const
  unfold cross2
  fun_prop

theorem measurableSet_filled {v : ℝ → ℕ → ℝ × ℝ} (hv : ∀ j, Continuous fun u => v u j) {n : ℕ}
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, SimplePolygon (v u) n) :
    MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (polygon (v q.1) n)} := by
  have e : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ filled (polygon (v q.1) n)} =
      Prod.fst ⁻¹' Ioo (0 : ℝ) 1 ∩ ((⋃ j ∈ Finset.range n, {q : ℝ × (ℝ × ℝ) | q.2 ∈ segment ℝ (v q.1 j) (v q.1 (j + 1))}) ∪
        {q | turnsOf (v q.1) n q.2 = 0}ᶜ) := by
    ext ⟨u, p⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union, mem_iUnion, mem_compl_iff]
    refine and_congr_right fun hu => ?_
    have m : p ∈ polygon (v u) n ↔ ∃ j, ∃ _ : j ∈ Finset.range n, p ∈ segment ℝ (v u j) (v u (j + 1)) := by simp [polygon]
    rw [← m]
    by_cases k : p ∈ polygon (v u) n
    · simp [filled, k]
    · have := (h u hu).mem_inside_iff k
      simp only [filled, mem_union, k, false_or]
      exact this
  rw [e]
  refine (measurable_fst measurableSet_Ioo).inter (MeasurableSet.union ?_ ?_)
  · exact Finset.measurableSet_biUnion _ fun j _ => (isClosed_segments (hv j) (hv (j + 1))).measurableSet
  · exact (measurable_turns hv n (measurableSet_singleton 0)).compl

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

/-! ### The polygons -/

/-- The corners of the cross-section at the share `u` of the way from the polygon `P k` to the next. -/
noncomputable def corner (P : ℕ → ℕ → ℝ × ℝ) (k : ℕ) (u : ℝ) (j : ℕ) : ℝ × ℝ := (1 - u) • P k j + u • P (k + 1) j

/-- The shares of the layer `k` of `N - 1` at which the cross-section is no point, where the lowest polygon is one if `low`
holds, and the highest if `high` does. -/
def Open (N : ℕ) (low high : Prop) (k : ℕ) (u : ℝ) : Prop :=
  u ∈ Icc (0 : ℝ) 1 ∧ (low → k = 0 → 0 < u) ∧ (high → k + 2 = N → u < 1)

theorem open_of_mem {N : ℕ} {low high : Prop} {k : ℕ} {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : Open N low high k u :=
  ⟨⟨h.1.le, h.2.le⟩, fun _ _ => h.1, fun _ _ => h.2⟩

/-- Polygons `P 0`, …, `P (N - 1)` of `n` corners at the heights `h`, with simple cross-sections, the first of them
counterclockwise. -/
structure Stack (N n : ℕ) (low high : Prop) (h : ℕ → ℝ) (P : ℕ → ℕ → ℝ × ℝ) : Prop where
  closed : ∀ k < N, P k n = P k 0
  rise : ∀ k, k + 1 < N → h k < h (k + 1)
  both : low → high → N ≠ 2
  simple : ∀ k, k + 1 < N → ∀ u, Open N low high k u → SimplePolygon (corner P k u) n
  first : ∃ r, (low ∧ r = 1 ∨ ¬ low ∧ r = 0) ∧ 0 < twiceArea (P r) n

namespace Stack

variable {N n : ℕ} {low high : Prop} {h : ℕ → ℝ} {P : ℕ → ℕ → ℝ × ℝ}

theorem continuous_corner (k j : ℕ) : Continuous fun u => corner P k u j := by unfold corner; fun_prop

theorem continuous_area (k : ℕ) : Continuous fun u => twiceArea (corner P k u) n := by
  unfold twiceArea area2
  refine continuous_finsetSum _ fun j _ => ?_
  have := continuous_corner (P := P) k j; have := continuous_corner (P := P) k (j + 1)
  fun_prop

theorem corner_zero (k : ℕ) : corner P k 0 = P k := by ext j <;> simp [corner]
theorem corner_one (k : ℕ) : corner P k 1 = P (k + 1) := by ext j <;> simp [corner]

/-- All cross-sections are gone round counterclockwise, as one of the first two polygons is: the area does not pass zero. -/
theorem pos (s : Stack N n low high h P) : ∀ k, k + 1 < N → ∀ u, Open N low high k u → 0 < twiceArea (corner P k u) n := by
  have keep : ∀ k, k + 1 < N → ∀ u₀, Open N low high k u₀ → 0 < twiceArea (corner P k u₀) n → ∀ u, Open N low high k u →
      0 < twiceArea (corner P k u) n := by
    intro k hk u₀ o₀ p₀ u o
    by_contra q
    obtain ⟨w, hw, e⟩ := intermediate_value_uIcc (a := u) (b := u₀) (continuous_area (P := P) (n := n) k).continuousOn
      (mem_uIcc.2 (.inl ⟨not_lt.1 q, p₀.le⟩))
    have ow : Open N low high k w := by
      rcases mem_uIcc.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨o.1.1.trans h1, h2.trans o₀.1.2⟩, fun a b => (o.2.1 a b).trans_le h1, fun a b => h2.trans_lt (o₀.2.2 a b)⟩
      · exact ⟨⟨o₀.1.1.trans h1, h2.trans o.1.2⟩, fun a b => (o₀.2.1 a b).trans_le h1, fun a b => h2.trans_lt (o.2.2 a b)⟩
    exact (s.simple k hk w ow).volume_inside.2 e
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨r, ⟨l, rfl⟩ | ⟨l, rfl⟩, p⟩ := s.first
    · exact keep 0 hk 1 ⟨by simp, fun _ _ => one_pos, fun a b => absurd b.symm (s.both l a)⟩ (by rw [corner_one]; exact p)
    · exact keep 0 hk 0 ⟨by simp, fun a _ => absurd a l, fun _ _ => one_pos⟩ (by rw [corner_zero]; exact p)
  | succ k ih =>
    intro hk
    have := ih (by omega) 1 ⟨by simp, fun _ _ => one_pos, fun _ b => by omega⟩
    rw [corner_one] at this
    exact keep (k + 1) hk 0 ⟨by simp, fun _ b => by omega, fun _ _ => one_pos⟩ (by rw [corner_zero]; exact this)

theorem volume_filled {v : ℕ → ℝ × ℝ} (s : SimplePolygon v n) (p : 0 < twiceArea v n) :
    vol (filled (polygon v n)) = ENNReal.ofReal (twiceArea v n / 2) := by
  have : filled (polygon v n) = polygon v n ∪ inside (polygon v n) := rfl
  have e : vol (polygon v n ∪ inside (polygon v n)) = vol (inside (polygon v n)) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [volume_polygon, zero_add])) (measure_mono subset_union_right)
  rw [this, e, s.volume_inside.1, abs_of_pos p]

theorem volume_one (s : Stack N n low high h P) {k : ℕ} (hk : k + 1 < N) :
    MeasurableSet (slab (h k) (h (k + 1)) fun u => filled (polygon (corner P k u) n)) ∧
      vol (slab (h k) (h (k + 1)) fun u => filled (polygon (corner P k u) n)) =
        ENNReal.ofReal ((h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, twiceArea (corner P k u) n / 2) :=
  volume_slab (s.rise k hk) (measurableSet_filled (continuous_corner k) fun u hu => s.simple k hk u (open_of_mem hu))
    ((continuous_area k).div_const 2)
      (fun u hu => volume_filled (s.simple k hk u (open_of_mem hu)) (s.pos k hk u (open_of_mem hu)))
    fun u hu => by have := s.pos k hk u (open_of_mem hu); positivity

theorem mono (s : Stack N n low high h P) {i j : ℕ} (ij : i ≤ j) (hj : j < N) : h i ≤ h j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (s.rise j hj).le

theorem term_nonneg (s : Stack N n low high h P) :
    ∀ k ∈ Finset.range (N - 1), 0 ≤ (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, twiceArea (corner P k u) n / 2 := by
  intro k hk
  have hk : k + 1 < N := by have := Finset.mem_range.1 hk; omega
  refine mul_nonneg (sub_nonneg.2 (s.rise k hk).le) (intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_)
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  have z : vol ({0, 1} : Set ℝ) = 0 := (toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with u hu m
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu
  have := s.pos k hk u (open_of_mem ⟨lt_of_le_of_ne m.1 (Ne.symm hu.1), lt_of_le_of_ne m.2 hu.2⟩)
  change 0 ≤ twiceArea (corner P k u) n / 2
  positivity

theorem sum_nonneg (s : Stack N n low high h P) :
    0 ≤ ∑ k ∈ Finset.range (N - 1), (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, twiceArea (corner P k u) n / 2 :=
      Finset.sum_nonneg s.term_nonneg

/-- The volume of the solid between the polygons: a point is in it where the cross-section at its height encloses it. -/
theorem volume_slabs (s : Stack N n low high h P) :
    vol {x : R3 | ∃ k, k + 1 < N ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      x 2 = (1 - u) * h k + u * h (k + 1) ∧ (x 0, x 1) ∈ filled (polygon (corner P k u) n)} =
      ENNReal.ofReal (∑ k ∈ Finset.range (N - 1), (h (k + 1) - h k) * ∫ u in (0 : ℝ)..1, twiceArea (corner P k u) n / 2) := by
  let F := fun k => slab (h k) (h (k + 1)) fun u => filled (polygon (corner P k u) n)
  have flat : ∀ c : ℝ, vol {x : R3 | x 2 = c} = 0 := fun c => Measure.pi_hyperplane (fun _ : Fin 3 => (vol : Measure ℝ)) 2 c
  have e : {x : R3 | ∃ k, k + 1 < N ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      x 2 = (1 - u) * h k + u * h (k + 1) ∧ (x 0, x 1) ∈ filled (polygon (corner P k u) n)}
      =ᵐ[vol] ⋃ k ∈ Finset.range (N - 1), F k := by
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
  have in_ : ∀ {k : ℕ} {x : R3}, k + 1 < N → x ∈ F k → h k < x 2 ∧ x 2 < h (k + 1) := by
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
