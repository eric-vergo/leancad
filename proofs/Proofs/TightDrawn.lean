import Proofs.TightCells
import Proofs.TightOver

/-!
# Cells in which the surfaces are graphs

Where a surface is the graph of a function along an axis of a cell, the kernel follows it by a polynomial in the other two variables.
The volume of the part of the cell in a recipe is then a sum over the choices of graphs of volumes below all graphs of a choice.
This file proves the bounds that come from this.

## Main definitions

* `LeanKernel.Tight.under_`: the points of space below the graph of a polynomial.
* `LeanKernel.Tight.Follows`: a graph tells the sides of a set, but in a set of small volume.

## Main statements

* `LeanKernel.Tight.column`: the volume of a part of the cell from the lengths of its columns.
* `LeanKernel.Tight.graph_spec`: a graph that the kernel finds follows its surface.
* `LeanKernel.Tight.below_spec`: the volume of the part of the cell below several graphs.
* `LeanKernel.Tight.drawn_spec`: the volume of the part of the cell in a recipe.

## Tags

volume, implicit function, inclusion–exclusion, Fubini's theorem
-/

namespace LeanKernel
namespace Tight

open Finset MeasureTheory

/-! ### Columns -/

/-- The first of the other two axes. -/
def fst (a : ℕ) : Fin 3 := if a = 0 then 1 else 0

/-- The second of the other two axes. -/
def snd (a : ℕ) : Fin 3 := if a = 0 then 2 else if a = 1 then 2 else 1

/-- A point by its place along an axis and its place across it. -/
def split (a : ℕ) (t : R3) : ℝ × ℝ × ℝ := (t (axis a), t (fst a), t (snd a))

theorem split_measurable (a : ℕ) : Measurable (split a) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

/-- The places across an axis. -/
def face : Set (ℝ × ℝ) := Set.Ioc (-1) 1 ×ˢ Set.Ioc (-1) 1

theorem split_cell (a : ℕ) (t : R3) : t ∈ cell ↔ (split a t).1 ∈ Set.Ioc (-1 : ℝ) 1 ∧ (split a t).2 ∈ face := by
  rw [mem_cell, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [split, face, axis, fst, snd, Set.mem_prod, Set.mem_Ioc]
  by_cases h : a = 0
  · simp only [h, ite_true]; exact Iff.rfl
  · by_cases h' : a = 1
    · simp only [h', ite_true]; norm_num
      constructor <;> (intro k; tauto)
    · simp only [h, h', ite_false]
      exact ⟨fun k => ⟨k.2.2, k.1, k.2.1⟩, fun k => ⟨k.2.1, k.2.2, k.1⟩⟩

theorem split_preserving (a : ℕ) : MeasurePreserving (split a) (volume : Measure R3) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (axis a))
  have e : split a = (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (axis a)) := by
    funext t
    have k : (axis a).succAbove 0 = fst a ∧ (axis a).succAbove 1 = snd a := by
      unfold axis fst snd; split_ifs <;> decide
    change (t (axis a), t (fst a), t (snd a)) = (t (axis a), t ((axis a).succAbove 0), t ((axis a).succAbove 1))
    rw [k.1, k.2]
  rw [e]; exact h

/-- The volume of a part of the cell is the integral of the lengths of its columns. -/
theorem column (a : ℕ) {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (split a ⁻¹' S ∩ cell) = ∫⁻ y in face, volume {x : ℝ | x ∈ Set.Ioc (-1 : ℝ) 1 ∧ (x, y) ∈ S} := by
  have hf : MeasurableSet face := measurableSet_Ioc.prod measurableSet_Ioc
  have hT : MeasurableSet (S ∩ Set.Ioc (-1 : ℝ) 1 ×ˢ face) := hS.inter (measurableSet_Ioc.prod hf)
  have e : split a ⁻¹' S ∩ cell = split a ⁻¹' (S ∩ Set.Ioc (-1 : ℝ) 1 ×ˢ face) := by
    ext t; exact and_congr_right fun _ => split_cell a t
  rw [e, (split_preserving a).measure_preimage hT.nullMeasurableSet]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply_symm hT, ← lintegral_indicator hf]
  refine lintegral_congr fun y => ?_
  by_cases h : y ∈ face
  · rw [Set.indicator_of_mem h]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, h, and_true]
    exact and_comm
  · rw [Set.indicator_of_notMem h]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext x; simp [h]

theorem face_volume : volume face = 4 := by
  change (volume.prod volume) (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1) = 4
  rw [Measure.prod_prod, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

theorem square_face {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    IntegrableOn (Function.uncurry f) face ∧ ∫ y in face, Function.uncurry f y = square f := by
  have h : IntegrableOn (Function.uncurry f) face (volume.prod volume) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine ⟨h, (setIntegral_prod _ h).trans ?_⟩
  unfold square
  simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num), Function.uncurry]

/-- Part of the cell between two graphs that are near each other. -/
theorem band_volume (a : ℕ) {A B : ℝ × ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) {δ : ℝ} (d0 : 0 ≤ δ) (h : ∀ y ∈ face, B y - A y ≤ δ) :
    volume.real (split a ⁻¹' {x | A x.2 ≤ x.1 ∧ x.1 ≤ B x.2} ∩ cell) ≤ 4 * δ := by
  have m : MeasurableSet {x : ℝ × ℝ × ℝ | A x.2 ≤ x.1 ∧ x.1 ≤ B x.2} :=
    (measurableSet_le (hA.comp continuous_snd).measurable measurable_fst).inter (measurableSet_le measurable_fst (hB.comp continuous_snd).measurable)
  have hf : MeasurableSet face := measurableSet_Ioc.prod measurableSet_Ioc
  have e : volume (split a ⁻¹' {x | A x.2 ≤ x.1 ∧ x.1 ≤ B x.2} ∩ cell) ≤ ENNReal.ofReal (4 * δ) := by
    rw [column a m]
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal δ) hf fun y hy => ?_).trans ?_
    · have k : {x : ℝ | x ∈ Set.Ioc (-1 : ℝ) 1 ∧ (x, y) ∈ {x : ℝ × ℝ × ℝ | A x.2 ≤ x.1 ∧ x.1 ≤ B x.2}} ⊆ Set.Icc (A y) (B y) := fun x hx => hx.2
      refine (measure_mono k).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (h y hy)
    · rw [setLIntegral_const, face_volume, mul_comm 4 δ, ENNReal.ofReal_mul d0]; norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) e

/-! ### Below several graphs -/

/-- The points of space below the graph of `q` along the axis `a`. -/
def under_ (a : ℕ) (q : Two) : Set R3 := split a ⁻¹' {x | (unit : ℤ) * x.1 ≤ q.val (order + 1) (order + 1) x.2.1 x.2.2}

theorem under_measurable (a : ℕ) (q : Two) : MeasurableSet (under_ a q) := by
  refine split_measurable a (measurableSet_le (measurable_const.mul measurable_fst) ?_)
  exact ((q.val_continuous (order + 1) (order + 1)).comp continuous_snd).measurable

/-- The points of space below all graphs of a list. -/
def unders (a : ℕ) (l : List Two) : Set R3 := {t | ∀ q ∈ l, t ∈ under_ a q}

theorem low_two (l : List ℝ) {c : ℝ} (hc : 0 < c) :
    volume {x : ℝ | x ∈ Set.Ioc (-1 : ℝ) 1 ∧ ∀ q ∈ l, c * x ≤ q} = ENNReal.ofReal ((low (c :: l) - low (-c :: l)) / c) ∧ 0 ≤ low (c :: l) - low (-c :: l) := by
  have a := foldr_min_le c l; have b := foldr_min_le (-c) l
  have glb : ∀ (l : List ℝ) (x z : ℝ), z ≤ l.foldr min x ↔ z ≤ x ∧ ∀ q ∈ l, z ≤ q := by
    intro l x z
    induction l with
    | nil => simp
    | cons y l ih => simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto
  have e : {x : ℝ | x ∈ Set.Ioc (-1 : ℝ) 1 ∧ ∀ q ∈ l, c * x ≤ q} = Set.Ioc (-1) (l.foldr min c / c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, le_div_iff₀ hc, mul_comm x c, glb, and_assoc]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [e, Real.volume_Ioc]
  simp only [low]
  have le : l.foldr min (-c) ≤ l.foldr min c := (glb l c _).2 ⟨b.1.trans (by linarith), b.2⟩
  refine ⟨?_, by linarith⟩
  rcases foldr_min_mem (-c) l with h | h
  · rw [h]; congr 1; field_simp
  · have s : l.foldr min c = l.foldr min (-c) := le_antisymm (a.2 _ h) le
    rw [s, sub_self, zero_div, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    have : l.foldr min (-c) / c ≤ -1 := by rw [div_le_iff₀ hc]; linarith [b.1]
    linarith

theorem below_spec (a : ℕ) {l : List Two} (off : ∀ q ∈ l, q.off = 0) :
    ((below l).1.1 : ℝ) ≤ (unit : ℤ) * volume.real (unders a l ∩ cell) ∧ (unit : ℤ) * volume.real (unders a l ∩ cell) ≤ (below l).1.2 := by
  have U := unit_pos
  have K : ∀ c : ℤ, ∀ u v, (Two.const (order + 1) (order + 1) c).val (order + 1) (order + 1) u v = c := fun c u v => Two.val_const (by simp) (by simp) c u v
  have L : ∀ c : ℤ, _ := fun c => least_spec (d := order) (by decide) (by decide) (l := .const (order + 1) (order + 1) c :: l) (by
    simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨le_rfl, fun q hq => (off q hq).ge⟩)
  have C : ∀ c : ℤ, _ := fun c => low_continuous (order + 1) (.const (order + 1) (order + 1) c :: l)
  simp only [List.map_cons, K] at L C
  have hi := L unit; have lo := L (-unit)
  have chi := C unit; have clo := C (-unit)
  have neg := square_add chi (g := fun u v => -1 * low ((((-unit : ℤ) : ℤ) : ℝ) :: l.map fun p => p.val (order + 1) (order + 1) u v)) (continuous_const.mul clo)
  rw [square_smul] at neg
  have cd := chi.sub clo
  have e : unders a l ∩ cell = split a ⁻¹' {x | ∀ q ∈ l, (unit : ℤ) * x.1 ≤ q.val (order + 1) (order + 1) x.2.1 x.2.2} ∩ cell := rfl
  have m : MeasurableSet {x : ℝ × ℝ × ℝ | ∀ q ∈ l, (unit : ℤ) * x.1 ≤ q.val (order + 1) (order + 1) x.2.1 x.2.2} := by
    have : {x : ℝ × ℝ × ℝ | ∀ q ∈ l, (unit : ℤ) * x.1 ≤ q.val (order + 1) (order + 1) x.2.1 x.2.2} =
        ⋂ q ∈ {q | q ∈ l}, {x | (unit : ℤ) * x.1 ≤ q.val (order + 1) (order + 1) x.2.1 x.2.2} := by ext x; simp
    rw [this]
    refine MeasurableSet.biInter (List.finite_toSet l).countable fun q _ => ?_
    exact measurableSet_le (measurable_const.mul measurable_fst) ((q.val_continuous (order + 1) (order + 1)).comp continuous_snd).measurable
  have two := fun y : ℝ × ℝ => low_two (l.map fun p => p.val (order + 1) (order + 1) y.1 y.2) U
  simp only [List.forall_mem_map] at two
  set F : ℝ → ℝ → ℝ := fun u v => low (((unit : ℤ) : ℝ) :: l.map fun p => p.val (order + 1) (order + 1) u v) - low (-((unit : ℤ) : ℝ) :: l.map fun p => p.val (order + 1) (order + 1) u v) with hF
  have cF : Continuous (Function.uncurry F) := by
    have := cd; push_cast at this; exact this
  have v : volume.real (unders a l ∩ cell) = square F / (unit : ℤ) := by
    have s := square_face (f := fun u v => F u v / (unit : ℤ)) (cF.div_const _)
    have n0 : ∀ y : ℝ × ℝ, 0 ≤ F y.1 y.2 / (unit : ℤ) := fun y => div_nonneg (two y).2 U.le
    have w : volume (unders a l ∩ cell) = ENNReal.ofReal (square fun u v => F u v / (unit : ℤ)) := by
      rw [e, column a m, ← s.2, ofReal_integral_eq_lintegral_ofReal s.1 (Filter.Eventually.of_forall n0)]
      exact lintegral_congr fun y => (two y).1
    rw [Measure.real, w, ENNReal.toReal_ofReal]
    · have := square_smul (((unit : ℤ) : ℝ)⁻¹) F
      simp only [div_eq_inv_mul]; exact this
    · rw [← s.2]; exact integral_nonneg n0
  rw [v, mul_div_cancel₀ _ U.ne']
  have q : square F = square (fun u v => low (((unit : ℤ) : ℝ) :: l.map fun p => p.val (order + 1) (order + 1) u v)) -
      square (fun u v => low (((-unit : ℤ) : ℝ) :: l.map fun p => p.val (order + 1) (order + 1) u v)) := by
    rw [hF, sub_eq_add_neg, ← neg_one_mul (square _), ← neg]; congr 1; funext u v; push_cast; ring
  unfold below
  dsimp only
  rw [q, Int.cast_sub, Int.cast_sub]
  constructor <;> linarith [hi.1, hi.2, lo.1, lo.2]

/-! ### The surfaces -/

/-- The factor of the `k`th power of the coordinate along an axis, in multiples of `2⁻ᶠ`. -/
noncomputable def layer (p : Poly) (a k : ℕ) (u v : ℝ) : ℝ :=
  if k ≤ p.n then (∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1),
    ((if a = 0 then p.at_ k i j else if a = 1 then p.at_ i k j else p.at_ i j k : ℤ) : ℝ) / 2 ^ (bits - fine) * (u ^ i * v ^ j)) else 0

theorem layer_continuous (p : Poly) (a k : ℕ) : Continuous (Function.uncurry (layer p a k)) := by
  unfold layer Function.uncurry; split_ifs <;> fun_prop

/-- A polynomial by its layers along an axis. -/
theorem val_layers (p : Poly) (a : ℕ) (t : R3) :
    Cube.val p.n (Poly.coeff p.toCube) (V3.at_ t) =
      2 ^ (bits - fine) * ∑ k ∈ Finset.range (p.n + 1), layer p a k (t (fst a)) (t (snd a)) * t (axis a) ^ k := by
  have e : ∀ k ∈ Finset.range (p.n + 1), 2 ^ (bits - fine) * (layer p a k (t (fst a)) (t (snd a)) * t (axis a) ^ k) =
      ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1),
        ((if a = 0 then p.at_ k i j else if a = 1 then p.at_ i k j else p.at_ i j k : ℤ) : ℝ) * (t (fst a) ^ i * t (snd a) ^ j) * t (axis a) ^ k := fun k hk => by
    rw [layer, ite_eq_left (by simpa [Nat.lt_succ_iff] using hk), sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (2 : ℝ) ^ (bits - fine) ≠ 0 := by positivity
    field_simp
  rw [mul_sum, sum_congr rfl e]
  change weigh p.n _ (t 0 ^ ·) (t 1 ^ ·) (t 2 ^ ·) = _
  rw [weigh_flat]
  unfold Poly.coeff axis fst snd
  by_cases h : a = 0
  · simp only [h, ite_true]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  by_cases h' : a = 1
  · simp only [h', ite_true, one_ne_zero, ite_false]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  · simp only [h, h', ite_false]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem near_along {n : ℕ} (p : Poly) (a k : ℕ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : (p.along n a k).Near n n u v (layer p a k u v) := by
  unfold Two.Near Poly.along layer
  dsimp only
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℤ, ∀ i j, (if a = 0 then p.at_ k i j else if a = 1 then p.at_ i k j else p.at_ i j k) = c i j := ⟨_, fun _ _ => rfl⟩
  simp only [hc]
  rw [Two.val_build, Two.poly, Two.places, Finset.sum_filter, Finset.sum_product]
  by_cases hk : k ≤ p.n
  swap
  · simp only [hk, ite_false, decide_false, Bool.and_false]; simp
  simp only [hk, ite_true, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  -- Both sums over a range that holds all places.
  have wide : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i + j < n then ((if i ≤ p.n ∧ j ≤ p.n then c i j >>> (bits - fine) else 0 : ℤ) : ℝ) * (u ^ i * v ^ j) else 0) =
      ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), if i + j < n then ((c i j >>> (bits - fine) : ℤ) : ℝ) * (u ^ i * v ^ j) else 0 := by
    have g : ∀ m, n ≤ m → p.n + 1 ≤ m → ∀ s : ℕ → ℕ → ℝ, (∀ i j, (¬ i + j < n ∨ ¬ (i ≤ p.n ∧ j ≤ p.n)) → s i j = 0) →
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, s i j = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, s i j) ∧
        (∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), s i j = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, s i j) := by
      intro m h1 h2 s z
      constructor <;> rw [← Finset.sum_product', ← Finset.sum_product']
      · refine sum_subset (Finset.product_subset_product (Finset.range_mono h1) (Finset.range_mono h1)) fun x _ hx => z _ _ (.inl fun l => hx ?_)
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · refine sum_subset (Finset.product_subset_product (Finset.range_mono h2) (Finset.range_mono h2)) fun x _ hx => z _ _ (.inr fun l => hx ?_)
        simp only [Finset.mem_product, Finset.mem_range]; omega
    have q := g (max n (p.n + 1)) (le_max_left _ _) (le_max_right _ _)
      (fun i j => if i + j < n then ((if i ≤ p.n ∧ j ≤ p.n then c i j >>> (bits - fine) else 0 : ℤ) : ℝ) * (u ^ i * v ^ j) else 0) (fun i j h => by
        rcases h with h | h <;> simp [h])
    rw [q.1, ← q.2]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    rw [ite_eq_left (show i ≤ p.n ∧ j ≤ p.n by omega)]
  rw [wide, plus_eq, zero_add, ← sum_sub_distrib]
  simp only [plus_eq, zero_add]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have pw := Two.power_le hu hv i j
  have p2 : (0 : ℝ) < 2 ^ (bits - fine) := by positivity
  by_cases h0 : c i j = 0
  · simp [h0]
  rw [ite_eq_right h0]
  by_cases h1 : i + j < n
  · rw [ite_eq_left h1, ite_eq_left h1, ← sub_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) pw).trans ?_
    rw [Int.shiftRight_eq_div_pow]
    have a1 : (2 ^ (bits - fine) : ℤ) * (c i j / 2 ^ (bits - fine)) ≤ c i j := Int.mul_ediv_self_le (by positivity)
    have a2 : c i j < (2 ^ (bits - fine) : ℤ) * (c i j / 2 ^ (bits - fine)) + 2 ^ (bits - fine) := Int.lt_mul_ediv_self_add (by positivity)
    have a1 : (2 : ℝ) ^ (bits - fine) * ((c i j / 2 ^ (bits - fine) : ℤ) : ℝ) ≤ c i j := by exact_mod_cast a1
    have a2 : (c i j : ℝ) < 2 ^ (bits - fine) * ((c i j / 2 ^ (bits - fine) : ℤ) : ℝ) + 2 ^ (bits - fine) := by exact_mod_cast a2
    push_cast
    rw [abs_le, neg_le_sub_iff_le_add, div_le_iff₀ p2, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ p2]
    constructor <;> nlinarith
  · rw [ite_eq_right h1, ite_eq_right h1, zero_sub, abs_neg, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) pw).trans ?_
    rw [abs_div, abs_of_pos p2, ← cast_size]; exact over2_spec _ _

/-- The sum of `1 + x + … + xᵏ⁻¹`, and of these sums with weights, are bounded as said. -/
theorem powers_spec {norm : ℕ → ℤ} (n0 : ∀ k, 0 ≤ norm k) {reach : ℤ} (r0 : 0 ≤ reach) : ∀ m,
    (unit : ℤ) * ∑ i ∈ Finset.range (m + 1), ((reach : ℝ) / (unit : ℤ)) ^ i ≤ (powers norm reach m).1 ∧
      ∑ k ∈ Finset.range m, (norm (k + 2) : ℝ) * ∑ i ∈ Finset.range (k + 2), ((reach : ℝ) / (unit : ℤ)) ^ i ≤ (powers norm reach m).2
  | 0 => by simp [powers]
  | m + 1 => by
    have U := unit_pos
    have ih := powers_spec n0 r0 m
    have R : (0 : ℝ) ≤ (reach : ℝ) / (unit : ℤ) := div_nonneg (by exact_mod_cast r0) U.le
    rw [powers]
    dsimp only
    have a := le_over (x := (powers norm reach m).1 * reach) unit_pos'
    have e1 : (((powers norm reach m).1 * reach : ℤ) : ℝ) / (unit : ℤ) = (powers norm reach m).1 * ((reach : ℝ) / (unit : ℤ)) := by push_cast; ring
    rw [e1] at a
    have first : (unit : ℤ) * ∑ i ∈ Finset.range (m + 1 + 1), ((reach : ℝ) / (unit : ℤ)) ^ i ≤ ((unit + «over» ((powers norm reach m).1 * reach) unit : ℤ) : ℝ) := by
      rw [sum_range_succ', pow_zero, mul_add, mul_one]
      simp only [pow_succ]
      rw [← sum_mul, ← mul_assoc, Int.cast_add]
      linarith [mul_le_mul_of_nonneg_right ih.1 R]
    refine ⟨first, ?_⟩
    have b := le_over (x := norm (m + 2) * (unit + «over» ((powers norm reach m).1 * reach) unit)) unit_pos'
    have e2 : ((norm (m + 2) * (unit + «over» ((powers norm reach m).1 * reach) unit) : ℤ) : ℝ) / (unit : ℤ) =
        norm (m + 2) * (((unit + «over» ((powers norm reach m).1 * reach) unit : ℤ) : ℝ) / (unit : ℤ)) := by rw [Int.cast_mul]; ring
    rw [e2] at b
    have c := (le_div_iff₀' U).2 first
    have n1 : (0 : ℝ) ≤ norm (m + 2) := by exact_mod_cast n0 _
    have d := mul_le_mul_of_nonneg_left c n1
    rw [sum_range_succ, Int.cast_add]
    linarith [ih.2]

/-- How a sum of powers changes between two places. -/
theorem layers_sub (c : ℕ → ℝ) (n : ℕ) (w q : ℝ) :
    ∑ k ∈ Finset.range (n + 1), c k * w ^ k - ∑ k ∈ Finset.range (n + 1), c k * q ^ k =
      (∑ k ∈ Finset.range (n + 1), c k * ∑ i ∈ Finset.range k, w ^ i * q ^ (k - 1 - i)) * (w - q) := by
  rw [← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun k _ => by rw [mul_assoc, (Commute.all w q).geom_sum₂_mul]; ring

/-- The side of a graph on which a point is, as the side of its surface. -/
noncomputable def side (a : ℕ) (g : Graph) (t : R3) : Bool := open Classical in if t ∈ under_ a g.q then !g.above else g.above

/-- The graph `g` tells which points of the cell are in `S`, but in a set of small volume. -/
def Follows (a : ℕ) (g : Graph) (S : Set R3) : Prop := g.q.off = 0 ∧ ∃ B : Set R3, MeasurableSet B ∧
  (unit : ℤ) * volume.real (B ∩ cell) ≤ 4 * g.off ∧ ∀ t ∈ cell, t ∉ B → (t ∈ S ↔ side a g t = true)

set_option maxHeartbeats 1000000 in
/-- A graph that the kernel finds follows its surface. -/
theorem graph_spec {p : Poly} {a : ℕ} {g : Graph} (h : graph order p a = some g) {S : Set R3} (hp : p.Cuts S) : Follows a g S := by
  have U := unit_pos
  unfold graph at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨r, -, h⟩ := h
  split_ifs at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨off, up, f, slope⟩, h, rfl⟩ := h
  have qo : (Guess.toTwo order r).off = 0 := rfl
  generalize Guess.toTwo order r = q at h qo
  refine ⟨qo, ?_⟩
  dsimp only
  unfold graphed at h
  have rq := fun (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) => Two.range_spec (n := order + 1) (w := order + 1) (by simp) (by simp) hu hv (Two.near_val qo.ge u v)
  generalize Two.range (order + 1) (order + 1) q = lh at h rq
  obtain ⟨low, high⟩ := lh
  dsimp only at h rq
  set reach := max (size low) (size high) with hreach
  have nn : ∀ k, 0 ≤ (p.along (order + 1) a k).norm (order + 1) (order + 1) := fun k => by
    have := (abs_nonneg _).trans (Two.norm_spec (u := 0) (v := 0) (by simp) (by simp) (near_along (n := order + 1) p a k (by simp) (by simp)))
    exact_mod_cast this
  have r0 : 0 ≤ reach := (by rw [Two.size_eq]; exact abs_nonneg _ : 0 ≤ size low).trans (le_max_left _ _)
  have pw := (powers_spec nn r0 (p.n - 1)).2
  generalize (powers (fun k => (p.along (order + 1) a k).norm (order + 1) (order + 1)) reach (p.n - 1)).2 = tail at h pw
  have hmid : (p.along (order + 1) a 1).at_ (order + 1) 0 0 = (p.along (order + 1) a 1).at_ (order + 1) 0 0 := rfl
  generalize hm : (p.along (order + 1) a 1).at_ (order + 1) 0 0 = mid at h
  clear hmid
  split_ifs at h with s0
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  -- The function along the axis.
  let C := fun k (y : ℝ × ℝ) => layer p a k y.1 y.2
  let P := fun (y : ℝ × ℝ) (w : ℝ) => ∑ k ∈ Finset.range (p.n + 1), C k y * w ^ k
  let Q := fun y : ℝ × ℝ => q.val (order + 1) (order + 1) y.1 y.2 / (unit : ℤ)
  have cC : ∀ k, Continuous (C k) := fun k => layer_continuous p a k
  have cQ : Continuous Q := (q.val_continuous _ _).div_const _
  have cP : Continuous fun y => P y (Q y) := continuous_finsetSum _ fun k _ => (cC k).mul (cQ.pow k)
  have hy : ∀ y ∈ face, |y.1| ≤ 1 ∧ |y.2| ≤ 1 := fun y h => ⟨abs_le.2 ⟨h.1.1.le, h.1.2⟩, abs_le.2 ⟨h.2.1.le, h.2.2⟩⟩
  have small : ∀ y ∈ face, |P y (Q y)| ≤ (Two.horner (order + 1) (order + 1) q (p.along (order + 1) a) (p.n + 1) (.const (order + 1) (order + 1) 0)).norm (order + 1) (order + 1) := fun y h => by
    obtain ⟨hu, hv⟩ := hy y h
    have := Two.norm_spec hu hv (Two.near_horner (n := order + 1) (w := order + 1) (by decide) (.inr le_rfl) hu hv (Two.near_val qo.ge y.1 y.2) (p.n + 1)
      (Two.near_const (by simp) (by simp) 0 y.1 y.2) fun k _ => near_along p a k hu hv)
    rwa [Int.cast_zero, zero_mul, zero_add] at this
  generalize (Two.horner (order + 1) (order + 1) q (p.along (order + 1) a) (p.n + 1) (.const (order + 1) (order + 1) 0)).norm (order + 1) (order + 1) = rest at small ⊢
  generalize hl : (p.along (order + 1) a 1).norm (order + 1) (order + 1) - size mid + tail = less at s0 ⊢
  have s0 : 0 < size mid - less := not_le.1 s0
  have m0 : (0 : ℝ) < ((size mid - less : ℤ) : ℝ) := by exact_mod_cast s0
  -- The slope.
  have steep : ∀ y ∈ face, ∀ w : ℝ, |w| ≤ 1 → ∃ s : ℝ, |s - mid| ≤ less ∧ P y w - P y (Q y) = s * (w - Q y) := fun y h w hw => by
    obtain ⟨hu, hv⟩ := hy y h
    refine ⟨_, ?_, layers_sub (C · y) p.n w (Q y)⟩
    have hQ : |Q y| ≤ (reach : ℝ) / (unit : ℤ) := by
      have b := rq y.1 y.2 hu hv
      rw [abs_div, abs_of_pos U]
      refine div_le_div_of_nonneg_right ?_ U.le
      have a1 := cast_size low; have a2 := cast_size high
      have a3 : (size low : ℝ) ≤ reach := by exact_mod_cast le_max_left _ _
      have a4 : (size high : ℝ) ≤ reach := by exact_mod_cast le_max_right _ _
      exact abs_le.2 ⟨by linarith [neg_abs_le (low : ℝ)], by linarith [le_abs_self (high : ℝ)]⟩
    have R0 := (abs_nonneg _).trans hQ
    -- The first layer is near its middle.
    have one_ : |C 1 y - mid| ≤ (p.along (order + 1) a 1).norm (order + 1) (order + 1) - size mid := by
      have e := abs_le.1 (near_along (n := order + 1) p a 1 hu hv)
      have m : ((0, 0) : ℕ × ℕ) ∈ Two.places (order + 1) (order + 1) := Two.mem_places.2 ⟨by simp, by simp⟩
      have b : |(p.along (order + 1) a 1).val (order + 1) (order + 1) y.1 y.2 - mid| ≤ (p.along (order + 1) a 1).norm (order + 1) (order + 1) - (p.along (order + 1) a 1).off - size mid := by
        rw [Two.norm, Int.cast_add, Two.cast_total, Two.val, Two.poly, ← add_sum_erase _ _ m, ← add_sum_erase (Two.places (order + 1) (order + 1)) (fun k => ((size _ : ℤ) : ℝ)) m, hm]
        simp only [pow_zero, mul_one]
        rw [add_sub_cancel_left, show ∀ a b c : ℝ, a + (b + c) - a - b = c from fun a b c => by ring]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul, cast_size]
        exact mul_le_of_le_one_right (abs_nonneg _) (Two.power_le hu hv _ _)
      have b := abs_le.1 b
      exact abs_le.2 ⟨by simp only [C]; linarith, by simp only [C]; linarith⟩
    have less' : (less : ℝ) = (p.along (order + 1) a 1).norm (order + 1) (order + 1) - size mid + tail := by rw [← hl]; push_cast; ring
    rcases Nat.eq_zero_or_pos p.n with z | pos
    · have c0 : C 1 y = 0 := by simp [C, layer, z]
      have t0 : (0 : ℝ) ≤ tail := by rw [z] at pw; simpa using pw
      rw [z]; simp only [zero_add, sum_range_one, range_zero, sum_empty, mul_zero]
      rw [c0] at one_; linarith
    · obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [hm'] at pw ⊢
      rw [show m.succ - 1 = m from rfl] at pw
      rw [sum_range_succ', sum_range_succ', range_zero, sum_empty, mul_zero, add_zero]
      simp only [zero_add, sum_range_one, pow_zero, Nat.sub_self, mul_one]
      have t : |∑ k ∈ Finset.range m, C (k + 1 + 1) y * ∑ i ∈ Finset.range (k + 1 + 1), w ^ i * Q y ^ (k + 1 + 1 - 1 - i)| ≤ tail := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ?_).trans pw)
        rw [abs_mul]
        refine mul_le_mul (Two.norm_spec hu hv (near_along p a (k + 2) hu hv)) ?_ (abs_nonneg _) (by exact_mod_cast nn _)
        rw [← sum_range_reflect (fun i => ((reach : ℝ) / (unit : ℤ)) ^ i)]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_pow (Q y)]
        have a1 := pow_le_pow_left₀ (abs_nonneg _) hQ (k + 1 + 1 - 1 - i)
        have a2 := Poly.pow_le hw i
        exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) a2).trans a1
      have t := abs_le.1 t; have o := abs_le.1 one_
      rw [less']
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have ms := cast_size mid
  -- The set where the graph can be wrong.
  set M : ℝ := ((size mid - less : ℤ) : ℝ) with hM
  have Me : M = |(mid : ℝ)| - less := by rw [hM]; push_cast; rw [ms]
  set e : ℝ := ((over2 p.off (bits - fine) : ℤ) : ℝ) with he
  have offs : (p.off : ℝ) / 2 ^ (bits - fine) ≤ e := over2_spec _ _
  have p2 : (0 : ℝ) < 2 ^ (bits - fine) := by positivity
  let σ : ℝ := if mid < 0 then -1 else 1
  have σσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  have σm : σ * mid = |(mid : ℝ)| := by
    simp only [σ]; split_ifs with n
    · rw [abs_of_neg (by exact_mod_cast n)]; ring
    · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 n)]; ring
  let z := fun y : ℝ × ℝ => σ * P y (Q y)
  have cz : Continuous z := continuous_const.mul cP
  have zs : ∀ y ∈ face, |z y| ≤ rest := fun y h => by
    simp only [z]; rw [abs_mul, show |σ| = 1 by simp only [σ]; split_ifs <;> simp, one_mul]; exact small y h
  have in0 : ((0, 0) : ℝ × ℝ) ∈ face := by simp [face]
  have rest0 : (0 : ℝ) ≤ rest := (abs_nonneg _).trans (zs _ in0)
  have rise : ∀ y ∈ face, ∀ w : ℝ, |w| ≤ 1 → ∃ s : ℝ, M ≤ s ∧ σ * P y w = z y + s * (w - Q y) := fun y h w hw => by
    obtain ⟨s, hs, k⟩ := steep y h w hw
    refine ⟨σ * s, ?_, by simp only [z]; rw [mul_assoc, ← k]; ring⟩
    have : |σ * (s - mid)| ≤ less := by rw [abs_mul, show |σ| = 1 by simp only [σ]; split_ifs <;> simp, one_mul]; exact hs
    have := (abs_le.1 this).1
    rw [mul_sub, σm] at this; linarith
  by_cases e0 : 0 ≤ p.off
  swap
  · -- An error below zero is of no polynomial.
    exfalso
    obtain ⟨r, hr, -⟩ := hp (fun _ => 0) (mem_cell.2 fun _ => by norm_num)
    have : (0 : ℝ) ≤ p.off := (abs_nonneg _).trans hr
    exact e0 (by exact_mod_cast this)
  have e0 : 0 ≤ e := le_trans (div_nonneg (by exact_mod_cast e0) p2.le) offs
  have cA : Continuous fun y => Q y - max 0 (z y + e) / M := cQ.sub ((continuous_const.max (cz.add continuous_const)).div_const M)
  have cB : Continuous fun y => Q y + max 0 (e - z y) / M := cQ.add ((continuous_const.max (continuous_const.sub cz)).div_const M)
  refine ⟨split a ⁻¹' {x | Q x.2 - max 0 (z x.2 + e) / M ≤ x.1 ∧ x.1 ≤ Q x.2 + max 0 (e - z x.2) / M}, ?_, ?_, ?_⟩
  · have := (measurableSet_le (cA.comp continuous_snd).measurable (measurable_fst (α := ℝ) (β := ℝ × ℝ))).inter
      (measurableSet_le measurable_fst (cB.comp continuous_snd).measurable)
    exact split_measurable a this
  · have w := band_volume a cA cB (δ := (rest + 2 * e) / M) (div_nonneg (by linarith) m0.le) fun y h => by
        have := abs_le.1 (zs y h)
        have k : max 0 (z y + e) + max 0 (e - z y) ≤ rest + 2 * e := by
          rcases max_cases 0 (z y + e) with a | a <;> rcases max_cases 0 (e - z y) with b | b <;> linarith
        have k := div_le_div_of_nonneg_right k m0.le
        rw [add_div] at k
        change Q y + max 0 (e - z y) / M - (Q y - max 0 (z y + e) / M) ≤ _
        linarith
    refine (mul_le_mul_of_nonneg_left w U.le).trans ?_
    have o := le_over (x := (rest + 2 * over2 p.off (bits - fine)) * unit) s0
    have oe : (((rest + 2 * over2 p.off (bits - fine)) * unit : ℤ) : ℝ) / ((size mid - less : ℤ) : ℝ) = (unit : ℤ) * ((rest + 2 * e) / M) := by
      rw [← hM, Int.cast_mul, Int.cast_add, Int.cast_mul, ← he, Int.cast_ofNat]; ring
    rw [oe] at o
    linarith
  · intro t ht out
    obtain ⟨r, near, inside, outside⟩ := hp t ht
    have hc := (split_cell a t).1 ht
    have hw : |t (axis a)| ≤ 1 := abs_le.2 ⟨hc.1.1.le, hc.1.2⟩
    unfold Poly.Near at near
    rw [val_layers p a t] at near
    obtain ⟨s, hs, k⟩ := rise (t (fst a), t (snd a)) hc.2 _ hw
    change ¬ (Q (t (fst a), t (snd a)) - max 0 (z (t (fst a), t (snd a)) + e) / M ≤ t (axis a) ∧ t (axis a) ≤ Q (t (fst a), t (snd a)) + max 0 (e - z (t (fst a), t (snd a))) / M) at out
    have near : |P (t (fst a), t (snd a)) (t (axis a)) - r / 2 ^ (bits - fine)| ≤ e := by
      refine le_trans ?_ offs
      rw [show P (t (fst a), t (snd a)) (t (axis a)) - r / 2 ^ (bits - fine) =
        (2 ^ (bits - fine) * P (t (fst a), t (snd a)) (t (axis a)) - r) / 2 ^ (bits - fine) by field_simp, abs_div, abs_of_pos p2]
      exact div_le_div_of_nonneg_right near p2.le
    have mem : t ∈ under_ a q ↔ t (axis a) ≤ Q (t (fst a), t (snd a)) := by
      change (unit : ℤ) * t (axis a) ≤ _ ↔ _ ≤ _ / _
      rw [le_div_iff₀ U, mul_comm]; rfl
    generalize t (axis a) = w at *
    generalize (t (fst a), t (snd a)) = y at *
    have near := abs_le.1 near
    have sign : (w ≤ Q y → σ * r < 0) ∧ (¬ w ≤ Q y → 0 < σ * r) := by
      have sr : σ * (P y w - r / 2 ^ (bits - fine)) ≤ e ∧ -e ≤ σ * (P y w - r / 2 ^ (bits - fine)) := by
        simp only [σ]; split_ifs <;> constructor <;> linarith
      have red : σ * r = σ * (r / 2 ^ (bits - fine)) * 2 ^ (bits - fine) := by field_simp
      constructor
      · intro h
        have : w < Q y - max 0 (z y + e) / M := by
          by_contra n
          exact out ⟨not_lt.1 n, h.trans (le_add_of_nonneg_right (div_nonneg (le_max_left _ _) m0.le))⟩
        have g : max 0 (z y + e) < M * (Q y - w) := by rw [mul_comm, ← div_lt_iff₀ m0]; linarith
        have b : M * (Q y - w) ≤ s * (Q y - w) := mul_le_mul_of_nonneg_right hs (sub_nonneg.2 h)
        rw [red]
        refine mul_neg_of_neg_of_pos ?_ p2
        rw [mul_sub] at sr
        linarith [le_max_right 0 (z y + e)]
      · intro h
        have h := not_le.1 h
        have : Q y + max 0 (e - z y) / M < w := by
          by_contra n
          exact out ⟨(sub_le_self _ (div_nonneg (le_max_left _ _) m0.le)).trans h.le, not_lt.1 n⟩
        have g : max 0 (e - z y) < M * (w - Q y) := by rw [mul_comm, ← div_lt_iff₀ m0]; linarith
        have b : M * (w - Q y) ≤ s * (w - Q y) := mul_le_mul_of_nonneg_right hs (sub_nonneg.2 h.le)
        rw [red]
        refine mul_pos ?_ p2
        rw [mul_sub] at sr
        linarith [le_max_right 0 (e - z y)]
    unfold side
    dsimp only
    by_cases h : w ≤ Q y
    · rw [ite_eq_left (mem.2 h)]
      have q := sign.1 h
      by_cases n : mid < 0
      · simp only [σ, n, ite_true] at q
        simp only [n, decide_true, Bool.not_true, Bool.false_eq_true, iff_false]
        exact outside (by linarith)
      · simp only [σ, n, ite_false] at q
        simp only [n, decide_false, Bool.not_false, iff_true]
        exact inside (by linarith)
    · rw [ite_eq_right (fun k => h (mem.1 k))]
      have q := sign.2 h
      by_cases n : mid < 0
      · simp only [σ, n, ite_true] at q
        simp only [n, decide_true, iff_true]
        exact inside (by linarith)
      · simp only [σ, n, ite_false] at q
        simp only [n, decide_false, Bool.false_eq_true, iff_false]
        exact outside (by linarith)

/-! ### Recipes -/

/-- The sides that a list of graphs gives to the surfaces of a list, and `inside` to the others. -/
noncomputable def sides_ (a : ℕ) (t : R3) : List ℕ → List Graph → (ℕ → Bool) → ℕ → Bool
  | i :: ids, g :: gs, inside => sides_ a t ids gs fun k => if k = i then side a g t else inside k
  | _, _, inside => inside

theorem weights_length (tree : Tree) : ∀ (ids : List ℕ) (gs : List Graph) (inside : ℕ → Bool), ids.length = gs.length →
    (weights tree ids gs inside).length = (choices gs).length
  | [], [], _, _ => by simp [weights, choices]
  | i :: ids, g :: gs, inside, h => by
    have h : ids.length = gs.length := by simpa using h
    simp [weights, choices, weights_length tree ids gs _ h]

/-- The sum of the volumes below the choices of graphs, with weights. -/
noncomputable def mixture (a : ℕ) (B : Set R3) (l : List (ℤ × List Two)) : ℝ := (l.map fun x => (x.1 : ℝ) * volume.real (unders a x.2 ∩ B ∩ cell)).sum

theorem mixture_append (a : ℕ) (B : Set R3) (l m : List (ℤ × List Two)) : mixture a B (l ++ m) = mixture a B l + mixture a B m := by
  simp [mixture]

theorem mixture_sub (a : ℕ) (B : Set R3) (q : Two) (x y : List ℤ) (l : List (List Two)) (h : x.length = l.length) (k : y.length = l.length) :
    mixture a B ((List.zipWith (· - ·) x y).zip (l.map (q :: ·))) = mixture a (under_ a q ∩ B) (x.zip l) - mixture a (under_ a q ∩ B) (y.zip l) := by
  induction l generalizing x y with
  | nil => simp [mixture]
  | cons l ls ih =>
    cases x with
    | nil => simp at h
    | cons x xs =>
    cases y with
    | nil => simp at k
    | cons y ys =>
    have ih := ih xs ys (by simpa using h) (by simpa using k)
    have e : unders a (q :: l) ∩ B ∩ cell = unders a l ∩ (under_ a q ∩ B) ∩ cell := by
      ext t; simp only [unders, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]; tauto
    simp only [mixture, List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, e]; push_cast; ring

theorem mixture_spec (a : ℕ) (tree : Tree) : ∀ (ids : List ℕ) (gs : List Graph) (inside : ℕ → Bool) (B : Set R3), ids.length = gs.length → MeasurableSet B →
    volume.real ({t | tree.eval (sides_ a t ids gs inside) = true} ∩ B ∩ cell) = mixture a B ((weights tree ids gs inside).zip (choices gs))
  | [], [], inside, B, _, _ => by
    simp only [sides_, weights, choices, mixture, unders]
    cases tree.eval inside <;> simp
  | i :: ids, g :: gs, inside, B, h, hB => by
    have h : ids.length = gs.length := by simpa using h
    have D := under_measurable a g.q
    have ih := fun f B hB => mixture_spec a tree ids gs f B h hB
    have out := ih (fun k => if k = i then g.above else inside k)
    have in_ := ih (fun k => if k = i then !g.above else inside k)
    have wl := fun f => weights_length tree ids gs f h
    rw [weights, choices]
    rw [List.zip_append (wl _), mixture_append, mixture_sub a B g.q _ _ _ (wl _) (wl _), ← out B hB, ← out _ (D.inter hB), ← in_ _ (D.inter hB)]
    have fin : ∀ S : Set R3, volume (S ∩ cell) ≠ ⊤ := cell_finite
    have cut : ∀ S : Set R3, volume.real (S ∩ cell) = volume.real (S ∩ under_ a g.q ∩ cell) + volume.real ((S ∩ cell) \ under_ a g.q) := fun S => by
      rw [← measureReal_inter_add_sdiff (μ := volume) (s := S ∩ cell) D (fin S), Set.inter_right_comm]
    rw [cut, cut ({t | tree.eval (sides_ a t ids gs fun k => if k = i then g.above else inside k) = true} ∩ B)]
    have e1 : {t | tree.eval (sides_ a t (i :: ids) (g :: gs) inside) = true} ∩ B ∩ under_ a g.q ∩ cell =
        {t | tree.eval (sides_ a t ids gs fun k => if k = i then !g.above else inside k) = true} ∩ (under_ a g.q ∩ B) ∩ cell := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sides_]
      constructor
      · rintro ⟨⟨⟨x, y⟩, z⟩, w⟩
        simp only [side, z, ite_true] at x
        exact ⟨⟨x, z, y⟩, w⟩
      · rintro ⟨⟨x, z, y⟩, w⟩
        refine ⟨⟨⟨?_, y⟩, z⟩, w⟩
        simp only [side, z, ite_true]; exact x
    have e2 : ({t | tree.eval (sides_ a t (i :: ids) (g :: gs) inside) = true} ∩ B ∩ cell) \ under_ a g.q =
        ({t | tree.eval (sides_ a t ids gs fun k => if k = i then g.above else inside k) = true} ∩ B ∩ cell) \ under_ a g.q := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, sides_]
      refine and_congr_left fun z => and_congr_left fun _ => and_congr_left fun _ => ?_
      simp only [side, z, ite_false]
    have e3 : {t | tree.eval (sides_ a t ids gs fun k => if k = i then g.above else inside k) = true} ∩ B ∩ under_ a g.q ∩ cell =
        {t | tree.eval (sides_ a t ids gs fun k => if k = i then g.above else inside k) = true} ∩ (under_ a g.q ∩ B) ∩ cell := by
      rw [Set.inter_assoc _ B, Set.inter_comm B]
    rw [e1, e2, e3]; ring

/-- The sides from the graphs are those of the surfaces, but in a set of small volume. -/
theorem sides_spec {a : ℕ} {G : R3 → ℕ → Bool} : ∀ {ids : List ℕ} {gs : List Graph}, List.Forall₂ (fun i g => Follows a g {t | G t i = true}) ids gs →
    ∃ B : Set R3, MeasurableSet B ∧ (unit : ℤ) * volume.real (B ∩ cell) ≤ 4 * ((gs.map Graph.off).sum : ℤ) ∧
      ∀ t ∈ cell, t ∉ B → ∀ inside k, (k ∈ ids ∨ inside k = G t k) → sides_ a t ids gs inside k = G t k
  | [], [], .nil => ⟨∅, MeasurableSet.empty, by simp, fun t _ _ inside k h => by simpa [sides_] using h⟩
  | i :: ids, g :: gs, .cons h hs => by
    obtain ⟨-, B, m, v, k⟩ := h
    obtain ⟨B', m', v', k'⟩ := sides_spec hs
    refine ⟨B ∪ B', m.union m', ?_, fun t ht n inside j hj => ?_⟩
    · have := measureReal_union_le (μ := volume) (B ∩ cell) (B' ∩ cell)
      rw [← Set.union_inter_distrib_right] at this
      have := mul_le_mul_of_nonneg_left this unit_pos.le
      rw [List.map_cons, List.sum_cons]; push_cast at v' ⊢; linarith
    · rw [Set.mem_union, not_or] at n
      have q := k t ht n.1
      have q : side a g t = G t i := by
        cases e : G t i <;> cases e' : side a g t <;> simp_all
      rw [sides_]
      refine k' t ht n.2 _ _ ?_
      by_cases e : j = i
      · right; simp only [e, ite_true]; exact q
      · rcases hj with hj | hj
        · exact .inl ((List.mem_cons.1 hj).resolve_left e)
        · right; simp only [e, ite_false]; exact hj

theorem choices_off {gs : List Graph} (h : ∀ g ∈ gs, g.q.off = 0) : ∀ l ∈ choices gs, ∀ q ∈ l, q.off = 0 := by
  induction gs with
  | nil => simp [choices]
  | cons g gs ih =>
    have ih := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [choices, List.mem_append, List.mem_map]
    rintro l (hl | ⟨m, hm, rfl⟩) q hq
    · exact ih l hl q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h g (by simp)
      · exact ih m hm q hq

theorem under_spec {tree : Tree} {ids : List ℕ} {gs : List Graph} {a : ℕ} {G : R3 → ℕ → Bool}
    (h : List.Forall₂ (fun i g => Follows a g {t | G t i = true}) ids gs) (names : ∀ i, tree.Names i → i ∈ ids) : Part (region tree G) (under tree ids gs).1 := by
  have U := unit_pos
  have offs : ∀ g ∈ gs, g.q.off = 0 := by
    clear names
    induction h with
    | nil => simp
    | cons h _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h.1, ih⟩
  have M := mixture_spec a tree ids gs (fun _ => false) Set.univ h.length_eq MeasurableSet.univ
  obtain ⟨B, mB, vB, k⟩ := sides_spec h
  simp only [mixture, Set.inter_univ] at M
  unfold under
  dsimp only
  have fold : ∀ (l : List (ℤ × List Two)), (∀ x ∈ l, ∀ q ∈ x.2, q.off = 0) → ∀ (s : (ℤ × ℤ) × Blame) (v : ℝ), (s.1.1 : ℝ) ≤ v → v ≤ s.1.2 →
      let r := l.foldl (fun (((lo, hi), (eu, ev)) : (ℤ × ℤ) × Blame) (n, l) =>
        if n = 0 then ((lo, hi), (eu, ev)) else
          let ((x, y), (u, v)) := below l
          let m := Float.ofInt (size n)
          ((if n > 0 then (lo + n * x, hi + n * y) else (lo + n * y, hi + n * x)), (eu + m * u, ev + m * v))) s
      (r.1.1 : ℝ) ≤ v + (unit : ℤ) * (l.map fun x => (x.1 : ℝ) * volume.real (unders a x.2 ∩ cell)).sum ∧
        v + (unit : ℤ) * (l.map fun x => (x.1 : ℝ) * volume.real (unders a x.2 ∩ cell)).sum ≤ r.1.2 := by
    intro l
    induction l with
    | nil => intro _ s v h1 h2; simpa using ⟨h1, h2⟩
    | cons x l ih =>
      intro o s v h1 h2
      obtain ⟨n, q⟩ := x
      obtain ⟨⟨lo, hi⟩, eu, ev⟩ := s
      have b := below_spec a (o (n, q) (by simp))
      have ih := ih fun x hx => o x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have re : ∀ T : ℝ, v + (unit : ℤ) * ((n : ℝ) * volume.real (unders a q ∩ cell) + T) = (v + n * ((unit : ℤ) * volume.real (unders a q ∩ cell))) + (unit : ℤ) * T := fun T => by ring
      rw [re]
      dsimp only at h1 h2 b
      generalize (unit : ℤ) * volume.real (unders a q ∩ cell) = V at b ⊢
      refine ih _ _ ?_ ?_
      · split_ifs with n0 n1
        · simp [n0]; exact h1
        · have : (0 : ℝ) ≤ n := by exact_mod_cast n1.le
          have := mul_le_mul_of_nonneg_left b.1 this
          push_cast; linarith
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 n1
          have := mul_le_mul_of_nonpos_left b.2 this
          push_cast; linarith
      · split_ifs with n0 n1
        · simp [n0]; exact h2
        · have : (0 : ℝ) ≤ n := by exact_mod_cast n1.le
          have := mul_le_mul_of_nonneg_left b.2 this
          push_cast; linarith
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 n1
          have := mul_le_mul_of_nonpos_left b.1 this
          push_cast; linarith
  have F := fold ((weights tree ids gs fun _ => false).zip (choices gs)) (fun x hx => choices_off offs _ (List.of_mem_zip hx).2) ((0, 0), (0, 0)) 0 (by simp) (by simp)
  rw [← M, zero_add] at F
  dsimp only at F
  generalize List.foldl _ (((0, 0), (0, 0)) : (ℤ × ℤ) × Blame) ((weights tree ids gs fun _ => false).zip (choices gs)) = res at F ⊢
  obtain ⟨⟨lo, hi⟩, eu, ev⟩ := res
  dsimp only at F ⊢
  -- The region and its approximation.
  set A : Set R3 := {t | tree.eval (sides_ a t ids gs fun _ => false) = true}
  have same : ∀ t ∈ cell, t ∉ B → (t ∈ region tree G ↔ t ∈ A) := fun t ht n => by
    change tree.eval (G t) = true ↔ tree.eval _ = true
    rw [Tree.eval_congr fun i hi => k t ht n (fun _ => false) i (.inl (names i hi))]
  have un : ∀ {S T : Set R3}, (∀ t ∈ cell, t ∉ B → t ∈ S → t ∈ T) → volume.real (S ∩ cell) ≤ volume.real (T ∩ cell) + volume.real (B ∩ cell) := fun {S T} h => by
    refine (inter_le (S := S) (T := T ∪ B) fun t ht => ?_).trans ?_
    · by_cases n : t ∈ B
      · exact .inr n
      · exact .inl (h t ht.2 n ht.1)
    · rw [Set.union_inter_distrib_right]; exact measureReal_union_le _ _
  have d1 := mul_le_mul_of_nonneg_left (un fun t ht n => (same t ht n).1) U.le
  have d2 := mul_le_mul_of_nonneg_left (un fun t ht n => (same t ht n).2) U.le
  have W := part_whole (region tree G)
  have oe : ((one : ℤ) : ℝ) = (unit : ℤ) * 2 ^ (bits - fine) := by
    have : one = unit * 2 ^ (bits - fine) := by decide
    rw [this]; push_cast; ring
  have p2 : (0 : ℝ) < 2 ^ (bits - fine) := by positivity
  unfold Part at W ⊢
  rw [oe] at W ⊢
  have V0 : 0 ≤ (unit : ℤ) * volume.real (region tree G ∩ cell) := mul_nonneg U.le measureReal_nonneg
  have V8 : (unit : ℤ) * volume.real (region tree G ∩ cell) ≤ 8 * (unit : ℤ) := by
    have : (unit : ℤ) * volume.real (region tree G ∩ cell) * 2 ^ (bits - fine) ≤ 8 * (unit : ℤ) * 2 ^ (bits - fine) := by
      have := W.2; push_cast at this; rw [oe] at this; linarith
    exact le_of_mul_le_mul_right this p2
  rw [mul_right_comm, Int.shiftLeft_eq, Int.shiftLeft_eq]
  push_cast at vB ⊢
  constructor
  · refine mul_le_mul_of_nonneg_right (max_le V0 ?_) p2.le; linarith [F.1]
  · refine mul_le_mul_of_nonneg_right (le_min V8 ?_) p2.le; linarith [F.2]

/-- The bounds of a cell in which the surfaces are graphs. -/
theorem drawn_spec {tree : Tree} {ids : List ℕ} {l : List Poly} {a : ℕ} {q : (ℤ × ℤ) × ℕ} {G : R3 → ℕ → Bool} (h : drawn tree ids l a = some q)
    (hl : List.Forall₂ (fun i p => p.Cuts {x | G x i = true}) ids l) (names : ∀ i, tree.Names i → i ∈ ids) :
    Part (region tree G) q.1 := by
  unfold drawn at h
  by_cases n : l.length ≤ many
  swap
  · rw [ite_eq_right n] at h; cases h
  rw [ite_eq_left n] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨gs, e, rfl⟩ := h
  refine under_spec (a := a) ?_ names
  clear names n
  induction hl generalizing gs with
  | nil =>
    obtain rfl : gs = [] := by simpa using e.symm
    exact .nil
  | @cons i p ids l hp _ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨g, hg, gs, hgs, rfl⟩ := e
    exact .cons (graph_spec hg hp) (ih gs hgs)

end Tight
end LeanKernel
