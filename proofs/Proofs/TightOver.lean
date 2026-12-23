import Proofs.TightLine

/-!
# The positive part of a polynomial in two variables

The kernel bounds the integral of the positive part of a polynomial over a square from a curve near which the polynomial is zero.
This file proves that these bounds are right, whatever the curve is that was guessed.

## Main definitions

* `LeanKernel.Tight.square`: the integral of a function over the square from -1 to 1.

## Main statements

* `LeanKernel.Tight.positive_near`: the positive part of a function is the function on one side of a curve, but near it.
* `LeanKernel.Tight.Two.above_spec`: the integral over the points above a curve.
* `LeanKernel.Tight.Two.positive_spec`: the integral of the positive part.
* `LeanKernel.Tight.least_spec`: the integral of the least of several polynomials.

## Tags

integral, positive part, implicit function, interval arithmetic
-/

namespace LeanKernel
namespace Tight

open Finset MeasureTheory

/-- The integral over the square from -1 to 1. -/
noncomputable def square (f : ℝ → ℝ → ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, f u v

theorem inner_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) : Continuous fun u => ∫ v in (-1 : ℝ)..1, f u v :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf (-1) 1

theorem square_mono {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ u v, |u| ≤ 1 → |v| ≤ 1 → f u v ≤ g u v) : square f ≤ square g :=
  intervalIntegral.integral_mono_on (by norm_num) ((inner_continuous hf).intervalIntegrable _ _) ((inner_continuous hg).intervalIntegrable _ _) fun u hu =>
    intervalIntegral.integral_mono_on (by norm_num) ((hf.comp (by fun_prop : Continuous fun v => (u, v))).intervalIntegrable _ _)
      ((hg.comp (by fun_prop : Continuous fun v => (u, v))).intervalIntegrable _ _) fun v hv => h u v (abs_le.2 hu) (abs_le.2 hv)

theorem square_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    square (fun u v => f u v + g u v) = square f + square g := by
  unfold square
  rw [← intervalIntegral.integral_add ((inner_continuous hf).intervalIntegrable _ _) ((inner_continuous hg).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact intervalIntegral.integral_add ((hf.comp (by fun_prop : Continuous fun v => (u, v))).intervalIntegrable _ _)
    ((hg.comp (by fun_prop : Continuous fun v => (u, v))).intervalIntegrable _ _)

theorem square_const (c : ℝ) : square (fun _ _ => c) = 4 * c := by
  unfold square; simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem square_smul (c : ℝ) (f : ℝ → ℝ → ℝ) : square (fun u v => c * f u v) = c * square f := by
  unfold square; simp only [intervalIntegral.integral_const_mul]

theorem square_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) : square (fun u v => f v u) = square f := by
  have h : IntegrableOn (Function.uncurry fun u v => f v u) (Set.Ioc (-1) 1 ×ˢ Set.Ioc (-1) 1) (volume.prod volume) :=
    ((hf.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  unfold square
  simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  exact integral_integral_swap h

namespace Two

theorem val_continuous (n w : ℕ) (p : Two) : Continuous (Function.uncurry (val n w p)) := by
  unfold val poly Function.uncurry; fun_prop

/-! ### The integral of a polynomial -/

theorem integral_pow_even (i : ℕ) : ∫ u in (-1 : ℝ)..1, u ^ i = if i % 2 = 0 then (2 : ℝ) / (i + 1) else 0 := by
  rw [integral_pow]
  rcases Nat.even_or_odd i with h | h
  · rw [ite_eq_left (Nat.even_iff.1 h), one_pow, h.add_one.neg_one_pow]; ring
  · rw [ite_eq_right (by rw [Nat.odd_iff.1 h]; decide), one_pow, h.add_one.neg_one_pow]; simp

theorem square_val (n w : ℕ) (p : Two) :
    square (val n w p) = ∑ k ∈ places n w, if even k.1 k.2 = true then 4 * (p.at_ w k.1 k.2 : ℝ) / ((k.1 + 1) * (k.2 + 1)) else 0 := by
  unfold square val poly
  have a : ∀ u : ℝ, ∫ v in (-1 : ℝ)..1, ∑ k ∈ places n w, (p.at_ w k.1 k.2 : ℝ) * (u ^ k.1 * v ^ k.2) =
      ∑ k ∈ places n w, (p.at_ w k.1 k.2 : ℝ) * (∫ v in (-1 : ℝ)..1, v ^ k.2) * u ^ k.1 := fun u => by
    rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun v : ℝ => (p.at_ w k.1 k.2 : ℝ) * (u ^ k.1 * v ^ k.2)).intervalIntegrable _ _]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  simp only [a]
  rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun u : ℝ => (p.at_ w k.1 k.2 : ℝ) * (∫ v in (-1 : ℝ)..1, v ^ k.2) * u ^ k.1).intervalIntegrable _ _]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow_even, integral_pow_even]
  unfold even
  by_cases h : k.1 % 2 = 0 <;> by_cases h' : k.2 % 2 = 0 <;> simp [h, h']
  field_simp; ring

theorem integral_spec {n : ℕ} {p : Two} (off : 0 ≤ p.off) : ((integral n p).1 : ℝ) ≤ square (val n n p) ∧ square (val n n p) ≤ (integral n p).2 := by
  have off : (0 : ℝ) ≤ p.off := by exact_mod_cast off
  have term : ∀ k ∈ places n n, ((if even k.1 k.2 = true then 4 * p.at_ n k.1 k.2 / (((k.1 + 1) * (k.2 + 1) : ℕ) : ℤ) else 0 : ℤ) : ℝ) ≤
      (if even k.1 k.2 = true then 4 * (p.at_ n k.1 k.2 : ℝ) / ((k.1 + 1) * (k.2 + 1)) else 0) ∧
      (if even k.1 k.2 = true then 4 * (p.at_ n k.1 k.2 : ℝ) / ((k.1 + 1) * (k.2 + 1)) else 0) ≤
        ((if even k.1 k.2 = true then 4 * p.at_ n k.1 k.2 / (((k.1 + 1) * (k.2 + 1) : ℕ) : ℤ) + 1 else 0 : ℤ) : ℝ) := fun k _ => by
    split_ifs
    · have d0 : (0 : ℤ) < (((k.1 + 1) * (k.2 + 1) : ℕ) : ℤ) := by positivity
      have d1 : (((((k.1 + 1) * (k.2 + 1) : ℕ) : ℤ)) : ℝ) = (k.1 + 1) * (k.2 + 1) := by push_cast; ring
      rw [← d1]
      generalize (((k.1 + 1) * (k.2 + 1) : ℕ) : ℤ) = d at d0
      have d0' : (0 : ℝ) < d := by exact_mod_cast d0
      have a := Int.mul_ediv_self_le (x := 4 * p.at_ n k.1 k.2) d0.ne'
      have b := Int.lt_mul_ediv_self_add (x := 4 * p.at_ n k.1 k.2) d0
      have a : (d : ℝ) * ((4 * p.at_ n k.1 k.2 / d : ℤ) : ℝ) ≤ 4 * p.at_ n k.1 k.2 := by exact_mod_cast a
      have b : 4 * (p.at_ n k.1 k.2 : ℝ) < d * ((4 * p.at_ n k.1 k.2 / d : ℤ) : ℝ) + d := by exact_mod_cast b
      exact ⟨by rw [le_div_iff₀ d0']; linarith, by rw [div_le_iff₀ d0', Int.cast_add]; push_cast at a b ⊢; linarith⟩
    · simp
  have lo := sum_le_sum fun k h => (term k h).1; have hi := sum_le_sum fun k h => (term k h).2
  rw [← square_val] at lo hi
  unfold integral
  dsimp only
  rw [Int.cast_add, Int.cast_add, cast_total, cast_total]
  push_cast at lo hi ⊢
  constructor <;> linarith

/-! ### Slopes -/

/-- The sizes of the coefficients of `vʲ`, without that of the term `v`. -/
def across (n : ℕ) (p : Two) (j : ℕ) : ℤ := ∑ i ∈ Finset.range n, if i + j < n ∧ ¬ (i = 0 ∧ j = 1) then |p.at_ n i j| else 0

theorem across_nonneg (n : ℕ) (p : Two) (j : ℕ) : 0 ≤ across n p j := sum_nonneg fun i _ => by split_ifs <;> simp

theorem bends_spec (n : ℕ) (p : Two) {reach : ℤ} (r0 : 0 ≤ reach) : ∀ (m : ℕ) (s : ℤ), 0 ≤ s →
    (s : ℝ) * ((reach : ℝ) / (unit : ℤ)) ^ m + ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * across n p (j + 1) * ((reach : ℝ) / (unit : ℤ)) ^ j ≤ bends n p reach m s
  | 0, s, _ => by simp [bends]
  | m + 1, s, s0 => by
    have e : plus (fun i => if (i + (m + 1) < n && !(i == 0 && m == 0)) = true then size (p.at_ n i (m + 1)) else 0) n 0 = across n p (m + 1) := by
      rw [plus_eq, zero_add, across]
      refine sum_congr rfl fun i _ => ?_
      rw [size_eq]
      by_cases a : i + (m + 1) < n <;> by_cases b : i = 0 <;> by_cases c : m = 0 <;> simp [a, b, c]
    have R : (0 : ℝ) ≤ (reach : ℝ) / (unit : ℤ) := div_nonneg (by exact_mod_cast r0) unit_pos.le
    have o := le_over (x := s * reach) unit_pos'
    have o0 : 0 ≤ «over» (s * reach) unit := by
      have : (0 : ℝ) ≤ («over» (s * reach) unit : ℤ) := le_trans (div_nonneg (by exact_mod_cast mul_nonneg s0 r0) unit_pos.le) o
      exact_mod_cast this
    have ih := bends_spec n p r0 m («over» (s * reach) unit + ((m + 1 : ℕ) : ℤ) * across n p (m + 1)) (add_nonneg o0 (mul_nonneg (by positivity) (across_nonneg ..)))
    rw [bends, e]
    refine le_trans ?_ ih
    rw [sum_range_succ, pow_succ]
    have := mul_le_mul_of_nonneg_right o (pow_nonneg R m)
    have g : ((s * reach : ℤ) : ℝ) / (unit : ℤ) * ((reach : ℝ) / (unit : ℤ)) ^ m = s * (((reach : ℝ) / (unit : ℤ)) ^ m * ((reach : ℝ) / (unit : ℤ))) := by push_cast; ring
    rw [g] at this
    push_cast at this ⊢; nlinarith

/-- Along `v` the function changes as its term in `v` says, but for the bound of the other slopes. -/
theorem slope_spec {n : ℕ} (hn : 1 < n) (p : Two) {reach : ℤ} (r1 : unit ≤ reach) {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ (reach : ℝ) / (unit : ℤ))
    (hw : |w| ≤ (reach : ℝ) / (unit : ℤ)) : |val n n p u w - val n n p u v - p.at_ n 0 1 * (w - v)| ≤ bends n p reach (n - 1) 0 * |w - v| := by
  have R : (0 : ℝ) ≤ (reach : ℝ) / (unit : ℤ) := (abs_nonneg _).trans hv
  have b := bends_spec n p (unit_pos'.le.trans r1) (n - 1) 0 le_rfl
  rw [Int.cast_zero, zero_mul, zero_add] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (abs_nonneg _))
  generalize (reach : ℝ) / (unit : ℤ) = ρ at hv hw R
  have m : ((0, 1) : ℕ × ℕ) ∈ places n n := mem_places.2 ⟨by simpa using hn, hn⟩
  have e : val n n p u w - val n n p u v - p.at_ n 0 1 * (w - v) =
      ∑ k ∈ places n n, if k = (0, 1) then 0 else (p.at_ n k.1 k.2 : ℝ) * u ^ k.1 * (w ^ k.2 - v ^ k.2) := by
    rw [val, val, poly, poly, ← sum_sub_distrib, ← add_sum_erase _ _ m, ← add_sum_erase (places n n) (fun k => if k = (0, 1) then _ else _) m]
    simp only [pow_zero, pow_one, one_mul, ite_true, zero_add]
    rw [show ∀ a b s : ℝ, a * b - a * v + s - a * (b - v) = s from fun a b s => by ring]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (ne_of_mem_erase hk)]; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ k ∈ places n n, |if k = (0, 1) then 0 else (p.at_ n k.1 k.2 : ℝ) * u ^ k.1 * (w ^ k.2 - v ^ k.2)| ≤
      if k = (0, 1) then 0 else |(p.at_ n k.1 k.2 : ℝ)| * (k.2 * ρ ^ (k.2 - 1) * |w - v|) := fun k _ => by
    split_ifs
    · simp
    · rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Poly.pow_le hu _)) ?_ (abs_nonneg _) (abs_nonneg _)
      refine (abs_pow_sub_pow_le w v k.2).trans ?_
      have : max |w| |v| ^ (k.2 - 1) ≤ ρ ^ (k.2 - 1) := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le hw hv) _
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ |w - v| * k.2 by positivity)
      linarith
  refine (sum_le_sum t).trans (le_of_eq ?_)
  -- The terms are taken by their power of `v`.
  rw [places, Finset.sum_filter, Finset.sum_product_right, show n = n - 1 + 1 by omega, sum_range_succ']
  rw [show n - 1 + 1 = n by omega]
  have z : ∑ i ∈ Finset.range n, (if i + 0 < n then if ((i, 0) : ℕ × ℕ) = (0, 1) then (0 : ℝ) else |(p.at_ n i 0 : ℝ)| * ((0 : ℕ) * ρ ^ (0 - 1) * |w - v|) else 0) = 0 :=
    sum_eq_zero fun i _ => by simp
  dsimp only at z ⊢
  rw [z, add_zero, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [across, Int.cast_sum, mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Prod.mk.injEq, Nat.add_sub_cancel]
  by_cases a : i + (j + 1) < n <;> by_cases b : i = 0 ∧ j + 1 = 1 <;> simp only [a, b, ite_true, ite_false, and_self, not_true, not_false_iff, false_and, and_false] <;>
    push_cast <;> first | ring1 | simp

/-! ### Above a curve -/

/-- The factor of `vʲ`, for polynomials of `u` with room for a degree below `m`. -/
noncomputable def factor (n m : ℕ) (p : Two) (j : ℕ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range m, if i + j < n then (p.at_ n i j : ℝ) * u ^ i else 0

theorem val_factor {n m : ℕ} (h : n ≤ m) (p : Two) (u v : ℝ) : val n n p u v = ∑ j ∈ Finset.range n, factor n m p j u * v ^ j := by
  rw [val, poly, places, Finset.sum_filter, Finset.sum_product_right]
  refine sum_congr rfl fun j _ => ?_
  rw [factor, sum_mul, ← sum_subset (Finset.range_mono h) fun i _ hi => by
    rw [ite_eq_right (by simp only [Finset.mem_range] at hi; omega), zero_mul]]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> ring

theorem factor_continuous (n m : ℕ) (p : Two) (j : ℕ) : Continuous (factor n m p j) := by
  unfold factor
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs <;> fun_prop

/-- The integral of a polynomial along `v` from 0. -/
noncomputable def along (n m : ℕ) (p : Two) (u v : ℝ) : ℝ := ∑ j ∈ Finset.range n, factor n m p j u / (j + 1) * v ^ (j + 1)

theorem along_continuous (n m : ℕ) (p : Two) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun u => along n m p u (f u) := by
  unfold along
  exact continuous_finsetSum _ fun j _ => ((factor_continuous n m p j).div_const _).mul (hf.pow _)

theorem integral_along {n m : ℕ} (h : n ≤ m) (p : Two) (u x y : ℝ) : ∫ v in x..y, val n n p u v = along n m p u y - along n m p u x := by
  simp only [val_factor h]
  rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous fun v : ℝ => factor n m p j u * v ^ j).intervalIntegrable _ _, along, along,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem near_row {n m : ℕ} (p : Two) (j : ℕ) {u : ℝ} : Near m 1 (row n m p j) u 0 (factor n m p j u) := by
  unfold Near row
  rw [val_build, Line.poly_line, factor]
  simp only [Int.cast_zero]
  rw [sub_eq_zero.2, abs_zero]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem near_raised {n m : ℕ} (p : Two) (j : ℕ) {u : ℝ} (hu : |u| ≤ 1) : Near m 1 (raised n m p j) u 0 (factor n m p j u / (j + 1)) := by
  unfold Near raised
  rw [val_build, Line.poly_line, factor, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ i ∈ Finset.range m, |((if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0 : ℤ) : ℝ) * u ^ i - (if i + j < n then (p.at_ n i j : ℝ) * u ^ i else 0) / (j + 1)| ≤
      if i ∈ Finset.range n then 1 else 0 := fun i _ => by
    by_cases a : i + j < n
    · rw [ite_eq_left a, ite_eq_left a, ite_eq_left (Finset.mem_range.2 (by omega)), mul_div_right_comm, ← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Poly.pow_le hu i)).trans (Line.floor_div _ j)
    · rw [ite_eq_right a, ite_eq_right a]; simp; split_ifs <;> simp
  refine (sum_le_sum t).trans ?_
  rw [Finset.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have := card_le_card (Finset.inter_subset_right (s₁ := Finset.range m) (s₂ := Finset.range n))
  rw [card_range] at this
  change _ ≤ ((n : ℤ) : ℝ)
  exact_mod_cast this

/-- A sum of polynomials whose errors are small. -/
theorem near_sum {n m : ℕ} (p : Two) {u : ℝ} (hu : |u| ≤ 1) (e : ℕ → ℤ) {k : ℕ} (e0 : ∀ j, |e j| ≤ k) :
    Near m 1 ⟨build m 1 fun i _ => ∑ j ∈ Finset.range n, e j * (if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0), (k * n * n : ℕ)⟩ u 0
      (∑ j ∈ Finset.range n, e j * (factor n m p j u / (j + 1))) := by
  have a : val m 1 ⟨build m 1 fun i _ => ∑ j ∈ Finset.range n, e j * (if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0), (k * n * n : ℕ)⟩ u 0 =
      ∑ j ∈ Finset.range n, e j * val m 1 (raised n m p j) u 0 := by
    unfold raised
    simp only [val_build, Line.poly_line, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    push_cast [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  unfold Near
  rw [a, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((k * n : ℕ) : ℝ) fun j _ => ?_).trans ?_)
  · rw [← mul_sub, abs_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast e0 j) (by simpa [Near, raised] using near_raised (n := n) (m := m) p j hu) (abs_nonneg _) (by positivity)
  · rw [card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

/-- The nearest number from -1 to 1. -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_continuous : Continuous clip := by unfold clip; fun_prop

/-- Where the curve is to be used: the order of the places at which the integrals begin and end, and what is known between them. -/
theorem pieces {U x y x' y' s t s' t' : ℤ} (hU : 0 < U) (hx : -U ≤ x ∧ x ≤ U ∧ -U ≤ y ∧ y ≤ U) (hx' : -U ≤ x' ∧ x' ≤ U ∧ -U ≤ y' ∧ y' ≤ U)
    (o' : x' = -U ∨ y' = U)
    (h : (if x ≥ y then (U, U) else (x, y)) = (s, t)) (h' : (if x' ≥ y' then (s, t) else if x' ≤ -U && y' ≥ U then (s, s) else
      if y' ≥ U then (s, max s (min t x')) else (min t (max s y'), t)) = (s', t')) :
    (-U ≤ s ∧ s ≤ s' ∧ s' ≤ t' ∧ t' ≤ t ∧ t ≤ U) ∧ ∀ z : ℝ, -(U : ℝ) < z → z < U → z ≠ x → z ≠ y → z ≠ x' → z ≠ y' →
      (z < s ∨ t < z → z < x ∨ y < z) ∧ (s < z → z < t → x < z ∧ z < y) ∧ (s' < z → z < t' → z < x' ∨ y' < z) ∧
        ((s < z ∧ z < s') ∨ (t' < z ∧ z < t) → x' < z ∧ z < y') := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hx'
  constructor
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    split_ifs at h h' <;> simp only [Prod.mk.injEq] at h h' <;> omega
  · intro z z1 z2 n1 n2 n3 n4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    have c : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
    have side : ∀ {a b : ℤ}, a ≥ b → z ≠ b → z < a ∨ b < z := fun {a b} h n => by
      rcases lt_or_gt_of_ne n with l | l
      · exact .inl (l.trans_le (c h))
      · exact .inr l
    split_ifs at h with h1 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · have st : s' = U ∧ t' = U := by
        split_ifs at h' <;> simp only [Prod.mk.injEq] at h' <;> omega
      obtain ⟨rfl, rfl⟩ := st
      exact ⟨fun _ => side h1 n2, fun l => by linarith, fun l => by linarith, fun l => by rcases l with l | l <;> linarith [l.1, l.2]⟩
    · refine ⟨id, fun a b => ⟨a, b⟩, ?_⟩
      split_ifs at h' with h2 h3 h4 <;> simp only [Prod.mk.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h'
      · exact ⟨fun _ _ => side h2 n4, fun l => by rcases l with l | l <;> linarith [l.1, l.2]⟩
      · have e1 := c h3.1; have e2 := c h3.2
        push_cast at e1
        exact ⟨fun a b => by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
      · have e2 := c h4
        push_cast [lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
        refine ⟨fun a b => .inl (b.resolve_left (not_lt.2 a.le)).2, ?_⟩
        rintro (l | l)
        · linarith [l.1, l.2]
        · exact ⟨l.1.2.resolve_left (not_lt.2 l.2.le), by linarith⟩
      · have e : x' = -U := o'.resolve_right (by omega)
        have e : (x' : ℝ) = -U := by rw [e]; push_cast; rfl
        push_cast [lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
        refine ⟨fun a b => .inr (a.resolve_left (not_lt.2 b.le)).2, ?_⟩
        rintro (l | l)
        · exact ⟨by linarith, l.2.2.resolve_left (not_lt.2 l.1.le)⟩
        · linarith [l.1, l.2]

/-- Two functions that are near each other between two places, but for a few points, have integrals near each other. -/
theorem integral_near {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b e : ℝ} (ab : a ≤ b) {E : Set ℝ} (hE : E.Finite)
    (h : ∀ u, a < u → u < b → u ∉ E → |f u - g u| ≤ e) : |(∫ u in a..b, f u) - ∫ u in a..b, g u| ≤ e * (b - a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := fun u => f u - g u) (C := e) (a := a) (b := b) ?_
  · rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ab)] at this
  · have ne : ∀ᵐ u : ℝ, u ∉ insert b E := (measure_eq_zero_iff_ae_notMem.1 ((hE.insert b).measure_zero volume))
    filter_upwards [ne] with u hu m
    rw [Set.uIoc_of_le ab] at m
    rw [Set.mem_insert_iff, not_or] at hu
    exact h u m.1 (lt_of_le_of_ne m.2 hu.1) hu.2

set_option maxHeartbeats 1000000 in
/-- The integral over the points of the square above a curve near which the function is small. -/
theorem above_spec {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (hs : m ≤ 512) {p r : Two} (ro : r.off = 0) {guess : FloatArray} {rest slope a b : ℤ}
    (h : above n m p r guess rest slope = some (a, b)) (r0 : 0 ≤ rest) (s0 : 0 ≤ slope)
    (small : ∀ u : ℝ, |u| ≤ 1 → |val n n p u (Line.line m r u / (unit : ℤ))| ≤ rest)
    (steep : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ max 1 |Line.line m r u / (unit : ℤ)| →
      |val n n p u v - val n n p u (Line.line m r u / (unit : ℤ))| ≤ slope * |v - Line.line m r u / (unit : ℤ)|) :
    (a : ℝ) ≤ ∫ u in (-1 : ℝ)..1, ∫ v in clip (Line.line m r u / (unit : ℤ))..1, val n n p u v ∧
      ∫ u in (-1 : ℝ)..1, ∫ v in clip (Line.line m r u / (unit : ℤ))..1, val n n p u v ≤ b := by
  have U := unit_pos
  unfold above at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨x, y⟩, e⟩, k, ⟨⟨x', y'⟩, e'⟩, k', h⟩ := h
  have m0 : 0 < m := by omega
  obtain ⟨bx, -, e0, lv⟩ := Line.atLeast_spec m0 ro.ge k
  obtain ⟨bx', o', e0', lv'⟩ := Line.atLeast_spec m0 ro.ge k'
  dsimp only at h
  generalize hst : (if x ≥ y then (unit, unit) else (x, y)) = st at h
  obtain ⟨s, t⟩ := st
  dsimp only at h
  generalize hst' : (if x' ≥ y' then (s, t) else if x' ≤ -unit && y' ≥ unit then (s, s) else if y' ≥ unit then (s, max s (min t x')) else (min t (max s y'), t)) = st at h
  obtain ⟨s', t'⟩ := st
  dsimp only at h
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, cl⟩ := pieces unit_pos' bx bx' o' hst hst'
  -- The integrals along `v`.
  set R := fun u : ℝ => Line.line m r u / (unit : ℤ) with hR
  have cR : Continuous R := (Line.line_continuous m r).div_const _
  have mid : ∀ u, |u| ≤ 1 → |Line.line m (sub m 1 ⟨build m 1 fun i _ => plus (fun j => if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0) n 0, (n * n : ℕ)⟩
      (mul m 1 (horner m 1 r (raised n m p) n (const m 1 0)) r)) u - (along n m p u 1 - along n m p u (R u))| ≤
        (sub m 1 ⟨build m 1 fun i _ => plus (fun j => if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0) n 0, (n * n : ℕ)⟩
          (mul m 1 (horner m 1 r (raised n m p) n (const m 1 0)) r)).off := fun u hu => by
    have s1 : m * 1 ≤ 512 := by omega
    have top := near_sum (n := n) (m := m) p hu (fun _ => 1) (k := 1) (by simp)
    simp only [one_mul, Int.cast_one] at top
    have nr := near_val (n := m) (w := 1) ro.ge u 0
    have low := near_mul s1 (.inl rfl) hu (by simp) (near_horner s1 (.inl rfl) hu (by simp) nr n (near_const m0 zero_lt_one 0 u 0) fun j _ => near_raised (n := n) (m := m) p j hu) nr
    have all := near_sub top low
    have e : along n m p u 1 - along n m p u (R u) = (∑ j ∈ Finset.range n, factor n m p j u / (j + 1)) -
        (((0 : ℤ) : ℝ) * (val m 1 r u 0 / (unit : ℤ)) ^ n + ∑ k ∈ Finset.range n, factor n m p k u / (k + 1) * (val m 1 r u 0 / (unit : ℤ)) ^ k) *
          val m 1 r u 0 / (unit : ℤ) := by
      rw [Line.val_line, along, along, Int.cast_zero, zero_mul, zero_add, mul_div_assoc, sum_mul]
      refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => by rw [one_pow, mul_one]) (sum_congr rfl fun j _ => ?_)
      rw [pow_succ, mul_assoc]
    simp only [plus_eq, zero_add]
    rw [← Line.val_line m _ u 0, e]
    exact all
  have full : ∀ u, |u| ≤ 1 → |Line.line m ⟨build m 1 fun i _ => plus (fun j => if (i + j < n && j % 2 == 0) = true then 2 * (p.at_ n i j / ((j + 1 : ℕ) : ℤ)) else 0) n 0, (2 * n * n : ℕ)⟩ u -
      (along n m p u 1 - along n m p u (-1))| ≤ ((2 * n * n : ℕ) : ℤ) := fun u hu => by
    have all := near_sum (n := n) (m := m) p hu (fun j => if j % 2 = 0 then 2 else 0) (k := 2) (fun j => by split_ifs <;> simp)
    unfold Near at all
    rw [Line.val_line] at all
    simp only [plus_eq, zero_add]
    convert all using 3
    · refine congrArg (fun f => Line.line m (⟨build m 1 f, ((2 * n * n : ℕ) : ℤ)⟩ : Two) u) ?_
      funext i _
      refine sum_congr rfl fun j _ => ?_
      by_cases a : i + j < n <;> by_cases b : j % 2 = 0 <;> simp [a, b]
    · rw [along, along, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases Nat.even_or_odd j with b | b
      · rw [ite_eq_left (Nat.even_iff.1 b), one_pow, b.add_one.neg_one_pow]; push_cast; ring
      · rw [ite_eq_right (by rw [Nat.odd_iff.1 b]; decide), one_pow, b.add_one.neg_one_pow]; simp
  generalize sub m 1 ⟨build m 1 fun i _ => plus (fun j => if i + j < n then p.at_ n i j / ((j + 1 : ℕ) : ℤ) else 0) n 0, (n * n : ℕ)⟩
      (mul m 1 (horner m 1 r (raised n m p) n (const m 1 0)) r) = part at h mid
  generalize hall : (⟨build m 1 fun i _ => plus (fun j => if (i + j < n && j % 2 == 0) = true then 2 * (p.at_ n i j / ((j + 1 : ℕ) : ℤ)) else 0) n 0, (2 * n * n : ℕ)⟩ : Two) = all at h full
  have allo : all.off = ((2 * n * n : ℕ) : ℤ) := by rw [← hall]
  rw [← allo] at full
  -- The three integrals along `u`.
  have cA : Continuous fun u => along n m p u 1 - along n m p u (R u) := (along_continuous n m p continuous_const).sub (along_continuous n m p cR)
  have cF : Continuous fun u => along n m p u 1 - along n m p u (-1) := (along_continuous n m p continuous_const).sub (along_continuous n m p continuous_const)
  have cK : Continuous fun u => along n m p u 1 - along n m p u (clip (R u)) := (along_continuous n m p continuous_const).sub (along_continuous n m p (clip_continuous.comp cR))
  have real : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) / (unit : ℤ) ≤ (b : ℝ) / (unit : ℤ) := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) U.le
  have u1 : ((unit : ℤ) : ℝ) / (unit : ℤ) = 1 := div_self U.ne'
  have u2 : ((-unit : ℤ) : ℝ) / (unit : ℤ) = -1 := by push_cast; rw [neg_div, u1]
  have p1 := real o1; have p2 := real o2; have p3 := real o3; have p4 := real o4; have p5 := real o5
  rw [u2] at p1; rw [u1] at p5
  have within : ∀ {u : ℝ}, -1 < u → u < 1 → |u| ≤ 1 := fun a b => abs_le.2 ⟨a.le, b.le⟩
  have I1 := Line.between_spec (n := m) (p := part) (s := s') (t := t') (o1.trans o2) o3 (o4.trans o5) (cA.intervalIntegrable _ _)
    (fun u hu => mid u (within (by linarith [hu.1]) (by linarith [hu.2]))) (by
      have := (abs_nonneg _).trans (mid 0 (by simp)); exact_mod_cast this)
  have I2 := Line.between_spec (n := m) (p := all) (s := -unit) (t := s) le_rfl o1 (by omega) (cF.intervalIntegrable _ _)
    (fun u hu => full u (within (by rw [u2] at hu; exact hu.1) (by linarith [hu.2]))) (by rw [allo]; positivity)
  have I3 := Line.between_spec (n := m) (p := all) (s := t) (t := unit) (by omega) o5 le_rfl (cF.intervalIntegrable _ _)
    (fun u hu => full u (within (by linarith [hu.1]) (by rw [u1] at hu; exact hu.2))) (by rw [allo]; positivity)
  rw [u2] at I2; rw [u1] at I3
  generalize Line.between m part s' t' = i1 at h I1; obtain ⟨lo, hi⟩ := i1
  generalize Line.between m all (-unit) s = i2 at h I2; obtain ⟨lo', hi'⟩ := i2
  generalize Line.between m all t unit = i3 at h I3; obtain ⟨lo'', hi''⟩ := i3
  dsimp only at h I1 I2 I3
  -- How far the curve can be wrong.
  set W : ℝ := (max e e' : ℤ) / (unit : ℤ) with hW
  have W0 : 0 ≤ W := div_nonneg (by exact_mod_cast e0.trans (le_max_left _ _)) U.le
  have We : (e : ℝ) / (unit : ℤ) ≤ W := real (le_max_left _ _)
  have We' : (e' : ℝ) / (unit : ℤ) ≤ W := real (le_max_right _ _)
  have ends : 2 * (W * (rest + slope * W)) ≤ («over» (4 * max e e' * (rest + «over» (slope * max e e') unit)) unit : ℤ) := by
    have a := le_over (x := 4 * max e e' * (rest + «over» (slope * max e e') unit)) unit_pos'
    have b := le_over (x := slope * max e e') unit_pos'
    have c : ((slope * max e e' : ℤ) : ℝ) / (unit : ℤ) = slope * W := by rw [hW, Int.cast_mul]; ring
    rw [c] at b
    generalize «over» (slope * max e e') unit = O at a b
    have d : ((4 * max e e' * (rest + O) : ℤ) : ℝ) / (unit : ℤ) = 4 * W * (rest + O) := by rw [hW]; push_cast; ring
    rw [d] at a
    have r0 : (0 : ℝ) ≤ rest := by exact_mod_cast r0
    have s0 : (0 : ℝ) ≤ slope := by exact_mod_cast s0
    have := mul_le_mul_of_nonneg_left b W0
    have := mul_nonneg W0 (add_nonneg r0 (mul_nonneg s0 W0))
    nlinarith
  -- The function is small near the curve.
  have local_ : ∀ {u x y : ℝ}, |u| ≤ 1 → |y - x| ≤ W → (∀ v ∈ Set.uIoc x y, |v| ≤ max 1 |R u| ∧ |v - R u| ≤ W) →
      |along n m p u y - along n m p u x| ≤ W * (rest + slope * W) := fun {u x y} hu l hv => by
    rw [← integral_along hm]
    have s0 : (0 : ℝ) ≤ slope := by exact_mod_cast s0
    have r0 : (0 : ℝ) ≤ rest := by exact_mod_cast r0
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := val n n p u) (C := rest + slope * W) (a := x) (b := y) fun v m => by
      obtain ⟨a, b⟩ := hv v m
      have c := steep u v hu a
      have d := abs_sub_abs_le_abs_sub (val n n p u v) (val n n p u (R u))
      have := mul_le_mul_of_nonneg_left b s0
      rw [Real.norm_eq_abs]; linarith [small u hu]
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  -- What is known of the curve.
  have lv1 : ∀ u, |u| ≤ 1 → ((x : ℝ) / (unit : ℤ) < u → u < (y : ℝ) / (unit : ℤ) → -1 - W ≤ R u) ∧ (u < (x : ℝ) / (unit : ℤ) ∨ (y : ℝ) / (unit : ℤ) < u → R u ≤ -1 + W) := fun u hu => by
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := div_le_div_of_nonneg_right ((lv u hu).1 a b) U.le
      rw [sub_div, u2] at this; exact le_trans (by linarith) this
    · have := div_le_div_of_nonneg_right ((lv u hu).2 a) U.le
      rw [add_div, u2] at this; exact le_trans this (by linarith)
  have lv2 : ∀ u, |u| ≤ 1 → ((x' : ℝ) / (unit : ℤ) < u → u < (y' : ℝ) / (unit : ℤ) → 1 - W ≤ R u) ∧ (u < (x' : ℝ) / (unit : ℤ) ∨ (y' : ℝ) / (unit : ℤ) < u → R u ≤ 1 + W) := fun u hu => by
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := div_le_div_of_nonneg_right ((lv' u hu).1 a b) U.le
      rw [sub_div, u1] at this; exact le_trans (by linarith) this
    · have := div_le_div_of_nonneg_right ((lv' u hu).2 a) U.le
      rw [add_div, u1] at this; exact le_trans this (by linarith)
  let E : Set ℝ := {(x : ℝ) / (unit : ℤ), (y : ℝ) / (unit : ℤ), (x' : ℝ) / (unit : ℤ), (y' : ℝ) / (unit : ℤ)}
  have hE : E.Finite := by simp [E]
  have cl : ∀ u, -1 < u → u < 1 → u ∉ E → (u < (s : ℝ) / (unit : ℤ) ∨ (t : ℝ) / (unit : ℤ) < u → R u ≤ -1 + W) ∧
      ((s : ℝ) / (unit : ℤ) < u → u < (t : ℝ) / (unit : ℤ) → -1 - W ≤ R u) ∧
      ((s' : ℝ) / (unit : ℤ) < u → u < (t' : ℝ) / (unit : ℤ) → R u ≤ 1 + W) ∧
      (((s : ℝ) / (unit : ℤ) < u ∧ u < (s' : ℝ) / (unit : ℤ)) ∨ ((t' : ℝ) / (unit : ℤ) < u ∧ u < (t : ℝ) / (unit : ℤ)) → 1 - W ≤ R u) := fun u a b n => by
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at n
    obtain ⟨n1, n2, n3, n4⟩ := n
    have c := cl (u * (unit : ℤ)) (by nlinarith) (by nlinarith) (fun h => n1 (by rw [← h, mul_div_cancel_right₀ _ U.ne'])) (fun h => n2 (by rw [← h, mul_div_cancel_right₀ _ U.ne']))
      (fun h => n3 (by rw [← h, mul_div_cancel_right₀ _ U.ne'])) (fun h => n4 (by rw [← h, mul_div_cancel_right₀ _ U.ne']))
    simp only [← lt_div_iff₀ U, ← div_lt_iff₀ U] at c
    have q1 := lv1 u (within a b); have q2 := lv2 u (within a b)
    exact ⟨fun h => q1.2 (c.1 h), fun h h' => q1.1 (c.2.1 h h').1 (c.2.1 h h').2, fun h h' => q2.2 (c.2.2.1 h h'), fun h => q2.1 (c.2.2.2 h).1 (c.2.2.2 h).2⟩
  set η := W * (rest + slope * W) with hη
  have clo : ∀ x : ℝ, -1 ≤ clip x ∧ clip x ≤ 1 := fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have small1 : ∀ {v : ℝ} (z : ℝ), -1 ≤ v → v ≤ 1 → |v| ≤ max 1 |z| := fun z a b => (abs_le.2 ⟨a, b⟩).trans (le_max_left _ _)
  -- Below the curve's lower part, between, and above its upper part.
  have J1 : ∀ u, |u| ≤ 1 → R u ≤ -1 + W → |along n m p u 1 - along n m p u (clip (R u)) - (along n m p u 1 - along n m p u (-1))| ≤ η := fun u hu h => by
    rw [show ∀ a b c : ℝ, a - b - (a - c) = c - b from fun a b c => by ring, abs_sub_comm]
    have c := clo (R u)
    by_cases low : R u ≤ -1
    · rw [show clip (R u) = -1 by unfold clip; exact max_eq_left ((min_le_right _ _).trans low), sub_self, abs_zero]
      exact (abs_nonneg _).trans (local_ (x := 0) (y := 0) hu (by simpa using W0) (by simp))
    · have le : clip (R u) ≤ R u := max_le (not_le.1 low).le (min_le_right _ _)
      refine local_ hu (abs_le.2 ⟨by linarith, by linarith⟩) fun v hv => ?_
      rw [Set.uIoc_of_le c.1] at hv
      exact ⟨small1 _ hv.1.le (hv.2.trans c.2), abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have J2 : ∀ u, |u| ≤ 1 → -1 - W ≤ R u → R u ≤ 1 + W → |along n m p u 1 - along n m p u (clip (R u)) - (along n m p u 1 - along n m p u (R u))| ≤ η := fun u hu h h' => by
    rw [show ∀ a b c : ℝ, a - b - (a - c) = c - b from fun a b c => by ring]
    have key : |R u - clip (R u)| ≤ W := by
      unfold clip
      rcases le_total (R u) (-1) with l | l
      · rw [min_eq_right (by linarith), max_eq_left l]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · rcases le_total 1 (R u) with l' | l'
        · rw [min_eq_left l', max_eq_right (by norm_num)]; exact abs_le.2 ⟨by linarith, by linarith⟩
        · rw [min_eq_right l', max_eq_right l, sub_self, abs_zero]; exact W0
    refine local_ hu key fun v hv => ?_
    have hv := Set.uIoc_subset_uIcc hv
    have c := clo (R u)
    refine ⟨?_, ?_⟩
    · have := Set.uIcc_subset_Icc (a₁ := clip (R u)) (b₁ := R u) (a₂ := -max 1 |R u|) (b₂ := max 1 |R u|)
        ⟨by linarith [le_max_left 1 |R u|], by linarith [le_max_left 1 |R u|]⟩ ⟨by linarith [neg_abs_le (R u), le_max_right 1 |R u|], (le_abs_self _).trans (le_max_right _ _)⟩ hv
      exact abs_le.2 this
    · exact (Set.abs_sub_right_of_mem_uIcc hv |> (abs_sub_comm _ _).trans_le).trans key
  have J3 : ∀ u, |u| ≤ 1 → 1 - W ≤ R u → |along n m p u 1 - along n m p u (clip (R u)) - 0| ≤ η := fun u hu h => by
    rw [sub_zero]
    have c := clo (R u)
    by_cases up : 1 ≤ R u
    · rw [show clip (R u) = 1 by unfold clip; rw [min_eq_left up]; norm_num, sub_self, abs_zero]
      exact (abs_nonneg _).trans (local_ (x := 0) (y := 0) hu (by simpa using W0) (by simp))
    · have le : R u ≤ clip (R u) := (le_min (not_le.1 up).le le_rfl).trans (le_max_right _ _)
      refine local_ hu (abs_le.2 ⟨by linarith, by linarith⟩) fun v hv => ?_
      rw [Set.uIoc_of_le c.2] at hv
      exact ⟨small1 _ (c.1.trans hv.1.le) hv.2, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  simp only [integral_along hm]
  change (a : ℝ) ≤ ∫ u in (-1 : ℝ)..1, along n m p u 1 - along n m p u (clip (R u)) ∧ ∫ u in (-1 : ℝ)..1, along n m p u 1 - along n m p u (clip (R u)) ≤ b
  have K1 := abs_le.1 (integral_near cK cF p1 hE fun u h h' n => J1 u (within h (by linarith)) ((cl u h (by linarith) n).1 (.inl h')))
  have K2 := abs_le.1 (integral_near cK continuous_const p2 hE fun u h h' n => J3 u (within (by linarith) (by linarith)) ((cl u (by linarith) (by linarith) n).2.2.2 (.inl ⟨h, h'⟩)))
  have K3 := abs_le.1 (integral_near cK cA p3 hE fun u h h' n => by
    have q := cl u (by linarith) (by linarith) n
    exact J2 u (within (by linarith) (by linarith)) (q.2.1 (by linarith) (by linarith)) (q.2.2.1 h h'))
  have K4 := abs_le.1 (integral_near cK continuous_const p4 hE fun u h h' n => J3 u (within (by linarith) (by linarith)) ((cl u (by linarith) (by linarith) n).2.2.2 (.inr ⟨h, h'⟩)))
  have K5 := abs_le.1 (integral_near cK cF p5 hE fun u h h' n => J1 u (within (by linarith) h') ((cl u (by linarith) h' n).1 (.inr h)))
  have ii := fun a b => cK.intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-1) ((s : ℝ) / (unit : ℤ))) (ii _ 1), ← intervalIntegral.integral_add_adjacent_intervals (ii ((s : ℝ) / (unit : ℤ)) ((s' : ℝ) / (unit : ℤ))) (ii _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ii ((s' : ℝ) / (unit : ℤ)) ((t' : ℝ) / (unit : ℤ))) (ii _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ii ((t' : ℝ) / (unit : ℤ)) ((t : ℝ) / (unit : ℤ))) (ii _ 1)]
  simp only [intervalIntegral.integral_zero, sub_zero] at K2 K4
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  push_cast at ends ⊢
  constructor <;> nlinarith [K1.1, K1.2, K2.1, K2.2, K3.1, K3.2, K4.1, K4.2, K5.1, K5.2, I1.1, I1.2, I2.1, I2.2, I3.1, I3.2]

/-! ### The positive part -/

/-- A continuous function that is at most `K`, and not positive further than `w` from the upper end. -/
theorem strip_le {f : ℝ → ℝ} (hf : Continuous f) {a b K w : ℝ} (ab : a ≤ b) (K0 : 0 ≤ K) (h : ∀ v, a ≤ v → v ≤ b → f v ≤ K)
    (z : ∀ v, a ≤ v → v ≤ b - w → f v ≤ 0) (w0 : 0 ≤ w) : ∫ v in a..b, f v ≤ K * w := by
  have ii := fun a b => hf.intervalIntegrable (μ := volume) a b
  by_cases c : a ≤ b - w
  · rw [← intervalIntegral.integral_add_adjacent_intervals (ii a (b - w)) (ii (b - w) b)]
    have e1 := intervalIntegral.integral_mono_on c (ii _ _) (continuous_const (y := (0 : ℝ)).intervalIntegrable _ _) fun v m => z v m.1 m.2
    have e2 := intervalIntegral.integral_mono_on (by linarith : b - w ≤ b) (ii _ _) (continuous_const (y := K).intervalIntegrable _ _) fun v m => h v (c.trans m.1) m.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at e1 e2
    linarith
  · have e2 := intervalIntegral.integral_mono_on ab (ii _ _) (continuous_const (y := K).intervalIntegrable _ _) fun v m => h v m.1 m.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at e2
    have := mul_le_mul_of_nonneg_left (show b - a ≤ w by linarith) K0
    linarith

/-- The same from the lower end. -/
theorem strip_le' {f : ℝ → ℝ} (hf : Continuous f) {a b K w : ℝ} (ab : a ≤ b) (K0 : 0 ≤ K) (h : ∀ v, a ≤ v → v ≤ b → f v ≤ K)
    (z : ∀ v, a + w ≤ v → v ≤ b → f v ≤ 0) (w0 : 0 ≤ w) : ∫ v in a..b, f v ≤ K * w := by
  have := strip_le (f := fun v => f (-v)) (hf.comp continuous_neg) (a := -b) (b := -a) (by linarith) K0 (fun v x y => h _ (by linarith) (by linarith))
    (fun v x y => z _ (by linarith) (by linarith)) w0
  rwa [intervalIntegral.integral_comp_neg, neg_neg, neg_neg] at this

/-- The integral of the positive part of a function that rises, from the place where it is small. -/
theorem rising {D : ℝ → ℝ} (hD : Continuous D) {Q m ρ R : ℝ} (hm : 0 < m) (Q1 : 1 ≤ Q) (hR : |R| ≤ Q) (small : |D R| ≤ ρ)
    (rise : ∀ v w, |v| ≤ Q → |w| ≤ Q → v ≤ w → m * (w - v) ≤ D w - D v) :
    0 ≤ (∫ v in (-1 : ℝ)..1, max (D v) 0) - ∫ v in clip R..1, D v ∧ (∫ v in (-1 : ℝ)..1, max (D v) 0) - ∫ v in clip R..1, D v ≤ 2 * (ρ * (ρ / m)) := by
  have ρ0 := (abs_nonneg _).trans small
  have w0 := div_nonneg ρ0 hm.le
  have mw : m * (ρ / m) = ρ := mul_div_cancel₀ _ hm.ne'
  have small := abs_le.1 small
  have c1 : -1 ≤ clip R := le_max_left _ _
  have c2 : clip R ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have cM : Continuous fun v => max (D v) 0 := hD.max continuous_const
  have cN : Continuous fun v => max (D v) 0 - D v := cM.sub hD
  have ii := fun a b => cM.intervalIntegrable (μ := volume) a b
  have inQ : ∀ {v : ℝ}, -1 ≤ v → v ≤ 1 → |v| ≤ Q := fun a b => (abs_le.2 ⟨a, b⟩).trans Q1
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-1) (clip R)) (ii (clip R) 1), add_sub_assoc,
    ← intervalIntegral.integral_sub (ii _ _) (hD.intervalIntegrable _ _)]
  have A0 := intervalIntegral.integral_nonneg (μ := volume) c1 fun v _ => le_max_right (D v) 0
  have B0 := intervalIntegral.integral_nonneg (μ := volume) c2 fun v _ => sub_nonneg.2 (le_max_left (D v) 0)
  have A : ∫ v in (-1 : ℝ)..clip R, max (D v) 0 ≤ ρ * (ρ / m) := by
    rcases c1.eq_or_lt with e | l
    · rw [← e, intervalIntegral.integral_same]; exact mul_nonneg ρ0 w0
    · have cR : clip R ≤ R := by
        unfold clip at l ⊢
        rcases lt_max_iff.1 l with h | h
        · exact absurd h (lt_irrefl _)
        · exact max_le (h.le.trans (min_le_right _ _)) (min_le_right _ _)
      refine strip_le cM c1 ρ0 (fun v a b => max_le ?_ ρ0) (fun v a b => max_le ?_ le_rfl) w0
      · have := rise v R (inQ a (b.trans c2)) hR (b.trans cR)
        have := mul_nonneg hm.le (sub_nonneg.2 (b.trans cR)); linarith
      · have := rise v R (inQ a (by linarith)) hR (by linarith)
        have := mul_le_mul_of_nonneg_left (show ρ / m ≤ R - v by linarith) hm.le; linarith
  have B : ∫ v in clip R..1, (max (D v) 0 - D v) ≤ ρ * (ρ / m) := by
    rcases c2.eq_or_lt with e | l
    · rw [e, intervalIntegral.integral_same]; exact mul_nonneg ρ0 w0
    · have cR : R ≤ clip R := by
        unfold clip at l ⊢
        rcases min_lt_iff.1 ((le_max_right _ _).trans_lt l) with h | h
        · exact absurd h (lt_irrefl _)
        · exact (le_min h.le le_rfl).trans (le_max_right _ _)
      refine strip_le' cN c2 ρ0 (fun v a b => sub_le_iff_le_add.2 (max_le ?_ ?_)) (fun v a b => sub_nonpos.2 (max_le le_rfl ?_)) w0
      · linarith
      · have := rise R v hR (inQ (c1.trans a) b) (cR.trans a)
        have := mul_nonneg hm.le (sub_nonneg.2 (cR.trans a)); linarith
      · have := rise R v hR (inQ (by linarith) b) (by linarith)
        have := mul_le_mul_of_nonneg_left (show ρ / m ≤ v - R by linarith) hm.le; linarith
  constructor <;> linarith

/-- The integral of the positive part of `p`. -/
noncomputable def plusPart (n : ℕ) (p : Two) : ℝ := square fun u v => max (val n n p u v) 0

theorem pos_continuous (n : ℕ) (p : Two) : Continuous (Function.uncurry fun u v => max (val n n p u v) 0) := (val_continuous n n p).max continuous_const

theorem beside_spec {n : ℕ} (hn : 1 < n) (hs : 2 * n - 1 ≤ 512) {p : Two} (off : 0 ≤ p.off) {x y a b : ℤ} {guess : FloatArray}
    (hx : (x : ℝ) ≤ square (val n n p)) (hy : square (val n n p) ≤ y) (h : beside n p x y guess = .ok (a, b)) :
    (a : ℝ) ≤ plusPart n p ∧ plusPart n p ≤ b := by
  have U := unit_pos
  unfold beside at h
  dsimp only at h
  generalize hr : (⟨build (2 * n - 1) 1 fun i _ => if i < n then Guess.toInt (guess.get! i) else 0, 0⟩ : Two) = r at h
  have ro : r.off = 0 := by rw [← hr]
  generalize hm : 2 * n - 1 = m at *
  have nm : n ≤ m := by omega
  have m0 : 0 < m := by omega
  have r1 : unit ≤ max unit (norm m 1 r) := le_max_left _ _
  have sl := fun (u v w : ℝ) => slope_spec (u := u) (v := v) (w := w) hn p r1
  have b0 := bends_spec n p (unit_pos'.le.trans r1) (n - 1) 0 le_rfl
  have less0 : (0 : ℝ) ≤ bends n p (max unit (norm m 1 r)) (n - 1) 0 := by
    refine le_trans ?_ b0
    rw [Int.cast_zero, zero_mul, zero_add]
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast across_nonneg n p _))
      (pow_nonneg (div_nonneg (by exact_mod_cast unit_pos'.le.trans r1) U.le) _)
  clear b0
  generalize bends n p (max unit (norm m 1 r)) (n - 1) 0 = less at h sl less0
  generalize hQ : ((max unit (norm m 1 r) : ℤ) : ℝ) / (unit : ℤ) = Q at sl
  have Q1 : 1 ≤ Q := by rw [← hQ, le_div_iff₀ U, one_mul]; exact_mod_cast r1
  have RQ : ∀ u : ℝ, |u| ≤ 1 → |Line.line m r u / (unit : ℤ)| ≤ Q := fun u hu => by
    rw [← hQ, abs_div, abs_of_pos U]
    refine div_le_div_of_nonneg_right ?_ U.le
    have := norm_spec (n := m) (w := 1) (v := 0) hu (by simp) (near_val ro.ge u 0)
    rw [Line.val_line] at this
    exact this.trans (by exact_mod_cast le_max_right _ _)
  -- What is left on the curve.
  have left : ∀ u : ℝ, |u| ≤ 1 → |val n n p u (Line.line m r u / (unit : ℤ))| ≤ norm m 1 (horner m 1 r (row n m p) n (const m 1 0)) := fun u hu => by
    have a := near_horner (n := m) (w := 1) (by omega) (.inl rfl) hu (v := 0) (by simp) (near_val ro.ge u 0) n (near_const m0 zero_lt_one 0 u 0)
      fun j _ => near_row (n := n) (m := m) p j
    have := norm_spec hu (by simp) a
    rwa [Line.val_line, Int.cast_zero, zero_mul, zero_add, ← val_factor nm] at this
  generalize norm m 1 (horner m 1 r (row n m p) n (const m 1 0)) = rest at h left
  have rest0 : (0 : ℝ) ≤ rest := (abs_nonneg _).trans (left 0 (by simp))
  have rest0' : 0 ≤ rest := by exact_mod_cast rest0
  by_cases s0 : size (p.at_ n 0 1) - less ≤ 0
  · rw [ite_eq_left s0] at h; cases h
  rw [ite_eq_right s0] at h
  have s0 : 0 < size (p.at_ n 0 1) - less := not_le.1 s0
  split at h
  · cases h
  rename_i a' b' ab
  have less0' : 0 ≤ less := by exact_mod_cast less0
  have cs := cast_size (p.at_ n 0 1)
  have s0' : (0 : ℝ) < |(p.at_ n 0 1 : ℝ)| - less := by rw [← cs]; exact_mod_cast s0
  have T := above_spec (by omega) nm hs ro ab rest0' (by omega) left fun u v hu hv => by
    have := sl u _ v hu (RQ u hu) (hv.trans (max_le Q1 (RQ u hu)))
    have t := abs_mul (p.at_ n 0 1 : ℝ) (v - Line.line m r u / (unit : ℤ))
    have a1 := abs_le.1 this
    have a2 := abs_le.1 (le_refl |(p.at_ n 0 1 : ℝ) * (v - Line.line m r u / (unit : ℤ))|)
    push_cast; rw [cs, add_mul, ← t]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- The rest of the bound.
  have E : 4 * (rest * (rest / (|(p.at_ n 0 1 : ℝ)| - less))) ≤
      (((«over» (4 * rest * (rest + «over» ((size (p.at_ n 0 1) + less) * rest) (size (p.at_ n 0 1) - less))) (size (p.at_ n 0 1) - less)) : ℤ) : ℝ) := by
    have a := le_over (x := 4 * rest * (rest + «over» ((size (p.at_ n 0 1) + less) * rest) (size (p.at_ n 0 1) - less))) s0
    have b := le_over (x := (size (p.at_ n 0 1) + less) * rest) s0
    have b0 : (0 : ℝ) ≤ «over» ((size (p.at_ n 0 1) + less) * rest) (size (p.at_ n 0 1) - less) :=
      le_trans (div_nonneg (by exact_mod_cast mul_nonneg (by omega) rest0') (by exact_mod_cast s0.le)) b
    refine le_trans ?_ a
    push_cast
    rw [cs, le_div_iff₀ s0', mul_assoc 4, mul_assoc (rest : ℝ), div_mul_cancel₀ _ s0'.ne']
    nlinarith [mul_nonneg rest0 b0]
  have off' : (0 : ℝ) ≤ p.off := by exact_mod_cast off
  generalize «over» (4 * rest * (rest + «over» ((size (p.at_ n 0 1) + less) * rest) (size (p.at_ n 0 1) - less))) (size (p.at_ n 0 1) - less) = e at h E
  have cT : Continuous fun u => ∫ v in clip (Line.line m r u / (unit : ℤ))..1, val n n p u v := by
    simp only [integral_along nm]
    exact (along_continuous n m p continuous_const).sub (along_continuous n m p (clip_continuous.comp ((Line.line_continuous m r).div_const _)))
  have cv := fun u => (val_continuous n n p).comp (by fun_prop : Continuous fun v : ℝ => (u, v))
  have in1 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |u| ≤ 1 := fun u hu => abs_le.2 hu
  by_cases c : 0 < p.at_ n 0 1
  · rw [ite_eq_left c] at h
    have ca : |(p.at_ n 0 1 : ℝ)| = p.at_ n 0 1 := abs_of_pos (by exact_mod_cast c)
    have P := fun u hu => rising (cv u) s0' Q1 (RQ u hu) (left u hu) fun v w hv hw l => by
      have := abs_le.1 (sl u v w hu hv hw)
      rw [abs_of_nonneg (sub_nonneg.2 l)] at this
      rw [ca, sub_mul]; simp only [Function.comp, Function.uncurry_apply_pair]; linarith
    have cS := inner_continuous (pos_continuous n p)
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1) (continuous_const (y := (0 : ℝ)).intervalIntegrable _ _) ((cS.sub cT).intervalIntegrable _ _) fun u hu => (P u (in1 u hu)).1
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1) ((cS.sub cT).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun u hu => (P u (in1 u hu)).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
    have i3 : (∫ u in (-1 : ℝ)..1, ((∫ v in (-1 : ℝ)..1, max (val n n p u v) 0) - ∫ v in clip (Line.line m r u / (unit : ℤ))..1, val n n p u v)) = plusPart n p - _ :=
      intervalIntegral.integral_sub (cS.intervalIntegrable _ _) (cT.intervalIntegrable _ _)
    have i1 := i1.trans_eq i3
    have i2 := i3.symm.trans_le i2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    push_cast
    constructor <;> linarith [T.1, T.2]
  · rw [ite_eq_right c] at h
    have ca : |(p.at_ n 0 1 : ℝ)| = -p.at_ n 0 1 := abs_of_nonpos (by exact_mod_cast not_lt.1 c)
    have P := fun u hu => rising (cv u).neg s0' Q1 (RQ u hu) (by simpa using left u hu) fun v w hv hw l => by
      have := abs_le.1 (sl u v w hu hv hw)
      rw [abs_of_nonneg (sub_nonneg.2 l)] at this
      rw [ca, sub_mul]; simp only [Function.comp, Function.uncurry_apply_pair, Pi.neg_apply]; linarith
    simp only [Function.comp, Function.uncurry_apply_pair, Pi.neg_apply, intervalIntegral.integral_neg, sub_neg_eq_add] at P
    have cS := inner_continuous (f := fun u v => max (-val n n p u v) 0) ((val_continuous n n p).neg.max continuous_const)
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1) (continuous_const (y := (0 : ℝ)).intervalIntegrable _ _) ((cS.add cT).intervalIntegrable _ _) fun u hu => (P u (in1 u hu)).1
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1) ((cS.add cT).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun u hu => (P u (in1 u hu)).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
    have i3 : (∫ u in (-1 : ℝ)..1, ((∫ v in (-1 : ℝ)..1, max (-val n n p u v) 0) + ∫ v in clip (Line.line m r u / (unit : ℤ))..1, val n n p u v)) =
        square (fun u v => max (-val n n p u v) 0) + _ :=
      intervalIntegral.integral_add (cS.intervalIntegrable _ _) (cT.intervalIntegrable _ _)
    have i1 := i1.trans_eq i3
    have i2 := i3.symm.trans_le i2
    have sp : plusPart n p = square (val n n p) + square fun u v => max (-val n n p u v) 0 := by
      rw [← square_add (val_continuous n n p) ((val_continuous n n p).neg.max continuous_const), plusPart]
      congr 1; funext u v
      rcases le_total (val n n p u v) 0 with z | z
      · rw [max_eq_right z, max_eq_left (by linarith)]; ring
      · rw [max_eq_left z, max_eq_right (by linarith)]; ring
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    push_cast
    constructor <;> linarith [T.1, T.2]

theorem nearer_spec {n : ℕ} (hn : 1 < n) (hs : 2 * n - 1 ≤ 512) {p : Two} (off : 0 ≤ p.off) {x y : ℤ} (hx : (x : ℝ) ≤ square (val n n p))
    (hy : square (val n n p) ≤ y) : ∀ (l : List FloatArray) (a : (ℤ × ℤ) × Blame), ((a.1.1 : ℝ) ≤ plusPart n p ∧ plusPart n p ≤ a.1.2) →
      ((nearer n p x y l a).1.1 : ℝ) ≤ plusPart n p ∧ plusPart n p ≤ (nearer n p x y l a).1.2
  | [], a, h => h
  | g :: l, ((lo, hi), by_), h => by
    rw [nearer]
    split
    · exact nearer_spec hn hs off hx hy l _ h
    · rename_i a b e
      have q := beside_spec hn hs off hx hy e
      have both : ((max lo a : ℤ) : ℝ) ≤ plusPart n p ∧ plusPart n p ≤ ((min hi b : ℤ) : ℝ) := by
        push_cast; exact ⟨max_le h.1 q.1, le_min h.2 q.2⟩
      dsimp only
      split_ifs
      · exact both
      · exact both
      · exact nearer_spec hn hs off hx hy l _ both
      · exact nearer_spec hn hs off hx hy l _ both

theorem plusPart_turned (n : ℕ) (p : Two) : plusPart n (turned n p) = plusPart n p := by
  unfold plusPart
  simp only [val_turned]
  exact square_swap (pos_continuous n p)

theorem plusPart_nonneg (n : ℕ) (p : Two) : 0 ≤ plusPart n p := by
  have := square_mono (f := fun _ _ => (0 : ℝ)) (g := fun u v => max (val n n p u v) 0) continuous_const (pos_continuous n p) fun _ _ _ _ => le_max_right _ _
  rwa [square_const, mul_zero] at this

theorem square_le_plusPart (n : ℕ) (p : Two) : square (val n n p) ≤ plusPart n p :=
  square_mono (f := val n n p) (g := fun u v => max (val n n p u v) 0) (val_continuous n n p) (pos_continuous n p) fun _ _ _ _ => le_max_left _ _

theorem plusPart_le {n : ℕ} {p : Two} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → val n n p u v ≤ c) : plusPart n p ≤ 4 * c := by
  rw [← square_const]
  exact square_mono (f := fun u v => max (val n n p u v) 0) (g := fun _ _ => c) (pos_continuous n p) continuous_const fun u v hu hv => max_le (h u v hu hv) c0

theorem positive_spec {d : ℕ} (hd : 0 < d) (hs : d ≤ 255) {p : Two} (off : 0 ≤ p.off) :
    ((positive d p).1.1 : ℝ) ≤ plusPart (d + 1) p ∧ plusPart (d + 1) p ≤ (positive d p).1.2 := by
  have rg := fun (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) => range_spec (n := d + 1) (w := d + 1) (by omega) (by omega) hu hv (near_val off u v)
  unfold positive
  dsimp only
  generalize range (d + 1) (d + 1) p = q at rg ⊢
  obtain ⟨lo, hi⟩ := q
  dsimp only at rg ⊢
  split_ifs with h1 h2 turn
  · have h1 : (hi : ℝ) ≤ 0 := by exact_mod_cast h1
    have := plusPart_le (n := d + 1) (p := p) le_rfl fun u v hu hv => (rg u v hu hv).2.trans h1
    exact ⟨by simpa using plusPart_nonneg _ _, by simpa using this⟩
  · have h2 : (0 : ℝ) ≤ lo := by exact_mod_cast h2
    have e1 : plusPart (d + 1) p ≤ square (val (d + 1) (d + 1) p) :=
      square_mono (f := fun u v => max (val (d + 1) (d + 1) p u v) 0) (pos_continuous _ p) (val_continuous _ _ p) fun u v hu hv => max_le le_rfl (h2.trans (rg u v hu hv).1)
    have := integral_spec (n := d + 1) off
    exact ⟨this.1.trans (square_le_plusPart _ _), e1.trans this.2⟩
  all_goals
    have h1 : (0 : ℝ) ≤ hi := by exact_mod_cast (not_le.1 h1).le
    have top := plusPart_le (n := d + 1) (p := p) h1 fun u v hu hv => (rg u v hu hv).2
    have start : ∀ {q : Two}, 0 ≤ q.off → plusPart (d + 1) q = plusPart (d + 1) p →
        ((max 0 (integral (d + 1) q).1 : ℤ) : ℝ) ≤ plusPart (d + 1) q ∧ plusPart (d + 1) q ≤ ((4 * hi : ℤ) : ℝ) := by
      intro q o e
      push_cast
      exact ⟨max_le (plusPart_nonneg _ _) ((integral_spec o).1.trans (square_le_plusPart _ _)), by rw [e]; exact top⟩
  · have o : 0 ≤ (turned (d + 1) p).off := off
    have := nearer_spec (n := d + 1) (by omega) (by omega) o (integral_spec o).1 (integral_spec o).2 (curves d (turned (d + 1) p))
      ((max 0 (integral (d + 1) (turned (d + 1) p)).1, 4 * hi), (1, 0)) (start o (plusPart_turned _ p))
    rw [plusPart_turned] at this
    generalize nearer (d + 1) _ _ _ _ _ = res at this ⊢
    exact this
  · have := nearer_spec (n := d + 1) (by omega) (by omega) off (integral_spec off).1 (integral_spec off).2 (curves d p)
      ((max 0 (integral (d + 1) p).1, 4 * hi), (1, 0)) (start off rfl)
    generalize nearer (d + 1) _ _ _ _ _ = res at this ⊢
    exact this

end Two

/-! ### The least of several polynomials -/

/-- The least of a number and the numbers of a list is below the number by the largest of the positive parts of the differences, and
by at most their sum. -/
theorem least_bounds (p : ℝ) (l : List ℝ) :
    p - (l.map fun q => max (p - q) 0).sum ≤ l.foldr min p ∧ ∀ q ∈ l, l.foldr min p ≤ p - max (p - q) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have s : 0 ≤ (l.map fun q => max (p - q) 0).sum := List.sum_nonneg (by simp)
    have top : l.foldr min p ≤ p := by
      clear ih s
      induction l with
      | nil => simp
      | cons b l ih => exact (min_le_right _ _).trans ih
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨le_min ?_ ?_, ?_, fun q h => (min_le_right _ _).trans (ih.2 q h)⟩
    · linarith [le_max_left (p - a) 0]
    · linarith [ih.1, le_max_right (p - a) 0]
    · rcases le_total p a with h | h
      · rw [max_eq_right (by linarith)]; linarith [min_le_right a (l.foldr min p)]
      · rw [max_eq_left (by linarith)]; linarith [min_le_left a (l.foldr min p)]

/-- The least of the numbers of a list, and of none of them 0. -/
noncomputable def low : List ℝ → ℝ
  | [] => 0
  | x :: l => l.foldr min x

theorem foldr_min_le (x : ℝ) : ∀ (l : List ℝ), l.foldr min x ≤ x ∧ ∀ q ∈ l, l.foldr min x ≤ q
  | [] => by simp
  | a :: l => by
    have := foldr_min_le x l
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(min_le_right _ _).trans this.1, min_le_left _ _, fun q h => (min_le_right _ _).trans (this.2 q h)⟩

theorem foldr_min_mem (x : ℝ) : ∀ (l : List ℝ), l.foldr min x = x ∨ l.foldr min x ∈ l
  | [] => .inl rfl
  | a :: l => by
    rw [List.foldr_cons]
    rcases min_choice a (l.foldr min x) with h | h <;> rw [h]
    · exact .inr (by simp)
    · exact (foldr_min_mem x l).imp id (List.mem_cons_of_mem _)

theorem low_eq {l : List ℝ} {p : ℝ} (hp : p ∈ l) : l.foldr min p = low l := by
  obtain ⟨x, l, rfl⟩ : ∃ x k, l = x :: k := by cases l with | nil => cases hp | cons x l => exact ⟨x, l, rfl⟩
  have a := foldr_min_le p (x :: l); have b := foldr_min_le x l
  refine le_antisymm ?_ ?_
  · rcases foldr_min_mem x l with h | h
    · rw [low, h]; exact a.2 x (by simp)
    · exact a.2 _ (List.mem_cons_of_mem _ h)
  · rcases foldr_min_mem p (x :: l) with h | h
    · rw [h]; rcases List.mem_cons.1 hp with rfl | h; exacts [b.1, b.2 _ h]
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; exact b.1
      · exact b.2 _ h

theorem low_continuous (n : ℕ) (l : List Two) : Continuous (Function.uncurry fun u v => low (l.map fun p => p.val n n u v)) := by
  cases l with
  | nil => exact continuous_const
  | cons x l =>
    simp only [low, List.map_cons]
    induction l with
    | nil => exact x.val_continuous n n
    | cons a l ih => exact (a.val_continuous n n).min ih

theorem square_sum (n : ℕ) (f : Two → ℝ → ℝ → ℝ) (hf : ∀ q, Continuous (Function.uncurry (f q))) : ∀ l : List Two,
    square (fun u v => (l.map fun q => f q u v).sum) = (l.map fun q => square (f q)).sum
  | [] => by simp [square]
  | q :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [← square_sum n f hf l]
    refine square_add (hf q) ?_
    clear * - hf
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact (hf a).add ih

theorem val_sub {n w : ℕ} (p q : Two) (u v : ℝ) : (p.sub n w q).val n w u v = p.val n w u v - q.val n w u v := by
  rw [Two.sub, Two.val_build, Two.val, Two.val, Two.poly, Two.poly, Two.poly, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by push_cast; ring

theorem least_spec {d : ℕ} (hd : 0 < d) (hs : d ≤ 255) {l : List Two} (off : ∀ q ∈ l, 0 ≤ q.off) :
    ((least d l).1.1 : ℝ) ≤ square (fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v)) ∧
      square (fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v)) ≤ (least d l).1.2 := by
  cases l with
  | nil => simp [least, low, square]
  | cons first l =>
  unfold least
  dsimp only
  have pick : ∀ (l : List Two) (p : Two), l.foldl (fun p q => if q.at_ (d + 1) 0 0 < p.at_ (d + 1) 0 0 then q else p) p = p ∨
      l.foldl (fun p q => if q.at_ (d + 1) 0 0 < p.at_ (d + 1) 0 0 then q else p) p ∈ l := by
    intro l
    induction l with
    | nil => exact fun p => .inl rfl
    | cons a l ih =>
      intro p
      rw [List.foldl_cons]
      split_ifs
      · rcases ih a with h | h
        · exact .inr (by rw [h]; simp)
        · exact .inr (List.mem_cons_of_mem _ h)
      · exact (ih p).imp id (List.mem_cons_of_mem _)
  have hp : (first :: l).foldl (fun p q => if q.at_ (d + 1) 0 0 < p.at_ (d + 1) 0 0 then q else p) first ∈ first :: l :=
    (pick (first :: l) first).elim (fun h => by rw [h]; simp) id
  generalize (first :: l).foldl (fun p q => if q.at_ (d + 1) 0 0 < p.at_ (d + 1) 0 0 then q else p) first = p at hp ⊢
  generalize first :: l = l at off hp ⊢
  have I := Two.integral_spec (n := d + 1) (off p hp)
  have cs := low_continuous (d + 1) l
  have cp := p.val_continuous (d + 1) (d + 1)
  have Ps : ∀ q ∈ l, ((((p.sub (d + 1) (d + 1) q).positive d).1.1 : ℤ) : ℝ) ≤ (p.sub (d + 1) (d + 1) q).plusPart (d + 1) ∧
      (p.sub (d + 1) (d + 1) q).plusPart (d + 1) ≤ (((p.sub (d + 1) (d + 1) q).positive d).1.2 : ℤ) := fun q hq =>
    Two.positive_spec hd hs (show 0 ≤ p.off + q.off from add_nonneg (off p hp) (off q hq))
  have lb : ∀ u v, p.val (d + 1) (d + 1) u v - (l.map fun q => max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0).sum ≤
      low (l.map fun p => p.val (d + 1) (d + 1) u v) ∧ ∀ q ∈ l, low (l.map fun p => p.val (d + 1) (d + 1) u v) ≤
        p.val (d + 1) (d + 1) u v - max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0 := fun u v => by
    have h := least_bounds (p.val (d + 1) (d + 1) u v) (l.map fun q => q.val (d + 1) (d + 1) u v)
    rw [low_eq (List.mem_map_of_mem (f := fun q : Two => q.val (d + 1) (d + 1) u v) hp)] at h
    simp only [List.map_map, Function.comp_def, List.forall_mem_map, ← val_sub] at h
    exact h
  have neg : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → square (fun u v => p.val (d + 1) (d + 1) u v - f u v) = square (p.val (d + 1) (d + 1)) - square f := fun {f} hf => by
    have a := square_add cp (g := fun u v => -1 * f u v) (continuous_const.mul hf)
    rw [square_smul] at a
    simp only [sub_eq_add_neg, neg_one_mul] at a ⊢; exact a
  have cl : ∀ l : List Two, Continuous (Function.uncurry fun u v => (l.map fun q => max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0).sum) := by
    intro l
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact ((p.sub (d + 1) (d + 1) a).pos_continuous (d + 1)).add ih
  have L0 := square_mono (f := fun u v => p.val (d + 1) (d + 1) u v - (l.map fun q => max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0).sum) (cp.sub (cl l)) cs fun u v _ _ => (lb u v).1
  have L : square (p.val (d + 1) (d + 1)) - (l.map fun q => (p.sub (d + 1) (d + 1) q).plusPart (d + 1)).sum ≤
      square fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v) := by
    have e := square_sum (d + 1) (fun q u v => max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0) (fun q => (p.sub (d + 1) (d + 1) q).pos_continuous (d + 1)) l
    unfold Two.plusPart
    rw [← e, ← neg (cl l)]; exact L0
  have H : ∀ q ∈ l, square (fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v)) ≤ square (p.val (d + 1) (d + 1)) - (p.sub (d + 1) (d + 1) q).plusPart (d + 1) := fun q hq => by
    have a := square_mono (g := fun u v => p.val (d + 1) (d + 1) u v - max ((p.sub (d + 1) (d + 1) q).val (d + 1) (d + 1) u v) 0) cs (cp.sub ((p.sub (d + 1) (d + 1) q).pos_continuous (d + 1))) fun u v _ _ => (lb u v).2 q hq
    rw [Two.plusPart, ← neg ((p.sub (d + 1) (d + 1) q).pos_continuous (d + 1))]; exact a
  have H0 : square (fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v)) ≤ square (p.val (d + 1) (d + 1)) := square_mono cs cp fun u v _ _ => by
    rw [← low_eq (List.mem_map_of_mem (f := fun q : Two => q.val (d + 1) (d + 1) u v) hp)]; exact (foldr_min_le _ _).1
  generalize hS : square (fun u v => low (l.map fun p => p.val (d + 1) (d + 1) u v)) = S at L H H0 ⊢
  clear hS lb neg cl cs
  simp only [List.map_map, Function.comp_def]
  constructor
  · refine le_trans ?_ L
    have : (l.map fun q => (p.sub (d + 1) (d + 1) q).plusPart (d + 1)).sum ≤ ((l.map fun q => ((p.sub (d + 1) (d + 1) q).positive d).1.2).sum : ℤ) := by
      clear L0 L H hp off
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        exact add_le_add (Ps a (by simp)).2 (ih fun q hq => Ps q (List.mem_cons_of_mem _ hq))
    push_cast at this ⊢; linarith [I.1]
  · have : ∀ (k : List ℤ) (x : ℤ), k.foldl max x = x ∨ k.foldl max x ∈ k := by
      intro k
      induction k with
      | nil => exact fun x => .inl rfl
      | cons a k ih =>
        intro x
        rw [List.foldl_cons]
        rcases ih (max x a) with h | h
        · rw [h]; rcases max_choice x a with h | h <;> rw [h]
          · exact .inl rfl
          · exact .inr (by simp)
        · exact .inr (List.mem_cons_of_mem _ h)
    push_cast
    rcases this (l.map fun q => ((p.sub (d + 1) (d + 1) q).positive d).1.1) 0 with h | h
    · rw [h]; push_cast; linarith [I.2]
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      rw [← e]; linarith [I.2, H q hq, (Ps q hq).1]

end Tight
end LeanKernel
