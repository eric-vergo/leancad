import Proofs.LoftStack

/-!
# The cross-sections of a loft do not meet themselves

In this file we name what we use of a loft that is free or upright at its ends, with a straight skin or a smooth one, and carry
over to it what the kernel's search shows. A straight skin is the one with the weights of `Loft.Straight`.

## Main definitions

* `LeanKernel.Loft.Made`: what we use of a loft that `Loft.through` makes.

## Main statements

* `LeanKernel.Loft.Made.same`: no cross-section meets itself.
* `LeanKernel.Loft.Straight.fig`: a cross-section of a straight skin is that of the two outlines beside it.

## Tags

loft, ruled surface, cross-section, enclosure
-/

open Finset MeasureTheory

namespace LeanKernel.Loft

open Tight

local notation "B" => Loft.Outline.bits
local notation "vol" => MeasureTheory.volume

/-- What we use of a loft whose skin is free or upright at its ends, through outlines that are not tilted. At the lowest height
the weight of the first outline is one and that of the others zero, and so for the last outline at the highest one; the weights
at the top of a layer are those at the bottom of the next. -/
structure Made (t : Loft) : Prop where
  two : 2 ≤ t.heights.size
  many : 2 ≤ t.spans.size
  rise : ∀ k, k + 1 < t.heights.size → t.heights[k]! < t.heights[k + 1]!
  even : Even t
  layers : t.weights.size + 1 = t.heights.size
  rows : ∀ k < t.weights.size, (t.weights[k]!).size = t.spans.size
  first : ∀ i < t.spans.size, ((t.weights[0]!)[i]!)[0]! = if i = 0 then 1 else 0
  second : t.tips.1 = true → ∀ i < t.spans.size,
    ((t.weights[0]!)[i]!)[0]! + ((t.weights[0]!)[i]!)[1]! + ((t.weights[0]!)[i]!)[2]! + ((t.weights[0]!)[i]!)[3]! = if i =
      1 then 1 else 0
  final : ∀ k, k + 1 = t.weights.size → ∀ i < t.spans.size,
    ((t.weights[k]!)[i]!)[0]! + ((t.weights[k]!)[i]!)[1]! + ((t.weights[k]!)[i]!)[2]! + ((t.weights[k]!)[i]!)[3]! =
      if i = t.last then 1 else 0
  joins : ∀ k, k + 1 < t.weights.size → ∀ i < t.spans.size,
    ((t.weights[k]!)[i]!)[0]! + ((t.weights[k]!)[i]!)[1]! + ((t.weights[k]!)[i]!)[2]! + ((t.weights[k]!)[i]!)[3]! =
      ((t.weights[k + 1]!)[i]!)[0]!
  forms : t.forms = formsOf t.spans
  flat : t.isTilted = false
  real : 0 < ((t.forms[if t.tips.1 then 1 else 0]!)[if t.tips.1 then 1 else 0]!).lo
  both : t.tips.1 = true → t.tips.2 = true → t.heights.size ≠ 2
  last : t.last + 1 = t.spans.size
  shown : ((shown t).run.run {}).1 = .ok ()

/-- An entry of an array of cubics, changed at one place and then everywhere. -/
theorem entry {w : Array Cubic} (a : ℕ) (v : Cubic) (g : Cubic → Cubic) {i : ℕ} (hi : i < w.size) :
    (((w.set! a v).map g)[i]! : Cubic) = g (if i = a then v else w[i]!) := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_map]
  by_cases h : i = a
  · subst h; simp
  · rw [ite_eq_right h, getElem!_pos w i hi]
    exact congrArg g (Array.getElem_setIfInBounds_ne (by simpa using hi) (Ne.symm h))

theorem Cubic.at_zero (p : Cubic) : p.at_ 0 = (p[0]! : ℝ) := by simp [Cubic.at_]

theorem Cubic.at_one (p : Cubic) : p.at_ 1 = ((p[0]! + p[1]! + p[2]! + p[3]! : ℚ) : ℝ) := by
  simp only [Cubic.at_, one_pow, mul_one]; push_cast; rfl

namespace Made

variable {t : Loft} (m : Made t)
include m

theorem size_sizes (k : ℕ) (hk : k < t.weights.size) : (t.sizes k).size = t.spans.size := by
  have := m.rows k hk
  unfold sizes
  simp only [Id.run, pure, bind]
  split_ifs <;> simp [this]

variable {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (low : t.tips.1 = true → ∃ p, ∀ j < t.around, ∀ x, f 0 j x = p)
  (high : t.tips.2 = true → ∃ p, ∀ j < t.around, ∀ x, f (t.spans.size - 1) j x = p)
include r low high

/-- No cross-section meets itself: two places with the same point are the same place of the closed curve. -/
theorem same {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) {i j : ℕ} (hi : i < t.around)
    (hj : j < t.around) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (e : fig t.weights[k]! f u i x = fig t.weights[k]! f u j y) : Same t.around i x j y := by
  have ly := m.layers
  have l := m.last
  have hw : k < t.weights.size := by omega
  have w := m.rows k hw
  have b := m.both
  refine shown_spec r m.shown m.size_sizes hw (u := u) o.1 hi hj hx hy ?_
  -- Where the point `a` with the weight of its own is left out, the others have a factor.
  have less : ∀ (a : ℕ) (q : ℝ) (p : ℝ × ℝ), a < t.spans.size → q ≠ 0 → (∀ j < t.around, ∀ x, f a j x = p) →
      (∀ i < t.spans.size, q * ((t.sizes k)[i]!).at_ u = if i = a then 0 else ((t.weights[k]!)[i]!).at_ u) →
      fig (t.sizes k) f u i x = fig (t.sizes k) f u j y := by
    intro a q p ha q0 hp hs
    have go : ∀ j < t.around, ∀ x, fig t.weights[k]! f u j x = ((t.weights[k]!)[a]!).at_ u • p + q • fig (t.sizes k) f u j x := by
      intro j hj x
      have ma : a ∈ range t.spans.size := Finset.mem_range.2 ha
      rw [fig, fig, m.size_sizes k hw, w, smul_sum, ← add_sum_erase _ _ ma, ← add_sum_erase _ (fun i => q • _) ma,
        hp j hj x]
      congr 1
      rw [smul_smul, hs a ha, ite_eq_left rfl, zero_smul, zero_add]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
      rw [smul_smul, hs i (Finset.mem_range.1 h2), ite_eq_right h1]
    rw [go i hi, go j hj, add_right_inj] at e
    exact smul_right_injective _ q0 e
  by_cases c1 : t.tips.1 = true ∧ k = 0
  · obtain ⟨a, rfl⟩ := c1
    obtain ⟨p, hp⟩ := low a
    have c2 : ¬ (t.tips.2 = true ∧ 0 + 1 = t.weights.size) := fun ⟨p, q⟩ => b a p (by omega)
    have s : t.sizes 0 = ((t.weights[0]!).set! 0 #[0, 0, 0, 0]).map fun e => #[e[1]!, e[2]!, e[3]!, 0] := by
      unfold sizes
      simp only [Id.run, pure, bind]
      rw [ite_eq_left (by simp [a]), ite_eq_right (by simpa using c2)]
    refine less 0 u p (by have := m.many; omega) (o.2.1 a rfl).ne' hp fun i hi => ?_
    have z := m.first i hi
    rw [s, entry _ _ _ (by omega)]
    split_ifs with q
    · simp [Cubic.at_]
    · rw [ite_eq_right q] at z
      simp [Cubic.at_, z]; ring
  · by_cases c2 : t.tips.2 = true ∧ k + 1 = t.weights.size
    · obtain ⟨p, hp⟩ := high c2.1
      have s : t.sizes k = ((t.weights[k]!).set! t.last #[0, 0, 0, 0]).map fun e =>
          #[e[0]!, e[0]! + e[1]!, e[0]! + e[1]! + e[2]!, 0] := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_left (by simpa using c2)]
      refine less (t.spans.size - 1) (1 - u) p (by have := m.many; omega)
        (by have := o.2.2 c2.1 (by have := c2.2; omega); linarith) hp fun i hi => ?_
      have z := m.final k c2.2 i hi
      rw [s, entry _ _ _ (by omega), show t.last = t.spans.size - 1 by omega]
      split_ifs with q
      · simp [Cubic.at_]
      · rw [ite_eq_right (by omega)] at z
        have z := congrArg (Rat.cast : ℚ → ℝ) z
        push_cast at z
        simp [Cubic.at_]
        linear_combination -u ^ 3 * z
    · have s : t.sizes k = t.weights[k]! := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_right (by simpa using c2)]
      rw [s]; exact e

end Made

/-! ### A straight skin -/

/-- The weights of a straight skin. -/
def Straight (t : Loft) : Prop :=
  t.spans.size = t.heights.size ∧ ∀ k < t.weights.size, t.weights[k]! = (Array.range t.heights.size).map fun i =>
  #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0]

theorem sum_two {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k + 1 < n) (a b : ℕ → M) :
    ∑ i ∈ range n, (if i = k then a i else if i = k + 1 then b i else 0) = a k + b (k + 1) := by
  have e : ∀ i, (if i = k then a i else if i = k + 1 then b i else 0) =
      (if i = k then a i else 0) + if i = k + 1 then b i else 0 := fun i => by
    split_ifs <;> first | omega | simp
  simp only [e, sum_add_distrib, sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left hk]

/-- A cross-section of a straight skin is that of the two outlines beside it. -/
theorem Straight.fig {t : Loft} (s : Straight t) (m : Made t) {k : ℕ} (hk : k + 1 < t.heights.size) (f : ℕ → ℕ → ℝ → ℝ × ℝ)
    (u : ℝ)
    (j : ℕ) (x : ℝ) : fig t.weights[k]! f u j x = (1 - u) • f k j x + u • f (k + 1) j x := by
  have ly := m.layers
  have hw : k < t.weights.size := by omega
  rw [Loft.fig, m.rows k hw, s.1, ← sum_two hk (fun i => (1 - u) • f i j x) fun i => u • f i j x]
  refine sum_congr rfl fun i hi => ?_
  have e : ((t.weights[k]!)[i]!).at_ u = if i = k then 1 - u else if i = k + 1 then u else 0 := by
    rw [s.2 k hw, getElem!_pos _ _ (by simpa using hi)]
    simp only [Array.getElem_map, Array.getElem_range, Cubic.at_]
    split_ifs with a b <;> simp <;> first | omega | ring
  rw [e]; split_ifs <;> simp

end LeanKernel.Loft
