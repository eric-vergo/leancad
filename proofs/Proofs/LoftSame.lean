import Proofs.LoftStack

/-!
# The cross-sections of a loft with a straight skin do not meet themselves

In this file we name what we use of a loft with a straight skin, and carry over to it what the kernel's search shows.

## Main definitions

* `LeanKernel.Loft.Made`: what we use of a loft that `Loft.through` makes.

## Main statements

* `LeanKernel.Loft.Made.same`: no cross-section meets itself.

## Tags

loft, ruled surface, cross-section, enclosure
-/

open Finset MeasureTheory

namespace LeanKernel.Loft

open Tight

local notation "B" => Loft.Outline.bits
local notation "vol" => MeasureTheory.volume

/-- What we use of a loft with a straight skin. -/
structure Made (t : Loft) : Prop where
  two : 2 ≤ t.heights.size
  rise : ∀ k, k + 1 < t.heights.size → t.heights[k]! < t.heights[k + 1]!
  spans : t.spans.size = t.heights.size
  even : Even t
  layers : t.weights.size + 1 = t.heights.size
  weights : ∀ k < t.weights.size, t.weights[k]! = (Array.range t.heights.size).map fun i =>
    #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0]
  forms : t.forms = formsOf t.spans
  flat : t.isTilted = false
  real : 0 < ((t.forms[if t.tips.1 then 1 else 0]!)[if t.tips.1 then 1 else 0]!).lo
  both : t.tips.1 = true → t.tips.2 = true → t.heights.size ≠ 2
  last : t.last + 1 = t.heights.size
  shown : ((shown t).run.run {}).1 = .ok ()

theorem sum_two {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k + 1 < n) (a b : ℕ → M) :
    ∑ i ∈ range n, (if i = k then a i else if i = k + 1 then b i else 0) = a k + b (k + 1) := by
  have e : ∀ i, (if i = k then a i else if i = k + 1 then b i else 0) =
      (if i = k then a i else 0) + if i = k + 1 then b i else 0 := fun i => by
    split_ifs <;> first | omega | simp
  simp only [e, sum_add_distrib, sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left hk]

/-- An entry of an array of cubics, changed at one place and then everywhere. -/
theorem entry {n : ℕ} (F : ℕ → Cubic) (a : ℕ) (v : Cubic) (g : Cubic → Cubic) {i : ℕ} (hi : i < n) :
    (((((Array.range n).map F).set! a v).map g)[i]! : Cubic) = g (if i = a then v else F i) := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  by_cases h : i = a
  · subst h; simp
  · have hs : i < ((Array.range n).map F).size := by simpa using hi
    rw [Array.getElem_map, ite_eq_right h]
    exact congrArg g ((Array.getElem_setIfInBounds_ne hs (Ne.symm h)).trans (by simp))

namespace Made

variable {t : Loft} (m : Made t)
include m

theorem weight {k : ℕ} (hk : k < t.weights.size) {i : ℕ} (hi : i < t.heights.size) (u : ℝ) :
    ((t.weights[k]!)[i]!).at_ u = if i = k then 1 - u else if i = k + 1 then u else 0 := by
  rw [m.weights k hk, getElem!_pos _ _ (by simpa using hi)]
  simp only [Array.getElem_map, Array.getElem_range, Cubic.at_]
  split_ifs with a b <;> simp <;> first | omega | ring

theorem size_sizes (k : ℕ) (hk : k < t.weights.size) : (t.sizes k).size = t.spans.size := by
  have := m.weights k hk
  rw [m.spans]
  unfold sizes
  simp only [Id.run, pure, bind]
  split_ifs <;> simp [this]

/-- The section that is looked at: near an end that is a point, the outline beside it. -/
theorem size {k : ℕ} (hk : k < t.weights.size) {i : ℕ} (hi : i < t.heights.size) (u : ℝ) :
    ((t.sizes k)[i]!).at_ u = if t.tips.1 = true ∧ k = 0 then (if i = 1 then 1 else 0)
      else if t.tips.2 = true ∧ k + 1 = t.weights.size then (if i = k then 1 else 0) else ((t.weights[k]!)[i]!).at_ u := by
  have w := m.weights k hk
  have b := m.both
  have l := m.last
  have ly := m.layers
  by_cases c1 : t.tips.1 = true ∧ k = 0
  · obtain ⟨a, rfl⟩ := c1
    have c2 : ¬ (t.tips.2 = true ∧ 0 + 1 = t.weights.size) := fun ⟨p, q⟩ => b a p (by omega)
    have e : t.sizes 0 = ((t.weights[0]!).set! 0 #[0, 0, 0, 0]).map fun e => #[e[1]!, e[2]!, e[3]!, 0] := by
      unfold sizes
      simp only [Id.run, pure, bind]
      rw [ite_eq_left (by simp [a]), ite_eq_right (by simpa using c2)]
    rw [ite_eq_left ⟨a, rfl⟩, e, w, entry _ _ _ _ hi]
    by_cases z : i = 0
    · subst z; simp [Cubic.at_]
    · by_cases y : i = 1 <;> simp [Cubic.at_, z, y]
  · rw [ite_eq_right c1]
    by_cases c2 : t.tips.2 = true ∧ k + 1 = t.weights.size
    · have e : t.sizes k = ((t.weights[k]!).set! t.last #[0, 0, 0, 0]).map fun e =>
        #[e[0]!, e[0]! + e[1]!, e[0]! + e[1]! + e[2]!, 0] := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_left (by simpa using c2)]
      have z' : t.last = k + 1 := by omega
      rw [ite_eq_left c2, e, w, z', entry _ _ _ _ hi]
      by_cases z : i = k + 1
      · subst z; simp [Cubic.at_]
      · by_cases y : i = k <;> simp [Cubic.at_, z, y]
    · have e : t.sizes k = t.weights[k]! := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_right (by simpa using c2)]
      rw [ite_eq_right c2, e]

variable {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (low : t.tips.1 = true → ∃ p, ∀ j < t.around, ∀ x, f 0 j x = p)
  (high : t.tips.2 = true → ∃ p, ∀ j < t.around, ∀ x, f (t.heights.size - 1) j x = p)
include r low high

/-- No cross-section meets itself: two places with the same point are the same place of the closed curve. -/
theorem same {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) {i j : ℕ} (hi : i < t.around)
    (hj : j < t.around) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (e : (1 - u) • f k i x + u • f (k + 1) i x = (1 - u) • f k j y + u • f (k + 1) j y) : Same t.around i x j y := by
  have ly := m.layers
  have hw : k < t.weights.size := by omega
  refine shown_spec r m.shown m.size_sizes hw (u := u) o.1 hi hj hx hy ?_
  have go : ∀ i x, fig (t.sizes k) f u i x = ∑ a ∈ range t.heights.size, (if t.tips.1 = true ∧ k = 0 then (if a = 1 then 1 else 0)
      else if t.tips.2 = true ∧
        k + 1 = t.weights.size then (if a = k then 1 else 0) else if a = k then 1 - u else if a = k + 1 then u else 0 :
          ℝ) • f a i x := fun i x => by
    rw [fig, m.size_sizes k hw, m.spans]
    exact sum_congr rfl fun a ha => by rw [m.size hw (Finset.mem_range.1 ha), m.weight hw (Finset.mem_range.1 ha)]
  rw [go, go]
  by_cases c1 : t.tips.1 = true ∧ k = 0
  · obtain ⟨a, rfl⟩ := c1
    obtain ⟨p, hp⟩ := low a
    rw [hp i hi, hp j hj, add_right_inj] at e
    have u0 := (o.2.1 a rfl).ne'
    have h1 : 1 < t.heights.size := m.two
    simpa [a, h1] using smul_right_injective _ u0 e
  · by_cases c2 : t.tips.2 = true ∧ k + 1 = t.weights.size
    · obtain ⟨p, hp⟩ := high c2.1
      rw [show t.heights.size - 1 = k + 1 by omega] at hp
      rw [hp i hi, hp j hj, add_left_inj] at e
      have u0 : 1 - u ≠ 0 := by have := o.2.2 c2.1 (by omega); linarith
      have : k < t.heights.size := by omega
      simpa only [c1, c2, and_self, ite_true, ite_false, ite_smul, one_smul, zero_smul, sum_ite_eq', Finset.mem_range, this]
        using smul_right_injective _ u0 e
    · simp only [c1, c2, ite_false, ite_smul, zero_smul]
      rw [sum_two hk (fun a => (1 - u) • f a i x) fun a => u • f a i x,
        sum_two hk (fun a => (1 - u) • f a j y) fun a => u • f a j y]
      exact e

end Made

end LeanKernel.Loft
