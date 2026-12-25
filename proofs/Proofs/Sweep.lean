import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Swept regions

In this file we define the region `swept F` that a moving body passes through, and we prove where its boundary lies.

A body is the set where a function is nonpositive, and `F t p` is that function at time `t` at a fixed point `p`. The
region the body passes through from time 0 to 1 is `swept F`. Its boundary lies on the body's initial position, on its
final position, or where the body moves tangentially to itself, that is, where the time derivative of `F` is zero.
`Sweep.lean` and `Carry.lean` find the side walls by this rule. At an edge, where two functions are zero, their time
derivatives are neither both positive nor both negative. A derivative that is itself zero counts.

## Main definitions

* `Sweep.swept`: every point the body passes through.

## Main statements

* `Sweep.isClosed_swept`: the swept set is closed.
* `Sweep.wall_or_end`: the boundary lies on the initial position, on the final position, or where the body moves
  tangentially to itself.
* `Sweep.edge`: at an edge, zero lies between the two time derivatives.
* `Sweep.rate`: the time derivative of a body's function at a point that moves in the body's frame.

## Tags

sweep, swept volume, envelope, boundary, rigid motion
-/

namespace Sweep

variable {X : Type*} [TopologicalSpace X]

/-- Every point the body passes through. -/
def swept (F : ℝ → X → ℝ) : Set X := {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, F t p ≤ 0}

/-- The swept set is closed: it contains every limit of its points. -/
theorem isClosed_swept {F : ℝ → X → ℝ} (h : Continuous fun x : ℝ × X => F x.1 x.2) : IsClosed (swept F) := by
  have c : IsClosed {x : Set.Icc (0 : ℝ) 1 × X | F x.1 x.2 ≤ 0} :=
    isClosed_le (h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) continuous_const
  have e : swept F = Prod.snd '' {x : Set.Icc (0 : ℝ) 1 × X | F x.1 x.2 ≤ 0} := by
    ext p; constructor
    · rintro ⟨t, ht, hp⟩; exact ⟨(⟨t, ht⟩, p), hp, rfl⟩
    · rintro ⟨⟨⟨t, ht⟩, q⟩, hp, rfl⟩; exact ⟨t, ht, hp⟩
  rw [e]; exact isClosedMap_snd_of_compactSpace _ c

/-- No boundary point is ever in the interior of the body. -/
theorem nonneg_of_frontier {F : ℝ → X → ℝ} (h : ∀ t, Continuous (F t)) {p : X} (hp : p ∈ frontier (swept F))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ F t p := by
  by_contra hn
  have o : IsOpen {q | F t q < 0} := isOpen_lt (h t) continuous_const
  exact hp.2 (mem_interior.2 ⟨_, fun q hq => ⟨t, ht, le_of_lt hq⟩, o, not_le.1 hn⟩)

/-- The boundary lies on the body's initial position, on its final position, or where it moves tangentially to
itself. -/
theorem wall_or_end {F : ℝ → X → ℝ} (h : Continuous fun x : ℝ × X => F x.1 x.2) {p : X}
    (hp : p ∈ frontier (swept F)) :
    F 0 p = 0 ∨ F 1 p = 0 ∨ ∃ t ∈ Set.Ioo (0 : ℝ) 1, F t p = 0 ∧ deriv (fun s => F s p) t = 0 := by
  have one : ∀ t, Continuous (F t) := fun t => h.comp (continuous_const.prodMk continuous_id)
  have pos := fun {t : ℝ} => nonneg_of_frontier one hp (t := t)
  obtain ⟨t, ht, le⟩ := (isClosed_swept h).frontier_subset hp
  have zero : F t p = 0 := le_antisymm le (pos ht)
  rcases eq_or_lt_of_le ht.1 with rfl | a
  · exact Or.inl zero
  rcases eq_or_lt_of_le ht.2 with rfl | b
  · exact Or.inr (Or.inl zero)
  refine Or.inr (Or.inr ⟨t, ⟨a, b⟩, zero, IsLocalMin.deriv_eq_zero ?_⟩)
  filter_upwards [Ioo_mem_nhds a b] with s hs
  rw [zero]; exact pos ⟨hs.1.le, hs.2.le⟩

/-- A function that is zero and increasing was negative just before. -/
theorem neg_before {f : ℝ → ℝ} {t a : ℝ} (h : HasDerivAt f a t) (zero : f t = 0) (ha : 0 < a) :
    ∀ᶠ s in nhdsWithin t (Set.Iio t), f s < 0 := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono t (show Set.Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs))
  filter_upwards [this.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with s hs lt
  have : 0 < (f s - f t) / (s - t) := by simpa [slope_def_field] using hs
  have neg : s - t < 0 := sub_neg.2 lt
  rw [zero, sub_zero] at this
  by_contra hn
  exact absurd this (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) neg.le))

/-- Consider an edge of a body that is the set where two functions are both nonpositive. If the point enters the body
in neither time direction, then zero lies between the two rates, endpoints included. A test that requires one positive
and one negative rate misses the remaining cases. -/
theorem edge {f g : ℝ → ℝ} {t a b : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (f0 : f t = 0) (g0 : g t = 0)
    (out : ∀ᶠ s in nhds t, 0 ≤ max (f s) (g s)) : a * b ≤ 0 := by
  have before : ∀ {f g : ℝ → ℝ} {a b t : ℝ}, HasDerivAt f a t → HasDerivAt g b t → f t = 0 → g t = 0 →
      (∀ᶠ s in nhds t, 0 ≤ max (f s) (g s)) → ¬(0 < a ∧ 0 < b) := by
    rintro f g a b t hf hg f0 g0 out ⟨ha, hb⟩
    obtain ⟨s, x, y, z⟩ := ((neg_before hf f0 ha).and ((neg_before hg g0 hb).and (out.filter_mono nhdsWithin_le_nhds))).exists
    exact absurd z (not_le.2 (max_lt x y))
  by_contra hn
  rcases mul_pos_iff.1 (not_le.1 hn) with h | h
  · exact before hf hg f0 g0 out h
  · -- We run the same argument with time reversed.
    have f' : HasDerivAt (fun s => f (-s)) (-a) (-t) := by
      have := HasDerivAt.comp (-t) (h₂ := f) (h₂' := a) (by rwa [neg_neg]) (hasDerivAt_neg (-t))
      rw [mul_neg, mul_one] at this; exact this
    have g' : HasDerivAt (fun s => g (-s)) (-b) (-t) := by
      have := HasDerivAt.comp (-t) (h₂ := g) (h₂' := b) (by rwa [neg_neg]) (hasDerivAt_neg (-t))
      rw [mul_neg, mul_one] at this; exact this
    refine before f' g' (by simpa) (by simpa) ?_ ⟨neg_pos.2 h.1, neg_pos.2 h.2⟩
    have : Filter.Tendsto (fun s : ℝ => -s) (nhds (-t)) (nhds t) := by simpa using (continuous_neg (G := ℝ)).tendsto (-t)
    exact this.eventually out

/-- The rate for a body with function `f`, when the fixed point `p` is at `q t` in the body's frame, is the
derivative of `f` along the point's velocity as seen from the body. For a rigid motion, that velocity combines the
rotation and the translation, reversed. -/
theorem rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {q : ℝ → E} {t : ℝ}
    {n v : E} (hf : HasGradientAt f n (q t)) (hq : HasDerivAt q v t) : HasDerivAt (fun s => f (q s)) (inner ℝ n v) t := by
  have := hf.hasFDerivAt.comp_hasDerivAt t hq
  rw [InnerProductSpace.toDual_apply_apply] at this; exact this

end Sweep
