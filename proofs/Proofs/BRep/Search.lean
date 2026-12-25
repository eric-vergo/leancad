import Mathlib.Analysis.Calculus.MeanValue
import Proofs.BRep.Family

/-!
# The bisection search

In this file we define the bisection search and prove that it finds every intersection.

The patches of two surfaces are bisected together. A pair is discarded only when a bound shows
that it contains no intersection, so every intersection lies in a pair the search keeps. None is
missed by falling between the points of a grid.

## Main definitions

* `BRep.Bare g x`: at no instant is `x` strictly inside the solid.
* `BRep.search`: the bisection search.
* `BRep.twice σ A B`: the pairs of parameters in `A` and `B` that the surface `σ` maps to the same
  point.

## Main statements

* `BRep.search_complete`: the search loses nothing.
* `BRep.crossings_found`: every intersection of two surfaces is found.
* `BRep.injOn_of_slope_near`: a patch whose derivative stays close to one linear map does not
  intersect itself.

## Implementation notes

This file was ported from the kernel's own library (`cadrs/lean`, library `Sweep`) and restated
with this library's definitions.

## Tags

bisection, subdivision, surface intersection, self-intersection, completeness
-/

namespace BRep

open Set

variable {B X : Type*}

/-- A point `x` is bare when at no instant is it strictly inside the solid. -/
def Bare {E T : Type*} (g : E → T → ℝ) (x : E) : Prop := ∀ t, 0 ≤ g x t

theorem not_bare_iff {E T : Type*} {g : E → T → ℝ} {x : E} : ¬ Bare g x ↔ x ∈ buried g := by
  simp [Bare, buried]

/-- A ball whose centre is farther outside the solid at every instant than the ball's radius
contains no point of the sweep. -/
theorem closedBall_disjoint_swept {E T : Type*} [PseudoMetricSpace E] {g : E → T → ℝ}
    {K : NNReal} (hg : ∀ t, LipschitzWith K fun x => g x t) {c : E} {r : ℝ}
    (h : ∀ t, K * r < g c t) : Disjoint (Metric.closedBall c r) (swept g) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨t, ht⟩
  have h1 := (hg t).dist_le_mul x c
  rw [Real.dist_eq] at h1
  have h2 : (K : ℝ) * dist x c ≤ K * r :=
    mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.coe_nonneg
  have h3 := (abs_le.mp h1).1
  have h4 := h t
  linarith

/-- A ball whose centre is, at some instant, deeper inside the solid than the ball's radius
is buried entirely. -/
theorem closedBall_subset_buried {E T : Type*} [PseudoMetricSpace E] {g : E → T → ℝ}
    {K : NNReal} (hg : ∀ t, LipschitzWith K fun x => g x t) {c : E} {r : ℝ} {t : T}
    (h : g c t < -(K * r)) : Metric.closedBall c r ⊆ buried g := by
  intro x hx
  have h1 := (hg t).dist_le_mul x c
  rw [Real.dist_eq] at h1
  have h2 : (K : ℝ) * dist x c ≤ K * r :=
    mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.coe_nonneg
  have h3 := (abs_le.mp h1).2
  exact ⟨t, by linarith⟩

/-- The bisection search. A box that the bound rules out is dropped, a box that is small enough
is kept, and any other box is split and its parts are searched, to depth `n` at most. -/
def search (clear small : B → Bool) (split : B → List B) : ℕ → B → List B
  | 0, b => [b]
  | n + 1, b =>
    if clear b then []
    else if small b then [b]
    else (split b).flatMap (search clear small split n)

/-- The search loses nothing. Every sought point in a box lies in one of the boxes the search
keeps, provided the bound rules out only boxes that contain none, and a box's parts cover
everything the box contains. -/
theorem search_complete {clear small : B → Bool} {split : B → List B} (pts : B → Set X)
    (S : Set X) (hclear : ∀ b, clear b = true → Disjoint (pts b) S)
    (hsplit : ∀ b, pts b ∩ S ⊆ ⋃ c ∈ split b, pts c) :
    ∀ (n : ℕ) (b : B), pts b ∩ S ⊆ ⋃ c ∈ search clear small split n b, pts c := by
  intro n
  induction n with
  | zero =>
    intro b x hx
    exact mem_iUnion₂.mpr ⟨b, by simp [search], hx.1⟩
  | succ n ih =>
    intro b x hx
    rw [search]
    split_ifs with h1 h2
    · exact absurd hx.2 (Set.disjoint_left.mp (hclear b h1) hx.1)
    · exact mem_iUnion₂.mpr ⟨b, by simp, hx.1⟩
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hsplit b hx)
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (ih c ⟨hxc, hx.2⟩)
      exact mem_iUnion₂.mpr ⟨d, List.mem_flatMap.mpr ⟨c, hc, hd⟩, hxd⟩

/-- The boxes the search keeps lie within the box it was given. -/
theorem search_subset {clear small : B → Bool} {split : B → List B} (pts : B → Set X)
    (hsub : ∀ b, ∀ c ∈ split b, pts c ⊆ pts b) :
    ∀ (n : ℕ) (b : B), ∀ c ∈ search clear small split n b, pts c ⊆ pts b := by
  intro n
  induction n with
  | zero =>
    intro b c hc
    simp only [search, List.mem_singleton] at hc
    rw [hc]
  | succ n ih =>
    intro b c hc
    rw [search] at hc
    split_ifs at hc with h1 h2
    · simp at hc
    · simp only [List.mem_singleton] at hc
      rw [hc]
    · obtain ⟨d, hd, hcd⟩ := List.mem_flatMap.mp hc
      exact (ih d c hcd).trans (hsub b d hd)

/-- The common points of two patches are covered by the pairs of their parts. -/
theorem pair_split {P : B → Set X} {a b : B} {ka kb : List B} (ha : P a ⊆ ⋃ c ∈ ka, P c)
    (hb : P b ⊆ ⋃ c ∈ kb, P c) : P a ∩ P b ⊆ ⋃ c ∈ ka ×ˢ kb, P c.1 ∩ P c.2 := by
  rintro x ⟨hxa, hxb⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (ha hxa)
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hb hxb)
  exact mem_iUnion₂.mpr ⟨(c, d), List.pair_mem_product.mpr ⟨hc, hd⟩, hxc, hxd⟩

/-- When we bisect only one patch of a pair, the pair's common points are covered by that patch's
parts, each paired with the whole other patch. -/
theorem pair_split_left {P : B → Set X} {a b : B} {ka : List B} (ha : P a ⊆ ⋃ c ∈ ka, P c) :
    P a ∩ P b ⊆ ⋃ c ∈ ka, P c ∩ P b := by
  rintro x ⟨hxa, hxb⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (ha hxa)
  exact mem_iUnion₂.mpr ⟨c, hc, hxc, hxb⟩

/-- Every intersection is found. Suppose the patches of two surfaces are searched together, and
each pair is split into the pairs of its patches' parts. Then every bare point the two patches
share lies in a pair the search keeps, provided a pair is ruled out only if it shares no bare
point. -/
theorem crossings_found {P : B → Set X} {S : Set X} {clear small : B × B → Bool}
    {kids : B → List B} (hclear : ∀ c, clear c = true → Disjoint (P c.1 ∩ P c.2) S)
    (hkids : ∀ b, P b ⊆ ⋃ c ∈ kids b, P c) (n : ℕ) (a b : B) :
    P a ∩ P b ∩ S ⊆ ⋃ c ∈ search clear small (fun c => kids c.1 ×ˢ kids c.2) n (a, b),
      P c.1 ∩ P c.2 :=
  search_complete (fun c : B × B => P c.1 ∩ P c.2) S hclear
    (fun c => inter_subset_left.trans (pair_split (hkids c.1) (hkids c.2))) n (a, b)

/-- Disjoint boxes contain no common point. This is the first bound by which a pair is ruled
out. -/
theorem disjoint_of_boxes {P : B → Set X} {box : B → Set X} (hbox : ∀ b, P b ⊆ box b)
    {a b : B} (h : Disjoint (box a) (box b)) (S : Set X) : Disjoint (P a ∩ P b) S :=
  Set.disjoint_left.mpr fun _ hx _ =>
    Set.disjoint_left.mp h (hbox a hx.1) (hbox b hx.2)

/-- A patch inside a ball that is entirely buried contains no bare point. This is the bound that
restricts the search to the visible creases. -/
theorem disjoint_of_buried {T : Type*} [PseudoMetricSpace X] {g : X → T → ℝ} {K : NNReal}
    (hg : ∀ t, LipschitzWith K fun x => g x t) {c : X} {r : ℝ} {t : T}
    (h : g c t < -(K * r)) {A : Set X} (hA : A ⊆ Metric.closedBall c r) (A' : Set X) :
    Disjoint (A ∩ A') {x | Bare g x} :=
  Set.disjoint_left.mpr fun _ hx hb =>
    not_bare_iff.mpr (closedBall_subset_buried hg h (hA hx.1)) hb

/-- A patch that does not intersect itself. A patch over a convex parameter domain is injective
when its derivative stays closer to one linear map than that map's least stretch. So the search
need not look for a self-intersection of the patch, nor for an intersection of two patches that
together make up such a domain. -/
theorem injOn_of_slope_near {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {σ : F → G} {σ' : F → F →L[ℝ] G} {D : Set F}
    (hD : Convex ℝ D) (hσ : ∀ q ∈ D, HasFDerivWithinAt σ (σ' q) D q) {L : F →L[ℝ] G}
    {m ε : ℝ} (hL : ∀ v, m * ‖v‖ ≤ ‖L v‖) (hε : ∀ q ∈ D, ‖σ' q - L‖ ≤ ε) (hlt : ε < m) :
    InjOn σ D := by
  intro p hp q hq hpq
  by_contra hne
  have h := hD.norm_image_sub_le_of_norm_hasFDerivWithin_le' hσ hε hp hq
  rw [hpq, sub_self, zero_sub, norm_neg] at h
  have hpos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have h1 := hL (q - p)
  have h2 := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-! ### A surface's self-intersections -/

/-- The pairs of distinct parameters, the first in `A` and the second in `B`, that the surface
`σ` maps to the same point. They describe where its patch over `A` intersects its patch over
`B`. -/
def twice {F : Type*} (σ : F → X) (A B : Set F) : Set (F × F) :=
  {p | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ σ p.1 = σ p.2}

/-- A patch's self-intersections are those of each of its two parts with itself, and those
between the two parts, in either order. -/
theorem twice_split {F : Type*} {σ : F → X} {A A₀ A₁ : Set F} (h : A ⊆ A₀ ∪ A₁) :
    twice σ A A ⊆
      twice σ A₀ A₀ ∪ twice σ A₁ A₁ ∪ twice σ A₀ A₁ ∪ Prod.swap '' twice σ A₀ A₁ := by
  rintro ⟨p, q⟩ ⟨hp, hq, hne, heq⟩
  rcases h hp with hp0 | hp1 <;> rcases h hq with hq0 | hq1
  · exact Or.inl (Or.inl (Or.inl ⟨hp0, hq0, hne, heq⟩))
  · exact Or.inl (Or.inr ⟨hp0, hq1, hne, heq⟩)
  · exact Or.inr ⟨(q, p), ⟨hq0, hp1, hne.symm, heq.symm⟩, rfl⟩
  · exact Or.inl (Or.inl (Or.inr ⟨hp1, hq1, hne, heq⟩))

/-- A patch on which the surface is injective does not intersect itself. -/
theorem twice_eq_empty_of_injOn {F : Type*} {σ : F → X} {A : Set F} (h : InjOn σ A) :
    twice σ A A = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hp, hq, hne, heq⟩
  exact hne (h hp hq heq)

end BRep
