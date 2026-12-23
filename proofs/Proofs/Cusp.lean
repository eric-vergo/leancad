import Proofs.EdgeCut

/-!
# What a round of a straight edge changes

In this file we say in coordinates which points of the corner between two flat faces no ball of a given radius inside
the corner reaches: they are before the plane through the two lines where the balls touch the faces, and further than
the radius from the line on which the centres of the balls that touch both faces lie.

## Main statements

* `LeanKernel.Spec.beside_mem_cusp`: the points that are changed.
* `LeanKernel.Spec.near_cusp`: near the edge, that is the whole corner.
* `LeanKernel.Spec.cusp_subset`: each of them is a limit of inner points of what is changed.

## Tags

fillet, rolling ball, corner
-/

open Metric Set Topology

namespace LeanKernel.Spec

variable {p q u₁ u₂ : Space} {C S l r : ℝ}

/-- The squared length of `a • u₁ + b • u₂`, where `u₁` and `u₂` are unit vectors with inner product `C`. -/
def crossSq (C a b : ℝ) : ℝ := a ^ 2 + b ^ 2 + 2 * C * a * b

theorem norm_beside_sub (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0) (n1 : ‖u₁‖ = 1) (n2 : ‖u₂‖ = 1)
    (hc : inner ℝ u₁ u₂ = C) (τ α β τ' α' β' : ℝ) :
    ‖beside p q u₁ u₂ τ α β - beside p q u₁ u₂ τ' α' β'‖ ^ 2 =
      (τ - τ') ^ 2 * ‖q - p‖ ^ 2 + crossSq C (α - α') (β - β') := by
  have e : beside p q u₁ u₂ τ α β - beside p q u₁ u₂ τ' α' β' =
      (τ - τ') • (q - p) + ((α - α') • u₁ + (β - β') • u₂) := by simp only [beside]; module
  rw [e, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, n1, n2, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, hc,
    real_inner_comm u₁ (q - p), real_inner_comm u₂ (q - p), h1, h2, crossSq]
  simp only [RCLike.conj_to_real, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- A ball about a point `γ` along the one face and `δ` along the other is in the corner just when neither is below
`l`, where the ball's radius is `l` times the sine of the corner's angle. -/
theorem closedBall_subset_corner (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (n1 : ‖u₁‖ = 1) (n2 : ‖u₂‖ = 1) (hc : inner ℝ u₁ u₂ = C) (S0 : 0 < S)
    (hS : S ^ 2 = 1 - C ^ 2) (l0 : 0 < l) {σ γ δ : ℝ} :
    closedBall (beside p q u₁ u₂ σ γ δ) (l * S) ⊆ corner p q u₁ u₂ ↔ l ≤ γ ∧ l ≤ δ := by
  obtain ⟨T, A, B, -, -, -, hz, hb⟩ := exists_coords ne h1 h2 li
  have r0 : 0 ≤ l * S := by positivity
  have dist : ∀ τ α β, beside p q u₁ u₂ τ α β ∈ closedBall (beside p q u₁ u₂ σ γ δ) (l * S) ↔
      (τ - σ) ^ 2 * ‖q - p‖ ^ 2 + crossSq C (α - γ) (β - δ) ≤ (l * S) ^ 2 := fun τ α β => by
    rw [mem_closedBall, dist_eq_norm, ← norm_beside_sub h1 h2 n1 n2 hc, sq_le_sq₀ (norm_nonneg _) r0]
  have coor : ∀ {τ α β}, beside p q u₁ u₂ τ α β ∈ corner p q u₁ u₂ → 0 ≤ α ∧ 0 ≤ β := by
    rintro τ α β ⟨τ', α', β', a, b, e⟩
    have e1 := (hb τ α β).2
    rw [e, (hb _ _ _).2.1, (hb _ _ _).2.2] at e1
    exact ⟨e1.1 ▸ a, e1.2 ▸ b⟩
  constructor
  · intro h
    constructor
    · have := (coor (h ((dist σ (γ - l) (δ + l * C)).2 (by
        rw [crossSq, mul_pow, hS]; apply le_of_eq; ring)))).1
      linarith
    · have := (coor (h ((dist σ (γ + l * C) (δ - l)).2 (by
        rw [crossSq, mul_pow, hS]; apply le_of_eq; ring)))).2
      linarith
  · rintro ⟨hγ, hδ⟩ z hzb
    rw [hz z] at hzb ⊢
    rw [dist, crossSq] at hzb
    have t0 : 0 ≤ (T z - σ) ^ 2 * ‖q - p‖ ^ 2 := by positivity
    have S2 : 0 < S ^ 2 := by positivity
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · have k : S ^ 2 * (A z - γ) ^ 2 ≤ S ^ 2 * l ^ 2 := by
        nlinarith [sq_nonneg (B z - δ + C * (A z - γ))]
      have := abs_le_of_sq_le_sq' (le_of_mul_le_mul_left k S2) l0.le
      linarith [this.1]
    · have k : S ^ 2 * (B z - δ) ^ 2 ≤ S ^ 2 * l ^ 2 := by
        nlinarith [sq_nonneg (A z - γ + C * (B z - δ))]
      have := abs_le_of_sq_le_sq' (le_of_mul_le_mul_left k S2) l0.le
      linarith [this.1]

/-- Past the line through the points where the circle touches, some circle in the corner reaches each point. -/
private theorem exists_reach {a b : ℝ} (C1 : C ≤ 1) (C0 : -1 ≤ C) (l0 : 0 < l) (ha : -l ≤ a) (hb : -l ≤ b)
    (h : l * (C - 1) ≤ a + b) : ∃ g d : ℝ, 0 ≤ g ∧ 0 ≤ d ∧ crossSq C (a - g) (b - d) ≤ l ^ 2 * (1 - C ^ 2) := by
  have k0 : 0 ≤ 1 - C ^ 2 := by nlinarith
  by_cases s : a + C * b ≤ 0
  · by_cases t : b + C * a ≤ 0
    · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
      have e : crossSq C (a - 0) (b - 0) = a * (a + C * b) + b * (b + C * a) := by rw [crossSq]; ring
      have h1 := mul_nonneg_of_nonpos_of_nonpos s (show -(a + l) ≤ 0 by linarith)
      have h2 := mul_nonneg_of_nonpos_of_nonpos t (show -(b + l) ≤ 0 by linarith)
      have h3 := mul_le_mul_of_nonneg_left h (mul_nonneg l0.le (show 0 ≤ 1 + C by linarith))
      rw [e]; nlinarith
    · push Not at t
      by_cases a0 : 0 ≤ a
      · by_cases b0 : 0 ≤ b
        · exact ⟨a, b, a0, b0, by rw [crossSq]; nlinarith [mul_nonneg (sq_nonneg l) k0]⟩
        · push Not at b0
          exfalso
          nlinarith [mul_nonneg a0 (show 0 ≤ 1 - C by linarith)]
      · refine ⟨0, b + C * a, le_rfl, t.le, ?_⟩
        have : a ^ 2 ≤ l ^ 2 := by nlinarith
        rw [crossSq]; nlinarith [mul_le_mul_of_nonneg_right this k0]
  · push Not at s
    by_cases b0 : 0 ≤ b
    · by_cases a0 : 0 ≤ a
      · exact ⟨a, b, a0, b0, by rw [crossSq]; nlinarith [mul_nonneg (sq_nonneg l) k0]⟩
      · push Not at a0
        have : a ^ 2 ≤ l ^ 2 := by nlinarith
        refine ⟨0, b + C * a, le_rfl, ?_, by rw [crossSq]; nlinarith [mul_le_mul_of_nonneg_right this k0]⟩
        by_contra t
        push Not at t
        nlinarith [mul_nonneg (neg_nonneg.2 a0.le) k0, mul_nonneg b0 k0, mul_nonneg b0 (show 0 ≤ 1 - C by linarith)]
    · push Not at b0
      refine ⟨a + C * b, 0, s.le, le_rfl, ?_⟩
      have : b ^ 2 ≤ l ^ 2 := by nlinarith
      rw [crossSq]; nlinarith [mul_le_mul_of_nonneg_right this k0]

/-- **What a round changes of the corner.** The circles in the corner's cross-section of radius `l` times the sine of
its angle touch the faces at `l (1 + C)` from the edge, and `l` along each face is the centre of the one that touches
both. -/
theorem beside_mem_cusp (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (n1 : ‖u₁‖ = 1) (n2 : ‖u₂‖ = 1) (hc : inner ℝ u₁ u₂ = C) (S0 : 0 < S)
    (hS : S ^ 2 = 1 - C ^ 2) (l0 : 0 < l) (τ α β : ℝ) :
    beside p q u₁ u₂ τ α β ∈ cusp (l * S) (corner p q u₁ u₂) ↔
      0 ≤ α ∧ 0 ≤ β ∧ α + β < l * (1 + C) ∧ (l * S) ^ 2 < crossSq C (α - l) (β - l) := by
  obtain ⟨T, A, B, -, -, -, hz, hb⟩ := exists_coords ne h1 h2 li
  have C1 : C ≤ 1 := by nlinarith
  have C0 : -1 ≤ C := by nlinarith
  have r0 : 0 ≤ l * S := by positivity
  have ball := fun {σ γ δ : ℝ} =>
    closedBall_subset_corner (σ := σ) (γ := γ) (δ := δ) ne h1 h2 li n1 n2 hc S0 hS l0
  have off : ∀ σ γ δ, beside p q u₁ u₂ τ α β ∉ closedBall (beside p q u₁ u₂ σ γ δ) (l * S) ↔
      (l * S) ^ 2 < (τ - σ) ^ 2 * ‖q - p‖ ^ 2 + crossSq C (α - γ) (β - δ) := fun σ γ δ => by
    rw [mem_closedBall, not_le, dist_eq_norm, ← norm_beside_sub h1 h2 n1 n2 hc, sq_lt_sq₀ r0 (norm_nonneg _)]
  constructor
  · rintro ⟨⟨τ', α', β', a, b, e⟩, k⟩
    have e1 := (hb τ α β).2
    rw [e, (hb _ _ _).2.1, (hb _ _ _).2.2] at e1
    obtain ⟨rfl, rfl⟩ := e1
    refine ⟨a, b, ?_, ?_⟩
    · by_contra h
      obtain ⟨g, d, g0, d0, m⟩ := exists_reach (a := α' - l) (b := β' - l) C1 C0 l0 (by linarith) (by linarith)
        (by linarith)
      refine (off τ (l + g) (l + d)).1 (k _ (ball.2 ⟨by linarith, by linarith⟩)) |>.not_ge ?_
      rw [show α' - (l + g) = α' - l - g by ring, show β' - (l + d) = β' - l - d by ring, mul_pow, hS]
      linarith
    · have := (off τ l l).1 (k _ (ball.2 ⟨le_rfl, le_rfl⟩))
      linarith
  · rintro ⟨a, b, k1, k2⟩
    refine ⟨⟨τ, α, β, a, b, rfl⟩, fun c hB => ?_⟩
    rw [hz c] at hB ⊢
    obtain ⟨g, d⟩ := ball.1 hB
    rw [off]
    have t0 : 0 ≤ (τ - T c) ^ 2 * ‖q - p‖ ^ 2 := by positivity
    have s : (α - l) + C * (β - l) ≤ 0 := by nlinarith
    have t : (β - l) + C * (α - l) ≤ 0 := by nlinarith
    have e : crossSq C (α - A c) (β - B c) = crossSq C (α - l) (β - l) -
        2 * ((A c - l) * ((α - l) + C * (β - l)) + (B c - l) * ((β - l) + C * (α - l))) +
          crossSq C (A c - l) (B c - l) := by simp only [crossSq]; ring
    have h3 := mul_nonneg (sub_nonneg.2 g) (neg_nonneg.2 s)
    have h4 := mul_nonneg (sub_nonneg.2 d) (neg_nonneg.2 t)
    have h5 : 0 ≤ crossSq C (A c - l) (B c - l) := by
      rw [crossSq]
      nlinarith [sq_nonneg (A c - l + C * (B c - l)), mul_nonneg (sq_nonneg (B c - l)) (sq_nonneg S)]
    rw [e]; linarith

/-- Each point that a round changes is a limit of inner points of what it changes. -/
theorem cusp_subset (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (n1 : ‖u₁‖ = 1) (n2 : ‖u₂‖ = 1) (hc : inner ℝ u₁ u₂ = C) (S0 : 0 < S)
    (hS : S ^ 2 = 1 - C ^ 2) (l0 : 0 < l) :
    cusp (l * S) (corner p q u₁ u₂) ⊆ closure (interior (cusp (l * S) (corner p q u₁ u₂))) := by
  obtain ⟨T, A, B, -, cA, cB, hz, hb⟩ := exists_coords ne h1 h2 li
  have C0 : -1 < C := by nlinarith
  have m0 : 0 < l * (1 + C) := mul_pos l0 (by linarith)
  have o : IsOpen {z | (l * S) ^ 2 < crossSq C (A z - l) (B z - l)} := by
    refine isOpen_lt continuous_const ?_
    simp only [crossSq]; fun_prop
  intro z hzc
  rw [hz z, beside_mem_cusp ne h1 h2 li n1 n2 hc S0 hS l0] at hzc
  obtain ⟨a, b, k1, k2⟩ := hzc
  have pr : z ∈ chamferPrism p q u₁ u₂ (l * (1 + C)) (l * (1 + C)) :=
    ⟨T z, A z, B z, a, b, by rw [← add_div, div_lt_one m0]; exact k1, hz z⟩
  refine closure_mono (interior_maximal ?_ (o.inter isOpen_interior))
    (o.inter_closure ⟨k2, chamferPrism_subset ne h1 h2 li m0 m0 pr⟩)
  rintro w ⟨hw, hw'⟩
  obtain ⟨τ, α, β, a, b, k, e⟩ := interior_subset hw'
  rw [mem_ofPred_eq, e, (hb _ _ _).2.1, (hb _ _ _).2.2] at hw
  rw [e, beside_mem_cusp ne h1 h2 li n1 n2 hc S0 hS l0]
  exact ⟨a, b, by rwa [← add_div, div_lt_one m0] at k, hw⟩

/-- Near a point of the edge, the corner is in what a round changes. -/
theorem near_cusp (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (n1 : ‖u₁‖ = 1) (n2 : ‖u₂‖ = 1) (hc : inner ℝ u₁ u₂ = C) (S0 : 0 < S)
    (hS : S ^ 2 = 1 - C ^ 2) (l0 : 0 < l) (τ : ℝ) :
    ∀ᶠ z in 𝓝 (beside p q u₁ u₂ τ 0 0), z ∈ corner p q u₁ u₂ → z ∈ cusp (l * S) (corner p q u₁ u₂) := by
  obtain ⟨T, A, B, -, cA, cB, hz, hb⟩ := exists_coords ne h1 h2 li
  have C0 : -1 < C := by nlinarith
  have m0 : 0 < l * (1 + C) := mul_pos l0 (by linarith)
  have o1 : ∀ᶠ z in 𝓝 (beside p q u₁ u₂ τ 0 0), A z + B z < l * (1 + C) :=
    (cA.add cB).continuousAt.eventually_lt continuousAt_const (by
      change A _ + B _ < _
      rw [(hb τ 0 0).2.1, (hb τ 0 0).2.2, add_zero]; exact m0)
  have o2 : ∀ᶠ z in 𝓝 (beside p q u₁ u₂ τ 0 0), (l * S) ^ 2 < crossSq C (A z - l) (B z - l) := by
    refine continuousAt_const.eventually_lt (Continuous.continuousAt (by simp only [crossSq]; fun_prop)) ?_
    rw [(hb τ 0 0).2.1, (hb τ 0 0).2.2, crossSq, mul_pow, hS]
    have : 0 < l ^ 2 * (1 + C) ^ 2 := by
      have : 0 < 1 + C := by linarith
      positivity
    nlinarith
  filter_upwards [o1, o2] with z k1 k2
  rintro ⟨τ', α, β, a, b, rfl⟩
  rw [(hb _ _ _).2.1, (hb _ _ _).2.2] at k1 k2
  exact (beside_mem_cusp ne h1 h2 li n1 n2 hc S0 hS l0 _ _ _).2 ⟨a, b, k1, k2⟩

/-- The segment between the two points where the circle touches the faces is in it. -/
theorem chord_le (hS : S ^ 2 = 1 - C ^ 2) (l0 : 0 < l) {a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ l * (1 + C) - a) :
    crossSq C (a - l) (l * (1 + C) - a - l) ≤ (l * S) ^ 2 := by
  have C1 : 0 ≤ 1 - C := by nlinarith [sq_nonneg S]
  rw [crossSq, mul_pow, hS]
  nlinarith [mul_nonneg (mul_nonneg ha hb) C1]

end LeanKernel.Spec
