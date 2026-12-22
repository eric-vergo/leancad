import Proofs.ZeroSet

/-!
# Three families of regular closed sets

In this file we prove that three families of sets, which are the shapes of the kernel's round
primitives, are regular closed: each is the closure of its interior.

A truncated cone between two points, `taper p q r s`, and the points common to the balls of one
radius about the points of a set are closed and convex, and a closed convex set with an interior
point is the closure of its interior. The points at most `r` from a set, of which a ring is one, are
the closure of the points nearer than `r`.

## Main definitions

* `LeanKernel.taper p q r s`: the truncated cone from `p`, with radius `r`, to `q`, with radius `s`.

## Main statements

* `LeanKernel.convex_taper`, `LeanKernel.isClosed_taper`, `LeanKernel.closure_interior_taper`: a
  truncated cone is convex, closed and regular closed.
* `closure_interior_cthickening`: the points at most `r` from a set are a regular closed set.
* `closure_interior_biInter_closedBall`: the points common to the balls of radius `r` about points
  that are all nearer than `r` to one point are a regular closed set.
* `LeanKernel.forall_dist_le_iff`: the points at most `r` from every point of a circle, by two
  inequalities.

## Tags

regular closed set, truncated cone, cylinder, torus, lemon, convex set, thickening
-/

open Set

namespace LeanKernel

section Taper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points whose foot on the line from `p` to `q` lies between them, at a fraction `t` of the
way, and that are at most `r + t (s - r)` from that foot: a truncated cone, or a cylinder where `r`
and `s` are equal. -/
def taper (p q : E) (r s : ℝ) : Set E := {x | ∃ t ∈ Icc (0 : ℝ) 1,
  inner ℝ (x - (p + t • (q - p))) (q - p) = 0 ∧ dist x (p + t • (q - p)) ≤ r + t * (s - r)}

/-- A truncated cone is convex. -/
theorem convex_taper (p q : E) (r s : ℝ) : Convex ℝ (taper p q r s) := by
  rintro x ⟨t, ht, hx, hd⟩ y ⟨u, hu, hy, he⟩ a b ha hb hab
  have e : a • x + b • y - (p + (a * t + b * u) • (q - p)) =
      a • (x - (p + t • (q - p))) + b • (y - (p + u • (q - p))) := by
    obtain rfl : b = 1 - a := by linarith
    module
  refine ⟨a * t + b * u, convex_Icc (0 : ℝ) 1 ht hu ha hb hab, ?_, ?_⟩
  · rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, mul_zero, mul_zero,
      add_zero]
  · rw [dist_eq_norm] at hd he ⊢
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc a * ‖x - (p + t • (q - p))‖ + b * ‖y - (p + u • (q - p))‖
        ≤ a * (r + t * (s - r)) + b * (r + u * (s - r)) := by gcongr
      _ = r + (a * t + b * u) * (s - r) := by
        obtain rfl : b = 1 - a := by linarith
        ring

/-- The fraction of the way from `p` to `q` at which the foot of a point lies. -/
theorem taper_eq {p q : E} (h : p ≠ q) (r s : ℝ) : taper p q r s =
    {x | (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 ∈ Icc (0 : ℝ) 1) ∧
      dist x (p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)) ≤
        r + inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 * (s - r)} := by
  have n : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  have k : ∀ (x : E) (t : ℝ), inner ℝ (x - (p + t • (q - p))) (q - p) = 0 ↔
      inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 = t := fun x t => by
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_eq_zero,
      div_eq_iff n]
  ext x
  simp only [taper, mem_ofPred_eq, k]
  constructor
  · rintro ⟨t, ht, rfl, hd⟩
    exact ⟨ht, hd⟩
  · rintro ⟨ht, hd⟩
    exact ⟨_, ht, rfl, hd⟩

/-- A truncated cone between two points is closed. -/
theorem isClosed_taper {p q : E} (h : p ≠ q) (r s : ℝ) : IsClosed (taper p q r s) := by
  rw [taper_eq h]
  have cf : Continuous fun x : E => inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 := by fun_prop
  have cd : Continuous fun x : E =>
      dist x (p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)) := by fun_prop
  have cr : Continuous fun x : E => r + inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 * (s - r) := by
    fun_prop
  exact (isClosed_Icc.preimage cf).inter (isClosed_le cd cr)

/-- A truncated cone between two points, whose radii have a positive sum, is regular closed. -/
theorem closure_interior_taper {p q : E} (h : p ≠ q) {r s : ℝ} (hrs : 0 < r + s) :
    closure (interior (taper p q r s)) = taper p q r s := by
  have n : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  have cf : Continuous fun x : E => inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 := by fun_prop
  have cd : Continuous fun x : E =>
      dist x (p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)) := by fun_prop
  have cr : Continuous fun x : E => r + inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 * (s - r) := by
    fun_prop
  have hi : (interior (taper p q r s)).Nonempty := by
    refine ⟨p + (1 / 2 : ℝ) • (q - p), interior_maximal ?_
      ((isOpen_Ioo (a := 0) (b := 1) |>.preimage cf).inter (isOpen_lt cd cr)) ?_⟩
    · rw [taper_eq h]
      exact fun x hx => ⟨Ioo_subset_Icc_self hx.1, le_of_lt hx.2⟩
    · have e : inner ℝ (p + (1 / 2 : ℝ) • (q - p) - p) (q - p) / ‖q - p‖ ^ 2 = 1 / 2 := by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          mul_div_assoc, div_self n, mul_one]
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, e]
        norm_num
      · rw [mem_ofPred_eq, e, dist_self]
        linarith
  rw [(convex_taper p q r s).closure_interior_eq_closure_of_nonempty_interior hi,
    (isClosed_taper h r s).closure_eq]

end Taper

end LeanKernel

/-! ### Thickenings and intersections of balls -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points at most `r` from a set, for a positive `r`, are a regular closed set. -/
theorem closure_interior_cthickening {r : ℝ} (hr : 0 < r) (C : Set E) :
    closure (interior (Metric.cthickening r C)) = Metric.cthickening r C := by
  refine (closure_minimal interior_subset Metric.isClosed_cthickening).antisymm ?_
  rw [← closure_thickening hr]
  exact closure_mono (interior_maximal subset_closure Metric.isOpen_thickening)

/-- The points common to the closed balls of radius `r` about the points of a set `C` are a regular
closed set, where all of `C` lies within some `d < r` of one point. -/
theorem closure_interior_biInter_closedBall {r d : ℝ} (hd : d < r) {C : Set E} {c : E}
    (hC : ∀ y ∈ C, dist c y ≤ d) :
    closure (interior (⋂ y ∈ C, Metric.closedBall y r)) = ⋂ y ∈ C, Metric.closedBall y r := by
  have hi : (interior (⋂ y ∈ C, Metric.closedBall y r)).Nonempty := by
    refine ⟨c, interior_maximal (subset_iInter₂ fun y hy x hx => ?_) Metric.isOpen_ball
      (Metric.mem_ball_self (sub_pos.2 hd))⟩
    have h1 := Metric.mem_ball.1 hx
    have h2 := dist_triangle x c y
    have h3 := hC y hy
    exact Metric.mem_closedBall.2 (by linarith)
  have hc : Convex ℝ (⋂ y ∈ C, Metric.closedBall y r) :=
    convex_iInter₂ fun y _ => convex_closedBall y r
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi,
    (isClosed_biInter fun _ _ => Metric.isClosed_closedBall).closure_eq]

end Tube

namespace LeanKernel

section Lemon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `R` be negative and `r` not. A point `w` is at most `r` from every point `R u` of the circle
of radius `|R|` square to `a` just where `k = |w|² + R² - r²` is not positive and
`4 R² ρ² ≤ k²`, for the distance `ρ` of `w` from the axis along `a`. The furthest point of the
circle from `w` is the one opposite to it. -/
theorem forall_dist_le_iff {a w : E} {R r : ℝ} (ha : a ≠ 0) (hR : R < 0) (hr : 0 ≤ r)
    (hu : ∃ u : E, inner ℝ u a = 0 ∧ ‖u‖ = 1) :
    (∀ u : E, inner ℝ u a = 0 → ‖u‖ = 1 → dist w (R • u) ≤ r) ↔
      ‖w‖ ^ 2 + (R ^ 2 - r ^ 2) ≤ 0 ∧ 4 * R ^ 2 * (‖w‖ ^ 2 - inner ℝ a w ^ 2 / ‖a‖ ^ 2) ≤
        (‖w‖ ^ 2 + (R ^ 2 - r ^ 2)) ^ 2 := by
  have n : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  obtain ⟨v, hv⟩ : ∃ v, v = w - (inner ℝ a w / ‖a‖ ^ 2) • a := ⟨_, rfl⟩
  have va : inner ℝ v a = 0 := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm,
      div_mul_cancel₀ _ n, sub_self]
  have vv : ‖v‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ a w ^ 2 / ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show inner ℝ v v = inner ℝ v w by
      nth_rw 2 [hv]
      rw [inner_sub_right, real_inner_smul_right, va, mul_zero, sub_zero], hv, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have wu : ∀ u : E, inner ℝ u a = 0 → inner ℝ w u = inner ℝ v u := fun u h => by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_comm u a, h, mul_zero, sub_zero]
  have d : ∀ u : E, inner ℝ u a = 0 → ‖u‖ = 1 →
      (dist w (R • u) ≤ r ↔ ‖w‖ ^ 2 + (R ^ 2 - r ^ 2) ≤ 2 * R * inner ℝ v u) := fun u h h1 => by
    rw [← sq_le_sq₀ dist_nonneg hr, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, wu u h,
      norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]
    constructor <;> intro <;> linarith
  rw [← vv]
  have key : (∀ u : E, inner ℝ u a = 0 → ‖u‖ = 1 → dist w (R • u) ≤ r) ↔
      ‖w‖ ^ 2 + (R ^ 2 - r ^ 2) ≤ 2 * R * ‖v‖ := by
    constructor
    · intro h
      rcases eq_or_ne v 0 with e | e
      · obtain ⟨u, h0, h1⟩ := hu
        have := (d u h0 h1).1 (h u h0 h1)
        rwa [e, inner_zero_left, mul_zero, ← mul_zero (2 * R), ← norm_zero (E := E), ← e] at this
      · have p : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 e
        have h0 : inner ℝ (‖v‖⁻¹ • v) a = 0 := by rw [real_inner_smul_left, va, mul_zero]
        have h1 : ‖(‖v‖⁻¹ • v)‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p]
        have := (d _ h0 h1).1 (h _ h0 h1)
        have e' : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by rw [sq, inv_mul_cancel_left₀ p]
        rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, e'] at this
    · intro h u h0 h1
      rw [d u h0 h1]
      have := real_inner_le_norm v u
      rw [h1, mul_one] at this
      nlinarith
  rw [key]
  have p := norm_nonneg v
  constructor
  · intro h
    have m : 2 * R * ‖v‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) p
    refine ⟨h.trans m, ?_⟩
    calc 4 * R ^ 2 * ‖v‖ ^ 2 = (2 * R * ‖v‖) ^ 2 := by ring
      _ ≤ _ := sq_le_sq.2 (by rw [abs_of_nonpos m, abs_of_nonpos (h.trans m)]; linarith)
  · rintro ⟨h0, h⟩
    have := sq_le_sq.1 (show (2 * R * ‖v‖) ^ 2 ≤ (‖w‖ ^ 2 + (R ^ 2 - r ^ 2)) ^ 2 by linarith)
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos h0] at this
    linarith

end Lemon

end LeanKernel
