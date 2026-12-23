import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# Fillets as point sets

In this file we describe fillets as point sets: what a rolling ball fills in or cuts away, for any solid, and where
the ball sits.

The kernel finds a fillet by offsetting both surfaces by the radius along their normals, intersecting the offsets to
get the ball's centre, and going back along the normals to the contact points (`LeanKernel/Roll.lean`). This file
proves, for solids of any shape, that this is where a ball rolling against the solid has to be.

## Main definitions

* `Fillet.Free r K c`: a ball of radius `r` centred at `c` fits outside the solid `K`.
* `Fillet.filled r K`: the solid `K` with its concave corners filled.
* `Fillet.rounded r K`: the solid `K` with its convex edges rounded.

## Main statements

* `Fillet.mem_rounded`: the rounded solid is the union of the balls of radius `r` that lie inside it.
* `Fillet.filled_filled`, `Fillet.rounded_rounded`: filling and rounding are idempotent.
* `Fillet.free_union`: a ball fits outside a union exactly when it fits outside each part.
* `Fillet.centre_of_touch`: a ball touching a solid has its centre one radius along the surface normal.
* `Fillet.centre_on_both`: a ball touching two bodies has its centre where the two offset surfaces intersect.
* `Fillet.centre_between_planes`: the centre of the ball between two planar faces.

## Tags

fillet, rolling ball, offset surface, morphological closing, morphological opening
-/

namespace Fillet

open Set Metric Filter Topology
open scoped RealInnerProductSpace

section Sets
variable {X : Type*} [PseudoMetricSpace X] {r : ℝ} {K L : Set X} {c x : X}

/-- A ball of radius `r` centred at `c` fits outside the solid `K`, that is, no point of `K` is inside the ball. -/
def Free (r : ℝ) (K : Set X) (c : X) : Prop := ∀ y ∈ K, r ≤ dist y c

/-- The solid `K` with its concave corners filled. It consists of every point that no ball of radius `r` outside `K`
reaches. -/
def filled (r : ℝ) (K : Set X) : Set X := {x | ∀ c, Free r K c → r ≤ dist x c}

/-- The solid `K` with its convex edges rounded. It consists of every point reached by balls of radius `r` inside `K`,
and it is the fill of the complement. -/
def rounded (r : ℝ) (K : Set X) : Set X := (filled r Kᶜ)ᶜ

/-- The rounded solid is the union of the balls of that radius that lie inside it. -/
theorem mem_rounded : x ∈ rounded r K ↔ ∃ c, ball c r ⊆ K ∧ x ∈ ball c r := by
  have key : ∀ c, Free r Kᶜ c ↔ ball c r ⊆ K := fun c =>
    ⟨fun h y hy => by_contra fun hk => absurd (h y hk) (not_le.2 hy), fun h y hy => not_lt.1 fun hd => hy (h hd)⟩
  simp only [rounded, filled, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, key, mem_ball, exists_prop]

/-- Filling only adds points. -/
theorem subset_filled : K ⊆ filled r K := fun _ hx _ hc => hc _ hx

/-- Rounding only takes points away. -/
theorem rounded_subset : rounded r K ⊆ K := fun _ hx => let ⟨_, h, hc⟩ := mem_rounded.1 hx; h hc

theorem filled_mono (h : K ⊆ L) : filled r K ⊆ filled r L := fun _ hx c hc => hx c fun y hy => hc y (h hy)

/-- A ball fits outside the filled solid exactly when it fits outside the solid. -/
theorem free_filled : Free r (filled r K) c ↔ Free r K c :=
  ⟨fun h y hy => h y (subset_filled hy), fun h _ hy => hy c h⟩

/-- Filling is idempotent: after one fill there is nothing left to fill. -/
theorem filled_filled : filled r (filled r K) = filled r K := by
  ext x; exact forall_congr' fun c => by rw [free_filled]

/-- Rounding is idempotent: after one rounding there is nothing left to round. -/
theorem rounded_rounded : rounded r (rounded r K) = rounded r K := by
  simp only [rounded, compl_compl, filled_filled]

/-- A filled solid is closed: it contains its boundary. -/
theorem isClosed_filled : IsClosed (filled r K) := by
  simp only [filled, ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

/-- A ball fits outside the union of two bodies exactly when it fits outside each, so the corner between them can be
determined from each body separately, as the kernel does. -/
theorem free_union : Free r (K ∪ L) c ↔ Free r K c ∧ Free r L c := by
  simp only [Free, mem_union, or_imp, forall_and]

end Sets

section Contact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} {K L : Set E} {c y z n m : E}

/-- A direction `w` that makes no acute angle with any direction into a half-space is perpendicular to its boundary,
pointing outward. -/
theorem square_of_ways {w : E} (hn : n ≠ 0) (h : ∀ d : E, ⟪n, d⟫ < 0 → ⟪w, d⟫ ≤ 0) : w = (‖w‖ / ‖n‖) • n := by
  have hn0 : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hnn : ⟪n, n⟫ = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  set k := ⟪n, w⟫ / ‖n‖ ^ 2 with hk
  set p := w - k • n with hp
  have hnp : ⟪n, p⟫ = 0 := by
    rw [hp, inner_sub_right, inner_smul_right, hnn, hk]; field_simp; ring
  have hwn : 0 ≤ ⟪w, n⟫ := by
    have := h (-n) (by rw [inner_neg_right, hnn]; nlinarith [pow_pos hn0 2])
    rw [inner_neg_right] at this; linarith
  -- We tilt the tangent direction slightly into the half-space, by as little as we like.
  have hwp : ⟪w, p⟫ ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have hd := h (p - (e / (⟪w, n⟫ + 1)) • n) (by
      rw [inner_sub_right, inner_smul_right, hnp, hnn]
      have : 0 < e / (⟪w, n⟫ + 1) * ‖n‖ ^ 2 := by positivity
      linarith)
    rw [inner_sub_right, inner_smul_right] at hd
    have : e / (⟪w, n⟫ + 1) * ⟪w, n⟫ ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hw : w = p + k • n := by rw [hp]; abel
  have hp0 : p = 0 := by
    have : ⟪w, p⟫ = ‖p‖ ^ 2 := by
      rw [hw, inner_add_left, inner_smul_left, hnp, real_inner_self_eq_norm_sq]; simp
    have : ‖p‖ ^ 2 ≤ 0 := this ▸ hwp
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (le_antisymm this (sq_nonneg _)))
  have hk0 : 0 ≤ k := by rw [hk, real_inner_comm]; positivity
  rw [hp0, zero_add] at hw
  have : ‖w‖ = k * ‖n‖ := by rw [hw, norm_smul, Real.norm_of_nonneg hk0]
  rw [this, mul_div_assoc, div_self hn0.ne', mul_one]; exact hw

/-- Where the ball sits. Let the solid be where `g ≤ 0`, so that its surface is `g = 0`. A ball that fits outside
the solid and touches it at a point where the surface has normal `n` has its centre one radius along that normal, on
the surface offset by the radius. -/
theorem centre_of_touch {g : E → ℝ} (hr : 0 ≤ r) (hfree : Free r K c) (hy : dist y c = r) (hg : g y = 0)
    (hgrad : HasFDerivAt g (innerSL ℝ n) y) (hK : ∀ᶠ z in 𝓝 y, g z ≤ 0 → z ∈ K) (hn : n ≠ 0) :
    c = y + (r / ‖n‖) • n := by
  have hw : ‖c - y‖ = r := by rw [← hy, dist_eq_norm, norm_sub_rev]
  have := square_of_ways (w := c - y) hn fun d hd => by
    -- Moving a short way along `d` into the solid brings us no closer to the centre.
    have hline : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
    have hgd : HasDerivAt (fun t : ℝ => g (y + t • d)) ⟪n, d⟫ 0 := by
      have h0 : HasFDerivAt g (innerSL ℝ n) (y + (0 : ℝ) • d) := by simpa using hgrad
      have h1 := h0.comp_hasDerivAt (0 : ℝ) hline
      rw [innerSL_apply_apply] at h1
      exact h1
    have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (y + t • d) < 0 := by
      have := (hasDerivAt_iff_tendsto_slope_zero.1 hgd).mono_left (nhdsWithin_mono (0 : ℝ) (t := {0}ᶜ) fun t (ht : t ∈ Ioi (0 : ℝ)) => (ne_of_gt ht : t ≠ 0))
      filter_upwards [this.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with t ht htp
      have htp : 0 < t := htp
      simp only [zero_add, zero_smul, add_zero, hg, sub_zero, smul_eq_mul] at ht
      by_contra hc
      exact absurd ht (not_lt.2 (mul_nonneg (inv_nonneg.2 htp.le) (not_lt.1 hc)))
    have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • d ∈ K := by
      have ht : Tendsto (fun t : ℝ => y + t • d) (𝓝[>] 0) (𝓝 y) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually hK, hneg] with t h1 h2 using h1 h2.le
    have hfar : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * ⟪c - y, d⟫ ≤ t * ‖d‖ ^ 2 := by
      filter_upwards [hin, self_mem_nhdsWithin] with t h1 htp
      have htp : 0 < t := htp
      have h2 := hfree _ h1
      rw [dist_eq_norm] at h2
      have h3 : r ^ 2 ≤ ‖t • d - (c - y)‖ ^ 2 := by
        have : y + t • d - c = t • d - (c - y) := by abel
        rw [← this]; exact pow_le_pow_left₀ hr h2 2
      rw [norm_sub_sq_real, hw, inner_smul_left, norm_smul, Real.norm_of_nonneg htp.le] at h3
      have h4 : t * (2 * ⟪c - y, d⟫) ≤ t * (t * ‖d‖ ^ 2) := by
        have : ⟪d, c - y⟫ = ⟪c - y, d⟫ := real_inner_comm _ _
        simp only [this, conj_trivial] at h3; nlinarith
      exact le_of_mul_le_mul_left h4 htp
    have hlim : Tendsto (fun t : ℝ => t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t * ‖d‖ ^ 2) (𝓝 0) (𝓝 (0 * ‖d‖ ^ 2)) := tendsto_id.mul_const _
      simpa using this.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim hfar
    linarith
  rw [hw] at this
  rw [← this]; abel

/-- The clock rule. A ball that fits outside two bodies and touches both has its centre where the two surfaces, each
offset by the radius along its normal, intersect. -/
theorem centre_on_both {g h : E → ℝ} (hr : 0 ≤ r) (hfree : Free r (K ∪ L) c) (hy : dist y c = r) (hz : dist z c = r)
    (hgy : g y = 0) (hhz : h z = 0) (hg : HasFDerivAt g (innerSL ℝ n) y) (hh : HasFDerivAt h (innerSL ℝ m) z)
    (hK : ∀ᶠ p in 𝓝 y, g p ≤ 0 → p ∈ K) (hL : ∀ᶠ p in 𝓝 z, h p ≤ 0 → p ∈ L) (hn : n ≠ 0) (hm : m ≠ 0) :
    c = y + (r / ‖n‖) • n ∧ c = z + (r / ‖m‖) • m :=
  ⟨centre_of_touch hr (free_union.1 hfree).1 hy hgy hg hK hn, centre_of_touch hr (free_union.1 hfree).2 hz hhz hh hL hm⟩

/-- Between two planar faces with unit normals `n` and `m` that meet at `e`, the ball's centre in the plane
perpendicular to the edge is `r / (1 + n·m)` times each normal out from the edge. -/
theorem centre_between_planes {e : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : 1 + ⟪n, m⟫ ≠ 0) :
    ⟪n, (e + (r / (1 + ⟪n, m⟫)) • (n + m)) - e⟫ = r ∧ ⟪m, (e + (r / (1 + ⟪n, m⟫)) • (n + m)) - e⟫ = r := by
  have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have h2 : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  constructor
  · rw [add_sub_cancel_left, inner_smul_right, inner_add_right, h1, div_mul_cancel₀ _ h]
  · rw [add_sub_cancel_left, inner_smul_right, inner_add_right, h2, real_inner_comm n m, add_comm ⟪n, m⟫ 1, div_mul_cancel₀ _ h]

end Contact
end Fillet
