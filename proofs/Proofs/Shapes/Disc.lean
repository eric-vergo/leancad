import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Discs of the plane

`ℝ × ℝ` carries the distance of the larger difference of two coordinates, so its `Metric.closedBall`
is a square. The round disc and the circle that bounds it are defined here, with the similarity that
takes them to the unit disc and the unit circle of `ℂ`.

This file needs nothing of the kernel.

## Main definitions

* `Shapes.disc`, `Shapes.rim`: the closed round disc and its circle.
* `Shapes.unitize`: the similarity that takes a disc to the unit disc of `ℂ`.

## Main statements

* `Shapes.frontier_disc`: the boundary of a disc is its circle.
* `Shapes.convex_disc`, `Shapes.isCompact_disc`.

## Tags

disc, circle, plane, similarity
-/

open Set Metric Topology

namespace Shapes

variable {c : ℝ × ℝ} {r : ℝ}

/-- The closed round disc of radius `r` about `c`. -/
def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2}

/-- The circle of radius `r` about `c`. -/
def rim (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2}

theorem mem_disc {p : ℝ × ℝ} : p ∈ disc c r ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 := Iff.rfl

theorem mem_rim {p : ℝ × ℝ} : p ∈ rim c r ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2 := Iff.rfl

theorem rim_subset_disc : rim c r ⊆ disc c r := fun _ h => le_of_eq h

/-- The similarity that takes the circle of radius `r` about `c` to the unit circle. -/
noncomputable def unitize (c : ℝ × ℝ) (hr : 0 < r) : ℝ × ℝ ≃ₜ ℂ where
  toFun p := ⟨(p.1 - c.1) / r, (p.2 - c.2) / r⟩
  invFun z := (c.1 + r * z.re, c.2 + r * z.im)
  left_inv p := by ext <;> simp <;> field_simp <;> ring
  right_inv z := by apply Complex.ext <;> simp <;> field_simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 - c.1) / r, (p.2 - c.2) / r))
  continuous_invFun := by fun_prop

theorem norm_unitize_sq (c : ℝ × ℝ) (hr : 0 < r) (p : ℝ × ℝ) :
    ‖unitize c hr p‖ ^ 2 = ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) / r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (p.1 - c.1) / r * ((p.1 - c.1) / r) + (p.2 - c.2) / r * ((p.2 - c.2) / r) = _
  field_simp

theorem mem_disc_iff_unitize (hr : 0 < r) (p : ℝ × ℝ) :
    p ∈ disc c r ↔ unitize c hr p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_unitize_sq, one_pow,
    div_le_one (by positivity), mem_disc]

theorem mem_rim_iff_unitize (hr : 0 < r) (p : ℝ × ℝ) :
    p ∈ rim c r ↔ unitize c hr p ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_unitize_sq, one_pow,
    div_eq_one_iff_eq (by positivity), mem_rim]

theorem disc_eq_preimage (c : ℝ × ℝ) (hr : 0 < r) : disc c r = unitize c hr ⁻¹' closedBall 0 1 :=
  Set.ext (mem_disc_iff_unitize hr)

theorem isClosed_disc (c : ℝ × ℝ) (r : ℝ) : IsClosed (disc c r) :=
  isClosed_le (by fun_prop) continuous_const

theorem isCompact_disc (c : ℝ × ℝ) (hr : 0 < r) : IsCompact (disc c r) := by
  rw [disc_eq_preimage c hr]
  exact (unitize c hr).isCompact_preimage.2 (isCompact_closedBall 0 1)

theorem interior_disc (c : ℝ × ℝ) (hr : 0 < r) :
    interior (disc c r) = unitize c hr ⁻¹' ball 0 1 := by
  rw [disc_eq_preimage c hr, ← (unitize c hr).preimage_interior, interior_closedBall _ one_ne_zero]

/-- The centre of a disc is inside it. -/
theorem center_mem_interior_disc (c : ℝ × ℝ) (hr : 0 < r) : c ∈ interior (disc c r) := by
  rw [interior_disc c hr, mem_preimage, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    norm_unitize_sq]
  simp

/-- The boundary of a disc is its circle. -/
theorem frontier_disc (c : ℝ × ℝ) (hr : 0 < r) : frontier (disc c r) = rim c r := by
  rw [disc_eq_preimage c hr, ← (unitize c hr).preimage_frontier, frontier_closedBall _ one_ne_zero]
  exact (Set.ext (mem_rim_iff_unitize hr)).symm

theorem convex_disc (c : ℝ × ℝ) (r : ℝ) : Convex ℝ (disc c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_disc] at hx hy
  change (a * x.1 + b * y.1 - c.1) ^ 2 + (a * x.2 + b * y.2 - c.2) ^ 2 ≤ r ^ 2
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))]

/-- A disc whose centre is farther from the axis than its radius misses the axis. -/
theorem fst_pos_of_mem_disc (hr : 0 < r) (h : r < c.1) : ∀ p ∈ disc c r, 0 < p.1 := by
  intro p hp
  rw [mem_disc] at hp
  nlinarith [sq_nonneg (p.2 - c.2), sq_nonneg p.1]

/-- A round disc is homeomorphic to the unit disc of `ℂ`. -/
noncomputable def discHomeomorph (c : ℝ × ℝ) (hr : 0 < r) : disc c r ≃ₜ closedBall (0 : ℂ) 1 :=
  (unitize c hr).subtype (mem_disc_iff_unitize hr)

/-- A circle of the plane is homeomorphic to `Circle`. -/
noncomputable def rimHomeomorph (c : ℝ × ℝ) (hr : 0 < r) : rim c r ≃ₜ Circle :=
  (unitize c hr).subtype (mem_rim_iff_unitize hr)

end Shapes
