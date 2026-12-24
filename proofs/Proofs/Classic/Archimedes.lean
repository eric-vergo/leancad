import Proofs.Classic.Statements
import Proofs.Classic.RoundVolumes

/-!
# Archimedes: the cone, the ball and the cylinder

In this file we prove that a cone, a ball and a cylinder that are equally wide and equally high have volumes as 1 to 2 to 3, for
the solids of the kernel in any place and direction (`Classic.archimedes`).

## Main statements

* `LeanKernel.Classic.archimedes_holds`: the three volumes, and that the cone and the ball lie in the cylinder.

## Tags

Archimedes, volume, ball, cylinder, cone
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel.Classic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E} {r : ℝ}

/-- The cone lies in the cylinder on its base. -/
theorem solidCone_subset_solidCylinder (h : p ≠ q) (hr : 0 ≤ r) : solidCone p q r ⊆ solidCylinder p q r := by
  intro x hx
  have n : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  obtain ⟨a, b⟩ := (mem_solidFrustum_iff h hr le_rfl x).1 hx
  rw [← Spec.solidFrustum_self]
  refine (mem_solidFrustum_iff h hr hr x).2 ⟨a, b.trans ?_⟩
  have k0 := div_nonneg a.1 n.le
  have k1 := (div_le_one n).2 a.2
  rw [sub_self, mul_zero, add_zero]
  exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2

/-- The ball about the middle of a cylinder that is as high as it is wide lies in it. -/
theorem closedBall_subset_solidCylinder (h : p ≠ q) (hr : 0 ≤ r) (d : dist p q = 2 * r) :
    closedBall (midpoint ℝ p q) r ⊆ solidCylinder p q r := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  have u1 := norm_direction h
  have i := abs_le.1 (((abs_real_inner_le_norm _ (x - midpoint ℝ p q)).trans (by rw [u1, one_mul])).trans hx)
  refine (mem_solidCylinder_iff h (midpoint_mem_segment p q) hr x).2 ⟨?_, ?_⟩
  · rw [dist_left_midpoint, dist_right_midpoint, d, Real.norm_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    exact i
  · exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)

theorem archimedes_holds : archimedes := by
  intro c p q r fc fp fq fr r0 hc d
  have ne : p.toSpace ≠ q.toSpace := fun e => by
    rw [e, dist_self] at d
    linarith
  have K := (Spec.coneRepresents_holds p q r fp fq fr ne r0).regular_eq
  have B := (Spec.ballRepresents_holds c r fc fr r0).regular_eq
  have C := (Spec.cylinderRepresents_holds p q r fp fq fr ne r0).regular_eq
  have l : ‖q.toSpace - p.toSpace‖ = 2 * r.val := by rw [← dist_eq_norm, dist_comm, d]
  have hE : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have p0 := Real.pi_pos
  rw [K, B, C]
  refine ⟨solidCone_subset_solidCylinder ne r0.le, hc ▸ closedBall_subset_solidCylinder ne r0.le d, ?_, ?_, ?_⟩
  · rw [volume_solidCone hE ne r0.le, l]
    congr 1; ring
  · rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow r0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · rw [volume_solidCylinder hE ne r0.le, l, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end LeanKernel.Classic
