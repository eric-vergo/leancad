import Proofs.Swung

/-!
# The angle between two directions

In this file we prove that `Coedge.angle a b`, the angle from the unit vector `a` on to the unit vector `b`, lies in
$(0, 2π]$, and that its cosine and sine are those of the rotation `turnFrom a b` from `a` to `b`. The kernel adds up
these angles exactly to measure how far an arc or a branch of an intersection curve turns.

## Main statements

* `LeanKernel.angle_spec`: the angle is well-formed, positive and at most `2π`, with the cosine and sine of the
  rotation from `a` to `b`.

## Tags

angle, arc cosine, rotation, unit vector
-/

namespace LeanKernel
open Real

/-- The angle `Coedge.angle a b` between two unit vectors is positive and at most `2π`, and its cosine and sine are
those of the rotation from `a` to `b`. -/
theorem angle_spec {a b : Turn} (h1 : a.1.Fit) (h2 : a.2.Fit) (h3 : b.1.Fit) (h4 : b.2.Fit)
    (ua : a.1.val ^ 2 + a.2.val ^ 2 = 1) (ub : b.1.val ^ 2 + b.2.val ^ 2 = 1) :
    (Coedge.angle a b).Fit ∧ 0 < (Coedge.angle a b).val ∧ (Coedge.angle a b).val ≤ 2 * π ∧
      cos (Coedge.angle a b).val = a.1.val * b.1.val + a.2.val * b.2.val ∧
      sin (Coedge.angle a b).val = a.1.val * b.2.val - a.2.val * b.1.val := by
  have e1 : a.1.Eq a.1.val := ⟨h1, rfl⟩
  have e2 : a.2.Eq a.2.val := ⟨h2, rfl⟩
  have e3 : b.1.Eq b.1.val := ⟨h3, rfl⟩
  have e4 : b.2.Eq b.2.val := ⟨h4, rfl⟩
  have ec := (e1.mul e3).add (e2.mul e4)
  have es := (e1.mul e4).sub (e2.mul e3)
  set c := a.1.val * b.1.val + a.2.val * b.2.val
  set s := a.1.val * b.2.val - a.2.val * b.1.val
  have cs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]; linear_combination (a.2.val ^ 2 + a.1.val ^ 2) * ub + ua
  have cl : -1 ≤ c := by nlinarith [sq_nonneg s]
  have cu : c ≤ 1 := by nlinarith [sq_nonneg s]
  have sq : √(1 - c ^ 2) = |s| := by rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have ac := acos_eq ec cl cu
  unfold Coedge.angle turnFrom
  dsimp only
  split_ifs with k
  · -- With a negative sine, or the same direction, the angle is `2π` minus the arc cosine.
    have v : (2 * Val.pi - Val.acos (a.1 * b.1 + a.2 * b.2)).Eq (2 * π - arccos c) := ((eqNat 2).form.mul Val.pi_spec).sub ac
    refine ⟨v.1, ?_⟩
    rw [v.2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at k
    have k' : s < 0 ∨ s = 0 ∧ 0 < c := by
      rcases k with k | ⟨k, k'⟩
      · exact .inl (es.neg_iff.1 k)
      · exact .inr ⟨es.isZero.1 k, ec.pos_iff.1 k'⟩
    have s0 : s ≤ 0 := by
      rcases k' with k' | k'
      · exact k'.le
      · exact k'.1.le
    refine ⟨?_, by linarith [arccos_nonneg c], by rw [cos_sub, cos_two_pi, sin_two_pi, cos_arccos cl cu]; ring,
      by rw [sin_sub, cos_two_pi, sin_two_pi, sin_arccos, sq, abs_of_nonpos s0]; ring⟩
    rcases k' with k' | ⟨k1, k2⟩
    · have : c < 1 := by nlinarith
      have := arccos_pos.2 this
      linarith [arccos_le_pi c, pi_pos]
    · have : c = 1 := by nlinarith
      rw [this, arccos_one]; linarith [pi_pos]
  · -- With a nonnegative sine and a different direction, the angle is the arc cosine.
    refine ⟨ac.1, ?_⟩
    rw [ac.2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and] at k
    have s0 : 0 ≤ s := le_of_not_gt fun l => k.1 (es.neg_iff.2 l)
    have c1 : c < 1 := by
      rcases s0.lt_or_eq with l | l
      · nlinarith
      · have : ¬ 0 < c := fun p => k.2 (es.isZero.2 l.symm) (ec.pos_iff.2 p)
        linarith
    refine ⟨arccos_pos.2 c1, by linarith [arccos_le_pi c, pi_pos], cos_arccos cl cu, ?_⟩
    rw [sin_arccos, sq, abs_of_nonneg s0]

end LeanKernel
