import Proofs.Slant
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The integral of a square root of a quadratic up to its zeros

In this file we prove that the closed form `Face.rootSum` that the kernel evaluates for `∫ √(a h² + b h + c) dh` is
correct on every interval where the quadratic is nonnegative, including intervals that end where it is zero, not only
those where it is positive. Its real counterpart `slant` is continuous there, and it fails to be differentiable at no
more than two points, the zeros of the quadratic.

## Main statements

* `LeanKernel.slant_cont`: `slant` is continuous on an interval where the quadratic is nonnegative.
* `LeanKernel.zeros_countable`: a nonzero quadratic has only countably many zeros.
* `LeanKernel.rootSum_ends`: the difference of `Face.rootSum` at two heights is the integral of the square root
  between them, wherever the quadratic is nonnegative.

## Tags

integral, square root, quadratic, antiderivative, fundamental theorem of calculus
-/

namespace LeanKernel
open Real Set MeasureTheory

/-- `slant` is continuous on an interval of heights at which the quadratic under the square root is nonnegative. -/
theorem slant_cont {a b c lo hi : ℝ} (nn : ∀ x ∈ Icc lo hi, 0 ≤ a * x * x + b * x + c) :
    ContinuousOn (slant a b c) (Icc lo hi) := by
  by_cases a0 : a = 0
  · have : slant a b c = fun h => if b = 0 then √(a * h * h + b * h + c) * h else
        2 * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) / (3 * b) := by
      funext x; simp [slant, a0]
    rw [this]; split_ifs <;> exact Continuous.continuousOn (by fun_prop)
  by_cases d0 : b * b - 4 * a * c = 0
  · have : slant a b c = fun h => (2 * a * h + b) * √(a * h * h + b * h + c) / (4 * a) := by
      funext x; simp [slant, a0, d0]
    rw [this]
    exact Continuous.continuousOn ((((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_sqrt.comp (by fun_prop))).div_const _)
  have e : slant a b c = fun h => (2 * a * h + b) * √(a * h * h + b * h + c) / (4 * a) -
      (b * b - 4 * a * c) / (8 * a * √|a|) * lean a b c h := by
    funext x; simp [slant, a0, d0]
  rw [e]
  refine ContinuousOn.sub (Continuous.continuousOn ((((continuous_const.mul continuous_id).add continuous_const).mul
    (Real.continuous_sqrt.comp (by fun_prop))).div_const _)) (ContinuousOn.mul continuousOn_const
    (?_ : ContinuousOn (lean a b c) (Icc lo hi)))
  by_cases an : a < 0
  · have : lean a b c = fun h => 1 / 2 * π - arccos (-(2 * a * h + b) / √(b * b - 4 * a * c)) := by
      funext x; simp [lean, an]
    rw [this]; exact Continuous.continuousOn (by fun_prop)
  have ap : 0 < a := lt_of_le_of_ne (not_lt.1 an) (Ne.symm a0)
  have sq : ∀ h, (2 * a * h + b) * (2 * a * h + b) = b * b - 4 * a * c + 4 * a * (a * h * h + b * h + c) := fun h => by ring
  by_cases dp : 0 < b * b - 4 * a * c
  · -- The sign of `2 a h + b` is constant on the interval, since its square is at least `d`.
    have k0 : ∀ x ∈ Icc lo hi, 2 * a * x + b ≠ 0 := fun x hx k => by
      have := sq x; rw [k] at this; nlinarith [nn x hx]
    have one : ∀ x ∈ Icc lo hi, 1 ≤ √((2 * a * x + b) * (2 * a * x + b) / (b * b - 4 * a * c)) := fun x hx => by
      rw [Real.one_le_sqrt, one_le_div dp, sq x]; nlinarith [nn x hx]
    have ac : ContinuousOn (fun h => arcosh √((2 * a * h + b) * (2 * a * h + b) / (b * b - 4 * a * c))) (Icc lo hi) :=
      continuousOn_arcosh.comp (Continuous.continuousOn (by fun_prop)) fun x hx => one x hx
    by_cases ne : Icc lo hi = ∅
    · rw [ne]; exact continuousOn_empty _
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 ne
    have same : ∀ x ∈ Icc lo hi, SignType.sign (2 * a * x + b) = SignType.sign (2 * a * x₀ + b) := by
      intro x hx
      rcases lt_or_gt_of_ne (k0 x hx) with l | l <;> rcases lt_or_gt_of_ne (k0 x₀ hx₀) with l' | l'
      · rw [sign_neg l, sign_neg l']
      · exfalso
        have m : -b / (2 * a) ∈ Icc lo hi := by
          constructor
          · rw [le_div_iff₀ (by positivity)]; nlinarith [hx.1, hx₀.1, hx.2, hx₀.2]
          · rw [div_le_iff₀ (by positivity)]; nlinarith [hx.1, hx₀.1, hx.2, hx₀.2]
        exact k0 _ m (by field_simp; ring)
      · exfalso
        have m : -b / (2 * a) ∈ Icc lo hi := by
          constructor
          · rw [le_div_iff₀ (by positivity)]; nlinarith [hx.1, hx₀.1, hx.2, hx₀.2]
          · rw [div_le_iff₀ (by positivity)]; nlinarith [hx.1, hx₀.1, hx.2, hx₀.2]
        exact k0 _ m (by field_simp; ring)
      · rw [sign_pos l, sign_pos l']
    refine (ac.const_smul ((SignType.sign (2 * a * x₀ + b) : ℝ))).congr fun x hx => ?_
    show lean a b c x = _
    simp only [lean, an, dp, ite_false, ite_true, same x hx, smul_eq_mul, Pi.smul_apply]
  · -- Then the quadratic is positive everywhere, and `lean` is differentiable at each height.
    have dn : b * b - 4 * a * c < 0 := lt_of_le_of_ne (not_lt.1 dp) d0
    intro x _
    have pos : 0 < a * x * x + b * x + c := by nlinarith [sq x, mul_self_nonneg (2 * a * x + b)]
    exact (lean_deriv pos a0 d0).continuousAt.continuousWithinAt

/-- A quadratic that is not identically zero has only countably many zeros. -/
theorem zeros_countable {a b c : ℝ} (n : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : {x : ℝ | a * x * x + b * x + c = 0}.Countable := by
  open Polynomial in
  have P0 : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := fun k => n (by
    have v := fun x : ℝ => congrArg (Polynomial.eval x) k
    have v0 := v 0; have v1 := v 1; have v2 := v (-1)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero] at v0 v1 v2
    refine ⟨by linarith, by linarith, by linarith⟩)
  refine ((Polynomial.finite_setOfPred_isRoot P0).subset fun x hx => ?_).countable
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx ⊢
  linear_combination hx

/-- The difference of `Face.rootSum` between two heights is the integral of the square root between them, wherever the
quadratic is nonnegative, also when it is zero at an end. -/
theorem rootSum_ends {a b c lo hi : Surd} {s t : Val} {a' b' c' lo' hi' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c')
    (hl : lo.Eq lo') (hh : hi.Eq hi') (le : lo' ≤ hi') (nn : ∀ x ∈ Icc lo' hi', 0 ≤ a' * x * x + b' * x + c')
    (e : Face.rootSum a b c lo = .ok s) (f : Face.rootSum a b c hi = .ok t) :
    (t - s).Eq (∫ x in lo'..hi', √(a' * x * x + b' * x + c')) := by
  have S := rootSum_eq ha hb hc hl (nn _ ⟨le_rfl, le⟩) e
  have T := rootSum_eq ha hb hc hh (nn _ ⟨le, le_rfl⟩) f
  by_cases z : a' = 0 ∧ b' = 0 ∧ c' = 0
  · obtain ⟨rfl, rfl, rfl⟩ := z
    have := T.sub S; simpa [slant] using this
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (slant a' b' c') _ le (zeros_countable z) (slant_cont nn)]
  · exact T.sub S
  · intro x ⟨hx, k⟩
    exact slant_deriv (lt_of_le_of_ne (nn x (Ioo_subset_Icc_self hx)) (Ne.symm k))
  · exact (by fun_prop : Continuous fun x => √(a' * x * x + b' * x + c')).intervalIntegrable _ _

end LeanKernel
