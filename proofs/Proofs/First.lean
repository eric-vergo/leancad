import Proofs.Slant

/-!
# The first moment of a square root of a quadratic

In this file we prove that the closed form `Face.rootFirst` for `∫ h √(a h² + b h + c) dh` is correct: its derivative is
`h` times the square root. The kernel uses this integral along an intersection curve on a cylinder, with the cosine of
the angle as the variable of integration.

## Main definitions

* `LeanKernel.first a b c h`: the value of `Face.rootFirst` over the real numbers.

## Main statements

* `LeanKernel.first_deriv`: the derivative of `first` is `h √(a h² + b h + c)` where the quadratic is positive.
* `LeanKernel.rootFirst_eq`: `Face.rootFirst` computes `first` exactly.
* `LeanKernel.rootFirst_spec`: the difference of `Face.rootFirst` at two heights is the integral of `h` times the square
  root between them.

## Tags

integral, square root, quadratic, antiderivative, first moment
-/

namespace LeanKernel
open Real

/-- `first a b c h` is the value of `Face.rootFirst` over the real numbers. -/
noncomputable def first (a b c h : ℝ) : ℝ :=
  let r := √(a * h * h + b * h + c)
  if a ≠ 0 then r * r * r / (3 * a) - b / (2 * a) * slant a b c h
  else if b = 0 then r * h * h / 2 else 2 * r * r * r * (3 * b * h - 2 * c) / (15 * b * b)

/-- Where the quadratic is positive, the derivative of `first` is `h` times its square root. -/
theorem first_deriv {a b c h : ℝ} (pos : 0 < a * h * h + b * h + c) :
    HasDerivAt (first a b c) (h * √(a * h * h + b * h + c)) h := by
  have dq : HasDerivAt (fun h : ℝ => a * h * h + b * h + c) (2 * a * h + b) h := by
    have := (((hasDerivAt_id' h).const_mul a).fun_mul (hasDerivAt_id' h)).fun_add ((hasDerivAt_id' h).const_mul b) |>.add_const c
    exact this.congr_deriv (by ring)
  have dr := dq.sqrt pos.ne'
  have r0 := Real.sqrt_pos.2 pos
  have rr := Real.mul_self_sqrt pos.le
  have r3 := (dr.fun_mul dr).fun_mul dr
  by_cases a0 : a = 0
  · by_cases b0 : b = 0
    · have e : first a b c = fun h => √(a * h * h + b * h + c) * h * h / 2 := by funext x; simp [first, a0, b0]
      rw [e]
      refine (((dr.fun_mul (hasDerivAt_id' h)).fun_mul (hasDerivAt_id' h)).div_const 2).congr_deriv ?_
      subst a0 b0
      generalize √(0 * h * h + 0 * h + c) = r at *
      field_simp; ring
    · have e : first a b c = fun h => 2 * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) *
          (3 * b * h - 2 * c) / (15 * b * b) := by funext x; simp [first, a0, b0]
      rw [e]
      have dl : HasDerivAt (fun h : ℝ => 3 * b * h - 2 * c) (3 * b) h := by
        simpa using ((hasDerivAt_id' h).const_mul (3 * b)).sub_const (2 * c)
      refine (((((dr.const_mul 2).fun_mul dr).fun_mul dr).fun_mul dl).div_const (15 * b * b)).congr_deriv ?_
      subst a0
      generalize √(0 * h * h + b * h + c) = r at *
      field_simp
      linear_combination 6 * b * rr
  · have e : first a b c = fun h => √(a * h * h + b * h + c) * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) / (3 * a) -
        b / (2 * a) * slant a b c h := by funext x; simp [first, a0]
    rw [e]
    refine ((r3.div_const (3 * a)).fun_sub ((slant_deriv pos).const_mul (b / (2 * a)))).congr_deriv ?_
    generalize √(a * h * h + b * h + c) = r at *
    field_simp; ring

/-- The closed form `Face.rootFirst` computes `first` exactly, so its derivative is `h` times the square root. -/
theorem rootFirst_eq {a b c h : Surd} {s : Val} {a' b' c' h' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c') (hh : h.Eq h')
    (pos : 0 ≤ a' * h' * h' + b' * h' + c') (e : Face.rootFirst a b c h = .ok s) : s.Eq (first a' b' c' h') := by
  unfold Face.rootFirst at e
  obtain ⟨r, hr, e⟩ := root_run (((ha.mul hh).mul hh).add (hb.mul hh) |>.add hc) e
  by_cases za : a.isZero = true
  · have a0 := ha.isZero.1 za
    rw [za] at e
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, hb.isZero] at e
    obtain rfl := Except.ok.inj e
    by_cases b0 : b' = 0
    · unfold first; dsimp only; rw [if_neg (not_not.2 a0)]; simp only [if_pos b0]
      exact (((hr.mul hh).mul hh).div (eqNat 2)).form
    · unfold first; dsimp only; rw [if_neg (not_not.2 a0)]; simp only [if_neg b0]
      exact (((((eqNat 2).mul hr).mul hr).mul hr).mul (((eqNat 3).mul hb).mul hh |>.sub ((eqNat 2).mul hc))
        |>.div (((eqNat 15).mul hb).mul hb)).form
  · have a0 : a' ≠ 0 := fun k => za (ha.isZero.2 k)
    rw [Bool.not_eq_true] at za
    rw [za] at e
    simp only [Bool.not_false, ite_true] at e
    cases es : Face.rootSum a b c h with
    | error _ => rw [es] at e; simp [bind, Except.bind] at e
    | ok t =>
    rw [es] at e
    obtain rfl := Except.ok.inj e
    simp only [first, ne_eq, a0, not_false_eq_true, ite_true]
    exact ((((hr.mul hr).mul hr).div ((eqNat 3).mul ha)).form).sub
      ((hb.div ((eqNat 2).mul ha)).form.mul (rootSum_eq ha hb hc hh pos es))

/-- The difference of `Face.rootFirst` between two heights is the integral of `h` times the square root between them,
where the quadratic is positive. -/
theorem rootFirst_spec {a b c lo hi : Surd} {s t : Val} {a' b' c' lo' hi' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c')
    (hl : lo.Eq lo') (hh : hi.Eq hi') (le : lo' ≤ hi') (pos : ∀ x ∈ Set.Icc lo' hi', 0 < a' * x * x + b' * x + c')
    (e : Face.rootFirst a b c lo = .ok s) (f : Face.rootFirst a b c hi = .ok t) :
    (t - s).Eq (∫ x in lo'..hi', x * √(a' * x * x + b' * x + c')) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := first a' b' c')]
  · exact (rootFirst_eq ha hb hc hh (pos _ ⟨le, le_rfl⟩).le f).sub (rootFirst_eq ha hb hc hl (pos _ ⟨le_rfl, le⟩).le e)
  · intro x hx; rw [Set.uIcc_of_le le] at hx; exact first_deriv (pos x hx)
  · exact (by fun_prop : Continuous fun x => x * √(a' * x * x + b' * x + c')).intervalIntegrable _ _

end LeanKernel
