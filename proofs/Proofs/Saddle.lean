import Proofs.Slant
import Proofs.Half

/-!
# Area of a saddle by its edges

Where the edges of a saddle face project to straight lines in its parameter plane, the kernel finds its area
edge by edge (`Face.ruled`), with a closed form for each edge (`Face.sideArea`). This file proves that the derivative
of that closed form along the edge is the integrand over the edge, so the difference of two of its values is the
integral between them.

## Main definitions

* `LeanKernel.edgeArea`: the real value of `Face.sideArea`.

## Main statements

* `LeanKernel.edgeArea_deriv`: the derivative of `edgeArea` along an edge is the integrand over it.
* `LeanKernel.sideArea_spec`: `Face.sideArea` computes `edgeArea`.

## Tags

hyperbolic paraboloid, saddle, surface area, antiderivative, arc cosine, inverse hyperbolic cosine
-/

namespace LeanKernel
open Real

/-- `edgeArea high off t` is the value of `Face.sideArea` over the real numbers. -/
noncomputable def edgeArea (high off t : ℝ) : ℝ :=
  let near := √(high * high + off * off)
  let far := √(near * near + t * t)
  off * t * far / 2 + off * SignType.sign t * (near * near / 2 + high * high) * arcosh (far / near) -
    SignType.sign t * SignType.sign off * high ^ 3 * arccos ((off * off * far + high * t * t) / ((off * off + t * t) * near))

/-- The derivative of `edgeArea high off` at `t > 0`. -/
theorem edgeArea_deriv_pos {high off t : ℝ} (h0 : 0 < high) (o0 : off ≠ 0) (t0 : 0 < t) :
    HasDerivAt (edgeArea high off) (off * ((√(high * high + off * off + t * t)) ^ 3 - high ^ 3) / (off * off + t * t)) t := by
  have P : 0 < high * high + off * off := by nlinarith [mul_pos h0 h0, mul_self_nonneg off]
  set N := √(high * high + off * off) with hN
  have N0 : 0 < N := Real.sqrt_pos.2 P
  have NN : N * N = high * high + off * off := Real.mul_self_sqrt P.le
  have Q : ∀ x : ℝ, 0 < N * N + x * x := fun x => by nlinarith [mul_pos N0 N0, mul_self_nonneg x]
  set F := √(N * N + t * t) with hF
  have F0 : 0 < F := Real.sqrt_pos.2 (Q t)
  have FF : F * F = N * N + t * t := Real.mul_self_sqrt (Q t).le
  have S0 : 0 < off * off + t * t := by nlinarith [mul_pos t0 t0, mul_self_nonneg off]
  have hfar : ∀ x, HasDerivAt (fun x : ℝ => √(N * N + x * x)) (x / √(N * N + x * x)) x := fun x => by
    have := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_add (N * N)).sqrt (Q x).ne'
    refine this.congr_deriv ?_
    have := Real.sqrt_pos.2 (Q x)
    simp only [Pi.mul_apply]; field_simp; ring
  -- Near `t`, the signs are the signs at `t`.
  have e : edgeArea high off =ᶠ[nhds t] fun x => off * x * √(N * N + x * x) / 2 +
      off * (N * N / 2 + high * high) * arcosh (√(N * N + x * x) / N) -
      SignType.sign off * high ^ 3 * arccos ((off * off * √(N * N + x * x) + high * x * x) / ((off * off + x * x) * N)) := by
    filter_upwards [lt_mem_nhds t0] with x hx
    simp only [edgeArea, ← hN, sign_pos hx, SignType.coe_one, one_mul, mul_one]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  -- The derivatives of the three terms.
  have d1 := HasDerivAt.div_const (HasDerivAt.mul (HasDerivAt.const_mul off (hasDerivAt_id' t)) (hfar t)) 2
  have NF : N < F := lt_of_mul_self_lt_mul_self₀ F0.le (by nlinarith [mul_pos t0 t0])
  have q1 : 1 < F / N := (one_lt_div N0).2 NF
  have d2 := HasDerivAt.const_mul (off * (N * N / 2 + high * high))
    (HasDerivAt.comp t (h₂ := arcosh) (hasDerivAt_arcosh q1) (HasDerivAt.div_const (hfar t) N))
  have r2 : √((F / N) ^ 2 - 1) = t / N := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]; field_simp; linear_combination -FF
  -- The argument `A` of the arc cosine, and its derivative.
  have dA := HasDerivAt.div (HasDerivAt.add (HasDerivAt.const_mul (off * off) (hfar t))
      (HasDerivAt.mul (HasDerivAt.const_mul high (hasDerivAt_id' t)) (hasDerivAt_id' t)))
    (HasDerivAt.mul_const (HasDerivAt.const_add (off * off) (HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t))) N)
    (mul_pos S0 N0).ne'
  set A := (off * off * F + high * t * t) / ((off * off + t * t) * N) with hA
  have Fh : high < F := lt_of_mul_self_lt_mul_self₀ F0.le (by nlinarith [mul_pos t0 t0, mul_self_pos.2 o0])
  have r3 : √(1 - A ^ 2) = |off| * t * (F - high) / ((off * off + t * t) * N) := by
    have ao := abs_pos.2 o0
    have fh : 0 < F - high := by linarith
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    rw [hA]; field_simp
    have o2 : |off| * |off| = off * off := abs_mul_abs_self off
    linear_combination ((off * off + t * t) * off * off) * FF - ((off * off + t * t) * t * t) * NN + (t * t * (F - high) ^ 2) * o2
  have A1 : A ^ 2 < 1 := by
    have ao := abs_pos.2 o0
    have fh : 0 < F - high := by linarith
    have : 0 < √(1 - A ^ 2) := by rw [r3]; positivity
    linarith [Real.sqrt_pos.1 this]
  have An : A ≠ -1 := fun e => by rw [e] at A1; norm_num at A1
  have Ap : A ≠ 1 := fun e => by rw [e] at A1; norm_num at A1
  have d3 := HasDerivAt.const_mul (SignType.sign off * high ^ 3)
    (HasDerivAt.comp t (h₂ := arccos) (Real.hasDerivAt_arccos An Ap) dA)
  have all := HasDerivAt.sub (HasDerivAt.add d1 d2) d3
  refine all.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply]
  rw [← hF, ← hA, r3, r2, show high * high + off * off + t * t = N * N + t * t by rw [NN], ← hF]
  have tF : t / F * F = t := div_mul_cancel₀ t F0.ne'
  have k1 : ((off * off * (t / F) + (high * 1 * t + high * t * 1)) * ((off * off + t * t) * N) -
      (off * off * F + high * t * t) * ((1 * t + t * 1) * N)) * F = -(t * (off * off) * (F - high) ^ 2 * N) := by
    linear_combination (off * off * (off * off + t * t) * N) * tF - (off * off * t * N) * FF - (off * off * t * N) * NN
  have T3 : ((off * off * (t / F) + (high * 1 * t + high * t * 1)) * ((off * off + t * t) * N) -
      (off * off * F + high * t * t) * ((1 * t + t * 1) * N)) / ((off * off + t * t) * N) ^ 2 =
      -(t * (off * off) * (F - high) ^ 2) / (F * ((off * off + t * t) * (off * off + t * t)) * N) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((off * off + t * t) * (off * off + t * t) * N) * k1
  have sab : |off| = SignType.sign off * off := by
    rcases lt_or_gt_of_ne o0 with h | h
    · rw [abs_of_neg h, sign_neg h]; simp
    · rw [abs_of_pos h, sign_pos h]; simp
  have sg0 : (SignType.sign off : ℝ) ≠ 0 := by rcases lt_or_gt_of_ne o0 with h | h <;> simp [sign_pos, h]
  rw [T3, sab]
  have fh : F - high ≠ 0 := by linarith
  field_simp
  linear_combination (-(2 * F ^ 2 + 2 * high ^ 2) - (off ^ 2 + t ^ 2)) * FF - (2 * F ^ 2 + 2 * high ^ 2) * NN

theorem edgeArea_neg (high off t : ℝ) : edgeArea high off (-t) = -edgeArea high off t := by
  unfold edgeArea
  simp only [neg_mul_neg, Left.sign_neg, SignType.coe_neg]
  ring

/-- The derivative of `edgeArea high off` at `t` is the integrand over the edge, `off (far³ - high³) / (off² + t²)`. It
is the rate `off / (off² + t²)` at which the angle about the centre changes along the edge, times the area
`(far³ - high³) / 3` of the saddle within a circle of radius `ρ` about the centre, where `far² = high² + ρ²`, in the
scaled coordinates. So the difference of two values is the integral between them, by
`intervalIntegral.integral_eq_sub_of_hasDerivAt`. -/
theorem edgeArea_deriv {high off t : ℝ} (h0 : 0 < high) (o0 : off ≠ 0) (t0 : t ≠ 0) :
    HasDerivAt (edgeArea high off) (off * ((√(high * high + off * off + t * t)) ^ 3 - high ^ 3) / (off * off + t * t)) t := by
  rcases lt_or_gt_of_ne t0 with h | h
  · have d := edgeArea_deriv_pos h0 o0 (neg_pos.2 h)
    have := HasDerivAt.neg (HasDerivAt.comp t (h₂ := edgeArea high off) d (hasDerivAt_neg t))
    convert this using 1
    · funext x; change edgeArea high off x = -edgeArea high off (-x); rw [edgeArea_neg, neg_neg]
    · simp only [neg_mul_neg]; ring
  · exact edgeArea_deriv_pos h0 o0 h

theorem signOf_eq {x : Surd} {v : ℝ} (a : x.Eq v) : (Surd.ofRat (x.sign : ℚ)).Eq (SignType.sign v) :=
  ⟨Surd.fit_ofRat _, by rw [Surd.val_ofRat, Surd.sign_spec a.1, a.2]; rcases lt_trichotomy v 0 with k | k | k <;> simp [sign_pos, k]⟩

/-- `Face.sideArea` computes `edgeArea`: any value the kernel returns for an edge is the value of `edgeArea`, so the
differences of its values are the integrals given by `edgeArea_deriv`. -/
theorem sideArea_spec {high off near t : Surd} {h o tv : ℝ} (hh : high.Eq h) (ho : off.Eq o) (ht : t.Eq tv)
    (hn : near.Eq √(h * h + o * o)) (h0 : 0 < h) {v : Val} (e : Face.sideArea high off near t = .ok v) :
    v.Eq (edgeArea h o tv) := by
  unfold Face.sideArea at e
  by_cases z : (off.isZero || t.isZero) = true
  · rw [ite_eq_left z] at e; cases e
    have : o = 0 ∨ tv = 0 := by
      simp only [Bool.or_eq_true] at z
      exact z.imp (fun k => ho.isZero.1 k) (fun k => ht.isZero.1 k)
    refine ⟨Val.Eq.zero.1, ?_⟩
    rw [Val.Eq.zero.2]
    rcases this with k | k <;> simp [edgeArea, k]
  rw [ite_eq_right z] at e
  obtain ⟨Nv, hNv⟩ : ∃ x, x = √(h * h + o * o) := ⟨_, rfl⟩
  have N : near.Eq Nv := hNv ▸ hn
  have P : 0 < h * h + o * o := by nlinarith [mul_pos h0 h0, mul_self_nonneg o]
  have N0 : 0 < Nv := hNv ▸ Real.sqrt_pos.2 P
  have NN : Nv * Nv = h * h + o * o := hNv ▸ Real.mul_self_sqrt P.le
  obtain ⟨far, hF, -, e⟩ := root_run' ((N.mul N).add (ht.mul ht)) e
  obtain ⟨F, hFv⟩ : ∃ x, x = √(Nv * Nv + tv * tv) := ⟨_, rfl⟩
  rw [← hFv] at hF
  have Q : 0 < Nv * Nv + tv * tv := by nlinarith [mul_pos N0 N0, mul_self_nonneg tv]
  have F0 : 0 < F := hFv ▸ Real.sqrt_pos.2 Q
  have FF : F * F = Nv * Nv + tv * tv := hFv ▸ Real.mul_self_sqrt Q.le
  cases e
  -- The argument of the arc cosine is at most 1 in absolute value.
  have S0 : 0 ≤ o * o + tv * tv := by nlinarith [mul_self_nonneg o, mul_self_nonneg tv]
  have A := (((ho.mul ho).mul hF).add ((hh.mul ht).mul ht)).div (((ho.mul ho).add (ht.mul ht)).mul N)
  have A1 : ((o * o * F + h * tv * tv) / ((o * o + tv * tv) * Nv)) ^ 2 ≤ 1 := by
    by_cases s0 : o * o + tv * tv = 0
    · rw [s0]; simp
    have sp : 0 < o * o + tv * tv := lt_of_le_of_ne S0 (Ne.symm s0)
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [mul_self_nonneg (o * tv * (F - h)),
      show ((o * o + tv * tv) * Nv) ^ 2 - (o * o * F + h * tv * tv) ^ 2 = (o * tv * (F - h)) ^ 2 by
        linear_combination (-(o * o + tv * tv) * o * o) * FF + ((o * o + tv * tv) * tv * tv) * NN]
  have A2 := abs_le_of_sq_le_sq'
    (show ((o * o * F + h * tv * tv) / ((o * o + tv * tv) * Nv)) ^ 2 ≤ (1 : ℝ) ^ 2 by rw [one_pow]; exact A1) zero_le_one
  have ac := acos_eq A A2.1 A2.2
  have NF : Nv ≤ F := by nlinarith [mul_self_nonneg tv]
  have ach := acosh_eq (hF.div N) ((one_le_div N0).2 NF)
  have st := signOf_eq ht
  have so := signOf_eq ho
  have X := ((((ho.mul ht).mul hF).div (eqNat 2)).form.add
    (((ho.mul st).mul (((N.mul N).div (eqNat 2)).add (hh.mul hh))).form.mul ach)).sub
    (((((st.mul so).mul hh).mul hh).mul hh).form.mul ac)
  refine ⟨X.1, X.2.trans ?_⟩
  unfold edgeArea
  rw [← hNv]
  dsimp only
  rw [← hFv]
  ring

end LeanKernel
