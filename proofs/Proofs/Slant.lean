/-
The area of a surface turned about an axis, its radius the root of a square in the height: the closed form the kernel
adds up is one whose slope is the root of `a h² + b h + c`, so that the difference of two is the integral between them.
-/
import LeanKernel.Measure
import Proofs.Closed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace LeanKernel
open Real

/-- The part of it that is an arc or a logarithm: its slope is `√|a|` over the root. -/
noncomputable def lean (a b c h : ℝ) : ℝ :=
  let r := √(a * h * h + b * h + c)
  let k := 2 * a * h + b
  let d := b * b - 4 * a * c
  if a < 0 then 1 / 2 * π - arccos (-k / √d)
  else SignType.sign k * arcosh √(if 0 < d then k * k / d else 4 * a * r * r / -d)

/-- What `rootSum` is worth, over the real numbers. -/
noncomputable def slant (a b c h : ℝ) : ℝ :=
  let r := √(a * h * h + b * h + c)
  let d := b * b - 4 * a * c
  if a = 0 then if b = 0 then r * h else 2 * r * r * r / (3 * b)
  else if d = 0 then (2 * a * h + b) * r / (4 * a)
  else (2 * a * h + b) * r / (4 * a) - d / (8 * a * √|a|) * lean a b c h

theorem root_eq {w r s x : ℝ} (hw : 0 < w) (hr : 0 < r) (hs : 0 < s) (e : x * (s * s) = 4 * (w * w) * (r * r)) :
    √x = 2 * w * r / s := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  field_simp; linear_combination -e

theorem lean_deriv {a b c h : ℝ} (pos : 0 < a * h * h + b * h + c) (a0 : a ≠ 0) (d0 : b * b - 4 * a * c ≠ 0) :
    HasDerivAt (lean a b c) (√|a| / √(a * h * h + b * h + c)) h := by
  have dk : HasDerivAt (fun h : ℝ => 2 * a * h + b) (2 * a) h := by
    simpa using ((hasDerivAt_id h).const_mul (2 * a)).add_const b
  have sq : ∀ h, (2 * a * h + b) * (2 * a * h + b) = b * b - 4 * a * c + 4 * a * (a * h * h + b * h + c) := fun h => by ring
  have r0 := Real.sqrt_pos.2 pos
  have rr := Real.mul_self_sqrt pos.le
  have w0 : 0 < √|a| := Real.sqrt_pos.2 (abs_pos.2 a0)
  have ww : √|a| * √|a| = |a| := Real.mul_self_sqrt (abs_nonneg a)
  by_cases an : a < 0
  · replace ww := ww.trans (abs_of_neg an)
    have dp : 0 < b * b - 4 * a * c := by
      nlinarith [mul_self_nonneg (2 * a * h + b), mul_pos_of_neg_of_neg an (neg_lt_zero.2 pos), sq h]
    have e : lean a b c = fun h => 1 / 2 * π - arccos (-(2 * a * h + b) / √(b * b - 4 * a * c)) := by
      funext x; simp only [lean, an, ite_true]
    rw [e]
    have s0 := Real.sqrt_pos.2 dp
    have ss := Real.mul_self_sqrt dp.le
    have sq := sq h
    generalize √(b * b - 4 * a * c) = s at *
    generalize √(a * h * h + b * h + c) = r at *
    generalize √|a| = w at *
    have root := root_eq (x := 1 - (-(2 * a * h + b) / s) ^ 2) w0 r0 s0 (by
      rw [sub_mul, div_pow, pow_two s, div_mul_cancel₀ _ (mul_pos s0 s0).ne', ww, rr, ss]; linear_combination -sq)
    have lt : (-(2 * a * h + b) / s) ^ 2 < 1 := by
      have : 0 < √(1 - (-(2 * a * h + b) / s) ^ 2) := by rw [root]; positivity
      linarith [Real.sqrt_pos.1 this]
    have b1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 lt)
    refine (((hasDerivAt_arccos b1.1.ne' b1.2.ne).comp h (dk.fun_neg.div_const s)).const_sub (1 / 2 * π)).congr_deriv ?_
    rw [root]
    field_simp; linear_combination -ww
  have ap : 0 < a := lt_of_le_of_ne (not_lt.1 an) (Ne.symm a0)
  replace ww := ww.trans (abs_of_pos ap)
  by_cases dp : 0 < b * b - 4 * a * c
  · have big := sq h
    obtain ⟨t, t1, tk⟩ : ∃ t : ℝ, t * t = 1 ∧ 0 < t * (2 * a * h + b) := by
      have := mul_pos ap pos
      rcases lt_trichotomy (2 * a * h + b) 0 with k | k | k
      · exact ⟨-1, by norm_num, by linarith⟩
      · rw [k] at big; linarith
      · exact ⟨1, by norm_num, by linarith⟩
    have near : ∀ᶠ x in nhds h, 0 < t * (2 * a * x + b) := (dk.const_mul t).continuousAt.eventually (lt_mem_nhds tk)
    have e : lean a b c =ᶠ[nhds h] fun h => t * arcosh (t * (2 * a * h + b) / √(b * b - 4 * a * c)) := by
      filter_upwards [near] with x hx
      have g : ((SignType.sign (2 * a * x + b) : SignType) : ℝ) = t := by
        rcases mul_self_eq_one_iff.1 t1 with rfl | rfl
        · rw [sign_pos (by linarith)]; rfl
        · rw [sign_neg (by linarith)]; rfl
      have m : √((2 * a * x + b) * (2 * a * x + b) / (b * b - 4 * a * c)) = t * (2 * a * x + b) / √(b * b - 4 * a * c) := by
        rw [Real.sqrt_div (mul_self_nonneg _)]; congr 1
        rw [Real.sqrt_eq_iff_mul_self_eq (mul_self_nonneg _) hx.le]
        linear_combination -((2 * a * x + b) * (2 * a * x + b)) * t1
      simp only [lean, an, dp, ite_true, ite_false, g, m]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have s0 := Real.sqrt_pos.2 dp
    have ss := Real.mul_self_sqrt dp.le
    generalize √(b * b - 4 * a * c) = s at *
    generalize √(a * h * h + b * h + c) = r at *
    generalize √|a| = w at *
    have root := root_eq (x := (t * (2 * a * h + b) / s) ^ 2 - 1) w0 r0 s0 (by
      rw [sub_mul, div_pow, pow_two s, div_mul_cancel₀ _ (mul_pos s0 s0).ne', ww, rr, ss]
      linear_combination big + (2 * a * h + b) ^ 2 * t1)
    have one : 1 < t * (2 * a * h + b) / s := by
      have : 0 < √((t * (2 * a * h + b) / s) ^ 2 - 1) := by rw [root]; positivity
      have := Real.sqrt_pos.1 this
      exact (one_lt_sq_iff₀ (div_pos tk s0).le).1 (by linarith)
    have di : HasDerivAt (fun h : ℝ => t * (2 * a * h + b) / s) (t * (2 * a) / s) h := (dk.const_mul t).div_const s
    refine ((HasDerivAt.comp h (h₂ := arcosh) (hasDerivAt_arcosh one) di).const_mul t).congr_deriv ?_
    rw [root]
    field_simp; linear_combination a * t1 - ww
  · have dn : 0 < -(b * b - 4 * a * c) := by
      have := lt_of_le_of_ne (not_lt.1 dp) d0; linarith
    have ar : ∀ y : ℝ, ((SignType.sign y : SignType) : ℝ) * arcosh √(1 + y ^ 2) = arsinh y := fun y => by
      rw [← cosh_arsinh]
      rcases lt_trichotomy y 0 with k | rfl | k
      · rw [sign_neg k, ← cosh_neg, arcosh_cosh (by have := arsinh_neg_iff.2 k; linarith)]
        simp
      · simp
      · rw [sign_pos k, arcosh_cosh (arsinh_pos_iff.2 k).le]; simp
    have s0 := Real.sqrt_pos.2 dn
    have ss := Real.mul_self_sqrt dn.le
    have e : lean a b c = fun h => arsinh ((2 * a * h + b) / √(-(b * b - 4 * a * c))) := by
      funext x
      have q : 0 ≤ a * x * x + b * x + c := by nlinarith [mul_self_nonneg (2 * a * x + b), sq x]
      have g : SignType.sign ((2 * a * x + b) / √(-(b * b - 4 * a * c))) = SignType.sign (2 * a * x + b) := by
        rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 s0), mul_one]
      have m : 4 * a * √(a * x * x + b * x + c) * √(a * x * x + b * x + c) / -(b * b - 4 * a * c) =
          1 + ((2 * a * x + b) / √(-(b * b - 4 * a * c))) ^ 2 := by
        rw [mul_assoc (4 * a), Real.mul_self_sqrt q, div_pow, pow_two √(-(b * b - 4 * a * c)), ss, div_eq_iff dn.ne', add_mul,
          div_mul_cancel₀ _ dn.ne']
        ring
      rw [← ar, g, ← m]
      simp only [lean, an, dp, ite_false]
    rw [e]
    have sq := sq h
    generalize √(-(b * b - 4 * a * c)) = s at *
    generalize √(a * h * h + b * h + c) = r at *
    generalize √|a| = w at *
    have root := root_eq (x := 1 + ((2 * a * h + b) / s) ^ 2) w0 r0 s0 (by
      rw [add_mul, div_pow, pow_two s, div_mul_cancel₀ _ (mul_pos s0 s0).ne', ww, rr, ss]; linear_combination sq)
    have di : HasDerivAt (fun h : ℝ => (2 * a * h + b) / s) (2 * a / s) h := dk.div_const s
    refine (HasDerivAt.comp h (h₂ := arsinh) (hasDerivAt_arsinh _) di).congr_deriv ?_
    rw [root]
    field_simp; linear_combination -ww

/-- **Its slope is the root,** wherever the number under that is above zero. -/
theorem slant_deriv {a b c h : ℝ} (pos : 0 < a * h * h + b * h + c) :
    HasDerivAt (slant a b c) √(a * h * h + b * h + c) h := by
  have dk : HasDerivAt (fun h : ℝ => 2 * a * h + b) (2 * a) h := by
    simpa using ((hasDerivAt_id h).const_mul (2 * a)).add_const b
  have dq : HasDerivAt (fun h : ℝ => a * h * h + b * h + c) (2 * a * h + b) h := by
    have := (((hasDerivAt_id' h).const_mul a).fun_mul (hasDerivAt_id' h)).fun_add ((hasDerivAt_id' h).const_mul b) |>.add_const c
    exact this.congr_deriv (by ring)
  have dr := dq.sqrt pos.ne'
  have r0 := Real.sqrt_pos.2 pos
  have rr := Real.mul_self_sqrt pos.le
  have sq : (2 * a * h + b) * (2 * a * h + b) = b * b - 4 * a * c + 4 * a * (a * h * h + b * h + c) := by ring
  by_cases a0 : a = 0
  · by_cases b0 : b = 0
    · have e : slant a b c = fun h => √c * h := by funext x; simp [slant, a0, b0]
      rw [e]; simpa [a0, b0] using (hasDerivAt_id h).const_mul √c
    · have e : slant a b c = fun h => 2 * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) / (3 * b) := by
        funext x; simp only [slant, a0, b0, ite_true, ite_false]
      rw [e]
      refine ((((dr.const_mul 2).fun_mul dr).fun_mul dr).div_const (3 * b)).congr_deriv ?_
      generalize √(a * h * h + b * h + c) = r at *
      rw [a0]; field_simp; ring
  have dflat := (dk.fun_mul dr).div_const (4 * a)
  by_cases d0 : b * b - 4 * a * c = 0
  · have e : slant a b c = fun h => (2 * a * h + b) * √(a * h * h + b * h + c) / (4 * a) := by
      funext x; simp only [slant, a0, d0, ite_true, ite_false]
    rw [e]
    refine dflat.congr_deriv ?_
    rw [d0, ← rr] at sq
    generalize √(a * h * h + b * h + c) = r at *
    field_simp; linear_combination sq
  · have e : slant a b c = fun h => (2 * a * h + b) * √(a * h * h + b * h + c) / (4 * a) -
        (b * b - 4 * a * c) / (8 * a * √|a|) * lean a b c h := by
      funext x; simp only [slant, a0, d0, ite_false]
    rw [e]
    refine (dflat.fun_sub ((lean_deriv pos a0 d0).const_mul _)).congr_deriv ?_
    have w0 : √|a| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 a0)).ne'
    rw [← rr] at sq
    generalize √(a * h * h + b * h + c) = r at *
    generalize √|a| = w at *
    generalize b * b - 4 * a * c = d at *
    field_simp; linear_combination 8 * sq

/-! ### The kernel's own sum -/

theorem rootOf_spec {what : String} {x r : Surd} (hx : x.Fit) (h : rootOf what x = .ok r) : r.Fit ∧ r.val = √x.val := by
  unfold rootOf at h
  split at h
  · rename_i y e; obtain rfl : y = r := by simpa using h
    have := Surd.root_spec hx e; exact ⟨this.1, this.2.1⟩
  · simp at h

/-- A number the kernel has worked out, and what it is. -/
def Surd.Eq (x : Surd) (v : ℝ) : Prop := x.Fit ∧ x.val = v

theorem eqOf (q : ℚ) : (Surd.ofRat q).Eq q := ⟨Surd.fit_ofRat q, Surd.val_ofRat q⟩
theorem eqNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Surd).Eq (OfNat.ofNat n) := by
  have := eqOf (OfNat.ofNat n); push_cast at this; exact this
theorem Surd.Eq.add {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x + y).Eq (v + w) :=
  ⟨(Surd.add_fit a.1 b.1).1, by rw [Surd.val_add, a.2, b.2]⟩
theorem Surd.Eq.sub {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x - y).Eq (v - w) :=
  ⟨(Surd.sub_fit a.1 b.1).1, by rw [Surd.val_sub, a.2, b.2]⟩
theorem Surd.Eq.neg {x : Surd} {v : ℝ} (a : x.Eq v) : (-x).Eq (-v) := ⟨(Surd.neg_fit a.1).1, by rw [Surd.val_neg, a.2]⟩
theorem Surd.Eq.mul {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x * y).Eq (v * w) :=
  ⟨(Surd.mul_fit a.1 b.1).1, by rw [Surd.val_mul a.1.real b.1.real, a.2, b.2]⟩
theorem Surd.Eq.div {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x / y).Eq (v / w) :=
  ⟨(Surd.div_spec a.1 b.1).1, by rw [(Surd.div_spec a.1 b.1).2, a.2, b.2]⟩

/-- The same of a closed form. -/
def Val.Eq (x : Val) (v : ℝ) : Prop := x.Fit ∧ x.val = v

theorem Surd.Eq.form {x : Surd} {v : ℝ} (a : x.Eq v) : (Val.ofSurd x).Eq v :=
  ⟨(Val.ofSurd_spec a.1).1, (Val.ofSurd_spec a.1).2.trans a.2⟩
theorem Val.Eq.sub {x y : Val} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x - y).Eq (v - w) :=
  ⟨(Val.sub_spec a.1 b.1).1, by rw [(Val.sub_spec a.1 b.1).2, a.2, b.2]⟩
theorem Val.Eq.mul {x y : Val} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x * y).Eq (v * w) :=
  ⟨(Val.mul_spec a.1 b.1).1, by rw [(Val.mul_spec a.1 b.1).2, a.2, b.2]⟩
theorem Val.Eq.neg {x : Val} {v : ℝ} (a : x.Eq v) : (-x).Eq (-v) := ⟨(Val.neg_spec a.1).1, by rw [(Val.neg_spec a.1).2, a.2]⟩
theorem Val.Eq.zero : (0 : Val).Eq 0 := by
  have := (eqOf 0).form; push_cast at this; exact this

theorem one_arc {x : Surd} {v : ℝ} (a : x.Eq v) (v0 : 0 ≤ v) : Val.Eq ⟨[(⟨0, [x], []⟩, 1)]⟩ (if 1 < v then arcosh v else arccos v) :=
  ⟨by simpa [Val.Fit, Val.Mono.Fit] using ⟨Val.fit_one, a.1, a.2 ▸ v0⟩, by
    simp [Val.val, Val.total, Val.Mono.val, Val.val_one, Val.arc, a.2]⟩

theorem acosh_eq {x : Surd} {v : ℝ} (a : x.Eq v) (v1 : 1 ≤ v) : (Val.acosh x).Eq (arcosh v) := by
  unfold Val.acosh
  split
  · rename_i e; rw [← a.2, e, Val.val_one, arcosh_zero]; exact .zero
  · have := one_arc a (zero_le_one.trans v1)
    rcases v1.lt_or_eq with l | rfl
    · rwa [ite_eq_left l] at this
    · rw [ite_eq_right (lt_irrefl _), arccos_one, ← arcosh_zero] at this; exact this

theorem acos_eq {x : Surd} {v : ℝ} (a : x.Eq v) (lo : -1 ≤ v) (hi : v ≤ 1) : (Val.acos x).Eq (arccos v) := by
  have z : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  -- Of a number not below zero.
  have up : ∀ {y : Surd} {w : ℝ}, y.Eq w → 0 ≤ w → w ≤ 1 →
      Val.Eq (if y.isZero then Val.ofSurd (Surd.ofRat (1 / 2)) * Val.pi else if y = 1 then 0
        else if y = Surd.ofRat (1 / 2) then Val.ofSurd (Surd.ofRat (1 / 3)) * Val.pi
        else if y = .flat ⟨[(2, 1 / 2)]⟩ then Val.ofSurd (Surd.ofRat (1 / 4)) * Val.pi
        else if y = .flat ⟨[(3, 1 / 2)]⟩ then Val.ofSurd (Surd.ofRat (1 / 6)) * Val.pi
        else ⟨[(⟨0, [y], []⟩, 1)]⟩) (arccos w) := by
    intro y w b w0 w1
    have part : ∀ q : ℚ, (Val.ofSurd (Surd.ofRat q) * Val.pi).Eq (q * π) := fun q => (eqOf q).form.mul Val.pi_spec
    split
    · rename_i e; rw [Surd.isZero_spec b.1, b.2] at e
      rw [e, arccos_zero]; convert part (1 / 2) using 1; push_cast; ring
    split
    · rename_i e; rw [← b.2, e, Val.val_one, arccos_one]; exact .zero
    split
    · rename_i e
      have : w = cos (π / 3) := by rw [← b.2, e, Surd.val_ofRat, cos_pi_div_three]; norm_num
      rw [this, arccos_cos (by positivity) (by linarith [pi_pos])]; convert part (1 / 3) using 1; push_cast; ring
    split
    · rename_i e
      have : w = cos (π / 4) := by rw [← b.2, e, cos_pi_div_four]; simp [Surd.val, Flat.val]; ring
      rw [this, arccos_cos (by positivity) (by linarith [pi_pos])]; convert part (1 / 4) using 1; push_cast; ring
    split
    · rename_i e
      have : w = cos (π / 6) := by rw [← b.2, e, cos_pi_div_six]; simp [Surd.val, Flat.val]; ring
      rw [this, arccos_cos (by positivity) (by linarith [pi_pos])]; convert part (1 / 6) using 1; push_cast; ring
    · have := one_arc b w0
      rwa [ite_eq_right (not_lt.2 w1)] at this
  by_cases n : v < 0
  · have s : Surd.sign x < 0 := by rw [Surd.sign_spec a.1, z, sign_eq_neg_one_iff, a.2]; exact n
    have := Val.Eq.sub Val.pi_spec (up a.neg (by linarith) (by linarith))
    rw [arccos_neg, sub_sub_cancel] at this
    simpa only [Val.acos, s, decide_true, ite_true] using this
  · have s : ¬ Surd.sign x < 0 := by rw [Surd.sign_spec a.1, z, sign_eq_neg_one_iff, a.2]; exact n
    simpa only [Val.acos, s, decide_false, Bool.false_eq_true, ite_false] using up a (not_lt.1 n) hi

theorem Surd.Eq.isZero {x : Surd} {v : ℝ} (a : x.Eq v) : x.isZero = true ↔ v = 0 := by rw [Surd.isZero_spec a.1, a.2]
theorem Surd.Eq.neg_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.sign < 0 ↔ v < 0 := by
  have z : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  rw [Surd.sign_spec a.1, z, sign_eq_neg_one_iff, a.2]
theorem Surd.Eq.pos_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.sign > 0 ↔ 0 < v := by
  have z : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
  rw [Surd.sign_spec a.1, z, sign_eq_one_iff, a.2]

theorem root_run {what : String} {x : Surd} {v : ℝ} {α : Type} {f : Surd → Res α} {y : α} (a : x.Eq v)
    (h : (rootOf what x >>= f) = .ok y) : ∃ r : Surd, r.Eq √v ∧ f r = .ok y := by
  cases e : rootOf what x with
  | error m => rw [e] at h; exact absurd h (by simp [bind, Except.bind])
  | ok r => rw [e] at h; exact ⟨r, a.2 ▸ rootOf_spec a.1 e, h⟩

/-- **The kernel's closed form is `slant`,** so its slope is the root: whatever it answers, it is the integral. -/
theorem rootSum_eq {a b c h : Surd} {s : Val} {a' b' c' h' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c') (hh : h.Eq h')
    (pos : 0 < a' * h' * h' + b' * h' + c') (e : Face.rootSum a b c h = .ok s) : s.Eq (slant a' b' c' h') := by
  have two := eqNat 2
  have four := eqNat 4
  unfold Face.rootSum at e
  obtain ⟨r, hr, e⟩ := root_run (((ha.mul hh).mul hh).add (hb.mul hh) |>.add hc) e
  have rr := Real.mul_self_sqrt pos.le
  have r0 := Real.sqrt_pos.2 pos
  simp only [ha.isZero, hb.isZero] at e
  split at e
  · rename_i a0
    obtain rfl := Except.ok.inj e
    simp only [slant, a0, ite_true]
    split
    · simpa only [a0] using hr.form.mul hh.form
    · simpa only [a0] using (((two.mul hr).mul hr).mul hr |>.div ((eqNat 3).mul hb)).form
  rename_i a0
  have hk := ((two.mul ha).mul hh).add hb
  have hd := (hb.mul hb).sub ((four.mul ha).mul hc)
  have flat := ((hk.mul hr).div (four.mul ha)).form
  simp only [hd.isZero] at e
  split at e
  · rename_i d0
    obtain rfl := Except.ok.inj e
    simpa only [slant, a0, d0, ite_true, ite_false] using flat
  rename_i d0
  have sq : (2 * a' * h' + b') * (2 * a' * h' + b') = b' * b' - 4 * a' * c' + 4 * a' * (a' * h' * h' + b' * h' + c') := by ring
  have abs : a.abs.Eq |a'| := by have := Surd.abs_spec ha.1; exact ⟨this.1, by rw [this.2, ha.2]⟩
  have done : ∀ {x : Val} {v : ℝ}, x.Eq v → v = lean a' b' c' h' →
      (rootOf "a quadric's slant" a.abs >>= fun w => .ok (Val.ofSurd ((2 * a * h + b) * r / (4 * a)) -
        Val.ofSurd ((b * b - 4 * a * c) / (8 * a * w)) * x)) = Except.ok s → s.Eq (slant a' b' c' h') := by
    intro x v hx hv e
    obtain ⟨w, hw, e⟩ := root_run abs e
    obtain rfl := Except.ok.inj e
    have := flat.sub ((hd.div (((eqNat 8).mul ha).mul hw)).form.mul hx)
    simpa only [slant, a0, d0, ite_false, hv] using this
  simp only [ha.neg_iff] at e
  split at e
  · rename_i an
    have dp : 0 < b' * b' - 4 * a' * c' := by
      nlinarith [mul_self_nonneg (2 * a' * h' + b'), mul_pos_of_neg_of_neg an (neg_lt_zero.2 pos)]
    obtain ⟨t, ht, e⟩ := root_run hd e
    have lt : |-(2 * a' * h' + b') / √(b' * b' - 4 * a' * c')| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.2 dp), div_le_one (Real.sqrt_pos.2 dp)]
      exact Real.abs_le_sqrt (by nlinarith [mul_pos_of_neg_of_neg an (neg_lt_zero.2 pos)])
    have arc := (((eqOf (1 / 2)).form.mul Val.pi_spec).sub (acos_eq (hk.neg.div ht) (abs_le.1 lt).1 (abs_le.1 lt).2))
    refine done arc ?_ e
    simp only [lean, an, ite_true]; push_cast; ring
  rename_i an
  have ap : 0 < a' := lt_of_le_of_ne (not_lt.1 an) (Ne.symm a0)
  -- Either way it is the area cosine of a number not below 1, with the sign of `k`.
  have last : ∀ {x : Surd} {v : ℝ}, x.Eq √v → 1 ≤ v → (2 * a' * h' + b' = 0 → v = 1) →
      v = (if 0 < b' * b' - 4 * a' * c' then (2 * a' * h' + b') * (2 * a' * h' + b') / (b' * b' - 4 * a' * c')
        else 4 * a' * √(a' * h' * h' + b' * h' + c') * √(a' * h' * h' + b' * h' + c') / -(b' * b' - 4 * a' * c')) →
      (Face.signed (decide ((2 * a * h + b).sign > 0)) (Val.acosh x)).Eq (lean a' b' c' h') := by
    intro x v hx v1 k0 ev
    have arc := acosh_eq hx (by rw [Real.one_le_sqrt]; exact v1)
    simp only [lean, an, ite_false, ← ev]
    unfold Face.signed
    rcases lt_trichotomy (2 * a' * h' + b') 0 with k | k | k
    · have : ¬ (2 * a * h + b).sign > 0 := by rw [hk.pos_iff]; exact k.le.not_gt
      simp only [this, decide_false, Bool.false_eq_true, ite_false, sign_neg k]
      simpa using arc.neg
    · have : ¬ (2 * a * h + b).sign > 0 := by rw [hk.pos_iff, k]; exact lt_irrefl _
      simp only [this, decide_false, Bool.false_eq_true, ite_false, k, _root_.sign_zero]
      rw [k0 k, Real.sqrt_one, arcosh_zero] at arc
      simpa using arc.neg
    · have : (2 * a * h + b).sign > 0 := hk.pos_iff.2 k
      simp only [this, decide_true, ite_true, sign_pos k]
      simpa using arc
  simp only [hd.pos_iff] at e
  have q := mul_pos ap pos
  split at e
  · rename_i dp
    obtain ⟨x, hx, e⟩ := root_run ((hk.mul hk).div hd) e
    exact done (last hx ((one_le_div dp).2 (by linarith)) (fun k => by rw [k] at sq; linarith) (by rw [ite_eq_left dp])) rfl e
  · rename_i dp
    have dn : 0 < -(b' * b' - 4 * a' * c') := by
      have := lt_of_le_of_ne (not_lt.1 dp) d0; linarith
    obtain ⟨x, hx, e⟩ := root_run (((four.mul ha).mul hr).mul hr |>.div hd.neg) e
    have g : 4 * a' * √(a' * h' * h' + b' * h' + c') * √(a' * h' * h' + b' * h' + c') = 4 * a' * (a' * h' * h' + b' * h' + c') := by
      rw [mul_assoc (4 * a'), rr]
    refine done (last hx ?_ (fun k => ?_) (by rw [ite_eq_right dp])) rfl e
    · rw [g, one_le_div dn]; nlinarith [mul_self_nonneg (2 * a' * h' + b')]
    · rw [g, div_eq_one_iff_eq dn.ne']; rw [k] at sq; linarith

/-- **What the kernel adds up from one height to another is the integral of the root between them.** -/
theorem rootSum_spec {a b c lo hi : Surd} {s t : Val} {a' b' c' lo' hi' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c')
    (hl : lo.Eq lo') (hh : hi.Eq hi') (le : lo' ≤ hi') (pos : ∀ x ∈ Set.Icc lo' hi', 0 < a' * x * x + b' * x + c')
    (e : Face.rootSum a b c lo = .ok s) (f : Face.rootSum a b c hi = .ok t) :
    (t - s).Eq (∫ x in lo'..hi', √(a' * x * x + b' * x + c')) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := slant a' b' c')]
  · exact (rootSum_eq ha hb hc hh (pos _ ⟨le, le_rfl⟩) f).sub (rootSum_eq ha hb hc hl (pos _ ⟨le_rfl, le⟩) e)
  · intro x hx; rw [Set.uIcc_of_le le] at hx; exact slant_deriv (pos x hx)
  · exact (by fun_prop : Continuous fun x => √(a' * x * x + b' * x + c')).intervalIntegrable _ _

/-! ### A ring's area and what it adds to the volume, in the turn round its tube -/

/-- What `ringTo` is worth. -/
noncomputable def ringed (R r v : ℝ) : ℝ × ℝ :=
  (R * r * v + r * r * sin v, 3 / 2 * R * r * r * v + r * ((R * R + r * r) * sin v + R * r * sin v * cos v / 2))

theorem Val.Eq.add {x y : Val} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x + y).Eq (v + w) :=
  ⟨(Val.add_spec a.1 b.1).1, by rw [(Val.add_spec a.1 b.1).2, a.2, b.2]⟩

/-- **The kernel's two sums are `ringed`,** of which the slopes are the ring's area and its part of `(x - c) · n`, to a
radian about the axis. -/
theorem ringTo_spec {R r cs sn : Surd} {v : Val} {R' r' t : ℝ} (hR : R.Eq R') (hr : r.Eq r') (hv : v.Eq t) (hc : cs.Eq (cos t))
    (hs : sn.Eq (sin t)) : (Face.ringTo R r v (cs, sn)).1.Eq (ringed R' r' t).1 ∧ (Face.ringTo R r v (cs, sn)).2.Eq (ringed R' r' t).2 ∧
    HasDerivAt (fun t => (ringed R' r' t).1) (r' * (R' + r' * cos t)) t ∧
    HasDerivAt (fun t => (ringed R' r' t).2) (r' * (r' + R' * cos t) * (R' + r' * cos t)) t := by
  have h := eqOf (3 / 2)
  push_cast at h
  refine ⟨((hR.mul hr).form.mul hv).add ((hr.mul hr).mul hs).form,
    ((((h.mul hR).mul hr).mul hr).form.mul hv).add
      (hr.mul ((((hR.mul hR).add (hr.mul hr)).mul hs).add ((((hR.mul hr).mul hs).mul hc).div (eqNat 2)))).form, ?_, ?_⟩
  · exact (((hasDerivAt_id' t).const_mul (R' * r')).fun_add ((hasDerivAt_sin t).const_mul (r' * r'))).congr_deriv (by ring)
  · refine (((hasDerivAt_id' t).const_mul (3 / 2 * R' * r' * r')).fun_add ((((hasDerivAt_sin t).const_mul (R' * R' + r' * r')).fun_add
      ((((hasDerivAt_sin t).const_mul (R' * r')).fun_mul (hasDerivAt_cos t)).div_const 2)).const_mul r')).congr_deriv ?_
    linear_combination (-(R' * r' * r') / 2) * sin_sq_add_cos_sq t

end LeanKernel
