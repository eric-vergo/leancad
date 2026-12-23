import Proofs.Quadratic

/-!
# The principal semi-axes of an ellipse

This file proves that `squared` finds the principal semi-axes of an ellipse. Given two conjugate semi-axes `u` and `w`,
it returns both rotated together by an angle, `u cos + w sin` and `w cos - u sin`. These trace the same ellipse, are
perpendicular to each other, and the longer comes first.

## Main definitions

* `LeanKernel.Squared u w U W`: `U` and `W` are `u` and `w` rotated together, perpendicular, the longer first.

## Main statements

* `LeanKernel.Squared.same`: semi-axes rotated together trace the same ellipse.
* `LeanKernel.squared_spec`: `squared` returns the principal semi-axes, the longer first.

## Tags

ellipse, principal axes, conjugate diameters, semi-axis
-/

namespace LeanKernel

open scoped Quick
open Surd

/-- `Squared u w U W` holds when `U` and `W` are the semi-axes `u` and `w` rotated together by an angle,
perpendicular to each other, with `U` the longer. -/
def Squared (u w U W : V3 ℝ) : Prop :=
  ∃ co si : ℝ, co ^ 2 + si ^ 2 = 1 ∧ U = u.smul co + w.smul si ∧ W = w.smul co - u.smul si ∧ U.dot W = 0 ∧
    W.dot W ≤ U.dot U

/-- Semi-axes rotated together trace the same ellipse: each point of one is a point of the other. -/
theorem Squared.same {u w U W : V3 ℝ} (h : Squared u w U W) {c s : ℝ} (cs : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s' : ℝ, c' ^ 2 + s' ^ 2 = 1 ∧ u.smul c + w.smul s = U.smul c' + W.smul s' := by
  obtain ⟨co, si, one, rfl, rfl, -, -⟩ := h
  refine ⟨c * co + s * si, s * co - c * si, by linear_combination (co ^ 2 + si ^ 2) * cs + one, ?_⟩
  refine V3.ext' ?_ ?_ ?_ <;> simp only [V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]
  · linear_combination -(c * u.x + s * w.x) * one
  · linear_combination -(c * u.y + s * w.y) * one
  · linear_combination -(c * u.z + s * w.z) * one

/-- Putting the longer semi-axis first preserves `Squared`: when the second is longer, the pair is rotated by a further
quarter turn. -/
theorem squared_longer {u w U W : V3 ℝ} {co si : ℝ} (one : co ^ 2 + si ^ 2 = 1) (hU : U = u.smul co + w.smul si)
    (hW : W = w.smul co - u.smul si) (o : U.dot W = 0) (swap : Bool) (hs : swap = true → U.dot U < W.dot W)
    (hn : swap = false → W.dot W ≤ U.dot U) :
    Squared u w (if swap then W else U) (if swap then ⟨-U.x, -U.y, -U.z⟩ else W) := by
  cases swap
  · exact ⟨co, si, one, hU, hW, o, hn rfl⟩
  · refine ⟨-si, co, by linear_combination one, ?_, ?_, ?_, ?_⟩
    · rw [hW]; apply V3.ext' <;> simp only [V3.smul, sub_x, sub_y, sub_z, add_x, add_y, add_z, ite_true] <;> ring
    · rw [hU]; apply V3.ext' <;> simp only [V3.smul, sub_x, sub_y, sub_z, add_x, add_y, add_z, ite_true] <;> ring
    · simp only [V3.dot, ite_true] at o ⊢; linear_combination -o
    · have := hs rfl; simp only [V3.dot, ite_true] at this ⊢; linarith

theorem shorter {U W : P3} (hU : U.Fit) (hW : W.Fit) :
    ((U.dot U - W.dot W).sign < 0 ↔ U.real.dot U.real < W.real.dot W.real) := by
  rw [sign_spec (sub_fit (fit_dot hU hU) (fit_dot hW hW)).1, val_sub, real_dot hU hU, real_dot hW hW]
  rcases lt_trichotomy (U.real.dot U.real - W.real.dot W.real) 0 with k | k | k
  · simp [sign_neg k]; linarith
  · simp [k]; linarith
  · simp [sign_pos k]; linarith

/-- The pair, kept or rotated by a quarter turn according to which is longer, satisfies `Squared`. -/
theorem longer_spec {U W : P3} (hU : U.Fit) (hW : W.Fit) {u w : V3 ℝ} {co si : ℝ} (one : co ^ 2 + si ^ 2 = 1)
    (eU : U.real = u.smul co + w.smul si) (eW : W.real = w.smul co - u.smul si) (o : U.real.dot W.real = 0) {A B : P3}
    (h : (if (U.dot U - W.dot W).sign < 0 then (W, -U) else (U, W)) = (A, B)) : A.Fit ∧ B.Fit ∧ Squared u w A.real B.real := by
  split_ifs at h with c
  · cases h
    have := squared_longer one eU eW o true (fun _ => (shorter hU hW).1 c) (fun q => by cases q)
    simp only [ite_true] at this
    exact ⟨hW, fit_neg3 hU, by rw [real_neg3]; exact this⟩
  · cases h
    have := squared_longer one eU eW o false (fun q => by cases q) (fun _ => not_lt.1 fun k => c ((shorter hU hW).2 k))
    simp only [Bool.false_eq_true, ite_false] at this
    exact ⟨hU, hW, this⟩

/-- `squared` returns the principal semi-axes of the ellipse with conjugate semi-axes `u` and `w`, the longer first. -/
theorem squared_spec {u w U W : P3} (hu : u.Fit) (hw : w.Fit) (h : squared u w = .ok (U, W)) :
    U.Fit ∧ W.Fit ∧ Squared u.real w.real U.real W.real := by
  unfold squared at h
  by_cases z : (u.dot w).isZero = true
  · rw [if_pos z] at h
    have h := Except.ok.inj h
    have o : u.real.dot w.real = 0 := by rw [← real_dot hu hw]; exact (isZero_spec (fit_dot hu hw)).1 z
    exact longer_spec hu hw (co := 1) (si := 0) (by norm_num)
      (by apply V3.ext' <;> simp [V3.smul, add_x, add_y, add_z]) (by apply V3.ext' <;> simp [V3.smul, sub_x, sub_y, sub_z]) o h
  · rw [if_neg z] at h
    have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
    have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
    have two : (2 : Surd).Fit := Surd.fit_ofRat 2
    have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
    have fH := (sub_fit (fit_dot hu hu) (fit_dot hw hw)).1
    have fd := mf two (fit_dot hu hw)
    dsimp only at h
    cases e1 : rootOf "an ellipse's axes" ((u.dot u - w.dot w) * (u.dot u - w.dot w) + 2 * u.dot w * (2 * u.dot w)) with
    | error _ => rw [e1] at h; cases h
    | ok R =>
    rw [e1] at h
    dsimp only [bind, Except.bind] at h
    cases e2 : rootOf "an ellipse's axes" ((u.dot u - w.dot w + R) * (u.dot u - w.dot w + R) + 2 * u.dot w * (2 * u.dot w)) with
    | error _ => rw [e2] at h; cases h
    | ok L =>
    rw [e2] at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    have fR0 := (add_fit (mf fH fH) (mf fd fd)).1
    obtain ⟨fR, vR⟩ := rootOf_spec fR0 e1
    have fX := (add_fit fH fR).1
    have fL0 := (add_fit (mf fX fX) (mf fd fd)).1
    obtain ⟨fL, vL⟩ := rootOf_spec fL0 e2
    have Li := inv_spec fL
    have hH : (u.dot u - w.dot w).val = u.real.dot u.real - w.real.dot w.real := by
      rw [val_sub, real_dot hu hu, real_dot hw hw]
    have hD : (2 * u.dot w).val = 2 * u.real.dot w.real := by rw [mv two (fit_dot hu hw), v2, real_dot hu hw]
    have d0 : u.real.dot w.real ≠ 0 := fun q => z ((isZero_spec (fit_dot hu hw)).2 (by rw [real_dot hu hw]; exact q))
    have vX : (u.dot u - w.dot w + R).val = u.real.dot u.real - w.real.dot w.real + R.val := by rw [val_add, hH]
    rw [val_add, mv fH fH, mv fd fd, hH, hD] at vR
    rw [val_add, mv fX fX, mv fd fd, vX, hD] at vL
    generalize hA : u.real.dot u.real = A at *
    generalize hB : w.real.dot w.real = B at *
    generalize hC : u.real.dot w.real = C at *
    have RR : R.val ^ 2 = (A - B) ^ 2 + (2 * C) ^ 2 := by
      rw [vR, Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring
    have LL : L.val ^ 2 = (A - B + R.val) ^ 2 + (2 * C) ^ 2 := by
      rw [vL, Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring
    have L0 : L.val ≠ 0 := fun q => by
      rw [q] at LL; nlinarith [sq_nonneg (A - B + R.val), sq_pos_of_ne_zero (mul_ne_zero (two_ne_zero (α := ℝ)) d0)]
    have one : ((A - B + R.val) * L.inv.val) ^ 2 + (2 * C * L.inv.val) ^ 2 = 1 := by
      rw [Li.2, mul_pow, mul_pow, ← add_mul, ← LL, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 L0)]
    have fU0 := fit_add3 (fit_smul fX hu) (fit_smul fd hw)
    have fW0 := fit_sub3 (fit_smul fX hw) (fit_smul fd hu)
    have eU : (V3.smul L.inv (V3.smul (u.dot u - w.dot w + R) u + V3.smul (2 * u.dot w) w)).real =
        u.real.smul ((A - B + R.val) * L.inv.val) + w.real.smul (2 * C * L.inv.val) := by
      rw [real_smul Li.1 fU0, real_add, real_smul fX hu, real_smul fd hw, vX, hD]
      apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
    have eW : (V3.smul L.inv (V3.smul (u.dot u - w.dot w + R) w - V3.smul (2 * u.dot w) u)).real =
        w.real.smul ((A - B + R.val) * L.inv.val) - u.real.smul (2 * C * L.inv.val) := by
      rw [real_smul Li.1 fW0, real_sub3, real_smul fX hw, real_smul fd hu, vX, hD]
      apply V3.ext' <;> simp only [V3.smul, sub_x, sub_y, sub_z] <;> ring
    have o : (V3.smul L.inv (V3.smul (u.dot u - w.dot w + R) u + V3.smul (2 * u.dot w) w)).real.dot
        (V3.smul L.inv (V3.smul (u.dot u - w.dot w + R) w - V3.smul (2 * u.dot w) u)).real = 0 := by
      rw [eU, eW]
      have turn : ∀ co si : ℝ, (u.real.smul co + w.real.smul si).dot (w.real.smul co - u.real.smul si) =
          co * si * (w.real.dot w.real - u.real.dot u.real) + (co ^ 2 - si ^ 2) * u.real.dot w.real := fun co si => by
        simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
      rw [turn, hA, hB, hC]
      linear_combination L.inv.val ^ 2 * C * RR
    exact longer_spec (fit_smul Li.1 fU0) (fit_smul Li.1 fW0) one eU eW o (Except.ok.inj h)

end LeanKernel
