import Proofs.Poly
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Definite integrals of polynomials

This file proves that `LeanKernel.Poly.over p a b` is the integral of the polynomial `p` from `a` to `b`. The kernel
integrates by raising each power by one and dividing its coefficient by the new exponent.

## Main statements

* `LeanKernel.Poly.eval_row`: evaluating a polynomial at a well-formed value gives the real value of the polynomial.
* `LeanKernel.Poly.over_spec`: `Poly.over` is the integral of the polynomial.

## Tags

polynomial, antiderivative, definite integral, exact arithmetic
-/

open Polynomial

namespace LeanKernel.Poly

theorem eval_row {l : List Surd} {x : Surd} (hl : FitRow l) (hx : x.Fit) :
    (eval ⟨l⟩ x).Fit ∧ (eval ⟨l⟩ x).val = (row l).eval x.val := by
  unfold eval
  induction l with
  | nil => exact ⟨fit_zero, by simp [val_zero]⟩
  | cons a l ih =>
    have i := ih hl.tail
    have m := Surd.mul_fit hx i.1
    rw [List.foldr_cons]
    exact ⟨(Surd.add_fit hl.head m.1).1, by rw [Surd.val_add, Surd.val_mul hx.real i.1.real, i.2]; simp⟩

/-- Dividing each coefficient by one more than its index gives an antiderivative: with the indices starting at `n`,
the derivative of `X ^ (n + 1)` times the result is `X ^ n` times the original. -/
private theorem up_spec (l : List Surd) (n : ℕ) (hl : FitRow l) :
    FitRow ((l.zipIdx n).map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))) ∧
      derivative (X ^ (n + 1) * row ((l.zipIdx n).map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1)))) =
        X ^ n * row l := by
  induction l generalizing n with
  | nil => exact ⟨fun a m => by simp at m, by simp⟩
  | cons a l ih =>
    have i := ih (n + 1) hl.tail
    have t := Surd.mul_fit hl.head (Surd.fit_ofRat (mkRat 1 (n + 1)))
    rw [List.zipIdx_cons, List.map_cons]
    refine ⟨fun x m => ?_, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact t.1
      · exact i.1 x m
    · have v : (a * Surd.ofRat (mkRat 1 (n + 1))).val = a.val / (n + 1) := by
        rw [Surd.val_mul hl.head.real (Surd.fit_ofRat _).real, Surd.val_ofRat, Rat.mkRat_eq_div]; push_cast; ring
      rw [row_cons, v, mul_add, ← mul_assoc, ← pow_succ, derivative_add, i.2, row_cons, derivative_mul,
        derivative_X_pow, derivative_C]
      simp only [Nat.add_sub_cancel, mul_zero, add_zero]
      rw [mul_comm (C _) (X ^ n), mul_assoc, ← C_mul,
        show ((n + 1 : ℕ) : ℝ) * (a.val / ((n : ℝ) + 1)) = a.val by push_cast; field_simp]
      ring

/-- `Poly.over p a b` is the integral of the polynomial `p` from `a` to `b`. -/
theorem over_spec {p : Poly} {a b : Surd} (hp : FitRow p.c) (ha : a.Fit) (hb : b.Fit) :
    (p.over a b).Fit ∧ (p.over a b).val = ∫ t in a.val..b.val, p.real.eval t := by
  have U := up_spec p.c 0 hp
  simp only [zero_add, pow_one, pow_zero, one_mul] at U
  have F : FitRow (0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))) := fun x m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact fit_zero
    · exact U.1 x m
  have Q : row (0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))) =
      X * row (p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))) := by
    rw [row_cons, val_zero]; simp
  have Eb := eval_row F hb
  have Ea := eval_row F ha
  unfold «over»
  refine ⟨(Surd.sub_fit Eb.1 Ea.1).1, ?_⟩
  rw [Surd.val_sub, Eb.2, Ea.2, Q, show p.real = derivative (X * row (p.c.zipIdx.map fun (x, i) =>
    x * Surd.ofRat (mkRat 1 (i + 1)))) from U.2.symm]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Polynomial.hasDerivAt _ t)
    ((Polynomial.continuous _).intervalIntegrable _ _)).symm

end LeanKernel.Poly
