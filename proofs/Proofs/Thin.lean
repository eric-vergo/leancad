import Proofs.Proper
import Proofs.Tame
import Proofs.ZeroSet

/-!
# The zero set of a surface's polynomial has volume zero

In this file we prove that the points of space at which the polynomial of a surface is zero have volume zero,
whenever that polynomial is not zero everywhere. The polynomial of a surface (`Surf.poly`) is computed with the
operations of a ring, so it is a polynomial in the three coordinates, in the sense of Mathlib's `MvPolynomial`, and
the zero set of such a polynomial has measure zero (`MvPolynomial.volume_zeros_euclideanSpace_eq_zero`).

It follows that a surface is tame (`Surf.Tame`) as soon as its two strict sides are open and it lies in the zero
set of its polynomial.

## Main definitions

* `LeanKernel.Surf.mv`: the polynomial of a surface, as a polynomial in three variables.

## Main statements

* `LeanKernel.Surf.eval_mv`: the value of `Surf.mv` at a point is the value of `Surf.poly`.
* `LeanKernel.Surf.volume_poly_eq_zero`: the zero set of a surface's polynomial has volume zero, if the polynomial
  is not zero at some point.
* `LeanKernel.Surf.Tame.of_sides`: a surface with open strict sides that lies in the zero set of its polynomial is
  tame, if the polynomial is not zero at some point.
* `LeanKernel.Surf.Tame.of_poly`: a surface whose side is the sign of its polynomial is tame, if the polynomial is
  not zero at some point.

## Tags

implicit surface, polynomial, zero set, null set, tame surface
-/

open MeasureTheory Set

namespace LeanKernel

/-- Polynomials in the three coordinates, with a number of the kernel read as the constant it denotes. -/
noncomputable instance : Arith (MvPolynomial (Fin 3) ℝ) := ⟨fun x => MvPolynomial.C x.val⟩

/-- `Evals x P y` holds when the polynomial `P` has the value `y` at the point `x`. -/
def Evals (x : R3) (P : MvPolynomial (Fin 3) ℝ) (y : ℝ) : Prop := MvPolynomial.eval x P = y

theorem evals_alike (x : R3) : Alike (Evals x) where
  add h k := by rw [Evals] at *; rw [map_add, h, k]
  sub h k := by rw [Evals] at *; rw [map_sub, h, k]
  mul h k := by rw [Evals] at *; rw [map_mul, h, k]
  of _ := MvPolynomial.eval_C _

/-- The polynomial of the surface `f`, as a polynomial in the three coordinates. -/
noncomputable def Surf.mv (f : Surf) : MvPolynomial (Fin 3) ℝ :=
  f.poly ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩

/-- The value of the polynomial of a surface whose numbers are fit, as a polynomial in the three coordinates, is
the value of `Surf.poly`. -/
theorem Surf.eval_mv {f : Surf} (hf : f.Fit) (x : R3) : MvPolynomial.eval x f.mv = f.poly (V3.at_ x) :=
  (evals_alike x).poly hf ⟨MvPolynomial.eval_X _, MvPolynomial.eval_X _, MvPolynomial.eval_X _⟩

/-- The polynomial of a surface whose numbers are fit is zero on a set of volume zero, if it is not zero at some
point. -/
theorem Surf.volume_poly_eq_zero {f : Surf} (hf : f.Fit) {y : V3 ℝ} (hy : f.poly y ≠ 0) :
    volume {x : Space | f.poly (coords x) = 0} = 0 := by
  have ne : f.mv ≠ 0 := fun h => hy <| by
    have e := f.eval_mv hf ![y.x, y.y, y.z]
    rw [h, map_zero] at e
    exact e.symm
  have e : {x : Space | f.poly (coords x) = 0} = {x : Space | MvPolynomial.eval x.ofLp f.mv = 0} := by
    ext x
    simp only [mem_ofPred_eq, f.eval_mv hf]
    rfl
  rw [e]
  exact MvPolynomial.volume_zeros_euclideanSpace_eq_zero ne

/-- The polynomial of a surface whose numbers are fit is a continuous function of the point. -/
theorem Surf.continuous_poly {f : Surf} (hf : f.Fit) : Continuous fun x : Space => f.poly (coords x) :=
  continuousOn_univ.1 (f.fn_analytic hf).continuousOn

/-- A surface whose numbers are fit is tame when its two strict sides are open, each point on it is a zero of its
polynomial, and its polynomial is not zero at some point. -/
theorem Surf.Tame.of_sides {f : Surf} (hf : f.Fit) (hi : IsOpen {x : Space | f.sideAt (coords x) < 0})
    (ho : IsOpen {x : Space | 0 < f.sideAt (coords x)}) (hz : ∀ p : V3 ℝ, f.sideAt p = 0 → f.poly p = 0)
    {y : V3 ℝ} (hy : f.poly y ≠ 0) : f.Tame where
  isOpen_inside := hi
  isOpen_outside := ho
  volume_on := measure_mono_null (fun _ hx => hz _ hx) (f.volume_poly_eq_zero hf hy)

/-- A surface whose numbers are fit, and whose side is the sign of its polynomial, is tame when its polynomial is
not zero at some point. -/
theorem Surf.Tame.of_poly {f : Surf} (hf : f.Fit) (h : ∀ p : V3 ℝ, f.sideAt p = SignType.sign (f.poly p))
    {y : V3 ℝ} (hy : f.poly y ≠ 0) : f.Tame :=
  .of_sign (g := fun x => f.poly (coords x)) (f.continuous_poly hf) (fun _ => h _) (f.volume_poly_eq_zero hf hy)

end LeanKernel
