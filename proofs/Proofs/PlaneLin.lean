import Proofs.Specs

/-!
# The affine function of a plane

In this file we define the affine function `n · x - d` of a plane of the kernel, and prove what the proofs about solids
of planes near a point (`Proofs/Local.lean`) need of it. These facts hold for planes alone; for a surface of any other
kind the function is zero.

## Main definitions

* `LeanKernel.lin`: the affine function of a plane.
* `LeanKernel.normalOf`: the normal of a plane.

## Main statements

* `LeanKernel.sideAt_plane`: the side of a point from a plane is the sign of the plane's affine function.
* `LeanKernel.lin_mix`, `LeanKernel.lin_at`: the function is affine, with the normal as its linear part.

## Tags

plane, affine function, normal, side
-/

namespace LeanKernel

open Spec Matrix

/-- The affine function of a plane, `n · x - d`, which is zero on it and negative inside; zero for other surfaces. -/
noncomputable def lin : Surf → R3 → ℝ
  | .plane n d, x => dot (pt n) x - d.val
  | _, _ => 0

/-- The normal of a plane; zero for other surfaces. -/
noncomputable def normalOf : Surf → R3
  | .plane n _ => pt n
  | _ => 0

/-- The side of a point from a plane is the sign of the plane's affine function there. -/
theorem sideAt_plane (n : P3) (d : Surd) (x : R3) :
    (Surf.plane n d).sideAt (V3.at_ x) = SignType.sign (lin (.plane n d) x) := by
  show SignType.sign ((V3.of n : V3 ℝ).dot (V3.at_ x) - d.val) = _
  simp only [lin, dot, Fin.sum_univ_three, V3.dot, V3.of, V3.at_, pt, Arith.of, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem continuous_lin (f : Surf) : Continuous (lin f) := by
  cases f <;> first | exact continuous_const |
    (show Continuous fun x => dot _ x - _; simp only [dot, Fin.sum_univ_three]; fun_prop)

theorem lin_mix (f : Surf) {a b : ℝ} (ab : a + b = 1) (p q : R3) :
    lin f (a • p + b • q) = a * lin f p + b * lin f q := by
  cases f
  case plane n d =>
    simp only [lin, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination d.val * ab
  all_goals simp [lin]

theorem lin_at {f : Surf} {m : R3} (h : lin f m = 0) (x : R3) : lin f x = dot (normalOf f) (x - m) := by
  cases f
  case plane n d =>
    simp only [lin, normalOf, dot, Fin.sum_univ_three, Pi.sub_apply] at h ⊢
    linear_combination h
  all_goals simp [lin, normalOf, dot]

end LeanKernel
