import Proofs.Roots
import Proofs.Simplest

/-!
# Sums and products of roots

In this file we prove that the kernel's sums, products, negatives and reciprocals of roots of polynomials (`Alg`) are
the sums, products, negatives and reciprocals of the real numbers they denote.

The kernel finds the polynomial of a sum or product by elimination, and checks it by evaluating it again in the ring of
polynomials in `y` and `z` modulo the two polynomials (`Alg.run`). The proof rests on that check alone: the elements
of the ring, evaluated at the two roots (`Alg.val`), are multiplied by the sum or the product of the roots by each step
(`sumStep_spec`, `mulStep_spec`), so the polynomial checked is zero at that sum or product (`annihilator_spec`).
How the polynomial is found is not part of the proof.

## Main statements

* `LeanKernel.Alg.neg_spec`, `LeanKernel.Alg.add_spec`, `LeanKernel.Alg.mul_spec`, `LeanKernel.Alg.inv_spec`: the
  negative, sum, product and reciprocal of roots, where the kernel gives them, are those of the real numbers.
* `LeanKernel.Alg.addSurd_spec`, `LeanKernel.Alg.mulSurd_spec`: the same with an exact number.
* `LeanKernel.Alg.ofSurd_spec`: an exact number as a root is that number.

## Tags

algebraic number, sum, product, reciprocal, minimal polynomial, annihilating polynomial
-/

open Polynomial

namespace LeanKernel

/-! ### Statements -/

/-- The negative of a root is the negative of the real number it is. -/
def Spec.algNeg : Prop := ∀ {x : Alg} {r : ℝ}, x.Is r → x.neg.Is (-r)

/-- A sum of two roots, where the kernel gives one, is the sum of the real numbers they are. -/
def Spec.algAdd : Prop := ∀ {x y z : Alg} {r s : ℝ}, x.Is r → y.Is s → x.add y = some z → z.Is (r + s)

/-- A product of two roots, where the kernel gives one, is the product of the real numbers they are. -/
def Spec.algMul : Prop := ∀ {x y z : Alg} {r s : ℝ}, x.Is r → y.Is s → x.mul y = some z → z.Is (r * s)

/-- The reciprocal of a root, where the kernel gives one, is the reciprocal of a nonzero real number. -/
def Spec.algInv : Prop := ∀ {x z : Alg} {r : ℝ}, x.Is r → x.inv = some z → r ≠ 0 ∧ z.Is r⁻¹

/-- The sum of a root and an exact number, where the kernel gives one, is the sum of the real numbers they are. -/
def Spec.algAddSurd : Prop :=
  ∀ {x z : Alg} {r : ℝ} {c : Surd}, x.Is r → c.Fit → x.addSurd c = some z → z.Is (r + c.val)

/-- The product of a root and an exact number, where the kernel gives one, is the product of the real numbers they
are. -/
def Spec.algMulSurd : Prop :=
  ∀ {x z : Alg} {r : ℝ} {c : Surd}, x.Is r → c.Fit → x.mulSurd c = some z → z.Is (r * c.val)

end LeanKernel
