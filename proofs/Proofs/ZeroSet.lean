import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The zero set of a real polynomial has measure zero

In this file we prove that the zero set of a polynomial in finitely many real variables that is not
the zero polynomial has Lebesgue measure zero.

The proof is by induction on the number of variables. A polynomial in `n + 1` variables that is not
zero is a polynomial in the first variable whose leading coefficient is a polynomial in the other
`n` variables that is not zero. Where that coefficient does not vanish, which by induction is almost
everywhere, the polynomial has finitely many roots in the first variable. So almost every section
of the zero set is finite, and the zero set has measure zero by Tonelli's theorem.

## Main statements

* `MvPolynomial.volume_zeros_eq_zero`: the zero set of a nonzero polynomial on `ι → ℝ` has measure
  zero.
* `MvPolynomial.volume_zeros_euclideanSpace_eq_zero`: the same on `EuclideanSpace ℝ ι`.

## Tags

polynomial, zero set, null set, Lebesgue measure, algebraic set
-/

open MeasureTheory

namespace MvPolynomial

/-- The zero set of a polynomial in finitely many real variables is closed. -/
theorem isClosed_zeros {ι : Type*} (p : MvPolynomial ι ℝ) : IsClosed {x : ι → ℝ | eval x p = 0} :=
  isClosed_eq (continuous_eval p) continuous_const

/-- The zero set of a nonzero polynomial in `n` real variables has Lebesgue measure zero. -/
private theorem volume_zeros_fin {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    volume {x : Fin n → ℝ | eval x p = 0} = 0 := by
  induction n with
  | zero =>
    have e : {x : Fin 0 → ℝ | eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [eq_C_of_isEmpty p, eval_C]
      exact fun h => hp (by rw [eq_C_of_isEmpty p, h, C_0])
    rw [e, measure_empty]
  | succ n ih =>
    set q := finSuccEquiv ℝ n p with hq
    have q0 : q ≠ 0 := (EmbeddingLike.map_ne_zero_iff (f := finSuccEquiv ℝ n)).2 hp
    have null := ih (Polynomial.leadingCoeff_ne_zero.2 q0)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let T : Set (ℝ × (Fin n → ℝ)) := {z | eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p = 0}
    have mT : MeasurableSet T :=
      (isClosed_eq ((continuous_eval p).comp (by fun_prop)) continuous_const).measurableSet
    have pre : {x : Fin (n + 1) → ℝ | eval x p = 0} = e ⁻¹' T := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, Fin.cons_self_tail]
    rw [pre, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage
      mT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm mT]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have ae : ∀ᵐ s : Fin n → ℝ, eval s q.leadingCoeff ≠ 0 := measure_eq_zero_iff_ae_notMem.1 null
    filter_upwards [ae] with s hs
    have m0 : q.map (eval s) ≠ 0 := fun h => hs <| by
      have c := congrArg (fun r => r.coeff q.natDegree) h
      rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at c
    have sec : (fun y : ℝ => (y, s)) ⁻¹' T = {y | (q.map (eval s)).IsRoot y} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Polynomial.IsRoot.def, hq,
        eval_eq_eval_mv_eval']
    rw [sec]
    exact (Polynomial.finite_setOfPred_isRoot m0).measure_zero volume

/-- **The zero set of a nonzero polynomial has measure zero**: for a polynomial `p` in finitely many
real variables that is not the zero polynomial, the set of points where `p` vanishes has Lebesgue
measure zero. -/
theorem volume_zeros_eq_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    volume {x : ι → ℝ | eval x p = 0} = 0 := by
  let f := Fintype.equivFin ι
  have r0 : rename f p ≠ 0 := (map_ne_zero_iff _ (rename_injective f f.injective)).2 hp
  have pre : {x : ι → ℝ | eval x p = 0} =
      MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) f ⁻¹'
        {z | eval z (rename f p) = 0} := by
    ext x
    have c : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) f) x ∘ f = x :=
      funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) f x i
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_rename, c]
  rw [pre, (volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ)
    f).measure_preimage (isClosed_zeros _).measurableSet.nullMeasurableSet]
  exact volume_zeros_fin r0

/-- The zero set of a nonzero polynomial has measure zero in Euclidean space: for a polynomial `p`
in finitely many real variables that is not the zero polynomial, the set of points of
`EuclideanSpace ℝ ι` at whose coordinates `p` vanishes has Lebesgue measure zero. -/
theorem volume_zeros_euclideanSpace_eq_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p ≠ 0) : volume {x : EuclideanSpace ℝ ι | eval x.ofLp p = 0} = 0 := by
  have h := (PiLp.volume_preserving_ofLp ι).measure_preimage
    (isClosed_zeros p).measurableSet.nullMeasurableSet
  exact h.trans (volume_zeros_eq_zero hp)

end MvPolynomial
