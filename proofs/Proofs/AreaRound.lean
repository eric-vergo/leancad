import Proofs.PolygonArea
import Proofs.RoundArea

/-!
# The area inside a closed curve by the integral round it

This file states and proves Green's theorem for the area inside a simple closed curve of smooth pieces: it is half the integral of
`x dy - y dx` round the curve, or that with the other sign where the curve runs clockwise.

## Main definitions

* `LeanKernel.Spec.areaRound`: the statement.

## Main statements

* `LeanKernel.Spec.areaRound_holds`: the statement holds. The proof is in `Proofs/RoundArea.lean`.
* `LeanKernel.Planar.around_lines`: for straight pieces the integral is the sum of the shoelace formula.
* `LeanKernel.Planar.SimplePolygon.areaRound`: the statement for simple polygons.

## Tags

Green's theorem, Jordan curve, area
-/

open Set MeasureTheory

namespace LeanKernel

/-- The points that a simple closed curve of continuously differentiable pieces cuts off from far away have half the size of the
integral of `x dy - y dx` round it for their area, and that integral is not zero. The pieces may meet at corners and cusps, and
may stop on the way. -/
def Spec.areaRound : Prop := ∀ (γ γ' : ℕ → ℝ → ℝ × ℝ) (n : ℕ), Planar.ClosedCurve γ n →
  (∀ i < n, ContinuousOn (γ' i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ i) (γ' i s) (Icc 0 1) s) →
    MeasureTheory.volume (Planar.inside (Planar.track γ n)) = ENNReal.ofReal (|Planar.around γ γ' n| / 2) ∧
      Planar.around γ γ' n ≠ 0

theorem Spec.areaRound_holds : Spec.areaRound := fun _ _ _ h d => h.volume_inside d

namespace Planar

/-- Round a polygon the integral is twice the area by the shoelace formula. -/
theorem around_lines (v : ℕ → ℝ × ℝ) (n : ℕ) :
    around (fun i s => (1 - s) • v i + s • v (i + 1)) (fun i _ => v (i + 1) - v i) n = twiceArea v n := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ s : ℝ, area2 ((1 - s) • v i + s • v (i + 1)) (v (i + 1) - v i) = area2 (v i) (v (i + 1)) := fun s => by
    simp only [area2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  simp only [e, intervalIntegral.integral_const, sub_zero, one_smul]

theorem track_lines (v : ℕ → ℝ × ℝ) (n : ℕ) : track (fun i s => (1 - s) • v i + s • v (i + 1)) n = polygon v n := by
  simp only [track, polygon, segment_eq_image]

/-- What `Spec.areaRound` says holds for simple polygons, by the shoelace formula. -/
theorem SimplePolygon.areaRound {v : ℕ → ℝ × ℝ} {n : ℕ} (h : SimplePolygon v n) :
    let γ := fun i s => (1 - s) • v i + s • v (i + 1)
    let γ' := fun i (_ : ℝ) => v (i + 1) - v i
    volume (inside (track γ n)) = ENNReal.ofReal (|around γ γ' n| / 2) ∧ around γ γ' n ≠ 0 := by
  dsimp only
  rw [track_lines, around_lines]
  exact h.volume_inside

end Planar

end LeanKernel
