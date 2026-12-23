import LeanCert.Tactic

/-!
# A fitted curve of a STEP file

Two round bars that cross meet in a curve that no STEP entity writes exactly, so the file has a spline fitted to it. This file
takes the first piece of that spline, with the decimals that the file of the solid `crossed-bars` has (`fileCurves` in
`Tests.lean`), and proves that all of it lies within `10⁻⁷`, the accuracy that the file states, of both bars.

The bounds on the two polynomials of degree 18 are found by LeanCert's `bernstein_bound`, and Lean's kernel checks them.

## Main statements

* `LeanKernel.Fitted.near_upright`, `LeanKernel.Fitted.near_across`: every point of the piece is within `10⁻⁷` of the bar of
  radius 1 about the third axis, and of the bar of radius 2 about the first.

## Tags

Bézier, B-spline, Bernstein polynomial, STEP, cylinder
-/

namespace LeanKernel.Fitted

/-- The Bézier polynomial of degree 9 with the coefficients `c`. -/
noncomputable def bezier (c : Fin 10 → ℝ) (t : ℝ) : ℝ := ∑ i : Fin 10, Nat.choose 9 i * c i * t ^ (i : ℕ) * (1 - t) ^ (9 - (i : ℕ))

/-- The first coordinate along the piece. -/
noncomputable def x : ℝ → ℝ :=
  bezier ![0, -0.0916363425959, -0.1813635943222, -0.2685911604731, -0.3528192906498,
    -0.4335404361201, -0.5101993867927, -0.5821933572925, -0.6488981351197, -0.7097038924495]

/-- The second coordinate along the piece. -/
noncomputable def y : ℝ → ℝ :=
  bezier ![-1, -1.0000000001036, -0.9905531270979, -0.9723341674418, -0.9458648695384,
    -0.9115651420063, -0.8698231568082, -0.8210565474891, -0.7657549956024, -0.7045000958425]

/-- The third coordinate along the piece. -/
noncomputable def z : ℝ → ℝ :=
  bezier ![1.7320508075689, 1.7320508076894, 1.7375049600677, 1.7480236938574, 1.762952396094,
    1.7814599789675, 1.8026005021512, 1.8253685226369, 1.8487571419005, 1.8718118535147]

/-- A length whose square is within `d (2 r - d)` of `r²` is within `d` of `r`. -/
theorem abs_sqrt_sub_le {q r d : ℝ} (hd : 0 ≤ d) (hr : d ≤ r) (lo : r ^ 2 - d * (2 * r - d) ≤ q) (hi : q ≤ r ^ 2 + d * (2 * r - d)) :
    |√q - r| ≤ d := by
  have l : r - d ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith)
  have h : √q ≤ r + d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [abs_le]; constructor <;> linarith

theorem upright_sq_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, 99999980000001 / 100000000000000 ≤ x t ^ 2 + y t ^ 2 := by
  simp only [x, y, bezier, Fin.sum_univ_succ]
  norm_num [Nat.choose]
  bernstein_bound

theorem upright_sq_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ^ 2 + y t ^ 2 ≤ 100000019999999 / 100000000000000 := by
  simp only [x, y, bezier, Fin.sum_univ_succ]
  norm_num [Nat.choose]
  bernstein_bound

/-- Every point of the piece is within `10⁻⁷` of the bar of radius 1 about the third axis. -/
theorem near_upright {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : |√(x t ^ 2 + y t ^ 2) - 1| ≤ 1 / 10 ^ 7 :=
  abs_sqrt_sub_le (by norm_num) (by norm_num) (le_trans (by norm_num) (upright_sq_ge t h)) ((upright_sq_le t h).trans (by norm_num))

theorem across_sq_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, 399999960000001 / 100000000000000 ≤ y t ^ 2 + z t ^ 2 := by
  simp only [y, z, bezier, Fin.sum_univ_succ]
  norm_num [Nat.choose]
  bernstein_bound

theorem across_sq_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 400000039999999 / 100000000000000 := by
  simp only [y, z, bezier, Fin.sum_univ_succ]
  norm_num [Nat.choose]
  bernstein_bound

/-- Every point of the piece is within `10⁻⁷` of the bar of radius 2 about the first axis. -/
theorem near_across {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : |√(y t ^ 2 + z t ^ 2) - 2| ≤ 1 / 10 ^ 7 :=
  abs_sqrt_sub_le (by norm_num) (by norm_num) (le_trans (by norm_num) (across_sq_ge t h)) ((across_sq_le t h).trans (by norm_num))

end LeanKernel.Fitted
