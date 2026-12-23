import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# The plane of a mitred chamfer

A mitred chamfer cuts the convex edge between two flat faces by the plane through the lines at the same distance into
both faces. The kernel finds that plane from three points on it and a fourth inside. This file shows that it is
`(u₁ + u₂) · x ≤ h₁ + h₂ - d √(1 - (u₁ · u₂)²)`, in the faces' unit normals and offsets, which depends on nothing but
the two faces and the distance.

* `perp_cross`: a vector square to `v` and `w` is a multiple of `v × w`.
* `into_dot`: the unit direction into one face, square to the edge, meets the other face's normal at `-√(1 - c²)`.
* `bevel_plane`: the kernel's half-space is the one above.
-/

open Matrix

namespace LeanKernel.Mitre

/-- A vector square to two others is a multiple of their cross product: of `c = v × w`, `|c|² N = (N · c) c`. -/
theorem perp_cross {N v w : Fin 3 → ℝ} (hv : N ⬝ᵥ v = 0) (hw : N ⬝ᵥ w = 0) :
    ((v ⨯₃ w) ⬝ᵥ (v ⨯₃ w)) • N = (N ⬝ᵥ (v ⨯₃ w)) • (v ⨯₃ w) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply] at hv hw ⊢
  ext k
  fin_cases k <;> simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (((w 1) * (((v 0) * (w 1) - (v 1) * (w 0))) - (w 2) * (((v 2) * (w 0) - (v 0) * (w 2))))) * hv + (((((v 2) * (w 0) - (v 0) * (w 2))) * (v 2) - (((v 0) * (w 1) - (v 1) * (w 0))) * (v 1))) * hw
  · linear_combination (((w 2) * (((v 1) * (w 2) - (v 2) * (w 1))) - (w 0) * (((v 0) * (w 1) - (v 1) * (w 0))))) * hv + (((((v 0) * (w 1) - (v 1) * (w 0))) * (v 0) - (((v 1) * (w 2) - (v 2) * (w 1))) * (v 2))) * hw
  · linear_combination (((w 0) * (((v 2) * (w 0) - (v 0) * (w 2))) - (w 1) * (((v 1) * (w 2) - (v 2) * (w 1))))) * hv + (((((v 1) * (w 2) - (v 2) * (w 1))) * (v 1) - (((v 2) * (w 0) - (v 0) * (w 2))) * (v 0))) * hw

/-- The unit direction `i` into the first face, square to the edge `e` and to the face's unit normal `u₁`, meets the
second face's unit normal at `-√(1 - c²)`, where `c = u₁ · u₂`. -/
theorem into_dot {u₁ u₂ e i : Fin 3 → ℝ} (h₁ : u₁ ⬝ᵥ u₁ = 1) (h₂ : u₂ ⬝ᵥ u₂ = 1) (k0 : u₁ ⨯₃ u₂ ≠ 0) (e0 : e ≠ 0)
    (e₁ : e ⬝ᵥ u₁ = 0) (e₂ : e ⬝ᵥ u₂ = 0) (ii : i ⬝ᵥ i = 1) (i₁ : i ⬝ᵥ u₁ = 0) (ie : i ⬝ᵥ e = 0)
    (i₂ : i ⬝ᵥ u₂ < 0) : i ⬝ᵥ u₂ = -Real.sqrt (1 - (u₁ ⬝ᵥ u₂) ^ 2) := by
  set k := u₁ ⨯₃ u₂
  -- The edge lies along `k`, and so `i`, square to the edge, is square to `k`.
  have ek := perp_cross e₁ e₂
  have kk : k ⬝ᵥ k ≠ 0 := fun h => k0 (dotProduct_self_eq_zero.1 h)
  have ik : i ⬝ᵥ k = 0 := by
    have := congrArg (i ⬝ᵥ ·) ek
    simp only [dotProduct_smul, smul_eq_mul, ie, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd (by rw [h, zero_smul] at ek; exact (smul_eq_zero.1 ek).resolve_left kk) e0
    · exact h
  -- Square to `u₁` and to `k`, `i` lies along `u₁ × k = c u₁ - u₂`.
  have im := perp_cross i₁ ik
  have m : u₁ ⨯₃ k = (u₁ ⬝ᵥ u₂) • u₁ - (u₁ ⬝ᵥ u₁) • u₂ := by
    rw [cross_cross_eq_smul_sub_smul']
  rw [m, h₁, one_smul] at im
  have := congrArg (i ⬝ᵥ ·) im
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_sub, sub_dotProduct, smul_dotProduct, ii, i₁, h₁, h₂,
    dotProduct_comm u₂ u₁, mul_zero, mul_one, zero_sub] at this
  have sq : (i ⬝ᵥ u₂) ^ 2 = 1 - (u₁ ⬝ᵥ u₂) ^ 2 := by nlinarith [this]
  rw [← sq, Real.sqrt_sq_eq_abs, abs_of_neg i₂, neg_neg]

/-- The plane of a mitred chamfer. On the edge through `p` between the faces with unit normals `u₁`, `u₂` and
`uₖ · p = hₖ`, with `i` and `j` the unit directions into each face square to the edge `e`: the half-space through the
lines at distance `d` into both faces, on the side of `p + 2d (i + j)`, is `(u₁ + u₂) · x ≤ h₁ + h₂ - d √(1 - c²)`. -/
theorem bevel_plane {u₁ u₂ e i j p : Fin 3 → ℝ} {d : ℝ} (h₁ : u₁ ⬝ᵥ u₁ = 1) (h₂ : u₂ ⬝ᵥ u₂ = 1)
    (k0 : u₁ ⨯₃ u₂ ≠ 0) (e0 : e ≠ 0) (e₁ : e ⬝ᵥ u₁ = 0) (e₂ : e ⬝ᵥ u₂ = 0)
    (ii : i ⬝ᵥ i = 1) (i₁ : i ⬝ᵥ u₁ = 0) (ie : i ⬝ᵥ e = 0) (i₂ : i ⬝ᵥ u₂ < 0)
    (jj : j ⬝ᵥ j = 1) (j₂ : j ⬝ᵥ u₂ = 0) (je : j ⬝ᵥ e = 0) (j₁ : j ⬝ᵥ u₁ < 0) (d0 : 0 < d) (x : Fin 3 → ℝ) :
    let A := p + d • i
    let N₀ := e ⨯₃ (p + d • j - A)
    let N := if 0 < N₀ ⬝ᵥ (p + (2 * d) • (i + j) - A) then -N₀ else N₀
    (N ⬝ᵥ x ≤ N ⬝ᵥ A ↔ (u₁ + u₂) ⬝ᵥ x ≤ u₁ ⬝ᵥ p + u₂ ⬝ᵥ p - d * Real.sqrt (1 - (u₁ ⬝ᵥ u₂) ^ 2)) := by
  intro A N₀ N
  set s := Real.sqrt (1 - (u₁ ⬝ᵥ u₂) ^ 2)
  have si : i ⬝ᵥ u₂ = -s := into_dot h₁ h₂ k0 e0 e₁ e₂ ii i₁ ie i₂
  have sj : j ⬝ᵥ u₁ = -s := by
    have := into_dot h₂ h₁ (by rw [← cross_anticomm]; exact neg_ne_zero.2 k0) e0 e₂ e₁ jj j₂ je j₁
    rwa [dotProduct_comm u₂ u₁] at this
  have s0 : 0 < s := by linarith [si, i₂]
  set M := u₁ + u₂
  have Mi : M ⬝ᵥ i = -s := by rw [add_dotProduct, dotProduct_comm u₁, dotProduct_comm u₂, i₁, si, zero_add]
  have Mj : M ⬝ᵥ j = -s := by rw [add_dotProduct, dotProduct_comm u₁, dotProduct_comm u₂, j₂, sj, add_zero]
  have Me : M ⬝ᵥ e = 0 := by rw [add_dotProduct, dotProduct_comm u₁, dotProduct_comm u₂, e₁, e₂, add_zero]
  have BA : p + d • j - A = d • (j - i) := by simp only [A, smul_sub]; abel
  have MB : M ⬝ᵥ (p + d • j - A) = 0 := by
    rw [BA, dotProduct_smul, dotProduct_sub, Mi, Mj, sub_self, smul_zero]
  -- `M` is square to the edge and to the line between the two setback lines, so it lies along `N₀`.
  have par := perp_cross Me MB
  have NN : 0 < N₀ ⬝ᵥ N₀ := by
    rw [cross_dot_cross, BA]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_sub, sub_dotProduct, ie, je,
      dotProduct_comm e i, dotProduct_comm e j]
    have ji : 0 < (j - i) ⬝ᵥ (j - i) := by
      refine lt_of_le_of_ne (dotProduct_self_star_nonneg _) (Ne.symm fun h => ?_)
      have := congrArg (fun v => v ⬝ᵥ u₁) (dotProduct_self_eq_zero.1 h)
      rw [sub_dotProduct, zero_dotProduct, sj, i₁] at this
      linarith
    simp only [dotProduct_sub, sub_dotProduct] at ji
    have ee : 0 < e ⬝ᵥ e := lt_of_le_of_ne (dotProduct_self_star_nonneg _) (Ne.symm fun h => e0 (dotProduct_self_eq_zero.1 h))
    simp only [mul_zero, sub_zero]
    nlinarith [mul_pos ee (mul_pos (mul_pos d0 d0) ji)]
  -- For every `y`, `|N₀|² (M · y) = μ (N₀ · y)`.
  set μ := M ⬝ᵥ N₀
  have key : ∀ y, (N₀ ⬝ᵥ N₀) * (M ⬝ᵥ y) = μ * (N₀ ⬝ᵥ y) := fun y => by
    have := congrArg (· ⬝ᵥ y) par
    simpa only [smul_dotProduct, smul_eq_mul] using this
  have MD : M ⬝ᵥ (p + (2 * d) • (i + j) - A) = -(3 * d * s) := by
    have : p + (2 * d) • (i + j) - A = d • i + (2 * d) • j := by simp only [A, smul_add, two_mul, add_smul]; abel
    rw [this, dotProduct_add, dotProduct_smul, dotProduct_smul, Mi, Mj, smul_eq_mul, smul_eq_mul]; ring
  have kD := key (p + (2 * d) • (i + j) - A)
  rw [MD] at kD
  have Mx : ∀ y, M ⬝ᵥ y ≤ M ⬝ᵥ A ↔ M ⬝ᵥ y ≤ u₁ ⬝ᵥ p + u₂ ⬝ᵥ p - d * s := fun y => by
    have : M ⬝ᵥ A = u₁ ⬝ᵥ p + u₂ ⬝ᵥ p - d * s := by
      simp only [A, dotProduct_add, dotProduct_smul, Mi, smul_eq_mul, M, add_dotProduct]; ring
    rw [this]
  rw [← Mx]
  have kx := key (x - A)
  simp only [dotProduct_sub] at kx
  simp only [N]
  split_ifs with h
  · -- The inside point is on the far side of `N₀`, so `μ < 0`.
    have μ0 : μ < 0 := by nlinarith [mul_pos (mul_pos d0 s0) NN]
    simp only [neg_dotProduct, neg_le_neg_iff]
    constructor
    · intro hx; nlinarith
    · intro hx; nlinarith
  · have h' : N₀ ⬝ᵥ (p + (2 * d) • (i + j) - A) < 0 := by
      rcases (not_lt.1 h).lt_or_eq with h | h
      · exact h
      · rw [h, mul_zero] at kD; nlinarith [mul_pos (mul_pos d0 s0) NN]
    have μ0 : 0 < μ := by nlinarith [mul_pos (mul_pos d0 s0) NN]
    constructor
    · intro hx; nlinarith
    · intro hx; nlinarith

end LeanKernel.Mitre
