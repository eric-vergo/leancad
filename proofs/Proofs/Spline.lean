import Proofs.LoftSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Natural cubic splines

In this file we prove that through any points at two or more heights there is exactly one natural cubic spline.

Cubics on the layers that agree at each height in between up to the second derivative differ there by a multiple of the cube of
the distance from it. So they are one function: the first cubic with such cubes added, each from its height on (`glue`). The
second derivatives at the heights solve linear equations, each with a middle number larger than the two beside it together. So
only zeros solve the equations with zeros on the right, which gives uniqueness, and with it that there is a solution.

## Main statements

* `LeanKernel.NaturalSpline.of_cubics`: cubics that agree up to the second derivative are a natural spline.
* `LeanKernel.NaturalSpline.sum`: sums of points with natural splines as weights.
* `LeanKernel.NaturalSpline.eqOn`: there is no more than one.
* `LeanKernel.Spec.oneSpline_holds`: there is exactly one.

## Tags

natural cubic spline, uniqueness, tridiagonal
-/

open Set Finset

namespace LeanKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Heights that rise are in order. -/
theorem rising_mono {n : ℕ} {z : ℕ → ℝ} (rise : ∀ k, k + 1 < n → z k < z (k + 1)) {i j : ℕ} (ij : i ≤ j) (hj : j < n) :
    z i ≤ z j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (rise j hj).le

theorem rising_lt {n : ℕ} {z : ℕ → ℝ} (two : 2 ≤ n) (rise : ∀ k, k + 1 < n → z k < z (k + 1)) : z 0 < z (n - 1) :=
  (rise 0 (by omega)).trans_le (rising_mono rise (by omega) (by omega))

/-- A height between the first and the last is in one of the layers. -/
theorem exists_layer {n : ℕ} {z : ℕ → ℝ} (two : 2 ≤ n) {x : ℝ} (hx : x ∈ Icc (z 0) (z (n - 1))) :
    ∃ k, k + 1 < n ∧ x ∈ Icc (z k) (z (k + 1)) := by
  have ex : ∃ k, x ≤ z (k + 1) := ⟨n - 2, by rw [show n - 2 + 1 = n - 1 by omega]; exact hx.2⟩
  classical
  have h1 := Nat.find_spec ex
  have h2 : Nat.find ex ≤ n - 2 := Nat.find_min' ex (by rw [show n - 2 + 1 = n - 1 by omega]; exact hx.2)
  refine ⟨Nat.find ex, by omega, ?_, h1⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
  · rw [e]; exact hx.1
  · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega] at this
    exact (not_le.1 this).le

namespace NaturalSpline

/-! ### By derivatives -/

theorem of_derivs {n : ℕ} {z : ℕ → ℝ} {p : ℕ → E} {g g₁ g₂ : ℝ → E} (lt : z 0 < z (n - 1)) (through : ∀ i < n, g (z i) = p i)
    (cubic : ∀ k, k + 1 < n → ∃ a b c d : E, ∀ x ∈ Icc (z k) (z (k + 1)), g x = a + x • b + x ^ 2 • c + x ^ 3 • d)
    (d₁ : ∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt g (g₁ x) (Icc (z 0) (z (n - 1))) x)
    (d₂ : ∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt g₁ (g₂ x) (Icc (z 0) (z (n - 1))) x)
    (cont : ContinuousOn g₂ (Icc (z 0) (z (n - 1)))) (low : g₂ (z 0) = 0) (high : g₂ (z (n - 1)) = 0) :
      NaturalSpline n z p g := by
  have hs := uniqueDiffOn_Icc lt
  have e₁ : EqOn (derivWithin g (Icc (z 0) (z (n - 1)))) g₁ (Icc (z 0) (z (n - 1))) := fun x hx => (d₁ x hx).derivWithin (hs x hx)
  have e₃ : EqOn (derivWithin g₁ (Icc (z 0) (z (n - 1)))) g₂ (Icc (z 0) (z (n - 1))) :=
    fun x hx => (d₂ x hx).derivWithin (hs x hx)
  have e₂ : EqOn (iteratedDerivWithin 2 g (Icc (z 0) (z (n - 1)))) g₂ (Icc (z 0) (z (n - 1))) := fun x hx => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr e₁ (e₁ hx)]
    exact e₃ hx
  refine ⟨through, cubic, ?_, ?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun x hx => (d₁ x hx).differentiableWithinAt, by simp, ContDiffOn.congr ?_ e₁⟩
    exact (contDiffOn_one_iff_derivWithin hs).2 ⟨fun x hx => (d₂ x hx).differentiableWithinAt, cont.congr e₃⟩
  · rw [e₂ (left_mem_Icc.2 lt.le), low]
  · rw [e₂ (right_mem_Icc.2 lt.le), high]

theorem derivs {n : ℕ} {z : ℕ → ℝ} {p : ℕ → E} {g : ℝ → E} (h : NaturalSpline n z p g) (lt : z 0 < z (n - 1)) :
    ∃ g₁ g₂ : ℝ → E, (∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt g (g₁ x) (Icc (z 0) (z (n - 1))) x) ∧
      (∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt g₁ (g₂ x) (Icc (z 0) (z (n - 1))) x) ∧
        ContinuousOn g₂ (Icc (z 0) (z (n - 1))) ∧ g₂ (z 0) = 0 ∧ g₂ (z (n - 1)) = 0 := by
  have hs := uniqueDiffOn_Icc lt
  refine ⟨iteratedDerivWithin 1 g (Icc (z 0) (z (n - 1))), iteratedDerivWithin 2 g (Icc (z 0) (z (n - 1))), fun x hx => ?_,
    fun x hx => ?_, h.smooth.continuousOn_iteratedDerivWithin le_rfl hs, h.low, h.high⟩
  · rw [iteratedDerivWithin_one]
    exact (h.smooth.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  · rw [show iteratedDerivWithin 2 g (Icc (z 0) (z (n - 1))) = derivWithin (iteratedDerivWithin 1 g (Icc (z 0) (z (n - 1))))
      (Icc (z 0) (z (n - 1))) from iteratedDerivWithin_succ]
    exact (h.smooth.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs x hx).hasDerivWithinAt

/-- Points with natural splines as their weights, the `i`th of them one at the height `i` and zero at the others. -/
theorem sum {n : ℕ} {z : ℕ → ℝ} {w : ℕ → ℝ → ℝ} (lt : z 0 < z (n - 1))
    (h : ∀ i < n, NaturalSpline n z (fun k => if i = k then (1 : ℝ) else 0) (w i)) (p : ℕ → E) :
    NaturalSpline n z p fun x => ∑ i ∈ range n, w i x • p i := by
  have h' : ∀ i, ∃ g₁ g₂ : ℝ → ℝ, i < n → (∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt (w i) (g₁ x) (Icc (z 0) (z (n - 1))) x) ∧
      (∀ x ∈ Icc (z 0) (z (n - 1)), HasDerivWithinAt g₁ (g₂ x) (Icc (z 0) (z (n - 1))) x) ∧
        ContinuousOn g₂ (Icc (z 0) (z (n - 1))) ∧ g₂ (z 0) = 0 ∧ g₂ (z (n - 1)) = 0 := fun i => by
    by_cases hi : i < n
    · obtain ⟨g₁, g₂, k⟩ := (h i hi).derivs lt; exact ⟨g₁, g₂, fun _ => k⟩
    · exact ⟨0, 0, fun k => absurd k hi⟩
  choose g₁ g₂ k using h'
  have k := fun i (hi : i ∈ range n) => k i (Finset.mem_range.1 hi)
  refine of_derivs (g₁ := fun x => ∑ i ∈ range n, g₁ i x • p i) (g₂ := fun x => ∑ i ∈ range n, g₂ i x • p i) lt (fun j hj => ?_)
    (fun j hj => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ ?_
  · rw [Finset.sum_eq_single j]
    · rw [(h j hj).through j hj]; simp
    · intro i hi ij; rw [(h i (Finset.mem_range.1 hi)).through j hj]; simp [ij]
    · intro q; exact absurd (Finset.mem_range.2 hj) q
  · have c : ∀ i, ∃ a b c d : ℝ, i < n → ∀ x ∈ Icc (z j) (z (j + 1)), w i x = a + x • b + x ^ 2 • c + x ^ 3 • d := fun i => by
      by_cases hi : i < n
      · obtain ⟨a, b, c, d, q⟩ := (h i hi).cubic j hj; exact ⟨a, b, c, d, fun _ => q⟩
      · exact ⟨0, 0, 0, 0, fun q => absurd q hi⟩
    choose a b c d q using c
    refine ⟨∑ i ∈ range n, a i • p i, ∑ i ∈ range n, b i • p i, ∑ i ∈ range n, c i • p i, ∑ i ∈ range n, d i • p i,
      fun x hx => ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [q i (Finset.mem_range.1 hi) x hx]
    simp only [smul_eq_mul]; module
  · exact HasDerivWithinAt.fun_sum fun i hi => ((k i hi).1 x hx).smul_const (p i)
  · exact HasDerivWithinAt.fun_sum fun i hi => ((k i hi).2.1 x hx).smul_const (p i)
  · exact continuousOn_finsetSum _ fun i hi => (k i hi).2.2.1.smul continuousOn_const
  · exact Finset.sum_eq_zero fun i hi => by rw [(k i hi).2.2.2.1, zero_smul]
  · exact Finset.sum_eq_zero fun i hi => by rw [(k i hi).2.2.2.2, zero_smul]

/-! ### Cubics that agree -/

theorem hasDerivAt_cut (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ (m + 2)) ((m + 2 : ℕ) * max x 0 ^ (m + 1)) x := by
  have right : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (fun x : ℝ => max x 0 ^ (m + 2)) ((m + 2 : ℕ) * max x 0 ^ (m + 1)) (Ici 0) x := by
    intro x hx
    have := (hasDerivAt_pow (m + 2) x).hasDerivWithinAt (s := Ici 0)
    rw [max_eq_left hx]
    exact this.congr (fun y hy => by rw [max_eq_left hy]) (by rw [max_eq_left hx])
  have left : ∀ x : ℝ, x ≤ 0 → HasDerivWithinAt (fun x : ℝ => max x 0 ^ (m + 2)) ((m + 2 : ℕ) * max x 0 ^ (m + 1)) (Iic 0) x := by
    intro x hx
    rw [max_eq_right hx, zero_pow (by omega), mul_zero]
    exact (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr (fun y hy => by rw [max_eq_right hy, zero_pow (by omega)])
      (by rw [max_eq_right hx, zero_pow (by omega)])
  rcases lt_trichotomy x 0 with h | h | h
  · exact (left x h.le).hasDerivAt (Iic_mem_nhds h)
  · have := (left x h.le).union (right x h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (right x h.le).hasDerivAt (Ici_mem_nhds h)

/-- The cubic `α + β x + γ x² + δ x³`, and its derivatives. -/
def cub (α β γ δ x : ℝ) : ℝ := α + β * x + γ * x ^ 2 + δ * x ^ 3
def cub₁ (β γ δ x : ℝ) : ℝ := β + 2 * γ * x + 3 * δ * x ^ 2
def cub₂ (γ δ x : ℝ) : ℝ := 2 * γ + 6 * δ * x

section Glue

variable (n : ℕ) (z α β γ δ : ℕ → ℝ)

/-- The first cubic, and from each height in between on what the next one adds. -/
noncomputable def glue (x : ℝ) : ℝ :=
  cub (α 0) (β 0) (γ 0) (δ 0) (x - z 0) + ∑ i ∈ range (n - 2), (δ (i + 1) - δ i) * max (x - z (i + 1)) 0 ^ 3
noncomputable def glue₁ (x : ℝ) : ℝ :=
  cub₁ (β 0) (γ 0) (δ 0) (x - z 0) + ∑ i ∈ range (n - 2), (δ (i + 1) - δ i) * (3 * max (x - z (i + 1)) 0 ^ 2)
noncomputable def glue₂ (x : ℝ) : ℝ :=
  cub₂ (γ 0) (δ 0) (x - z 0) + ∑ i ∈ range (n - 2), (δ (i + 1) - δ i) * (6 * max (x - z (i + 1)) 0)

variable {n z α β γ δ}

theorem hasDerivAt_glue (x : ℝ) : HasDerivAt (glue n z α β γ δ) (glue₁ n z β γ δ x) x := by
  unfold glue glue₁
  refine HasDerivAt.fun_add ?_ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
  · have h := (hasDerivAt_id' x).sub_const (z 0)
    have := (((h.const_mul (β 0)).const_add (α 0)).add ((h.pow 2).const_mul (γ 0))).add ((h.pow 3).const_mul (δ 0))
    exact this.congr_deriv (by simp only [cub₁]; push_cast; ring)
  · have := (hasDerivAt_cut 1 (x - z (i + 1))).comp x ((hasDerivAt_id' x).sub_const (z (i + 1)))
    exact this.congr_deriv (by push_cast; ring)

theorem hasDerivAt_glue₁ (x : ℝ) : HasDerivAt (glue₁ n z β γ δ) (glue₂ n z γ δ x) x := by
  unfold glue₁ glue₂
  refine HasDerivAt.fun_add ?_ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
  · have h := (hasDerivAt_id' x).sub_const (z 0)
    have := ((h.const_mul (2 * γ 0)).const_add (β 0)).add ((h.pow 2).const_mul (3 * δ 0))
    exact this.congr_deriv (by simp only [cub₂]; push_cast; ring)
  · have := ((hasDerivAt_cut 0 (x - z (i + 1))).comp x ((hasDerivAt_id' x).sub_const (z (i + 1)))).const_mul 3
    exact this.congr_deriv (by push_cast; ring)

theorem sum_steps {m k : ℕ} (hk : k ≤ m) (F J : ℕ → ℝ) (on : ∀ i < k, J i = F (i + 1) - F i) (off : ∀ i < m, k ≤ i → J i = 0) :
    F 0 + ∑ i ∈ range m, J i = F k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun i hi => on i (Finset.mem_range.1 hi), Finset.sum_range_sub,
    Finset.sum_eq_zero fun i hi => off (k + i) (by have := Finset.mem_range.1 hi; omega) (by omega)]
  ring

variable (rise : ∀ k, k + 1 < n → z k < z (k + 1))
  (j₀ : ∀ k, k + 2 < n → α (k + 1) = cub (α k) (β k) (γ k) (δ k) (z (k + 1) - z k))
  (j₁ : ∀ k, k + 2 < n → β (k + 1) = cub₁ (β k) (γ k) (δ k) (z (k + 1) - z k))
  (j₂ : ∀ k, k + 2 < n → 2 * γ (k + 1) = cub₂ (γ k) (δ k) (z (k + 1) - z k))
include rise j₂

theorem glue₂_on {k : ℕ} (hk : k + 1 < n) {x : ℝ} (hx : x ∈ Icc (z k) (z (k + 1))) :
    glue₂ n z γ δ x = cub₂ (γ k) (δ k) (x - z k) := by
  refine sum_steps (m := n - 2) (by omega) (fun k => cub₂ (γ k) (δ k) (x - z k)) _ (fun i hi => ?_) fun i hi ki => ?_
  · rw [max_eq_left (sub_nonneg.2 ((rising_mono rise hi (by omega)).trans hx.1))]
    have := j₂ i (by omega)
    simp only [cub₂] at this ⊢
    linear_combination -this
  · rw [max_eq_right (sub_nonpos.2 (hx.2.trans (rising_mono rise (by omega) (by omega))))]; ring

include j₀ j₁

theorem glue_on {k : ℕ} (hk : k + 1 < n) {x : ℝ} (hx : x ∈ Icc (z k) (z (k + 1))) :
    glue n z α β γ δ x = cub (α k) (β k) (γ k) (δ k) (x - z k) := by
  refine sum_steps (m := n - 2) (by omega) (fun k => cub (α k) (β k) (γ k) (δ k) (x - z k)) _ (fun i hi => ?_) fun i hi ki => ?_
  · rw [max_eq_left (sub_nonneg.2 ((rising_mono rise hi (by omega)).trans hx.1))]
    have h₀ := j₀ i (by omega); have h₁ := j₁ i (by omega); have h₂ := j₂ i (by omega)
    simp only [cub₂, cub₁, cub] at h₀ h₁ h₂ ⊢
    linear_combination -h₀ - (x - z (i + 1)) * h₁ - (x - z (i + 1)) ^ 2 / 2 * h₂
  · rw [max_eq_right (sub_nonpos.2 (hx.2.trans (rising_mono rise (by omega) (by omega))))]; ring

/-- Cubics on the layers that agree at each height in between, with their first and second derivatives, and whose second
derivative is zero at both ends, are one natural spline. -/
theorem of_cubics (two : 2 ≤ n) (low : γ 0 = 0) (high : cub₂ (γ (n - 2)) (δ (n - 2)) (z (n - 1) - z (n - 2)) = 0) {y : ℕ → ℝ}
    (hy : ∀ k, k + 1 < n → y k = α k)
    (hl : y (n - 1) = cub (α (n - 2)) (β (n - 2)) (γ (n - 2)) (δ (n - 2)) (z (n - 1) - z (n - 2))) :
    ∃ g, NaturalSpline n z y g ∧ ∀ k, k + 1 < n → ∀ x ∈ Icc (z k) (z (k + 1)), g x = cub (α k) (β k) (γ k) (δ k) (x - z k) := by
  have on := fun k (hk : k + 1 < n) x hx => glue_on rise j₀ j₁ j₂ (k := k) hk (x := x) hx
  have e : n - 2 + 1 = n - 1 := by omega
  have r := rise (n - 2) (by omega)
  rw [e] at r
  refine ⟨glue n z α β γ δ, of_derivs (rising_lt two rise) (fun i hi => ?_) (fun k hk => ?_)
    (fun x _ => (hasDerivAt_glue x).hasDerivWithinAt) (fun x _ => (hasDerivAt_glue₁ x).hasDerivWithinAt) ?_ ?_ ?_, on⟩
  · rcases Nat.lt_or_ge (i + 1) n with g | g
    · rw [on i g _ (left_mem_Icc.2 (rise i g).le), hy i g]; simp [cub]
    · obtain rfl : i = n - 1 := by omega
      rw [on (n - 2) (by omega) _ (by rw [e]; exact right_mem_Icc.2 r.le), hl]
  · refine ⟨α k - β k * z k + γ k * z k ^ 2 - δ k * z k ^ 3, β k - 2 * γ k * z k + 3 * δ k * z k ^ 2, γ k - 3 * δ k * z k, δ k,
      fun x hx => ?_⟩
    rw [on k hk x hx]; simp only [cub, smul_eq_mul]; ring
  · refine Continuous.continuousOn ?_
    unfold glue₂ cub₂; fun_prop
  · rw [glue₂_on rise j₂ (k := 0) (by omega) (left_mem_Icc.2 (rise 0 (by omega)).le), cub₂, low]; ring
  · rw [glue₂_on rise j₂ (k := n - 2) (by omega) (by rw [e]; exact right_mem_Icc.2 r.le), high]

end Glue

/-! ### The equations for the second derivatives -/

/-- Only zeros solve the equations with zeros on the right: from the first number on they never get smaller, and the last is
zero. -/
theorem zero_of_rows {n : ℕ} {h : ℕ → ℝ} {M : ℕ → E} (pos : ∀ k, k + 1 < n → 0 < h k) (first : M 0 = 0) (last : M (n - 1) = 0)
    (eq : ∀ k, k + 2 < n → h k • M k + (2 * (h k + h (k + 1))) • M (k + 1) + h (k + 1) • M (k + 2) = 0) : ∀ k < n, M k = 0 := by
  have up : ∀ k, k + 1 < n → ‖M k‖ ≤ ‖M (k + 1)‖ := by
    intro k
    induction k with
    | zero => intro _; rw [first, norm_zero]; exact norm_nonneg _
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      have p := pos k (by omega); have q := pos (k + 1) hk
      have e : (2 * (h k + h (k + 1))) • M (k + 1) = -(h k • M k + h (k + 1) • M (k + 2)) := by
        have := eq k hk
        rw [eq_neg_iff_add_eq_zero, ← this]; abel
      have := (congrArg norm e).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg p.le, Real.norm_of_nonneg q.le,
        Real.norm_of_nonneg (by positivity)] at this
      have a := mul_le_mul_of_nonneg_left i p.le
      have b := norm_nonneg (M (k + 1))
      refine le_of_mul_le_mul_left ?_ q
      nlinarith [mul_nonneg p.le b, mul_nonneg q.le b]
  have all : ∀ m k, k + m < n → ‖M k‖ ≤ ‖M (k + m)‖ := by
    intro m
    induction m with
    | zero => intro k _; exact le_rfl
    | succ m ih => intro k hk; exact (ih k (by omega)).trans (up (k + m) hk)
  intro k hk
  have := all (n - 1 - k) k (by omega)
  rw [show k + (n - 1 - k) = n - 1 by omega, last, norm_zero] at this
  exact norm_le_zero_iff.1 this

/-- The second derivatives of a cubic at two heights where it is zero, and its first derivatives there by these. -/
theorem slopes {a b c d : E} {s t : ℝ} (st : s < t) (h₁ : a + s • b + s ^ 2 • c + s ^ 3 • d = 0)
    (h₂ : a + t • b + t ^ 2 • c + t ^ 3 • d = 0) :
    b + (2 * s) • c + (3 * s ^ 2) • d = -((t - s) / 6) • ((2 : ℝ) • ((2 : ℝ) • c + (6 * s) • d) + ((2 : ℝ) • c + (6 * t) • d)) ∧
      b + (2 * t) • c + (3 * t ^ 2) • d = ((t - s) / 6) •
        (((2 : ℝ) • c + (6 * s) • d) + (2 : ℝ) • ((2 : ℝ) • c + (6 * t) • d)) := by
  have e : b + (t + s) • c + (t ^ 2 + t * s + s ^ 2) • d = 0 := by
    have : (t - s) • (b + (t + s) • c + (t ^ 2 + t * s + s ^ 2) • d) = 0 := by
      have := congrArg₂ (· - ·) h₂ h₁
      simp only [sub_zero] at this
      rw [← this]; module
    exact (smul_eq_zero.1 this).resolve_left (sub_pos.2 st).ne'
  have e' : b = -((t + s) • c + (t ^ 2 + t * s + s ^ 2) • d) := by rw [eq_neg_iff_add_eq_zero, ← e]; abel
  rw [e']
  constructor <;> module

/-- A natural spline through zeros is zero. -/
theorem eq_zero {n : ℕ} {z : ℕ → ℝ} {g : ℝ → E} (two : 2 ≤ n) (rise : ∀ k, k + 1 < n → z k < z (k + 1))
    (h : NaturalSpline n z (fun _ => 0) g) : ∀ x ∈ Icc (z 0) (z (n - 1)), g x = 0 := by
  obtain ⟨g₁, g₂, d₁, d₂, -, low, high⟩ := h.derivs (rising_lt two rise)
  have c : ∀ k, ∃ a b c d : E, k + 1 < n → ∀ x ∈ Icc (z k) (z (k + 1)), g x = a + x • b + x ^ 2 • c + x ^ 3 • d := fun k => by
    by_cases hk : k + 1 < n
    · obtain ⟨a, b, c, d, q⟩ := h.cubic k hk; exact ⟨a, b, c, d, fun _ => q⟩
    · exact ⟨0, 0, 0, 0, fun q => absurd q hk⟩
  choose a b c d q using c
  have sub : ∀ k, k + 1 < n → Icc (z k) (z (k + 1)) ⊆ Icc (z 0) (z (n - 1)) := fun k hk =>
    Icc_subset_Icc (rising_mono rise (by omega) (by omega)) (rising_mono rise (by omega) (by omega))
  -- The derivatives on a layer.
  have q₁ : ∀ k, k + 1 < n → ∀ x ∈ Icc (z k) (z (k + 1)), g₁ x = b k + (2 * x) • c k + (3 * x ^ 2) • d k := fun k hk x hx => by
    have u := uniqueDiffOn_Icc (rise k hk) x hx
    refine u.eq_deriv _ ((d₁ x (sub k hk hx)).mono (sub k hk)) ?_
    have h1 := (((hasDerivAt_id' x).smul_const (b k)).const_add (a k)).add ((hasDerivAt_pow 2 x).smul_const (c k))
    have h2 := (h1.add ((hasDerivAt_pow 3 x).smul_const (d k))).hasDerivWithinAt (s := Icc (z k) (z (k + 1)))
    refine (h2.congr (fun y hy => q k hk y hy) (q k hk x hx)).congr_deriv ?_
    simp
  have q₂ : ∀ k, k + 1 < n → ∀ x ∈ Icc (z k) (z (k + 1)), g₂ x = (2 : ℝ) • c k + (6 * x) • d k := fun k hk x hx => by
    have u := uniqueDiffOn_Icc (rise k hk) x hx
    refine u.eq_deriv _ ((d₂ x (sub k hk hx)).mono (sub k hk)) ?_
    have h1 := (((hasDerivAt_id' x).const_mul 2).smul_const (c k)).const_add (b k)
    have h2 := (h1.add (((hasDerivAt_pow 2 x).const_mul 3).smul_const (d k))).hasDerivWithinAt (s := Icc (z k) (z (k + 1)))
    refine (h2.congr (fun y hy => q₁ k hk y hy) (q₁ k hk x hx)).congr_deriv ?_
    simp only [mul_one]; congr 2; norm_num; ring
  have l : ∀ k, k + 1 < n → z k ∈ Icc (z k) (z (k + 1)) := fun k hk => left_mem_Icc.2 (rise k hk).le
  have r : ∀ k, k + 1 < n → z (k + 1) ∈ Icc (z k) (z (k + 1)) := fun k hk => right_mem_Icc.2 (rise k hk).le
  have sl := fun k (hk : k + 1 < n) => slopes (rise k hk) ((q k hk _ (l k hk)).symm.trans (h.through k (by omega)))
    ((q k hk _ (r k hk)).symm.trans (h.through (k + 1) hk))
  have all := zero_of_rows (h := fun k => z (k + 1) - z k) (M := fun k => g₂ (z k)) (fun k hk => sub_pos.2 (rise k hk)) low high
    fun k hk => by
      have h1 := (q₁ k (by omega) _ (r k (by omega))).trans (sl k (by omega)).2
      have h2 := (q₁ (k + 1) hk _ (l (k + 1) hk)).trans (sl (k + 1) hk).1
      rw [← q₂ k (by omega) _ (l k (by omega)), ← q₂ k (by omega) _ (r k (by omega))] at h1
      rw [← q₂ (k + 1) hk _ (l (k + 1) hk), ← q₂ (k + 1) hk _ (r (k + 1) hk)] at h2
      have := sub_eq_zero.2 (h1.symm.trans h2)
      have := congrArg ((6 : ℝ) • ·) this
      simp only [smul_zero] at this
      rw [← this]; module
  intro x hx
  obtain ⟨k, hk, m⟩ := exists_layer two hx
  have m₁ := (q₂ k hk _ (l k hk)).symm.trans (all k (by omega))
  have m₂ := (q₂ k hk _ (r k hk)).symm.trans (all (k + 1) hk)
  have d0 : d k = 0 := by
    have : (6 * (z (k + 1) - z k)) • d k = 0 := by
      have := congrArg₂ (· - ·) m₂ m₁
      simp only [sub_zero] at this
      rw [← this]; module
    exact (smul_eq_zero.1 this).resolve_left (by have := rise k hk; intro q; linarith)
  have c0 : c k = 0 := by
    rw [d0, smul_zero, add_zero] at m₁
    exact (smul_eq_zero.1 m₁).resolve_left (by norm_num)
  have b0 : b k = 0 := by
    have := (sl k hk).1
    simpa [d0, c0] using this
  have a0 : a k = 0 := by
    have := (q k hk _ (l k hk)).symm.trans (h.through k (by omega))
    simpa [d0, c0, b0] using this
  rw [q k hk x m, a0, b0, c0, d0]; simp

/-- There is no more than one natural spline through given points, from the first height to the last. -/
theorem eqOn {n : ℕ} {z : ℕ → ℝ} {p : ℕ → E} {g g' : ℝ → E} (two : 2 ≤ n) (rise : ∀ k, k + 1 < n → z k < z (k + 1))
    (h : NaturalSpline n z p g) (h' : NaturalSpline n z p g') : EqOn g g' (Icc (z 0) (z (n - 1))) := by
  have lt := rising_lt two rise
  obtain ⟨g₁, g₂, a₁, a₂, a₃, a₄, a₅⟩ := h.derivs lt
  obtain ⟨f₁, f₂, b₁, b₂, b₃, b₄, b₅⟩ := h'.derivs lt
  have : NaturalSpline n z (fun _ => (0 : E)) fun x => g x - g' x := by
    refine of_derivs lt (fun i hi => ?_) (fun k hk => ?_) (fun x hx => (a₁ x hx).fun_sub (b₁ x hx))
      (fun x hx => (a₂ x hx).fun_sub (b₂ x hx)) (a₃.sub b₃) (by simp [a₄, b₄]) (by simp [a₅, b₅])
    · rw [h.through i hi, h'.through i hi, sub_self]
    · obtain ⟨a, b, c, d, q⟩ := h.cubic k hk
      obtain ⟨a', b', c', d', q'⟩ := h'.cubic k hk
      exact ⟨a - a', b - b', c - c', d - d', fun x hx => by rw [q x hx, q' x hx]; module⟩
  exact fun x hx => sub_eq_zero.1 (this.eq_zero two rise x hx)

/-- The equations have a solution for any numbers on the right. -/
theorem exists_rows {n : ℕ} (two : 2 ≤ n) {h : ℕ → ℝ} (pos : ∀ k, k + 1 < n → 0 < h k) (r : ℕ → ℝ) :
    ∃ M : ℕ → ℝ, M 0 = 0 ∧ M (n - 1) = 0 ∧
      ∀ k, k + 2 < n → h k * M k + 2 * (h k + h (k + 1)) * M (k + 1) + h (k + 1) * M (k + 2) = r k := by
  let ext : (Fin n → ℝ) → ℕ → ℝ := fun M i => if hi : i < n then M ⟨i, hi⟩ else 0
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M i => if i.1 = 0 ∨ i.1 = n - 1 then ext M i.1 else
        h (i.1 - 1) * ext M (i.1 - 1) + 2 * (h (i.1 - 1) + h i.1) * ext M i.1 + h i.1 * ext M (i.1 + 1)
      map_add' := fun M N => by
        have e : ∀ i, ext (M + N) i = ext M i + ext N i := fun i => by simp only [ext]; split_ifs <;> simp
        funext i; simp only [e, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c M => by
        have e : ∀ i, ext (c • M) i = c * ext M i := fun i => by simp only [ext]; split_ifs <;> simp
        funext i; simp only [e, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ends : ∀ M (i : ℕ) (hi : i < n), (i = 0 ∨ i = n - 1) → L M ⟨i, hi⟩ = ext M i := fun M i hi c => by
    change (if i = 0 ∨ i = n - 1 then _ else _) = _
    rw [ite_eq_left c]
  have mid : ∀ M (k : ℕ) (hk : k + 2 < n), L M ⟨k + 1, by omega⟩ =
      h k * ext M k + 2 * (h k + h (k + 1)) * ext M (k + 1) + h (k + 1) * ext M (k + 2) := fun M k hk => by
    change (if k + 1 = 0 ∨ k + 1 = n - 1 then _ else _) = _
    rw [ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun M e => ?_
    have z := zero_of_rows (E := ℝ) (M := ext M) pos (by rw [← ends M 0 (by omega) (.inl rfl), e]; rfl)
      (by rw [← ends M (n - 1) (by omega) (.inr rfl), e]; rfl) fun k hk => by
        simp only [smul_eq_mul]
        rw [← mid M k hk, e]; rfl
    funext i
    have := z i.1 i.2
    simpa [ext] using this
  obtain ⟨M, hM⟩ := (LinearMap.injective_iff_surjective.1 inj) fun i => if i.1 = 0 ∨ i.1 = n - 1 then 0 else r (i.1 - 1)
  refine ⟨ext M, ?_, ?_, fun k hk => ?_⟩
  · rw [← ends M 0 (by omega) (.inl rfl), hM]; simp
  · rw [← ends M (n - 1) (by omega) (.inr rfl), hM]; simp
  · rw [← mid M k hk, hM]
    change (if k + 1 = 0 ∨ k + 1 = n - 1 then _ else _) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]

/-- There is a natural spline through any numbers. -/
theorem exists_real {n : ℕ} {z : ℕ → ℝ} (two : 2 ≤ n) (rise : ∀ k, k + 1 < n → z k < z (k + 1)) (y : ℕ → ℝ) :
    ∃ g, NaturalSpline n z y g := by
  obtain ⟨M, m0, ml, eq⟩ := exists_rows two (h := fun k => z (k + 1) - z k) (fun k hk => sub_pos.2 (rise k hk)) fun k =>
    6 * ((y (k + 2) - y (k + 1)) / (z (k + 2) - z (k + 1)) - (y (k + 1) - y k) / (z (k + 1) - z k))
  have ne : ∀ k, k + 1 < n → z (k + 1) - z k ≠ 0 := fun k hk => (sub_pos.2 (rise k hk)).ne'
  refine (of_cubics (α := y)
    (β := fun k => (y (k + 1) - y k) / (z (k + 1) - z k) - (z (k + 1) - z k) * (2 * M k + M (k + 1)) / 6) (γ := fun k => M k / 2)
    (δ := fun k => (M (k + 1) - M k) / (6 * (z (k + 1) - z k))) rise (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) two
    (by simp [m0]) ?_ (y := y) (fun _ _ => rfl) ?_).imp fun _ h => h.1
  · have := ne k (by omega)
    simp only [cub]; field_simp; ring
  · have := ne k (by omega)
    have e := eq k hk
    simp only [cub₁]
    have h3 : 3 * ((M (k + 1) - M k) / (6 * (z (k + 1) - z k))) * (z (k + 1) - z k) ^ 2 = (M (k + 1) - M k) *
        (z (k + 1) - z k) / 2 := by
      field_simp; ring
    rw [h3]
    simp only [show k + 1 + 1 = k + 2 from rfl] at e ⊢
    linear_combination -e / 6
  · have := ne k (by omega)
    simp only [cub₂]; field_simp; ring
  · have := ne (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at this ⊢
    simp only [cub₂, ml]; field_simp; ring
  · have := ne (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at this ⊢
    simp only [cub]; field_simp; ring

theorem exists_through {n : ℕ} {z : ℕ → ℝ} (two : 2 ≤ n) (rise : ∀ k, k + 1 < n → z k < z (k + 1)) (p : ℕ → E) :
    ∃ g, NaturalSpline n z p g := by
  choose w hw using fun i : ℕ => exists_real two rise fun k => if i = k then (1 : ℝ) else 0
  exact ⟨_, sum (rising_lt two rise) (fun i _ => hw i) p⟩

end NaturalSpline

/-- Through any points at two or more heights, each above the one before, there is exactly one natural spline from the first
height to the last. -/
theorem Spec.oneSpline_holds : oneSpline := fun _ _ p two rise =>
  let ⟨g, h⟩ := NaturalSpline.exists_through two rise p
  ⟨g, h, fun _ h' => h'.eqOn two rise h⟩

end LeanKernel
