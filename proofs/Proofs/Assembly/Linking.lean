import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Two linked circles

In this file we prove that a circle that goes once through another cannot be moved, by a continuous map of any kind that keeps
it off the other, into a convex set that is free of the other.

The proof measures a point `x` against the still circle by one complex number, `offset`: how much farther than the radius `x` is
from the axis, and how high it is along the axis. It is zero on the circle and nowhere else. So a loop in the space that the circle
leaves gives a loop in the punctured plane. For a circle that crosses the plane of the still one once inside and once outside, that
loop is homotopic to the unit circle, which cannot be shrunk to a point there.

This file needs nothing of the kernel.

## Main definitions

* `LeanKernel.Assembly.circleIn`: the circle about a point, square to a vector.
* `LeanKernel.Assembly.offset`: where a point is against a circle, as a complex number.

## Main statements

* `LeanKernel.Assembly.circles_inseparable`: a circle that goes once through another never comes into a convex set free of it.

## Tags

linked circles, chain link, homotopy, winding number, punctured plane
-/

open Metric Set Topology
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### The punctured plane -/

theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := by
  intro hc
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have : SimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv.simplyConnectedSpace
  have := (AddCircle.windingNumberIso (p := 1) 0).symm.injective.subsingleton
  exact not_subsingleton (Multiplicative ℤ) this

theorem continuous_circle_coe : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val

theorem circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  linarith

/-- The plane without its origin. -/
abbrev Punctured := {z : ℂ // z ≠ 0}

/-- The unit circle, as a loop in the punctured plane. -/
noncomputable def unitLoop : C(Circle, Punctured) := ⟨fun u => ⟨u, Circle.coe_ne_zero u⟩, continuous_circle_coe.subtype_mk _⟩

/-- The unit circle cannot be shrunk to a point in the punctured plane. -/
theorem not_nullhomotopic_unitLoop : ¬ unitLoop.Nullhomotopic := by
  intro hn
  let φ : C(Punctured, Circle) := ⟨fun z => ⟨z.1 / ‖z.1‖, by
    change _ ∈ sphere (0 : ℂ) 1
    simp [z.2]⟩, by
    refine continuous_induced_rng.2 ?_
    exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun z => by simp [z.2]⟩
  have e : φ.comp unitLoop = ContinuousMap.id Circle := by
    ext u
    change (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = u
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  have : ContractibleSpace Circle := by
    rw [contractible_iff_id_nullhomotopic, ← e]
    exact hn.comp_right φ
  exact not_simplyConnectedSpace_circle inferInstance

/-- A loop in the punctured plane whose height goes up and down once, and that crosses the real line to the right of the origin where
the unit circle does and to the left where the unit circle does, cannot be shrunk to a point. -/
theorem not_nullhomotopic_of_crosses {p : Circle → ℝ} (cp : Continuous p) {h A : ℝ} (hA : |h| < A)
    (side : ∀ u : Circle, h + A * (u : ℂ).im = 0 → 0 < p u * (u : ℂ).re) {w : C(Circle, Punctured)}
    (hw : ∀ u, (w u : ℂ) = ⟨p u, h + A * (u : ℂ).im⟩) : ¬ w.Nullhomotopic := by
  have cre : Continuous fun q : unitInterval × Circle => (q.2 : ℂ).re := Complex.continuous_re.comp (continuous_circle_coe.comp continuous_snd)
  have cim : Continuous fun q : unitInterval × Circle => (q.2 : ℂ).im := Complex.continuous_im.comp (continuous_circle_coe.comp continuous_snd)
  have ct : Continuous fun q : unitInterval × Circle => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have cpq : Continuous fun q : unitInterval × Circle => p q.2 := cp.comp continuous_snd
  have mk : ∀ {f g : unitInterval × Circle → ℝ}, Continuous f → Continuous g → Continuous fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  obtain ⟨h1, h2⟩ := abs_lt.1 hA
  -- First the distances from the origin along the real line are made those of the unit circle.
  let mid : C(Circle, Punctured) := ⟨fun u => ⟨⟨(u : ℂ).re, h + A * (u : ℂ).im⟩, fun e => by
    have e1 : (u : ℂ).re = 0 := congrArg Complex.re e
    have e2 : h + A * (u : ℂ).im = 0 := congrArg Complex.im e
    have := side u e2
    rw [e1, mul_zero] at this
    exact this.false⟩, by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_re.comp continuous_circle_coe).prodMk
      (continuous_const.add (continuous_const.mul (Complex.continuous_im.comp continuous_circle_coe))))⟩
  have H1 : w.Homotopic mid := ⟨{
    toFun := fun q => ⟨⟨(1 - q.1) * p q.2 + q.1 * (q.2 : ℂ).re, h + A * (q.2 : ℂ).im⟩, fun e => by
      have e1 : (1 - (q.1 : ℝ)) * p q.2 + q.1 * (q.2 : ℂ).re = 0 := congrArg Complex.re e
      have e2 : h + A * (q.2 : ℂ).im = 0 := congrArg Complex.im e
      have s := side q.2 e2
      have re0 : (q.2 : ℂ).re ≠ 0 := fun k => by rw [k, mul_zero] at s; exact s.false
      have k : (1 - (q.1 : ℝ)) * (p q.2 * (q.2 : ℂ).re) + q.1 * (q.2 : ℂ).re ^ 2 = 0 := by linear_combination (q.2 : ℂ).re * e1
      have re2 := pow_pos (abs_pos.2 re0) 2
      rw [sq_abs] at re2
      rcases q.1.2.1.eq_or_lt with t0 | t0
      · rw [← t0] at k; linarith
      · have := mul_pos t0 re2
        have := mul_nonneg (sub_nonneg.2 q.1.2.2) s.le
        linarith⟩
    continuous_toFun := (mk (((continuous_const.sub ct).mul cpq).add (ct.mul cre)) (continuous_const.add (continuous_const.mul cim))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [hw])
    map_one_left := fun u => Subtype.ext (by simp [mid]) }⟩
  -- Then the heights.
  have H2 : mid.Homotopic unitLoop := ⟨{
    toFun := fun q => ⟨⟨(q.2 : ℂ).re, (1 - q.1) * (h + A * (q.2 : ℂ).im) + q.1 * (q.2 : ℂ).im⟩, fun e => by
      have e1 : (q.2 : ℂ).re = 0 := congrArg Complex.re e
      have e2 : (1 - (q.1 : ℝ)) * (h + A * (q.2 : ℂ).im) + q.1 * (q.2 : ℂ).im = 0 := congrArg Complex.im e
      have s := circle_re_sq_add_im_sq q.2
      rw [e1, zero_pow two_ne_zero, zero_add] at s
      have t0 := q.1.2.1
      have t1 := sub_nonneg.2 q.1.2.2
      rcases sq_eq_one_iff.1 s with k | k <;> rw [k] at e2
      · nlinarith [mul_nonneg t1 (by linarith : 0 ≤ h + A)]
      · nlinarith [mul_nonneg t1 (by linarith : 0 ≤ A - h)]⟩
    continuous_toFun := (mk cre (((continuous_const.sub ct).mul (continuous_const.add (continuous_const.mul cim))).add (ct.mul cim))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [mid])
    map_one_left := fun u => Subtype.ext (by simp [unitLoop]) }⟩
  exact fun ⟨y, hy⟩ => not_nullhomotopic_unitLoop ⟨y, (H1.trans H2).symm.trans hy⟩

/-! ### Circles in space -/

/-- The circle of radius `R` about `c`, square to `a`. -/
noncomputable def circleIn (c a : E³) (R : ℝ) : Set E³ := sphere c R ∩ {x | ⟪x - c, a⟫ = 0}

/-- Two mutually square unit vectors are part of an orthonormal basis. -/
theorem exists_basis {u v : E³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (uv : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E³, b 1 = u ∧ b 2 = v := by
  have o : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict ![0, u, v]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact hu
      · exact hv
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ ne
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl ne
      · exact uv
      · exact (real_inner_comm _ _).trans uv
      · exact absurd rfl ne
  obtain ⟨b, hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 1 (by simp), hb 2 (by simp)⟩

/-- A unit vector square to a given one. -/
theorem exists_unit_orthogonal (u : E³) : ∃ v : E³, ‖v‖ = 1 ∧ ⟪v, u⟫ = 0 := by
  have : Nontrivial (ℝ ∙ u)ᗮ := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    have a := (ℝ ∙ u).finrank_add_finrank_orthogonal
    have b := finrank_span_le_card (R := ℝ) ({u} : Set E³)
    rw [toFinset_singleton, Finset.card_singleton] at b
    rw [finrank_euclideanSpace_fin] at a
    omega
  obtain ⟨v, hv⟩ := exists_norm_eq (ℝ ∙ u)ᗮ (zero_le_one' ℝ)
  exact ⟨v, hv, Submodule.mem_orthogonal_singleton_iff_inner_left.1 v.2⟩

/-- The point of the circle of radius `R` about `c`, in the plane of `i` and `j`, in the direction `u`. -/
noncomputable def around (c i j : E³) (R : ℝ) (u : Circle) : E³ := c + (R * (u : ℂ).re) • i + (R * (u : ℂ).im) • j

theorem continuous_around (c i j : E³) (R : ℝ) : Continuous (around c i j R) := by
  have h1 := Complex.continuous_re.comp continuous_circle_coe
  have h2 := Complex.continuous_im.comp continuous_circle_coe
  exact (continuous_const.add ((continuous_const.mul h1).smul continuous_const)).add ((continuous_const.mul h2).smul continuous_const)

section

variable (b : OrthonormalBasis (Fin 3) ℝ E³) {c : E³} {R : ℝ}

theorem inner_basis (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 b.orthonormal i j

theorem norm_sq_basis (x : E³) : ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2 := by
  rw [← b.sum_sq_inner_right x, Fin.sum_univ_three]

theorem around_mem (hR : 0 ≤ R) (u : Circle) : around c (b 0) (b 1) R u ∈ circleIn c (b 2) R := by
  have e : around c (b 0) (b 1) R u - c = (R * (u : ℂ).re) • b 0 + (R * (u : ℂ).im) • b 1 := by rw [around]; abel
  refine ⟨?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, e, ← sq_eq_sq₀ (norm_nonneg _) hR, norm_sq_basis b]
    simp only [inner_add_right, real_inner_smul_right, inner_basis]
    simp
    linear_combination R ^ 2 * circle_re_sq_add_im_sq u
  · rw [mem_ofPred_eq, e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis, inner_basis]
    simp

theorem exists_around (hR : 0 < R) {x : E³} (hx : x ∈ circleIn c (b 2) R) : ∃ u, around c (b 0) (b 1) R u = x := by
  have h2 : ⟪b 2, x - c⟫ = 0 := (real_inner_comm _ _).trans hx.2
  have h1 : ‖x - c‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, mem_sphere.1 hx.1]
  rw [norm_sq_basis b, h2] at h1
  refine ⟨⟨⟨⟪b 0, x - c⟫ / R, ⟪b 1, x - c⟫ / R⟩, ?_⟩, ?_⟩
  · change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp
    linarith
  · have s := b.sum_repr (x - c)
    simp only [Fin.sum_univ_three, b.repr_apply_apply, h2, zero_smul, add_zero] at s
    change c + (R * (⟪b 0, x - c⟫ / R)) • b 0 + (R * (⟪b 1, x - c⟫ / R)) • b 1 = x
    rw [mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne', add_assoc, s, add_sub_cancel]

end

/-! ### A point against a circle -/

/-- Where `x` is against the circle of radius `R` about `c` square to the unit vector `n`: how much farther than `R` it is from the axis,
and how high it is along the axis. -/
noncomputable def offset (c n : E³) (R : ℝ) (x : E³) : ℂ := ⟨√(‖x - c‖ ^ 2 - ⟪n, x - c⟫ ^ 2) - R, ⟪n, x - c⟫⟩

theorem continuous_offset (c n : E³) (R : ℝ) : Continuous (offset c n R) := by
  have h : Continuous fun x : E³ => (√(‖x - c‖ ^ 2 - ⟪n, x - c⟫ ^ 2) - R, ⟪n, x - c⟫) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem offset_re_of_flat {c n : E³} (R : ℝ) {x : E³} (h : ⟪n, x - c⟫ = 0) : (offset c n R x).re = dist x c - R := by
  rw [offset, h, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- The offset is zero on the circle alone. -/
theorem mem_circleIn_of_offset_eq_zero {c n : E³} {R : ℝ} {x : E³} (h : offset c n R x = 0) : x ∈ circleIn c n R := by
  have h2 : ⟪n, x - c⟫ = 0 := congrArg Complex.im h
  have h1 : (offset c n R x).re = 0 := congrArg Complex.re h
  rw [offset_re_of_flat R h2, sub_eq_zero] at h1
  exact ⟨h1, (real_inner_comm _ _).trans h2⟩

/-- The circle about `c'` square to `n'`, drawn as a loop, crosses the plane of the circle about `c` square to `n` once inside that circle and
once outside. If it does not meet that circle, the loop of its offsets cannot be shrunk to a point. -/
theorem exists_loop {c n c' n' : E³} {R R' : ℝ} (hn' : ‖n'‖ = 1) (hR' : 0 < R')
    (off : ∀ x ∈ circleIn c' n' R', x ∉ circleIn c n R) {x y : E³} (hx : x ∈ circleIn c' n' R') (hy : y ∈ circleIn c' n' R')
    (x0 : ⟪n, x - c⟫ = 0) (y0 : ⟪n, y - c⟫ = 0) (inn : dist x c < R) (out : R < dist y c) :
    ∃ γ : C(Circle, E³), (∀ u, γ u ∈ circleIn c' n' R') ∧
      ∀ w : C(Circle, Punctured), (∀ u, (w u : ℂ) = offset c n R (γ u)) → ¬ w.Nullhomotopic := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - ⟪n, n'⟫ • n' := ⟨_, rfl⟩
  have mn' : ⟪m, n'⟫ = 0 := by
    rw [hm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn']; ring
  by_cases m0 : m = 0
  · -- Both circles lie in one plane, so they meet.
    exfalso
    obtain ⟨v, hv, vn⟩ := exists_unit_orthogonal n'
    obtain ⟨b, -, b2⟩ := exists_basis hv hn' vn
    rw [← b2] at hx hy off
    obtain ⟨ux, rfl⟩ := exists_around b hR' hx
    obtain ⟨uy, rfl⟩ := exists_around b hR' hy
    have flat : ∀ z ∈ circleIn c' (b 2) R', ⟪n, z - c⟫ = 0 := fun z hz => by
      have nn : n = ⟪n, n'⟫ • b 2 := by rw [b2]; exact sub_eq_zero.1 (hm ▸ m0)
      have k : ∀ z ∈ circleIn c' (b 2) R', ⟪n, z - c'⟫ = 0 := fun z hz => by
        rw [nn, real_inner_smul_left, real_inner_comm (z - c') (b 2), show ⟪z - c', b 2⟫ = 0 from hz.2, mul_zero]
      have a1 := k z hz
      have a2 := k _ hx
      rw [inner_sub_right] at a1 a2 x0 ⊢
      linarith
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge
      ((continuous_around c' (b 0) (b 1) R').dist continuous_const) ⟨ux, inn.le⟩ ⟨uy, out.le⟩
    exact off _ (around_mem b hR'.le u) ⟨hu, (real_inner_comm _ _).trans (flat _ (around_mem b hR'.le u))⟩
  have m1 := norm_pos_iff.2 m0
  have e1 : ‖‖m‖⁻¹ • m‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) m0
  obtain ⟨b, b1, b2⟩ := exists_basis e1 hn' (by rw [real_inner_smul_left, mn', mul_zero])
  -- The heights along the second circle.
  have n0 : ⟪n, b 0⟫ = 0 := by
    have : n = ‖m‖ • b 1 + ⟪n, n'⟫ • b 2 := by
      rw [b1, b2, smul_smul, mul_inv_cancel₀ m1.ne', one_smul, hm, sub_add_cancel]
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis, inner_basis]
    simp
  have n1 : ⟪n, b 1⟫ = ‖m‖ := by
    have : n = ‖m‖ • b 1 + ⟪n, n'⟫ • b 2 := by
      rw [b1, b2, smul_smul, mul_inv_cancel₀ m1.ne', one_smul, hm, sub_add_cancel]
    conv_lhs => rw [this]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis, inner_basis]
    simp
  rw [← b2] at hx hy off
  have height : ∀ u, ⟪n, around c' (b 0) (b 1) R' u - c⟫ = ⟪n, c' - c⟫ + R' * ‖m‖ * (u : ℂ).im := fun u => by
    rw [around, show c' + (R' * (u : ℂ).re) • b 0 + (R' * (u : ℂ).im) • b 1 - c =
      (c' - c) + (R' * (u : ℂ).re) • b 0 + (R' * (u : ℂ).im) • b 1 by abel, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, n0, n1]
    ring
  obtain ⟨ux, ex⟩ := exists_around b hR' hx
  obtain ⟨uy, ey⟩ := exists_around b hR' hy
  have hA : 0 < R' * ‖m‖ := mul_pos hR' m1
  have ix : ⟪n, c' - c⟫ + R' * ‖m‖ * (ux : ℂ).im = 0 := by rw [← height, ex, x0]
  have iy : ⟪n, c' - c⟫ + R' * ‖m‖ * (uy : ℂ).im = 0 := by rw [← height, ey, y0]
  have im : (ux : ℂ).im = (uy : ℂ).im := mul_left_cancel₀ hA.ne' (by linarith)
  have sx := circle_re_sq_add_im_sq ux
  have sy := circle_re_sq_add_im_sq uy
  have ne : (ux : ℂ).re ≠ (uy : ℂ).re := fun h => by
    have : ux = uy := Circle.ext (Complex.ext h im)
    rw [← ex, this, ey] at inn
    linarith
  have opp : (ux : ℂ).re = -(uy : ℂ).re := by
    have : ((ux : ℂ).re - (uy : ℂ).re) * ((ux : ℂ).re + (uy : ℂ).re) = 0 := by rw [im] at sx; linear_combination sx - sy
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) ne
    · linarith
  have y1 : (uy : ℂ).re ≠ 0 := fun h => ne (by rw [opp, h, neg_zero])
  have small : |⟪n, c' - c⟫| < R' * ‖m‖ := by
    have e : ⟪n, c' - c⟫ = -(R' * ‖m‖ * (uy : ℂ).im) := by linarith
    have : |(uy : ℂ).im| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      have := pow_pos (abs_pos.2 y1) 2
      rw [sq_abs] at this
      linarith
    rw [e, abs_neg, abs_mul, abs_of_pos hA]
    exact mul_lt_of_lt_one_right hA this
  -- The sense of the first direction, so that the crossing outside is on the right.
  obtain ⟨σ, hσ, σy⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (uy : ℂ).re := by
    rcases y1.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  -- The circle, gone round in that sense.
  obtain ⟨τ, cτ, τre, τim⟩ : ∃ τ : Circle → Circle, Continuous τ ∧ (∀ u, (τ u : ℂ).re = σ * (u : ℂ).re) ∧ ∀ u, (τ u : ℂ).im = (u : ℂ).im := by
    have mem : ∀ u : Circle, (⟨σ * (u : ℂ).re, (u : ℂ).im⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := fun u => by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have := circle_re_sq_add_im_sq u
      rcases hσ with rfl | rfl <;> dsimp only <;> linarith
    refine ⟨fun u => ⟨_, mem u⟩, ?_, fun u => rfl, fun u => rfl⟩
    refine continuous_induced_rng.2 ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.mul (Complex.continuous_re.comp continuous_circle_coe)).prodMk
      (Complex.continuous_im.comp continuous_circle_coe))
  have cγ : Continuous fun u => around c' (b 0) (b 1) R' (τ u) := (continuous_around _ _ _ _).comp cτ
  refine ⟨⟨_, cγ⟩, fun u => b2 ▸ around_mem b hR'.le _, fun w hw => ?_⟩
  refine not_nullhomotopic_of_crosses (p := fun u => (offset c n R (around c' (b 0) (b 1) R' (τ u))).re)
    (Complex.continuous_re.comp ((continuous_offset c n R).comp cγ)) small (fun u hu => ?_) fun u => ?_
  · -- A point of the second circle in the plane of the first is one of the two.
    have flat : ⟪n, around c' (b 0) (b 1) R' (τ u) - c⟫ = 0 := by rw [height, τim, hu]
    have iu : (u : ℂ).im = (uy : ℂ).im := mul_left_cancel₀ hA.ne' (by linarith)
    have su := circle_re_sq_add_im_sq (τ u)
    rw [τim, iu] at su
    have : ((τ u : ℂ).re - (uy : ℂ).re) * ((τ u : ℂ).re + (uy : ℂ).re) = 0 := by linear_combination su - sy
    have σσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have back : (u : ℂ).re = σ * (τ u : ℂ).re := by rw [τre, ← mul_assoc, σσ, one_mul]
    rw [offset_re_of_flat R flat, back]
    rcases mul_eq_zero.1 this with h | h
    · have : τ u = uy := Circle.ext (Complex.ext (sub_eq_zero.1 h) (by rw [τim, iu]))
      rw [this, ey]
      exact mul_pos (sub_pos.2 out) σy
    · have : τ u = ux := Circle.ext (Complex.ext (by rw [opp]; linarith) (by rw [τim, iu, im]))
      rw [this, ex, opp]
      exact mul_pos_of_neg_of_neg (sub_neg.2 inn) (by linarith)
  · rw [hw]
    refine Complex.ext rfl ?_
    change ⟪n, around c' (b 0) (b 1) R' (τ u) - c⟫ = _
    rw [height, τim]

/-- **Two linked circles.** The circle about `c'` crosses the plane of the circle about `c` in a point inside that circle and in a point
outside. The map `f t` moves it, and may bend and stretch it, and at no time meets the still circle. Then at no time does the
moved circle lie in a convex set that is free of the still one. -/
theorem circles_inseparable {c n c' n' : E³} {R R' : ℝ} (hn' : ‖n'‖ = 1) (hR' : 0 < R')
    {x y : E³} (hx : x ∈ circleIn c' n' R') (hy : y ∈ circleIn c' n' R') (x0 : ⟪n, x - c⟫ = 0) (y0 : ⟪n, y - c⟫ = 0)
    (inn : dist x c < R) (out : R < dist y c) {f : unitInterval → E³ → E³} (cf : Continuous fun q : unitInterval × E³ => f q.1 q.2)
    (f0 : ∀ x, f 0 x = x) (off : ∀ t, ∀ x ∈ circleIn c' n' R', f t x ∉ circleIn c n R) {K : Set E³} (hK : Convex ℝ K)
    (hd : Disjoint K (circleIn c n R)) (t : unitInterval) : ¬ ∀ x ∈ circleIn c' n' R', f t x ∈ K := by
  intro ht
  obtain ⟨γ, hγ, nn⟩ := exists_loop hn' hR' (fun x hx => f0 x ▸ off 0 x hx) hx hy x0 y0 inn out
  have co := continuous_offset c n R
  have ne : ∀ s u, offset c n R (f s (γ u)) ≠ 0 := fun s u h => off s _ (hγ u) (mem_circleIn_of_offset_eq_zero h)
  have cs : ∀ s, Continuous fun u => f s (γ u) := fun s => cf.comp (continuous_const.prodMk γ.continuous)
  let w : unitInterval → C(Circle, Punctured) := fun s => ⟨fun u => ⟨_, ne s u⟩, (co.comp (cs s)).subtype_mk _⟩
  -- The motion up to the time `t` joins the loop of the circle to that of the moved one.
  have H : (w 0).Homotopic (w t) := ⟨{
    toFun := fun q => ⟨_, ne (q.1 * t) q.2⟩
    continuous_toFun := (co.comp (cf.comp ((continuous_fst.mul continuous_const).prodMk (γ.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [w])
    map_one_left := fun u => Subtype.ext (by simp [w]) }⟩
  -- In the convex set that one is shrunk to a point.
  have := hK.contractibleSpace ⟨_, ht _ (hγ 1)⟩
  let i : C(K, Punctured) := ⟨fun x => ⟨offset c n R x, fun h => hd.le_bot ⟨x.2, mem_circleIn_of_offset_eq_zero h⟩⟩,
    (co.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(Circle, K) := ⟨fun u => ⟨_, ht _ (hγ u)⟩, (cs t).subtype_mk _⟩
  have g : (w t).Nullhomotopic := ((id_nullhomotopic K).comp_right i).comp_left j
  obtain ⟨z, hz⟩ := g
  exact nn (w 0) (fun u => by change offset c n R (f 0 (γ u)) = _; rw [f0]) ⟨z, H.trans hz⟩

end LeanKernel.Assembly
