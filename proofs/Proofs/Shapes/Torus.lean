import Mathlib.Analysis.Convex.Contractible
import Proofs.Shapes.Disc
import Proofs.Shapes.Revolved
import Proofs.Shapes.Surfaces

/-!
# A disc revolved about a line in its plane

A disc of radius `r > 0`, whose centre is at the distance `R ≥ 0` from the z axis, is revolved
about the axis.

* Where `r < R`, the disc misses the axis. The solid is homeomorphic to a closed disc times a
  circle, so it is a solid torus, and its boundary to a circle times a circle, so it is a closed
  torus.
* Where `r = R`, the disc touches the axis. The solid is contractible, and its boundary is pinched
  at the point of the axis, so neither is a torus.
* Where `R < r`, the disc crosses the axis. The solid is contractible and its boundary is
  homeomorphic to the sphere, so again neither is a torus. The solid is that of the part of the disc
  at distances `≥ 0`, so its boundary has only the outer part of what the circle sweeps.

A homeomorphism says what the surface is by itself, and not how it lies in space.

This file needs nothing of the kernel.

## Main statements

* `Shapes.revolved_disc_homeomorph_iff`: the solid is a solid torus just when the disc misses the
  axis.
* `Shapes.frontier_revolved_disc_homeomorph_iff`: its boundary is a closed torus just when the disc
  misses the axis.
* `Shapes.frontier_revolved_disc_homeomorph_sphere`: where the disc crosses the axis, the boundary
  is a sphere.

## Tags

torus, solid torus, solid of revolution, horn torus, spindle torus, homeomorphism
-/

open Set Metric Topology Filter

namespace Shapes

local notation "E³" => EuclideanSpace ℝ (Fin 3)

variable {c : ℝ × ℝ} {R r : ℝ}

/-! ### The disc misses the axis -/

/-- **The solid torus.** A disc that misses the axis, revolved, is homeomorphic to a closed disc
times a circle. -/
theorem revolved_disc_homeomorph (hr : 0 < r) (h : r < c.1) :
    Nonempty (revolved (disc c r) ≃ₜ closedBall (0 : ℂ) 1 × Circle) :=
  ⟨(revolvedHomeomorph _ (fst_pos_of_mem_disc hr h)).trans
    ((discHomeomorph c hr).prodCongr (Homeomorph.refl _))⟩

/-- **The closed torus.** The boundary of a disc that misses the axis, revolved, is homeomorphic to
a circle times a circle. -/
theorem frontier_revolved_disc_homeomorph (hr : 0 < r) (h : r < c.1) :
    Nonempty (frontier (revolved (disc c r)) ≃ₜ Circle × Circle) := by
  rw [frontier_revolved (isClosed_disc c r) (fst_pos_of_mem_disc hr h), frontier_disc c hr]
  exact ⟨(revolvedHomeomorph _ fun p hp => fst_pos_of_mem_disc hr h p (rim_subset_disc hp)).trans
    ((rimHomeomorph c hr).prodCongr (Homeomorph.refl _))⟩

/-! ### The solid, where the disc meets the axis -/

/-- Where the disc touches the axis or crosses it, the solid is star-shaped about a point of the
axis. -/
theorem starConvex_revolved (h0 : 0 ≤ c.1) (h : c.1 ≤ r) :
    StarConvex ℝ (!₂[0, 0, c.2] : E³) (revolved (disc c r)) := by
  intro x hx a b ha hb hab
  have hx : ((axial x).1 - c.1) ^ 2 + (x 2 - c.2) ^ 2 ≤ r ^ 2 := hx
  have ρ0 : 0 ≤ (axial x).1 := Real.sqrt_nonneg _
  have e : axial (a • (!₂[0, 0, c.2] : E³) + b • x) = (b * (axial x).1, a * c.2 + b * x 2) := by
    have : (a * 0 + b * x 0) ^ 2 + (a * 0 + b * x 1) ^ 2 = (b * (axial x).1) ^ 2 := by
      rw [mul_pow, axial_fst_sq]; ring
    ext
    · change √((a * 0 + b * x 0) ^ 2 + (a * 0 + b * x 1) ^ 2) = _
      rw [this, Real.sqrt_sq (mul_nonneg hb ρ0)]
    · rfl
  change axial _ ∈ disc c r
  rw [e]
  change (b * (axial x).1 - c.1) ^ 2 + (a * c.2 + b * x 2 - c.2) ^ 2 ≤ r ^ 2
  obtain rfl : a = 1 - b := by linarith
  have b1 : b ≤ 1 := by linarith
  have k : 0 ≤ r ^ 2 - c.1 ^ 2 := by nlinarith
  have q : 0 ≤ b * (1 - b) := mul_nonneg hb (sub_nonneg.2 b1)
  have m : b ^ 2 * (((axial x).1 - c.1) ^ 2 + (x 2 - c.2) ^ 2) ≤ b ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left hx (sq_nonneg b)
  nlinarith [mul_nonneg q (mul_nonneg h0 ρ0), mul_nonneg (mul_nonneg hb hb) k,
    mul_nonneg (sub_nonneg.2 b1) k, mul_nonneg q k]

theorem contractibleSpace_revolved (h0 : 0 ≤ c.1) (h : c.1 ≤ r) :
    ContractibleSpace (revolved (disc c r)) := by
  refine (starConvex_revolved h0 h).contractibleSpace ⟨!₂[0, 0, c.2], ?_⟩
  change (√((0 : ℝ) ^ 2 + 0 ^ 2) - c.1) ^ 2 + (c.2 - c.2) ^ 2 ≤ r ^ 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
  nlinarith

/-- The solid of a disc is a solid torus just when the disc misses the axis. -/
theorem revolved_disc_homeomorph_iff (h0 : 0 ≤ c.1) (hr : 0 < r) :
    Nonempty (revolved (disc c r) ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ r < c.1 := by
  refine ⟨fun ⟨e⟩ => ?_, revolved_disc_homeomorph hr⟩
  by_contra n
  have := contractibleSpace_revolved h0 (not_lt.1 n)
  have := e.symm.contractibleSpace
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  exact not_contractibleSpace_circle (contractibleSpace_snd (X := closedBall (0 : ℂ) 1))

/-! ### The boundary, where the disc meets the axis

First for a disc at the height zero. -/

theorem continuous_axial_fst : Continuous fun x : E³ => (axial x).1 :=
  continuous_fst.comp continuous_axial

theorem norm_sq_eq (x : E³) : ‖x‖ ^ 2 = (axial x).1 ^ 2 + x 2 ^ 2 := by
  rw [axial_fst_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

theorem axial_smul_fst {t : ℝ} (ht : 0 ≤ t) (x : E³) : (axial (t • x)).1 = t * (axial x).1 := by
  change √((t * x 0) ^ 2 + (t * x 1) ^ 2) = t * √(x 0 ^ 2 + x 1 ^ 2)
  rw [show (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

theorem mem_solid (x : E³) :
    x ∈ revolved (disc (R, 0) r) ↔ ‖x‖ ^ 2 ≤ 2 * R * (axial x).1 + (r ^ 2 - R ^ 2) := by
  have h : x ∈ revolved (disc (R, 0) r) ↔ ((axial x).1 - R) ^ 2 + (x 2 - 0) ^ 2 ≤ r ^ 2 := Iff.rfl
  rw [h, norm_sq_eq]
  constructor <;> intro h <;> linarith

theorem mem_shell (x : E³) :
    x ∈ revolved (rim (R, 0) r) ↔ ‖x‖ ^ 2 = 2 * R * (axial x).1 + (r ^ 2 - R ^ 2) := by
  have h : x ∈ revolved (rim (R, 0) r) ↔ ((axial x).1 - R) ^ 2 + (x 2 - 0) ^ 2 = r ^ 2 := Iff.rfl
  rw [h, norm_sq_eq]
  constructor <;> intro h <;> linarith

/-- Where the disc touches the axis or crosses it, the boundary of the solid is still the
circle, revolved. The part of the circle past the axis takes no part. -/
theorem frontier_touching (hR : 0 ≤ R) (h : R ≤ r) :
    frontier (revolved (disc (R, 0) r)) = revolved (rim (R, 0) r) := by
  have hc : IsClosed (revolved (disc (R, 0) r)) := 
    isClosed_revolved (isClosed_disc _ _)
  have k : 0 ≤ r ^ 2 - R ^ 2 := by nlinarith
  rw [hc.frontier_eq]
  ext x
  rw [Set.mem_sdiff, mem_solid, mem_shell]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra n
    refine h2 (mem_interior.2 ⟨{y | ‖y‖ ^ 2 < 2 * R * (axial y).1 + (r ^ 2 - R ^ 2)},
      fun y hy => (mem_solid y).2 (le_of_lt hy), ?_, lt_of_le_of_ne h1 n⟩)
    exact isOpen_lt (by fun_prop) ((continuous_const.mul continuous_axial_fst).add continuous_const)
  · intro e
    refine ⟨e.le, fun hi => ?_⟩
    -- A path out of the solid.
    obtain ⟨γ, cγ, γ0, out⟩ : ∃ γ : ℝ → E³, Continuous γ ∧ γ 0 = x ∧
        ∀ t, 0 < t → γ t ∉ revolved (disc (R, 0) r) := by
      by_cases x0 : x = 0
      · subst x0
        have r0 : (axial (0 : E³)).1 = 0 := by simp [axial]
        have k0 : r ^ 2 - R ^ 2 = 0 := by rw [norm_zero, r0] at e; linarith
        refine ⟨fun t => t • EuclideanSpace.single 2 1, by fun_prop, by simp, fun t ht m => ?_⟩
        rw [mem_solid, axial_smul_fst ht.le, norm_smul, k0] at m
        have : (axial (EuclideanSpace.single 2 1)).1 = 0 := by simp [axial]
        rw [this] at m
        simp at m
        nlinarith [mul_pos ht ht]
      · refine ⟨fun t => (1 + t) • x, by fun_prop, by simp, fun t ht m => ?_⟩
        rw [mem_solid, axial_smul_fst (by linarith), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          e] at m
        have n : 0 < ‖x‖ ^ 2 := by positivity
        rw [e] at n
        nlinarith [mul_pos ht n, mul_pos (mul_pos ht ht) n, mul_nonneg ht.le k,
          mul_nonneg ht.le (mul_nonneg hR (axial_fst_nonneg x))]
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ revolved (disc (R, 0) r) :=
      cγ.continuousAt.eventually (by rw [γ0]; exact mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨t, h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact out t h2 h1

/-- **The spindle.** Where the disc crosses the axis, the boundary of the solid is homeomorphic to
the sphere. -/
theorem spindle_sphere (hR : 0 ≤ R) (h : R < r) :
    Nonempty (frontier (revolved (disc (R, 0) r)) ≃ₜ sphere (0 : E³) 1) := by
  have k : 0 < r ^ 2 - R ^ 2 := by nlinarith
  rw [frontier_touching hR h.le]
  -- How far the boundary is from the origin in a direction.
  let T : E³ → ℝ := fun v => R * (axial v).1 + √((R * (axial v).1) ^ 2 + (r ^ 2 - R ^ 2))
  have cT : Continuous T := by
    have := continuous_axial_fst
    fun_prop
  have Ts : ∀ v, √((R * (axial v).1) ^ 2 + (r ^ 2 - R ^ 2)) ^ 2 =
      (R * (axial v).1) ^ 2 + (r ^ 2 - R ^ 2) := fun v => Real.sq_sqrt (by positivity)
  have T0 : ∀ v, 0 < T v := fun v =>
    add_pos_of_nonneg_of_pos (mul_nonneg hR (axial_fst_nonneg v))
      (Real.sqrt_pos.2 (by positivity))
  have Te : ∀ v, T v ^ 2 = 2 * R * (T v * (axial v).1) + (r ^ 2 - R ^ 2) := fun v => by
    have := Ts v
    simp only [T]; linear_combination this
  have ne : ∀ x : revolved (rim (R, 0) r), ‖(x : E³)‖ ≠ 0 := fun x e => by
    have := (mem_shell _).1 x.2
    rw [e] at this
    nlinarith [mul_nonneg hR (axial_fst_nonneg (x : E³))]
  refine ⟨{
    toFun := fun x => ⟨‖(x : E³)‖⁻¹ • (x : E³), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne x)]⟩
    invFun := fun v => ⟨T v • (v : E³), by
      have hv := mem_sphere_zero_iff_norm.1 v.2
      rw [mem_shell, axial_smul_fst (T0 _).le, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
        Te]⟩
    left_inv := fun x => by
      have hx := (mem_shell _).1 x.2
      have p : 0 < ‖(x : E³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (ne x))
      have e : T (‖(x : E³)‖⁻¹ • (x : E³)) = ‖(x : E³)‖ := by
        have e1 := Te (‖(x : E³)‖⁻¹ • (x : E³))
        have p1 := T0 (‖(x : E³)‖⁻¹ • (x : E³))
        rw [axial_smul_fst (inv_nonneg.2 p.le)] at e1
        generalize T (‖(x : E³)‖⁻¹ • (x : E³)) = s at e1 p1
        generalize ‖(x : E³)‖ = n at hx p e1
        have e2 : n * s ^ 2 = 2 * R * (s * (axial x).1) + n * (r ^ 2 - R ^ 2) := by
          rw [e1]; field_simp
        -- Both are the positive root of one quadratic.
        have f : (s - n) * (n * s + (r ^ 2 - R ^ 2)) = 0 := by linear_combination e2 - s * hx
        rcases mul_eq_zero.1 f with f | f
        · linarith
        · nlinarith [mul_pos p p1]
      refine Subtype.ext ?_
      change T _ • (‖(x : E³)‖⁻¹ • (x : E³)) = x
      rw [e, smul_smul, mul_inv_cancel₀ (ne x), one_smul]
    right_inv := fun v => by
      have hv := mem_sphere_zero_iff_norm.1 v.2
      refine Subtype.ext ?_
      change ‖T v • (v : E³)‖⁻¹ • (T v • (v : E³)) = v
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (T0 _).le, smul_smul,
        inv_mul_cancel₀ (T0 _).ne', one_smul]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.norm.inv₀ ne).smul continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact (cT.comp continuous_subtype_val).smul continuous_subtype_val }⟩

/-- The point of the touching circle at the angle `t` from the axis, in the plane `y = 0`, above the
pinch for `s = 1` and below it for `s = -1`. -/
noncomputable def lip (R s t : ℝ) : E³ := !₂[R - R * Real.cos t, 0, s * (R * Real.sin t)]

theorem continuous_lip (R s : ℝ) : Continuous (lip R s) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
  · exact continuous_const
  · exact continuous_const.mul (continuous_const.mul Real.continuous_sin)

theorem lip_mem {s : ℝ} (hR : 0 < R) (hs : s ^ 2 = 1) (t : ℝ) :
    lip R s t ∈ revolved (rim (R, 0) R) := by
  have a : axial (lip R s t) = (R - R * Real.cos t, s * (R * Real.sin t)) := by
    ext
    · change √((R - R * Real.cos t) ^ 2 + 0 ^ 2) = _
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq]
      nlinarith [Real.cos_le_one t]
    · rfl
  change axial (lip R s t) ∈ rim (R, 0) R
  rw [a]
  change (R - R * Real.cos t - R) ^ 2 + (s * (R * Real.sin t) - 0) ^ 2 = R ^ 2
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t + R ^ 2 * Real.sin t ^ 2 * hs

/-- **The horn is no torus.** Where the disc touches the axis, the boundary of the solid is not
homeomorphic to a circle times a circle. -/
theorem horn_not_torus (hR : 0 < R) :
    IsEmpty (frontier (revolved (disc (R, 0) R)) ≃ₜ Circle × Circle) := by
  rw [frontier_touching hR.le le_rfl]
  refine ⟨fun e => ?_⟩
  have o : (0 : E³) ∈ revolved (rim (R, 0) R) := by rw [mem_shell]; simp [axial]
  -- Near the pinch only the pinch itself has height zero.
  have low : ∀ x : revolved (rim (R, 0) R), ‖(x : E³)‖ < 2 * R → (x : E³) 2 = 0 → x = ⟨0, o⟩ := by
    intro x h1 h2
    have h3 := (mem_shell _).1 x.2
    have h4 := norm_sq_eq (x : E³)
    rw [h2] at h4
    have h5 : (axial (x : E³)).1 = 0 := by
      by_contra n
      have p := lt_of_le_of_ne (axial_fst_nonneg (x : E³)) (Ne.symm n)
      have : (axial (x : E³)).1 = 2 * R := by
        have : (axial (x : E³)).1 * ((axial (x : E³)).1 - 2 * R) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      nlinarith [norm_nonneg (x : E³)]
    refine Subtype.ext (norm_eq_zero.1 ?_)
    rw [h5] at h3
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  -- There are points above and below it as near as one likes.
  have side : ∀ s : ℝ, s ^ 2 = 1 →
      (⟨0, o⟩ : revolved (rim (R, 0) R)) ∈
        closure {x : revolved (rim (R, 0) R) | 0 < s * (x : E³) 2} := by
    intro s hs
    let c : ℝ → revolved (rim (R, 0) R) := fun t => ⟨lip R s t, lip_mem hR hs t⟩
    have cc : Continuous c := (continuous_lip R s).subtype_mk _
    have c0 : c 0 = ⟨0, o⟩ := Subtype.ext (by ext i; fin_cases i <;> simp [c, lip])
    rw [← c0]
    refine mem_closure_of_tendsto ((cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    change 0 < s * (s * (R * Real.sin t))
    rw [← mul_assoc, ← sq, hs, one_mul]
    exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  refine no_pinch e (O := ⟨0, o⟩) (f := fun x => (x : E³) 2) (by fun_prop)
    (V := {x : revolved (rim (R, 0) R) | ‖(x : E³)‖ < 2 * R}) ?_ low rfl ?_ ?_
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hR])
  · simpa using side 1 (by norm_num)
  · simpa using side (-1) (by norm_num)

/-! ### Any height -/

/-- A disc, revolved, is the disc at the height zero, revolved and raised. -/
theorem image_addRight_revolved_disc (c : ℝ × ℝ) (r : ℝ) :
    Homeomorph.addRight (EuclideanSpace.single 2 c.2 : E³) '' revolved (disc (c.1, 0) r) =
      revolved (disc c r) := by
  ext x
  rw [Homeomorph.image_eq_preimage_symm]
  have e : axial ((Homeomorph.addRight (EuclideanSpace.single 2 c.2 : E³)).symm x) =
      ((axial x).1, x 2 - c.2) := by
    change axial (x + -EuclideanSpace.single 2 c.2) = _
    ext <;> simp [axial, sub_eq_add_neg]
  rw [mem_preimage, mem_revolved, mem_revolved, e, mem_disc, mem_disc, sub_zero]
  rfl

/-- The boundary of a disc, revolved, does not depend on the height of the disc. -/
theorem nonempty_frontier_homeomorph_height (c : ℝ × ℝ) (r : ℝ) :
    Nonempty (frontier (revolved (disc (c.1, 0) r)) ≃ₜ frontier (revolved (disc c r))) := by
  rw [← image_addRight_revolved_disc c r, ← Homeomorph.image_frontier]
  exact ⟨Homeomorph.image _ _⟩

/-- **The spindle.** Where the disc crosses the axis, the boundary of its solid is homeomorphic to
the sphere. -/
theorem frontier_revolved_disc_homeomorph_sphere (h0 : 0 ≤ c.1) (h : c.1 < r) :
    Nonempty (frontier (revolved (disc c r)) ≃ₜ sphere (0 : E³) 1) := by
  obtain ⟨f⟩ := nonempty_frontier_homeomorph_height c r
  obtain ⟨e⟩ := spindle_sphere h0 h
  exact ⟨f.symm.trans e⟩

/-- **The boundary of the solid of a disc is a closed torus just when the disc misses the axis.** -/
theorem frontier_revolved_disc_homeomorph_iff (h0 : 0 ≤ c.1) (hr : 0 < r) :
    Nonempty (frontier (revolved (disc c r)) ≃ₜ Circle × Circle) ↔ r < c.1 := by
  refine ⟨fun ⟨e⟩ => ?_, frontier_revolved_disc_homeomorph hr⟩
  rcases lt_trichotomy r c.1 with h | h | h
  · exact h
  · obtain ⟨f⟩ := nonempty_frontier_homeomorph_height c r
    rw [← h] at f
    exact ((horn_not_torus hr).false (f.trans e)).elim
  · obtain ⟨f⟩ := frontier_revolved_disc_homeomorph_sphere h0 h
    exact (isEmpty_sphere_homeomorph_torus.false (f.symm.trans e)).elim

end Shapes
