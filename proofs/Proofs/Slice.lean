import Proofs.Cubed

/-!
# Area of an oblique cone between its apex and an edge

This file proves that `Face.sliceFrom`, on an oblique cone with a circular base, is half of `∫ |x × dx|` from the apex
along an edge, which is the area of the cone between the apex and the edge.

## Main definitions

* `LeanKernel.slice m U W θ`: the rate `|g × g'|` at which the cone from the origin to the base circle
  `g θ = m + cos θ U + sin θ W` sweeps area as `θ` increases.

## Main statements

* `LeanKernel.footFrame_spec`: `Face.footFrame` rotates the semi-axes of the base together, so that the second is
  perpendicular to the offset `m` of the base.
* `LeanKernel.slice_sq`: the square of `slice` is a quadratic in `cos θ`.
* `LeanKernel.sliceFrom_ellipse`: `Face.sliceFrom` on an elliptical edge is the area of the cone between the apex and
  the edge.

## Tags

oblique cone, elliptic cone, surface area, ellipse, integral
-/

namespace LeanKernel
open Real Set

/-- `Face.footFrame u w m` rotates the semi-axes `u` and `w` of the base together by one angle, so that the second is
perpendicular to the offset `m` of the base from the apex. -/
theorem footFrame_spec {u w m U W : P3} (hu : u.Fit) (hw : w.Fit) (hm : m.Fit)
    (o : u.real.dot w.real = 0) (l : u.real.dot u.real = w.real.dot w.real)
    (e : Face.footFrame u w m = .ok (U, W)) :
    U.Fit ∧ W.Fit ∧ ∃ co si : ℝ, co ^ 2 + si ^ 2 = 1 ∧ U.real = V3.smul co u.real + V3.smul si w.real ∧
      W.real = V3.smul co w.real + V3.smul (-si) u.real ∧ m.real.dot W.real = 0 := by
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  have emu := D hm hu
  have emw := D hm hw
  have fA : (V3.smul (V3.dot m u) u + V3.smul (V3.dot m w) w).Fit := fit_add3 (fit_smul emu.1 hu) (fit_smul emw.1 hw)
  have rA : (V3.smul (V3.dot m u) u + V3.smul (V3.dot m w) w).real =
      V3.smul (m.real.dot u.real) u.real + V3.smul (m.real.dot w.real) w.real := by
    rw [real_add, real_smul emu.1 hu, real_smul emw.1 hw, emu.2, emw.2]
  -- The squared length of `(m · u) u + (m · w) w`, which is `|u|²` times the component of `m` in the plane of the base.
  have AA : (V3.smul (m.real.dot u.real) u.real + V3.smul (m.real.dot w.real) w.real).dot
      (V3.smul (m.real.dot u.real) u.real + V3.smul (m.real.dot w.real) w.real) =
      u.real.dot u.real * ((m.real.dot u.real) ^ 2 + (m.real.dot w.real) ^ 2) := by
    have : ∀ a b : ℝ, (V3.smul a u.real + V3.smul b w.real).dot (V3.smul a u.real + V3.smul b w.real) =
        a ^ 2 * u.real.dot u.real + 2 * a * b * u.real.dot w.real + b ^ 2 * w.real.dot w.real := fun a b => by
      simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring
    rw [this, o, ← l]; ring
  unfold Face.footFrame at e
  dsimp only at e
  by_cases z : (V3.smul (V3.dot m u) u + V3.smul (V3.dot m w) w).isZero = true
  · rw [if_pos z] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    have z' := (isZero_dot fA).1 z
    rw [rA, AA] at z'
    -- Then `m` has no component along either semi-axis, or the base has radius zero.
    have mw : m.real.dot w.real = 0 := by
      rcases mul_eq_zero.1 z' with k | k
      · obtain ⟨z1, z2, z3⟩ := dot_self.1 (l ▸ k : w.real.dot w.real = 0)
        simp only [V3.dot, z1, z2, z3]; ring
      · nlinarith [sq_nonneg (m.real.dot u.real), sq_nonneg (m.real.dot w.real)]
    refine ⟨hu, hw, 1, 0, by norm_num, ?_, ?_, mw⟩ <;> apply V3.ext' <;> simp [V3.smul, add_x, add_y, add_z]
  · rw [if_neg z] at e
    have M0 : 0 < (m.real.dot u.real) ^ 2 + (m.real.dot w.real) ^ 2 := by
      rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (m.real.dot u.real)) (sq_nonneg (m.real.dot w.real))) with k | k
      · exact k
      · exfalso; apply z; rw [isZero_dot fA, rA, AA, ← k]; ring
    have l0 : u.real.dot u.real ≠ 0 := fun k => z (by rw [isZero_dot fA, rA, AA, k, zero_mul])
    have eq := (D hu hu).div (D fA fA)
    rw [rA, AA] at eq
    obtain ⟨κ, eκ, -, e⟩ := root_run' eq e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    set M := (m.real.dot u.real) ^ 2 + (m.real.dot w.real) ^ 2
    have kk : √(u.real.dot u.real / (u.real.dot u.real * M)) ^ 2 * M = 1 := by
      rw [Real.sq_sqrt (div_nonneg (dot_self_nonneg _) (mul_nonneg (dot_self_nonneg _) M0.le))]; field_simp
    have fU := fit_smul eκ.1 fA
    have rU : (V3.smul κ (V3.smul (V3.dot m u) u + V3.smul (V3.dot m w) w)).real =
        V3.smul (√(u.real.dot u.real / (u.real.dot u.real * M)) * m.real.dot u.real) u.real +
          V3.smul (√(u.real.dot u.real / (u.real.dot u.real * M)) * m.real.dot w.real) w.real := by
      rw [real_smul eκ.1 fA, rA, eκ.2]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
    set co := √(u.real.dot u.real / (u.real.dot u.real * M)) * m.real.dot u.real
    set si := √(u.real.dot u.real / (u.real.dot u.real * M)) * m.real.dot w.real
    have one : co ^ 2 + si ^ 2 = 1 := by rw [← kk]; simp only [co, si, M]; ring
    have mW : m.real.dot (V3.smul co w.real + V3.smul (-si) u.real) = 0 := by
      simp only [co, si, V3.dot, V3.smul, add_x, add_y, add_z]; ring
    clear_value co si
    have einv := (show (1 : Surd).Eq 1 from Swing.one_eq).div (D hu hu)
    have fC := fit_cross (fit_cross hu hw) fU
    -- `(u × w) × (co u + si w) = |u|² (co w - si u)`, since the two semi-axes are perpendicular and of equal length.
    have T : (u.real.cross w.real).cross (V3.smul co u.real + V3.smul si w.real) =
        V3.smul (u.real.dot u.real) (V3.smul co w.real + V3.smul (-si) u.real) := by
      have o' := o; have l' := l
      simp only [V3.dot] at o' l' ⊢
      apply V3.ext' <;> simp only [V3.smul, V3.cross, add_x, add_y, add_z]
      · linear_combination (si * w.real.x - co * u.real.x) * o' + si * u.real.x * l'
      · linear_combination (si * w.real.y - co * u.real.y) * o' + si * u.real.y * l'
      · linear_combination (si * w.real.z - co * u.real.z) * o' + si * u.real.z * l'
    have rW : (V3.smul (1 / V3.dot u u) ((V3.cross u w).cross (V3.smul κ (V3.smul (V3.dot m u) u +
        V3.smul (V3.dot m w) w)))).real = V3.smul co w.real + V3.smul (-si) u.real := by
      rw [real_smul einv.1 fC, real_cross (fit_cross hu hw) fU, real_cross hu hw, rU, einv.2, T]
      apply V3.ext' <;> simp only [V3.smul] <;> field_simp
    exact ⟨fU, fit_smul einv.1 fC, co, si, one, rU, rW, by rw [rW]; exact mW⟩

/-- Lagrange's identity. -/
theorem cross_dot_cross (a b c d : V3 ℝ) : (a.cross b).dot (c.cross d) = a.dot c * b.dot d - a.dot d * b.dot c := by
  simp only [V3.dot, V3.cross]; ring

/-- `slice m U W θ` is the rate `|g × g'|` at which the cone from the origin to the base circle
`g θ = m + cos θ U + sin θ W` sweeps area at the base as `θ` increases. -/
noncomputable def slice (m U W : V3 ℝ) (θ : ℝ) : ℝ :=
  √(((m + V3.smul (cos θ) U + V3.smul (sin θ) W).cross (V3.smul (-sin θ) U + V3.smul (cos θ) W)).dot
    ((m + V3.smul (cos θ) U + V3.smul (sin θ) W).cross (V3.smul (-sin θ) U + V3.smul (cos θ) W)))

/-- If the semi-axes `U` and `W` of the base are perpendicular and `W` is perpendicular to `m`, the radicand of `slice`
is a quadratic in `cos θ`, which the kernel integrates. -/
theorem slice_sq {m U W : V3 ℝ} (o : U.dot W = 0) (mW : m.dot W = 0) (θ : ℝ) :
    ((m + V3.smul (cos θ) U + V3.smul (sin θ) W).cross (V3.smul (-sin θ) U + V3.smul (cos θ) W)).dot
      ((m + V3.smul (cos θ) U + V3.smul (sin θ) W).cross (V3.smul (-sin θ) U + V3.smul (cos θ) W)) =
    ((m.cross W).dot (m.cross W) - (m.cross U).dot (m.cross U)) * cos θ ^ 2 + 2 * (U.cross W).dot (m.cross W) * cos θ +
      ((U.cross W).dot (U.cross W) + (m.cross U).dot (m.cross U)) := by
  have one := sin_sq_add_cos_sq θ
  have G : (m + V3.smul (cos θ) U + V3.smul (sin θ) W).cross (V3.smul (-sin θ) U + V3.smul (cos θ) W) =
      U.cross W + V3.smul (cos θ) (m.cross W) + V3.smul (-sin θ) (m.cross U) := by
    apply V3.ext' <;> simp only [V3.cross, V3.smul, add_x, add_y, add_z]
    · linear_combination (U.y * W.z - U.z * W.y) * one
    · linear_combination (U.z * W.x - U.x * W.z) * one
    · linear_combination (U.x * W.y - U.y * W.x) * one
  have ad : (U.cross W).dot (m.cross U) = 0 := by rw [cross_dot_cross, dot_comm W U, o, dot_comm W m, mW]; ring
  have bd : (m.cross W).dot (m.cross U) = 0 := by rw [cross_dot_cross, dot_comm W U, o, dot_comm W m, mW]; ring
  have E : ∀ a b d : V3 ℝ, (a + V3.smul (cos θ) b + V3.smul (-sin θ) d).dot (a + V3.smul (cos θ) b + V3.smul (-sin θ) d) =
      a.dot a + cos θ ^ 2 * b.dot b + sin θ ^ 2 * d.dot d + 2 * cos θ * a.dot b - 2 * sin θ * a.dot d -
        2 * cos θ * sin θ * b.dot d := fun a b d => by
    simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring
  rw [G, E, ad, bd]
  linear_combination ((m.cross U).dot (m.cross U)) * one

theorem map_ok {α β : Type} {x : Res α} {f : α → β} {y : β} (h : (f <$> x) = .ok y) : ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error _ => simp [Functor.map, Except.map] at h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- On an oblique cone with a circular base, `Face.sliceFrom` on an elliptical edge is half of `∫ |x × dx|` from the
apex along the edge. The edge at fraction `t` of the way from the apex `c` to the base `c + m + cos θ U + sin θ W`
sweeps `t² / 2` times the `slice` of the base, over a full revolution, or between the angles of its ends in the
direction of the edge. -/
theorem sliceFrom_ellipse {c u w m o u' w' U W : P3} {e : Coedge} {v : Val}
    (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (hm : m.Fit) (ho : o.Fit) (hu' : u'.Fit) (hw' : w'.Fit)
    (hg : e.edge.curve = .ellipse o u' w') (hF : Face.footFrame u w m = .ok (U, W))
    (h : Face.sliceFrom c u w m e = .ok v) :
    let A := u.real.cross w.real
    let n := u'.real.cross w'.real
    let on := (0 < A.dot n ↔ e.fwd = true)
    let t := A.dot (o.real - c.real) / A.dot m.real
    (e.ends = none → v.Eq (t ^ 2 / 2 * (if on then 1 else -1) * ∫ θ in (0 : ℝ)..2 * π, slice m.real U.real W.real θ)) ∧
    ∀ (X Y : P3) (θX θY : ℝ), e.ends = some (X, Y) → X.Fit → Y.Fit → t ≠ 0 →
      X.real - o.real = V3.smul t (V3.smul (cos θX) U.real + V3.smul (sin θX) W.real) →
      Y.real - o.real = V3.smul t (V3.smul (cos θY) U.real + V3.smul (sin θY) W.real) →
      let α := if on then θX else θY
      let β := if on then θY else θX
      v.Eq (t ^ 2 / 2 * (if on then 1 else -1) * ∫ θ in α..α + ccw α β, slice m.real U.real W.real θ) := by
  intro A n on t
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  unfold Face.sliceFrom at h
  rw [hg] at h
  simp only [Curve.frame?] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at c2
  obtain ⟨z1, z2⟩ := c2
  have uw : u.real.dot w.real = 0 := by rw [← real_dot hu hw]; exact (Surd.isZero_spec (fit_dot hu hw)).1 z1
  have l : u.real.dot u.real = w.real.dot w.real := by
    have := (Surd.isZero_spec ((D hu hu).sub (D hw hw)).1).1 z2
    rw [((D hu hu).sub (D hw hw)).2] at this; linarith
  obtain ⟨fU, fW, co, si, one, rU, rW, mW⟩ := footFrame_spec hu hw hm uw l hF
  rw [hF] at h
  obtain ⟨_, hp, h⟩ := bind_ok h
  obtain rfl := (Except.ok.inj hp).symm
  dsimp only at h
  -- The rotated semi-axes of the base are perpendicular and of equal length, with the same orientation as `u` and `w`.
  have oUW : U.real.dot W.real = 0 := by
    rw [rU, rW]; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at uw l ⊢; linear_combination (co ^ 2 - si ^ 2) * uw - co * si * l
  have UU : U.real.dot U.real = u.real.dot u.real := by
    rw [rU]; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at uw l ⊢
    linear_combination 2 * co * si * uw - si ^ 2 * l + (u.real.x * u.real.x + u.real.y * u.real.y + u.real.z * u.real.z) * one
  have WW : W.real.dot W.real = u.real.dot u.real := by
    rw [rW]; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at uw l ⊢
    linear_combination -2 * co * si * uw - co ^ 2 * l + (u.real.x * u.real.x + u.real.y * u.real.y + u.real.z * u.real.z) * one
  have cUW : U.real.cross W.real = A := by
    rw [rU, rW]; apply V3.ext' <;> simp only [A, V3.cross, V3.smul, add_x, add_y, add_z]
    · linear_combination (u.real.y * w.real.z - u.real.z * w.real.y) * one
    · linear_combination (u.real.z * w.real.x - u.real.x * w.real.z) * one
    · linear_combination (u.real.x * w.real.y - u.real.y * w.real.x) * one
  -- The radicand.
  have eb := D (fit_cross hm fW) (fit_cross hm fW)
  have ed := D (fit_cross hm fU) (fit_cross hm fU)
  have eab := D (fit_cross hu hw) (fit_cross hm fW)
  have eaa := D (fit_cross hu hw) (fit_cross hu hw)
  rw [real_cross hm fW] at eb eab; rw [real_cross hm fU] at ed; rw [real_cross hu hw, show (V3.real u).cross (V3.real w) = A from rfl, ← cUW] at eab eaa
  have ep := eb.sub ed
  have eq := Swing.two_eq.mul eab
  have er := eaa.add ed
  have root : ∀ θ, √(((m.real.cross W.real).dot (m.real.cross W.real) - (m.real.cross U.real).dot (m.real.cross U.real)) *
      cos θ ^ 2 + 2 * (U.real.cross W.real).dot (m.real.cross W.real) * cos θ +
      ((U.real.cross W.real).dot (U.real.cross W.real) + (m.real.cross U.real).dot (m.real.cross U.real))) =
      slice m.real U.real W.real θ := fun θ => by rw [slice, slice_sq oUW mW]
  have nq : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ ((m.real.cross W.real).dot (m.real.cross W.real) -
      (m.real.cross U.real).dot (m.real.cross U.real)) * s ^ 2 + 2 * (U.real.cross W.real).dot (m.real.cross W.real) * s +
      ((U.real.cross W.real).dot (U.real.cross W.real) + (m.real.cross U.real).dot (m.real.cross U.real)) := by
    intro s hs
    rw [← cos_arccos hs.1 hs.2, ← slice_sq oUW mW]; exact dot_self_nonneg _
  -- The fraction `t` of the way to the base, and the orientation.
  have et := (D (fit_cross hu hw) (fit_sub3 ho hc)).div (D (fit_cross hu hw) hm)
  rw [real_cross hu hw, real_sub3] at et
  have sg := (D (fit_cross hu hw) (fit_cross hu' hw')).pos_iff
  rw [real_cross hu hw, real_cross hu' hw'] at sg
  generalize hO : (decide (((V3.cross u w).dot (V3.cross u' w')).sign > 0) == e.fwd) = O at h
  have On : O = true ↔ on := by
    rw [← hO]; cases hfw : e.fwd <;> simp [on, sg, hfw, A, n]
  have ES : ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m * ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m) / 2 *
      if O = true then 1 else -1).Eq (t ^ 2 / 2 * (if on then 1 else -1)) := by
    by_cases k : on
    · rw [if_pos (On.2 k), if_pos k]; convert ((et.mul et).div Swing.two_eq).mul Swing.one_eq using 1; simp only [t]; ring
    · rw [if_neg (fun j => k (On.1 j)), if_neg k]
      convert ((et.mul et).div Swing.two_eq).mul Swing.one_eq.neg using 1; simp only [t]; ring
  have hk : ∀ k, Weight.one = .«over» k → k.Fit ∧ 1 < |k.val| := fun k hk => by cases hk
  have nq' : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ ((V3.cross m W).dot (V3.cross m W) - (V3.cross m U).dot (V3.cross m U)).val * s ^ 2 +
      (2 * (V3.cross u w).dot (V3.cross m W)).val * s + ((V3.cross u w).dot (V3.cross u w) +
        (V3.cross m U).dot (V3.cross m U)).val := fun s hs => by rw [ep.2, eq.2, er.2]; exact nq s hs
  refine ⟨fun he => ?_, fun X Y θX θY he hX hY ht pX pY => ?_⟩
  · -- A full revolution: twice the integral from `cos θ = 1` to `cos θ = -1`.
    rw [he] at h
    obtain ⟨a, ea, h⟩ := bind_ok h
    obtain ⟨_, hp, h⟩ := bind_ok h
    obtain rfl := (Except.ok.inj hp).symm
    obtain rfl := (Except.ok.inj h).symm
    have m1 := Swing.one_eq.neg
    have Sw := swing_spec ep.1 eq.1 er.1 m1.1 Swing.one_eq.1 (by rw [m1.2]) (by rw [m1.2, Swing.one_eq.2]; norm_num)
      (by rw [Swing.one_eq.2]) hk (fun s hs => nq' s (by rwa [m1.2, Swing.one_eq.2] at hs)) ea
    rw [Swing.one_eq.2, m1.2, arccos_one, arccos_neg_one] at Sw
    simp only [swung, Weight.val, one_mul, ep.2, eq.2, er.2, root] at Sw
    have G : Continuous fun x : ℝ => √(((m.real.cross W.real).dot (m.real.cross W.real) - (m.real.cross U.real).dot
        (m.real.cross U.real)) * x ^ 2 + 2 * (U.real.cross W.real).dot (m.real.cross W.real) * x +
        ((U.real.cross W.real).dot (U.real.cross W.real) + (m.real.cross U.real).dot (m.real.cross U.real))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hw := half_whole G
    simp only [root] at hw
    rw [hw]
    have := ES.form.mul ((show (2 : Val).Eq 2 from Swing.two_eq.form).mul Sw)
    convert this using 1
  · -- Between the ends: where the edge is at fraction `t` of the way to the base, its points are those of the base,
    -- scaled by `t` about the centre `o` of the edge.
    intro α β
    rw [he] at h
    obtain ⟨f, ef, h⟩ := bind_ok h
    obtain rfl := (Except.ok.inj h).symm
    have u0 : u.real.dot u.real ≠ 0 := fun k => ht (by
      obtain ⟨a1, a2, a3⟩ := dot_self.1 k
      simp only [t, A, V3.cross, V3.dot, a1, a2, a3]; simp)
    have ti := Surd.inv_spec et.1
    have etv : ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m).val = t := et.2
    have TR : ∀ {Z : P3} {θ : ℝ}, Z.Fit → Z.real - o.real = V3.smul t (V3.smul (cos θ) U.real + V3.smul (sin θ) W.real) →
        (V3.dot (V3.smul ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m).inv (Z - o)) U / V3.dot U U).Eq (cos θ) ∧
        (V3.dot (V3.smul ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m).inv (Z - o)) W / V3.dot W W).Eq (sin θ) := by
      intro Z θ hZ pZ
      have fz := fit_smul ti.1 (fit_sub3 hZ ho)
      have rz : (V3.smul ((V3.cross u w).dot (o - c) / (V3.cross u w).dot m).inv (Z - o)).real =
          V3.smul (cos θ) U.real + V3.smul (sin θ) W.real := by
        rw [real_smul ti.1 (fit_sub3 hZ ho), real_sub3, pZ, ti.2, etv]
        apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> field_simp
      have e1 := (D fz fU).div (D fU fU)
      have e2 := (D fz fW).div (D fW fW)
      rw [rz] at e1 e2
      have d1 : (V3.smul (cos θ) U.real + V3.smul (sin θ) W.real).dot U.real = cos θ * U.real.dot U.real := by
        have := oUW; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at this ⊢; linear_combination sin θ * this
      have d2 : (V3.smul (cos θ) U.real + V3.smul (sin θ) W.real).dot W.real = sin θ * W.real.dot W.real := by
        have := oUW; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at this ⊢; linear_combination cos θ * this
      have U0 : U.real.dot U.real ≠ 0 := by rw [UU]; exact u0
      have W0 : W.real.dot W.real ≠ 0 := by rw [WW]; exact u0
      exact ⟨⟨e1.1, by rw [e1.2, d1]; field_simp⟩, ⟨e2.1, by rw [e2.2, d2]; field_simp⟩⟩
    have unit := fun θ : ℝ => (show cos θ ^ 2 + sin θ ^ 2 = 1 by linear_combination cos_sq_add_sin_sq θ)
    have ang : ∀ {s r : Turn} {σ τ : ℝ}, s.1.Eq (cos σ) → s.2.Eq (sin σ) → r.1.Eq (cos τ) → r.2.Eq (sin τ) →
        (Coedge.angle s r).val = ccw σ τ := fun hs1 hs2 hr1 hr2 => by
      rw [angle_place hs1.1 hs2.1 hr1.1 hr2.1 (by rw [hs1.2, hs2.2]; exact unit _) (by rw [hr1.2, hr2.2]; exact unit _),
        hs1.2, hs2.2, hr1.2, hr2.2]; rfl
    have arc : ∀ {s r : Turn} {σ τ : ℝ} {f : Val}, s.1.Eq (cos σ) → s.2.Eq (sin σ) → r.1.Eq (cos τ) → r.2.Eq (sin τ) →
        swept ((V3.cross m W).dot (V3.cross m W) - (V3.cross m U).dot (V3.cross m U)) (2 * (V3.cross u w).dot (V3.cross m W))
          ((V3.cross u w).dot (V3.cross u w) + (V3.cross m U).dot (V3.cross m U)) Weight.one false 4 s r = .ok f →
        f.Eq (∫ θ in σ..σ + ccw σ τ, slice m.real U.real W.real θ) := by
      intro s r σ τ f hs1 hs2 hr1 hr2 e
      have R := swept_spec ep.1 eq.1 er.1 hk (fun hs => by cases hs) nq' 4 s r σ hs1.1 hs2.1 hr1.1 hr2.1
        (by rw [hs1.2, hs2.2]; exact unit _) (by rw [hr1.2, hr2.2]; exact unit _) hs1.2.symm hs2.2.symm e
      rw [ang hs1 hs2 hr1 hr2] at R
      simpa only [swungBy, swung, Weight.val, Bool.false_eq_true, ite_false, one_mul, ep.2, eq.2, er.2, root] using R
    obtain ⟨xc, xs⟩ := TR hX pX
    obtain ⟨yc, ys⟩ := TR hY pY
    cases O
    · have nO : ¬ on := fun k => Bool.false_ne_true (On.2 k)
      simp only [Bool.false_eq_true, ite_false] at ef
      have E := ES.form.mul (arc yc ys xc xs ef)
      simp only [α, β, nO, ite_false] at E ⊢
      exact E
    · have yO : on := On.1 rfl
      simp only [ite_true] at ef
      have E := ES.form.mul (arc xc xs yc ys ef)
      simp only [α, β, yO, ite_true] at E ⊢
      exact E

end LeanKernel
