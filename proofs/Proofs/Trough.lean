import Proofs.Height

/-!
# Heights above the cross-section of a parabolic cylinder

This file proves that `Face.heightOver` is correct for an edge on a parabolic cylinder. It gives the integral of the
height of the edge's plane above the cylinder's cross-section, with respect to the arc length of the cross-section and
with respect to `t² dt`.

## Main definitions

* `LeanKernel.rootT`, `LeanKernel.rootTT`: antiderivatives of `t √R` and `t² √R`, with `R = A t² + B t + C`.
* `LeanKernel.liftP`: the height of a plane above the point of the parabolic cross-section at `t`.

## Main statements

* `LeanKernel.rootT_deriv`: `rootT` and `rootTT` are antiderivatives of `t √R` and `t² √R`.
* `LeanKernel.overPart_eq`: what `Face.overPart` gives at `t`.
* `LeanKernel.heightOver_bow`: `Face.heightOver` on a parabolic edge is the integral of the plane's height.

## Tags

parabolic cylinder, arc length, integral, antiderivative, height
-/

namespace LeanKernel
open Real Set

/-- `rootT A B C t` is an antiderivative of `t √R`, with `R = A t² + B t + C`, written using that of `√R`. -/
noncomputable def rootT (A B C t : ℝ) : ℝ :=
  (A * t * t + B * t + C) * √(A * t * t + B * t + C) / (3 * A) - B / (2 * A) * slant A B C t

/-- `rootTT A B C t` is an antiderivative of `t² √R`, written using the antiderivatives of `√R` and `t √R`. -/
noncomputable def rootTT (A B C t : ℝ) : ℝ :=
  t * ((A * t * t + B * t + C) * √(A * t * t + B * t + C)) / (4 * A) - 5 * B / (8 * A) * rootT A B C t -
    C / (4 * A) * slant A B C t

theorem rootT_deriv {A B C t : ℝ} (A0 : A ≠ 0) (pos : 0 < A * t * t + B * t + C) :
    HasDerivAt (rootT A B C) (t * √(A * t * t + B * t + C)) t ∧
      HasDerivAt (rootTT A B C) (t ^ 2 * √(A * t * t + B * t + C)) t := by
  have dq : HasDerivAt (fun t : ℝ => A * t * t + B * t + C) (2 * A * t + B) t := by
    have := (((hasDerivAt_id' t).const_mul A).fun_mul (hasDerivAt_id' t)).fun_add ((hasDerivAt_id' t).const_mul B)
      |>.add_const C
    exact this.congr_deriv (by ring)
  have dr := dq.sqrt pos.ne'
  have r0 := Real.sqrt_pos.2 pos
  have rr := Real.mul_self_sqrt pos.le
  have d3 := dq.fun_mul dr
  have ds := slant_deriv pos
  have D1 : HasDerivAt (rootT A B C) (t * √(A * t * t + B * t + C)) t := by
    refine ((d3.div_const (3 * A)).fun_sub (ds.const_mul (B / (2 * A)))).congr_deriv ?_
    generalize √(A * t * t + B * t + C) = r at *
    field_simp
    linear_combination (-(2 * A * t + B)) * rr
  refine ⟨D1, ?_⟩
  refine ((((hasDerivAt_id' t).fun_mul d3).div_const (4 * A)).fun_sub (D1.const_mul (5 * B / (8 * A))) |>.fun_sub
    (ds.const_mul (C / (4 * A)))).congr_deriv ?_
  generalize √(A * t * t + B * t + C) = r at *
  field_simp
  linear_combination (-(8 * t * B + 16 * t ^ 2 * A)) * rr

/-- `Face.overPart` gives at `t` an antiderivative of the height with respect to the arc length of the
cross-section, and one with respect to `t² dt`. -/
theorem overPart_eq {u w : P3} {h0 h1 h2 t : Surd} {H0 H1 H2 τ : ℝ} {P : Val} {Q : Surd} (hu : u.Fit) (hw : w.Fit)
    (e0 : h0.Eq H0) (e1 : h1.Eq H1) (e2 : h2.Eq H2) (ht : t.Eq τ)
    (pos : 0 ≤ 4 * w.real.dot w.real * τ * τ + 4 * u.real.dot w.real * τ + u.real.dot u.real)
    (e : Face.overPart u w h0 h1 h2 t = .ok (P, Q)) :
    let A := 4 * w.real.dot w.real
    let B := 4 * u.real.dot w.real
    let C := u.real.dot u.real
    P.Eq (H0 * slant A B C τ + H1 * rootT A B C τ + H2 * rootTT A B C τ) ∧
      Q.Eq (H0 * τ ^ 3 / 3 + H1 * τ ^ 4 / 4 + H2 * τ ^ 5 / 5) := by
  intro A B C
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  have eA : (4 * V3.dot w w).Eq A := (eqNat 4).mul (D hw hw)
  have eB : (4 * V3.dot u w).Eq B := (eqNat 4).mul (D hu hw)
  have eC : (V3.dot u u).Eq C := D hu hu
  unfold Face.overPart at e
  dsimp only at e
  obtain ⟨s0, es, e⟩ := bind_ok e
  have S0 := rootSum_eq eA eB eC ht pos es
  have eR := ((eA.mul ht).mul ht).add (eB.mul ht) |>.add eC
  obtain ⟨r, er, -, e⟩ := root_run' eR e
  obtain rfl := (Prod.mk.inj (Except.ok.inj e)).1.symm
  obtain rfl := (Prod.mk.inj (Except.ok.inj e)).2.symm
  have R3 := eR.mul er
  have S1 := (R3.div ((eqNat 3).mul eA)).form.sub ((eB.div ((eqNat 2).mul eA)).form.mul S0)
  have S2 := (((ht.mul R3).div ((eqNat 4).mul eA)).form.sub (((eqNat 5).mul eB |>.div ((eqNat 8).mul eA)).form.mul S1)).sub
    ((eC.div ((eqNat 4).mul eA)).form.mul S0)
  refine ⟨?_, ?_⟩
  · have := ((e0.form.mul S0).add (e1.form.mul S1)).add (e2.form.mul S2)
    convert this using 1
    unfold rootTT rootT; push_cast; ring
  · have t3 := (ht.mul ht).mul ht
    have := ((((e0.mul t3).div (eqNat 3)).add (((e1.mul t3).mul ht).div (eqNat 4))).add
      ((((e2.mul t3).mul ht).mul ht).div (eqNat 5)))
    convert this using 1; push_cast; ring

/-- `liftP n o c u w a ℓ t` is the height, along the axis `a` of length `ℓ`, of the plane through `o` with normal `n`
above the point of the parabolic cross-section at `t`. -/
noncomputable def liftP (n o c u w a : V3 ℝ) (ℓ t : ℝ) : ℝ :=
  (n.dot (o - c) - t * n.dot u - t ^ 2 * n.dot w) * ℓ / n.dot a

/-- The point at height `liftP` above the cross-section lies on the plane. -/
theorem liftP_on {n o c u w a : V3 ℝ} {ℓ t : ℝ} (hℓ : ℓ ≠ 0) (hn : n.dot a ≠ 0) :
    n.dot (c + V3.smul t u + V3.smul (t ^ 2) w + V3.smul (liftP n o c u w a ℓ t / ℓ) a - o) = 0 := by
  have : liftP n o c u w a ℓ t / ℓ * n.dot a = n.dot (o - c) - t * n.dot u - t ^ 2 * n.dot w := by
    unfold liftP; field_simp
  simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] at this ⊢
  linear_combination this

/-- On a parabolic edge between two points of the parabolic cylinder given by `u` and `w`, `Face.heightOver` gives the
integral of the height of the edge's plane above the cylinder's cross-section, with respect to arc length from one point
to the other, and the same integral with respect to `t² dt`. -/
theorem heightOver_bow {c u w o u' w' p q : P3} {back : Bool} {e : Coedge} {x : Val} {y : Surd} {tp tq kp kq : ℝ}
    (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (ho : o.Fit) (hu' : u'.Fit) (hw' : w'.Fit) (hp : p.Fit) (hq : q.Fit)
    (hax : (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0)
    (hg : e.edge.curve = .bow o u' w' back) (he : e.ends = some (p, q))
    (pp : p.real - c.real = V3.smul tp u.real + V3.smul (tp ^ 2) w.real + V3.smul kp (u.real.cross w.real))
    (pq : q.real - c.real = V3.smul tq u.real + V3.smul (tq ^ 2) w.real + V3.smul kq (u.real.cross w.real))
    (h : Face.heightOver c u w e = .ok (x, y)) :
    let n := u'.real.cross w'.real
    let a := u.real.cross w.real
    x.Eq (∫ t in tp..tq, liftP n o.real c.real u.real w.real a √(a.dot a) t *
        √(u.real.dot u.real + 4 * t * u.real.dot w.real + 4 * t ^ 2 * w.real.dot w.real)) ∧
      y.val = ∫ t in tp..tq, liftP n o.real c.real u.real w.real a √(a.dot a) t * t ^ 2 := by
  intro n a
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  -- The cross-section has positive speed, and we find the parameter of each end point.
  have lag : a.dot a = u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real := by
    simp only [a, V3.dot, V3.cross]; ring
  have ww : 0 < w.real.dot w.real := lt_of_le_of_ne (dot_self_nonneg _) (fun z => hax (by
    rw [show u.real.cross w.real = ⟨0, 0, 0⟩ from cross_zero_right _ z.symm]; simp [V3.dot]))
  have aa : 0 < a.dot a := lt_of_le_of_ne (dot_self_nonneg _) (Ne.symm hax)
  have pos : ∀ t : ℝ, 0 < 4 * w.real.dot w.real * t * t + 4 * u.real.dot w.real * t + u.real.dot u.real := fun t => by
    nlinarith [sq_nonneg (4 * w.real.dot w.real * t + 2 * u.real.dot w.real)]
  have m := fit_cross hw (fit_cross hu hw)
  have mU : (V3.cross w (V3.cross u w)).real.dot u.real = a.dot a := by
    rw [real_cross hw (fit_cross hu hw), real_cross hu hw, lag]; simp only [V3.dot, V3.cross]; ring
  have along : ∀ {X : P3} {t k : ℝ}, X.Fit →
      X.real - c.real = V3.smul t u.real + V3.smul (t ^ 2) w.real + V3.smul k a →
      ((V3.cross w (V3.cross u w)).dot (X - c) / (V3.cross w (V3.cross u w)).dot u).Eq t := fun {X} {t} {k} hX pX => by
    have := (D m (fit_sub3 hX hc)).div (D m hu)
    refine ⟨this.1, this.2.trans ?_⟩
    rw [real_sub3, pX, mU, real_cross hw (fit_cross hu hw), real_cross hu hw]
    field_simp
    rw [← mU, real_cross hw (fit_cross hu hw), real_cross hu hw]
    simp only [V3.dot, V3.cross, V3.smul, add_x, add_y, add_z, a]; ring
  -- We compute the heights.
  unfold Face.heightOver at h
  rw [hg, he] at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨len, hl, -, h⟩ := root_run' (D (fit_cross hu hw) (fit_cross hu hw)) h
  rw [real_cross hu hw] at hl
  have na := D (fit_cross hu' hw') (fit_cross hu hw)
  rw [real_cross hu' hw', real_cross hu hw] at na
  have K := hl.div na
  have E0 := (D (fit_cross hu' hw') (fit_sub3 ho hc)).mul K
  have E1 := ((D (fit_cross hu' hw') hu).mul K).neg
  have E2 := ((D (fit_cross hu' hw') hw).mul K).neg
  rw [real_cross hu' hw', real_sub3] at E0
  rw [real_cross hu' hw'] at E1 E2
  obtain ⟨A, eA, h⟩ := bind_ok h
  obtain ⟨B, eB, h⟩ := bind_ok h
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1.symm
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2.symm
  obtain ⟨A1, A2⟩ := A
  obtain ⟨B1, B2⟩ := B
  have PA := overPart_eq hu hw E0 E1 E2 (along hp pp) (pos tp).le eA
  have PB := overPart_eq hu hw E0 E1 E2 (along hq pq) (pos tq).le eB
  -- We evaluate the integrals by their antiderivatives.
  have w0 : 4 * w.real.dot w.real ≠ 0 := by positivity
  have speed : ∀ t : ℝ, √(u.real.dot u.real + 4 * t * u.real.dot w.real + 4 * t ^ 2 * w.real.dot w.real) =
      √(4 * w.real.dot w.real * t * t + 4 * u.real.dot w.real * t + u.real.dot u.real) := fun t => by congr 1; ring
  have H : ∀ t : ℝ, liftP n o.real c.real u.real w.real a √(a.dot a) t =
      n.dot (o.real - c.real) * (√(a.dot a) / n.dot a) + -(n.dot u.real * (√(a.dot a) / n.dot a)) * t +
        -(n.dot w.real * (√(a.dot a) / n.dot a)) * t ^ 2 := fun t => by unfold liftP; ring
  refine ⟨?_, ?_⟩
  · have := PB.1.sub PA.1
    convert this using 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
      n.dot (o.real - c.real) * (√(a.dot a) / n.dot a) * slant (4 * w.real.dot w.real) (4 * u.real.dot w.real) (u.real.dot u.real) t +
        -(n.dot u.real * (√(a.dot a) / n.dot a)) * rootT (4 * w.real.dot w.real) (4 * u.real.dot w.real) (u.real.dot u.real) t +
        -(n.dot w.real * (√(a.dot a) / n.dot a)) * rootTT (4 * w.real.dot w.real) (4 * u.real.dot w.real) (u.real.dot u.real) t)]
    · intro t _
      obtain ⟨d1, d2⟩ := rootT_deriv w0 (pos t)
      refine ((((slant_deriv (pos t)).const_mul _).add (d1.const_mul _)).add (d2.const_mul _)).congr_deriv ?_
      rw [H, speed]; ring
    · have cl : Continuous fun t => liftP n o.real c.real u.real w.real a √(a.dot a) t := by simp only [H]; fun_prop
      exact (cl.mul (Real.continuous_sqrt.comp (by fun_prop))).intervalIntegrable _ _
  · have := PB.2.sub PA.2
    rw [this.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
      n.dot (o.real - c.real) * (√(a.dot a) / n.dot a) * t ^ 3 / 3 +
        -(n.dot u.real * (√(a.dot a) / n.dot a)) * t ^ 4 / 4 + -(n.dot w.real * (√(a.dot a) / n.dot a)) * t ^ 5 / 5)]
    · intro t _
      refine (((((hasDerivAt_pow 3 t).const_mul _).div_const 3).add (((hasDerivAt_pow 4 t).const_mul _).div_const 4)).add
        (((hasDerivAt_pow 5 t).const_mul _).div_const 5)).congr_deriv ?_
      rw [H]; push_cast; ring
    · exact (Continuous.intervalIntegrable (by simp only [H]; fun_prop) _ _)

end LeanKernel
