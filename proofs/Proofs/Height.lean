import Proofs.Whole
import Proofs.Squared
import Proofs.Crosses

/-!
# Integrals of the height along an edge of an elliptic cylinder

In this file we prove that `Face.heightAlong` computes, for a planar edge on an elliptic cylinder, the integral of the
height of the edge's plane above the cylinder's cross-section with respect to the arc length of the cross-section,
between the edge's endpoints or once around the cylinder. The kernel uses this integral to measure faces on elliptic
cylinders exactly.

## Main definitions

* `LeanKernel.ccw α β`: the counter-clockwise angle from `α` to `β`, in $(0, 2π]$.
* `LeanKernel.lift`: the height of a plane along the cylinder's axis above a point of the cross-section.

## Main statements

* `LeanKernel.Squared.axis`: semi-axes rotated together stay perpendicular to the axis and span the same normal.
* `LeanKernel.lift_on`: the point at the height `lift` above the cross-section lies on the plane.
* `LeanKernel.heightAlong_arc`: `Face.heightAlong` on an arc between two points of the cylinder.
* `LeanKernel.heightAlong_whole`: `Face.heightAlong` on an edge once around the cylinder.

## Tags

elliptic cylinder, line integral, arc length, planar section
-/

namespace LeanKernel
open Real Set

/-- `ccw α β` is the counter-clockwise angle from `α` to `β` around the circle. It is positive, and it is `2π` when the
two angles give the same point of the circle. -/
noncomputable def ccw (α β : ℝ) : ℝ :=
  place (cos β) (sin β) - place (cos α) (sin α) + if place (cos α) (sin α) < place (cos β) (sin β) then 0 else 2 * π

/-- Semi-axes rotated together stay perpendicular to the original normal `u × w`, and their cross product is that
normal, so it is nonzero when the original one is. -/
theorem Squared.axis {u w U W : V3 ℝ} (h : Squared u w U W) :
    U.dot (u.cross w) = 0 ∧ W.dot (u.cross w) = 0 ∧ U.cross W = u.cross w := by
  obtain ⟨co, si, one, rfl, rfl, -, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [V3.dot, V3.cross, V3.smul, add_x, add_y, add_z]; ring
  · simp only [V3.dot, V3.cross, V3.smul, sub_x, sub_y, sub_z]; ring
  · apply V3.ext' <;> simp only [V3.cross, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]
    · linear_combination (u.y * w.z - u.z * w.y) * one
    · linear_combination (u.z * w.x - u.x * w.z) * one
    · linear_combination (u.x * w.y - u.y * w.x) * one

/-- The cross product with a zero vector on the left is zero. -/
theorem cross_zero_left (W : V3 ℝ) {U : V3 ℝ} (h : U.dot U = 0) : U.cross W = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := dot_self.1 h
  apply V3.ext' <;> simp [V3.cross, a, b, c]

/-- The cross product with a zero vector on the right is zero. -/
theorem cross_zero_right (U : V3 ℝ) {W : V3 ℝ} (h : W.dot W = 0) : U.cross W = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := dot_self.1 h
  apply V3.ext' <;> simp [V3.cross, a, b, c]

/-- The squared length of a vector is nonnegative. -/
theorem dot_self_nonneg (v : V3 ℝ) : 0 ≤ v.dot v := by
  simp only [V3.dot]; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

/-- The cosine and sine of the angle of a point on the cylinder at the angle `θ`, recovered from the point. -/
theorem turn_of {c X U W a : V3 ℝ} {θ k : ℝ} (hU : U.dot U ≠ 0) (hW : W.dot W ≠ 0) (o : U.dot W = 0)
    (ua : U.dot a = 0) (wa : W.dot a = 0)
    (hX : X - c = V3.smul (cos θ) U + V3.smul (sin θ) W + V3.smul k a) :
    (X - c).dot U / U.dot U = cos θ ∧ (X - c).dot W / W.dot W = sin θ := by
  have dU : (X - c).dot U = cos θ * U.dot U := by
    rw [hX]; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at o ua wa ⊢; linear_combination sin θ * o + k * ua
  have dW : (X - c).dot W = sin θ * W.dot W := by
    rw [hX]; simp only [V3.dot, V3.smul, add_x, add_y, add_z] at o ua wa ⊢; linear_combination cos θ * o + k * wa
  exact ⟨by rw [dU]; field_simp, by rw [dW]; field_simp⟩

/-- A bind in `Res` that succeeds comes from a first step that succeeds. -/
theorem bind_ok {α β : Type} {x : Res α} {f : α → Res β} {y : β} (h : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- The height along the axis `a`, of length `ℓ`, of the plane with normal `n` through `m`, above the point of the
cross-section at the angle `θ`. -/
noncomputable def lift (n m c U W a : V3 ℝ) (ℓ θ : ℝ) : ℝ :=
  (n.dot (m - c) - cos θ * n.dot U - sin θ * n.dot W) * ℓ / n.dot a

/-- `lift` is the height of the plane there: the point of the cross-section moved this far up the axis lies on the
plane. -/
theorem lift_on {n m c U W a : V3 ℝ} {ℓ θ : ℝ} (hℓ : ℓ ≠ 0) (hn : n.dot a ≠ 0) :
    n.dot (c + V3.smul (cos θ) U + V3.smul (sin θ) W + V3.smul (lift n m c U W a ℓ θ / ℓ) a - m) = 0 := by
  have : lift n m c U W a ℓ θ / ℓ * n.dot a = n.dot (m - c) - cos θ * n.dot U - sin θ * n.dot W := by
    unfold lift; field_simp
  simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] at this ⊢
  linear_combination this

/-- Linearity of the integral, for the three terms that make up the height. -/
theorem three {g : ℝ → ℝ} (hg : Continuous g) (X1 X2 X3 a b : ℝ) :
    X1 * (∫ θ in a..b, g θ) - X2 * (∫ θ in a..b, cos θ * g θ) - X3 * ∫ θ in a..b, sin θ * g θ =
      ∫ θ in a..b, (X1 - cos θ * X2 - sin θ * X3) * g θ := by
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume a b := fun f h => h.intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    ← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
  congr 1; funext θ; ring

/-- On an arc of an edge between two points of the elliptic cylinder with semi-axes `u` and `w`, `Face.heightAlong`
is the integral of the height of the edge's plane above the cross-section with respect to its arc length between the
two points. It runs counter-clockwise from the angle `θA` to `θB` when the edge runs in the direction of the axis, and
otherwise from `θB` to `θA` with the opposite sign. -/
theorem heightAlong_arc {c u w m u' w' U W A B : P3} {e : Coedge} {v : Val} {θA θB kA kB : ℝ}
    (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (hm : m.Fit) (hu' : u'.Fit) (hw' : w'.Fit) (hA : A.Fit) (hB : B.Fit)
    (hax : (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0)
    (hf : e.edge.curve.frame? = some (m, u', w')) (hsq : squared u w = .ok (U, W)) (he : e.ends = some (A, B))
    (pA : A.real - c.real = V3.smul (cos θA) U.real + V3.smul (sin θA) W.real + V3.smul kA (u.real.cross w.real))
    (pB : B.real - c.real = V3.smul (cos θB) U.real + V3.smul (sin θB) W.real + V3.smul kB (u.real.cross w.real))
    (h : Face.heightAlong c u w e = .ok v) :
    let n := u'.real.cross w'.real
    let a := u.real.cross w.real
    let on := (0 < a.dot n ↔ e.fwd = true)
    let α := if on then θA else θB
    let β := if on then θB else θA
    v.Eq ((if on then 1 else -1) * ∫ θ in α..α + ccw α β,
      lift n m.real c.real U.real W.real a √(a.dot a) θ * √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2)) := by
  intro n a on α β
  obtain ⟨fU, fW, sq⟩ := squared_spec hu hw hsq
  obtain ⟨uA, wA, cr⟩ := sq.axis
  obtain ⟨-, -, -, -, -, o, -⟩ := sq
  have hU : U.real.dot U.real ≠ 0 := fun z => hax (by rw [← cr, cross_zero_left _ z]; simp [V3.dot])
  have hW : W.real.dot W.real ≠ 0 := fun z => hax (by rw [← cr, cross_zero_right _ z]; simp [V3.dot])
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  have T : ∀ {X : P3} {θ k : ℝ}, X.Fit → X.real - c.real = V3.smul (cos θ) U.real + V3.smul (sin θ) W.real + V3.smul k a →
      (V3.dot (X - c) U / V3.dot U U).Eq (cos θ) ∧ (V3.dot (X - c) W / V3.dot W W).Eq (sin θ) := fun {X} {θ} {k} hX pX => by
    obtain ⟨t1, t2⟩ := turn_of hU hW o uA wA pX
    have e1 := (D (fit_sub3 hX hc) fU).div (D fU fU)
    have e2 := (D (fit_sub3 hX hc) fW).div (D fW fW)
    rw [real_sub3] at e1 e2
    exact ⟨⟨e1.1, e1.2.trans t1⟩, ⟨e2.1, e2.2.trans t2⟩⟩
  obtain ⟨ac, as⟩ := T hA pA
  obtain ⟨bc, bs⟩ := T hB pB
  have ep : (V3.dot W W - V3.dot U U).Eq (W.real.dot W.real - U.real.dot U.real) := (D fW fW).sub (D fU fU)
  have er := D fU fU
  have nq : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ (V3.dot W W - V3.dot U U).val * s ^ 2 + (0 : Surd).val * s + (V3.dot U U).val := by
    intro s hs
    rw [ep.2, er.2, Swing.zero_eq.2]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [dot_self_nonneg W.real, dot_self_nonneg U.real]
  have hk : ∀ {w : Weight}, (w = .one ∨ w = .cos) → ∀ k, w = .«over» k → k.Fit ∧ 1 < |k.val| := by
    rintro w (rfl | rfl) k h <;> cases h
  have S := fun {w : Weight} {sine : Bool} (hw : w = .one ∨ w = .cos) =>
    swept_spec (w := w) (sine := sine) ep.1 Swing.zero_eq.1 er.1 (hk hw) (fun _ => hw) nq 4
  -- The integrand, as a function of the angle.
  have root : ∀ θ, √((V3.dot W W - V3.dot U U).val * cos θ ^ 2 + (0 : Surd).val * cos θ + (V3.dot U U).val) =
      √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) := fun θ => by
    rw [ep.2, er.2, Swing.zero_eq.2]; congr 1; linear_combination -(U.real.dot U.real) * sin_sq_add_cos_sq θ
  have g : Continuous fun θ => √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have I1 : ∀ x y, ∫ θ in x..y, swungBy Weight.one.val (V3.dot W W - V3.dot U U).val (0 : Surd).val (V3.dot U U).val false θ =
      ∫ θ in x..y, √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) := fun x y => by
    simp only [swungBy, swung, Weight.val, Bool.false_eq_true, ite_false, one_mul, root]
  have I2 : ∀ x y, ∫ θ in x..y, swungBy Weight.cos.val (V3.dot W W - V3.dot U U).val (0 : Surd).val (V3.dot U U).val false θ =
      ∫ θ in x..y, cos θ * √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) := fun x y => by
    simp only [swungBy, swung, Weight.val, Bool.false_eq_true, ite_false, one_mul, root]
  have I3 : ∀ x y, ∫ θ in x..y, swungBy Weight.one.val (V3.dot W W - V3.dot U U).val (0 : Surd).val (V3.dot U U).val true θ =
      ∫ θ in x..y, sin θ * √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) := fun x y => by
    simp only [swungBy, swung, Weight.val, ite_true, one_mul, root]
  have unit := fun θ : ℝ => (show cos θ ^ 2 + sin θ ^ 2 = 1 by linear_combination cos_sq_add_sin_sq θ)
  -- The angle by which the kernel advances.
  have ang : ∀ {s t : Turn} {σ τ : ℝ}, s.1.Eq (cos σ) → s.2.Eq (sin σ) → t.1.Eq (cos τ) → t.2.Eq (sin τ) →
      (Coedge.angle s t).val = ccw σ τ := fun hs1 hs2 ht1 ht2 => by
    rw [angle_place hs1.1 hs2.1 ht1.1 ht2.1 (by rw [hs1.2, hs2.2]; exact unit _) (by rw [ht1.2, ht2.2]; exact unit _),
      hs1.2, hs2.2, ht1.2, ht2.2]; rfl
  -- The heights of the plane above the cross-section.
  obtain ⟨len, hl, -, h⟩ := root_run' (D (fit_cross hu hw) (fit_cross hu hw)) (by
    unfold Face.heightAlong at h; rw [hf, hsq] at h; exact h)
  rw [real_cross hu hw] at hl
  have na := D (fit_cross hu' hw') (fit_cross hu hw)
  rw [real_cross hu' hw', real_cross hu hw] at na
  have X1 := ((D (fit_cross hu' hw') (fit_sub3 hm hc)).mul hl).div na
  have X2 := ((D (fit_cross hu' hw') fU).mul hl).div na
  have X3 := ((D (fit_cross hu' hw') fW).mul hl).div na
  rw [real_cross hu' hw', real_sub3] at X1
  rw [real_cross hu' hw'] at X2 X3
  have sg := (D (fit_cross hu hw) (fit_cross hu' hw')).pos_iff
  rw [real_cross hu hw, real_cross hu' hw'] at sg
  rw [he] at h
  dsimp only at h
  generalize hO : (decide (((V3.cross u w).dot (V3.cross u' w')).sign > 0) == e.fwd) = O at h
  have On : O = true ↔ on := by
    rw [← hO]; cases hfw : e.fwd <;> simp [on, sg, hfw, a, n]
  have comb : ∀ {s t : Turn} {σ τ : ℝ} {f1 f2 f3 : Val}, s.1.Eq (cos σ) → s.2.Eq (sin σ) → t.1.Eq (cos τ) → t.2.Eq (sin τ) →
      swept (V3.dot W W - V3.dot U U) 0 (V3.dot U U) Weight.one false 4 s t = .ok f1 →
      swept (V3.dot W W - V3.dot U U) 0 (V3.dot U U) Weight.cos false 4 s t = .ok f2 →
      swept (V3.dot W W - V3.dot U U) 0 (V3.dot U U) Weight.one true 4 s t = .ok f3 →
      (Val.ofSurd ((V3.cross u' w').dot (m - c) * len / (V3.cross u' w').dot (V3.cross u w)) * f1 -
        Val.ofSurd ((V3.cross u' w').dot U * len / (V3.cross u' w').dot (V3.cross u w)) * f2 -
        Val.ofSurd ((V3.cross u' w').dot W * len / (V3.cross u' w').dot (V3.cross u w)) * f3).Eq
        (∫ θ in σ..σ + ccw σ τ, lift n m.real c.real U.real W.real a √(a.dot a) θ *
          √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2)) := by
    intro s t σ τ f1 f2 f3 hs1 hs2 ht1 ht2 e1 e2 e3
    have u1 : s.1.val ^ 2 + s.2.val ^ 2 = 1 := by rw [hs1.2, hs2.2]; exact unit _
    have u2 : t.1.val ^ 2 + t.2.val ^ 2 = 1 := by rw [ht1.2, ht2.2]; exact unit _
    have R1 := S (Or.inl rfl) s t σ hs1.1 hs2.1 ht1.1 ht2.1 u1 u2 hs1.2.symm hs2.2.symm e1
    have R2 := S (Or.inr rfl) s t σ hs1.1 hs2.1 ht1.1 ht2.1 u1 u2 hs1.2.symm hs2.2.symm e2
    have R3 := S (Or.inl rfl) s t σ hs1.1 hs2.1 ht1.1 ht2.1 u1 u2 hs1.2.symm hs2.2.symm e3
    rw [ang hs1 hs2 ht1 ht2, I1] at R1
    rw [ang hs1 hs2 ht1 ht2, I2] at R2
    rw [ang hs1 hs2 ht1 ht2, I3] at R3
    have := ((X1.form.mul R1).sub (X2.form.mul R2)).sub (X3.form.mul R3)
    rw [three g] at this
    convert this using 2; funext θ; unfold lift; ring
  cases O
  · have nO : ¬ on := fun k => Bool.false_ne_true (On.2 k)
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨f1, e1, h⟩ := bind_ok h
    obtain ⟨f2, e2, h⟩ := bind_ok h
    obtain ⟨f3, e3, h⟩ := bind_ok h
    obtain ⟨_, hp, h⟩ := bind_ok h
    obtain rfl := Except.ok.inj hp
    obtain rfl := (Except.ok.inj h).symm
    simp only [α, β, nO, ite_false]
    rw [neg_one_mul]
    exact (comb bc bs ac as e1 e2 e3).neg
  · have yO : on := On.1 rfl
    simp only [ite_true] at h
    obtain ⟨f1, e1, h⟩ := bind_ok h
    obtain ⟨f2, e2, h⟩ := bind_ok h
    obtain ⟨f3, e3, h⟩ := bind_ok h
    obtain ⟨_, hp, h⟩ := bind_ok h
    obtain rfl := Except.ok.inj hp
    obtain rfl := (Except.ok.inj h).symm
    simp only [α, β, yO, ite_true]
    rw [one_mul]
    exact comb ac as bc bs e1 e2 e3

/-- On an edge once around the elliptic cylinder with semi-axes `u` and `w`, `Face.heightAlong` is the integral of the
height of the edge's plane above the cross-section with respect to its arc length once around, with the sign of the
edge's direction. -/
theorem heightAlong_whole {c u w m u' w' U W : P3} {e : Coedge} {v : Val}
    (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (hm : m.Fit) (hu' : u'.Fit) (hw' : w'.Fit)
    (hf : e.edge.curve.frame? = some (m, u', w')) (hsq : squared u w = .ok (U, W)) (he : e.ends = none)
    (h : Face.heightAlong c u w e = .ok v) :
    let n := u'.real.cross w'.real
    let a := u.real.cross w.real
    let on := (0 < a.dot n ↔ e.fwd = true)
    v.Eq ((if on then 1 else -1) * ∫ θ in (0 : ℝ)..2 * π,
      lift n m.real c.real U.real W.real a √(a.dot a) θ * √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2)) := by
  intro n a on
  obtain ⟨fU, fW, -⟩ := squared_spec hu hw hsq
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  have ep : (V3.dot W W - V3.dot U U).Eq (W.real.dot W.real - U.real.dot U.real) := (D fW fW).sub (D fU fU)
  have er := D fU fU
  obtain ⟨len, hl, -, h⟩ := root_run' (D (fit_cross hu hw) (fit_cross hu hw)) (by
    unfold Face.heightAlong at h; rw [hf, hsq] at h; exact h)
  rw [real_cross hu hw] at hl
  have na := D (fit_cross hu' hw') (fit_cross hu hw)
  rw [real_cross hu' hw', real_cross hu hw] at na
  have X1 := ((D (fit_cross hu' hw') (fit_sub3 hm hc)).mul hl).div na
  rw [real_cross hu' hw', real_sub3] at X1
  have sg := (D (fit_cross hu hw) (fit_cross hu' hw')).pos_iff
  rw [real_cross hu hw, real_cross hu' hw'] at sg
  rw [he] at h
  dsimp only at h
  obtain ⟨f, ef, h⟩ := bind_ok h
  obtain ⟨_, hp, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj hp
  obtain rfl := (Except.ok.inj h).symm
  -- Over half a revolution, then once around.
  have nq : ∀ s ∈ Icc (-1 : Surd).val (1 : Surd).val,
      0 ≤ (V3.dot W W - V3.dot U U).val * s ^ 2 + (0 : Surd).val * s + (V3.dot U U).val := by
    intro s hs
    rw [Swing.one_eq.neg.2, Swing.one_eq.2] at hs
    rw [ep.2, er.2, Swing.zero_eq.2]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [dot_self_nonneg W.real, dot_self_nonneg U.real]
  have F := swing_spec ep.1 Swing.zero_eq.1 er.1 Swing.one_eq.neg.1 Swing.one_eq.1
    (by rw [Swing.one_eq.neg.2]) (by rw [Swing.one_eq.neg.2, Swing.one_eq.2]; norm_num) (by rw [Swing.one_eq.2])
    (fun k h => by cases h) nq ef
  rw [Swing.one_eq.neg.2, Swing.one_eq.2, arccos_one, arccos_neg_one] at F
  set G := fun y : ℝ => √(W.real.dot W.real * y + U.real.dot U.real * (1 - y))
  have gG : ∀ θ, √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2) = G (cos θ ^ 2) := fun θ => by
    simp only [G]; congr 1; rw [sin_sq]
  have Gc : Continuous G := Real.continuous_sqrt.comp (by fun_prop)
  have half : ∫ θ in (0 : ℝ)..π, swung Weight.one.val (V3.dot W W - V3.dot U U).val (0 : Surd).val (V3.dot U U).val θ =
      ∫ θ in (0 : ℝ)..π, G (cos θ ^ 2) := by
    congr 1; funext θ; simp only [swung, Weight.val, one_mul, G, ep.2, er.2, Swing.zero_eq.2]; congr 1; ring
  rw [half] at F
  have whole : (2 * f).Eq (∫ θ in (0 : ℝ)..2 * π, G (cos θ ^ 2)) := by
    rw [half_whole (g := fun y => G (y ^ 2)) (Gc.comp (continuous_pow 2))]
    exact (show (2 : Val).Eq 2 from (eqNat 2).form).mul F
  have zc := cos_whole Gc
  have zs := sin_whole (g := fun y => G (y ^ 2)) (Gc.comp (continuous_pow 2))
  have key : (Val.ofSurd ((V3.cross u' w').dot (m - c) * len / (V3.cross u' w').dot (V3.cross u w)) * (2 * f) -
      Val.ofSurd ((V3.cross u' w').dot U * len / (V3.cross u' w').dot (V3.cross u w)) * 0 -
      Val.ofSurd ((V3.cross u' w').dot W * len / (V3.cross u' w').dot (V3.cross u w)) * 0).Eq
      (∫ θ in (0 : ℝ)..2 * π, lift n m.real c.real U.real W.real a √(a.dot a) θ *
        √(W.real.dot W.real * cos θ ^ 2 + U.real.dot U.real * sin θ ^ 2)) := by
    have X2 := ((D (fit_cross hu' hw') fU).mul hl).div na
    have X3 := ((D (fit_cross hu' hw') fW).mul hl).div na
    have := ((X1.form.mul whole).sub (X2.form.mul Val.Eq.zero)).sub (X3.form.mul Val.Eq.zero)
    convert this using 1
    simp only [gG]
    have T := fun X1 X2 X3 => three (g := fun θ => G (cos θ ^ 2)) (Gc.comp (continuous_cos.pow 2)) X1 X2 X3 0 (2 * π)
    simp only [zc, zs, mul_zero, sub_zero] at T
    rw [mul_zero, mul_zero, sub_zero, sub_zero, T _ (n.dot U.real * √(a.dot a) / n.dot a)
      (n.dot W.real * √(a.dot a) / n.dot a)]
    congr 1; funext θ; unfold lift; ring
  generalize hO : (decide (((V3.cross u w).dot (V3.cross u' w')).sign > 0) == e.fwd) = O
  have On : O = true ↔ on := by
    rw [← hO]; cases hfw : e.fwd <;> simp [on, sg, hfw, a, n]
  cases O
  · have nO : ¬ on := fun k => Bool.false_ne_true (On.2 k)
    simp only [Bool.false_eq_true, ite_false, nO]
    rw [neg_one_mul]; exact key.neg
  · simp only [ite_true, On.1 rfl]
    rw [one_mul]; exact key

end LeanKernel
