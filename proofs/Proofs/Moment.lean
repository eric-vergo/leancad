import Proofs.Angle
import Proofs.Placed
import Proofs.Hull
import Proofs.Over

/-!
# Moments of edges

This file proves that `Coedge.moment` is half the integral of `x × dx` along an edge, for lines, arcs and whole circles
and ellipses parametrized by `c + cos θ u + sin θ w`, parabolas, hyperbolas and cubics. It also proves that
`Face.turnAbout` is the angle an arc turns about an axis, and that `Face.heightTurn` is the integral of the height
along the axis with respect to that angle.

## Main definitions

* `LeanKernel.V3.deriv`, `LeanKernel.V3.integral`: the derivative and the integral of a vector-valued function, one
  coordinate at a time.
* `LeanKernel.round3 o u w t`: the point `o + cos t u + sin t w` of a circle or an ellipse.
* `LeanKernel.line3 o v t`, `LeanKernel.plane3 o u w f g t`: the points `o + t v` and `o + f t u + g t w`.

## Main statements

* `LeanKernel.moment_round`, `LeanKernel.moment_whole`: `Coedge.moment` on an arc, and on a whole circle or ellipse.
* `LeanKernel.moment_line`, `LeanKernel.moment_bow`, `LeanKernel.moment_cube`: `Coedge.moment` on a segment, on an
  arc of a parabola or a hyperbola, and on an arc of a cubic.
* `LeanKernel.log_eq`: `Val.log` is the natural logarithm.
* `LeanKernel.turnAbout_round`, `LeanKernel.turnAbout_whole`: `Face.turnAbout` is the angle about the axis.
* `LeanKernel.heightTurn_round`, `LeanKernel.heightTurn_whole`: `Face.heightTurn` is the integral of the height.

## Tags

moment, line integral, cross product, ellipse, parabola, hyperbola, cubic, area
-/

namespace LeanKernel
open Real

/-- `V3.deriv f t` is the derivative of the vector-valued function `f` at `t`, one coordinate at a time. -/
noncomputable def V3.deriv (f : ℝ → V3 ℝ) (t : ℝ) : V3 ℝ :=
  ⟨_root_.deriv (fun s => (f s).x) t, _root_.deriv (fun s => (f s).y) t, _root_.deriv (fun s => (f s).z) t⟩

/-- `V3.integral f a b` is the integral of the vector-valued function `f` from `a` to `b`, one coordinate at a time. -/
noncomputable def V3.integral (f : ℝ → V3 ℝ) (a b : ℝ) : V3 ℝ :=
  ⟨∫ t in a..b, (f t).x, ∫ t in a..b, (f t).y, ∫ t in a..b, (f t).z⟩

/-- `V3.Eq v r` holds when each coordinate of the vector of closed forms `v` denotes the same coordinate of `r`. -/
def V3.Eq (v : V3 Val) (r : V3 ℝ) : Prop := v.x.Eq r.x ∧ v.y.Eq r.y ∧ v.z.Eq r.z

/-- `round3 o u w t` is the point `o + cos t u + sin t w` of a circle or an ellipse. -/
noncomputable def round3 (o u w : V3 ℝ) (t : ℝ) : V3 ℝ :=
  ⟨o.x + cos t * u.x + sin t * w.x, o.y + cos t * u.y + sin t * w.y, o.z + cos t * u.z + sin t * w.z⟩

theorem deriv_round (o u w : V3 ℝ) (t : ℝ) :
    V3.deriv (round3 o u w) t = ⟨-sin t * u.x + cos t * w.x, -sin t * u.y + cos t * w.y, -sin t * u.z + cos t * w.z⟩ := by
  have d : ∀ a b c : ℝ, _root_.deriv (fun s => a + cos s * b + sin s * c) t = -sin t * b + cos t * c := fun a b c =>
    (((hasDerivAt_cos t).mul_const b).const_add a |>.add ((hasDerivAt_sin t).mul_const c)).deriv.trans (by ring)
  simp only [V3.deriv, round3, d]

/-- The integral of one coordinate of `x × dx` along a circle or an ellipse. -/
theorem round_part (o1 o2 u1 u2 w1 w2 a b : ℝ) :
    ∫ t in a..b, ((o1 + cos t * u1 + sin t * w1) * (-sin t * u2 + cos t * w2) -
      (o2 + cos t * u2 + sin t * w2) * (-sin t * u1 + cos t * w1)) =
      (b - a) * (u1 * w2 - u2 * w1) + (sin b - sin a) * (o1 * w2 - o2 * w1) + (cos b - cos a) * (o1 * u2 - o2 * u1) := by
  have e : ∀ t, (o1 + cos t * u1 + sin t * w1) * (-sin t * u2 + cos t * w2) -
      (o2 + cos t * u2 + sin t * w2) * (-sin t * u1 + cos t * w1) =
      (u1 * w2 - u2 * w1) + (o1 * w2 - o2 * w1) * cos t + -(o1 * u2 - o2 * u1) * sin t := fun t => by
    linear_combination (u1 * w2 - u2 * w1) * sin_sq_add_cos_sq t
  simp only [e]
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume a b := fun f h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, smul_eq_mul]
  ring

theorem V3.add_x (a b : V3 ℝ) : (a + b).x = a.x + b.x := rfl
theorem V3.add_y (a b : V3 ℝ) : (a + b).y = a.y + b.y := rfl
theorem V3.add_z (a b : V3 ℝ) : (a + b).z = a.z + b.z := rfl
theorem V3.sub_x (a b : V3 ℝ) : (a - b).x = a.x - b.x := rfl
theorem V3.sub_y (a b : V3 ℝ) : (a - b).y = a.y - b.y := rfl
theorem V3.sub_z (a b : V3 ℝ) : (a - b).z = a.z - b.z := rfl

/-- A vector of exact numbers plus another times a closed form denotes the corresponding real vector. -/
theorem of_add_smul {X Y : P3} (hX : X.Fit) (hY : Y.Fit) {S : Val} {σ : ℝ} (hS : S.Eq σ) :
    (V3.of X + V3.smul S (V3.of Y) : V3 Val).Eq (X.real + Y.real.smul σ) :=
  ⟨(Surd.Eq.form ⟨hX.1, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.1, rfl⟩)),
   (Surd.Eq.form ⟨hX.2.1, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.2.1, rfl⟩)),
   (Surd.Eq.form ⟨hX.2.2, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.2.2, rfl⟩))⟩

/-- `Coedge.moment` on an arc of a circle or an ellipse is half the integral of `x × dx` along it, from the end at the
angle `α` through the angle `Coedge.angle` gives, forwards or backwards according to the orientation of the coedge. -/
theorem moment_round {g : Curve} {o u w : P3} {x y x' y' : Surd} {uses : List Use} {fwd : Bool} {m : V3 Val}
    (hg : (∃ a r2, g = .circle o a u w r2) ∨ g = .ellipse o u w) (ho : o.Fit) (hu : u.Fit) (hw : w.Fit)
    (hx : x.Fit) (hy : y.Fit) (hx' : x'.Fit) (hy' : y'.Fit)
    (ua : x.val ^ 2 + y.val ^ 2 = 1) (ub : x'.val ^ 2 + y'.val ^ 2 = 1) {α : ℝ} (cα : cos α = x.val) (sα : sin α = y.val)
    (e : Coedge.moment ⟨⟨g, some (.turn x y, .turn x' y'), uses, none⟩, fwd⟩ = .ok m) :
    let δ := (Coedge.angle (x, y) (x', y')).val
    let X := round3 o.real u.real w.real
    m.Eq ((V3.integral (fun t => (X t).cross (V3.deriv X t)) (if fwd then α else α + δ) (if fwd then α + δ else α)).smul
      (1 / 2)) := by
  intro δ X
  obtain ⟨fa, δ0, δ1, cδ, sδ⟩ := angle_spec (a := (x, y)) (b := (x', y')) hx hy hx' hy' ua ub
  have hcos : cos (α + δ) = x'.val := by
    simp only [δ]; rw [cos_add, cα, sα, cδ, sδ]; linear_combination x'.val * ua
  have hsin : sin (α + δ) = y'.val := by
    simp only [δ]; rw [sin_add, cα, sα, cδ, sδ]; linear_combination y'.val * ua
  have half : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _
  have vhalf : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have pt : ∀ {a b : Surd}, a.Fit → b.Fit → (o + V3.smul a u + V3.smul b w).Fit ∧
      (o + V3.smul a u + V3.smul b w).real = o.real + u.real.smul a.val + w.real.smul b.val := fun ha hb =>
    ⟨fit_add3 (fit_add3 ho (fit_smul ha hu)) (fit_smul hb hw), by rw [real_add, real_add, real_smul ha hu, real_smul hb hw]⟩
  have P := pt hx hy
  have Q := pt hx' hy'
  have Y : (V3.smul (Surd.ofRat (1 / 2)) (V3.cross u w)).Fit ∧
      (V3.smul (Surd.ofRat (1 / 2)) (V3.cross u w)).real = (u.real.cross w.real).smul (1 / 2) :=
    ⟨fit_smul half (fit_cross hu hw), by rw [real_smul half (fit_cross hu hw), real_cross hu hw, vhalf]⟩
  have Xp : ∀ {p q : P3}, p.Fit → q.Fit → (V3.smul (Surd.ofRat (1 / 2)) (V3.cross o (q - p))).Fit ∧
      (V3.smul (Surd.ofRat (1 / 2)) (V3.cross o (q - p))).real = (o.real.cross (q.real - p.real)).smul (1 / 2) :=
    fun hp hq => ⟨fit_smul half (fit_cross ho (fit_sub3 hq hp)),
      by rw [real_smul half (fit_cross ho (fit_sub3 hq hp)), real_cross ho (fit_sub3 hq hp), real_sub3, vhalf]⟩
  have comp := fun (o1 o2 u1 u2 w1 w2 a b : ℝ) => round_part o1 o2 u1 u2 w1 w2 a b
  rcases hg with ⟨a, r2, rfl⟩ | rfl <;>
  · unfold Coedge.moment at e
    dsimp only [Curve.frame?, Coedge.ends, Coedge.sweep, Option.map, Option.getD, Curve.point] at e
    cases fwd
    · simp only [Bool.false_eq_true, ite_false] at e ⊢
      cases (Except.ok.inj e)
      have R := of_add_smul (Xp Q.1 P.1).1 Y.1 (show (Coedge.angle (x, y) (x', y')).Eq δ from ⟨fa, rfl⟩).neg
      rw [(Xp Q.1 P.1).2, Y.2, Q.2, P.2] at R
      convert R using 1
      simp only [V3.integral, X, deriv_round, round3, V3.cross, V3.smul, comp, hcos, hsin, cα, sα, V3.real]
      simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z, V3.smul]
      congr 1 <;> ring
    · simp only [ite_true] at e ⊢
      cases (Except.ok.inj e)
      have R := of_add_smul (Xp P.1 Q.1).1 Y.1 (show (Coedge.angle (x, y) (x', y')).Eq δ from ⟨fa, rfl⟩)
      rw [(Xp P.1 Q.1).2, Y.2, Q.2, P.2] at R
      convert R using 1
      simp only [V3.integral, X, deriv_round, round3, V3.cross, V3.smul, comp, hcos, hsin, cα, sα, V3.real]
      simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z, V3.smul]
      congr 1 <;> ring

/-- `line3 o v t` is the point `o + t v` of a line. -/
noncomputable def line3 (o v : V3 ℝ) (t : ℝ) : V3 ℝ := ⟨o.x + t * v.x, o.y + t * v.y, o.z + t * v.z⟩

theorem deriv_line (o v : V3 ℝ) (t : ℝ) : V3.deriv (line3 o v) t = v := by
  have d : ∀ a b : ℝ, _root_.deriv (fun s => a + s * b) t = b := fun a b =>
    (((hasDerivAt_id' t).mul_const b).const_add a).deriv.trans (by ring)
  simp only [V3.deriv, line3, d]

/-- `Coedge.moment` on a segment of a line is half the integral of `x × dx` along it, forwards or backwards. -/
theorem moment_line {o v : P3} {a b : Surd} {uses : List Use} {fwd : Bool} {m : V3 Val} (ho : o.Fit) (hv : v.Fit)
    (ha : a.Fit) (hb : b.Fit) (e : Coedge.moment ⟨⟨.line o v, some (.t a, .t b), uses, none⟩, fwd⟩ = .ok m) :
    let X := line3 o.real v.real
    m.Eq ((V3.integral (fun t => (X t).cross (V3.deriv X t)) (if fwd then a.val else b.val)
      (if fwd then b.val else a.val)).smul (1 / 2)) := by
  intro X
  have half : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _
  have vhalf : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have pt : ∀ {t : Surd}, t.Fit → (o + V3.smul t v).Fit ∧ (o + V3.smul t v).real = o.real + v.real.smul t.val :=
    fun ht => ⟨fit_add3 ho (fit_smul ht hv), by rw [real_add, real_smul ht hv]⟩
  have K : ∀ {p q : P3}, p.Fit → q.Fit → (V3.of (V3.smul (Surd.ofRat (1 / 2)) (V3.cross p q)) : V3 Val).Eq
      ((p.real.cross q.real).smul (1 / 2)) := fun {p} {q} hp hq => by
    have F := fit_smul half (fit_cross hp hq)
    have R : (V3.smul (Surd.ofRat (1 / 2)) (V3.cross p q)).real = (p.real.cross q.real).smul (1 / 2) := by
      rw [real_smul half (fit_cross hp hq), real_cross hp hq, vhalf]
    rw [← R]; exact ⟨Surd.Eq.form ⟨F.1, rfl⟩, Surd.Eq.form ⟨F.2.1, rfl⟩, Surd.Eq.form ⟨F.2.2, rfl⟩⟩
  have const : ∀ (c lo hi : ℝ), ∫ t in lo..hi, c = (hi - lo) * c := fun c lo hi => by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  unfold Coedge.moment at e
  dsimp only [Curve.frame?, Coedge.ends, Coedge.sweep, Option.map, Option.getD, Curve.point] at e
  cases fwd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> cases (Except.ok.inj e)
  · have R := K (pt hb).1 (pt ha).1
    rw [(pt hb).2, (pt ha).2] at R
    convert R using 1
    simp only [V3.integral, X, deriv_line, line3, V3.cross, V3.smul, V3.add_x, V3.add_y, V3.add_z, V3.real]
    simp only [show ∀ (p q r s t : ℝ), (p + t * q) * r - (s + t * r) * q = p * r - s * q from fun _ _ _ _ _ => by ring,
      const]
    congr 1 <;> ring
  · have R := K (pt ha).1 (pt hb).1
    rw [(pt hb).2, (pt ha).2] at R
    convert R using 1
    simp only [V3.integral, X, deriv_line, line3, V3.cross, V3.smul, V3.add_x, V3.add_y, V3.add_z, V3.real]
    simp only [show ∀ (p q r s t : ℝ), (p + t * q) * r - (s + t * r) * q = p * r - s * q from fun _ _ _ _ _ => by ring,
      const]
    congr 1 <;> ring

/-- `plane3 o u w f g t` is the point `o + f t u + g t w` of a plane curve. -/
noncomputable def plane3 (o u w : V3 ℝ) (f g : ℝ → ℝ) (t : ℝ) : V3 ℝ :=
  ⟨o.x + f t * u.x + g t * w.x, o.y + f t * u.y + g t * w.y, o.z + f t * u.z + g t * w.z⟩

/-- The integral of one coordinate of `x × dx` along `o + f u + g w`: `o` crossed with the change of position, plus
`u × w` times the integral of `f g' - g f'`. -/
theorem plane_part {f g f' g' : ℝ → ℝ} {a b : ℝ} (df : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t) (cf : ContinuousOn f' (Set.uIcc a b))
    (cg : ContinuousOn g' (Set.uIcc a b)) (o1 o2 u1 u2 w1 w2 : ℝ) :
    ∫ t in a..b, ((o1 + f t * u1 + g t * w1) * (f' t * u2 + g' t * w2) -
      (o2 + f t * u2 + g t * w2) * (f' t * u1 + g' t * w1)) =
      (f b - f a) * (o1 * u2 - o2 * u1) + (g b - g a) * (o1 * w2 - o2 * w1) +
        (u1 * w2 - u2 * w1) * ∫ t in a..b, (f t * g' t - g t * f' t) := by
  have cF : ContinuousOn f (Set.uIcc a b) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have cG : ContinuousOn g (Set.uIcc a b) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable f' MeasureTheory.volume a b := cf.intervalIntegrable
  have i2 : IntervalIntegrable g' MeasureTheory.volume a b := cg.intervalIntegrable
  have i3 : IntervalIntegrable (fun t => f t * g' t - g t * f' t) MeasureTheory.volume a b :=
    ((cF.mul cg).sub (cG.mul cf)).intervalIntegrable
  have e : ∀ t, (o1 + f t * u1 + g t * w1) * (f' t * u2 + g' t * w2) -
      (o2 + f t * u2 + g t * w2) * (f' t * u1 + g' t * w1) =
      (o1 * u2 - o2 * u1) * f' t + (o1 * w2 - o2 * w1) * g' t + (u1 * w2 - u2 * w1) * (f t * g' t - g t * f' t) :=
    fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt df i1, intervalIntegral.integral_eq_sub_of_hasDerivAt dg i2]
  ring

/-- Half the integral of `x × dx` along `o + f u + g w`, in closed form. -/
theorem plane_moment {f g f' g' : ℝ → ℝ} {a b : ℝ} (df : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t) (cf : ContinuousOn f' (Set.uIcc a b))
    (cg : ContinuousOn g' (Set.uIcc a b)) (o u w : V3 ℝ) :
    (V3.integral (fun t => (plane3 o u w f g t).cross (plane3 ⟨0, 0, 0⟩ u w f' g' t)) a b).smul (1 / 2) =
      (o.cross (plane3 o u w f g b - plane3 o u w f g a)).smul (1 / 2) +
        (u.cross w).smul (1 / 2 * ∫ t in a..b, (f t * g' t - g t * f' t)) := by
  have P := fun o1 o2 u1 u2 w1 w2 => plane_part df dg cf cg o1 o2 u1 u2 w1 w2
  simp only [V3.integral, plane3, V3.cross, V3.smul, V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z, zero_add]
  simp only [P]
  congr 1 <;> ring

/-- `Val.log x` is the natural logarithm of `x`, for positive `x`. -/
theorem log_eq {x : Surd} {v : ℝ} (hx : x.Eq v) (v0 : 0 < v) : (Val.log x).Eq (Real.log v) := by
  have hi : x.inv.Eq v⁻¹ := ⟨(Surd.inv_spec hx.1).1, by rw [(Surd.inv_spec hx.1).2, hx.2]⟩
  have arg := (hx.add hi).div (eqNat 2)
  have one : 1 ≤ (v + v⁻¹) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
    have : v + v⁻¹ - 2 = (v - 1) ^ 2 / v := by field_simp; ring
    rw [show v + v⁻¹ - 1 * 2 = v + v⁻¹ - 2 by ring, this]; positivity
  have ac := acosh_eq arg one
  have ab : arcosh ((v + v⁻¹) / 2) = |Real.log v| := by
    rw [← cosh_log v0, ← cosh_abs, arcosh_cosh (abs_nonneg _)]
  unfold Val.log
  dsimp only
  split_ifs with k
  · have l : v < 1 := by rw [← hx.2]; exact (Surd.lt_spec hx.1 Swing.one_eq.1).1 k |>.trans_eq Swing.one_eq.2
    have := ac.neg
    rwa [ab, abs_of_neg (Real.log_neg v0 l), neg_neg] at this
  · have l : 1 ≤ v := by
      rw [← hx.2]; refine le_of_not_gt fun h => k ((Surd.lt_spec hx.1 Swing.one_eq.1).2 (h.trans_eq Swing.one_eq.2.symm))
    rwa [ab, abs_of_nonneg (Real.log_nonneg l)] at ac

theorem V3.integral_congr {F G : ℝ → V3 ℝ} {a b : ℝ} (h : ∀ t ∈ Set.uIcc a b, F t = G t) :
    V3.integral F a b = V3.integral G a b := by
  simp only [V3.integral]
  rw [intervalIntegral.integral_congr fun t ht => congrArg V3.x (h t ht),
    intervalIntegral.integral_congr fun t ht => congrArg V3.y (h t ht),
    intervalIntegral.integral_congr fun t ht => congrArg V3.z (h t ht)]

theorem deriv_plane {o u w : V3 ℝ} {f g : ℝ → ℝ} {f' g' : ℝ} {t : ℝ} (df : HasDerivAt f f' t) (dg : HasDerivAt g g' t) :
    V3.deriv (plane3 o u w f g) t = plane3 ⟨0, 0, 0⟩ u w (fun _ => f') (fun _ => g') t := by
  have d : ∀ a b c : ℝ, _root_.deriv (fun s => a + f s * b + g s * c) t = 0 + f' * b + g' * c := fun a b c =>
    ((df.mul_const b).const_add a |>.add (dg.mul_const c)).deriv.trans (by ring)
  simp only [V3.deriv, plane3, d]

/-- `Coedge.moment` on an arc of a parabola `o + t u + t² w` or of a hyperbola `o + t u + w / t` is half the integral of
`x × dx` along it, forwards or backwards. On a hyperbola, the arc lies on one side of `t = 0`. -/
theorem moment_bow {o u w : P3} {a b : Surd} {back : Bool} {uses : List Use} {fwd : Bool} {m : V3 Val}
    (ho : o.Fit) (hu : u.Fit) (hw : w.Fit) (ha : a.Fit) (hb : b.Fit) (side : back = true → 0 < a.val * b.val)
    (e : Coedge.moment ⟨⟨.bow o u w back, some (.t a, .t b), uses, none⟩, fwd⟩ = .ok m) :
    let X := plane3 o.real u.real w.real (fun t => t) (if back then fun t => t⁻¹ else fun t => t ^ 2)
    m.Eq ((V3.integral (fun t => (X t).cross (V3.deriv X t)) (if fwd then a.val else b.val)
      (if fwd then b.val else a.val)).smul (1 / 2)) := by
  intro X
  have half : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _
  have vhalf : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have ea : a.Eq a.val := ⟨ha, rfl⟩
  have eb : b.Eq b.val := ⟨hb, rfl⟩
  set g : ℝ → ℝ := if back then fun t => t⁻¹ else fun t => t ^ 2 with hg
  set g' : ℝ → ℝ := if back then fun t => -(t ^ 2)⁻¹ else fun t => 2 * t with hg'
  -- On a hyperbola, `t` is nonzero along the arc.
  have nz : ∀ t ∈ Set.uIcc a.val b.val, back = true → t ≠ 0 := fun t ht hb' k => by
    have := side hb'; rw [k] at ht
    rcases le_total a.val b.val with l | l
    · rw [Set.uIcc_of_le l] at ht; nlinarith [ht.1, ht.2]
    · rw [Set.uIcc_of_ge l] at ht; nlinarith [ht.1, ht.2]
  have dg : ∀ t ∈ Set.uIcc a.val b.val, HasDerivAt g (g' t) t := fun t ht => by
    cases back
    · simpa [hg, hg'] using hasDerivAt_pow 2 t
    · simpa [hg, hg'] using hasDerivAt_inv (nz t ht rfl)
  have cg : ContinuousOn g' (Set.uIcc a.val b.val) := by
    cases back
    · simp only [hg', Bool.false_eq_true, ite_false]; exact (continuous_const.mul continuous_id).continuousOn
    · simp only [hg', ite_true]
      exact ContinuousOn.neg (ContinuousOn.inv₀ (continuous_pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (nz t ht rfl))
  have df : ∀ t ∈ Set.uIcc a.val b.val, HasDerivAt (fun t : ℝ => t) 1 t := fun t _ => hasDerivAt_id' t
  have PM := fun (lo hi : ℝ) (h : Set.uIcc lo hi = Set.uIcc a.val b.val) =>
    plane_moment (a := lo) (b := hi) (h ▸ df) (h ▸ dg) (h ▸ continuousOn_const) (h ▸ cg) o.real u.real w.real
  -- The integral of `f g' - g f'`.
  have I : ∀ lo hi, Set.uIcc lo hi = Set.uIcc a.val b.val →
      1 / 2 * ∫ t in lo..hi, (t * g' t - g t * 1) =
        if back then -Real.log (hi / lo) else (hi ^ 3 - lo ^ 3) / 6 := fun lo hi h => by
    cases back
    · simp only [hg, hg', Bool.false_eq_true, ite_false]
      rw [intervalIntegral.integral_congr (g := fun t => t ^ 2) fun t _ => by ring, integral_pow]; ring
    · simp only [hg, hg', ite_true]
      rw [intervalIntegral.integral_congr (g := fun t => -2 * t⁻¹) fun t ht => by
        have := nz t (h ▸ ht) rfl; field_simp; ring]
      rw [intervalIntegral.integral_const_mul, integral_inv fun k => nz 0 (h ▸ k) rfl rfl]; ring
  have conv : ∀ lo hi, Set.uIcc lo hi = Set.uIcc a.val b.val →
      V3.integral (fun t => (X t).cross (V3.deriv X t)) lo hi =
        V3.integral (fun t => (X t).cross (plane3 ⟨0, 0, 0⟩ u.real w.real (fun _ => 1) g' t)) lo hi := fun lo hi h =>
    V3.integral_congr fun t ht => by
      rw [deriv_plane (df t (h ▸ ht)) (dg t (h ▸ ht))]; rfl
  have K : ∀ {p q : P3}, p.Fit → q.Fit → ∀ {S : Val} {σ : ℝ}, S.Eq σ →
      (V3.of (V3.smul (Surd.ofRat (1 / 2)) (V3.cross o (q - p))) + V3.smul S (V3.of (V3.cross u w)) : V3 Val).Eq
        ((o.real.cross (q.real - p.real)).smul (1 / 2) + (u.real.cross w.real).smul σ) := fun {p} {q} hp hq S σ hS => by
    have R := of_add_smul (fit_smul half (fit_cross ho (fit_sub3 hq hp))) (fit_cross hu hw) hS
    rwa [real_smul half (fit_cross ho (fit_sub3 hq hp)), real_cross ho (fit_sub3 hq hp), real_sub3, vhalf,
      real_cross hu hw] at R
  have gv : ∀ {t : Surd}, t.Fit → (if back = true then t.inv else t * t).Fit ∧
      (if back = true then t.inv else t * t).val = g t.val := fun {t} ht => by
    cases back
    · exact ⟨(Surd.mul_fit ht ht).1, by simp [hg, Surd.val_mul ht.real ht.real, sq]⟩
    · exact ⟨(Surd.inv_spec ht).1, by simp [hg, (Surd.inv_spec ht).2]⟩
  have pt : ∀ {t : Surd}, t.Fit → (o + V3.smul t u + V3.smul (if back = true then t.inv else t * t) w).Fit ∧
      (o + V3.smul t u + V3.smul (if back = true then t.inv else t * t) w).real = X t.val := fun {t} ht => by
    refine ⟨fit_add3 (fit_add3 ho (fit_smul ht hu)) (fit_smul (gv ht).1 hw), ?_⟩
    rw [real_add, real_add, real_smul ht hu, real_smul (gv ht).1 hw, (gv ht).2]; rfl
  have part : ∀ {lo hi : Surd} {lo' hi' : ℝ}, lo.Eq lo' → hi.Eq hi' → (back = true → 0 < lo' * hi') →
      (if back = true then Val.ofSurd (-1) * Val.log (hi / lo)
        else Val.ofSurd ((hi * hi * hi - lo * lo * lo) * Surd.ofRat (1 / 6))).Eq
        (if back then -Real.log (hi' / lo') else (hi' ^ 3 - lo' ^ 3) / 6) := fun {lo} {hi} {lo'} {hi'} el eh sd => by
    cases back
    · simp only [Bool.false_eq_true, ite_false]
      have := ((((eh.mul eh).mul eh).sub ((el.mul el).mul el)).mul (eqOf (1 / 6))).form
      convert this using 1; push_cast; ring
    · simp only [ite_true]
      have q0 : 0 < hi' / lo' := by
        have := sd rfl; rcases lt_or_gt_of_ne (show lo' ≠ 0 by rintro rfl; simp at this) with l | l
        · exact div_pos_of_neg_of_neg (by nlinarith) l
        · exact div_pos (by nlinarith) l
      have := Swing.one_eq.neg.form.mul (log_eq (eh.div el) q0)
      convert this using 1; ring
  unfold Coedge.moment at e
  dsimp only [Curve.frame?, Coedge.ends, Coedge.sweep, Option.map, Option.getD, Curve.point] at e
  cases fwd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> cases (Except.ok.inj e)
  · have R := K (pt hb).1 (pt ha).1 (part ea eb side).neg
    rw [(pt hb).2, (pt ha).2] at R
    rw [conv _ _ (Set.uIcc_comm _ _), PM _ _ (Set.uIcc_comm _ _)]
    convert R using 2
    rw [I _ _ (Set.uIcc_comm _ _)]
    cases back <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · ring
    · rw [show a.val / b.val = (b.val / a.val)⁻¹ by rw [inv_div], Real.log_inv]
  · have R := K (pt ha).1 (pt hb).1 (part ea eb side)
    rw [(pt hb).2, (pt ha).2] at R
    rw [conv _ _ rfl, PM _ _ rfl]
    convert R using 2
    rw [I _ _ rfl]

/-- `Coedge.moment` on an arc of a cubic `o + t² u + t (t² + k) w` is half the integral of `x × dx` along it, forwards
or backwards. -/
theorem moment_cube {o u w : P3} {a b k : Surd} {uses : List Use} {fwd : Bool} {m : V3 Val}
    (ho : o.Fit) (hu : u.Fit) (hw : w.Fit) (ha : a.Fit) (hb : b.Fit) (hk : k.Fit)
    (e : Coedge.moment ⟨⟨.cube o u w k, some (.t a, .t b), uses, none⟩, fwd⟩ = .ok m) :
    let X := plane3 o.real u.real w.real (fun t => t ^ 2) (fun t => t * (t ^ 2 + k.val))
    m.Eq ((V3.integral (fun t => (X t).cross (V3.deriv X t)) (if fwd then a.val else b.val)
      (if fwd then b.val else a.val)).smul (1 / 2)) := by
  intro X
  have half : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _
  have vhalf : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have df : ∀ t, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by simpa using hasDerivAt_pow 2 t
  have dg : ∀ t, HasDerivAt (fun t : ℝ => t * (t ^ 2 + k.val)) (3 * t ^ 2 + k.val) t := fun t => by
    have := (hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t)).add_const k.val)
    convert this using 1; simp; ring
  have PM := fun (lo hi : ℝ) => plane_moment (a := lo) (b := hi) (fun t _ => df t) (fun t _ => dg t)
    (Continuous.continuousOn (continuous_const.mul continuous_id))
    (Continuous.continuousOn ((continuous_const.mul (continuous_pow 2)).add continuous_const)) o.real u.real w.real
  have conv : ∀ lo hi, V3.integral (fun t => (X t).cross (V3.deriv X t)) lo hi =
      V3.integral (fun t => (X t).cross (plane3 ⟨0, 0, 0⟩ u.real w.real (fun t => 2 * t) (fun t => 3 * t ^ 2 + k.val) t))
        lo hi := fun lo hi => V3.integral_congr fun t _ => by rw [deriv_plane (df t) (dg t)]; rfl
  -- The polynomial the kernel integrates is `f g' - g f'`.
  have fr : Poly.FitRow ({ c := [0, 0, -k, 0, 1] } : Poly).c := fun x m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact Poly.fit_zero
    · exact Poly.fit_zero
    · exact (Surd.neg_fit hk).1
    · exact Poly.fit_zero
    · exact Poly.fit_one
  have ov : ∀ lo hi : Surd, lo.Fit → hi.Fit → (({ c := [0, 0, -k, 0, 1] } : Poly).over lo hi / 2).Eq
      (1 / 2 * ∫ t in lo.val..hi.val, (t ^ 2 * (3 * t ^ 2 + k.val) - t * (t ^ 2 + k.val) * (2 * t))) := fun lo hi hl hh => by
    obtain ⟨f1, f2⟩ := Poly.over_spec fr hl hh
    have := (show Surd.Eq _ _ from ⟨f1, f2⟩).div (eqNat 2)
    convert this using 1
    rw [mul_comm, ← div_eq_mul_one_div]; congr 2; funext t
    simp only [Poly.real, Poly.row_cons, Poly.row_nil, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Poly.val_zero, Surd.val_neg, Surd.val_ofRat, Rat.cast_one, Polynomial.eval_zero]
    rw [show (1 : Surd).val = 1 from Swing.one_eq.2]; ring
  have pt : ∀ {t : Surd}, t.Fit → (o + V3.smul (t * t) u + V3.smul (t * (t * t + k)) w).Fit ∧
      (o + V3.smul (t * t) u + V3.smul (t * (t * t + k)) w).real = X t.val := fun {t} ht => by
    have e1 := (show t.Eq t.val from ⟨ht, rfl⟩)
    have tt := e1.mul e1
    have g := e1.mul (tt.add (show k.Eq k.val from ⟨hk, rfl⟩))
    refine ⟨fit_add3 (fit_add3 ho (fit_smul tt.1 hu)) (fit_smul g.1 hw), ?_⟩
    rw [real_add, real_add, real_smul tt.1 hu, real_smul g.1 hw, tt.2, g.2]
    apply V3.ext' <;> simp only [X, plane3, V3.real, V3.add_x, V3.add_y, V3.add_z, V3.smul] <;> ring
  have K : ∀ {p q : P3}, p.Fit → q.Fit → ∀ {S : Surd} {σ : ℝ}, S.Eq σ →
      (V3.of (V3.smul (Surd.ofRat (1 / 2)) (V3.cross o (q - p)) + V3.smul S (V3.cross u w)) : V3 Val).Eq
        ((o.real.cross (q.real - p.real)).smul (1 / 2) + (u.real.cross w.real).smul σ) := fun {p} {q} hp hq S σ hS => by
    have F := fit_add3 (fit_smul half (fit_cross ho (fit_sub3 hq hp))) (fit_smul hS.1 (fit_cross hu hw))
    have R : (V3.smul (Surd.ofRat (1 / 2)) (V3.cross o (q - p)) + V3.smul S (V3.cross u w)).real =
        (o.real.cross (q.real - p.real)).smul (1 / 2) + (u.real.cross w.real).smul σ := by
      rw [real_add, real_smul half (fit_cross ho (fit_sub3 hq hp)), real_cross ho (fit_sub3 hq hp), real_sub3, vhalf,
        real_smul hS.1 (fit_cross hu hw), real_cross hu hw, hS.2]
    rw [← R]; exact ⟨Surd.Eq.form ⟨F.1, rfl⟩, Surd.Eq.form ⟨F.2.1, rfl⟩, Surd.Eq.form ⟨F.2.2, rfl⟩⟩
  unfold Coedge.moment at e
  dsimp only [Curve.frame?, Coedge.ends, Coedge.sweep, Option.map, Option.getD, Curve.point] at e
  cases fwd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> cases (Except.ok.inj e)
  · have R := K (pt hb).1 (pt ha).1 (ov a b ha hb).neg
    rw [(pt hb).2, (pt ha).2] at R
    rw [conv, PM]
    convert R using 3
    rw [intervalIntegral.integral_symm]; ring
  · have R := K (pt ha).1 (pt hb).1 (ov a b ha hb)
    rw [(pt hb).2, (pt ha).2] at R
    rw [conv, PM]
    exact R

/-- `Coedge.moment` on a whole circle or ellipse is half the integral of `x × dx` over one revolution, forwards or
backwards. -/
theorem moment_whole {g : Curve} {o u w : P3} {uses : List Use} {fwd : Bool} {m : V3 Val}
    (hg : (∃ a r2, g = .circle o a u w r2) ∨ g = .ellipse o u w) (hu : u.Fit) (hw : w.Fit)
    (e : Coedge.moment ⟨⟨g, none, uses, none⟩, fwd⟩ = .ok m) :
    let X := round3 o.real u.real w.real
    m.Eq ((V3.integral (fun t => (X t).cross (V3.deriv X t)) (if fwd then 0 else 2 * π) (if fwd then 2 * π else 0)).smul
      (1 / 2)) := by
  intro X
  have half : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _
  have vhalf : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have F := fit_smul half (fit_cross hu hw)
  have R : (V3.smul (Surd.ofRat (1 / 2)) (V3.cross u w)).real = (u.real.cross w.real).smul (1 / 2) := by
    rw [real_smul half (fit_cross hu hw), real_cross hu hw, vhalf]
  have tp : (2 * Val.pi).Eq (2 * π) := (show (2 : Val).Eq 2 from (eqNat 2).form).mul Val.pi_spec
  have T : ∀ {S : Val} {σ : ℝ}, S.Eq σ → (V3.smul S (V3.of (V3.smul (Surd.ofRat (1 / 2)) (V3.cross u w))) : V3 Val).Eq
      ((u.real.cross w.real).smul (1 / 2 * σ)) := fun {S} {σ} hS => by
    have Q := congrArg (fun r : V3 ℝ => (r.x, r.y, r.z)) R
    simp only [V3.real, Prod.mk.injEq] at Q
    refine ⟨?_, ?_, ?_⟩
    · convert hS.mul (Surd.Eq.form ⟨F.1, rfl⟩) using 1
      · rfl
      · rw [Q.1]; simp only [V3.smul, V3.real]; ring
    · convert hS.mul (Surd.Eq.form ⟨F.2.1, rfl⟩) using 1
      · rfl
      · rw [Q.2.1]; simp only [V3.smul, V3.real]; ring
    · convert hS.mul (Surd.Eq.form ⟨F.2.2, rfl⟩) using 1
      · rfl
      · rw [Q.2.2]; simp only [V3.smul, V3.real]; ring
  have comp := fun (o1 o2 u1 u2 w1 w2 a b : ℝ) => round_part o1 o2 u1 u2 w1 w2 a b
  rcases hg with ⟨a, r2, rfl⟩ | rfl <;>
  · unfold Coedge.moment at e
    dsimp only [Curve.frame?, Coedge.ends, Coedge.sweep, Option.map] at e
    cases fwd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> cases (Except.ok.inj e)
    · convert T tp.neg using 1
      apply V3.ext' <;>
        simp only [V3.integral, X, deriv_round, round3, V3.cross, V3.smul, comp, sin_two_pi, cos_two_pi, sin_zero,
          cos_zero] <;> ring
    · convert T tp using 1
      apply V3.ext' <;>
        simp only [V3.integral, X, deriv_round, round3, V3.cross, V3.smul, comp, sin_two_pi, cos_two_pi, sin_zero,
          cos_zero] <;> ring

theorem integral_trig (A B C p q : ℝ) :
    ∫ t in p..q, (A + B * cos t + C * sin t) = A * (q - p) + B * (sin q - sin p) + C * (cos p - cos q) := by
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume p q := fun f h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin, smul_eq_mul]
  ring

/-- The height along `a` above `o` of a point of a circle or an ellipse. -/
theorem round_height (a o m u w : V3 ℝ) (ℓ t : ℝ) :
    a.dot (round3 m u w t - o) / ℓ = a.dot (m - o) / ℓ + a.dot u / ℓ * cos t + a.dot w / ℓ * sin t := by
  simp only [V3.dot, round3, V3.sub_x, V3.sub_y, V3.sub_z]; ring

/-- `Face.heightTurn` on an arc of a circle or an ellipse is the integral of the height above `o` along `a`, divided by
the length `len` of `a`, with respect to the angle about `a`. That angle is the arc's own, negated if the arc turns
about `a` in the negative direction. -/
theorem heightTurn_round {g : Curve} {o a m u w : P3} {len x y x' y' : Surd} {ℓ : ℝ} {uses : List Use}
    {tips : Option (P3 × P3)} {fwd : Bool}
    (hg : (∃ b r2, g = .circle m b u w r2) ∨ g = .ellipse m u w) (ho : o.Fit) (ha : a.Fit) (hm : m.Fit) (hu : u.Fit)
    (hw : w.Fit) (hl : len.Eq ℓ) (hx : x.Fit) (hy : y.Fit) (hx' : x'.Fit) (hy' : y'.Fit)
    (ua : x.val ^ 2 + y.val ^ 2 = 1) (ub : x'.val ^ 2 + y'.val ^ 2 = 1) {α : ℝ} (cα : cos α = x.val)
    (sα : sin α = y.val) :
    let δ := (Coedge.angle (x, y) (x', y')).val
    let X := round3 m.real u.real w.real
    (Face.heightTurn o a len ⟨⟨g, some (.turn x y, .turn x' y'), uses, tips⟩, fwd⟩).Eq
      ((if a.real.dot (u.real.cross w.real) < 0 then -1 else 1) *
        ∫ t in (if fwd then α else α + δ)..(if fwd then α + δ else α), a.real.dot (X t - o.real) / ℓ) := by
  intro δ X
  obtain ⟨fa, -, -, cδ, sδ⟩ := angle_spec (a := (x, y)) (b := (x', y')) hx hy hx' hy' ua ub
  have hcos : cos (α + δ) = x'.val := by
    simp only [δ]; rw [cos_add, cα, sα, cδ, sδ]; linear_combination x'.val * ua
  have hsin : sin (α + δ) = y'.val := by
    simp only [δ]; rw [sin_add, cα, sα, cδ, sδ]; linear_combination y'.val * ua
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq =>
    ⟨fit_dot hp hq, real_dot hp hq⟩
  have Δ : (Coedge.angle (x, y) (x', y')).Eq δ := ⟨fa, rfl⟩
  have F := (D ha (fit_sub3 hm ho)).div hl
  rw [real_sub3] at F
  have Dd := ((D ha hu).mul ((show y'.Eq y'.val from ⟨hy', rfl⟩).sub ⟨hy, rfl⟩)).sub
    ((D ha hw).mul ((show x'.Eq x'.val from ⟨hx', rfl⟩).sub ⟨hx, rfl⟩)) |>.div hl
  have sg := (D ha (fit_cross hu hw)).neg_iff
  rw [real_cross hu hw] at sg
  have I : ∀ p q, ∫ t in p..q, a.real.dot (X t - o.real) / ℓ = a.real.dot (m.real - o.real) / ℓ * (q - p) +
      a.real.dot u.real / ℓ * (sin q - sin p) + a.real.dot w.real / ℓ * (cos p - cos q) := fun p q => by
    simp only [X, round_height, integral_trig]
  rcases hg with ⟨b, r2, rfl⟩ | rfl <;>
  · unfold Face.heightTurn
    dsimp only [Curve.frame?, Coedge.sweep]
    rw [I]
    by_cases h : (V3.dot a (V3.cross u w)).sign < 0
    · rw [if_pos h, if_pos (sg.1 h)]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false, hcos, hsin, cα, sα]
      · convert ((F.form.mul Δ.neg).add Dd.neg.form).neg using 1; ring
      · convert ((F.form.mul Δ).add Dd.form).neg using 1; ring
    · rw [if_neg h, if_neg (fun k => h (sg.2 k))]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false, hcos, hsin, cα, sα]
      · convert (F.form.mul Δ.neg).add Dd.neg.form using 1; ring
      · convert (F.form.mul Δ).add Dd.form using 1; ring

/-- `Face.turnAbout` on an arc of a circle or an ellipse is the angle it turns about `a`: the arc's own angle, negated
if the arc turns about `a` in the negative direction. -/
theorem turnAbout_round {g : Curve} {a m u w : P3} {x y x' y' : Surd} {uses : List Use} {tips : Option (P3 × P3)}
    {fwd : Bool} (hg : (∃ b r2, g = .circle m b u w r2) ∨ g = .ellipse m u w) (ha : a.Fit) (hu : u.Fit) (hw : w.Fit)
    (hx : x.Fit) (hy : y.Fit) (hx' : x'.Fit) (hy' : y'.Fit) (ua : x.val ^ 2 + y.val ^ 2 = 1)
    (ub : x'.val ^ 2 + y'.val ^ 2 = 1) {α : ℝ} :
    let δ := (Coedge.angle (x, y) (x', y')).val
    (Face.turnAbout a ⟨⟨g, some (.turn x y, .turn x' y'), uses, tips⟩, fwd⟩).Eq
      ((if a.real.dot (u.real.cross w.real) < 0 then -1 else 1) *
        ((if fwd then α + δ else α) - (if fwd then α else α + δ))) := by
  intro δ
  have Δ : (Coedge.angle (x, y) (x', y')).Eq δ := ⟨(angle_spec (a := (x, y)) (b := (x', y')) hx hy hx' hy' ua ub).1, rfl⟩
  have sg := (show (V3.dot a (V3.cross u w)).Eq _ from ⟨fit_dot ha (fit_cross hu hw), real_dot ha (fit_cross hu hw)⟩).neg_iff
  rw [real_cross hu hw] at sg
  rcases hg with ⟨b, r2, rfl⟩ | rfl <;>
  · unfold Face.turnAbout
    dsimp only [Curve.frame?, Coedge.sweep]
    by_cases h : (V3.dot a (V3.cross u w)).sign < 0
    · rw [if_pos h, if_pos (sg.1 h)]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · convert Δ.neg.neg using 1; ring
      · convert Δ.neg using 1; ring
    · rw [if_neg h, if_neg (fun k => h (sg.2 k))]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · convert Δ.neg using 1; ring
      · convert Δ using 1; ring

/-- `Face.turnAbout` on a whole circle or ellipse is `±2π`, according to the direction in which it turns about `a`. -/
theorem turnAbout_whole {g : Curve} {a m u w : P3} {uses : List Use} {tips : Option (P3 × P3)} {fwd : Bool}
    (hg : (∃ b r2, g = .circle m b u w r2) ∨ g = .ellipse m u w) (ha : a.Fit) (hu : u.Fit) (hw : w.Fit) :
    (Face.turnAbout a ⟨⟨g, none, uses, tips⟩, fwd⟩).Eq
      ((if a.real.dot (u.real.cross w.real) < 0 then -1 else 1) * ((if fwd then 2 * π else 0) - (if fwd then 0 else 2 * π))) := by
  have tp : (2 * Val.pi).Eq (2 * π) := (show (2 : Val).Eq 2 from (eqNat 2).form).mul Val.pi_spec
  have sg := (show (V3.dot a (V3.cross u w)).Eq _ from ⟨fit_dot ha (fit_cross hu hw), real_dot ha (fit_cross hu hw)⟩).neg_iff
  rw [real_cross hu hw] at sg
  rcases hg with ⟨b, r2, rfl⟩ | rfl <;>
  · unfold Face.turnAbout
    dsimp only [Curve.frame?, Coedge.sweep]
    by_cases h : (V3.dot a (V3.cross u w)).sign < 0
    · rw [if_pos h, if_pos (sg.1 h)]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · convert tp.neg.neg using 1; ring
      · convert tp.neg using 1; ring
    · rw [if_neg h, if_neg (fun k => h (sg.2 k))]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · convert tp.neg using 1; ring
      · convert tp using 1; ring

/-- `Face.heightTurn` on a whole circle or ellipse is the integral of the height above `o` along `a` over one revolution
about `a`, in either direction. -/
theorem heightTurn_whole {g : Curve} {o a m u w : P3} {len : Surd} {ℓ : ℝ} {uses : List Use}
    {tips : Option (P3 × P3)} {fwd : Bool}
    (hg : (∃ b r2, g = .circle m b u w r2) ∨ g = .ellipse m u w) (ho : o.Fit) (ha : a.Fit) (hm : m.Fit) (hu : u.Fit)
    (hw : w.Fit) (hl : len.Eq ℓ) :
    let X := round3 m.real u.real w.real
    (Face.heightTurn o a len ⟨⟨g, none, uses, tips⟩, fwd⟩).Eq
      ((if a.real.dot (u.real.cross w.real) < 0 then -1 else 1) *
        ∫ t in (if fwd then 0 else 2 * π)..(if fwd then 2 * π else 0), a.real.dot (X t - o.real) / ℓ) := by
  intro X
  have tp : (2 * Val.pi).Eq (2 * π) := (show (2 : Val).Eq 2 from (eqNat 2).form).mul Val.pi_spec
  have F := (show (V3.dot a (m - o)).Eq _ from ⟨fit_dot ha (fit_sub3 hm ho), real_dot ha (fit_sub3 hm ho)⟩).div hl
  rw [real_sub3] at F
  have sg := (show (V3.dot a (V3.cross u w)).Eq _ from ⟨fit_dot ha (fit_cross hu hw), real_dot ha (fit_cross hu hw)⟩).neg_iff
  rw [real_cross hu hw] at sg
  have I : ∀ p q, ∫ t in p..q, a.real.dot (X t - o.real) / ℓ = a.real.dot (m.real - o.real) / ℓ * (q - p) +
      a.real.dot u.real / ℓ * (sin q - sin p) + a.real.dot w.real / ℓ * (cos p - cos q) := fun p q => by
    simp only [X, round_height, integral_trig]
  rcases hg with ⟨b, r2, rfl⟩ | rfl <;>
  · unfold Face.heightTurn
    dsimp only [Curve.frame?, Coedge.sweep]
    rw [I]
    by_cases h : (V3.dot a (V3.cross u w)).sign < 0
    · rw [if_pos h, if_pos (sg.1 h)]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
      · convert (F.form.mul tp.neg).neg using 1; ring
      · convert (F.form.mul tp).neg using 1; ring
    · rw [if_neg h, if_neg (fun k => h (sg.2 k))]
      cases fwd <;> simp only [Bool.false_eq_true, ite_true, ite_false, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
      · convert F.form.mul tp.neg using 1; ring
      · convert F.form.mul tp using 1; ring

end LeanKernel
