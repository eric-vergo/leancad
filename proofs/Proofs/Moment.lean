/-
`Coedge.moment` on an arc of a circle or an ellipse: half the integral of `x × dx` along it, the arc gone round by
`c + cos θ u + sin θ w` from one end to the other.
-/
import Proofs.Angle
import Proofs.Placed
import Proofs.Hull

namespace LeanKernel
open Real

/-- The slope of a path of vectors, one coordinate at a time. -/
noncomputable def V3.deriv (f : ℝ → V3 ℝ) (t : ℝ) : V3 ℝ :=
  ⟨_root_.deriv (fun s => (f s).x) t, _root_.deriv (fun s => (f s).y) t, _root_.deriv (fun s => (f s).z) t⟩

/-- Its integral, one coordinate at a time. -/
noncomputable def V3.integral (f : ℝ → V3 ℝ) (a b : ℝ) : V3 ℝ :=
  ⟨∫ t in a..b, (f t).x, ∫ t in a..b, (f t).y, ∫ t in a..b, (f t).z⟩

/-- A vector of closed forms is worth a vector of reals. -/
def V3.Eq (v : V3 Val) (r : V3 ℝ) : Prop := v.x.Eq r.x ∧ v.y.Eq r.y ∧ v.z.Eq r.z

/-- Round a circle or an ellipse by the angle. -/
noncomputable def round3 (o u w : V3 ℝ) (t : ℝ) : V3 ℝ :=
  ⟨o.x + cos t * u.x + sin t * w.x, o.y + cos t * u.y + sin t * w.y, o.z + cos t * u.z + sin t * w.z⟩

theorem deriv_round (o u w : V3 ℝ) (t : ℝ) :
    V3.deriv (round3 o u w) t = ⟨-sin t * u.x + cos t * w.x, -sin t * u.y + cos t * w.y, -sin t * u.z + cos t * w.z⟩ := by
  have d : ∀ a b c : ℝ, _root_.deriv (fun s => a + cos s * b + sin s * c) t = -sin t * b + cos t * c := fun a b c =>
    (((hasDerivAt_cos t).mul_const b).const_add a |>.add ((hasDerivAt_sin t).mul_const c)).deriv.trans (by ring)
  simp only [V3.deriv, round3, d]

/-- One coordinate of `x × dx` round it, integrated. -/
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

/-- Two vectors of exact numbers, the second times a closed form. -/
theorem of_add_smul {X Y : P3} (hX : X.Fit) (hY : Y.Fit) {S : Val} {σ : ℝ} (hS : S.Eq σ) :
    (V3.of X + V3.smul S (V3.of Y) : V3 Val).Eq (X.real + Y.real.smul σ) :=
  ⟨(Surd.Eq.form ⟨hX.1, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.1, rfl⟩)),
   (Surd.Eq.form ⟨hX.2.1, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.2.1, rfl⟩)),
   (Surd.Eq.form ⟨hX.2.2, rfl⟩).add (hS.mul (Surd.Eq.form ⟨hY.2.2, rfl⟩))⟩

/-- **`Coedge.moment` on an arc of a circle or an ellipse is half the integral of `x × dx` along it,** gone round from
the end at the angle `α` by the angle the kernel gives, forwards or back as the face goes. -/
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

/-- Along a line from `o + a v`. -/
noncomputable def line3 (o v : V3 ℝ) (t : ℝ) : V3 ℝ := ⟨o.x + t * v.x, o.y + t * v.y, o.z + t * v.z⟩

theorem deriv_line (o v : V3 ℝ) (t : ℝ) : V3.deriv (line3 o v) t = v := by
  have d : ∀ a b : ℝ, _root_.deriv (fun s => a + s * b) t = b := fun a b =>
    (((hasDerivAt_id' t).mul_const b).const_add a).deriv.trans (by ring)
  simp only [V3.deriv, line3, d]

/-- **`Coedge.moment` on a piece of a line is half the integral of `x × dx` along it**, forwards or back. -/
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

end LeanKernel
