import Proofs.Squared

/-!
# Parameters of points on lines, circles and ellipses

In this file we prove that `Curve.at?` finds the parameter of a point on a line, a circle or an ellipse, and only of a
point on the curve: the curve evaluated at the parameter it returns is the point. Conversely, every point of the curve
is found, provided the line's direction is nonzero, or the half axes of the circle or ellipse are not parallel.

## Main statements

* `LeanKernel.beq3_spec`: equality of points is decided exactly.
* `LeanKernel.turnAt_spec`: on a circle or an ellipse, `at?` returns the cosine and sine of a point on it, and of
  every such point.
* `LeanKernel.lineAt_spec`: on a line, `at?` returns the parameter of a point on it, and of every such point.

## Tags

curve parameter, point inversion, line, circle, ellipse
-/

namespace LeanKernel
open Surd

/-- Two well-formed points are equal under `==` exactly when they are equal as real vectors. -/
theorem beq3_spec {a b : P3} (ha : a.Fit) (hb : b.Fit) : (a == b) = true ↔ a.real = b.real := by
  obtain ⟨ax, ay, az⟩ := a; obtain ⟨bx, by_, bz⟩ := b
  obtain ⟨fx, fy, fz⟩ := ha; obtain ⟨gx, gy, gz⟩ := hb
  show (ax == bx && (ay == by_ && az == bz)) = true ↔ _
  simp only [Bool.and_eq_true, beq_spec fx gx, beq_spec fy gy,
    beq_spec fz gz, V3.real, V3.mk.injEq]

/-- On a circle or an ellipse, `at?` returns the cosine and sine of a point only if the point is on the curve. The half
axes need not be perpendicular; when they are not parallel, every point of the curve is found. -/
theorem turnAt_spec {c u w p : P3} (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (hp : p.Fit) (g : Curve)
    (hg : g = .ellipse c u w ∨ ∃ a r2, g = .circle c a u w r2) :
    (∀ x, g.at? p = some x → ∃ X Y : Surd, x = .turn X Y ∧ X.val ^ 2 + Y.val ^ 2 = 1 ∧
      p.real = c.real + u.real.smul X.val + w.real.smul Y.val) ∧
    (u.real.cross w.real ≠ ⟨0, 0, 0⟩ → ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → p.real = c.real + u.real.smul X + w.real.smul Y →
      ∃ x y : Surd, g.at? p = some (.turn x y) ∧ x.val = X ∧ y.val = Y) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  set q := p - c
  set A := (w.dot w * u.dot q - u.dot w * w.dot q) / (u.dot u * w.dot w - u.dot w * u.dot w)
  set B := (u.dot u * w.dot q - u.dot w * u.dot q) / (u.dot u * w.dot w - u.dot w * u.dot w)
  have e : g.at? p = if (g.point (.turn A B) == p && A * A + B * B == 1) then some (.turn A B) else none := by
    rcases hg with rfl | ⟨a, r2, rfl⟩ <;> rfl
  have pt : ∀ x y, g.point (.turn x y) = c + u.smul x + w.smul y := by
    rcases hg with rfl | ⟨a, r2, rfl⟩ <;> intros <;> rfl
  have fq : q.Fit := fit_sub3 hp hc
  have fuu := fit_dot hu hu; have fww := fit_dot hw hw; have fuw := fit_dot hu hw
  have fuq := fit_dot hu fq; have fwq := fit_dot hw fq
  have fdet := (sub_fit (mf fuu fww) (mf fuw fuw)).1
  have dA := div_spec (sub_fit (mf fww fuq) (mf fuw fwq)).1 fdet
  have dB := div_spec (sub_fit (mf fuu fwq) (mf fuw fuq)).1 fdet
  have eA : A.val = (w.real.dot w.real * u.real.dot q.real - u.real.dot w.real * w.real.dot q.real) /
      (u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real) := by
    rw [dA.2, val_sub, val_sub, mv fww fuq, mv fuw fwq, mv fuu fww, mv fuw fuw, real_dot hu hu, real_dot hw hw, real_dot hu hw,
      real_dot hu fq, real_dot hw fq]
  have eB : B.val = (u.real.dot u.real * w.real.dot q.real - u.real.dot w.real * u.real.dot q.real) /
      (u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real) := by
    rw [dB.2, val_sub, val_sub, mv fuu fwq, mv fuw fuq, mv fuu fww, mv fuw fuw, real_dot hu hu, real_dot hw hw, real_dot hu hw,
      real_dot hu fq, real_dot hw fq]
  have fpt : (c + u.smul A + w.smul B).Fit := fit_add3 (fit_add3 hc (fit_smul dA.1 hu)) (fit_smul dB.1 hw)
  have ept : (c + u.smul A + w.smul B).real = c.real + u.real.smul A.val + w.real.smul B.val := by
    rw [real_add, real_add, real_smul dA.1 hu, real_smul dB.1 hw]
  have fs := (add_fit (mf dA.1 dA.1) (mf dB.1 dB.1)).1
  have one : (A * A + B * B == 1) = true ↔ A.val ^ 2 + B.val ^ 2 = 1 := by
    show (A * A + B * B == Surd.ofRat 1) = true ↔ _
    rw [beq_spec fs (Surd.fit_ofRat 1), val_add, mv dA.1 dA.1, mv dB.1 dB.1, Surd.val_ofRat, Rat.cast_one, pow_two, pow_two]
  rw [e, pt]
  refine ⟨fun x h => ?_, fun ind X Y o hX => ?_⟩
  · split_ifs at h with k
    cases h
    simp only [Bool.and_eq_true] at k
    exact ⟨A, B, rfl, one.1 k.2, by rw [← ept]; exact ((beq3_spec fpt hp).1 k.1).symm⟩
  · have qr : q.real = u.real.smul X + w.real.smul Y := by
      rw [real_sub3, hX]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
    have det0 : u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real ≠ 0 := by
      intro z; apply ind
      have : (u.real.cross w.real).dot (u.real.cross w.real) = 0 := by
        rw [← z]; simp only [V3.dot, V3.cross]; ring
      obtain ⟨a, b, c⟩ := dot_self.1 this
      apply V3.ext' <;> assumption
    have dq : ∀ v : V3 ℝ, v.dot (u.real.smul X + w.real.smul Y) = v.dot u.real * X + v.dot w.real * Y := fun v => by
      simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring
    have sym : w.real.dot u.real = u.real.dot w.real := by simp only [V3.dot]; ring
    have vA : A.val = X := by
      rw [eA, qr, dq, dq, sym, div_eq_iff det0]; ring
    have vB : B.val = Y := by
      rw [eB, qr, dq, dq, sym, div_eq_iff det0]; ring
    refine ⟨A, B, ?_, vA, vB⟩
    rw [if_pos]
    simp only [Bool.and_eq_true]
    exact ⟨(beq3_spec fpt hp).2 (by rw [ept, vA, vB, hX]), one.2 (by rw [vA, vB, o])⟩

/-- On a line, `at?` returns the parameter of a point only if the point is on the line. When the direction is nonzero,
every point of the line is found. -/
theorem lineAt_spec {o v p : P3} (ho : o.Fit) (hv : v.Fit) (hp : p.Fit) :
    (∀ x, (Curve.line o v).at? p = some x → ∃ t : Surd, x = .t t ∧ p.real = o.real + v.real.smul t.val) ∧
    (v.real ≠ ⟨0, 0, 0⟩ → ∀ T : ℝ, p.real = o.real + v.real.smul T →
      ∃ t : Surd, (Curve.line o v).at? p = some (.t t) ∧ t.val = T) := by
  set t := v.dot (p - o) / v.dot v
  have e : (Curve.line o v).at? p = if (o + v.smul t == p) then some (.t t) else none := by
    simp only [Curve.at?, Option.filter, Bool.and_true, Bool.not_false, Bool.true_or]; rfl
  have fq := fit_sub3 hp ho
  have dt := div_spec (fit_dot hv fq) (fit_dot hv hv)
  have fpt : (o + v.smul t).Fit := fit_add3 ho (fit_smul dt.1 hv)
  have ept : (o + v.smul t).real = o.real + v.real.smul t.val := by rw [real_add, real_smul dt.1 hv]
  rw [e]
  refine ⟨fun x h => ?_, fun nz T hT => ?_⟩
  · split_ifs at h with k
    cases h
    exact ⟨t, rfl, by rw [← ept]; exact ((beq3_spec fpt hp).1 k).symm⟩
  · have vv : v.real.dot v.real ≠ 0 := fun z => nz (by obtain ⟨a, b, c⟩ := dot_self.1 z; apply V3.ext' <;> assumption)
    have vt : t.val = T := by
      rw [dt.2, real_dot hv fq, real_dot hv hv, real_sub3, hT, div_eq_iff vv]
      simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
    exact ⟨t, by rw [if_pos ((beq3_spec fpt hp).2 (by rw [ept, vt, hT]))], vt⟩

end LeanKernel
