import Proofs.At

/-!
# Tangents and curvature vectors of curves

This file proves that `Curve.way` is the derivative of `Curve.point`. On a line, a parabola, a hyperbola, the kernel's
cubic, a circle and an ellipse, the tangent the kernel gives at a parameter is the derivative of the point with respect
to that parameter. It also proves that `Curve.bend` is the derivative of the tangent divided by the squared length of
the tangent.

## Main definitions

* `LeanKernel.V3.Deriv f v τ`: `v` is the derivative of `f` at `τ`, componentwise.

## Main statements

* `LeanKernel.way_line`, `LeanKernel.way_parabola`, `LeanKernel.way_cube`, `LeanKernel.way_hyperbola`,
  `LeanKernel.way_ellipse`: the tangent is the derivative of the point.
* `LeanKernel.bend_parabola`, `LeanKernel.bend_hyperbola`, `LeanKernel.bend_cube`, `LeanKernel.bend_ellipse`: the
  curvature vector is the derivative of the tangent over the tangent's squared length.

## Tags

curve, tangent, derivative, curvature, parametrization
-/

namespace LeanKernel
open Surd

/-- `V3.Deriv f v τ` holds when `v` is the derivative of `f` at `τ`, componentwise. -/
def V3.Deriv (f : ℝ → V3 ℝ) (v : V3 ℝ) (τ : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).x) v.x τ ∧ HasDerivAt (fun s => (f s).y) v.y τ ∧ HasDerivAt (fun s => (f s).z) v.z τ

/-- The derivative of a cubic polynomial in `s`. -/
theorem poly3 (a b c d s : ℝ) : HasDerivAt (fun s => a + b * s + c * s ^ 2 + d * s ^ 3) (b + 2 * c * s + 3 * d * s ^ 2) s := by
  have := ((((hasDerivAt_id s).const_mul b).const_add a).add ((hasDerivAt_pow 2 s).const_mul c)).add
    ((hasDerivAt_pow 3 s).const_mul d)
  convert this using 1
  · funext x; simp only [Pi.add_apply, id]
  · norm_num; ring

/-- The derivative of the cubic `p + s u + s² w + s³ v`, which covers the line, the parabola and the kernel's cubic. -/
theorem cubic_deriv (p u w v : V3 ℝ) (s : ℝ) :
    V3.Deriv (fun s => p + u.smul s + w.smul (s ^ 2) + v.smul (s ^ 3)) (u + w.smul (2 * s) + v.smul (3 * s ^ 2)) s := by
  refine ⟨?_, ?_, ?_⟩ <;> [convert poly3 p.x u.x w.x v.x s using 1; convert poly3 p.y u.y w.y v.y s using 1;
    convert poly3 p.z u.z w.z v.z s using 1] <;>
    first | (funext s; simp only [V3.smul, add_x, add_y, add_z]; ring) | (simp only [V3.smul, add_x, add_y, add_z]; ring)

theorem V3.Deriv.congr {f g : ℝ → V3 ℝ} {v w : V3 ℝ} {τ : ℝ} (h : V3.Deriv f v τ) (fg : ∀ s, f s = g s) (vw : v = w) :
    V3.Deriv g w τ := by
  obtain ⟨a, b, c⟩ := h
  have e : g = f := funext fun s => (fg s).symm
  subst e vw; exact ⟨a, b, c⟩

section
variable {c p u v w : P3} {t : Surd}
open Curve

theorem way_line (hv : v.Fit) (ht : t.Fit) :
    ((line p v).point (.t t)).real = p.real + v.real.smul t.val ∧
    V3.Deriv (fun s => p.real + v.real.smul s) ((line p v).way (.t t)).real t.val := by
  refine ⟨by show (p + v.smul t).real = _; rw [real_add, real_smul ht hv], ?_⟩
  refine (cubic_deriv p.real v.real ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ t.val).congr (fun s => ?_) ?_ <;>
    apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z, way] <;> ring

theorem way_parabola (hu : u.Fit) (hw : w.Fit) (ht : t.Fit) :
    ((bow c u w false).point (.t t)).real = c.real + u.real.smul t.val + w.real.smul (t.val ^ 2) ∧
    V3.Deriv (fun s => c.real + u.real.smul s + w.real.smul (s ^ 2)) ((bow c u w false).way (.t t)).real t.val := by
  have mf := (mul_fit ht ht).1
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have f2 := (mul_fit two ht).1
  refine ⟨?_, ?_⟩
  · show (c + u.smul t + w.smul (t * t)).real = _
    rw [real_add, real_add, real_smul ht hu, real_smul mf hw, val_mul ht.real ht.real, pow_two]
  · refine (cubic_deriv c.real u.real w.real ⟨0, 0, 0⟩ t.val).congr (fun s => ?_) ?_
    · apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
    · show _ = (u + w.smul (2 * t)).real
      rw [real_add, real_smul f2 hw, val_mul two.real ht.real, v2]
      apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring

theorem way_cube {b : Surd} (hv : v.Fit) (hw : w.Fit) (hb : b.Fit) (ht : t.Fit) :
    ((cube c v w b).point (.t t)).real = c.real + v.real.smul (t.val ^ 2) + w.real.smul (t.val ^ 3 + b.val * t.val) ∧
    V3.Deriv (fun s => c.real + v.real.smul (s ^ 2) + w.real.smul (s ^ 3 + b.val * s)) ((cube c v w b).way (.t t)).real t.val := by
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have three : (3 : Surd).Fit := Surd.fit_ofRat 3
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v3 : (3 : Surd).val = 3 := by rw [show (3 : Surd) = Surd.ofRat 3 from rfl, Surd.val_ofRat]; norm_num
  refine ⟨?_, ?_⟩
  · show (c + v.smul (t * t) + w.smul (t * (t * t + b))).real = _
    rw [real_add, real_add, real_smul (mf ht ht) hv, real_smul (mf ht (add_fit (mf ht ht) hb).1) hw, mv ht ht,
      mv ht (add_fit (mf ht ht) hb).1, val_add, mv ht ht]
    apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
  · refine (cubic_deriv c.real (w.real.smul b.val) v.real w.real t.val).congr (fun s => ?_) ?_
    · apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
    · show _ = (v.smul (2 * t) + w.smul (3 * t * t + b)).real
      rw [real_add, real_smul (mf two ht) hv, real_smul (add_fit (mf (mf three ht) ht) hb).1 hw, mv two ht, val_add,
        mv (mf three ht) ht, mv three ht, v2, v3]
      apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring

theorem way_hyperbola (hu : u.Fit) (hw : w.Fit) (ht : t.Fit) (t0 : t.val ≠ 0) :
    ((bow c u w true).point (.t t)).real = c.real + u.real.smul t.val + w.real.smul t.val⁻¹ ∧
    V3.Deriv (fun s => c.real + u.real.smul s + w.real.smul s⁻¹) ((bow c u w true).way (.t t)).real t.val := by
  have it := inv_spec ht
  have mf := (mul_fit ht ht).1
  have i2 := inv_spec mf
  refine ⟨?_, ?_⟩
  · show (c + u.smul t + w.smul t.inv).real = _
    rw [real_add, real_add, real_smul ht hu, real_smul it.1 hw, it.2]
  · have ew : ((bow c u w true).way (.t t)).real = u.real + w.real.smul (-(t.val ^ 2)⁻¹) := by
      show (u + w.smul (-(t * t).inv)).real = _
      rw [real_add, real_smul (neg_fit i2.1).1 hw, val_neg, i2.2, val_mul ht.real ht.real, pow_two]
    rw [ew]
    have k := hasDerivAt_inv t0
    refine ⟨?_, ?_, ?_⟩ <;> simp only [V3.smul, add_x, add_y, add_z]
    · exact (((hasDerivAt_id t.val).mul_const u.real.x).const_add c.real.x).add (k.mul_const w.real.x) |>.congr_deriv (by simp)
    · exact (((hasDerivAt_id t.val).mul_const u.real.y).const_add c.real.y).add (k.mul_const w.real.y) |>.congr_deriv (by simp)
    · exact (((hasDerivAt_id t.val).mul_const u.real.z).const_add c.real.z).add (k.mul_const w.real.z) |>.congr_deriv (by simp)

/-- On a circle or an ellipse, parametrized by the angle whose cosine and sine the parameter gives, the tangent is the
derivative of the point. -/
theorem way_ellipse (hu : u.Fit) (hw : w.Fit) {x y : Surd} (hx : x.Fit) (hy : y.Fit) (g : Curve)
    (hg : g = .ellipse c u w ∨ ∃ a r2, g = .circle c a u w r2) {θ : ℝ} (cx : x.val = Real.cos θ) (sy : y.val = Real.sin θ) :
    (g.point (.turn x y)).real = c.real + u.real.smul (Real.cos θ) + w.real.smul (Real.sin θ) ∧
    V3.Deriv (fun φ => c.real + u.real.smul (Real.cos φ) + w.real.smul (Real.sin φ)) (g.way (.turn x y)).real θ := by
  have pt : g.point (.turn x y) = c + u.smul x + w.smul y := by rcases hg with rfl | ⟨a, r2, rfl⟩ <;> rfl
  have wy : g.way (.turn x y) = w.smul x - u.smul y := by rcases hg with rfl | ⟨a, r2, rfl⟩ <;> rfl
  refine ⟨by rw [pt, real_add, real_add, real_smul hx hu, real_smul hy hw, cx, sy], ?_⟩
  rw [wy, real_sub3, real_smul hx hw, real_smul hy hu, cx, sy]
  have kc := Real.hasDerivAt_cos θ
  have ks := Real.hasDerivAt_sin θ
  refine ⟨?_, ?_, ?_⟩ <;> simp only [V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]
  · exact ((kc.mul_const u.real.x).const_add c.real.x).add (ks.mul_const w.real.x) |>.congr_deriv (by ring)
  · exact ((kc.mul_const u.real.y).const_add c.real.y).add (ks.mul_const w.real.y) |>.congr_deriv (by ring)
  · exact ((kc.mul_const u.real.z).const_add c.real.z).add (ks.mul_const w.real.z) |>.congr_deriv (by ring)
end

/-! `Curve.bend` is the derivative of the tangent divided by the squared length of the tangent. Its component
perpendicular to the tangent is the rate at which the tangent direction rotates per unit arc length. -/

section
variable {c u v w : P3} {t : Surd}
open Curve

theorem bend_parabola (hu : u.Fit) (hw : w.Fit) (ht : t.Fit) :
    ∃ B : P3, (bow c u w false).bend (.t t) = some B ∧
      V3.Deriv (fun s => u.real + w.real.smul (2 * s)) (w.real.smul 2) t.val ∧
      B.real = (w.real.smul 2).smul (1 / ((bow c u w false).way (.t t)).real.dot ((bow c u w false).way (.t t)).real) := by
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have fv : ((bow c u w false).way (.t t)).Fit := fit_add3 hu (fit_smul (mul_fit two ht).1 hw)
  have q := div_spec two (fit_dot fv fv)
  refine ⟨_, rfl, ?_, ?_⟩
  · exact (cubic_deriv u.real (w.real.smul 2) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ t.val).congr
      (fun s => by apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring)
      (by apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring)
  · show (w.smul (2 / ((bow c u w false).way (.t t)).dot ((bow c u w false).way (.t t)))).real = _
    rw [real_smul q.1 hw, q.2, v2, real_dot fv fv]
    apply V3.ext' <;> simp only [V3.smul] <;> ring

theorem bend_hyperbola (hu : u.Fit) (hw : w.Fit) (ht : t.Fit) (t0 : t.val ≠ 0) :
    ∃ B : P3, (bow c u w true).bend (.t t) = some B ∧
      V3.Deriv (fun s => u.real + w.real.smul (-(s ^ 2)⁻¹)) (w.real.smul (2 / t.val ^ 3)) t.val ∧
      B.real = (w.real.smul (2 / t.val ^ 3)).smul (1 / ((bow c u w true).way (.t t)).real.dot ((bow c u w true).way (.t t)).real) := by
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have i2 := inv_spec (mf ht ht)
  have i3 := inv_spec (mf (mf ht ht) ht)
  have fv : ((bow c u w true).way (.t t)).Fit := fit_add3 hu (fit_smul (neg_fit i2.1).1 hw)
  have q := div_spec (mf two i3.1) (fit_dot fv fv)
  refine ⟨_, rfl, ?_, ?_⟩
  · have k : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 / t.val ^ 3) t.val := by
      have := ((hasDerivAt_pow 2 t.val).inv (pow_ne_zero 2 t0)).neg
      convert this using 1
      norm_num; field_simp
    refine ⟨?_, ?_, ?_⟩ <;> simp only [V3.smul, add_x, add_y, add_z]
    · exact ((k.mul_const w.real.x).const_add u.real.x).congr_deriv (by ring)
    · exact ((k.mul_const w.real.y).const_add u.real.y).congr_deriv (by ring)
    · exact ((k.mul_const w.real.z).const_add u.real.z).congr_deriv (by ring)
  · show (w.smul (2 * (t * t * t).inv / ((bow c u w true).way (.t t)).dot ((bow c u w true).way (.t t)))).real = _
    rw [real_smul q.1 hw, q.2, mv two i3.1, i3.2, mv (mf ht ht) ht, mv ht ht, v2, real_dot fv fv]
    apply V3.ext' <;> simp only [V3.smul] <;> ring

theorem bend_cube {b : Surd} (hv : v.Fit) (hw : w.Fit) (hb : b.Fit) (ht : t.Fit) :
    ∃ B : P3, (cube c v w b).bend (.t t) = some B ∧
      V3.Deriv (fun s => v.real.smul (2 * s) + w.real.smul (3 * s ^ 2 + b.val)) (v.real.smul 2 + w.real.smul (6 * t.val)) t.val ∧
      B.real = (v.real.smul 2 + w.real.smul (6 * t.val)).smul
        (1 / ((cube c v w b).way (.t t)).real.dot ((cube c v w b).way (.t t)).real) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have three : (3 : Surd).Fit := Surd.fit_ofRat 3
  have six : (6 : Surd).Fit := Surd.fit_ofRat 6
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v6 : (6 : Surd).val = 6 := by rw [show (6 : Surd) = Surd.ofRat 6 from rfl, Surd.val_ofRat]; norm_num
  have fv : ((cube c v w b).way (.t t)).Fit :=
    fit_add3 (fit_smul (mf two ht) hv) (fit_smul (add_fit (mf (mf three ht) ht) hb).1 hw)
  have fe : (v.smul 2 + w.smul (6 * t)).Fit := fit_add3 (fit_smul two hv) (fit_smul (mf six ht) hw)
  have iv := inv_spec (fit_dot fv fv)
  refine ⟨_, rfl, ?_, ?_⟩
  · exact (cubic_deriv (w.real.smul b.val) (v.real.smul 2) (w.real.smul 3) ⟨0, 0, 0⟩ t.val).congr
      (fun s => by apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring)
      (by apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring)
  · show ((v.smul 2 + w.smul (6 * t)).smul (((cube c v w b).way (.t t)).dot ((cube c v w b).way (.t t))).inv).real = _
    rw [real_smul iv.1 fe, iv.2, real_add, real_smul two hv, real_smul (mf six ht) hw, mv six ht, v2, v6, real_dot fv fv,
      one_div]

theorem bend_ellipse (hu : u.Fit) (hw : w.Fit) {x y : Surd} (hx : x.Fit) (hy : y.Fit) (g : Curve)
    (hg : g = .ellipse c u w ∨ ∃ a r2, g = .circle c a u w r2) {θ : ℝ} (cx : x.val = Real.cos θ) (sy : y.val = Real.sin θ) :
    ∃ B : P3, g.bend (.turn x y) = some B ∧
      V3.Deriv (fun φ => w.real.smul (Real.cos φ) - u.real.smul (Real.sin φ))
        (u.real.smul (-Real.cos θ) - w.real.smul (Real.sin θ)) θ ∧
      B.real = (u.real.smul (-Real.cos θ) - w.real.smul (Real.sin θ)).smul
        (1 / (g.way (.turn x y)).real.dot (g.way (.turn x y)).real) := by
  have wy : g.way (.turn x y) = w.smul x - u.smul y := by rcases hg with rfl | ⟨a, r2, rfl⟩ <;> rfl
  have fv : (w.smul x - u.smul y).Fit := fit_sub3 (fit_smul hx hw) (fit_smul hy hu)
  have iv := inv_spec (fit_dot fv fv)
  have fe : (u.smul x + w.smul y).Fit := fit_add3 (fit_smul hx hu) (fit_smul hy hw)
  refine ⟨(u.smul x + w.smul y).smul (-((w.smul x - u.smul y).dot (w.smul x - u.smul y)).inv), ?_, ?_, ?_⟩
  · rcases hg with rfl | ⟨a, r2, rfl⟩ <;> rfl
  · have kc := Real.hasDerivAt_cos θ
    have ks := Real.hasDerivAt_sin θ
    refine ⟨?_, ?_, ?_⟩ <;> simp only [V3.smul, sub_x, sub_y, sub_z]
    · exact ((kc.mul_const w.real.x).sub (ks.mul_const u.real.x)).congr_deriv (by ring)
    · exact ((kc.mul_const w.real.y).sub (ks.mul_const u.real.y)).congr_deriv (by ring)
    · exact ((kc.mul_const w.real.z).sub (ks.mul_const u.real.z)).congr_deriv (by ring)
  · rw [real_smul (neg_fit iv.1).1 fe, val_neg, iv.2, real_add, real_smul hx hu, real_smul hy hw, wy, real_dot fv fv, cx, sy]
    apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
end

end LeanKernel
