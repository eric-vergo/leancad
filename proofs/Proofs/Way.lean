/-
**`Curve.way` is how fast `Curve.point` goes**: on a line, a parabola, a hyperbola, a cubic, a circle and an ellipse, the way the
kernel gives at a place is the derivative there of the point, as a function of the place.
-/
import Proofs.At

namespace LeanKernel
open Surd

/-- `v` is the derivative of `f` at `τ`, part by part. -/
def V3.Deriv (f : ℝ → V3 ℝ) (v : V3 ℝ) (τ : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).x) v.x τ ∧ HasDerivAt (fun s => (f s).y) v.y τ ∧ HasDerivAt (fun s => (f s).z) v.z τ

/-- Of a cubic in `s`. -/
theorem poly3 (a b c d s : ℝ) : HasDerivAt (fun s => a + b * s + c * s ^ 2 + d * s ^ 3) (b + 2 * c * s + 3 * d * s ^ 2) s := by
  have := ((((hasDerivAt_id s).const_mul b).const_add a).add ((hasDerivAt_pow 2 s).const_mul c)).add
    ((hasDerivAt_pow 3 s).const_mul d)
  convert this using 1
  · funext x; simp only [Pi.add_apply, id]
  · norm_num; ring

/-- The cubic `p + s u + s² w + s³ v`, of which the line, the parabola and the kernel's cubic are. -/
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

/-- Round a circle or an ellipse, by the angle whose cosine and sine the place is. -/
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

end LeanKernel
