import LeanKernel.Slide
import Proofs.Touching

/-!
# The surfaces of a polyhedron revolved a full revolution

This file proves that the surfaces bounding a convex polyhedron revolved about an axis are the intended ones. For the
line through `c` along `a`, take a point at height `h` along the axis, measured in multiples of `a`, and at squared
distance `ρ²` from the axis. The cylinder, cone or quadric that `Solid.spinSides` builds from `ρ² = p + q h + s h²`
contains the point exactly when that equation holds.

## Main definitions

* `LeanKernel.heightOf c a v`: the height of `v` along the axis, in multiples of `a`.
* `LeanKernel.rho2 c a v`: the squared distance of `v` from the axis.

## Main statements

* `LeanKernel.quad_poly`, `LeanKernel.cyl_poly`, `LeanKernel.cone_poly`: the polynomial of each surface is
  `ρ² - (p + q h + s h²)`.
* `LeanKernel.solidly_spec`: when `Solid.solidly` returns `true`, four of the points are not coplanar.

## Tags

surface of revolution, polyhedron, cylinder, cone, quadric
-/

namespace LeanKernel
open Surd

/-- When `p + q h + s h²` equals `s (h + T)²`, as the cone's parameters state, the cone's polynomial in scalar form
equals `ρ² - (p + q h + s h²)`. -/
theorem cone_scalar {W H N T p q s : ℝ} (N0 : N ≠ 0) (s0 : s ≠ 0) (sq : q * q - 4 * p * s = 0) (hT : q / (2 * s) = T) :
    W + 2 * T * H + T ^ 2 * N - (1 + s / N) / N * (H + T * N) ^ 2 =
      W - N * (H / N) ^ 2 - (p + q * (H / N) + s * (H / N) ^ 2) := by
  have t : 2 * s * T = q := by rw [← hT]; field_simp
  have u : s * T ^ 2 = p := by
    have : s * (s * T ^ 2 - p) = 0 := by linear_combination (2 * s * T + q) / 4 * t + sq / 4
    linarith [(mul_eq_zero.1 this).resolve_left s0]
  obtain ⟨x, rfl⟩ : ∃ x, H = x * N := ⟨H / N, by field_simp⟩
  have k : (1 + s / N) / N * (x * N + T * N) ^ 2 = (N + s) * (x + T) ^ 2 := by field_simp
  rw [k, mul_div_cancel_right₀ _ N0]
  linear_combination -x * t - u

section
variable {c a : P3} (hc : c.Fit) (ha : a.Fit) (A : a.real.dot a.real ≠ 0) (v : V3 ℝ)

/-- `heightOf c a v` is the height of `v` along the line through `c` along `a`, in multiples of `a`. -/
noncomputable def heightOf (c a : P3) (v : V3 ℝ) : ℝ := a.real.dot (v - c.real) / a.real.dot a.real
/-- `rho2 c a v` is the squared distance of `v` from the line through `c` along `a`. -/
noncomputable def rho2 (c a : P3) (v : V3 ℝ) : ℝ :=
  (v - c.real).dot (v - c.real) - a.real.dot a.real * heightOf c a v ^ 2

include ha A in
theorem quad_poly {p q s : Surd} (hp : p.Fit) (hq : q.Fit) (hs : s.Fit) :
    (Surf.quad c a p q s).poly v = rho2 c a v - (p.val + q.val * heightOf c a v + s.val * heightOf c a v ^ 2) := by
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have faa := fit_dot ha ha
  simp only [Surf.poly, of_real, of_val]
  rw [val_add, real_dot ha ha, val_inv faa, real_dot ha ha]
  simp only [rho2, heightOf]
  field_simp
  ring

include ha A in
theorem cyl_poly {p : Surd} (hp : p.Fit) : (Surf.cyl c a p).poly v = rho2 c a v - p.val := by
  have faa := fit_dot ha ha
  simp only [Surf.poly, of_real, of_val]
  rw [val_inv faa, real_dot ha ha]
  simp only [rho2, heightOf]
  field_simp

include hc ha A in
/-- When `p + q h + s h²` is a perfect square `s (h - tip)²`, the cone with its apex at `tip`, opening in either
direction along the line, has polynomial `ρ² - (p + q h + s h²)`. -/
theorem cone_poly {p q s : Surd} (hp : p.Fit) (hq : q.Fit) (hs : s.Fit) (s0 : s.val ≠ 0)
    (sq : (q * q - 4 * p * s).val = 0) (up : Bool) :
    (Surf.cone (c + a.smul (-(q / (2 * s)))) (if up then a else -a) (s / a.dot a)).poly v =
      rho2 c a v - (p.val + q.val * heightOf c a v + s.val * heightOf c a v ^ 2) := by
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v4 : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have faa := fit_dot ha ha
  have t := div_spec hq (mf two hs)
  have ft := (neg_fit t.1).1
  have k := div_spec hs faa
  rw [val_sub, mv hq hq, mv (mf four hp) hs, mv four hp, v4] at sq
  have fa' : (if up then a else -a).Fit := by split_ifs; exacts [ha, fit_neg3 ha]
  have ea' : (if up then a else -a).real = if up then a.real else ⟨-a.real.x, -a.real.y, -a.real.z⟩ := by
    split_ifs; rfl; exact real_neg3 a
  simp only [Surf.poly, of_real, of_val]
  rw [(div_spec (add_fit one k.1).1 (fit_dot fa' fa')).2, val_add, val_one, k.2, real_dot ha ha, real_dot fa' fa', ea',
    real_add, real_smul ft ha, val_neg, t.2, mv two hs, v2]
  simp only [rho2, heightOf]
  set T := q.val / (2 * s.val)
  have e1 : (v - (c.real + a.real.smul (-T))).dot (v - (c.real + a.real.smul (-T))) =
      (v - c.real).dot (v - c.real) + 2 * T * a.real.dot (v - c.real) + T ^ 2 * a.real.dot a.real := by
    simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
  have e2 : ∀ u : V3 ℝ, (u = a.real ∨ u = ⟨-a.real.x, -a.real.y, -a.real.z⟩) →
      u.dot u = a.real.dot a.real ∧ u.dot (v - (c.real + a.real.smul (-T))) * u.dot (v - (c.real + a.real.smul (-T))) =
        (a.real.dot (v - c.real) + T * a.real.dot a.real) ^ 2 := by
    rintro u (rfl | rfl) <;> constructor <;> simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
  obtain ⟨d1, d2⟩ := e2 (if up then a.real else ⟨-a.real.x, -a.real.y, -a.real.z⟩) (by split_ifs <;> simp)
  rw [e1, d1, d2]
  exact cone_scalar A s0 (by linear_combination sq) rfl

end

/-- When `Solid.solidly l` returns `true`, some four points of `l` are not coplanar. -/
theorem solidly_spec {l : List P3} (fit : ∀ x ∈ l, x.Fit) (h : Solid.solidly l = true) :
    ∃ p ∈ l, ∃ q ∈ l, ∃ r ∈ l, ∃ s ∈ l,
      (q.real - p.real).dot ((r.real - p.real).cross (s.real - p.real)) ≠ 0 := by
  cases l with
  | nil => simp [Solid.solidly] at h
  | cons p l =>
  simp only [Solid.solidly] at h
  split at h
  · cases h
  rename_i q hq
  split at h
  · cases h
  rename_i r hr
  obtain ⟨s, ms, e⟩ := List.any_eq_true.1 h
  have mq := List.mem_of_find?_eq_some hq; have mr := List.mem_of_find?_eq_some hr
  have fp := fit p (List.mem_cons_self ..)
  have fq := fit q (List.mem_cons_of_mem _ mq); have fr := fit r (List.mem_cons_of_mem _ mr)
  have fs := fit s (List.mem_cons_of_mem _ ms)
  refine ⟨p, List.mem_cons_self .., q, List.mem_cons_of_mem _ mq, r, List.mem_cons_of_mem _ mr, s,
    List.mem_cons_of_mem _ ms, fun z => ?_⟩
  have f := fit_dot (fit_sub3 fq fp) (fit_cross (fit_sub3 fr fp) (fit_sub3 fs fp))
  have : (V3.dot (q - p) (V3.cross (r - p) (s - p))).isZero = true := by
    rw [isZero_spec f, real_dot (fit_sub3 fq fp) (fit_cross (fit_sub3 fr fp) (fit_sub3 fs fp)),
      real_cross (fit_sub3 fr fp) (fit_sub3 fs fp), real_sub3, real_sub3, real_sub3]; exact z
  simp [this] at e

end LeanKernel
