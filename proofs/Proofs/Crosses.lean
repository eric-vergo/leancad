import Proofs.Meets
import Proofs.Extent
import Proofs.Slant

/-!
# Intersection curves of surfaces

This file proves that the intersection curves of two surfaces are exactly where the surfaces intersect: all of it,
and nothing else.

## Main statements

* `LeanKernel.planePlane_spec`: two planes intersect in exactly the line the kernel gives.
* `LeanKernel.planeTrough_spec`: a plane meets a parabolic cylinder in exactly the parabola the kernel gives.
* `LeanKernel.planeTube_spec`: a plane meets an elliptic cylinder in exactly the ellipse the kernel gives.
* `LeanKernel.mkCircle_spec`: a circle the kernel builds is the circle requested.
* `LeanKernel.planeSphere_spec`: a plane and a sphere intersect in exactly the circle the kernel gives.

## Tags

surface-surface intersection, plane, sphere, cylinder, conic section
-/

namespace LeanKernel

section
variable {n a p : P3} {d : Surd}

theorem drawn_fit (hn : n.Fit) (hd : d.Fit) (ha : a.Fit) (hp : p.Fit) : (V3.drawn n d a p).Fit :=
  Solid.fit_sub3 hp (fit_smul (Surd.div_spec (Surd.sub_fit (fit_dot hn hp) hd).1 (fit_dot hn ha)).1 ha)

theorem drawn_real (hn : n.Fit) (hd : d.Fit) (ha : a.Fit) (hp : p.Fit) :
    (V3.drawn n d a p).real = p.real - a.real.smul ((n.real.dot p.real - d.val) / n.real.dot a.real) := by
  have e := Surd.sub_fit (fit_dot hn hp) hd
  have q := Surd.div_spec e.1 (fit_dot hn ha)
  unfold V3.drawn
  rw [Solid.real_sub, real_smul q.1 ha, q.2, Surd.val_sub, real_dot hn hp, real_dot hn ha]
end

/-- The coordinates of a point relative to `c` along `u` and along `w`, as a tube's polynomial uses them. They do not
depend on its component along `u × w`. -/
noncomputable def ofFirst (c u w p : V3 ℝ) : ℝ := 1 / u.dot (w.cross (u.cross w)) * (w.cross (u.cross w)).dot (p - c)
noncomputable def ofSecond (c u w p : V3 ℝ) : ℝ := 1 / w.dot ((u.cross w).cross u) * ((u.cross w).cross u).dot (p - c)

theorem tube_poly {c u w : P3} (hu : u.Fit) (hw : w.Fit) (p : V3 ℝ) :
    (Surf.tube c u w).poly p = ofFirst c.real u.real w.real p ^ 2 + ofSecond c.real u.real w.real p ^ 2 - 1 := by
  have a := fit_cross hu hw; have m := fit_cross hw a; have k := fit_cross a hu
  change (1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) +
    (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real) *
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) - (1 : Surd).val = _
  rw [val_inv (fit_dot hu m), val_inv (fit_dot hw k), real_dot hu m, real_dot hw k, real_cross hw a, real_cross a hu, real_cross hu hw,
    Surd.val_one]
  unfold ofFirst ofSecond; ring

theorem trough_poly {c u w : P3} (hu : u.Fit) (hw : w.Fit) (p : V3 ℝ) :
    (Surf.trough c u w).poly p = ofFirst c.real u.real w.real p ^ 2 - ofSecond c.real u.real w.real p := by
  have a := fit_cross hu hw; have m := fit_cross hw a; have k := fit_cross a hu
  change (1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) -
    (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real) = _
  rw [val_inv (fit_dot hu m), val_inv (fit_dot hw k), real_dot hu m, real_dot hw k, real_cross hw a, real_cross a hu, real_cross hu hw]
  unfold ofFirst ofSecond; ring

/-- The points of a plane transverse to `u × w` are determined by their coordinates along `u` and `w`, with one point
for each pair of coordinates. -/
theorem across {n c u w : V3 ℝ} {d : ℝ} (h : n.dot (u.cross w) ≠ 0) (p : V3 ℝ) (x y : ℝ) :
    (n.dot p = d ∧ ofFirst c u w p = x ∧ ofSecond c u w p = y) ↔
      p = (c - (u.cross w).smul ((n.dot c - d) / n.dot (u.cross w))) + (u - (u.cross w).smul ((n.dot u - 0) / n.dot (u.cross w))).smul x +
        (w - (u.cross w).smul ((n.dot w - 0) / n.dot (u.cross w))).smul y := by
  obtain ⟨a, ea⟩ : ∃ a, a = u.cross w := ⟨_, rfl⟩
  have a0 : a.dot a ≠ 0 := by
    intro z
    obtain ⟨x, y, z'⟩ := a
    simp only [V3.dot] at z
    have x0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z']
    have y0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z']
    have z0 : z' = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z']
    exact h (by rw [← ea, x0, y0, z0]; simp [V3.dot])
  have e1 : u.dot (w.cross a) = a.dot a := by rw [ea]; simp only [V3.dot, V3.cross]; ring
  have e2 : w.dot (a.cross u) = a.dot a := by rw [ea]; simp only [V3.dot, V3.cross]; ring
  -- We write the point by its three components.
  have share : ∀ v : V3 ℝ, (u.smul ((w.cross a).dot v) + w.smul ((a.cross u).dot v) + a.smul (a.dot v)) = v.smul (a.dot a) := by
    intro v; rw [ea]; apply V3.ext' <;> simp only [V3.dot, V3.cross, V3.smul, add_x, add_y, add_z] <;> ring
  unfold ofFirst ofSecond
  rw [← ea] at h ⊢
  rw [e1, e2]
  have k := share (p - c)
  generalize hX : (w.cross a).dot (p - c) = X at k ⊢
  generalize hY : (a.cross u).dot (p - c) = Y at k ⊢
  generalize hZ : a.dot (p - c) = Z at k
  have kx := congrArg V3.x k; have ky := congrArg V3.y k; have kz := congrArg V3.z k
  simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z] at kx ky kz
  constructor
  · rintro ⟨pl, rfl, rfl⟩
    have z : Z / a.dot a = (d - n.dot c - X / a.dot a * n.dot u - Y / a.dot a * n.dot w) / n.dot a := by
      rw [eq_div_iff h]; field_simp
      rw [← pl]; simp only [V3.dot] at kx ky kz ⊢
      linear_combination n.x * kx + n.y * ky + n.z * kz
    have put : ∀ {p c u w a' : ℝ}, X * u + Y * w + Z * a' = a.dot a * (p - c) →
        p = c + X / a.dot a * u + Y / a.dot a * w + Z / a.dot a * a' := by
      intro p c u w a' e; field_simp; linear_combination -e
    apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z]
    · rw [put kx, z]; field_simp; ring
    · rw [put ky, z]; field_simp; ring
    · rw [put kz, z]; field_simp; ring
  · intro e
    obtain ⟨q, hq⟩ : ∃ q, q = (d - n.dot c - x * n.dot u - y * n.dot w) / n.dot a := ⟨_, rfl⟩
    have e' : p = c + u.smul x + w.smul y + a.smul q := by
      rw [e, hq]
      apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;>
        field_simp <;> ring
    rw [eq_div_iff h] at hq
    have aX : X = a.dot a * x := by
      rw [← hX, e', ea]; simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
    have aY : Y = a.dot a * y := by
      rw [← hY, e', ea]; simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
    refine ⟨?_, by rw [aX]; field_simp, by rw [aY]; field_simp⟩
    rw [e']; simp only [V3.dot, smul_x, smul_y, smul_z, add_x, add_y, add_z] at hq ⊢
    linear_combination hq

section
variable {n c u w : P3} {d : Surd}

theorem plane_poly (p : V3 ℝ) : (Surf.plane n d).poly p = 0 ↔ n.real.dot p = d.val := by
  change n.real.dot p - d.val = 0 ↔ _
  exact sub_eq_zero

theorem across_drawn (hn : n.Fit) (hd : d.Fit) (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (h : (n.dot (u.cross w)).isZero = false)
    (p : V3 ℝ) (x y : ℝ) :
    ((Surf.plane n d).poly p = 0 ∧ ofFirst c.real u.real w.real p = x ∧ ofSecond c.real u.real w.real p = y) ↔
      p = (V3.drawn n d (u.cross w) c).real + (V3.drawn n 0 (u.cross w) u).real.smul x + (V3.drawn n 0 (u.cross w) w).real.smul y := by
  have a := fit_cross hu hw
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have h' : n.real.dot (u.real.cross w.real) ≠ 0 := by
    rw [← real_cross hu hw, ← real_dot hn a]
    intro e; rw [(Surd.isZero_spec (fit_dot hn a)).2 e] at h; cases h
  rw [plane_poly, across h', drawn_real hn hd a hc, drawn_real hn z a hu, drawn_real hn z a hw, real_cross hu hw, Surd.val_nil]

/-- A plane transverse to a parabolic cylinder meets it in exactly the parabola the kernel gives, and at no other
point. -/
theorem planeTrough_spec (hn : n.Fit) (hd : d.Fit) (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (h : (n.dot (u.cross w)).isZero = false)
    (p : V3 ℝ) : ((Surf.plane n d).poly p = 0 ∧ (Surf.trough c u w).poly p = 0) ↔
      ∃ t, p = bowAt (V3.drawn n d (u.cross w) c).real (V3.drawn n 0 (u.cross w) u).real (V3.drawn n 0 (u.cross w) w).real false t := by
  have k := across_drawn hn hd hc hu hw h p
  rw [trough_poly hu hw, sub_eq_zero]
  constructor
  · rintro ⟨a, b⟩; exact ⟨_, (k _ _).1 ⟨a, rfl, b.symm⟩⟩
  · rintro ⟨t, e⟩; obtain ⟨a, b, f⟩ := (k t (t ^ 2)).2 e; exact ⟨a, by rw [b, f]⟩

/-- A plane transverse to an elliptic cylinder meets it in exactly the ellipse the kernel gives. -/
theorem planeTube_spec (hn : n.Fit) (hd : d.Fit) (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (h : (n.dot (u.cross w)).isZero = false)
    (p : V3 ℝ) : ((Surf.plane n d).poly p = 0 ∧ (Surf.tube c u w).poly p = 0) ↔
      ∃ x y, x ^ 2 + y ^ 2 = 1 ∧ p = (V3.drawn n d (u.cross w) c).real + (V3.drawn n 0 (u.cross w) u).real.smul x +
        (V3.drawn n 0 (u.cross w) w).real.smul y := by
  have k := across_drawn hn hd hc hu hw h p
  rw [tube_poly hu hw, sub_eq_zero]
  constructor
  · rintro ⟨a, b⟩; exact ⟨_, _, b, (k _ _).1 ⟨a, rfl, rfl⟩⟩
  · rintro ⟨x, y, b, e⟩; obtain ⟨a, f, g⟩ := (k x y).2 e; exact ⟨a, by rw [f, g]; exact b⟩
end

/-! ### Planes and spheres -/

theorem dot_self {v : V3 ℝ} : v.dot v = 0 ↔ v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  simp only [V3.dot]
  constructor
  · intro z
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  · rintro ⟨a, b, c⟩; simp [a, b, c]

theorem isZero_dot {v : P3} (h : v.Fit) : v.isZero = true ↔ v.real.dot v.real = 0 := by
  rw [dot_self, V3.isZero, Bool.and_eq_true, Bool.and_eq_true, Surd.isZero_spec h.1, Surd.isZero_spec h.2.1, Surd.isZero_spec h.2.2, and_assoc]
  rfl

theorem lead_spec {v : P3} (h : v.Fit) (z : v.isZero = false) : v.lead.Fit ∧ v.lead.val ≠ 0 := by
  unfold V3.lead
  cases a : v.x.isZero with
  | false => exact ⟨h.1, fun e => by rw [(Surd.isZero_spec h.1).2 e] at a; cases a⟩
  | true =>
    cases b : v.y.isZero with
    | false => exact ⟨h.2.1, fun e => by rw [(Surd.isZero_spec h.2.1).2 e] at b; cases b⟩
    | true => exact ⟨h.2.2, fun e => by simp [V3.isZero, a, b, (Surd.isZero_spec h.2.2).2 e] at z⟩

/-- Two planes intersect in exactly the line the kernel gives, and share no other point. The kernel gives no line
exactly when they are parallel. -/
theorem planePlane_spec {n m : P3} {d e : Surd} (hn : n.Fit) (hd : d.Fit) (hm : m.Fit) (he : e.Fit) :
    ((n.cross m).isZero = true ∧ planePlane n d m e = []) ∨ ∃ o v : P3, planePlane n d m e = [.line o v] ∧ o.Fit ∧ v.Fit ∧
      ∀ p : V3 ℝ, ((Surf.plane n d).poly p = 0 ∧ (Surf.plane m e).poly p = 0) ↔ ∃ t, p = o.real + v.real.smul t := by
  have hv := fit_cross hn hm
  unfold planePlane
  cases z : (n.cross m).isZero with
  | true => exact .inl ⟨rfl, by simp [z]⟩
  | false =>
    obtain ⟨lf, l0⟩ := lead_spec hv z
    have la := Surd.abs_spec lf
    have k := fit_inv la.1
    have q := fit_inv (fit_dot hv hv)
    have s1 := fit_smul hd (fit_cross hm hv); have s2 := fit_smul he (fit_cross hv hn)
    have sum := fit_add3 s1 s2
    refine .inr ⟨_, _, by simp [z], fit_smul q sum, fit_smul k hv, fun p => ?_⟩
    rw [plane_poly, plane_poly, real_smul q sum, real_add, real_smul hd (fit_cross hm hv), real_smul he (fit_cross hv hn), real_cross hm hv,
      real_cross hv hn, real_smul k hv, val_inv (fit_dot hv hv), val_inv la.1, la.2, real_dot hv hv]
    have v0 : (n.cross m).real.dot (n.cross m).real ≠ 0 := fun e => by rw [(isZero_dot hv).2 e] at z; cases z
    have c0 : 1 / |(n.cross m).lead.val| ≠ 0 := one_div_ne_zero (abs_ne_zero.2 l0)
    generalize 1 / |(n.cross m).lead.val| = c at c0 ⊢
    rw [real_cross hn hm] at v0 ⊢
    generalize d.val = d; generalize e.val = e
    generalize n.real = n at v0 ⊢; generalize m.real = m at v0 ⊢
    obtain ⟨v, ev⟩ : ∃ v, v = n.cross m := ⟨_, rfl⟩
    rw [← ev] at v0 ⊢
    -- We write a point by its components along the directions derived from the two normals, and along the line.
    have share : ∀ p : V3 ℝ, (m.cross v).smul (n.dot p) + (v.cross n).smul (m.dot p) + v.smul (v.dot p) = p.smul (v.dot v) := by
      intro p; rw [ev]; apply V3.ext' <;> simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z] <;> ring
    constructor
    · rintro ⟨a, b⟩
      have k := share p
      rw [a, b] at k
      have kx := congrArg V3.x k; have ky := congrArg V3.y k; have kz := congrArg V3.z k
      simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z] at kx ky kz
      refine ⟨v.dot p / (v.dot v * c), ?_⟩
      apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z] <;> field_simp
      · linear_combination -kx
      · linear_combination -ky
      · linear_combination -kz
    · rintro ⟨t, rfl⟩
      have n1 : n.dot (m.cross v) = v.dot v := by rw [ev]; simp only [V3.dot, V3.cross]; ring
      have n2 : n.dot (v.cross n) = 0 := by simp only [V3.dot, V3.cross]; ring
      have n3 : n.dot v = 0 := by rw [ev]; simp only [V3.dot, V3.cross]; ring
      have m1 : m.dot (m.cross v) = 0 := by simp only [V3.dot, V3.cross]; ring
      have m2 : m.dot (v.cross n) = v.dot v := by rw [ev]; simp only [V3.dot, V3.cross]; ring
      have m3 : m.dot v = 0 := by rw [ev]; simp only [V3.dot, V3.cross]; ring
      have lin : ∀ w a b f : V3 ℝ, w.dot (((a.smul d + b.smul e).smul (1 / v.dot v)) + (f.smul c).smul t) =
          (d * w.dot a + e * w.dot b) / v.dot v + t * c * w.dot f := by
        intro w a b f; simp only [V3.dot, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring
      rw [lin, lin, n1, n2, n3, m1, m2, m3]
      constructor <;> field_simp <;> ring

/-- A vector perpendicular to `a`, together with the vector perpendicular to both, parametrizes the circle of all
vectors perpendicular to `a` of that length. -/
theorem round_all {a u q : V3 ℝ} {k r : ℝ} (hk : k * k = a.dot a) (k0 : k ≠ 0) (au : a.dot u = 0) (uu : u.dot u = r) :
    (a.dot q = 0 ∧ q.dot q = r) ↔ ∃ x y, x ^ 2 + y ^ 2 = 1 ∧ q = u.smul x + ((a.cross u).smul k⁻¹).smul y := by
  obtain ⟨b, eb⟩ : ∃ b, b = a.cross u := ⟨_, rfl⟩
  have ab : a.dot b = 0 := by rw [eb]; simp only [V3.dot, V3.cross]; ring
  have ub : u.dot b = 0 := by rw [eb]; simp only [V3.dot, V3.cross]; ring
  have bb : b.dot b = k * k * r := by
    have : b.dot b = a.dot a * u.dot u - a.dot u * a.dot u := by rw [eb]; simp only [V3.dot, V3.cross]; ring
    rw [this, au, uu, hk]; ring
  rw [← eb]
  constructor
  · rintro ⟨aq, qq⟩
    by_cases r0 : r = 0
    · have u0 := dot_self.1 (uu.trans r0); have q0 := dot_self.1 (qq.trans r0)
      refine ⟨1, 0, by norm_num, ?_⟩
      apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z, u0.1, u0.2.1, u0.2.2, q0.1, q0.2.1, q0.2.2] <;> ring
    -- We write any point by its components along the two directions and `a`.
    have share : (u.smul (a.dot a * q.dot u - a.dot u * a.dot q) + b.smul (q.dot b)) + a.smul (u.dot u * a.dot q - a.dot u * q.dot u) =
        q.smul (a.dot a * u.dot u - a.dot u * a.dot u) := by
      rw [eb]; apply V3.ext' <;> simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z] <;> ring
    rw [au, aq, uu, ← hk] at share
    have sx := congrArg V3.x share; have sy := congrArg V3.y share; have sz := congrArg V3.z share
    simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z] at sx sy sz
    refine ⟨q.dot u / r, q.dot b / (k * r), ?_, ?_⟩
    · have e : k * k * q.dot u * q.dot u + q.dot b * q.dot b = k * k * r * q.dot q := by
        simp only [V3.dot] at sx sy sz ⊢; linear_combination q.x * sx + q.y * sy + q.z * sz
      rw [qq] at e; field_simp; linear_combination e
    · apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z] <;> field_simp
      · linear_combination -sx
      · linear_combination -sy
      · linear_combination -sz
  · rintro ⟨x, y, e, rfl⟩
    have lin : ∀ w : V3 ℝ, w.dot (u.smul x + (b.smul k⁻¹).smul y) = x * w.dot u + y * k⁻¹ * w.dot b := by
      intro w; simp only [V3.dot, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring
    refine ⟨by rw [lin, au, ab]; ring, ?_⟩
    rw [lin, dot_comm _ u, dot_comm _ b, lin, lin, uu, ub, dot_comm b u, ub, bb]
    have one := inv_mul_cancel₀ k0
    linear_combination r * e + r * y ^ 2 * (k⁻¹ * k + 1) * one

/-- A circle the kernel builds is the circle requested. Its frame parametrizes all the points perpendicular to its
axis at that distance. -/
theorem mkCircle_spec {c a : P3} {r2 : Surd} {g : Curve} (ha : a.Fit) (hr : r2.Fit) (h : Curve.mkCircle c a r2 = .ok g) :
    ∃ u w : P3, g = .circle c a u w r2 ∧ u.Fit ∧ w.Fit ∧ ∀ p : V3 ℝ, (a.real.dot (p - c.real) = 0 ∧ (p - c.real).dot (p - c.real) = r2.val) ↔
      ∃ x y, x ^ 2 + y ^ 2 = 1 ∧ p = c.real + u.real.smul x + w.real.smul y := by
  unfold Curve.mkCircle at h
  obtain ⟨k, hk, h⟩ : ∃ k, rootOf "a circle's axis" (a.dot a) = .ok k ∧ _ := by
    cases e : rootOf "a circle's axis" (a.dot a) with
    | error _ => simp only [e, bind, Except.bind] at h; cases h
    | ok k => simp only [e, bind, Except.bind] at h; exact ⟨k, rfl, h⟩
  have aa := fit_dot ha ha
  obtain ⟨kf, kv⟩ := rootOf_spec aa hk
  split at h
  swap; · cases h
  next u hu =>
  cases h
  have fv : ∀ {x y z : ℚ}, (vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)).Fit := ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩
  -- The circle starts at some vector perpendicular to the axis, of the requested length.
  obtain ⟨root, ok, e, me, q, hq, rfl⟩ : ∃ root : Surd → Option Surd, (∀ {x y : Surd}, x.Fit → root x = some y → y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val) ∧
      ∃ e ∈ (([vec 1 0 0, vec 0 1 0, vec 0 0 1].map a.cross) ++ ([vec 1 0 0, vec 0 1 0, vec 0 0 1].map a.cross).map a.cross).filter (!·.isZero),
        ∃ q, root (r2 / e.dot e) = some q ∧ u = e.smul q := by
    have get : ∀ {root : Surd → Option Surd} {l : List P3}, (l.findSome? fun e => (root (r2 / e.dot e)).map e.smul) = some u →
        ∃ e ∈ l, ∃ q, root (r2 / e.dot e) = some q ∧ u = e.smul q := by
      intro root l h
      obtain ⟨e, m, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.1 h
      exact ⟨e, m, q, hq, h.symm⟩
    have two : ∀ {a b : Option P3}, (a.orElse fun _ => b) = some u → a = some u ∨ b = some u := by
      intro a b h; cases a with
      | none => exact .inr h
      | some _ => exact .inl h
    rcases two hu with h | h
    · exact ⟨_, Surd.sqrt_spec, get h⟩
    · exact ⟨_, Surd.root_spec, get h⟩
  obtain ⟨me, e0⟩ := List.mem_filter.1 me
  have own : ∀ {e : P3}, e ∈ [vec 1 0 0, vec 0 1 0, vec 0 0 1].map a.cross → ∃ f : P3, f.Fit ∧ e = a.cross f := by
    intro e m
    obtain ⟨f, m1, rfl⟩ := List.mem_map.1 m
    refine ⟨f, ?_, rfl⟩
    rcases List.mem_cons.1 m1 with rfl | m
    · exact fv
    rcases List.mem_cons.1 m with rfl | m
    · exact fv
    rcases List.mem_cons.1 m with rfl | m
    · exact fv
    · cases m
  obtain ⟨f, hf, rfl⟩ : ∃ f : P3, f.Fit ∧ e = a.cross f := by
    rcases List.mem_append.1 me with m | m
    · exact own m
    · obtain ⟨f, m1, rfl⟩ := List.mem_map.1 m
      obtain ⟨f, k, rfl⟩ := own m1
      exact ⟨_, fit_cross ha k, rfl⟩
  have he := fit_cross ha hf; have ee := fit_dot he he
  have d := Surd.div_spec hr ee
  obtain ⟨qf, qv, q0⟩ := ok d.1 hq
  have e1 : (a.cross f).real.dot (a.cross f).real ≠ 0 := fun z => by rw [(isZero_dot he).2 z] at e0; cases e0
  have a1 : a.real.dot a.real ≠ 0 := by
    intro z; apply e1
    have z := dot_self.1 z
    rw [real_cross ha hf]; simp [V3.dot, V3.cross, z.1, z.2.1, z.2.2]
  have hu := fit_smul qf he
  have hb := fit_cross ha hu
  have ki := Surd.inv_spec kf
  refine ⟨_, _, rfl, hu, fit_smul ki.1 hb, fun p => ?_⟩
  have sq : k.val * k.val = a.real.dot a.real := by
    rw [kv, ← real_dot ha ha]; exact Real.mul_self_sqrt (by rw [real_dot ha ha]; simp only [V3.dot]; nlinarith [sq_nonneg a.real.x, sq_nonneg a.real.y, sq_nonneg a.real.z])
  have r := round_all (q := p - c.real) (u := ((a.cross f).smul q).real) (r := r2.val) sq (fun z => a1 (by rw [← sq, z, zero_mul])) (by
      rw [real_smul qf he, real_cross ha hf]; simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring) (by
      have s := Real.mul_self_sqrt q0
      rw [← qv, d.2, real_dot he he, eq_div_iff e1] at s
      rw [← s, real_smul qf he]; simp only [V3.dot, smul_x, smul_y, smul_z]; ring)
  rw [r, real_smul ki.1 hb, ki.2, real_cross ha hu]
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  constructor
  · intro h
    have hx := congrArg V3.x h; have hy := congrArg V3.y h; have hz := congrArg V3.z h
    simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] at hx hy hz
    apply V3.ext' <;> simp only [add_x, add_y, add_z] <;> linarith
  · rintro rfl
    apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring

/-- A plane and a sphere intersect in exactly the circle the kernel gives, and share no other point. Where the kernel
gives none, they share at most one point. -/
theorem planeSphere_spec {n c : P3} {d r2 : Surd} {l : List Curve} (hn : n.Fit) (hd : d.Fit) (hc : c.Fit) (hr : r2.Fit)
    (n0 : n.real.dot n.real ≠ 0) (h : planeSphere n d c r2 = .ok l) :
    (l = [] ∧ ∀ p q : V3 ℝ, (Surf.plane n d).poly p = 0 → (Surf.sphere c r2).poly p = 0 → (Surf.plane n d).poly q = 0 →
      (Surf.sphere c r2).poly q = 0 → p = q) ∨
    ∃ (o u w : P3) (r : Surd), l = [.circle o n u w r] ∧ ∀ p : V3 ℝ, ((Surf.plane n d).poly p = 0 ∧ (Surf.sphere c r2).poly p = 0) ↔
      ∃ x y, x ^ 2 + y ^ 2 = 1 ∧ p = o.real + u.real.smul x + w.real.smul y := by
  have nn := fit_dot hn hn
  have hs := Surd.sub_fit (fit_dot hn hc) hd
  have ss := Surd.mul_fit hs.1 hs.1
  have q := Surd.div_spec ss.1 nn
  have hf := Surd.sub_fit hr q.1
  have t := Surd.div_spec hs.1 nn
  have hv := fit_smul t.1 hn
  -- We take a point of the plane relative to the foot of the perpendicular from the sphere's centre.
  have foot : ∀ p : V3 ℝ, ((Surf.plane n d).poly p = 0 ∧ (Surf.sphere c r2).poly p = 0) ↔
      (n.real.dot (p - (c - n.smul ((n.dot c - d) / n.dot n)).real) = 0 ∧
        (p - (c - n.smul ((n.dot c - d) / n.dot n)).real).dot (p - (c - n.smul ((n.dot c - d) / n.dot n)).real) =
          (r2 - (n.dot c - d) * (n.dot c - d) / n.dot n).val) := by
    intro p
    have sph : (Surf.sphere c r2).poly p = (p - c.real).dot (p - c.real) - r2.val := rfl
    rw [plane_poly, sph, Solid.real_sub, real_smul t.1 hn, t.2, Surd.val_sub, Surd.val_sub, q.2, Surd.val_mul hs.1.real hs.1.real, Surd.val_sub,
      real_dot hn hn, real_dot hn hc]
    generalize n.real = n at n0 ⊢; generalize c.real = c; generalize d.val = d; generalize r2.val = r
    have e1 : n.dot (p - (c - n.smul ((n.dot c - d) / n.dot n))) = n.dot p - d := by
      have : n.dot (p - (c - n.smul ((n.dot c - d) / n.dot n))) = n.dot p - n.dot c + (n.dot c - d) / n.dot n * n.dot n := by
        generalize (n.dot c - d) / n.dot n = k
        simp only [V3.dot, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z]; ring
      rw [this]; field_simp; ring
    have e2 : (p - (c - n.smul ((n.dot c - d) / n.dot n))).dot (p - (c - n.smul ((n.dot c - d) / n.dot n))) =
        (p - c).dot (p - c) + 2 * ((n.dot c - d) / n.dot n) * (n.dot p - n.dot c) + ((n.dot c - d) / n.dot n) ^ 2 * n.dot n := by
      generalize (n.dot c - d) / n.dot n = k
      simp only [V3.dot, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z]; ring
    rw [e1, e2, sub_eq_zero, sub_eq_zero]
    refine and_congr_right fun e => ?_
    rw [e]
    have : 2 * ((n.dot c - d) / n.dot n) * (d - n.dot c) + ((n.dot c - d) / n.dot n) ^ 2 * n.dot n = -((n.dot c - d) * (n.dot c - d) / n.dot n) := by
      field_simp; ring
    constructor <;> intro h <;> linarith
  unfold planeSphere at h
  dsimp only at h
  split_ifs at h with z
  · refine .inl ⟨(Except.ok.inj h).symm, fun p p' a b a' b' => ?_⟩
    rw [Surd.sign_spec hf.1] at z
    have z2 : ∀ s : SignType, (s : ℤ) ≤ 0 ↔ s ≠ 1 := by decide
    rw [z2, ne_eq, sign_eq_one_iff, not_lt] at z
    have at_ : ∀ {p : V3 ℝ}, (Surf.plane n d).poly p = 0 → (Surf.sphere c r2).poly p = 0 → p = (c - n.smul ((n.dot c - d) / n.dot n)).real := by
      intro p a b
      have k := ((foot p).1 ⟨a, b⟩).2
      generalize (c - n.smul ((n.dot c - d) / n.dot n)).real = o at k ⊢
      have pos : 0 ≤ (p - o).dot (p - o) := by
        simp only [V3.dot]; nlinarith [sq_nonneg (p - o).x, sq_nonneg (p - o).y, sq_nonneg (p - o).z]
      have k := dot_self.1 (le_antisymm (k.trans_le z) pos)
      simp only [sub_x, sub_y, sub_z, sub_eq_zero] at k
      exact V3.ext' k.1 k.2.1 k.2.2
    rw [at_ a b, at_ a' b']
  · obtain ⟨g, hg, rfl⟩ : ∃ g, Curve.mkCircle (c - n.smul ((n.dot c - d) / n.dot n)) n (r2 - (n.dot c - d) * (n.dot c - d) / n.dot n) = .ok g ∧ l = [g] := by
      cases e : Curve.mkCircle (c - n.smul ((n.dot c - d) / n.dot n)) n (r2 - (n.dot c - d) * (n.dot c - d) / n.dot n) with
      | error _ => rw [e] at h; cases h
      | ok g => rw [e] at h; cases h; exact ⟨g, rfl, rfl⟩
    obtain ⟨u, w, rfl, -, -, all⟩ := mkCircle_spec hn hf.1 hg
    exact .inr ⟨_, u, w, _, rfl, fun p => (foot p).trans (all p)⟩

end LeanKernel
