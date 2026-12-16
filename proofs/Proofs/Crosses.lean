/-
The curves two surfaces cross in are where they cross: all of it, and nothing else.
-/
import Proofs.Meets
import Proofs.Extent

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

/-- How far along `u`, and along `w`, a point is from `c`, whatever it is along `u × w`: as a tube's polynomial has it. -/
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

/-- A plane across `u × w`: its points are told by how far along `u` and `w` they are, one for each two such numbers. -/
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
  -- The point by its three shares.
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

/-- **A plane across a parabolic cylinder meets it in the one parabola the kernel gives,** and in no other point. -/
theorem planeTrough_spec (hn : n.Fit) (hd : d.Fit) (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (h : (n.dot (u.cross w)).isZero = false)
    (p : V3 ℝ) : ((Surf.plane n d).poly p = 0 ∧ (Surf.trough c u w).poly p = 0) ↔
      ∃ t, p = bowAt (V3.drawn n d (u.cross w) c).real (V3.drawn n 0 (u.cross w) u).real (V3.drawn n 0 (u.cross w) w).real false t := by
  have k := across_drawn hn hd hc hu hw h p
  rw [trough_poly hu hw, sub_eq_zero]
  constructor
  · rintro ⟨a, b⟩; exact ⟨_, (k _ _).1 ⟨a, rfl, b.symm⟩⟩
  · rintro ⟨t, e⟩; obtain ⟨a, b, f⟩ := (k t (t ^ 2)).2 e; exact ⟨a, by rw [b, f]⟩

/-- **And an elliptic cylinder in the one ellipse.** -/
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

end LeanKernel
