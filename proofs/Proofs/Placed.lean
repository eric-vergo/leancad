import Proofs.Side

/-!
# Surfaces placed by a frame

This file proves that a surface mapped by a frame of three mutually perpendicular vectors of equal length contains
exactly the mapped points. So a solid that is translated, rotated, or scaled up or down is the same solid. It also
proves that a revolved cubic contains exactly what its cubic contains, and that scaling it across its axis keeps that
so.

## Main definitions

* `LeanKernel.Frame i j k l2`: three mutually perpendicular vectors of equal length, with squared length `l2`.

## Main statements

* `LeanKernel.Frame.dot`: lengths and angles carry over through the frame.
* `LeanKernel.lathe_spec`: a revolved cubic contains exactly what the cubic contains.
* `LeanKernel.placed_spec`: a surface mapped by a frame puts each mapped point on the same side as the original point.

## Tags

rigid motion, similarity, frame, translation, rotation, scaling
-/

namespace LeanKernel

theorem V3.ext' {a b : V3 ℝ} (h : a.x = b.x) (k : a.y = b.y) (l : a.z = b.z) : a = b := by cases a; cases b; simp_all

/-- Three mutually perpendicular vectors of equal length, with squared length `l2`. -/
structure Frame (i j k : V3 ℝ) (l2 : ℝ) : Prop where
  ii : i.dot i = l2
  jj : j.dot j = l2
  kk : k.dot k = l2
  ij : i.dot j = 0
  jk : j.dot k = 0
  ki : k.dot i = 0

section
variable {i j k : V3 ℝ} {l2 : ℝ}

theorem smul_x (c : ℝ) (a : V3 ℝ) : (a.smul c).x = c * a.x := rfl
theorem smul_y (c : ℝ) (a : V3 ℝ) : (a.smul c).y = c * a.y := rfl
theorem smul_z (c : ℝ) (a : V3 ℝ) : (a.smul c).z = c * a.z := rfl
theorem add_x (a b : V3 ℝ) : (a + b).x = a.x + b.x := rfl
theorem add_y (a b : V3 ℝ) : (a + b).y = a.y + b.y := rfl
theorem add_z (a b : V3 ℝ) : (a + b).z = a.z + b.z := rfl
theorem sub_x (a b : V3 ℝ) : (a - b).x = a.x - b.x := rfl
theorem sub_y (a b : V3 ℝ) : (a - b).y = a.y - b.y := rfl
theorem sub_z (a b : V3 ℝ) : (a - b).z = a.z - b.z := rfl

/-- Lengths and angles carry over through the frame. -/
theorem Frame.dot (f : Frame i j k l2) (a b : V3 ℝ) : (V3.way i j k a).dot (V3.way i j k b) = l2 * a.dot b := by
  have ii := f.ii; have jj := f.jj; have kk := f.kk; have ij := f.ij; have jk := f.jk; have ki := f.ki
  simp only [V3.dot, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z] at *
  linear_combination a.x * b.x * ii + a.y * b.y * jj + a.z * b.z * kk + (a.x * b.y + a.y * b.x) * ij +
    (a.y * b.z + a.z * b.y) * jk + (a.z * b.x + a.x * b.z) * ki

theorem way_sub (o a b : V3 ℝ) : (o + V3.way i j k a) - (o + V3.way i j k b) = V3.way i j k (a - b) := by
  apply V3.ext' <;> simp only [V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring

theorem dot_add (a b c : V3 ℝ) : a.dot (b + c) = a.dot b + a.dot c := by
  simp only [V3.dot, add_x, add_y, add_z]; ring
theorem dot_comm (a b : V3 ℝ) : a.dot b = b.dot a := by simp only [V3.dot]; ring

/-- `w × (u × w)` dotted with `v`, in terms of dot products alone. The same holds for `(u × w) × u`. -/
theorem cross_dot (u w v : V3 ℝ) : (w.cross (u.cross w)).dot v = w.dot w * u.dot v - w.dot u * w.dot v := by
  simp only [V3.dot, V3.cross]; ring
theorem cross_dot' (u w v : V3 ℝ) : ((u.cross w).cross u).dot v = u.dot u * w.dot v - u.dot w * u.dot v := by
  simp only [V3.dot, V3.cross]; ring
end

/-! ### The surface's coefficients as reals -/

theorem of_real (p : P3) : (V3.of p : V3 ℝ) = p.real := rfl

section
open Surd
variable {a b : P3}
theorem real_dot (h : a.Fit) (k : b.Fit) : (a.dot b).val = a.real.dot b.real :=
  (is_alike.dot (is_real h) (is_real k)).2
theorem real_cross (h : a.Fit) (k : b.Fit) : (a.cross b).real = a.real.cross b.real := by
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => val_mul h.real k.real
  apply V3.ext' <;> simp only [V3.real, V3.cross, val_sub]
  · rw [m h.2.1 k.2.2, m h.2.2 k.2.1]
  · rw [m h.2.2 k.1, m h.1 k.2.2]
  · rw [m h.1 k.2.1, m h.2.1 k.1]
theorem fit_smul {c : Surd} (hc : c.Fit) (h : a.Fit) : (a.smul c).Fit :=
  ⟨(mul_fit hc h.1).1, (mul_fit hc h.2.1).1, (mul_fit hc h.2.2).1⟩
theorem fit_add3 (h : a.Fit) (k : b.Fit) : (a + b).Fit := ⟨(add_fit h.1 k.1).1, (add_fit h.2.1 k.2.1).1, (add_fit h.2.2 k.2.2).1⟩
theorem real_add (a b : P3) : (a + b).real = a.real + b.real := by
  apply V3.ext' <;> exact val_add _ _
theorem real_smul {c : Surd} (hc : c.Fit) (h : a.Fit) : (a.smul c).real = a.real.smul c.val := by
  apply V3.ext'
  · exact val_mul hc.real h.1.real
  · exact val_mul hc.real h.2.1.real
  · exact val_mul hc.real h.2.2.real

variable {i j k : P3}
theorem fit_way (hi : i.Fit) (hj : j.Fit) (hk : k.Fit) (h : a.Fit) : (V3.way i j k a).Fit :=
  fit_add3 (fit_add3 (fit_smul h.1 hi) (fit_smul h.2.1 hj)) (fit_smul h.2.2 hk)
theorem real_way (hi : i.Fit) (hj : j.Fit) (hk : k.Fit) (h : a.Fit) :
    (V3.way i j k a).real = V3.way i.real j.real k.real a.real := by
  unfold V3.way
  rw [real_add, real_add, real_smul h.1 hi, real_smul h.2.1 hj, real_smul h.2.2 hk]; rfl
theorem val_inv {x : Surd} (h : x.Fit) : (1 / x).val = 1 / x.val := by
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  rw [(div_spec o h).2, val_one]
end

/-- An offset (`parallel`) depends on the semi-axis ratio only through its value, whenever the arithmetic that it is
computed in does. -/
theorem parallel_same {α : Type} [Arith α] (o : ∀ {x y : Surd}, x.val = y.val → (Arith.of x : α) = Arith.of y) {a b e : α} {k l : Surd}
    (hk : k.Fit) (hl : l.Fit) (h : k.val = l.val) : Surf.parallel a b k e = Surf.parallel a b l e := by
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => Surd.val_mul h.real k.real
  have e0 := o h
  have e1 : (Arith.of (2 * k - 1) : α) = Arith.of (2 * l - 1) := o (by rw [Surd.val_sub, Surd.val_sub, m two hk, m two hl, h])
  have e2 : (Arith.of (1 - 2 * k) : α) = Arith.of (1 - 2 * l) := o (by rw [Surd.val_sub, Surd.val_sub, m two hk, m two hl, h])
  have e3 : (Arith.of (1 - k) : α) = Arith.of (1 - l) := o (by rw [Surd.val_sub, Surd.val_sub, h])
  have e4 : (Arith.of (k * (k - 1)) : α) = Arith.of (l * (l - 1)) :=
    o (by rw [m hk (Surd.sub_fit hk one).1, m hl (Surd.sub_fit hl one).1, Surd.val_sub, Surd.val_sub, h])
  simp only [Surf.parallel, e0, e1, e2, e3, e4]

theorem rolled_same {x y t : ℝ} {k l s r : Surd} (hk : k.Fit) (hl : l.Fit) (h : k.val = l.val) (hs : s.Fit) (hr : r.Fit)
    (e : s.val = r.val) : Surf.rolled x y t k s = Surf.rolled x y t l r := by
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have twice : (Arith.of (2 * s) : ℝ) = Arith.of (2 * r) := by
    change (2 * s).val = (2 * r).val; rw [Surd.val_mul two.real hs.real, Surd.val_mul two.real hr.real, e]
  have one : (Arith.of s : ℝ) = Arith.of r := e
  unfold Surf.rolled
  dsimp only
  rw [parallel_same (α := ℝ) id hk hl h, one, twice,
    @parallel_same _ (Surf.Twin.arith _) (fun {x y} h => by change Surf.Twin.mk x.val _ = Surf.Twin.mk y.val _; rw [h]) _ _ _ _ _ hk hl h]

theorem sign_scaled {c x : ℝ} (h : 0 < c) : SignType.sign (c * x) = SignType.sign x := by
  rw [sign_mul, sign_pos h, one_mul]

/-- `lathR h r2 K o1 o2 v1 v2 w1 w2 b` is the tuple that `Surf.lathed` computes for a revolved cubic at a point, over the
reals: `h` is the point's height along the axis, `r2` its squared distance from the axis, and `K` the reciprocal of the
profile's determinant. -/
def lathR (h r2 K o1 o2 v1 v2 w1 w2 b : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let xr := K * w2
  let x0 := -(K * o1 * w2) - K * w1 * (h - o2)
  let yr := -(K * v2)
  let y0 := K * v1 * (h - o2) + K * v2 * o1
  let q := x0 + b
  (2 * (yr * y0) - xr * xr * xr * r2 - xr * (2 * x0 * q + q * q), yr * yr * r2 + y0 * y0 - xr * xr * r2 * (x0 + 2 * q) - x0 * q * q,
    r2, xr, x0)

theorem lathed_real {a : P3} {o v w : Surd × Surd} {b : Surd} (ha : a.Fit) (o1 : o.1.Fit) (o2 : o.2.Fit) (v1 : v.1.Fit)
    (v2 : v.2.Fit) (w1 : w.1.Fit) (w2 : w.2.Fit) (d : V3 ℝ) :
    Surf.lathed a o v w b d = lathR ((1 / a.dot a).val * a.real.dot d) (d.dot d - (a.dot a).val * (((1 / a.dot a).val * a.real.dot d) *
      ((1 / a.dot a).val * a.real.dot d))) (1 / (v.1 * w.2 - v.2 * w.1)).val o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val := by
  have vm : ∀ {x y : Surd}, x.Fit → y.Fit → (x * y).val = x.val * y.val := fun h k => Surd.val_mul h.real k.real
  have k : (1 / (v.1 * w.2 - v.2 * w.1)).Fit := by surd_fit
  simp only [Surf.lathed, lathR, Arith.of, of_real]
  have two : (2 : Surd).val = 2 := Surd.val_ofRat 2
  simp (disch := surd_fit) only [vm, Surd.val_neg, Surd.val_sub, two]

/-- Scaling lengths across the axis by `L` scales the components measured across the axis accordingly and leaves those
measured along it unchanged. -/
theorem lathR_scaled {L : ℝ} (hL : 0 < L) (h r2 K o1 o2 v1 v2 w1 w2 b : ℝ) :
    lathR h (L * L * r2) (K * (1 / L)) (o1 * L) o2 (v1 * L) v2 (w1 * L) w2 b =
      ((1 / L) * (lathR h r2 K o1 o2 v1 v2 w1 w2 b).1, (lathR h r2 K o1 o2 v1 v2 w1 w2 b).2.1,
        L * L * (lathR h r2 K o1 o2 v1 v2 w1 w2 b).2.2.1,
        (1 / L) * (lathR h r2 K o1 o2 v1 v2 w1 w2 b).2.2.2.1, (lathR h r2 K o1 o2 v1 v2 w1 w2 b).2.2.2.2) := by
  have := hL.ne'
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))) <;> simp only [lathR] <;> field_simp <;> ring

/-- A revolved cubic contains exactly what the cubic contains, in terms of the actual distance from the axis, even though
the kernel takes no square root. It contains no more: the points where the profile's `X` is negative, behind the point
where the cubic crosses itself, are outside even where its polynomial is nonpositive. -/
theorem lathe_spec {c a : P3} {o v w : Surd × Surd} {b : Surd} (ha : a.Fit) (o1 : o.1.Fit) (o2 : o.2.Fit) (v1 : v.1.Fit)
    (v2 : v.2.Fit) (w1 : w.1.Fit) (w2 : w.2.Fit) (p : V3 ℝ) :
    (Surf.lathe c a o v w b).sideAt p =
      let (ρ, h) := V3.aside a (p - c.real)
      let K := (1 / (v.1 * w.2 - v.2 * w.1)).val
      let X := K * (w.2.val * (ρ - o.1.val) - w.1.val * (h - o.2.val))
      let Y := K * (v.1.val * (h - o.2.val) - v.2.val * (ρ - o.1.val))
      if X < 0 then 1 else SignType.sign (Y * Y - X * ((X + b.val) * (X + b.val))) := by
  have n := aside_sq ha (p - c.real)
  have sl : ∀ x : ℝ, SignType.sign x < 0 ↔ x < 0 := fun x => by
    rcases lt_trichotomy x 0 with l | rfl | l
    · simp [sign_neg l, l]
    · simp
    · simp [sign_pos l, not_lt.2 l.le]
  change (let t := Surf.lathed a o v w b (p - V3.of c)
    if Surf.spunSide (SignType.sign t.2.2.2.1) (SignType.sign t.2.2.2.2) (SignType.sign (t.2.2.2.2 * t.2.2.2.2 - t.2.2.2.1 * t.2.2.2.1 * t.2.2.1)) < 0
    then 1 else Surf.spunSide (SignType.sign t.1) (SignType.sign t.2.1) (SignType.sign (t.2.1 * t.2.1 - t.1 * t.1 * t.2.2.1))) = _
  rw [lathed_real ha o1 o2 v1 v2 w1 w2, of_real]
  rw [V3.aside]
  dsimp only
  generalize (1 / a.dot a).val * a.real.dot (p - c.real) = h at n ⊢
  generalize (p - c.real).dot (p - c.real) - (a.dot a).val * (h * h) = r2 at n ⊢
  generalize (1 / (v.1 * w.2 - v.2 * w.1)).val = K
  obtain ⟨ρ, ρ0, rfl⟩ : ∃ ρ, 0 ≤ ρ ∧ r2 = ρ * ρ := ⟨√r2, Real.sqrt_nonneg _, (Real.mul_self_sqrt n).symm⟩
  rw [show (lathR h (ρ * ρ) K o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val).2.2.1 = ρ * ρ from rfl, spunSide_spec n,
    spunSide_spec n, Real.sqrt_mul_self ρ0]
  have kx : (lathR h (ρ * ρ) K o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val).2.2.2.1 * ρ +
      (lathR h (ρ * ρ) K o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val).2.2.2.2 =
      K * (w.2.val * (ρ - o.1.val) - w.1.val * (h - o.2.val)) := by simp only [lathR]; ring
  have kf : (lathR h (ρ * ρ) K o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val).1 * ρ +
      (lathR h (ρ * ρ) K o.1.val o.2.val v.1.val v.2.val w.1.val w.2.val b.val).2.1 =
      K * (v.1.val * (h - o.2.val) - v.2.val * (ρ - o.1.val)) * (K * (v.1.val * (h - o.2.val) - v.2.val * (ρ - o.1.val))) -
        K * (w.2.val * (ρ - o.1.val) - w.1.val * (h - o.2.val)) *
          ((K * (w.2.val * (ρ - o.1.val) - w.1.val * (h - o.2.val)) + b.val) *
            (K * (w.2.val * (ρ - o.1.val) - w.1.val * (h - o.2.val)) + b.val)) := by simp only [lathR]; ring
  simp only [kx, kf, sl]

/-- A surface mapped by a frame puts each mapped point on the same side as the original point. -/
theorem placed_spec {s : Surf} (hs : s.Fit) {o i j k : P3} {l2 l : Surd} (ho : o.Fit) (hi : i.Fit) (hj : j.Fit)
    (hk : k.Fit) (h2 : l2.Fit) (hl : l.Fit) (f : Frame i.real j.real k.real l2.val) (ll : l.val = √l2.val) (pos : 0 < l2.val)
    (p : V3 ℝ) : (s.placed o i j k l2 l).sideAt (o.real + V3.way i.real j.real k.real p) = s.sideAt p := by
  have W := fun {a : P3} (h : a.Fit) => real_way hi hj hk h
  have F := fun {a : P3} (h : a.Fit) => fit_way hi hj hk h
  have A := fun {a : P3} (h : a.Fit) => (real_add o (V3.way i j k a)).trans (congrArg _ (W h))
  have dd := fun {a b : P3} (h : a.Fit) (m : b.Fit) => (real_dot (F h) (F m)).trans (by rw [W h, W m, f.dot, ← real_dot h m])
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => Surd.val_mul h.real k.real
  have l0 : 0 < l.val := ll ▸ Real.sqrt_pos.2 pos
  have l22 : l.val * l.val = l2.val := by rw [ll, Real.mul_self_sqrt pos.le]
  have n0 := pos.ne'
  have shared : ∀ {c u w m : P3}, c.Fit → u.Fit → w.Fit → m.Fit →
      Surf.shares (α := ℝ) (V3.way i j k u) (V3.way i j k w) (V3.way i j k m) (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        Surf.shares u w m (p - c.real) := by
    intro c u w m hc hu hw hm
    -- The triple product of three mapped vectors is the original one times the frame's own. The latter is nonzero.
    have vol : ∀ a b v : V3 ℝ, ((V3.way i.real j.real k.real a).cross (V3.way i.real j.real k.real b)).dot (V3.way i.real j.real k.real v) =
        (i.real.cross j.real).dot k.real * (a.cross b).dot v := by
      intro a b v
      simp only [V3.dot, V3.cross, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring
    have whole : (i.real.cross j.real).dot k.real ≠ 0 := by
      have q : (i.real.cross j.real).dot k.real ^ 2 = l2.val ^ 3 := by
        have ii := f.ii; have jj := f.jj; have kk := f.kk; have ij := f.ij; have jk := f.jk; have ki := f.ki
        have gram : (i.real.cross j.real).dot k.real ^ 2 = i.real.dot i.real * (j.real.dot j.real * k.real.dot k.real - j.real.dot k.real ^ 2) -
            i.real.dot j.real * (i.real.dot j.real * k.real.dot k.real - j.real.dot k.real * k.real.dot i.real) +
            k.real.dot i.real * (i.real.dot j.real * j.real.dot k.real - j.real.dot j.real * k.real.dot i.real) := by
          simp only [V3.dot, V3.cross]; ring
        rw [gram, ii, jj, kk, ij, jk, ki]; ring
      intro z; rw [z] at q; exact pow_ne_zero 3 n0 (by rw [← q]; ring)
    have share : ∀ {a b : P3}, a.Fit → b.Fit → ((1 / (V3.way i j k u).dot ((V3.way i j k w).cross (V3.way i j k m))).val *
        ((V3.way i j k a).cross (V3.way i j k b)).real.dot (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real)) =
        (1 / u.dot (w.cross m)).val * (a.cross b).real.dot (p - c.real) := by
      intro a b ha hb
      rw [A hc, way_sub, real_cross (F ha) (F hb), W ha, W hb, vol, val_inv (fit_dot (F hu) (fit_cross (F hw) (F hm))),
        val_inv (fit_dot hu (fit_cross hw hm)), real_dot (F hu) (fit_cross (F hw) (F hm)), real_dot hu (fit_cross hw hm), real_cross (F hw) (F hm),
        real_cross hw hm, real_cross ha hb, W hu, W hw, W hm, dot_comm _ ((V3.way _ _ _ _).cross _), vol, dot_comm u.real]
      rcases eq_or_ne ((w.real.cross m.real).dot u.real) 0 with z | z
      · rw [z]; simp
      · field_simp
    exact Prod.ext (share hw hm) (Prod.ext (share hm hu) (share hu hw))
  -- We compute the coordinates of a point along two directions.
  have evenly : ∀ {c u w : P3}, c.Fit → u.Fit → w.Fit →
      Surf.flat (α := ℝ) (V3.way i j k u) (V3.way i j k w) (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        Surf.flat u w (p - c.real) := by
    intro c u w hc hu hw
    -- We write the coordinate along each semi-axis in terms of dot products alone.
    have g : ∀ {u w : P3} {v : V3 ℝ}, u.Fit → w.Fit →
        (1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot v =
          (w.real.dot w.real * u.real.dot v - w.real.dot u.real * w.real.dot v) /
            (w.real.dot w.real * u.real.dot u.real - w.real.dot u.real * w.real.dot u.real) := by
      intro u w v hu hw
      have c1 := fit_cross hu hw; have c2 := fit_cross hw c1
      rw [val_inv (fit_dot hu c2), real_dot hu c2, real_cross hw c1, real_cross hu hw, dot_comm u.real, cross_dot, cross_dot]; ring
    have g' : ∀ {u w : P3} {v : V3 ℝ}, u.Fit → w.Fit →
        (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot v =
          (u.real.dot u.real * w.real.dot v - u.real.dot w.real * u.real.dot v) /
            (u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real) := by
      intro u w v hu hw
      have c1 := fit_cross hu hw; have c2 := fit_cross c1 hu
      rw [val_inv (fit_dot hw c2), real_dot hw c2, real_cross c1 hu, real_cross hu hw, dot_comm w.real, cross_dot', cross_dot']; ring
    have q : ∀ x y : ℝ, (l2.val * l2.val * x) / (l2.val * l2.val * y) = x / y := fun x y =>
      mul_div_mul_left _ _ (mul_ne_zero n0 n0)
    refine Prod.ext ?_ ?_
    · change (1 / _ : Surd).val * V3.dot (V3.real _) _ = (1 / _ : Surd).val * V3.dot (V3.real _) _
      rw [A hc, way_sub, g hu hw, g (F hu) (F hw), W hu, W hw]
      simp only [f.dot]
      rw [← q (w.real.dot w.real * u.real.dot (p - c.real) - _)]
      ring_nf
    · change (1 / _ : Surd).val * V3.dot (V3.real _) _ = (1 / _ : Surd).val * V3.dot (V3.real _) _
      rw [A hc, way_sub, g' hu hw, g' (F hu) (F hw), W hu, W hw]
      simp only [f.dot]
      rw [← q (u.real.dot u.real * w.real.dot (p - c.real) - _)]
      ring_nf
  cases s with
  | plane n d =>
    have e : ((Surf.plane n d).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        l2.val * (Surf.plane n d).poly p := by
      change (V3.way i j k n).real.dot _ - (d * l2 + (V3.way i j k n).dot o).val = l2.val * (n.real.dot p - d.val)
      rw [dot_add, Surd.val_add, m hs.2 h2, real_dot (F hs.1) ho, W hs.1, f.dot]; ring
    change SignType.sign _ = SignType.sign _
    rw [e, sign_scaled pos]
  | sphere c r2 =>
    have e : ((Surf.sphere c r2).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        l2.val * (Surf.sphere c r2).poly p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) - (r2 * l2).val = l2.val * (V3.dot (p - c.real) (p - c.real) - r2.val)
      rw [A hs.1, way_sub, f.dot, m hs.2 h2]; ring
    change SignType.sign _ = SignType.sign _
    rw [e, sign_scaled pos]
  | cyl c a r2 =>
    have e : ((Surf.cyl c a r2).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        l2.val * (Surf.cyl c a r2).poly p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) - (1 / (V3.way i j k a).dot (V3.way i j k a)).val *
        ((V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real) * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real)) - (r2 * l2).val =
        l2.val * (V3.dot (p - c.real) (p - c.real) - (1 / a.dot a).val * (a.real.dot (p - c.real) * a.real.dot (p - c.real)) - r2.val)
      rw [A hs.1, way_sub, W hs.2.1, f.dot, f.dot, m hs.2.2 h2, val_inv (fit_dot (F hs.2.1) (F hs.2.1)), dd hs.2.1 hs.2.1,
        val_inv (fit_dot hs.2.1 hs.2.1)]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp; ring
      · field_simp
    change SignType.sign _ = SignType.sign _
    rw [e, sign_scaled pos]
  | cone c a k2 =>
    have one : (1 : Surd).Fit := Surd.fit_ofRat 1
    have g := (Surd.add_fit one hs.2.2).1
    have h : (V3.of (V3.way i j k a) : V3 ℝ).dot (o.real + V3.way i.real j.real k.real p - V3.of (o + V3.way i j k c)) =
        l2.val * (V3.of a : V3 ℝ).dot (p - V3.of c) := by
      rw [of_real, of_real, A hs.1, way_sub, W hs.2.1, f.dot]; rfl
    have e : ((Surf.cone c a k2).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        l2.val * (Surf.cone c a k2).poly p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) - ((1 + k2) / (V3.way i j k a).dot (V3.way i j k a)).val *
        ((V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real) * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real)) =
        l2.val * (V3.dot (p - c.real) (p - c.real) - ((1 + k2) / a.dot a).val * (a.real.dot (p - c.real) * a.real.dot (p - c.real)))
      rw [A hs.1, way_sub, W hs.2.1, f.dot, f.dot, (Surd.div_spec g (fit_dot (F hs.2.1) (F hs.2.1))).2, dd hs.2.1 hs.2.1,
        (Surd.div_spec g (fit_dot hs.2.1 hs.2.1)).2]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp
      · field_simp
    change (if (V3.of (V3.way i j k a) : V3 ℝ).dot (_ - V3.of (o + V3.way i j k c)) < 0 then (1 : SignType) else SignType.sign _) =
      if (V3.of a : V3 ℝ).dot (p - V3.of c) < 0 then 1 else SignType.sign _
    rw [h, e, sign_scaled pos]
    simp only [mul_neg_iff, pos, pos.not_gt, true_and, false_and, or_false]
  | torus c a R r =>
    have four : (4 : Surd).Fit := Surd.fit_ofRat 4
    have Rl := Surd.mul_fit hs.2.2.1 hl
    have rl := Surd.mul_fit hs.2.2.2 hl
    have q := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => (Surd.val_sub (x * x) (y * y)).trans (by rw [m h h, m k k])
    have b1 : ((R * l) * (R * l) - (r * l) * (r * l)).val = l2.val * (R * R - r * r).val := by
      rw [q Rl.1 rl.1, q hs.2.2.1 hs.2.2.2, m hs.2.2.1 hl, m hs.2.2.2 hl, ← l22]; ring
    have b2 : (4 * (R * l) * (R * l)).val = l2.val * (4 * R * R).val := by
      rw [m (Surd.mul_fit four Rl.1).1 Rl.1, m four Rl.1, m (Surd.mul_fit four hs.2.2.1).1 hs.2.2.1, m four hs.2.2.1,
        m hs.2.2.1 hl, ← l22]; ring
    have t : Surf.twice (o + V3.way i j k c) (R * l) (r * l) (o.real + V3.way i.real j.real k.real p) =
        l2.val * Surf.twice c R r p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) + ((R * l) * (R * l) - (r * l) * (r * l)).val =
        l2.val * (V3.dot (p - c.real) (p - c.real) + (R * R - r * r).val)
      rw [A hs.1, way_sub, f.dot, b1]; ring
    have e : ((Surf.torus c a R r).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        (l2.val * l2.val) * (Surf.torus c a R r).poly p := by
      change (V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) + ((R * l) * (R * l) - (r * l) * (r * l)).val) *
          (V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) + ((R * l) * (R * l) - (r * l) * (r * l)).val) -
          (4 * (R * l) * (R * l)).val * (V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) -
            (1 / (V3.way i j k a).dot (V3.way i j k a)).val *
            ((V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real) * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real))) =
        (l2.val * l2.val) * ((V3.dot (p - c.real) (p - c.real) + (R * R - r * r).val) * (V3.dot (p - c.real) (p - c.real) + (R * R - r * r).val) -
          (4 * R * R).val * (V3.dot (p - c.real) (p - c.real) - (1 / a.dot a).val * (a.real.dot (p - c.real) * a.real.dot (p - c.real))))
      rw [A hs.1, way_sub, W hs.2.1, f.dot, f.dot, b1, b2, val_inv (fit_dot (F hs.2.1) (F hs.2.1)), dd hs.2.1 hs.2.1,
        val_inv (fit_dot hs.2.1 hs.2.1)]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp; ring
      · field_simp
    have R0 : (R * l).val < 0 ↔ R.val < 0 := by
      rw [m hs.2.2.1 hl]; simp only [mul_neg_iff, l0, l0.not_gt, and_true, and_false, false_or]
    have k1 : Surf.twice (o + V3.way i j k c) (R * l) (r * l) (o.real + V3.way i.real j.real k.real p) < 0 ↔ Surf.twice c R r p < 0 := by
      rw [t]; simp only [mul_neg_iff, pos, pos.not_gt, true_and, false_and, or_false]
    have k2 : Surf.twice (o + V3.way i j k c) (R * l) (r * l) (o.real + V3.way i.real j.real k.real p) = 0 ↔ Surf.twice c R r p = 0 := by
      rw [t, mul_eq_zero]; simp only [n0, false_or]
    have v : SignType.sign ((Surf.torus (o + V3.way i j k c) (V3.way i j k a) (R * l) (r * l)).poly (o.real + V3.way i.real j.real k.real p)) =
        SignType.sign ((Surf.torus c a R r).poly p) := by
      refine Eq.trans ?_ (sign_scaled (mul_pos pos pos)); exact congrArg _ e
    simp only [Surf.placed, Surf.sideAt, R0, k1, k2, v]
  | quad c a x y z =>
    have aa := fit_dot hs.2.1 hs.2.1
    have aw := fit_dot (F hs.2.1) (F hs.2.1)
    have e : ((Surf.quad c a x y z).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) =
        l2.val * (Surf.quad c a x y z).poly p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) - ((V3.way i j k a).dot (V3.way i j k a) + z * l2).val *
          (((1 / (V3.way i j k a).dot (V3.way i j k a)).val * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real)) *
            ((1 / (V3.way i j k a).dot (V3.way i j k a)).val * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real))) -
          (y * l2).val * ((1 / (V3.way i j k a).dot (V3.way i j k a)).val * (V3.way i j k a).real.dot (_ - (o + V3.way i j k c).real)) - (x * l2).val =
        l2.val * (V3.dot (p - c.real) (p - c.real) - (a.dot a + z).val * (((1 / a.dot a).val * a.real.dot (p - c.real)) * ((1 / a.dot a).val * a.real.dot (p - c.real))) -
          y.val * ((1 / a.dot a).val * a.real.dot (p - c.real)) - x.val)
      rw [A hs.1, way_sub, W hs.2.1, f.dot, f.dot, Surd.val_add, Surd.val_add, m hs.2.2.1 h2, m hs.2.2.2.1 h2, m hs.2.2.2.2 h2,
        val_inv aw, dd hs.2.1 hs.2.1, val_inv aa]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp; ring
      · field_simp
    change SignType.sign _ = SignType.sign _
    rw [e, sign_scaled pos]
  | tube c u w =>
    have x0 := fit_cross hs.2.1 hs.2.2
    have x1 := fit_cross (F hs.2.1) (F hs.2.2)
    -- We write the coordinate along each semi-axis in terms of dot products alone.
    have g : ∀ {u w : P3} {v : V3 ℝ}, u.Fit → w.Fit →
        (1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot v =
          (w.real.dot w.real * u.real.dot v - w.real.dot u.real * w.real.dot v) /
            (w.real.dot w.real * u.real.dot u.real - w.real.dot u.real * w.real.dot u.real) := by
      intro u w v hu hw
      have c1 := fit_cross hu hw; have c2 := fit_cross hw c1
      rw [val_inv (fit_dot hu c2), real_dot hu c2, real_cross hw c1, real_cross hu hw, dot_comm u.real, cross_dot, cross_dot]; ring
    have g' : ∀ {u w : P3} {v : V3 ℝ}, u.Fit → w.Fit →
        (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot v =
          (u.real.dot u.real * w.real.dot v - u.real.dot w.real * u.real.dot v) /
            (u.real.dot u.real * w.real.dot w.real - u.real.dot w.real * u.real.dot w.real) := by
      intro u w v hu hw
      have c1 := fit_cross hu hw; have c2 := fit_cross c1 hu
      rw [val_inv (fit_dot hw c2), real_dot hw c2, real_cross c1 hu, real_cross hu hw, dot_comm w.real, cross_dot', cross_dot']; ring
    have q : ∀ x y : ℝ, (l2.val * l2.val * x) / (l2.val * l2.val * y) = x / y := fun x y =>
      mul_div_mul_left _ _ (mul_ne_zero n0 n0)
    have e : ((Surf.tube c u w).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) = (Surf.tube c u w).poly p := by
      have one : ∀ {u w : P3}, u.Fit → w.Fit → ∀ q : V3 ℝ, (Surf.tube c u w).poly q = (Surf.tube c u w).poly q := fun _ _ _ => rfl
      change ((1 / (V3.way i j k u).dot ((V3.way i j k w).cross ((V3.way i j k u).cross (V3.way i j k w)))).val *
            ((V3.way i j k w).cross ((V3.way i j k u).cross (V3.way i j k w))).real.dot (_ - (o + V3.way i j k c).real)) *
          ((1 / (V3.way i j k u).dot ((V3.way i j k w).cross ((V3.way i j k u).cross (V3.way i j k w)))).val *
            ((V3.way i j k w).cross ((V3.way i j k u).cross (V3.way i j k w))).real.dot (_ - (o + V3.way i j k c).real)) +
          ((1 / (V3.way i j k w).dot (((V3.way i j k u).cross (V3.way i j k w)).cross (V3.way i j k u))).val *
            (((V3.way i j k u).cross (V3.way i j k w)).cross (V3.way i j k u)).real.dot (_ - (o + V3.way i j k c).real)) *
          ((1 / (V3.way i j k w).dot (((V3.way i j k u).cross (V3.way i j k w)).cross (V3.way i j k u))).val *
            (((V3.way i j k u).cross (V3.way i j k w)).cross (V3.way i j k u)).real.dot (_ - (o + V3.way i j k c).real)) - (1 : Surd).val =
        ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) *
          ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) +
          ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) *
          ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) - (1 : Surd).val
      rw [A hs.1, way_sub, g hs.2.1 hs.2.2, g' hs.2.1 hs.2.2, g (F hs.2.1) (F hs.2.2), g' (F hs.2.1) (F hs.2.2), W hs.2.1, W hs.2.2]
      simp only [f.dot]
      rw [← q (w.real.dot w.real * u.real.dot (p - c.real) - _), ← q (u.real.dot u.real * w.real.dot (p - c.real) - _)]
      ring_nf
    change SignType.sign _ = SignType.sign _
    rw [e]
  | trough c u w =>
    have e : ∀ q : V3 ℝ, ∀ c u w : P3, (Surf.trough c u w).poly q =
        (Surf.flat u w (q - c.real) : ℝ × ℝ).1 * (Surf.flat u w (q - c.real) : ℝ × ℝ).1 - (Surf.flat u w (q - c.real) : ℝ × ℝ).2 := fun _ _ _ _ => rfl
    change SignType.sign _ = SignType.sign _
    simp only [Surf.placed, of_real]
    rw [e, e, evenly hs.1 hs.2.1 hs.2.2]
  | wall c v w b =>
    have e : ∀ (q : V3 ℝ) (c v w : P3), (Surf.wall c v w b).sideAt q = (fun x : ℝ × ℝ => if x.1 < 0 then (1 : SignType) else
        SignType.sign (x.2 * x.2 - x.1 * ((x.1 + b.val) * (x.1 + b.val)))) (Surf.flat v w (q - c.real)) := fun _ _ _ _ => rfl
    simp only [Surf.placed, of_real]
    rw [e, e, evenly hs.1 hs.2.1 hs.2.2.1]
  | horn c u w m =>
    have e : ((Surf.horn c u w m).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) = (Surf.horn c u w m).poly p := by
      simp only [Surf.placed, Surf.poly, of_real]; rw [shared hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
    change SignType.sign _ = SignType.sign _
    rw [e]
  | egg c u v w =>
    have g : ∀ {u : P3}, u.Fit → (1 / (V3.way i j k u).dot (V3.way i j k u)).val *
        (V3.way i j k u).real.dot (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        (1 / u.dot u).val * u.real.dot (p - c.real) := by
      intro u hu
      rw [A hs.1, way_sub, W hu, f.dot, val_inv (fit_dot (F hu) (F hu)), dd hu hu, val_inv (fit_dot hu hu)]
      rcases eq_or_ne (u.dot u).val 0 with z | z
      · rw [z]; simp
      · field_simp
    have e : ((Surf.egg c u v w).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) = (Surf.egg c u v w).poly p := by
      have a1 := g hs.2.1; have a2 := g hs.2.2.1; have a3 := g hs.2.2.2
      simp only [Surf.placed, Surf.poly, of_real]
      simp only [Arith.of] at a1 a2 a3 ⊢
      rw [a1, a2, a3]
    change SignType.sign _ = SignType.sign _
    rw [e]
  | spun c a q =>
    obtain ⟨hc, ha, q1, q2, q3, q4, q5, q6⟩ := hs
    let d : V3 ℝ := p - c.real
    let t := Surf.turning a q d
    let t' := Surf.turning (V3.way i j k a) ⟨q.xx, q.xy * l, q.yy * l2, q.x * l, q.y * l2, q.o * l2⟩ (V3.way i.real j.real k.real d)
    have b0 : (1 / (V3.way i j k a).dot (V3.way i j k a)).val * (V3.way i j k a).real.dot (V3.way i.real j.real k.real d) =
        (1 / a.dot a).val * a.real.dot d := by
      rw [W ha, f.dot, val_inv (fit_dot (F ha) (F ha)), dd ha ha, val_inv (fit_dot ha ha)]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp
      · field_simp
    have b : (Arith.of (1 / (V3.way i j k a).dot (V3.way i j k a)) : ℝ) * (V3.of (V3.way i j k a)).dot (V3.way i.real j.real k.real d) =
        Arith.of (1 / a.dot a) * (V3.of a).dot d := b0
    have r : t'.2.2 = l2.val * t.2.2 := by
      change V3.dot _ _ - ((V3.way i j k a).dot (V3.way i j k a)).val * (_ * _) = l2.val * (V3.dot d d - (a.dot a).val * (_ * _))
      rw [b, f.dot, dd ha ha]; ring
    have x : t'.1 = l.val * t.1 := by
      change (q.xy * l).val * (_ * _) + (q.x * l).val = l.val * (q.xy.val * (_ * _) + q.x.val)
      rw [b, m q2 hl, m q4 hl]; ring
    have y : t'.2.1 = l2.val * t.2.1 := by
      change q.xx.val * t'.2.2 + (q.yy * l2).val * (_ * _) + (q.y * l2).val * _ + (q.o * l2).val =
        l2.val * (q.xx.val * t.2.2 + q.yy.val * (_ * _) + q.y.val * _ + q.o.val)
      rw [r, b, m q3 h2, m q5 h2, m q6 h2]; ring
    have v : t'.2.1 * t'.2.1 - t'.1 * t'.1 * t'.2.2 = (l2.val * l2.val) * (t.2.1 * t.2.1 - t.1 * t.1 * t.2.2) := by
      rw [x, y, r]; linear_combination (-(t.1 * t.1 * t.2.2 * l2.val)) * l22
    have e : (o.real + V3.way i.real j.real k.real p : V3 ℝ) - V3.of (o + V3.way i j k c) = V3.way i.real j.real k.real d := by
      rw [of_real, A hc, way_sub]
    simp only [Surf.sideAt, Surf.placed, Surf.poly, e]
    change Surf.spunSide (SignType.sign t'.1) (SignType.sign t'.2.1) (SignType.sign (t'.2.1 * t'.2.1 - t'.1 * t'.1 * t'.2.2)) =
      Surf.spunSide (SignType.sign t.1) (SignType.sign t.2.1) (SignType.sign (t.2.1 * t.2.1 - t.1 * t.1 * t.2.2))
    rw [v, x, y, sign_scaled l0, sign_scaled pos, sign_scaled (mul_pos pos pos)]
  | lathe c a q v w b =>
    obtain ⟨hc, ha, ⟨o1, o2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩, hb⟩ := hs
    let d : V3 ℝ := p - c.real
    have b0 : (1 / (V3.way i j k a).dot (V3.way i j k a)).val * (V3.way i j k a).real.dot (V3.way i.real j.real k.real d) =
        (1 / a.dot a).val * a.real.dot d := by
      rw [W ha, f.dot, val_inv (fit_dot (F ha) (F ha)), dd ha ha, val_inv (fit_dot ha ha)]
      rcases eq_or_ne (a.dot a).val 0 with z | z
      · rw [z]; simp
      · field_simp
    have r : V3.dot (V3.way i.real j.real k.real d) (V3.way i.real j.real k.real d) - ((V3.way i j k a).dot (V3.way i j k a)).val *
        (((1 / a.dot a).val * a.real.dot d) * ((1 / a.dot a).val * a.real.dot d)) =
        l.val * l.val * (d.dot d - (a.dot a).val * (((1 / a.dot a).val * a.real.dot d) * ((1 / a.dot a).val * a.real.dot d))) := by
      rw [f.dot, dd ha ha, l22]; ring
    have kl : (1 / (v.1 * l * w.2 - v.2 * (w.1 * l))).val = (1 / (v.1 * w.2 - v.2 * w.1)).val * (1 / l.val) := by
      rw [val_inv (by surd_fit), val_inv (by surd_fit), Surd.val_sub, Surd.val_sub, m (by surd_fit) w2, m v1 hl, m v2 (by surd_fit),
        m w1 hl, m v1 w2, m v2 w1, one_div_mul_one_div, show v.1.val * l.val * w.2.val - v.2.val * (w.1.val * l.val) =
          (v.1.val * w.2.val - v.2.val * w.1.val) * l.val by ring]
    have e : (o.real + V3.way i.real j.real k.real p : V3 ℝ) - V3.of (o + V3.way i j k c) = V3.way i.real j.real k.real d := by
      rw [of_real, A hc, way_sub]
    simp only [Surf.sideAt, Surf.placed, Surf.poly, e]
    rw [lathed_real (o := (q.1 * l, q.2)) (v := (v.1 * l, v.2)) (w := (w.1 * l, w.2)) (F ha) (Surd.mul_fit o1 hl).1 o2 (Surd.mul_fit v1 hl).1 v2
      (Surd.mul_fit w1 hl).1 w2, lathed_real ha o1 o2 v1 v2 w1 w2, b0, r, kl, m o1 hl,
      m v1 hl, m w1 hl, lathR_scaled l0, of_real c]
    generalize lathR _ _ _ _ _ _ _ _ _ _ = t
    have r2 := mul_pos l0 l0
    have il := one_div_pos.2 l0
    have v : t.2.1 * t.2.1 - 1 / l.val * t.1 * (1 / l.val * t.1) * (l.val * l.val * t.2.2.1) = t.2.1 * t.2.1 - t.1 * t.1 * t.2.2.1 := by
      field_simp
    have x : t.2.2.2.2 * t.2.2.2.2 - 1 / l.val * t.2.2.2.1 * (1 / l.val * t.2.2.2.1) * (l.val * l.val * t.2.2.1) =
        t.2.2.2.2 * t.2.2.2.2 - t.2.2.2.1 * t.2.2.2.1 * t.2.2.1 := by
      field_simp
    dsimp only
    rw [v, x, sign_scaled il, sign_scaled il]
  | bead c u w a outer =>
    have g : ∀ {u : P3}, u.Fit → (1 / (V3.way i j k u).dot (V3.way i j k u)).val *
        (V3.way i j k u).real.dot (V3.way i.real j.real k.real (p - c.real)) = (1 / u.dot u).val * u.real.dot (p - c.real) := by
      intro u hu
      rw [W hu, f.dot, val_inv (fit_dot (F hu) (F hu)), dd hu hu, val_inv (fit_dot hu hu)]
      rcases eq_or_ne (u.dot u).val 0 with z | z
      · rw [z]; simp
      · field_simp
    obtain ⟨hc, hu, hw, ha⟩ := hs
    have q := fun {a b : P3} (ha : a.Fit) (hb : b.Fit) => (Surd.div_spec (fit_dot ha ha) (fit_dot hb hb)).1
    have ratio : ((V3.way i j k w).dot (V3.way i j k w) / (V3.way i j k u).dot (V3.way i j k u)).val = (w.dot w / u.dot u).val := by
      rw [(Surd.div_spec (fit_dot (F hw) (F hw)) (fit_dot (F hu) (F hu))).2, (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).2,
        dd hw hw, dd hu hu, mul_div_mul_left _ _ n0]
    have e : Surf.beaded (V3.way i j k u) (V3.way i j k w) (V3.way i j k a) (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        Surf.beaded u w a (p - c.real) := by
      have a1 := g hu; have a2 := g hw; have a3 := g ha
      rw [A hc, way_sub]
      have wide : ((V3.way i j k a).dot (V3.way i j k a) / (V3.way i j k u).dot (V3.way i j k u)).val = (a.dot a / u.dot u).val := by
        rw [(Surd.div_spec (fit_dot (F ha) (F ha)) (fit_dot (F hu) (F hu))).2, (Surd.div_spec (fit_dot ha ha) (fit_dot hu hu)).2,
          dd ha ha, dd hu hu, mul_div_mul_left _ _ n0]
      simp only [Surf.beaded, of_real]
      simp only [Arith.of] at a1 a2 a3 ⊢
      rw [a1, a2, a3]
      exact rolled_same (q (F hw) (F hu)) (q hw hu) ratio (q (F ha) (F hu)) (q ha hu) wide
    simp only [Surf.sideAt, Surf.placed, of_real, e]
  | eave c u w a =>
    have g : ∀ {u : P3}, u.Fit → (1 / (V3.way i j k u).dot (V3.way i j k u)).val *
        (V3.way i j k u).real.dot (V3.way i.real j.real k.real (p - c.real)) = (1 / u.dot u).val * u.real.dot (p - c.real) := by
      intro u hu
      rw [W hu, f.dot, val_inv (fit_dot (F hu) (F hu)), dd hu hu, val_inv (fit_dot hu hu)]
      rcases eq_or_ne (u.dot u).val 0 with z | z
      · rw [z]; simp
      · field_simp
    obtain ⟨hc, hu, hw, ha⟩ := hs
    have q := fun {a b : P3} (ha : a.Fit) (hb : b.Fit) => (Surd.div_spec (fit_dot ha ha) (fit_dot hb hb)).1
    have ratio : ((V3.way i j k w).dot (V3.way i j k w) / (V3.way i j k u).dot (V3.way i j k u)).val = (w.dot w / u.dot u).val := by
      rw [(Surd.div_spec (fit_dot (F hw) (F hw)) (fit_dot (F hu) (F hu))).2, (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).2,
        dd hw hw, dd hu hu, mul_div_mul_left _ _ n0]
    have e : Surf.eaved (V3.way i j k u) (V3.way i j k w) (V3.way i j k a) (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        Surf.eaved u w a (p - c.real) := by
      have a1 := g hu; have a2 := g hw; have a3 := g ha
      rw [A hc, way_sub]
      simp only [Surf.eaved, of_real]
      simp only [Arith.of] at a1 a2 a3 ⊢
      rw [a1, a2, a3, parallel_same (α := ℝ) id (q (F hw) (F hu)) (q hw hu) ratio]
    simp only [Surf.sideAt, Surf.placed, of_real, e]
  | plate c u w s =>
    have g : ∀ {u : P3}, u.Fit → (1 / (V3.way i j k u).dot (V3.way i j k u)).val *
        (V3.way i j k u).real.dot (V3.way i.real j.real k.real (p - c.real)) = (1 / u.dot u).val * u.real.dot (p - c.real) := by
      intro u hu
      rw [W hu, f.dot, val_inv (fit_dot (F hu) (F hu)), dd hu hu, val_inv (fit_dot hu hu)]
      rcases eq_or_ne (u.dot u).val 0 with z | z
      · rw [z]; simp
      · field_simp
    obtain ⟨hc, hu, hw, h4⟩ := hs
    have q := fun {a b : P3} (ha : a.Fit) (hb : b.Fit) => (Surd.div_spec (fit_dot ha ha) (fit_dot hb hb)).1
    have ratio : ((V3.way i j k w).dot (V3.way i j k w) / (V3.way i j k u).dot (V3.way i j k u)).val = (w.dot w / u.dot u).val := by
      rw [(Surd.div_spec (fit_dot (F hw) (F hw)) (fit_dot (F hu) (F hu))).2, (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).2,
        dd hw hw, dd hu hu, mul_div_mul_left _ _ n0]
    -- We take the squared height as a ratio to that of the semi-axis.
    have vol : ∀ a b v : V3 ℝ, ((V3.way i.real j.real k.real a).cross (V3.way i.real j.real k.real b)).dot (V3.way i.real j.real k.real v) =
        (i.real.cross j.real).dot k.real * (a.cross b).dot v := by
      intro a b v
      simp only [V3.dot, V3.cross, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring
    have whole : (i.real.cross j.real).dot k.real ^ 2 = l2.val ^ 3 := by
      have ii := f.ii; have jj := f.jj; have kk := f.kk; have ij := f.ij; have jk := f.jk; have ki := f.ki
      have gram : (i.real.cross j.real).dot k.real ^ 2 = i.real.dot i.real * (j.real.dot j.real * k.real.dot k.real - j.real.dot k.real ^ 2) -
          i.real.dot j.real * (i.real.dot j.real * k.real.dot k.real - j.real.dot k.real * k.real.dot i.real) +
          k.real.dot i.real * (i.real.dot j.real * j.real.dot k.real - j.real.dot j.real * k.real.dot i.real) := by
        simp only [V3.dot, V3.cross]; ring
      rw [gram, ii, jj, kk, ij, jk, ki]; ring
    have sq : ∀ a b : V3 ℝ, (a.cross b).dot (a.cross b) = a.dot a * b.dot b - a.dot b ^ 2 := by
      intro a b; simp only [V3.dot, V3.cross]; ring
    have height : (1 / (((V3.way i j k u).cross (V3.way i j k w)).dot ((V3.way i j k u).cross (V3.way i j k w)) *
          (V3.way i j k u).dot (V3.way i j k u))).val *
        (((V3.way i j k u).cross (V3.way i j k w)).real.dot (V3.way i.real j.real k.real (p - c.real)) *
          ((V3.way i j k u).cross (V3.way i j k w)).real.dot (V3.way i.real j.real k.real (p - c.real))) =
        (1 / ((u.cross w).dot (u.cross w) * u.dot u)).val * ((u.cross w).real.dot (p - c.real) * (u.cross w).real.dot (p - c.real)) := by
      have n := fit_cross hu hw; have n' := fit_cross (F hu) (F hw)
      rw [val_inv (Surd.mul_fit (fit_dot n' n') (fit_dot (F hu) (F hu))).1, val_inv (Surd.mul_fit (fit_dot n n) (fit_dot hu hu)).1,
        m (fit_dot n' n') (fit_dot (F hu) (F hu)), m (fit_dot n n) (fit_dot hu hu), real_dot n' n', real_dot n n, real_cross (F hu) (F hw),
        real_cross hu hw, W hu, W hw, vol, sq, f.dot, f.dot, f.dot, sq, dd hu hu, real_dot hu hu]
      generalize (i.real.cross j.real).dot k.real = v at whole
      generalize (u.real.cross w.real).dot (p - c.real) = x
      generalize u.real.dot u.real = uu
      generalize w.real.dot w.real = ww
      generalize u.real.dot w.real = uw
      have e : (v * x) * (v * x) = l2.val ^ 3 * (x * x) := by rw [← whole]; ring
      rw [e, show (l2.val * uu * (l2.val * ww) - (l2.val * uw) ^ 2) * (l2.val * uu) = l2.val ^ 3 * ((uu * ww - uw ^ 2) * uu) by ring]
      have n3 := pow_ne_zero 3 n0
      rcases eq_or_ne ((uu * ww - uw ^ 2) * uu) 0 with z | z
      · rw [z]; simp
      · field_simp
    have e : Surf.plated (V3.way i j k u) (V3.way i j k w) s (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) =
        Surf.plated u w s (p - c.real) := by
      have a1 := g hu; have a2 := g hw
      rw [A hc, way_sub]
      simp only [Surf.plated, of_real]
      simp only [Arith.of] at a1 a2 ⊢
      rw [a1, a2, height, parallel_same (α := ℝ) id (q (F hw) (F hu)) (q hw hu) ratio]
    simp only [Surf.sideAt, Surf.placed, of_real, e]
  | husk c u v w long s =>
    have g : ∀ {u : P3}, u.Fit → (1 / (V3.way i j k u).dot (V3.way i j k u)).val *
        (V3.way i j k u).real.dot (V3.way i.real j.real k.real (p - c.real)) = (1 / u.dot u).val * u.real.dot (p - c.real) := by
      intro u hu
      rw [W hu, f.dot, val_inv (fit_dot (F hu) (F hu)), dd hu hu, val_inv (fit_dot hu hu)]
      rcases eq_or_ne (u.dot u).val 0 with z | z
      · rw [z]; simp
      · field_simp
    have q : ∀ {a b : P3}, a.Fit → b.Fit → ((V3.way i j k a).dot (V3.way i j k a) / (V3.way i j k b).dot (V3.way i j k b)).val =
        (a.dot a / b.dot b).val := fun {a b} ha hb => by
      rw [(Surd.div_spec (fit_dot (F ha) (F ha)) (fit_dot (F hb) (F hb))).2, (Surd.div_spec (fit_dot ha ha) (fit_dot hb hb)).2,
        dd ha ha, dd hb hb, mul_div_mul_left _ _ n0]
    have e : Surf.husked (V3.way i j k u) (V3.way i j k v) (V3.way i j k w) long s
        (o.real + V3.way i.real j.real k.real p - (o + V3.way i j k c).real) = Surf.husked u v w long s (p - c.real) := by
      have a1 := g hs.2.1; have a2 := g hs.2.2.1; have a3 := g hs.2.2.2.1
      rw [A hs.1, way_sub]
      have r := fun {a b : P3} (ha : a.Fit) (hb : b.Fit) => (Surd.div_spec (fit_dot ha ha) (fit_dot hb hb)).1
      simp only [Surf.husked, of_real]
      simp only [Arith.of] at a1 a2 a3 ⊢
      rw [a1, a2, a3, parallel_same (α := ℝ) id (r (F hs.2.1) (F hs.2.2.2.1)) (r hs.2.1 hs.2.2.2.1) (q hs.2.1 hs.2.2.2.1),
        parallel_same (α := ℝ) id (r (F hs.2.2.2.1) (F hs.2.1)) (r hs.2.2.2.1 hs.2.1) (q hs.2.2.2.1 hs.2.1)]
    simp only [Surf.sideAt, Surf.placed, of_real, e]
  | saddle c u v w =>
    have e : ((Surf.saddle c u v w).placed o i j k l2 l).poly (o.real + V3.way i.real j.real k.real p) = (Surf.saddle c u v w).poly p := by
      simp only [Surf.placed, Surf.poly, of_real]; rw [shared hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
    change SignType.sign _ = SignType.sign _
    rw [e]

end LeanKernel
