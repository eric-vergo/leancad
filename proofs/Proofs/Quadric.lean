import Proofs.Spun

/-!
# Quadrics of revolution from their coefficients

This file proves that the surface `quadricOf` gives for ten coefficients is the quadric they define: its polynomial is
a nonzero multiple of theirs, whether it is a sphere, a cylinder, a cone or another quadric of revolution.

## Main definitions

* `LeanKernel.quadric`: the quadratic polynomial with ten given coefficients, in the order of `squares`.

## Main statements

* `LeanKernel.rank_one`: a symmetric form whose rows are multiples of `n` is its trace times `(n · x)²` over `n · n`.
* `LeanKernel.turn_form`: the polynomial of a quadric of revolution, in terms of its coefficients.
* `LeanKernel.quadricOf_spec`: the polynomial of `quadricOf l` is a nonzero multiple of the polynomial of `l`.

## Tags

quadric, quadric of revolution, sphere, cylinder, cone, quadratic form
-/

namespace LeanKernel
open Surd

/-- `quadric a b c d e f g h i j x` is the quadratic polynomial with the coefficients `a`, ..., `j`, in the order of
`squares`, evaluated at the point `x`. -/
noncomputable def quadric (a b c d e f g h i j : Surd) (x : V3 ℝ) : ℝ :=
  a.val * x.x ^ 2 + b.val * x.y ^ 2 + c.val * x.z ^ 2 + d.val * x.x * x.y + e.val * x.x * x.z + f.val * x.y * x.z +
    g.val * x.x + h.val * x.y + i.val * x.z + j.val

/-- A symmetric quadratic form in three variables, each of whose rows is a multiple of `n`, equals its trace times
`(n · x)²`, divided by `n · n`. -/
theorem rank_one {r11 r22 r33 r12 r13 r23 β1 β2 β3 : ℝ} {n : V3 ℝ} (x : V3 ℝ)
    (e1 : (⟨r11, r12, r13⟩ : V3 ℝ) = n.smul β1) (e2 : (⟨r12, r22, r23⟩ : V3 ℝ) = n.smul β2)
    (e3 : (⟨r13, r23, r33⟩ : V3 ℝ) = n.smul β3) :
    (r11 * x.x ^ 2 + r22 * x.y ^ 2 + r33 * x.z ^ 2 + 2 * r12 * x.x * x.y + 2 * r13 * x.x * x.z + 2 * r23 * x.y * x.z) *
      n.dot n = (r11 + r22 + r33) * n.dot x ^ 2 := by
  simp only [V3.smul, V3.mk.injEq] at e1 e2 e3
  obtain ⟨rfl, rfl, rfl⟩ := e1
  obtain ⟨s12, rfl, rfl⟩ := e2
  obtain ⟨s13, s23, rfl⟩ := e3
  simp only [V3.dot]
  linear_combination ((n.x * n.x + n.y * n.y + n.z * n.z) * x.x * x.y + (n.x * x.x + n.y * x.y + n.z * x.z) *
      (x.x * n.y - x.y * n.x)) * s12 +
    ((n.x * n.x + n.y * n.y + n.z * n.z) * x.x * x.z + (n.x * x.x + n.y * x.y + n.z * x.z) * (x.x * n.z - x.z * n.x)) * s13 +
    ((n.x * n.x + n.y * n.y + n.z * n.z) * x.y * x.z + (n.x * x.x + n.y * x.y + n.z * x.z) * (x.y * n.z - x.z * n.y)) * s23

/-- Let `mid` be the projection of `-o` onto the plane through the origin perpendicular to `n`. Then the polynomial of
the quadric of revolution about the line through `mid` along `n` is the form
`x · x + (m / n · n) (n · x)² + 2 o · x + J`. -/
theorem turn_form {n o x : V3 ℝ} {J m : ℝ} (N : n.dot n ≠ 0) :
    let mid := n.smul (o.dot n / n.dot n) - o
    let H := n.dot (x - mid) / n.dot n
    ((x - mid).dot (x - mid) - n.dot n * H ^ 2) - ((mid.dot mid - J) + -(2 * o.dot n) * H + -(n.dot n * (1 + m)) * H ^ 2) =
      x.dot x + m / n.dot n * n.dot x ^ 2 + 2 * o.dot x + J := by
  intro mid H
  have key : n.dot mid = 0 := by
    have e : n.dot mid = (o.dot n / n.dot n) * n.dot n - o.dot n := by
      simp only [mid]; generalize o.dot n / n.dot n = t; simp only [V3.dot, V3.smul, sub_x, sub_y, sub_z]; ring
    rw [e, div_mul_cancel₀ _ N, sub_self]
  have nm : n.dot (x - mid) = n.dot x := by
    have : n.dot (x - mid) = n.dot x - n.dot mid := by simp only [V3.dot, sub_x, sub_y, sub_z]; ring
    rw [this, key, sub_zero]
  have hH : H = n.dot x / n.dot n := by simp only [H, nm]
  have w : (x - mid).dot (x - mid) = x.dot x - 2 * x.dot mid + mid.dot mid := by
    simp only [V3.dot, sub_x, sub_y, sub_z]; ring
  have xm : x.dot mid = o.dot n / n.dot n * n.dot x - o.dot x := by
    simp only [mid]; generalize o.dot n / n.dot n = t; simp only [V3.dot, V3.smul, sub_x, sub_y, sub_z]; ring
  rw [w, xm, hH]
  field_simp
  ring

theorem ball_form {o x : V3 ℝ} {J : ℝ} :
    (x - (⟨-o.x, -o.y, -o.z⟩ : V3 ℝ)).dot (x - ⟨-o.x, -o.y, -o.z⟩) - (o.dot o - J) = x.dot x + 2 * o.dot x + J := by
  simp only [V3.dot, sub_x, sub_y, sub_z]; ring

/-- The polynomial of the surface `quadricOf` gives for ten coefficients is a nonzero multiple of theirs, whether it is
a sphere, a cylinder, a cone or another quadric of revolution. -/
theorem quadricOf_spec {a b c d e f g h i j : Surd} (fit : ∀ x ∈ [a, b, c, d, e, f, g, h, i, j], x.Fit) {t : Surf}
    (hq : quadricOf [a, b, c, d, e, f, g, h, i, j] = some t) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ x, t.poly x = κ * quadric a b c d e f g h i j x := by
  simp only [quadricOf] at hq
  obtain ⟨k, hk, hq⟩ := Option.bind_eq_some_iff.1 hq
  have pk := List.find?_some hk
  have mk := List.mem_of_find?_eq_some hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at pk
  obtain ⟨kz, par⟩ := pk
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fit
  obtain ⟨fa, fb, fc, fd, fe, ff, fg, fh, fi, fj⟩ := fit
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have half : (Surd.ofRat (1 / 2)).Fit ∧ (Surd.ofRat (1 / 2)).val = 1 / 2 := ⟨Surd.fit_ofRat _, by rw [Surd.val_ofRat]; norm_num⟩
  have fk : k.Fit := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with (rfl | rfl | rfl) | m
    · exact fa
    · exact fb
    · exact fc
    · split at m
      · simp at m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m
        exact (sub_fit fa (div_spec (mf (mf fd half.1) (mf fe half.1)) (mf ff half.1)).1).1
  have k0 : k.val ≠ 0 := fun z => by rw [(isZero_spec fk).2 z] at kz; cases kz
  -- The polynomial as `k (x · x)`, plus the quadratic form with the rows `rows k` of `quadricOf`, plus the linear and
  -- constant terms.
  have form : ∀ x : V3 ℝ, quadric a b c d e f g h i j x = k.val * x.dot x + ((a - k).val * x.x ^ 2 + (b - k).val * x.y ^ 2 +
      (c - k).val * x.z ^ 2 + 2 * (d * Surd.ofRat (1 / 2)).val * x.x * x.y + 2 * (e * Surd.ofRat (1 / 2)).val * x.x * x.z +
      2 * (f * Surd.ofRat (1 / 2)).val * x.y * x.z) + (g.val * x.x + h.val * x.y + i.val * x.z) + j.val := fun x => by
    simp only [quadric, val_sub, mv fd half.1, mv fe half.1, mv ff half.1, half.2, V3.dot]; ring
  -- The vector `o = (g, h, i) / (2 k)`. For a sphere, the centre is `-o`.
  have fo : (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).Fit := fit_smul (div_spec half.1 fk).1 ⟨fg, fh, fi⟩
  have eo : (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).real = (⟨g.val, h.val, i.val⟩ : V3 ℝ).smul (1 / (2 * k.val)) := by
    rw [real_smul (div_spec half.1 fk).1 ⟨fg, fh, fi⟩, (div_spec half.1 fk).2, half.2]; congr 1; field_simp
  have jk := div_spec fj fk
  split at hq
  · rename_i hn
    split_ifs at hq
    cases hq
    have zr := List.find?_eq_none.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.not_eq_true',
      Bool.not_eq_false] at zr
    obtain ⟨z1, z2, z3⟩ := zr
    obtain ⟨z11, z12, z13⟩ := zero_parts ⟨(sub_fit fa fk).1, mf fd half.1, mf fe half.1⟩ z1
    obtain ⟨-, z22, z23⟩ := zero_parts ⟨mf fd half.1, (sub_fit fb fk).1, mf ff half.1⟩ z2
    obtain ⟨-, -, z33⟩ := zero_parts ⟨mf fe half.1, mf ff half.1, (sub_fit fc fk).1⟩ z3
    refine ⟨1 / k.val, one_div_ne_zero k0, fun x => ?_⟩
    have er : ((V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).dot (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)) - j / k).val =
        (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).real.dot (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).real -
          j.val / k.val := by rw [val_sub, real_dot fo fo, jk.2]
    simp only [Surf.poly, of_real, of_val]
    rw [er, real_neg3, ball_form, form x]
    simp only [V3.real, vec] at z11 z12 z13 z22 z23 z33
    rw [z11, z12, z13, z22, z23, z33, eo]
    simp only [V3.dot, V3.smul]
    field_simp
    ring
  · rename_i n0 hn
    have mn := List.mem_of_find?_eq_some hn
    have nz : n0.isZero = false := by simpa using List.find?_some hn
    have rows : ∀ r ∈ [vec (a - k) (d * Surd.ofRat (1 / 2)) (e * Surd.ofRat (1 / 2)),
        vec (d * Surd.ofRat (1 / 2)) (b - k) (f * Surd.ofRat (1 / 2)),
        vec (e * Surd.ofRat (1 / 2)) (f * Surd.ofRat (1 / 2)) (c - k)], r.Fit := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      · exact ⟨(sub_fit fa fk).1, mf fd half.1, mf fe half.1⟩
      · exact ⟨mf fd half.1, (sub_fit fb fk).1, mf ff half.1⟩
      · exact ⟨mf fe half.1, mf ff half.1, (sub_fit fc fk).1⟩
    have fn0 := rows n0 mn
    have N0 : n0.real.dot n0.real ≠ 0 := fun z => by rw [(isZero_dot fn0).2 z] at nz; cases nz
    have mult : ∀ r ∈ [vec (a - k) (d * Surd.ofRat (1 / 2)) (e * Surd.ofRat (1 / 2)),
        vec (d * Surd.ofRat (1 / 2)) (b - k) (f * Surd.ofRat (1 / 2)),
        vec (e * Surd.ofRat (1 / 2)) (f * Surd.ofRat (1 / 2)) (c - k)],
        r.real = n0.real.smul (n0.real.dot r.real / n0.real.dot n0.real) := fun r mr => by
      obtain ⟨cx, cy, cz⟩ := zero_parts (fit_cross fn0 (rows r mr)) (par n0 mn r mr)
      rw [real_cross fn0 (rows r mr)] at cx cy cz
      exact smul_of_cross N0 cx cy cz
    have r1 := mult _ (List.mem_cons_self ..)
    have r2 := mult _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have r3 := mult _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [V3.real, vec] at r1 r2 r3
    have R := fun x => rank_one x r1 r2 r3
    -- The axis, divided by the absolute value of its leading coordinate, as in `quadricOf`.
    obtain ⟨fl, l0⟩ := lead_spec fn0 nz
    have ab := abs_spec fl
    have iv := inv_spec ab.1
    have L : (V3.lead n0).abs.inv.val ≠ 0 := by rw [iv.2, ab.2]; exact inv_ne_zero (abs_ne_zero.2 l0)
    have fn := fit_smul iv.1 fn0
    have en := real_smul iv.1 fn0
    have N : (V3.smul (V3.lead n0).abs.inv n0).real.dot (V3.smul (V3.lead n0).abs.inv n0).real ≠ 0 := by
      rw [en]; simp only [V3.dot, V3.smul] at N0 ⊢; intro z; apply N0
      have : (V3.lead n0).abs.inv.val ^ 2 * (n0.real.x * n0.real.x + n0.real.y * n0.real.y + n0.real.z * n0.real.z) = 0 := by
        linear_combination z
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 L)
    have three : (3 : Surd).Fit := Surd.fit_ofRat 3
    have v3 : (3 : Surd).val = 3 := by rw [show (3 : Surd) = Surd.ofRat 3 from rfl, Surd.val_ofRat]; norm_num
    have fm := div_spec (sub_fit (add_fit (add_fit fa fb).1 fc).1 (mf three fk)).1 fk
    have em : ((a + b + c - 3 * k) / k).val = ((a - k).val + (b - k).val + (c - k).val) / k.val := by
      rw [fm.2, val_sub, val_add, val_add, mv three fk, v3, val_sub, val_sub, val_sub]; ring
    -- The polynomial divided by `k`, in the form of a quadric of revolution.
    have key : ∀ x : V3 ℝ, x.dot x + ((a + b + c - 3 * k) / k).val / (V3.smul (V3.lead n0).abs.inv n0).real.dot
        (V3.smul (V3.lead n0).abs.inv n0).real * (V3.smul (V3.lead n0).abs.inv n0).real.dot x ^ 2 +
        2 * (V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i)).real.dot x + (j / k).val =
        1 / k.val * quadric a b c d e f g h i j x := fun x => by
      have pe := proj_eq (X := 1) (w := x) N0 L en
      have rx := R x
      rw [em, jk.2, eo, form x, eq_div_of_mul_eq N0 rx]
      have pe' : (V3.smul (V3.lead n0).abs.inv n0).real.dot x ^ 2 / (V3.smul (V3.lead n0).abs.inv n0).real.dot
          (V3.smul (V3.lead n0).abs.inv n0).real = n0.real.dot x ^ 2 / n0.real.dot n0.real := by
        calc _ = 1 / (V3.smul (V3.lead n0).abs.inv n0).real.dot (V3.smul (V3.lead n0).abs.inv n0).real *
              ((V3.smul (V3.lead n0).abs.inv n0).real.dot x * (V3.smul (V3.lead n0).abs.inv n0).real.dot x) := by ring
          _ = _ := pe
          _ = _ := by ring
      have ox : (V3.smul (1 / (2 * k.val)) ⟨g.val, h.val, i.val⟩ : V3 ℝ).dot x =
          (g.val * x.x + h.val * x.y + i.val * x.z) / (2 * k.val) := by simp only [V3.dot, V3.smul]; ring
      rw [ox, show ∀ u v w : ℝ, u / k.val / v * w = u / k.val * (w / v) from fun u v w => by ring, pe']
      rw [show (⟨n0.x.val, n0.y.val, n0.z.val⟩ : V3 ℝ) = n0.real from rfl,
        show ∀ u : ℝ, u * n0.real.dot x ^ 2 / n0.real.dot n0.real = u * (n0.real.dot x ^ 2 / n0.real.dot n0.real)
        from fun u => by ring]
      generalize n0.real.dot x ^ 2 / n0.real.dot n0.real = P
      field_simp
    set o := V3.smul (Surd.ofRat (1 / 2) / k) (vec g h i) with ho
    set n := V3.smul (V3.lead n0).abs.inv n0 with hn'
    set mS := (a + b + c - 3 * k) / k with hmS
    set mid := V3.smul (o.dot n / n.dot n) n - o with hmid
    have fon := fit_dot fo fn
    have fnn := fit_dot fn fn
    have dq := div_spec fon fnn
    have fmid : mid.Fit := fit_sub3 (fit_smul dq.1 fn) fo
    have emid : mid.real = n.real.smul (o.real.dot n.real / n.real.dot n.real) - o.real := by
      rw [hmid, real_sub3, real_smul dq.1 fn, dq.2, real_dot fo fn, real_dot fn fn]
    have two : (2 : Surd).Fit := Surd.fit_ofRat 2
    have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
    have one : (1 : Surd).Fit := Surd.fit_ofRat 1
    have fp : (mid.dot mid - j / k).Fit := (sub_fit (fit_dot fmid fmid) jk.1).1
    have fq : (-(2 * o.dot n)).Fit := (neg_fit (mf two fon)).1
    have fs : (-(n.dot n * (1 + mS))).Fit := (neg_fit (mf fnn (add_fit one fm.1).1)).1
    have common : ∀ x : V3 ℝ, rho2 mid n x - ((mid.dot mid - j / k).val + (-(2 * o.dot n)).val * heightOf mid n x +
        (-(n.dot n * (1 + mS))).val * heightOf mid n x ^ 2) = 1 / k.val * quadric a b c d e f g h i j x := fun x => by
      rw [← key x, val_sub, real_dot fmid fmid, val_neg, mv two fon, v2, real_dot fo fn, val_neg, mv fnn (add_fit one fm.1).1,
        val_add, val_one, real_dot fn fn]
      simp only [rho2, heightOf]
      rw [emid]
      exact turn_form N
    split_ifs at hq <;> cases hq <;> refine ⟨1 / k.val, one_div_ne_zero k0, fun x => ?_⟩ <;> rw [← common x]
    · rename_i h1 h2
      simp only [Bool.and_eq_true] at h1
      rw [cyl_poly fn N x fp, (isZero_spec fs).1 h1.1, (isZero_spec fq).1 h1.2]; ring
    · rename_i h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have s0 : (-(n.dot n * (1 + mS))).val ≠ 0 := fun z => by rw [sign_spec fs, z] at h2; simp at h2
      have sq := (isZero_spec (sub_fit (mf fq fq) (mf (mf (Surd.fit_ofRat 4) fp) fs)).1).1 h2.2
      have cp := cone_poly fmid fn N x fp fq fs s0 sq true
      simp only [ite_true] at cp
      rw [← cp]
      have e : (mid - n.smul (-(2 * o.dot n) / (2 * -(n.dot n * (1 + mS))))).real =
          (mid + n.smul (-(-(2 * o.dot n) / (2 * -(n.dot n * (1 + mS)))))).real := by
        rw [real_sub3, real_add, real_smul (div_spec fq (mf two fs)).1 fn, real_smul (neg_fit (div_spec fq (mf two fs)).1).1 fn,
          val_neg]
        apply V3.ext' <;> simp only [sub_x, sub_y, sub_z, add_x, add_y, add_z, V3.smul] <;> ring
      simp only [Surf.poly, of_real, e]
    · rw [quad_poly fn N x fp fq fs]

end LeanKernel
