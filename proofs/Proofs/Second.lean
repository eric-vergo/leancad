import Proofs.Placed
import Proofs.Crossed
import Proofs.Slant

/-!
# Intersection curves with surfaces of degree two

This file proves that every surface `Surf.second` accepts has a polynomial of degree at most two, and that ten values
determine such a polynomial. So `Surf.crossed` reads the surface it intersects correctly. It then proves that the
intersection curve `Surf.crossed` gives of a circular cylinder and a surface of degree two, or of a cone and a sphere,
lies on both surfaces.

## Main definitions

* `LeanKernel.Aff3`, `LeanKernel.Quad3`: functions of three variables of degree at most one and at most two.
* `LeanKernel.quad10 q a b d`: the quadratic with the ten coefficients `q`, at the point `(a, b, d)` of a frame.

## Main statements

* `LeanKernel.second_quad`: the polynomial of a surface `Surf.second` accepts is of degree at most two in any frame.
* `LeanKernel.ten_places`: ten values determine a polynomial of degree at most two.
* `LeanKernel.tenAt_spec`: `Surf.tenAt` gives the coefficients of such a surface in a frame.
* `LeanKernel.crossedIn_spec`: `crossedIn` gives the intersection of a cylinder with a quadric.
* `LeanKernel.crossed_cyl`: the intersection of a circular cylinder and a surface of degree two lies on both.
* `LeanKernel.crossed_cone`: the intersection of a cone and a sphere lies on both.

## Tags

quadric, intersection curve, cylinder, cone, sphere, polynomial interpolation
-/

namespace LeanKernel

/-- `Aff3 F` holds when `F` is a function of three variables of degree at most one. -/
def Aff3 (F : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ n x y z : ℝ, ∀ a b c, F a b c = n + x * a + y * b + z * c

/-- `Quad3 F` holds when `F` is a function of three variables of degree at most two. -/
def Quad3 (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ n x y z xx yy zz xy xz yz : ℝ, ∀ a b c,
    F a b c = n + x * a + y * b + z * c + xx * a * a + yy * b * b + zz * c * c + xy * a * b + xz * a * c + yz * b * c

namespace Aff3
theorem const (k : ℝ) : Aff3 fun _ _ _ => k := ⟨k, 0, 0, 0, fun _ _ _ => by ring⟩
theorem fst : Aff3 fun a _ _ => a := ⟨0, 1, 0, 0, fun _ _ _ => by ring⟩
theorem snd : Aff3 fun _ b _ => b := ⟨0, 0, 1, 0, fun _ _ _ => by ring⟩
theorem thd : Aff3 fun _ _ c => c := ⟨0, 0, 0, 1, fun _ _ _ => by ring⟩
variable {F G : ℝ → ℝ → ℝ → ℝ}
theorem add (hF : Aff3 F) (hG : Aff3 G) : Aff3 fun a b c => F a b c + G a b c := by
  obtain ⟨n, x, y, z, h⟩ := hF; obtain ⟨n', x', y', z', h'⟩ := hG
  exact ⟨n + n', x + x', y + y', z + z', fun a b c => by simp only [h, h']; ring⟩
theorem sub (hF : Aff3 F) (hG : Aff3 G) : Aff3 fun a b c => F a b c - G a b c := by
  obtain ⟨n, x, y, z, h⟩ := hF; obtain ⟨n', x', y', z', h'⟩ := hG
  exact ⟨n - n', x - x', y - y', z - z', fun a b c => by simp only [h, h']; ring⟩
theorem cmul (k : ℝ) (hF : Aff3 F) : Aff3 fun a b c => k * F a b c := by
  obtain ⟨n, x, y, z, h⟩ := hF
  exact ⟨k * n, k * x, k * y, k * z, fun a b c => by simp only [h]; ring⟩
theorem mulc (k : ℝ) (hF : Aff3 F) : Aff3 fun a b c => F a b c * k := by
  obtain ⟨n, x, y, z, h⟩ := hF
  exact ⟨k * n, k * x, k * y, k * z, fun a b c => by simp only [h]; ring⟩
theorem quad (hF : Aff3 F) : Quad3 F := by
  obtain ⟨n, x, y, z, h⟩ := hF
  exact ⟨n, x, y, z, 0, 0, 0, 0, 0, 0, fun a b c => by simp only [h]; ring⟩
theorem mul (hF : Aff3 F) (hG : Aff3 G) : Quad3 fun a b c => F a b c * G a b c := by
  obtain ⟨n, x, y, z, h⟩ := hF; obtain ⟨n', x', y', z', h'⟩ := hG
  exact ⟨n * n', n * x' + x * n', n * y' + y * n', n * z' + z * n', x * x', y * y', z * z', x * y' + y * x', x * z' + z * x',
    y * z' + z * y', fun a b c => by simp only [h, h']; ring⟩
end Aff3

namespace Quad3
variable {F G : ℝ → ℝ → ℝ → ℝ}
theorem add (hF : Quad3 F) (hG : Quad3 G) : Quad3 fun a b c => F a b c + G a b c := by
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz, h⟩ := hF; obtain ⟨n', x', y', z', xx', yy', zz', xy', xz', yz', h'⟩ := hG
  exact ⟨n + n', x + x', y + y', z + z', xx + xx', yy + yy', zz + zz', xy + xy', xz + xz', yz + yz', fun a b c => by simp only [h, h']; ring⟩
theorem sub (hF : Quad3 F) (hG : Quad3 G) : Quad3 fun a b c => F a b c - G a b c := by
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz, h⟩ := hF; obtain ⟨n', x', y', z', xx', yy', zz', xy', xz', yz', h'⟩ := hG
  exact ⟨n - n', x - x', y - y', z - z', xx - xx', yy - yy', zz - zz', xy - xy', xz - xz', yz - yz', fun a b c => by simp only [h, h']; ring⟩
theorem cmul (k : ℝ) (hF : Quad3 F) : Quad3 fun a b c => k * F a b c := by
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz, h⟩ := hF
  exact ⟨k * n, k * x, k * y, k * z, k * xx, k * yy, k * zz, k * xy, k * xz, k * yz, fun a b c => by simp only [h]; ring⟩
end Quad3

/-- Proves that a function is of degree at most two from the way it is built from sums and products. -/
macro "degree_two" : tactic => `(tactic| repeat' with_reducible (first
  | exact Aff3.const _ | exact Aff3.quad (Aff3.const _) | exact Aff3.fst | exact Aff3.snd | exact Aff3.thd
  | apply Quad3.add | apply Quad3.sub | apply Quad3.cmul | apply Aff3.add | apply Aff3.sub | apply Aff3.cmul
  | apply Aff3.mulc | apply Aff3.mul | apply Aff3.quad))

/-- The polynomial of a surface that `Surf.second` accepts is of degree at most two in any frame. -/
theorem second_quad {t : Surf} (ht : t.second = true) (c u v k : V3 ℝ) :
    Quad3 fun a b z => t.poly (c + u.smul a + v.smul b + k.smul z) := by
  cases t <;> simp only [Surf.second, Bool.false_eq_true] at ht <;>
    simp only [Surf.poly, Surf.shares, V3.dot, V3.smul, of_real, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;>
    degree_two

/-- Ten values determine a polynomial of degree at most two: those that `Surf.crossed` takes of it, at the origin, at 1
and -1 along each axis, and at 1 along two axes at once. -/
theorem ten_places {F : ℝ → ℝ → ℝ → ℝ} (hF : Quad3 F) (a b c : ℝ) :
    let n := F 0 0 0
    let x := (F 1 0 0 - F (-1) 0 0) / 2; let xx := (F 1 0 0 + F (-1) 0 0) / 2 - n
    let y := (F 0 1 0 - F 0 (-1) 0) / 2; let yy := (F 0 1 0 + F 0 (-1) 0) / 2 - n
    let z := (F 0 0 1 - F 0 0 (-1)) / 2; let zz := (F 0 0 1 + F 0 0 (-1)) / 2 - n
    F a b c = n + x * a + y * b + z * c + xx * a * a + yy * b * b + zz * c * c + (F 1 1 0 - n - x - xx - y - yy) * a * b +
      (F 1 0 1 - n - x - xx - z - zz) * a * c + (F 0 1 1 - n - y - yy - z - zz) * b * c := by
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz, h⟩ := hF
  simp only [h]; ring

/-- A point given in a frame, exactly and over the reals. -/
theorem frame_is {c u v k : P3} (hc : c.Fit) (hu : u.Fit) (hv : v.Fit) (hk : k.Fit) {x y z : Surd} {a b d : ℝ} (hx : x.Eq a)
    (hy : y.Eq b) (hz : z.Eq d) :
    (c + u.smul x + v.smul y + k.smul z).Rel Is (c.real + u.real.smul a + v.real.smul b + k.real.smul d) := by
  have m := fun {s : Surd} {r : ℝ} (hs : s.Eq r) {e : Surd} (he : e.Fit) => is_alike.mul (R := Is) hs ⟨he, rfl⟩
  exact ⟨is_alike.add (is_alike.add (is_alike.add ⟨hc.1, rfl⟩ (m hx hu.1)) (m hy hv.1)) (m hz hk.1),
    is_alike.add (is_alike.add (is_alike.add ⟨hc.2.1, rfl⟩ (m hx hu.2.1)) (m hy hv.2.1)) (m hz hk.2.1),
    is_alike.add (is_alike.add (is_alike.add ⟨hc.2.2, rfl⟩ (m hx hu.2.2)) (m hy hv.2.2)) (m hz hk.2.2)⟩

/-- `Surf.tenAt` gives the coefficients of a surface of degree two in a frame: they are well-formed, and the polynomial
of the surface is the quadratic with these coefficients everywhere. -/
theorem tenAt_spec {t : Surf} (ht2 : t.second = true) (ht : t.Fit) {c u v k : P3} (hc : c.Fit) (hu : u.Fit) (hv : v.Fit)
    (hk : k.Fit) {n x y z xx yy zz xy xz yz : Surd} (h : t.tenAt c u v k = (n, x, y, z, xx, yy, zz, xy, xz, yz)) :
    (∀ s ∈ [n, x, y, z, xx, yy, zz, xy, xz, yz], s.Fit) ∧ ∀ a b d : ℝ,
      t.poly (c.real + u.real.smul a + v.real.smul b + k.real.smul d) = n.val + x.val * a + y.val * b + z.val * d +
        xx.val * a * a + yy.val * b * b + zz.val * d * d + xy.val * a * b + xz.val * a * d + yz.val * b * d := by
  let F := fun a b d => t.poly (c.real + u.real.smul a + v.real.smul b + k.real.smul d)
  have at_ : ∀ {x y z : Surd} {a b d : ℝ}, x.Eq a → y.Eq b → z.Eq d → (t.poly (c + u.smul x + v.smul y + k.smul z)).Eq (F a b d) :=
    fun hx hy hz => is_alike.poly ht (frame_is hc hu hv hk hx hy hz)
  have o : (0 : Surd).Eq 0 := Swing.zero_eq
  have l : (1 : Surd).Eq 1 := Swing.one_eq
  have two := eqNat 2
  simp only [Surf.tenAt, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have N := at_ o o o
  have X := ((at_ l o o).sub (at_ l.neg o o)).div two
  have XX := (((at_ l o o).add (at_ l.neg o o)).div two).sub N
  have Y := ((at_ o l o).sub (at_ o l.neg o)).div two
  have YY := (((at_ o l o).add (at_ o l.neg o)).div two).sub N
  have Z := ((at_ o o l).sub (at_ o o l.neg)).div two
  have ZZ := (((at_ o o l).add (at_ o o l.neg)).div two).sub N
  have XY := (((((at_ l l o).sub N).sub X).sub XX).sub Y).sub YY
  have XZ := (((((at_ l o l).sub N).sub X).sub XX).sub Z).sub ZZ
  have YZ := (((((at_ o l l).sub N).sub Y).sub YY).sub Z).sub ZZ
  refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact
    ⟨N.1, X.1, Y.1, Z.1, XX.1, YY.1, ZZ.1, XY.1, XZ.1, YZ.1⟩, fun a b d => ?_⟩
  rw [N.2, X.2, Y.2, Z.2, XX.2, YY.2, ZZ.2, XY.2, XZ.2, YZ.2]
  exact ten_places (second_quad ht2 _ _ _ _) a b d

theorem rootOf_eq {what : String} {x r : Surd} (hx : x.Fit) (h : rootOf what x = .ok r) : r.Eq √x.val ∧ 0 ≤ x.val := by
  unfold rootOf at h
  split at h
  · rename_i y e; obtain rfl : y = r := by simpa using h
    have := Surd.root_spec hx e; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  · simp at h

/-- `cylFrame` gives a frame about the axis: a unit vector `k` along it, and vectors `u` and `v` perpendicular to it and
to each other, of length equal to the radius. -/
theorem cylFrame_spec {a : P3} {r2 : Surd} (ha : a.Fit) (hr : r2.Fit) (a0 : (a.dot a).val ≠ 0) {k u v : P3}
    (h : cylFrame a r2 = .ok (k, u, v)) :
    k.Fit ∧ u.Fit ∧ v.Fit ∧ k.real.dot k.real = 1 ∧ u.real.dot k.real = 0 ∧ v.real.dot k.real = 0 ∧ u.real.dot v.real = 0 ∧
      u.real.dot u.real = r2.val ∧ v.real.dot v.real = r2.val ∧ ∃ s : ℝ, a.real = k.real.smul s := by
  unfold cylFrame at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i l hl
  split at h
  · cases h
  rename_i m hm
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨L, aa⟩ := rootOf_eq (fit_dot ha ha) hl
  have aa0 : 0 < (a.dot a).val := lt_of_le_of_ne aa (Ne.symm a0)
  have S0 : 0 < √(a.dot a).val := Real.sqrt_pos.2 aa0
  have SS : √(a.dot a).val * √(a.dot a).val = (a.dot a).val := Real.mul_self_sqrt aa
  have I := Surd.inv_spec L.1
  have hk := fit_smul I.1 ha
  generalize ek : V3.smul l.inv a = k at hm hk ⊢
  have rk : k.real = a.real.smul (√(a.dot a).val)⁻¹ := by rw [← ek, real_smul I.1 ha, I.2, L.2]
  generalize √(a.dot a).val = S at S0 SS rk
  rw [real_dot ha ha] at SS
  have KK : k.real.dot k.real = 1 := by
    rw [rk]; simp only [V3.dot, smul_x, smul_y, smul_z] at SS ⊢; field_simp; linear_combination (-1 : ℝ) * SS
  have aK : a.real = k.real.smul S := by
    rw [rk]; apply V3.ext' <;> simp only [smul_x, smul_y, smul_z] <;> field_simp
  -- For any nonzero first vector `u` perpendicular to `k`:
  have finish : ∀ u0 : P3, u0.Fit → u0.real.dot k.real = 0 → u0.real.dot u0.real ≠ 0 →
      rootOf "a crossing's frame" (r2 / u0.dot u0) = .ok m →
      k.Fit ∧ (u0.smul m).Fit ∧ (k.cross (u0.smul m)).Fit ∧ k.real.dot k.real = 1 ∧ (u0.smul m).real.dot k.real = 0 ∧
        (k.cross (u0.smul m)).real.dot k.real = 0 ∧ (u0.smul m).real.dot (k.cross (u0.smul m)).real = 0 ∧
        (u0.smul m).real.dot (u0.smul m).real = r2.val ∧
        (k.cross (u0.smul m)).real.dot (k.cross (u0.smul m)).real = r2.val ∧ ∃ s : ℝ, a.real = k.real.smul s := by
    intro u0 fu K0 N0 hm
    have du := fit_dot fu fu
    obtain ⟨M, mm⟩ := rootOf_eq ((Surd.div_spec hr du).1) hm
    rw [(Surd.div_spec hr du).2, real_dot fu fu] at M mm
    have fU := fit_smul M.1 fu
    have rU : (u0.smul m).real = u0.real.smul m.val := real_smul M.1 fu
    have rV : (k.cross (u0.smul m)).real = k.real.cross (u0.real.smul m.val) := by rw [real_cross hk fU, rU]
    have MM : m.val * m.val = r2.val / u0.real.dot u0.real := by rw [M.2]; exact Real.mul_self_sqrt mm
    have M2 : m.val * m.val * u0.real.dot u0.real = r2.val := by rw [MM, div_mul_cancel₀ _ N0]
    refine ⟨hk, fU, fit_cross hk fU, KK, ?_, ?_, ?_, ?_, ?_, ⟨_, aK⟩⟩ <;> simp only [rV, rU]
    all_goals simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z] at K0 KK M2 ⊢
    · linear_combination m.val * K0
    · ring
    · ring
    · linear_combination M2
    · linear_combination m.val * m.val * ((V3.real u0).x * (V3.real u0).x + (V3.real u0).y * (V3.real u0).y +
        (V3.real u0).z * (V3.real u0).z) * KK + M2 - m.val * m.val * ((V3.real u0).x * k.real.x + (V3.real u0).y * k.real.y +
        (V3.real u0).z * k.real.z) * K0
  have one := Swing.one_eq
  have zero := Swing.zero_eq
  by_cases hc : (k.x.isZero && k.y.isZero) = true
  · simp only [hc, if_true] at hm ⊢
    simp only [Bool.and_eq_true] at hc
    have kx := (Surd.isZero_spec hk.1).1 hc.1
    apply finish (vec 1 0 0) ⟨one.1, zero.1, zero.1⟩ _ _ hm
    · simp only [V3.dot, V3.real, vec, one.2, zero.2, kx]; ring
    · simp only [V3.dot, V3.real, vec, one.2, zero.2]; norm_num
  · simp only [hc, Bool.false_eq_true, ite_false] at hm ⊢
    simp only [Bool.and_eq_true, not_and] at hc
    have ne : k.x.val ≠ 0 ∨ k.y.val ≠ 0 := by
      by_contra hh; push Not at hh
      exact hc ((Surd.isZero_spec hk.1).2 hh.1) ((Surd.isZero_spec hk.2.1).2 hh.2)
    apply finish (vec (-k.y) k.x 0) ⟨(Surd.neg_fit hk.2.1).1, hk.1, zero.1⟩ _ _ hm
    · simp only [V3.dot, V3.real, vec, zero.2, Surd.val_neg]; ring
    · simp only [V3.dot, V3.real, vec, zero.2, Surd.val_neg]
      intro e
      have hx := mul_self_nonneg k.x.val
      have hy := mul_self_nonneg k.y.val
      rcases ne with h | h
      · exact h (mul_self_eq_zero.1 (by nlinarith))
      · exact h (mul_self_eq_zero.1 (by nlinarith))

/-- `alikeWay` gives a unit vector. -/
theorem alikeWay_spec {dx dy dxx dyy dxy p q : Surd} (f1 : dx.Fit) (f2 : dy.Fit) (f3 : dxx.Fit) (f4 : dyy.Fit) (f5 : dxy.Fit)
    (h : alikeWay dx dy dxx dyy dxy = .ok (p, q)) : p.Fit ∧ q.Fit ∧ p.val * p.val + q.val * q.val = 1 := by
  have norm : ∀ {p0 q0 len : Surd}, p0.Fit → q0.Fit → p0.val * p0.val + q0.val * q0.val ≠ 0 →
      rootOf "a crossing's frame" (p0 * p0 + q0 * q0) = .ok len →
      (p0 / len).Fit ∧ (q0 / len).Fit ∧ (p0 / len).val * (p0 / len).val + (q0 / len).val * (q0 / len).val = 1 := by
    intro p0 q0 len fp fq ne hl
    have P : p0.Eq p0.val := ⟨fp, rfl⟩
    have Q : q0.Eq q0.val := ⟨fq, rfl⟩
    have S := (P.mul P).add (Q.mul Q)
    obtain ⟨L, nn⟩ := rootOf_eq S.1 hl
    rw [S.2] at L nn
    have A := P.div L
    have B := Q.div L
    refine ⟨A.1, B.1, ?_⟩
    rw [A.2, B.2, div_mul_div_comm, div_mul_div_comm, ← add_div, Real.mul_self_sqrt nn, div_self ne]
  unfold alikeWay at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i c1
    simp only [pure, Except.pure] at h
    split at h
    · cases h
    rename_i len hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine norm (Surd.neg_fit f1).1 (Surd.neg_fit f2).1 ?_ hl
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at c1
    rw [Surd.val_neg, Surd.val_neg]
    intro e
    have hx := mul_self_nonneg dx.val
    have hy := mul_self_nonneg dy.val
    rcases c1 with c | c
    · exact absurd ((Surd.isZero_spec f1).2 (mul_self_eq_zero.1 (by nlinarith))) (by simp [c])
    · exact absurd ((Surd.isZero_spec f2).2 (mul_self_eq_zero.1 (by nlinarith))) (by simp [c])
  split at h
  · simp only [pure, Except.pure] at h
    split at h
    · cases h
    rename_i len hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine norm Swing.one_eq.1 Swing.zero_eq.1 ?_ hl
    rw [Swing.one_eq.2, Swing.zero_eq.2]; norm_num
  rename_i c2
  split at h
  · cases h
  rename_i r hr
  have H := (show (dxx - dyy).Eq _ from ⟨(Surd.sub_fit f3 f4).1, rfl⟩)
  have D5 : dxy.Eq dxy.val := ⟨f5, rfl⟩
  have R := (rootOf_eq ((H.mul H).add (D5.mul D5)).1 hr).1
  simp only [pure, Except.pure] at h
  split at h
  · cases h
  rename_i len hl
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine norm (H.add R).1 f5 ?_ hl
  intro e
  have := mul_self_nonneg (dxx - dyy + r).val
  exact c2 ((Surd.isZero_spec f5).2 (mul_self_eq_zero.1 (by nlinarith)))

/-- `quad10 q a b d` is the quadratic with the ten coefficients `q` in a frame, at the point `(a, b, d)` of the
frame. -/
noncomputable def quad10 (q : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd) (a b d : ℝ) : ℝ :=
  let (n, x, y, z, xx, yy, zz, xy, xz, yz) := q
  n.val + x.val * a + y.val * b + z.val * d + xx.val * a * a + yy.val * b * b + zz.val * d * d + xy.val * a * b +
    xz.val * a * d + yz.val * b * d

/-- `crossedIn` gives the intersection curve of the cylinder of its frame with the quadric of its coefficients. Its
directions `e` and `f` are the frame's `u` and `v` rotated by `(p, q)`, and the quadric vanishes at the angle with
cosine `X` and sine `Y`, at the height `w` above the mean, wherever `w²` is the discriminant. -/
theorem crossedIn_spec {c k u v : P3} {q : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd}
    (fit : ∀ s ∈ [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1,
      q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2], s.Fit) (hu : u.Fit) (hv : v.Fit) {al : Along} (h : crossedIn c k u v q = .ok al) :
    al.c = c ∧ al.k = k ∧ al.flare = none ∧ ∃ p r : ℝ, p * p + r * r = 1 ∧ al.e.real = u.real.smul p + v.real.smul r ∧
      al.f.real = v.real.smul p - u.real.smul r ∧ ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = al.underAt X →
        quad10 q (p * X - r * Y) (r * X + p * Y) (al.meanAt X Y + w) = 0 := by
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz⟩ := q
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fit
  obtain ⟨fn, fx, fy, fz, fxx, fyy, fzz, fxy, fxz, fyz⟩ := fit
  have N : n.Eq n.val := ⟨fn, rfl⟩; have X1 : x.Eq x.val := ⟨fx, rfl⟩; have Y1 : y.Eq y.val := ⟨fy, rfl⟩
  have Z1 : z.Eq z.val := ⟨fz, rfl⟩; have XX : xx.Eq xx.val := ⟨fxx, rfl⟩; have YY : yy.Eq yy.val := ⟨fyy, rfl⟩
  have ZZ : zz.Eq zz.val := ⟨fzz, rfl⟩; have XY : xy.Eq xy.val := ⟨fxy, rfl⟩; have XZ : xz.Eq xz.val := ⟨fxz, rfl⟩
  have YZ : yz.Eq yz.val := ⟨fyz, rfl⟩
  have two := eqNat 2
  have four := eqNat 4
  unfold crossedIn at h
  simp only [bind, Except.bind] at h
  split at h
  · -- No quadratic term in the height: the height is the mean alone.
    rename_i z0
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i c0
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have zz0 := (Surd.isZero_spec fzz).1 z0
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      Bool.and_eq_true] at c0
    have xz0 := (Surd.isZero_spec fxz).1 c0.1.1
    have yz0 := (Surd.isZero_spec fyz).1 c0.1.2
    have z0' : z.val ≠ 0 := fun e => by simp [(Surd.isZero_spec fz).2 e] at c0
    refine ⟨rfl, rfl, rfl, 1, 0, by norm_num, ?_, ?_, ?_⟩
    · apply V3.ext' <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
    · apply V3.ext' <;> simp only [sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;> ring
    intro X Y w _ hw
    simp only [Along.underAt] at hw
    have w0 : w = 0 := mul_self_eq_zero.1 hw
    subst w0
    simp only [quad10, Along.meanAt, (N.neg.div Z1).2, (X1.neg.div Z1).2, (Y1.neg.div Z1).2, (XX.neg.div Z1).2,
      (YY.neg.div Z1).2, (XY.neg.div Z1).2, zz0, xz0, yz0]
    field_simp
    ring
  · rename_i z0
    have zz0 : zz.val ≠ 0 := fun e => by simp [(Surd.isZero_spec fzz).2 e] at z0
    split at h
    · cases h
    rename_i pq hpq
    obtain ⟨p, q⟩ := pq
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i c0
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have W := (four.mul ZZ).mul ZZ
    have DX := (((two.mul Z1).mul XZ).sub ((four.mul ZZ).mul X1)).div W
    have DY := (((two.mul Z1).mul YZ).sub ((four.mul ZZ).mul Y1)).div W
    have DXX := ((XZ.mul XZ).sub ((four.mul ZZ).mul XX)).div W
    have DYY := ((YZ.mul YZ).sub ((four.mul ZZ).mul YY)).div W
    have DXY := (((two.mul XZ).mul YZ).sub ((four.mul ZZ).mul XY)).div W
    obtain ⟨fp, fq, pq1⟩ := alikeWay_spec DX.1 DY.1 DXX.1 DYY.1 DXY.1 hpq
    have P : p.Eq p.val := ⟨fp, rfl⟩
    have Q : q.Eq q.val := ⟨fq, rfl⟩
    have C1 := (Q.mul DX).sub (P.mul DY)
    have C2 := ((((two.mul P).mul Q).mul (DYY.sub DXX)).add (((P.mul P).sub (Q.mul Q)).mul DXY))
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c0
    have c1 := (Surd.isZero_spec C1.1).1 c0.1
    have c2 := (Surd.isZero_spec C2.1).1 c0.2
    rw [C1.2] at c1
    rw [C2.2] at c2
    have AL := ((DXX.mul P).mul P |>.add ((DXY.mul P).mul Q)).add ((DYY.mul Q).mul Q)
    have AS := ((DXX.mul Q).mul Q |>.sub ((DXY.mul P).mul Q)).add ((DYY.mul P).mul P)
    have R0 := AL.sub AS
    have R1 := (DX.mul P).add (DY.mul Q)
    have R2 := (((Z1.mul Z1).sub ((four.mul ZZ).mul N)).div W).add AS
    have M0 := Z1.neg.div (two.mul ZZ)
    have M1 := ((XZ.mul P).add (YZ.mul Q)).neg.div (two.mul ZZ)
    have M2 := ((YZ.mul P).sub (XZ.mul Q)).neg.div (two.mul ZZ)
    refine ⟨rfl, rfl, rfl, p.val, q.val, pq1, ?_, ?_, ?_⟩
    · show (u.smul p + v.smul q).real = _
      rw [real_add, real_smul fp hu, real_smul fq hv]
    · show (v.smul p - u.smul q).real = _
      rw [show ∀ a b : P3, (a - b).real = a.real - b.real from fun a b => by apply V3.ext' <;> exact Surd.val_sub _ _,
        real_smul fp hv, real_smul fq hu]
    intro X Y w hXY hw
    simp only [Along.underAt, R0.2, R1.2, R2.2] at hw
    simp only [quad10, Along.meanAt, M0.2, M1.2, M2.2, Swing.zero_eq.2]
    linear_combination (norm := skip) zz.val * hw + zz.val * Y * c1 - zz.val *
      ((xz.val * xz.val - 4 * zz.val * xx.val) / (4 * zz.val * zz.val) * q.val * q.val -
        (2 * xz.val * yz.val - 4 * zz.val * xy.val) / (4 * zz.val * zz.val) * p.val * q.val +
        (yz.val * yz.val - 4 * zz.val * yy.val) / (4 * zz.val * zz.val) * p.val * p.val) * hXY - zz.val * X * Y * c2
    field_simp
    ring

theorem dot_frame (U V K : V3 ℝ) (a b d : ℝ) :
    (U.smul a + V.smul b + K.smul d).dot (U.smul a + V.smul b + K.smul d) = a * a * U.dot U + b * b * V.dot V + d * d * K.dot K +
      2 * a * b * U.dot V + 2 * a * d * U.dot K + 2 * b * d * V.dot K := by
  simp only [V3.dot, add_x, add_y, add_z, smul_x, smul_y, smul_z]; ring

theorem dot_frame' (A U V K : V3 ℝ) (a b d : ℝ) :
    A.dot (U.smul a + V.smul b + K.smul d) = a * A.dot U + b * A.dot V + d * A.dot K := by
  simp only [V3.dot, add_x, add_y, add_z, smul_x, smul_y, smul_z]; ring

/-- The intersection curve `Surf.crossed` gives of a circular cylinder and a surface of degree two lies on both: at
every angle, on either branch, its point is on the cylinder and on the other surface. -/
theorem crossed_cyl {c a : P3} {r2 : Surd} {t : Surf} {al : Along} (hs : (Surf.cyl c a r2).Fit) (a0 : (a.dot a).val ≠ 0)
    (ht : t.Fit) (h : Surf.crossed (.cyl c a r2) t = .ok al) {X Y w : ℝ} (hXY : X * X + Y * Y = 1) (hw : w * w = al.underAt X) :
    (Surf.cyl c a r2).poly (al.pointAt X Y w) = 0 ∧ t.poly (al.pointAt X Y w) = 0 := by
  obtain ⟨hc, ha, hr⟩ := hs
  unfold Surf.crossed at h
  simp only [bind, Except.bind] at h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i ht2
  split at h
  · cases h
  rename_i kuv hf
  obtain ⟨k, u, v⟩ := kuv
  obtain ⟨hk, hu, hv, KK, UK, VK, UV, UU, VV, s, aK⟩ := cylFrame_spec ha hr a0 hf
  dsimp only at h
  generalize eq : t.tenAt c u v k = q at h
  obtain ⟨n, x, y, z, xx, yy, zz, xy, xz, yz⟩ := q
  obtain ⟨fit, F⟩ := tenAt_spec ht2 ht hc hu hv hk eq
  obtain ⟨rc, rk, rf, p, r, pr, re, rfe, Q⟩ := crossedIn_spec fit hu hv h
  have pt : al.pointAt X Y w =
      c.real + u.real.smul (p * X - r * Y) + v.real.smul (r * X + p * Y) + k.real.smul (al.meanAt X Y + w) := by
    have ex := congrArg V3.x re; have ey := congrArg V3.y re; have ez := congrArg V3.z re
    have fx := congrArg V3.x rfe; have fy := congrArg V3.y rfe; have fz := congrArg V3.z rfe
    simp only [V3.real, add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] at ex ey ez fx fy fz
    simp only [Along.pointAt, rf, rc, rk]
    apply V3.ext' <;> simp only [V3.real, add_x, add_y, add_z, smul_x, smul_y, smul_z, ex, ey, ez, fx, fy, fz] <;> ring
  rw [pt]
  refine ⟨?_, by rw [F]; exact Q X Y w hXY hw⟩
  have s0 : s ≠ 0 := by
    intro e; apply a0; rw [real_dot ha ha, aK, e]; simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have AA : a.real.dot a.real = s * s := by rw [aK]; simp only [V3.dot, smul_x, smul_y, smul_z] at KK ⊢; linear_combination s * s * KK
  have sd : ∀ U : V3 ℝ, (k.real.smul s).dot U = s * U.dot k.real := fun U => by
    simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have key : (p * X - r * Y) * (p * X - r * Y) + (r * X + p * Y) * (r * X + p * Y) = 1 := by
    linear_combination (X * X + Y * Y) * pr + hXY
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl, val_inv (fit_dot ha ha),
    real_dot ha ha, AA]
  rw [show c.real + u.real.smul (p * X - r * Y) + v.real.smul (r * X + p * Y) + k.real.smul (al.meanAt X Y + w) - c.real =
      u.real.smul (p * X - r * Y) + v.real.smul (r * X + p * Y) + k.real.smul (al.meanAt X Y + w) by
    apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring]
  rw [dot_frame, aK, dot_frame', sd, sd, sd, UU, VV, KK, UV, UK, VK]
  field_simp
  linear_combination r2.val * key

/-- A point of an intersection curve on a cone: from the apex, along the ruling at its angle, as far as its height. -/
theorem pointAt_flare {al : Along} {hS : Surd} (hf : al.flare = some hS) (X Y w : ℝ) :
    al.pointAt X Y w = al.c.real + (al.e.real.smul ((al.meanAt X Y + w) * X) + al.f.real.smul ((al.meanAt X Y + w) * Y) +
      al.k.real.smul ((al.meanAt X Y + w) * hS.val)) := by
  simp only [Along.pointAt, hf]
  apply V3.ext' <;> simp only [V3.real, add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring

/-- The intersection curve `Surf.crossed` gives of a cone and a sphere lies on both: at every angle, on either branch,
its point is on the cone and on the sphere. -/
theorem crossed_cone {c a o : P3} {k2 r2 : Surd} {al : Along} (hc : c.Fit) (ha : a.Fit) (hk : k2.Fit) (ho : o.Fit) (hr : r2.Fit)
    (a0 : (a.dot a).val ≠ 0) (k0 : k2.val ≠ 0) (h : Surf.crossed (.cone c a k2) (.sphere o r2) = .ok al) {X Y w : ℝ}
    (hXY : X * X + Y * Y = 1) (hw : w * w = al.underAt X) :
    (Surf.cone c a k2).poly (al.pointAt X Y w) = 0 ∧ (Surf.sphere o r2).poly (al.pointAt X Y w) = 0 := by
  unfold Surf.crossed at h
  simp only [Except.bind, pure, Except.pure] at h
  have hcc := h
  unfold crossedCone at hcc
  simp only [bind, Except.bind] at hcc
  split at hcc
  · cases hcc
  rename_i l hl
  split at hcc
  · cases hcc
  rename_i d hd
  split at hcc
  · simp [throw, throwThe, MonadExceptOf.throw] at hcc
  rename_i d0
  split at hcc
  · cases hcc
  rename_i g hg
  simp only [pure, Except.pure, Except.ok.injEq] at hcc
  subst hcc
  clear h
  -- The unit axis.
  obtain ⟨L, aa⟩ := rootOf_eq (fit_dot ha ha) hl
  have aa0 : 0 < (a.dot a).val := lt_of_le_of_ne aa (Ne.symm a0)
  have S0 : 0 < √(a.dot a).val := Real.sqrt_pos.2 aa0
  have SS : √(a.dot a).val * √(a.dot a).val = (a.dot a).val := Real.mul_self_sqrt aa
  have I := Surd.inv_spec L.1
  have hk' := fit_smul I.1 ha
  generalize ek : V3.smul l.inv a = k at hd hk' hw ⊢
  have rk : k.real = a.real.smul (√(a.dot a).val)⁻¹ := by rw [← ek, real_smul I.1 ha, I.2, L.2]
  have da := real_dot ha ha
  generalize √(a.dot a).val = Ln at S0 SS rk
  rw [da] at SS a0
  have KK : k.real.dot k.real = 1 := by
    rw [rk]; simp only [V3.dot, smul_x, smul_y, smul_z] at SS ⊢; field_simp; linear_combination (-1 : ℝ) * SS
  have aK : a.real = k.real.smul Ln := by
    rw [rk]; apply V3.ext' <;> simp only [smul_x, smul_y, smul_z] <;> field_simp
  -- The vector from the apex of the cone to the centre of the sphere, and its component perpendicular to the axis.
  have rsub : ∀ p q : P3, (p - q).real = p.real - q.real := fun p q => by apply V3.ext' <;> exact Surd.val_sub _ _
  have fsub : ∀ {p q : P3}, p.Fit → q.Fit → (p - q).Fit := fun hp hq =>
    ⟨(Surd.sub_fit hp.1 hq.1).1, (Surd.sub_fit hp.2.1 hq.2.1).1, (Surd.sub_fit hp.2.2 hq.2.2).1⟩
  have fW := fsub ho hc
  generalize eW : o - c = W at hd fW hw ⊢
  have fz := fit_dot fW hk'
  have rz := real_dot fW hk'
  generalize ez : W.dot k = z at hd fz rz hw ⊢
  have fA := fsub fW (fit_smul fz hk')
  have rA : (W - k.smul z).real = W.real - k.real.smul z.val := by rw [rsub, real_smul fz hk']
  generalize eA : W - k.smul z = A at hd fA rA ⊢
  have AK : A.real.dot k.real = 0 := by
    rw [rA, rz]; simp only [V3.dot, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] at KK ⊢; linear_combination (-(W.real.x * k.real.x + W.real.y * k.real.y + W.real.z * k.real.z)) * KK
  obtain ⟨Dd, dd⟩ := rootOf_eq (fit_dot fA fA) hd
  rw [real_dot fA fA] at Dd dd
  have d0' : d.val ≠ 0 := fun e => d0 ((Surd.isZero_spec Dd.1).2 e)
  have DD : d.val * d.val = A.real.dot A.real := by rw [Dd.2]; exact Real.mul_self_sqrt dd
  have Id := Surd.inv_spec Dd.1
  have fe := fit_smul Id.1 fA
  have re : (A.smul d.inv).real = A.real.smul d.val⁻¹ := by rw [real_smul Id.1 fA, Id.2]
  generalize ee : A.smul d.inv = e at fe re ⊢
  have EE : e.real.dot e.real = 1 := by
    rw [re]; simp only [V3.dot, smul_x, smul_y, smul_z] at DD ⊢; field_simp; linear_combination (-1 : ℝ) * DD
  have EK : e.real.dot k.real = 0 := by
    rw [re]; simp only [V3.dot, smul_x, smul_y, smul_z] at AK ⊢; linear_combination d.val⁻¹ * AK
  have Wr : W.real = k.real.smul z.val + e.real.smul d.val := by
    have : W.real = A.real + k.real.smul z.val := by
      rw [rA]; apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
    rw [this, re]; apply V3.ext' <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> field_simp <;> ring
  -- The third vector of the frame.
  have ff := fit_cross hk' fe
  have rf := real_cross hk' fe
  generalize ef : k.cross e = f at ff rf ⊢
  have FF : f.real.dot f.real = 1 := by
    rw [rf]; simp only [V3.dot, V3.cross] at KK EE EK ⊢
    linear_combination (e.real.x * e.real.x + e.real.y * e.real.y + e.real.z * e.real.z) * KK + EE -
      (e.real.x * k.real.x + e.real.y * k.real.y + e.real.z * k.real.z) * EK
  have FK : f.real.dot k.real = 0 := by rw [rf]; simp only [V3.dot, V3.cross]; ring
  have FE : f.real.dot e.real = 0 := by rw [rf]; simp only [V3.dot, V3.cross]; ring
  -- The slope of the cone.
  obtain ⟨G, kk⟩ := rootOf_eq hk hg
  have Ig := Surd.inv_spec G.1
  have HH : g.inv.val * g.inv.val * k2.val = 1 := by
    rw [Ig.2, G.2, ← mul_inv, Real.mul_self_sqrt kk, inv_mul_cancel₀ k0]
  -- The coefficients of the intersection curve.
  have Hh : g.inv.Eq g.inv.val := ⟨Ig.1, rfl⟩
  have Sx := Swing.one_eq.add (Hh.mul Hh)
  have s0 : 1 + g.inv.val * g.inv.val ≠ 0 := ne_of_gt (by nlinarith [mul_self_nonneg g.inv.val])
  have M := (Hh.mul (⟨fz, rfl⟩ : z.Eq z.val)).div Sx
  have Nn := Surd.Eq.div (⟨Dd.1, rfl⟩ : d.Eq d.val) Sx
  have WW : (W.dot W).Eq (W.real.dot W.real) := ⟨fit_dot fW fW, real_dot fW fW⟩
  have R0 := Nn.mul Nn
  have R1 := ((eqNat 2).mul M).mul Nn
  have R2 := (M.mul M).sub ((WW.sub (⟨hr, rfl⟩ : r2.Eq r2.val)).div Sx)
  have WW' : W.real.dot W.real = z.val * z.val + d.val * d.val := by
    rw [Wr]; simp only [V3.dot, add_x, add_y, add_z, smul_x, smul_y, smul_z] at KK EE EK ⊢
    linear_combination z.val * z.val * KK + d.val * d.val * EE + 2 * z.val * d.val * EK
  have EF : e.real.dot f.real = 0 := by rw [← FE]; simp only [V3.dot]; ring
  have KE : k.real.dot e.real = 0 := by rw [← EK]; simp only [V3.dot]; ring
  have KF : k.real.dot f.real = 0 := by rw [← FK]; simp only [V3.dot]; ring
  simp only [Along.underAt, R0.2, R1.2, R2.2, WW'] at hw
  rw [pointAt_flare rfl]
  simp only [Along.meanAt, M.2, Nn.2, Swing.zero_eq.2]
  generalize ZZ : g.inv.val * z.val / (1 + g.inv.val * g.inv.val) + d.val / (1 + g.inv.val * g.inv.val) * X +
    0 * Y + 0 * X * X + 0 * Y * Y + 0 * X * Y + w = Zv
  have sd : ∀ U : V3 ℝ, (k.real.smul Ln).dot U = Ln * U.dot k.real := fun U => by
    simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have ofv : ∀ x : Surd, (Arith.of x : ℝ) = x.val := fun _ => rfl
  have C := (Swing.one_eq.add (⟨hk, rfl⟩ : k2.Eq k2.val)).div (⟨fit_dot ha ha, da⟩ : (a.dot a).Eq (a.real.dot a.real))
  constructor
  · simp only [Surf.poly, of_real, ofv, C.2]
    rw [show c.real + (e.real.smul (Zv * X) + f.real.smul (Zv * Y) + k.real.smul (Zv * g.inv.val)) - c.real =
        e.real.smul (Zv * X) + f.real.smul (Zv * Y) + k.real.smul (Zv * g.inv.val) by
      apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring]
    rw [dot_frame, aK, dot_frame']
    simp only [sd, EE, FF, KK, EF, EK, FK]
    field_simp
    linear_combination (norm := skip) Zv ^ 2 * hXY - Zv ^ 2 * HH
    ring
  · simp only [Surf.poly, of_real, ofv]
    have oc : o.real = c.real + W.real := by
      rw [← eW, rsub]; apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
    rw [oc, Wr, show c.real + (e.real.smul (Zv * X) + f.real.smul (Zv * Y) + k.real.smul (Zv * g.inv.val)) -
        (c.real + (k.real.smul z.val + e.real.smul d.val)) =
        e.real.smul (Zv * X - d.val) + f.real.smul (Zv * Y) + k.real.smul (Zv * g.inv.val - z.val) by
      apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;> ring]
    rw [dot_frame, EE, FF, KK, EF, EK, FK]
    rw [← ZZ]
    linear_combination (norm := skip) (g.inv.val * z.val / (1 + g.inv.val * g.inv.val) +
      d.val / (1 + g.inv.val * g.inv.val) * X + 0 * Y + 0 * X * X + 0 * Y * Y + 0 * X * Y + w) ^ 2 * hXY +
      (1 + g.inv.val * g.inv.val) * hw
    field_simp
    ring

/-- `turnOf far t` is exactly the point `turnAt far t` of the half-angle tangent `t`, so it lies on the unit circle. -/
theorem turnOf_spec (far : Bool) (t : Rat) :
    (turnOf far t).1.Eq (turnAt far t).1 ∧ (turnOf far t).2.Eq (turnAt far t).2 ∧
      (turnAt far t).1 * (turnAt far t).1 + (turnAt far t).2 * (turnAt far t).2 = 1 := by
  have d0 : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
  refine ⟨⟨Surd.fit_ofRat _, ?_⟩, ⟨Surd.fit_ofRat _, ?_⟩, ?_⟩
  · simp only [turnOf, Surd.val_ofRat, turnAt]; cases far <;> simp <;> push_cast <;> ring
  · simp only [turnOf, Surd.val_ofRat, turnAt]; cases far <;> simp <;> push_cast <;> ring
  · cases far <;> simp only [turnAt, Bool.false_eq_true, if_true, if_false] <;> field_simp <;> ring

end LeanKernel
