import Proofs.Quadric

/-!
# Real roots of quadratics

This file proves that `Curve.roots a b c` gives exactly the real roots of `a x² + b x + c`, and that `Curve.turns a b c`
gives exactly the points `(cos θ, sin θ)` of the unit circle on the line `a cos θ + b sin θ + c = 0`. Every value
either gives is a solution, and every solution is among them, unless `a` and `b` are both zero.

## Main statements

* `LeanKernel.curve_roots_spec`: `Curve.roots` gives all the real roots of a quadratic, and only those.
* `LeanKernel.turns_spec`: `Curve.turns` gives all the intersections of the unit circle with a line, and only those.

## Tags

quadratic equation, discriminant, unit circle, line, exact arithmetic
-/

namespace LeanKernel
open Surd

/-- `Curve.roots a b c` gives exactly the real roots of `a x² + b x + c`: each value it gives is a root, and each root
is one it gives, unless `a` and `b` are both zero. -/
theorem curve_roots_spec {a b c : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) {l : List Surd}
    (h : Curve.roots a b c = .ok l) :
    (∀ r ∈ l, r.Fit ∧ a.val * r.val ^ 2 + b.val * r.val + c.val = 0) ∧
    (¬ (a.val = 0 ∧ b.val = 0) → ∀ x : ℝ, a.val * x ^ 2 + b.val * x + c.val = 0 → ∃ r ∈ l, r.val = x) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v4 : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
  unfold Curve.roots at h
  by_cases za : a.isZero = true
  · rw [if_pos za] at h
    have a0 := (isZero_spec ha).1 za
    by_cases zb : b.isZero = true
    · rw [if_pos zb] at h; cases h
      refine ⟨by simp, fun n => absurd ⟨a0, (isZero_spec hb).1 zb⟩ n⟩
    · rw [if_neg zb] at h; cases h
      have b0 : b.val ≠ 0 := fun z => zb ((isZero_spec hb).2 z)
      have q := div_spec hc hb
      refine ⟨fun r m => ?_, fun _ x e => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · rw [List.mem_singleton] at m; subst m
        refine ⟨(neg_fit q.1).1, ?_⟩
        rw [val_neg, q.2, a0]; field_simp; ring
      · rw [val_neg, q.2]; rw [a0] at e; field_simp; linarith
  · rw [if_neg za] at h
    have a0 : a.val ≠ 0 := fun z => za ((isZero_spec ha).2 z)
    have fD := (sub_fit (mf hb hb) (mf (mf four ha) hc)).1
    have eD : (b * b - 4 * a * c).val = b.val ^ 2 - 4 * a.val * c.val := by
      rw [val_sub, mv hb hb, mv (mf four ha) hc, mv four ha, v4]; ring
    have sD := sign_spec fD
    rw [eD] at sD
    have ik := inv_spec (mf two ha)
    rw [mv two ha, v2] at ik
    have key : ∀ x : ℝ, 4 * a.val * (a.val * x ^ 2 + b.val * x + c.val) = (2 * a.val * x + b.val) ^ 2 -
        (b.val ^ 2 - 4 * a.val * c.val) := fun x => by ring
    have at_ : ∀ r : ℝ, (2 * a.val * r + b.val) ^ 2 = b.val ^ 2 - 4 * a.val * c.val →
        a.val * r ^ 2 + b.val * r + c.val = 0 := fun r e => by
      have := key r; rw [e, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) a0)
    have back : ∀ x : ℝ, a.val * x ^ 2 + b.val * x + c.val = 0 →
        (2 * a.val * x + b.val) ^ 2 = b.val ^ 2 - 4 * a.val * c.val := fun x e => by
      have := key x; rw [e, mul_zero] at this; linarith
    have frac : ∀ (y : Surd), y.Fit → (y * (2 * a).inv).Fit ∧ (y * (2 * a).inv).val = y.val / (2 * a.val) :=
      fun y hy => ⟨mf hy ik.1, by rw [mv hy ik.1, ik.2]; ring⟩
    simp only at h
    split_ifs at h with n z
    · cases h
      refine ⟨by simp, fun _ x e => absurd (back x e) ?_⟩
      intro q; rw [sD] at n
      have : (b.val ^ 2 - 4 * a.val * c.val) < 0 := by
        rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · exact l
        · rw [l] at n; simp at n
        · rw [sign_pos l] at n; simp at n
      nlinarith [sq_nonneg (2 * a.val * x + b.val)]
    · cases h
      have D0 : b.val ^ 2 - 4 * a.val * c.val = 0 := by
        rw [sD] at z; rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · rw [sign_neg l] at z; simp at z
        · exact l
        · rw [sign_pos l] at z; simp at z
      obtain ⟨fr, vr⟩ := frac (-b) (neg_fit hb).1
      rw [val_neg] at vr
      refine ⟨fun r m => ?_, fun _ x e => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · rw [List.mem_singleton] at m; subst m
        refine ⟨fr, at_ _ ?_⟩
        rw [vr, D0]; field_simp; ring
      · have := back x e; rw [D0] at this
        have : 2 * a.val * x + b.val = 0 := by nlinarith [sq_nonneg (2 * a.val * x + b.val)]
        rw [vr]; field_simp; linarith
    · cases e : rootOf "where a line meets a surface" (b * b - 4 * a * c) with
      | error _ => rw [e] at h; cases h
      | ok r0 =>
      rw [e] at h; cases h
      obtain ⟨f0, v0⟩ := rootOf_spec fD e
      rw [eD] at v0
      have Dp : 0 ≤ b.val ^ 2 - 4 * a.val * c.val := by
        rw [sD] at n; rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · rw [sign_neg l] at n; simp at n
        · exact l.ge
        · exact l.le
      have sq : r0.val ^ 2 = b.val ^ 2 - 4 * a.val * c.val := by rw [v0, Real.sq_sqrt Dp]
      obtain ⟨f1, v1⟩ := frac (-b - r0) (sub_fit (neg_fit hb).1 f0).1
      obtain ⟨f2, v2'⟩ := frac (-b + r0) (add_fit (neg_fit hb).1 f0).1
      rw [val_sub, val_neg] at v1; rw [val_add, val_neg] at v2'
      refine ⟨fun r m => ?_, fun _ x e => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · refine ⟨f1, at_ _ ?_⟩; rw [v1, ← sq]; field_simp; ring
        · refine ⟨f2, at_ _ ?_⟩; rw [v2', ← sq]; field_simp; ring
      · have q := back x e; rw [← sq] at q
        have : (2 * a.val * x + b.val - r0.val) * (2 * a.val * x + b.val + r0.val) = 0 := by linear_combination q
        rcases mul_eq_zero.1 this with k | k
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
          rw [v2']; field_simp; linarith
        · refine ⟨_, List.mem_cons_self .., ?_⟩
          rw [v1]; field_simp; linarith

/-- `Curve.turns a b c` gives exactly the points of the unit circle where `a cos θ + b sin θ + c = 0`: each point it
gives is on the circle and on the line, and each point on both is one it gives, unless `a` and `b` are both zero. -/
theorem turns_spec {a b c : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) {l : List Curve.At} (h : Curve.turns a b c = .ok l) :
    (∀ t ∈ l, ∃ x y : Surd, t = Curve.At.turn x y ∧ x.Fit ∧ y.Fit ∧ x.val ^ 2 + y.val ^ 2 = 1 ∧ a.val * x.val + b.val * y.val + c.val = 0) ∧
    (¬ (a.val = 0 ∧ b.val = 0) → ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → a.val * X + b.val * Y + c.val = 0 →
      ∃ x y : Surd, Curve.At.turn x y ∈ l ∧ x.val = X ∧ y.val = Y) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  unfold Curve.turns at h
  have fn := (add_fit (mf ha ha) (mf hb hb)).1
  have en : (a * a + b * b).val = a.val ^ 2 + b.val ^ 2 := by rw [val_add, mv ha ha, mv hb hb]; ring
  by_cases z : (a * a + b * b).isZero = true
  · rw [if_pos z] at h; cases h
    refine ⟨by simp, fun nz => absurd ?_ nz⟩
    have := (isZero_spec fn).1 z; rw [en] at this
    exact ⟨by nlinarith [sq_nonneg a.val, sq_nonneg b.val], by nlinarith [sq_nonneg a.val, sq_nonneg b.val]⟩
  rw [if_neg z] at h
  have n0 : a.val ^ 2 + b.val ^ 2 ≠ 0 := fun q => z ((isZero_spec fn).2 (by rw [en]; exact q))
  have fD := (sub_fit fn (mf hc hc)).1
  have eD : (a * a + b * b - c * c).val = a.val ^ 2 + b.val ^ 2 - c.val ^ 2 := by rw [val_sub, en, mv hc hc]; ring
  have sD := sign_spec fD; rw [eD] at sD
  have ik := inv_spec fn; rw [en] at ik
  have m1 : (-(c * a) * (a * a + b * b).inv).Fit ∧ (-(c * a) * (a * a + b * b).inv).val = -(c.val * a.val) / (a.val ^ 2 + b.val ^ 2) :=
    ⟨mf (neg_fit (mf hc ha)).1 ik.1, by rw [mv (neg_fit (mf hc ha)).1 ik.1, ik.2, val_neg, mv hc ha]; ring⟩
  have m2 : (-(c * b) * (a * a + b * b).inv).Fit ∧ (-(c * b) * (a * a + b * b).inv).val = -(c.val * b.val) / (a.val ^ 2 + b.val ^ 2) :=
    ⟨mf (neg_fit (mf hc hb)).1 ik.1, by rw [mv (neg_fit (mf hc hb)).1 ik.1, ik.2, val_neg, mv hc hb]; ring⟩
  -- Each point of the line is the foot of the perpendicular from the origin plus `t` times the direction `(-b, a)`.
  have along : ∀ X Y : ℝ, a.val * X + b.val * Y + c.val = 0 → ∃ t, X = -(c.val * a.val) / (a.val ^ 2 + b.val ^ 2) - b.val * t ∧
      Y = -(c.val * b.val) / (a.val ^ 2 + b.val ^ 2) + a.val * t :=
    fun X Y e => ⟨(a.val * Y - b.val * X) / (a.val ^ 2 + b.val ^ 2), by field_simp; linear_combination a.val * e,
      by field_simp; linear_combination b.val * e⟩
  have circle : ∀ t : ℝ, (-(c.val * a.val) / (a.val ^ 2 + b.val ^ 2) - b.val * t) ^ 2 +
      (-(c.val * b.val) / (a.val ^ 2 + b.val ^ 2) + a.val * t) ^ 2 =
      c.val ^ 2 / (a.val ^ 2 + b.val ^ 2) + (a.val ^ 2 + b.val ^ 2) * t ^ 2 := fun t => by field_simp; ring
  have line : ∀ t : ℝ, a.val * (-(c.val * a.val) / (a.val ^ 2 + b.val ^ 2) - b.val * t) +
      b.val * (-(c.val * b.val) / (a.val ^ 2 + b.val ^ 2) + a.val * t) + c.val = 0 := fun t => by field_simp; ring
  -- The point with parameter `t` lies on the unit circle exactly when `(a² + b²)² t² = a² + b² - c²`.
  have on : ∀ t : ℝ, (-(c.val * a.val) / (a.val ^ 2 + b.val ^ 2) - b.val * t) ^ 2 +
      (-(c.val * b.val) / (a.val ^ 2 + b.val ^ 2) + a.val * t) ^ 2 = 1 ↔
      ((a.val ^ 2 + b.val ^ 2) * t) ^ 2 = a.val ^ 2 + b.val ^ 2 - c.val ^ 2 := fun t => by
    rw [circle]; constructor <;> intro e
    · field_simp at e; linear_combination e
    · field_simp; linear_combination e
  simp only at h
  split_ifs at h with neg zero
  · cases h
    refine ⟨by simp, fun _ X Y o e => ?_⟩
    obtain ⟨t, rfl, rfl⟩ := along X Y e
    rw [circle] at o
    have : a.val ^ 2 + b.val ^ 2 - c.val ^ 2 < 0 := by
      rw [sD] at neg; rcases lt_trichotomy (a.val ^ 2 + b.val ^ 2 - c.val ^ 2) 0 with l | l | l
      · exact l
      · rw [l] at neg; simp at neg
      · rw [sign_pos l] at neg; simp at neg
    have np : 0 < a.val ^ 2 + b.val ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm n0)
    have : c.val ^ 2 + (a.val ^ 2 + b.val ^ 2) ^ 2 * t ^ 2 = a.val ^ 2 + b.val ^ 2 := by
      field_simp at o; linear_combination o
    nlinarith [sq_nonneg ((a.val ^ 2 + b.val ^ 2) * t)]
  · cases h
    have D0 : a.val ^ 2 + b.val ^ 2 - c.val ^ 2 = 0 := by
      rw [sD] at zero; rcases lt_trichotomy (a.val ^ 2 + b.val ^ 2 - c.val ^ 2) 0 with l | l | l
      · rw [sign_neg l] at zero; simp at zero
      · exact l
      · rw [sign_pos l] at zero; simp at zero
    refine ⟨fun t m => ?_, fun _ X Y o e => ?_⟩
    · rw [List.mem_singleton] at m; subst m
      refine ⟨_, _, rfl, m1.1, m2.1, ?_, ?_⟩
      · rw [m1.2, m2.2]; have := (on 0).2 (by rw [D0]; ring); simpa using this
      · rw [m1.2, m2.2]; simpa using line 0
    · obtain ⟨t, rfl, rfl⟩ := along X Y e
      have := (on t).1 o; rw [D0] at this
      have t0 : t = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        exact (mul_eq_zero.1 this).resolve_left n0
      subst t0
      exact ⟨_, _, List.mem_singleton_self _, by rw [m1.2]; ring, by rw [m2.2]; ring⟩
  · cases e : rootOf "where a circle meets a surface" (a * a + b * b - c * c) with
    | error _ => rw [e] at h; cases h
    | ok r0 =>
    rw [e] at h; cases h
    obtain ⟨f0, v0⟩ := rootOf_spec fD e
    rw [eD] at v0
    have Dp : 0 ≤ a.val ^ 2 + b.val ^ 2 - c.val ^ 2 := by
      rw [sD] at neg; rcases lt_trichotomy (a.val ^ 2 + b.val ^ 2 - c.val ^ 2) 0 with l | l | l
      · rw [sign_neg l] at neg; simp at neg
      · exact l.ge
      · exact l.le
    have fr := mf f0 ik.1
    have vr : (r0 * (a * a + b * b).inv).val * (a.val ^ 2 + b.val ^ 2) = r0.val := by
      rw [mv f0 ik.1, ik.2]; field_simp
    have sq : ((a.val ^ 2 + b.val ^ 2) * (r0 * (a * a + b * b).inv).val) ^ 2 = a.val ^ 2 + b.val ^ 2 - c.val ^ 2 := by
      rw [mul_comm, vr, v0, Real.sq_sqrt Dp]
    have sq' : ((a.val ^ 2 + b.val ^ 2) * -(r0 * (a * a + b * b).inv).val) ^ 2 = a.val ^ 2 + b.val ^ 2 - c.val ^ 2 := by
      rw [← sq]; ring
    refine ⟨fun t m => ?_, fun _ X Y o e => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · refine ⟨_, _, rfl, (sub_fit m1.1 (mf hb fr)).1, (add_fit m2.1 (mf ha fr)).1, ?_, ?_⟩
        · rw [val_sub, val_add, m1.2, m2.2, mv hb fr, mv ha fr]; exact (on _).2 sq
        · rw [val_sub, val_add, m1.2, m2.2, mv hb fr, mv ha fr]; exact line _
      · refine ⟨_, _, rfl, (add_fit m1.1 (mf hb fr)).1, (sub_fit m2.1 (mf ha fr)).1, ?_, ?_⟩
        · rw [val_add, val_sub, m1.2, m2.2, mv hb fr, mv ha fr]
          have := (on (-(r0 * (a * a + b * b).inv).val)).2 sq'; rw [← this]; ring
        · rw [val_add, val_sub, m1.2, m2.2, mv hb fr, mv ha fr]
          have := line (-(r0 * (a * a + b * b).inv).val); rw [← this]; ring
    · obtain ⟨t, rfl, rfl⟩ := along X Y e
      have q := (on t).1 o; rw [← sq] at q
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 q with k | k
      · have : t = (r0 * (a * a + b * b).inv).val := mul_left_cancel₀ n0 k
        subst this
        exact ⟨_, _, List.mem_cons_self .., by rw [val_sub, m1.2, mv hb fr], by rw [val_add, m2.2, mv ha fr]⟩
      · have : t = -(r0 * (a * a + b * b).inv).val := mul_left_cancel₀ n0 (by rw [k]; ring)
        subst this
        exact ⟨_, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), by rw [val_add, m1.2, mv hb fr]; ring,
          by rw [val_sub, m2.2, mv ha fr]; ring⟩

end LeanKernel
