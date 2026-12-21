import Proofs.Slant
import Proofs.Side
import LeanKernel.Ops

/-!
# Conic segments of rational splines

This file proves three facts about the segments of a rational spline. A segment that the kernel classifies as a
circular arc is one along its whole length, and it lies on the side the kernel gives. A segment that it classifies as
straight is straight. Any other segment lies on the conic that the kernel builds from its control points.

## Main definitions

* `LeanKernel.conicAt`: one coordinate of a point on the rational quadratic curve with three control points.
* `LeanKernel.LegSays`: what a leg asserts about the points of a segment.

## Main statements

* `LeanKernel.conic_round`: a segment about a centre stays as far from it as its ends.
* `LeanKernel.conic_straight`: the case of a middle control point on the chord.
* `LeanKernel.blend_spec`: the conic built from three control points is zero all along the segment.
* `LeanKernel.conic_spec`: what the kernel's classification of a segment asserts holds.

## Tags

rational quadratic Bézier curve, conic, circular arc, NURBS
-/

namespace LeanKernel
open Solid

/-- One coordinate of the point at `t` on the rational quadratic curve with three control points. -/
noncomputable def conicAt (wa wb wp a b p t : ℝ) : ℝ :=
  (wa * (1 - t) ^ 2 * a + wb * (2 * t * (1 - t)) * b + wp * t ^ 2 * p) / (wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2)

section
variable {wa wb wp t : ℝ}

theorem conic_under (ha : 0 < wa) (hb : 0 < wb) (hp : 0 < wp) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 < wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2 := by
  have s0 : 0 ≤ 1 - t := by linarith
  have m : 0 ≤ wb * (2 * t * (1 - t)) := by positivity
  rcases lo.eq_or_lt with rfl | l
  · simpa using ha
  · have : 0 < wp * t ^ 2 := by positivity
    have : 0 ≤ wa * (1 - t) ^ 2 := by positivity
    linarith

/-- The point at `t` minus any other point is the same combination of the control points, each minus that point. -/
theorem conic_less (h : wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2 ≠ 0) (a b p c : ℝ) :
    conicAt wa wb wp a b p t - c = (wa * (1 - t) ^ 2 * (a - c) + wb * (2 * t * (1 - t)) * (b - c) + wp * t ^ 2 * (p - c)) /
      (wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2) := by
  unfold conicAt; rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring

/-- A segment about a centre, where the vectors from both ends to the centre are perpendicular to the segment there
and equally long. -/
theorem conic_round (h : wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2 ≠ 0) {a a' b b' p p' c c' : ℝ}
    (ea : (a - c) * (b - a) + (a' - c') * (b' - a') = 0) (ep : (p - c) * (p - b) + (p' - c') * (p' - b') = 0)
    (r : (a - c) ^ 2 + (a' - c') ^ 2 = (p - c) ^ 2 + (p' - c') ^ 2)
    (cos : 4 * (wb * wb) * ((b - a) * (b - a) + (b' - a') * (b' - a')) = wa * wp * ((p - a) * (p - a) + (p' - a') * (p' - a'))) :
    (conicAt wa wb wp a b p t - c) ^ 2 + (conicAt wa wb wp a' b' p' t - c') ^ 2 = (a - c) ^ 2 + (a' - c') ^ 2 := by
  rw [conic_less h, conic_less h, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 h)]
  linear_combination (4 * wa * wb * (1 - t) ^ 3 * t - 8 * wb ^ 2 * t ^ 2 * (1 - t) ^ 2 * 0 + 8 * wb ^ 2 * t ^ 2 * (1 - t) ^ 2) * ea
    - 4 * wb * wp * (1 - t) * t ^ 3 * ep + (-(wp ^ 2 * t ^ 4) - 2 * wb * wp * 2 * (1 - t) * t ^ 3 - wa * wp * (1 - t) ^ 2 * t ^ 2) * r
    + t ^ 2 * (1 - t) ^ 2 * cos

theorem conic_off (h : wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2 ≠ 0) (a a' b b' p p' : ℝ) :
    (conicAt wa wb wp a b p t - a) * (p' - a') - (conicAt wa wb wp a' b' p' t - a') * (p - a) =
      wb * (2 * t * (1 - t)) / (wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2) * ((b - a) * (p' - b') - (b' - a') * (p - b)) := by
  rw [conic_less h, conic_less h]; simp only [div_mul_eq_mul_div, ← sub_div]; congr 1; ring

/-- The case of a middle control point on the straight line between the ends. -/
theorem conic_straight (wa0 : 0 < wa) (wb0 : 0 < wb) (wp0 : 0 < wp) (lo : 0 ≤ t) (hi : t ≤ 1) {a a' b b' p p' : ℝ}
    (t0 : (b - a) * (p' - b') - (b' - a') * (p - b) = 0) (s0 : 0 ≤ (b - a) * (p - b) + (b' - a') * (p' - b')) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ conicAt wa wb wp a b p t = a + s * (p - a) ∧ conicAt wa wb wp a' b' p' t = a' + s * (p' - a') := by
  have w := conic_under wa0 wb0 wp0 lo hi
  have st : 0 ≤ t * (1 - t) := mul_nonneg lo (by linarith)
  have two : ∀ a b p : ℝ, conicAt wa wb wp a b p t = a + (conicAt wa wb wp a b p t - a) := fun _ _ _ => by ring
  by_cases z : (p - a) * (p - a) + (p' - a') * (p' - a') = 0
  · have z1 : p = a := by nlinarith [mul_self_nonneg (p - a), mul_self_nonneg (p' - a')]
    have z2 : p' = a' := by nlinarith [mul_self_nonneg (p - a), mul_self_nonneg (p' - a')]
    subst z1 z2
    have y1 : b = p := by nlinarith [mul_self_nonneg (b - p), mul_self_nonneg (b' - p')]
    have y2 : b' = p' := by nlinarith [mul_self_nonneg (b - p), mul_self_nonneg (b' - p')]
    subst y1 y2
    exact ⟨0, le_rfl, zero_le_one, by rw [two, conic_less w.ne']; simp, by rw [two, conic_less w.ne']; simp⟩
  -- We find how far along the chord the middle control point lies.
  obtain ⟨m, m0, m1, e1, e2⟩ : ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ b - a = m * (p - a) ∧ b' - a' = m * (p' - a') := by
    have pos : 0 < (p - a) * (p - a) + (p' - a') * (p' - a') := lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm z)
    refine ⟨((b - a) * (p - a) + (b' - a') * (p' - a')) / ((p - a) * (p - a) + (p' - a') * (p' - a')), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by nlinarith [mul_self_nonneg (b - a), mul_self_nonneg (b' - a')]) pos.le
    · rw [div_le_one pos]; nlinarith [mul_self_nonneg (p - b), mul_self_nonneg (p' - b')]
    · rw [div_mul_eq_mul_div, eq_div_iff z]; linear_combination (p' - a') * t0
    · rw [div_mul_eq_mul_div, eq_div_iff z]; linear_combination -(p - a) * t0
  refine ⟨(wb * (2 * t * (1 - t)) * m + wp * t ^ 2) / (wa * (1 - t) ^ 2 + wb * (2 * t * (1 - t)) + wp * t ^ 2), ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ wb * (2 * t * (1 - t)) * m := by have := mul_nonneg wb0.le st; nlinarith
    positivity
  · rw [div_le_one w]
    have : 0 ≤ wb * (2 * t * (1 - t)) := by nlinarith [mul_nonneg wb0.le st]
    nlinarith [mul_le_of_le_one_right this m1, mul_nonneg wa0.le (sq_nonneg (1 - t))]
  · rw [two, conic_less w.ne', e1]; ring
  · rw [two, conic_less w.ne', e2]; ring
end

/-- What a leg asserts about the points of a segment from `a` to `p`. -/
def LegSays (l : Leg) (a p : P2) (x y : ℝ → ℝ) : Prop :=
  match l with
  | .to q => q = p ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∃ s, 0 ≤ s ∧ s ≤ 1 ∧
      x t = a.1.val + s * (p.1.val - a.1.val) ∧ y t = a.2.val + s * (p.2.val - a.2.val)
  -- An arc is as far from the centre as both its ends, and right of the chord between them when it turns
  -- counterclockwise.
  | .arc c ccw q => q = p ∧ ∀ t, 0 ≤ t → t ≤ 1 →
      (x t - c.1.val) ^ 2 + (y t - c.2.val) ^ 2 = (a.1.val - c.1.val) ^ 2 + (a.2.val - c.2.val) ^ 2 ∧
      let off := (x t - a.1.val) * (p.2.val - a.2.val) - (y t - a.2.val) * (p.1.val - a.1.val)
      if ccw then 0 ≤ off else off ≤ 0
  -- A bend has nonnegative weights on the three control points, and the middle one squared is `4 w2` times the
  -- others' product.
  | .bend b w2 q => q = p ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ β ^ 2 = 4 * w2.val * (α * γ) ∧
      x t = α * a.1.val + β * b.1.val + γ * p.1.val ∧ y t = α * a.2.val + β * b.2.val + γ * p.2.val

/-- The conic built from three control points has the value `β² - 4 w2 α γ` at the point with weights `α β γ` on them.
This value is zero all along the segment. -/
theorem blend_spec {a b p : P2} {w2 : Surd} (a1 : a.1.Fit) (a2 : a.2.Fit) (b1 : b.1.Fit) (b2 : b.2.Fit) (p1 : p.1.Fit) (p2 : p.2.Fit)
    (hw : w2.Fit) (d : (b.1.val - a.1.val) * (p.2.val - a.2.val) - (b.2.val - a.2.val) * (p.1.val - a.1.val) ≠ 0)
    {α β γ : ℝ} (s : α + β + γ = 1) :
    let q := Conic.blend a b p w2
    let x := α * a.1.val + β * b.1.val + γ * p.1.val
    let y := α * a.2.val + β * b.2.val + γ * p.2.val
    q.xx.val * (x * x) + q.xy.val * (x * y) + q.yy.val * (y * y) + q.x.val * x + q.y.val * y + q.o.val = β ^ 2 - 4 * w2.val * (α * γ) := by
  have e : ∀ {x : Surd}, x.Fit → x.Eq x.val := fun h => ⟨h, rfl⟩
  have D := (((e b1).sub (e a1)).mul ((e p2).sub (e a2))).sub (((e b2).sub (e a2)).mul ((e p1).sub (e a1)))
  have line : ∀ {u v : P2}, u.1.Fit → u.2.Fit → v.1.Fit → v.2.Fit → _ := fun {u v} u1 u2 v1 v2 =>
    let X := ((e u2).sub (e v2)).div D
    let Y := ((e v1).sub (e u1)).div D
    And.intro X (And.intro Y ((X.mul (e u1)).add (Y.mul (e u2))).neg)
  obtain ⟨fx, fy, fo⟩ := line b1 b2 p1 p2
  obtain ⟨gx, gy, go⟩ := line p1 p2 a1 a2
  obtain ⟨hx, hy, ho⟩ := line a1 a2 b1 b2
  have part : ∀ {c e' f g h i : Surd} {c' e'' f' g' h' i' : ℝ}, c.Eq c' → e'.Eq e'' → f.Eq f' → g.Eq g' → h.Eq h' → i.Eq i' → _ :=
    fun cg eg cf eh ef ch => (cg.mul eg).sub (((eqNat 2).mul (e hw)).mul ((cf.mul eh).add (ef.mul ch)))
  intro q x y
  have q1 := (part gx gx fx hx fx hx).2
  have q2 := ((eqNat 2).mul (part gx gy fx hy fy hx)).2
  have q3 := (part gy gy fy hy fy hy).2
  have q4 := ((eqNat 2).mul (part gx go fx ho fo hx)).2
  have q5 := ((eqNat 2).mul (part gy go fy ho fo hy)).2
  have q6 := (part go go fo ho fo ho).2
  have r : ∀ {a b c d e f a' b' c' d' e' f' X Y Z : ℝ}, a = a' → b = b' → c = c' → d = d' → e = e' → f = f' →
      a' * X + b' * Y + c' * Z + d' * x + e' * y + f' = β ^ 2 - 4 * w2.val * (α * γ) →
      a * X + b * Y + c * Z + d * x + e * y + f = β ^ 2 - 4 * w2.val * (α * γ) := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl h; exact h
  refine r q1 q2 q3 q4 q5 q6 ?_
  -- Each line gives one of the weights.
  have key : ∀ {fx fy fo gx gy go hx hy ho : ℝ}, fx * x + fy * y + fo = α → gx * x + gy * y + go = β → hx * x + hy * y + ho = γ →
      (gx * gx - 2 * w2.val * (fx * hx + fx * hx)) * (x * x) + 2 * (gx * gy - 2 * w2.val * (fx * hy + fy * hx)) * (x * y) +
        (gy * gy - 2 * w2.val * (fy * hy + fy * hy)) * (y * y) + 2 * (gx * go - 2 * w2.val * (fx * ho + fo * hx)) * x +
        2 * (gy * go - 2 * w2.val * (fy * ho + fo * hy)) * y + (go * go - 2 * w2.val * (fo * ho + fo * ho)) =
      β ^ 2 - 4 * w2.val * (α * γ) := fun F G H => by rw [← F, ← G, ← H]; ring
  obtain rfl : α = 1 - β - γ := by linarith
  have flat : ∀ {n m k X : ℝ}, n * x + m * y - k = X * ((b.1.val - a.1.val) * (p.2.val - a.2.val) - (b.2.val - a.2.val) * (p.1.val - a.1.val)) →
      n / ((b.1.val - a.1.val) * (p.2.val - a.2.val) - (b.2.val - a.2.val) * (p.1.val - a.1.val)) * x +
        m / ((b.1.val - a.1.val) * (p.2.val - a.2.val) - (b.2.val - a.2.val) * (p.1.val - a.1.val)) * y -
        k / ((b.1.val - a.1.val) * (p.2.val - a.2.val) - (b.2.val - a.2.val) * (p.1.val - a.1.val)) = X := fun h => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sub_div, h, mul_div_cancel_right₀ _ d]
  have pull : ∀ {n m u v D : ℝ}, -(n / D * u + m / D * v) = -((n * u + m * v) / D) := fun {n m u v D} => by ring
  apply key <;> rw [pull, ← sub_eq_add_neg] <;> apply flat <;> simp only [x, y] <;> ring

theorem conic_spec {a b p : P2} {wa wb wp : Surd} {l : Leg} (a1 : a.1.Fit) (a2 : a.2.Fit) (b1 : b.1.Fit) (b2 : b.2.Fit)
    (p1 : p.1.Fit) (p2 : p.2.Fit) (ha : wa.Fit) (hb : wb.Fit) (hp : wp.Fit) (h : Leg.conic (a, wa) (b, wb) (p, wp) = .ok l) :
    LegSays l a p (conicAt wa.val wb.val wp.val a.1.val b.1.val p.1.val) (conicAt wa.val wb.val wp.val a.2.val b.2.val p.2.val) := by
  have e : ∀ {x : Surd}, x.Fit → x.Eq x.val := fun h => ⟨h, rfl⟩
  have u1 := (e b1).sub (e a1); have u2 := (e b2).sub (e a2)
  have v1 := (e p1).sub (e b1); have v2 := (e p2).sub (e b2)
  have d1 := (e p1).sub (e a1); have d2 := (e p2).sub (e a2)
  have turn := (u1.mul v2).sub (u2.mul v1)
  have uv := (u1.mul v1).add (u2.mul v2)
  have uu := (u1.mul u1).add (u2.mul u2)
  have vv := (v1.mul v1).add (v2.mul v2)
  have dd := (d1.mul d1).add (d2.mul d2)
  have ud := (u1.mul d1).add (u2.mul d2)
  have k := ud.div turn
  have cx := (e p1).sub (v2.mul k)
  have cy := (e p2).add (v1.mul k)
  have eqs : ∀ {x y : Surd} {v w : ℝ}, x.Eq v → y.Eq w → ((x == y) = true ↔ v = w) := fun i j => by
    rw [Surd.beq_spec i.1 j.1, i.2, j.2]
  have ge : ∀ {x : Surd} {v : ℝ}, x.Eq v → (x.sign ≥ 0 ↔ 0 ≤ v) := fun i => by
    have z : ∀ s : SignType, (s : ℤ) ≥ 0 ↔ s ≠ -1 := by decide
    rw [Surd.sign_spec i.1, z, Ne, sign_eq_neg_one_iff, i.2, not_lt]
  unfold Leg.conic at h
  dsimp only at h
  have no : ∀ {k : Refusal.Kind} {m : String} {o : List Refusal.Operand}, (refuse k m o : Res Leg) ≠ .ok l :=
    fun h => by cases h
  by_cases c0 : (!(decide (wa.sign > 0) && decide (wb.sign > 0) && decide (wp.sign > 0))) = true
  · rw [ite_eq_left c0] at h; exact absurd h no
  rw [ite_eq_right c0] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_iff, (e ha).pos_iff, (e hb).pos_iff, (e hp).pos_iff] at c0
  obtain ⟨⟨wa0, wb0⟩, wp0⟩ := c0
  split at h
  · rename_i c1
    simp only [Bool.and_eq_true, decide_eq_true_iff, turn.isZero, ge uv] at c1
    obtain ⟨t0, s0⟩ := c1
    obtain rfl := Except.ok.inj h
    refine ⟨rfl, fun t lo hi => ?_⟩
    exact conic_straight wa0 wb0 wp0 lo hi t0 s0
  split at h
  · rename_i c2
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, turn.isZero, eqs uu vv,
      eqs (((eqNat 4).mul ((e hb).mul (e hb))).mul uu) (((e ha).mul (e hp)).mul dd)] at c2
    obtain ⟨⟨t0, same⟩, cos⟩ := c2
    obtain rfl := Except.ok.inj h
    refine ⟨rfl, fun t lo hi => ?_⟩
    have w := conic_under wa0 wb0 wp0 lo hi
    dsimp only
    rw [cx.2, cy.2, conic_off w.ne']
    have k0 := div_mul_cancel₀ ((b.1.val - a.1.val) * (p.1.val - a.1.val) + (b.2.val - a.2.val) * (p.2.val - a.2.val)) t0
    have part : 0 ≤ wb.val * (2 * t * (1 - t)) / (wa.val * (1 - t) ^ 2 + wb.val * (2 * t * (1 - t)) + wp.val * t ^ 2) :=
      div_nonneg (by nlinarith [mul_nonneg wb0.le (mul_nonneg lo (by linarith : (0 : ℝ) ≤ 1 - t))]) w.le
    constructor
    · generalize ((b.1.val - a.1.val) * (p.1.val - a.1.val) + (b.2.val - a.2.val) * (p.2.val - a.2.val)) / _ = k at k0 ⊢
      refine conic_round w.ne' ?_ ?_ ?_ cos
      · linear_combination k0
      · ring
      · linear_combination -2 * k0 - same
    · split_ifs with c
      · exact mul_nonneg part (turn.pos_iff.1 (by simpa using c)).le
      · exact mul_nonpos_of_nonneg_of_nonpos part (not_lt.1 fun l => c (by simpa using turn.pos_iff.2 l))
  split at h
  · exact absurd h no
  · obtain rfl := Except.ok.inj h
    refine ⟨rfl, fun t lo hi => ?_⟩
    have w := conic_under wa0 wb0 wp0 lo hi
    have st : 0 ≤ t * (1 - t) := mul_nonneg lo (by linarith)
    refine ⟨wa.val * (1 - t) ^ 2 / _, wb.val * (2 * t * (1 - t)) / _, wp.val * t ^ 2 / _, div_nonneg (by positivity) w.le,
      div_nonneg (mul_nonneg wb0.le (by nlinarith)) w.le, div_nonneg (by positivity) w.le, ?_, ?_, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_self w.ne']
    · rw [(((e hb).mul (e hb)).div ((e ha).mul (e hp))).2]
      have := w.ne'
      field_simp
      ring
    all_goals unfold conicAt; ring

end LeanKernel
