import Proofs.Angle
import Proofs.Half
import Proofs.Ends
import Proofs.First

/-!
# Integrals of a square root between two angles

This file proves that `swept` gives the integral of `√(p cos² θ + q cos θ + r)`, with a weight or times the sine, as
the angle goes counter-clockwise from one unit vector `(cos, sin)` to another. It splits the range into pieces on which
the sine keeps its sign, so that the cosine determines the angle on each.

## Main definitions

* `LeanKernel.place x y`: the angle in `[0, 2π)` of the unit vector `(x, y)`.
* `LeanKernel.swungBy`: the integrand of `swept`, the weight times the root, optionally times the sine.

## Main statements

* `LeanKernel.angle_place`: `Coedge.angle a b` is the counter-clockwise angle from `a` to `b`, in `(0, 2π]`.
* `LeanKernel.rootFirst_ends`: the difference of two values of `Face.rootFirst` is the integral of `x √R`.
* `LeanKernel.sweptHalf_eq`: each piece of `swept` is the integral over its half of the circle.
* `LeanKernel.swept_spec`: `swept` is the integral of the root from one angle to the other.

## Tags

integral, angle, square root, circle, periodicity
-/

namespace LeanKernel
open Real Set

/-- Two angles in `(0, 2π]` with the same cosine and the same sine are equal. -/
theorem turn_unique {x y : ℝ} (x0 : 0 < x) (x1 : x ≤ 2 * π) (y0 : 0 < y) (y1 : y ≤ 2 * π) (c : cos x = cos y)
    (s : sin x = sin y) : x = y := by
  have : cos (x - y) = 1 := by rw [cos_sub, c, s]; linear_combination sin_sq_add_cos_sq y
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 this
  have p := pi_pos
  have l : (n : ℝ) * (2 * π) < 2 * π := by rw [hn]; linarith
  have g : -(2 * π) < (n : ℝ) * (2 * π) := by rw [hn]; linarith
  have : n = 0 := by
    have a : (n : ℝ) < 1 := by nlinarith
    have b : -1 < (n : ℝ) := by nlinarith
    exact_mod_cast (show n = 0 by
      have : n < 1 := by exact_mod_cast a
      have : -1 < n := by exact_mod_cast b
      omega)
  rw [this] at hn; simp at hn; linarith

/-- `place x y` is the angle in `[0, 2π)` of the unit vector `(x, y)`. It is `arccos x` when `y` is positive, or zero
with `x` positive, and `2π - arccos x` otherwise. -/
noncomputable def place (x y : ℝ) : ℝ := if 0 < y ∨ (y = 0 ∧ 0 < x) then arccos x else 2 * π - arccos x

theorem place_spec {x y : ℝ} (u : x ^ 2 + y ^ 2 = 1) :
    cos (place x y) = x ∧ sin (place x y) = y ∧ 0 ≤ place x y ∧ place x y < 2 * π ∧
      ((0 < y ∨ (y = 0 ∧ 0 < x)) → place x y = arccos x ∧ place x y < π) ∧
      (¬ (0 < y ∨ (y = 0 ∧ 0 < x)) → place x y = 2 * π - arccos x ∧ π ≤ place x y) := by
  have x1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have x2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have sq : √(1 - x ^ 2) = |y| := by rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have p := pi_pos
  unfold place
  split_ifs with h
  · have y0 : 0 ≤ y := by rcases h with h | h; exact h.le; exact h.1.ge
    have lt : arccos x < π := by
      rcases h with h | ⟨h0, h1⟩
      · have : -1 < x := by
          rcases eq_or_lt_of_le x1 with e | e
          · rw [← e] at u; nlinarith
          · exact e
        exact arccos_lt_pi.2 this
      · have : x = 1 := by rw [h0] at u; nlinarith
        rw [this, arccos_one]; exact p
    refine ⟨cos_arccos x1 x2, by rw [sin_arccos, sq, abs_of_nonneg y0], arccos_nonneg x, by linarith, fun _ => ⟨rfl, lt⟩,
      fun k => absurd h k⟩
  · push Not at h
    have y0 : y ≤ 0 := h.1
    have pos : 0 < arccos x := by
      apply arccos_pos.2
      by_contra k; push Not at k
      have : x = 1 := le_antisymm x2 k
      have : y = 0 := by rw [this] at u; nlinarith
      exact absurd (h.2 this) (by linarith)
    refine ⟨by rw [cos_sub, cos_two_pi, sin_two_pi, cos_arccos x1 x2]; ring,
      by rw [sin_sub, cos_two_pi, sin_two_pi, sin_arccos, sq, abs_of_nonpos y0]; ring, by linarith [arccos_le_pi x],
      by linarith, fun k => absurd k (by push Not; exact h), fun _ => ⟨rfl, by linarith [arccos_le_pi x]⟩⟩

/-- The angle `Coedge.angle a b` is the counter-clockwise angle from `a` to `b`. It is the difference of their places,
plus `2π` when `b` does not come after `a`. -/
theorem angle_place {a b : Turn} (h1 : a.1.Fit) (h2 : a.2.Fit) (h3 : b.1.Fit) (h4 : b.2.Fit)
    (ua : a.1.val ^ 2 + a.2.val ^ 2 = 1) (ub : b.1.val ^ 2 + b.2.val ^ 2 = 1) :
    (Coedge.angle a b).val = place b.1.val b.2.val - place a.1.val a.2.val +
      if place a.1.val a.2.val < place b.1.val b.2.val then 0 else 2 * π := by
  obtain ⟨-, l, h, c, s⟩ := angle_spec h1 h2 h3 h4 ua ub
  obtain ⟨ca, sa, a0, a1, -⟩ := place_spec ua
  obtain ⟨cb, sb, b0, b1, -⟩ := place_spec ub
  have p := pi_pos
  refine turn_unique l h ?_ ?_ ?_ ?_
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · rw [c]; split_ifs
    · rw [add_zero, cos_sub, ca, cb, sa, sb]; ring
    · rw [cos_add_two_pi, cos_sub, ca, cb, sa, sb]; ring
  · rw [s]; split_ifs
    · rw [add_zero, sin_sub, ca, cb, sa, sb]; ring
    · rw [sin_add_two_pi, sin_sub, ca, cb, sa, sb]; ring

/-- For a `2π`-periodic integrand, an integral starting from any angle with a given cosine and sine equals the integral
starting from the `place` of that unit vector. -/
theorem from_place {F : ℝ → ℝ} (per : ∀ θ, F (θ + 2 * π) = F θ) {x y α A : ℝ} (u : x ^ 2 + y ^ 2 = 1)
    (cα : cos α = x) (sα : sin α = y) :
    ∫ θ in α..α + A, F θ = ∫ θ in place x y..place x y + A, F θ := by
  obtain ⟨c, s, -⟩ := place_spec u
  have : cos (α - place x y) = 1 := by rw [cos_sub, cα, sα, c, s]; linear_combination u
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 this
  have pn : ∀ θ, F (θ + n * (2 * π)) = F θ := fun θ => (Function.Periodic.int_mul (show Function.Periodic F (2 * π)
    from per) n) θ
  have e := intervalIntegral.integral_comp_add_right (a := place x y) (b := place x y + A) (fun θ => F θ) (n * (2 * π))
  simp only [pn] at e
  rw [e]; congr 1 <;> linarith

/-- The integral over angles of `sin θ * g (cos θ)` is the integral of `g` over the cosines. -/
theorem sine_sub {g : ℝ → ℝ} (hg : Continuous g) {lo hi : ℝ} (l1 : -1 ≤ lo) (h1 : hi ≤ 1) (l2 : lo ≤ 1) (h2 : -1 ≤ hi) :
    ∫ θ in arccos hi..arccos lo, sin θ * g (cos θ) = ∫ c in lo..hi, g c := by
  have := intervalIntegral.integral_comp_mul_deriv (a := arccos hi) (b := arccos lo) (f := cos) (f' := fun x => -sin x)
    (g := g) (fun x _ => hasDerivAt_cos x) (continuous_sin.neg.continuousOn) hg
  rw [cos_arccos h2 h1, cos_arccos l1 l2] at this
  rw [intervalIntegral.integral_symm hi lo, ← this, ← intervalIntegral.integral_neg]
  congr 1; funext θ; simp only [Function.comp]; ring

/-- `first` is continuous on an interval on which the radicand is nonnegative. -/
theorem first_cont {a b c lo hi : ℝ} (nn : ∀ x ∈ Icc lo hi, 0 ≤ a * x * x + b * x + c) :
    ContinuousOn (first a b c) (Icc lo hi) := by
  have r : Continuous fun h => √(a * h * h + b * h + c) := Real.continuous_sqrt.comp (by fun_prop)
  by_cases a0 : a = 0
  · by_cases b0 : b = 0
    · have e : first a b c = fun h => √(a * h * h + b * h + c) * h * h / 2 := by funext x; simp [first, a0, b0]
      rw [e]; exact Continuous.continuousOn (((r.mul continuous_id).mul continuous_id).div_const _)
    · have e : first a b c = fun h => 2 * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) *
          √(a * h * h + b * h + c) * (3 * b * h - 2 * c) / (15 * b * b) := by funext x; simp [first, a0, b0]
      rw [e]
      exact Continuous.continuousOn (((((continuous_const.mul r).mul r).mul r).mul
        ((continuous_const.mul continuous_id).sub continuous_const)).div_const _)
  · have e : first a b c = fun h => √(a * h * h + b * h + c) * √(a * h * h + b * h + c) * √(a * h * h + b * h + c) /
        (3 * a) - b / (2 * a) * slant a b c h := by funext x; simp [first, a0]
    rw [e]
    exact (Continuous.continuousOn (((r.mul r).mul r).div_const _)).sub (continuousOn_const.mul (slant_cont nn))

/-- The difference of two values of `Face.rootFirst` is the integral of `x` times the root between them, wherever the
radicand is nonnegative, including up to points where it vanishes. -/
theorem rootFirst_ends {a b c lo hi : Surd} {s t : Val} {a' b' c' lo' hi' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hc : c.Eq c')
    (hl : lo.Eq lo') (hh : hi.Eq hi') (le : lo' ≤ hi') (nn : ∀ x ∈ Icc lo' hi', 0 ≤ a' * x * x + b' * x + c')
    (e : Face.rootFirst a b c lo = .ok s) (f : Face.rootFirst a b c hi = .ok t) :
    (t - s).Eq (∫ x in lo'..hi', x * √(a' * x * x + b' * x + c')) := by
  have S := rootFirst_eq ha hb hc hl (nn _ ⟨le_rfl, le⟩) e
  have T := rootFirst_eq ha hb hc hh (nn _ ⟨le, le_rfl⟩) f
  by_cases z : a' = 0 ∧ b' = 0 ∧ c' = 0
  · obtain ⟨rfl, rfl, rfl⟩ := z
    have := T.sub S; simpa [first] using this
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (first a' b' c') _ le (zeros_countable z)
    (first_cont nn)]
  · exact T.sub S
  · intro x ⟨hx, k⟩
    exact first_deriv (lt_of_le_of_ne (nn x (Ioo_subset_Icc_self hx)) (Ne.symm k))
  · exact (by fun_prop : Continuous fun x => x * √(a' * x * x + b' * x + c')).intervalIntegrable _ _

/-- `swungBy W p q r sine θ` is the integrand of `swept`: the weight times the root, also times the sine when `sine`
holds. -/
noncomputable def swungBy (W : ℝ → ℝ) (p q r : ℝ) (sine : Bool) (θ : ℝ) : ℝ :=
  (if sine then sin θ else 1) * swung W p q r θ

theorem swungBy_period (W : ℝ → ℝ) (p q r : ℝ) (sine : Bool) (θ : ℝ) :
    swungBy W p q r sine (θ + 2 * π) = swungBy W p q r sine θ := by
  simp only [swungBy, swung, sin_add_two_pi, cos_add_two_pi]

theorem swungBy_back (W : ℝ → ℝ) (p q r : ℝ) (sine : Bool) (θ : ℝ) :
    swungBy W p q r sine (2 * π - θ) = (if sine then -1 else 1) * swungBy W p q r sine θ := by
  simp only [swungBy, swung, sin_two_pi_sub, cos_two_pi_sub]; split_ifs <;> ring

/-- One piece of `swept`, on one half of the circle, is the integral over the angles there: from the cosine `hi` to
`lo` on the upper half, or from `lo` to `hi` on the lower half. -/
theorem sweptHalf_eq {p q r lo hi : Surd} {w : Weight} {sine above : Bool} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (hl : lo.Fit) (hh : hi.Fit) (l1 : -1 ≤ lo.val) (lh : lo.val ≤ hi.val) (h1 : hi.val ≤ 1)
    (hk : ∀ k, w = .«over» k → k.Fit ∧ 1 < |k.val|) (hs : sine = true → w = .one ∨ w = .cos)
    (nq : ∀ s ∈ Icc lo.val hi.val, 0 ≤ p.val * s ^ 2 + q.val * s + r.val) {v : Val}
    (e : sweptHalf p q r w sine above lo hi = .ok v) :
    v.Eq (if above then ∫ θ in arccos hi.val..arccos lo.val, swungBy w.val p.val q.val r.val sine θ
      else ∫ θ in 2 * π - arccos lo.val..2 * π - arccos hi.val, swungBy w.val p.val q.val r.val sine θ) := by
  have back : ∫ θ in 2 * π - arccos lo.val..2 * π - arccos hi.val, swungBy w.val p.val q.val r.val sine θ =
      (if sine then -1 else 1) * ∫ θ in arccos hi.val..arccos lo.val, swungBy w.val p.val q.val r.val sine θ := by
    rw [← intervalIntegral.integral_comp_sub_left (fun θ => swungBy w.val p.val q.val r.val sine θ) (2 * π)]
    simp only [swungBy_back, intervalIntegral.integral_const_mul]
  rw [back]
  unfold sweptHalf at e
  cases sine
  · simp only [Bool.not_false, ite_true] at e
    have S := swing_spec hp hq hr hl hh l1 lh h1 hk nq e
    simp only [swungBy, Bool.false_eq_true, ite_false, one_mul]
    split_ifs <;> exact S
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at e
    have hq' : q.Eq q.val := ⟨hq, rfl⟩
    have nn : ∀ x ∈ Icc lo.val hi.val, 0 ≤ p.val * x * x + q.val * x + r.val := fun x hx => by
      have := nq x hx; linarith [show p.val * x * x = p.val * x ^ 2 by ring]
    -- With the sine, the integral over the angles is the integral over the cosines.
    have I : ∀ W : ℝ → ℝ, Continuous W → ∫ θ in arccos hi.val..arccos lo.val, swungBy W p.val q.val r.val true θ =
        ∫ x in lo.val..hi.val, W x * √(p.val * x * x + q.val * x + r.val) := fun W hW => by
      have := sine_sub (g := fun x => W x * √(p.val * x * x + q.val * x + r.val)) (by fun_prop) l1 h1 (lh.trans h1)
        (l1.trans lh)
      rw [← this]; congr 1; funext θ; simp only [swungBy, swung, ite_true]; ring_nf
    rcases hs rfl with rfl | rfl
    · simp only [show ((Weight.one == Weight.cos) = true) = False by decide, ite_false] at e
      cases es : Face.rootSum p q r hi with
      | error _ => rw [es] at e; simp [bind, Except.bind] at e
      | ok t =>
      cases el : Face.rootSum p q r lo with
      | error _ => rw [es, el] at e; simp [bind, Except.bind] at e
      | ok s =>
      rw [es, el] at e
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      have R := rootSum_ends ⟨hp, rfl⟩ hq' ⟨hr, rfl⟩ ⟨hl, rfl⟩ ⟨hh, rfl⟩ lh nn el es
      rw [I Weight.one.val continuous_const]
      simp only [Weight.val, one_mul, ite_true, neg_one_mul]
      split_ifs
      · exact R
      · exact R.neg
    · simp only [show ((Weight.cos == Weight.cos) = true) = True by decide, ite_true] at e
      cases es : Face.rootFirst p q r hi with
      | error _ => rw [es] at e; simp [bind, Except.bind] at e
      | ok t =>
      cases el : Face.rootFirst p q r lo with
      | error _ => rw [es, el] at e; simp [bind, Except.bind] at e
      | ok s =>
      rw [es, el] at e
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      have R := rootFirst_ends ⟨hp, rfl⟩ hq' ⟨hr, rfl⟩ ⟨hl, rfl⟩ ⟨hh, rfl⟩ lh nn el es
      rw [I Weight.cos.val continuous_id]
      simp only [Weight.val, ite_true, neg_one_mul]
      split_ifs
      · exact R
      · exact R.neg

theorem swungBy_cont {w : Weight} (hk : ∀ k, w = .«over» k → k.Fit ∧ 1 < |k.val|) (p q r : ℝ) (sine : Bool) :
    Continuous (swungBy w.val p q r sine) := by
  have R : Continuous fun θ => √(p * cos θ ^ 2 + q * cos θ + r) := Real.continuous_sqrt.comp (by fun_prop)
  have W : Continuous fun θ => w.val (cos θ) := by
    cases w with
    | one => exact continuous_const
    | cos => exact continuous_cos
    | square => exact continuous_cos.pow 2
    | «over» k =>
      obtain ⟨-, k1⟩ := hk k rfl
      exact continuous_const.div (continuous_cos.add continuous_const) fun θ h => by
        have := neg_one_le_cos θ; have := cos_le_one θ
        have h' : cos θ + k.val = 0 := h
        rcases lt_abs.1 k1 with l | l <;> linarith
  unfold swungBy swung
  cases sine
  · exact continuous_const.mul (W.mul R)
  · exact continuous_sin.mul (W.mul R)

theorem place_one : place 1 0 = 0 := by simp [place, arccos_one]
theorem place_neg_one : place (-1) 0 = π := by simp [place, arccos_neg_one]; ring

/-- Two integrals over adjacent intervals add up to the integral over their union. -/
theorem Val.Eq.adjacent {F : ℝ → ℝ} (hF : Continuous F) {h t : Val} {a s s' x : ℝ}
    (H : h.Eq (∫ θ in a..s, F θ)) (T : t.Eq (∫ θ in s..s + s', F θ)) (k : a + x = s + s') :
    (h + t).Eq (∫ θ in a..a + x, F θ) := by
  rw [k, ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a s) (hF.intervalIntegrable _ _)]
  exact H.add T

/-- `swept` gives the integral of the root, with the weight or times the sine, over the angles counter-clockwise from
one unit vector to the other, a full revolution when they coincide. This holds when the radicand is nonnegative for
every cosine, for any fuel with which `swept` returns a value. -/
theorem swept_spec {p q r : Surd} {w : Weight} {sine : Bool} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (hk : ∀ k, w = .«over» k → k.Fit ∧ 1 < |k.val|) (hs : sine = true → w = .one ∨ w = .cos)
    (nq : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ p.val * s ^ 2 + q.val * s + r.val) :
    ∀ (fuel : ℕ) (a b : Turn) (α : ℝ) {v : Val}, a.1.Fit → a.2.Fit → b.1.Fit → b.2.Fit →
      a.1.val ^ 2 + a.2.val ^ 2 = 1 → b.1.val ^ 2 + b.2.val ^ 2 = 1 → cos α = a.1.val → sin α = a.2.val →
      swept p q r w sine fuel a b = .ok v →
      v.Eq (∫ θ in α..α + (Coedge.angle a b).val, swungBy w.val p.val q.val r.val sine θ) := by
  have Fc := swungBy_cont hk p.val q.val r.val sine
  have half : ∀ {lo hi : Surd} {above : Bool}, lo.Fit → hi.Fit → -1 ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ 1 →
      ∀ {v : Val}, sweptHalf p q r w sine above lo hi = .ok v →
      v.Eq (if above then ∫ θ in arccos hi.val..arccos lo.val, swungBy w.val p.val q.val r.val sine θ
        else ∫ θ in 2 * π - arccos lo.val..2 * π - arccos hi.val, swungBy w.val p.val q.val r.val sine θ) :=
    fun hl hh l1 lh h1 _ e => sweptHalf_eq hp hq hr hl hh l1 lh h1 hk hs
      (fun s m => nq s ⟨l1.trans m.1, m.2.trans h1⟩) e
  have m1 : (-1 : Surd).Eq (-1) := Swing.one_eq.neg
  have z : (0 : Surd).Eq 0 := Swing.zero_eq
  have o1 : (1 : Surd).Eq 1 := Swing.one_eq
  have pp := pi_pos
  intro fuel
  induction fuel with
  | zero => intro a b α v _ _ _ _ _ _ _ _ e; simp [swept] at e
  | succ fuel ih =>
  intro a b α v h1 h2 h3 h4 ua ub cα sα e
  rw [from_place (swungBy_period _ _ _ _ _) ua cα sα, angle_place h1 h2 h3 h4 ua ub]
  obtain ⟨-, -, a0, a2pi, aU, aL⟩ := place_spec ua
  obtain ⟨-, -, b0, b2pi, bU, bL⟩ := place_spec ub
  have ea1 : a.1.Eq a.1.val := ⟨h1, rfl⟩
  have ea2 : a.2.Eq a.2.val := ⟨h2, rfl⟩
  have eb1 : b.1.Eq b.1.val := ⟨h3, rfl⟩
  have eb2 : b.2.Eq b.2.val := ⟨h4, rfl⟩
  have x1 : -1 ≤ a.1.val := by nlinarith [sq_nonneg a.2.val]
  have x2 : a.1.val ≤ 1 := by nlinarith [sq_nonneg a.2.val]
  have y1 : -1 ≤ b.1.val := by nlinarith [sq_nonneg b.2.val]
  have y2 : b.1.val ≤ 1 := by nlinarith [sq_nonneg b.2.val]
  -- Where `b` lies when its cosine is `1` or `-1`.
  have at1 : b.1.val = 1 → b.2.val = 0 := fun k => by rw [k] at ub; nlinarith
  have atm : b.1.val = -1 → b.2.val = 0 := fun k => by rw [k] at ub; nlinarith
  have up1 : b.2.val = 0 → 0 < b.1.val → b.1.val = 1 := fun k l => by rw [k] at ub; nlinarith
  have dn1 : b.2.val = 0 → b.1.val ≤ 0 → b.1.val = -1 := fun k l => by rw [k] at ub; nlinarith
  have Ab : (decide (a.2.sign > 0) || a.2.isZero && decide (a.1.sign > 0)) = true ↔
      (0 < a.2.val ∨ (a.2.val = 0 ∧ 0 < a.1.val)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ea2.pos_iff, ea2.isZero, ea1.pos_iff]
  have stopE : ∀ {st : Surd} {x : ℝ}, st.Eq x → ((b.1 == st && b.2.isZero) = true ↔ (b.1.val = x ∧ b.2.val = 0)) :=
    fun {st} {x} hst => by rw [Bool.and_eq_true, Surd.beq_spec h3 hst.1, hst.2, eb2.isZero]
  have run : ∀ {h : Val} {st : Surd} {T : Bool}, (do
      let rest ← swept p q r w sine fuel (st, 0) b
      pure (h + rest) : Res Val) = .ok v → ∃ t, swept p q r w sine fuel (st, 0) b = .ok t ∧ v = h + t := by
    intro h st T e
    cases er : swept p q r w sine fuel (st, 0) b with
    | error _ => rw [er] at e; simp [bind, Except.bind] at e
    | ok t => rw [er] at e; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e; exact ⟨t, rfl, e.symm⟩
  unfold swept at e
  generalize hA : (decide (a.2.sign > 0) || a.2.isZero && decide (a.1.sign > 0)) = A at e
  cases A
  · -- On the lower half, up to the cosine of `b` or to `1`.
    have nA : ¬ (0 < a.2.val ∨ (a.2.val = 0 ∧ 0 < a.1.val)) := fun k => by
      have := Ab.2 k; rw [hA] at this; exact Bool.false_ne_true this
    obtain ⟨PA, PAπ⟩ := aL nA
    simp only [Bool.false_eq_true, ite_false] at e
    have Tb : ((decide (b.2.sign < 0) || b.1 == 1) && a.1.lt b.1) = true ↔
        ((b.2.val < 0 ∨ b.1.val = 1) ∧ a.1.val < b.1.val) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eb2.neg_iff, Surd.beq_spec h3 o1.1, o1.2,
        Surd.lt_spec h1 h3]
    generalize hT : ((decide (b.2.sign < 0) || b.1 == 1) && a.1.lt b.1) = T at e
    cases T
    · have nT : ¬ ((b.2.val < 0 ∨ b.1.val = 1) ∧ a.1.val < b.1.val) := fun k => by
        have := Tb.2 k; rw [hT] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ite_false, Bool.false_or] at e
      cases eh : sweptHalf p q r w sine false a.1 1 with
      | error _ => rw [eh] at e; simp [bind, Except.bind] at e
      | ok h =>
      rw [eh] at e
      simp only [bind, Except.bind] at e
      have H := half h1 o1.1 x1 (by rw [o1.2]; exact x2) (by rw [o1.2]) eh
      simp only [Bool.false_eq_true, ite_false, o1.2, arccos_one, sub_zero] at H
      rw [← PA] at H
      by_cases E : (b.1 == 1 && b.2.isZero) = true
      · rw [if_pos E] at e
        obtain rfl := (Except.ok.inj e).symm
        obtain ⟨b1, b2⟩ := (stopE o1).1 E
        have PB : place b.1.val b.2.val = 0 := by rw [(bU (.inr ⟨b2, by linarith⟩)).1, b1, arccos_one]
        rw [PB, if_neg (by linarith)]
        convert H using 2; ring
      · rw [if_neg E] at e
        obtain ⟨t, er, rfl⟩ := run (T := false) e
        have R := ih (1, 0) b (2 * π) o1.1 z.1 h3 h4 (by rw [o1.2, z.2]; norm_num) ub (by rw [cos_two_pi, o1.2])
          (by rw [sin_two_pi, z.2]) er
        rw [angle_place o1.1 z.1 h3 h4 (by rw [o1.2, z.2]; norm_num) ub] at R
        simp only [o1.2, z.2, place_one] at R
        have nE : ¬ (b.1.val = 1 ∧ b.2.val = 0) := fun k => E ((stopE o1).2 k)
        -- `b` lies after the angle `0`, and not after `a`.
        have B0 : 0 < place b.1.val b.2.val := by
          rcases lt_or_eq_of_le b0 with l | l
          · exact l
          · exfalso
            by_cases u : 0 < b.2.val ∨ (b.2.val = 0 ∧ 0 < b.1.val)
            · have := (bU u).1; rw [← l] at this
              have b1 : b.1.val = 1 := by
                have := cos_arccos y1 y2; rw [← this, ← (bU u).1, ← l, cos_zero]
              exact nE ⟨b1, at1 b1⟩
            · linarith [(bL u).2]
        have BA : place b.1.val b.2.val ≤ place a.1.val a.2.val := by
          by_cases u : 0 < b.2.val ∨ (b.2.val = 0 ∧ 0 < b.1.val)
          · linarith [(bU u).2]
          · obtain ⟨PB, -⟩ := bL u
            rw [PB, PA]
            have : b.1.val ≤ a.1.val := by
              rcases lt_or_eq_of_le (not_lt.1 fun k => u (.inl k)) with l | l
              · exact not_lt.1 fun k => nT ⟨.inl l, k⟩
              · rw [dn1 l (not_lt.1 fun k => u (.inr ⟨l, k⟩))]; exact x1
            linarith [arccos_le_arccos this]
        rw [if_pos B0, add_zero, sub_zero] at R
        rw [if_neg (not_lt.2 BA)]
        exact Val.Eq.adjacent Fc H R (by ring)
    · obtain ⟨T1, T2⟩ := Tb.1 hT
      simp only [ite_true, Bool.true_or] at e
      cases eh : sweptHalf p q r w sine false a.1 b.1 with
      | error _ => rw [eh] at e; simp [bind, Except.bind] at e
      | ok h =>
      rw [eh] at e
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      have H := half h1 h3 x1 T2.le y2 eh
      simp only [Bool.false_eq_true, ite_false] at H
      rw [← PA] at H
      rcases T1 with l | l
      · obtain ⟨PB, -⟩ := bL (by rintro (k | ⟨k, -⟩) <;> linarith)
        have : place a.1.val a.2.val < place b.1.val b.2.val := by
          rw [PA, PB]; linarith [arccos_lt_arccos x1 T2 y2]
        rw [if_pos this, add_zero]
        convert H using 2; rw [PB]; ring
      · have PB : place b.1.val b.2.val = 0 := by rw [(bU (.inr ⟨at1 l, by linarith⟩)).1, l, arccos_one]
        rw [PB, if_neg (by linarith)]
        convert H using 2; rw [l, arccos_one]; ring
  · -- On the upper half, down to the cosine of `b` or to `-1`.
    obtain ⟨PA, PAπ⟩ := aU (Ab.1 hA)
    simp only [ite_true] at e
    have Tb : (decide (b.2.sign ≥ 0) && b.1.lt a.1) = true ↔ (0 ≤ b.2.val ∧ b.1.val < a.1.val) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Surd.lt_spec h3 h1, ge_iff_le, ← not_lt]
      rw [← eb2.neg_iff]
    generalize hT : (decide (b.2.sign ≥ 0) && b.1.lt a.1) = T at e
    cases T
    · have nT : ¬ (0 ≤ b.2.val ∧ b.1.val < a.1.val) := fun k => by
        have := Tb.2 k; rw [hT] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ite_false, Bool.false_or] at e
      cases eh : sweptHalf p q r w sine true (-1) a.1 with
      | error _ => rw [eh] at e; simp [bind, Except.bind] at e
      | ok h =>
      rw [eh] at e
      simp only [bind, Except.bind] at e
      have H := half m1.1 h1 (by rw [m1.2]) (by rw [m1.2]; exact x1) x2 eh
      simp only [ite_true, m1.2, arccos_neg_one] at H
      rw [← PA] at H
      by_cases E : (b.1 == -1 && b.2.isZero) = true
      · rw [if_pos E] at e
        obtain rfl := (Except.ok.inj e).symm
        obtain ⟨b1, b2⟩ := (stopE m1).1 E
        have PB : place b.1.val b.2.val = π := by
          rw [(bL (by rintro (k | ⟨-, k⟩) <;> linarith)).1, b1, arccos_neg_one]; ring
        rw [PB, if_pos PAπ, add_zero]
        convert H using 2; ring
      · rw [if_neg E] at e
        obtain ⟨t, er, rfl⟩ := run (T := false) e
        have u0 : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
        have R := ih (-1, 0) b π m1.1 z.1 h3 h4 (by rw [m1.2, z.2]; norm_num) ub (by rw [cos_pi, m1.2])
          (by rw [sin_pi, z.2]) er
        rw [angle_place m1.1 z.1 h3 h4 (by rw [m1.2, z.2]; norm_num) ub] at R
        simp only [m1.2, z.2, place_neg_one] at R
        have nE : ¬ (b.1.val = -1 ∧ b.2.val = 0) := fun k => E ((stopE m1).2 k)
        -- `b` lies after `a` exactly when it lies after the angle `π`.
        have key : (place a.1.val a.2.val < place b.1.val b.2.val ↔ π < place b.1.val b.2.val) := by
          constructor
          · intro l
            by_contra k; push Not at k
            by_cases u : 0 < b.2.val ∨ (b.2.val = 0 ∧ 0 < b.1.val)
            · obtain ⟨PB, -⟩ := bU u
              have : a.1.val ≤ b.1.val := not_lt.1 fun k' => nT ⟨by rcases u with u | u; exact u.le; exact u.1.ge, k'⟩
              rw [PA, PB] at l; linarith [arccos_le_arccos this]
            · obtain ⟨PB, PBπ⟩ := bL u
              have : place b.1.val b.2.val = π := le_antisymm k PBπ
              rw [PB] at this
              have : arccos b.1.val = π := by linarith
              have b1 : b.1.val = -1 := by
                have := cos_arccos y1 y2; rw [‹arccos b.1.val = π›, cos_pi] at this; linarith
              exact nE ⟨b1, atm b1⟩
          · intro l; linarith
        by_cases l : π < place b.1.val b.2.val
        · rw [if_pos l, if_pos (key.2 l)] at *
          exact Val.Eq.adjacent Fc H R (by ring)
        · rw [if_neg l] at R; rw [if_neg (fun k => l (key.1 k))]
          exact Val.Eq.adjacent Fc H R (by ring)
    · obtain ⟨T1, T2⟩ := Tb.1 hT
      simp only [ite_true, Bool.true_or] at e
      cases eh : sweptHalf p q r w sine true b.1 a.1 with
      | error _ => rw [eh] at e; simp [bind, Except.bind] at e
      | ok h =>
      rw [eh] at e
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      have H := half h3 h1 y1 T2.le x2 eh
      simp only [ite_true] at H
      rw [← PA] at H
      have PB : place b.1.val b.2.val = arccos b.1.val := by
        by_cases u : 0 < b.2.val ∨ (b.2.val = 0 ∧ 0 < b.1.val)
        · exact (bU u).1
        · have b2 : b.2.val = 0 := le_antisymm (not_lt.1 fun k => u (.inl k)) T1
          have b1 := dn1 b2 (not_lt.1 fun k => u (.inr ⟨b2, k⟩))
          rw [(bL u).1, b1, arccos_neg_one]; ring
      have : place a.1.val a.2.val < place b.1.val b.2.val := by
        rw [PA, PB]; exact arccos_lt_arccos y1 T2 x2
      rw [if_pos this, add_zero]
      convert H using 2; rw [PB]; ring

end LeanKernel
