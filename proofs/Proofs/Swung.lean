import Proofs.First

/-!
# Correctness of the elliptic integral atom

This file proves that `Val.swingAtom` denotes the integral `∫ w(cos θ) √(p cos² θ + q cos θ + r) dθ` between two
cosines. It writes the integral as an elliptic integral with the square root of a scale factored out, evaluated from
whichever side its weight and coefficients determine. This is the general case of `Val.swing`.

## Main statements

* `LeanKernel.swung_scale`: factoring the square root of a nonnegative scale out of the radicand.
* `LeanKernel.swung_flip`: the same integral evaluated from the other side, with the weight reflected.
* `LeanKernel.swingAtom_eq`: `Val.swingAtom` denotes the integral it is asked for.

## Tags

elliptic integral, closed form, symmetry, scaling
-/

namespace LeanKernel
open Real MeasureTheory intervalIntegral

/-- A single integral times a coefficient `c` denotes `c` times the integral's value. -/
theorem single_swing {S : Swing} {c : Surd} (hS : S.Fit) (hc : c.Fit) :
    Val.Eq ⟨[(⟨0, [], [S]⟩, c)]⟩ (c.val * S.val) :=
  ⟨by simpa [Val.Fit, Val.Mono.Fit] using ⟨hc, hS⟩, by simp [Val.val, Val.total, Val.Mono.val]⟩

/-- The square root of a nonnegative scale `m` factors out of the radicand. -/
theorem swung_scale (W : ℝ → ℝ) {m p q r : ℝ} (m0 : 0 ≤ m) (z : m = 0 → p = 0 ∧ q = 0 ∧ r = 0) (a b : ℝ) :
    √m * ∫ θ in a..b, swung W (p / m) (q / m) (r / m) θ = ∫ θ in a..b, swung W p q r θ := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ => ?_
  simp only [swung]
  rcases m0.lt_or_eq with m0 | m0
  · rw [mul_left_comm, ← Real.sqrt_mul m0.le]; congr 2; field_simp
  · obtain ⟨rfl, rfl, rfl⟩ := z m0.symm; subst m0; simp

/-- The integral evaluated from the other side, with cosines negated and the weight reflected, has the same value. -/
theorem swung_flip {W W' : ℝ → ℝ} {σ : ℝ} (hw : ∀ s, σ * W' s = W (-s)) (p q r lo hi : ℝ) :
    σ * ∫ θ in arccos (-lo)..arccos (-hi), swung W' p (-q) r θ = ∫ θ in arccos hi..arccos lo, swung W p q r θ := by
  rw [← intervalIntegral.integral_const_mul]
  have := from_back (w := W) (w' := fun s => σ * W' s) (p := p) (q := q) (r := r) (s₀ := lo) (s₁ := hi) hw
  rw [← this]
  refine integral_congr fun θ _ => ?_
  simp only [swung]; ring

/-- The scale that the atom factors out is well-formed and nonnegative, and it is zero only when all three coefficients
are zero. -/
theorem scale_spec {p q r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) :
    let m := if (!p.isZero) = true then p.abs else if (!q.isZero) = true then q.abs else r.abs
    m.Fit ∧ 0 ≤ m.val ∧ (m.val = 0 → p.val = 0 ∧ q.val = 0 ∧ r.val = 0) := by
  intro m
  have zp := Surd.isZero_spec hp; have zq := Surd.isZero_spec hq
  by_cases a : p.isZero = true
  · by_cases b : q.isZero = true
    · have k : m = r.abs := by simp [m, a, b]
      rw [k, (Surd.abs_spec hr).2]
      exact ⟨(Surd.abs_spec hr).1, abs_nonneg _, fun z => ⟨zp.1 a, zq.1 b, abs_eq_zero.1 z⟩⟩
    · have k : m = q.abs := by simp [m, a, b]
      rw [k, (Surd.abs_spec hq).2]
      exact ⟨(Surd.abs_spec hq).1, abs_nonneg _, fun z => absurd (zq.2 (abs_eq_zero.1 z)) b⟩
  · have k : m = p.abs := by simp [m, a]
    rw [k, (Surd.abs_spec hp).2]
    exact ⟨(Surd.abs_spec hp).1, abs_nonneg _, fun z => absurd (zp.2 (abs_eq_zero.1 z)) a⟩

/-- The atom denotes the requested integral, once its integral with the scale factored out is shown to match. -/
theorem atom_done {W W' : Weight} {σ ρ m p q r q' lo hi lo' hi' : Surd} {σ' : ℝ} (hσ : σ.Eq σ') (hρ : ρ.Eq √m.val)
    (fm : m.Fit) (m0 : 0 ≤ m.val) (mz : m.val = 0 → p.val = 0 ∧ q.val = 0 ∧ r.val = 0) (hp : p.Fit) (hq' : q'.Fit)
    (hr : r.Fit) (hl' : lo'.Fit) (hh' : hi'.Fit) (b1 : -1 ≤ lo'.val) (b2 : lo'.val ≤ hi'.val) (b3 : hi'.val ≤ 1)
    (hk : ∀ k, W' = .over k → k.Fit ∧ 1 < k.val)
    (key : σ' * ∫ θ in arccos hi'.val..arccos lo'.val, swung W'.val (p.val / m.val) (q'.val / m.val) (r.val / m.val) θ =
      ∫ θ in arccos hi.val..arccos lo.val, swung W.val (p.val / m.val) (q.val / m.val) (r.val / m.val) θ) :
    Val.Eq ⟨[(⟨0, [], [⟨W', p / m, q' / m, r / m, lo', hi'⟩]⟩, σ * ρ)]⟩
      (∫ θ in arccos hi.val..arccos lo.val, swung W.val p.val q.val r.val θ) := by
  have em : m.Eq m.val := ⟨fm, rfl⟩
  have dp := (show p.Eq p.val from ⟨hp, rfl⟩).div em
  have dq := (show q'.Eq q'.val from ⟨hq', rfl⟩).div em
  have dr := (show r.Eq r.val from ⟨hr, rfl⟩).div em
  have hS : Swing.Fit ⟨W', p / m, q' / m, r / m, lo', hi'⟩ := ⟨dp.1, dq.1, dr.1, hl', hh', b1, b2, b3, hk⟩
  have sr := hσ.mul hρ
  refine ⟨(single_swing hS sr.1).1, ?_⟩
  rw [(single_swing hS sr.1).2, sr.2, ← swung_scale W.val m0 mz, ← key]
  simp only [Swing.val, dp.2, dq.2, dr.2]; ring

/-- `Val.swingAtom` denotes the integral it is asked for, when the cosines are increasing and the weight's `k` has
absolute value greater than 1. -/
theorem swingAtom_eq {w : Weight} {p q r lo hi : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hl : lo.Fit) (hh : hi.Fit)
    (b1 : -1 ≤ lo.val) (b2 : lo.val ≤ hi.val) (b3 : hi.val ≤ 1) (hk : ∀ k, w = .over k → k.Fit ∧ 1 < |k.val|) {v : Val}
    (e : Val.swingAtom w p q r lo hi = .ok v) :
    v.Eq (∫ θ in arccos hi.val..arccos lo.val, swung w.val p.val q.val r.val θ) := by
  obtain ⟨fm, m0, mz⟩ := scale_spec hp hq hr
  unfold Val.swingAtom at e
  dsimp only at e
  generalize (if (!p.isZero) = true then p.abs else if (!q.isZero) = true then q.abs else r.abs) = m at e fm m0 mz
  cases er : rootOf "a crossing's integral" m with
  | error _ => rw [er] at e; cases e
  | ok ρ =>
  rw [er] at e
  dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  have hρ : ρ.Eq √m.val := rootOf_spec fm er
  have one := Swing.one_eq
  have mone := Swing.one_eq.neg
  have nq := (show q.Eq q.val from ⟨hq, rfl⟩).neg
  have nl := (show lo.Eq lo.val from ⟨hl, rfl⟩).neg
  have nh := (show hi.Eq hi.val from ⟨hh, rfl⟩).neg
  have plain : ∀ {W : Weight}, (∀ k, W = .over k → k.Fit ∧ 1 < k.val) →
      Val.Eq ⟨[(⟨0, [], [⟨W, p / m, q / m, r / m, lo, hi⟩]⟩, 1 * ρ)]⟩
        (∫ θ in arccos hi.val..arccos lo.val, swung W.val p.val q.val r.val θ) := fun hk' =>
    atom_done one hρ fm m0 mz hp hq hr hl hh b1 b2 b3 hk' (one_mul _)
  have flip : ∀ {W W' : Weight} {σ : Surd} {σ' : ℝ}, σ.Eq σ' → (∀ s, σ' * W'.val s = W.val (-s)) →
      (∀ k, W' = .over k → k.Fit ∧ 1 < k.val) →
      Val.Eq ⟨[(⟨0, [], [⟨W', p / m, -q / m, r / m, -hi, -lo⟩]⟩, σ * ρ)]⟩
        (∫ θ in arccos hi.val..arccos lo.val, swung W.val p.val q.val r.val θ) := fun hσ hw hk' =>
    atom_done hσ hρ fm m0 mz hp nq.1 hr nh.1 nl.1 (by rw [nh.2]; linarith) (by rw [nh.2, nl.2]; linarith)
      (by rw [nl.2]; linarith) hk' (by rw [nq.2, nh.2, nl.2, neg_div]; exact swung_flip hw _ _ _ _ _)
  cases w with
  | one =>
    simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    split_ifs
    · exact flip one (fun s => by simp [Weight.val]) (fun k h => by cases h)
    · exact plain (fun k h => by cases h)
  | cos =>
    simp only [Bool.and_true]
    split_ifs
    · exact flip (σ' := -1) ⟨mone.1, by rw [mone.2]⟩ (fun s => by simp [Weight.val]) (fun k h => by cases h)
    · exact plain (fun k h => by cases h)
  | square =>
    simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    split_ifs
    · exact flip one (fun s => by simp [Weight.val]) (fun k h => by cases h)
    · exact plain (fun k h => by cases h)
  | «over» k =>
    obtain ⟨fk, k1⟩ := hk k rfl
    have ek : k.Eq k.val := ⟨fk, rfl⟩
    simp only [Bool.and_true]
    split_ifs with b
    · have k0 : k.val < 0 := ek.neg_iff.1 (by simpa using b)
      have nk := ek.neg
      refine flip (σ' := -1) ⟨mone.1, by rw [mone.2]⟩ (fun s => ?_) (fun k' h => ?_)
      · simp only [Weight.val, nk.2]; rw [show -s + k.val = -(s + -k.val) by ring, div_neg]; ring
      · cases h; exact ⟨nk.1, by rw [nk.2]; rw [abs_of_neg k0] at k1; exact k1⟩
    · have k0 : 0 ≤ k.val := le_of_not_gt fun l => b (by simpa using ek.neg_iff.2 l)
      exact plain (fun k' h => by cases h; exact ⟨fk, by rwa [abs_of_nonneg k0] at k1⟩)

end LeanKernel
