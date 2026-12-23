import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import LeanKernel

/-!
# Exact numbers

This file proves that the kernel's exact numbers are the real numbers they are written as. Their sums, differences
and products are the sums, differences and products of those reals.

## Main definitions

* `LeanKernel.Flat.val`: the real number that a sum of square roots denotes.
* `LeanKernel.Surd.val`: the real number that an exact number denotes.
* `LeanKernel.Surd.Real`: no square root in an exact number is of a negative number.

## Main statements

* `LeanKernel.Surd.val_add`, `LeanKernel.Surd.val_sub`, `LeanKernel.Surd.val_mul`: sums, differences and products of
  exact numbers are those of their values.
* `LeanKernel.tidy_spec`: taking the square factors out of a square root leaves it unchanged.

## Tags

surd, square root, exact arithmetic, nested radical
-/

namespace LeanKernel

/-- The value of a list of terms `(n, q)`, which is the sum of the `q √n`. -/
noncomputable def termsVal (l : List (ℕ × ℚ)) : ℝ := (l.map fun t => (t.2 : ℝ) * √(t.1 : ℝ)).sum

/-- The real number that a sum of square roots denotes. -/
noncomputable def Flat.val (a : Flat) : ℝ := termsVal a.terms

@[simp] theorem termsVal_nil : termsVal [] = 0 := rfl
@[simp] theorem termsVal_cons (t : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    termsVal (t :: l) = t.2 * √(t.1 : ℝ) + termsVal l := by simp [termsVal]

theorem termsVal_put (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Flat.put n q l) = q * √(n : ℝ) + termsVal l := by
  induction l with
  | nil => unfold Flat.put; split_ifs with h <;> simp [h]
  | cons t l ih =>
    obtain ⟨m, r⟩ := t
    unfold Flat.put
    split_ifs with h1 h2 h3 h4
    · simp [h1]
    · simp
    · subst h3
      have : (q : ℝ) + r = 0 := by exact_mod_cast h4
      simp only [termsVal_cons]
      linear_combination (-√(n : ℝ)) * this
    · subst h3
      simp only [termsVal_cons]
      push_cast
      ring
    · simp only [termsVal_cons, ih]
      ring

/-- When `Flat.ratio?` takes one square root to be a multiple of another, it is that multiple. -/
theorem ratio_spec {n m : ℕ} {k : ℚ} (h : Flat.ratio? n m = some k) : √(n : ℝ) = k * √(m : ℝ) := by
  unfold Flat.ratio? at h
  split_ifs at h with c
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
  have hm : m ≠ 0 := c.1.2
  simp only at h
  split_ifs at h with e
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have e' : ((Flat.isqrt (n * m) : ℕ) : ℝ) * (Flat.isqrt (n * m) : ℕ) = n * m := by exact_mod_cast e
  have k' : (k : ℝ) = (Flat.isqrt (n * m) : ℕ) / (m : ℝ) := by
    rw [← Option.some.inj h, Rat.mkRat_eq_div]; push_cast; rfl
  have s : √(n : ℝ) * √(m : ℝ) = (Flat.isqrt (n * m) : ℕ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← e', Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [k', ← s]
  have := Real.mul_self_sqrt m0.le
  field_simp
  linear_combination (-√(n : ℝ)) * this

theorem termsVal_insert (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Flat.insert n q l) = q * √(n : ℝ) + termsVal l := by
  unfold Flat.insert
  split
  · rename_i m k h
    obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at ht
    obtain ⟨k', hk, e⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [termsVal_put, ratio_spec hk]; push_cast; ring
  · exact termsVal_put n q l

theorem Flat.val_ofRat (q : ℚ) : (Flat.ofRat q).val = q := by
  unfold Flat.ofRat Flat.val
  split_ifs with h <;> simp [h]

theorem Flat.val_add (a b : Flat) : (a + b).val = a.val + b.val := by
  change termsVal (a.terms.foldr (fun t acc => Flat.insert t.1 t.2 acc) b.terms) = _
  unfold Flat.val
  induction a.terms with
  | nil => simp
  | cons t l ih => simp only [List.foldr_cons, termsVal_insert, ih, termsVal_cons]; ring

theorem Flat.val_neg (a : Flat) : (-a).val = -a.val := by
  change termsVal (a.terms.map fun t => (t.1, -t.2)) = _
  unfold Flat.val
  induction a.terms with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, termsVal_cons, ih]; push_cast; ring

theorem Flat.val_sub (a b : Flat) : (a - b).val = a.val - b.val := by
  change (a + -b).val = _
  rw [Flat.val_add, Flat.val_neg]; ring

/-- `√m √n = g √(m/g · n/g)`, where `g` is their greatest common divisor. -/
theorem sqrt_mul_sqrt_gcd (m n : ℕ) :
    √(m : ℝ) * √(n : ℝ) = (Nat.gcd m n : ℝ) * √((m / Nat.gcd m n * (n / Nat.gcd m n) : ℕ) : ℝ) := by
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left m n
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right m n
  rcases Nat.eq_zero_or_pos (Nat.gcd m n) with h | h
  · have : m = 0 := Nat.eq_zero_of_gcd_eq_zero_left h
    subst this; simp [h]
  · generalize Nat.gcd m n = g at *
    subst hx; subst hy
    rw [Nat.mul_div_cancel_left _ h, Nat.mul_div_cancel_left _ h, ← Real.sqrt_mul (by positivity)]
    have : ((g * x : ℕ) : ℝ) * ((g * y : ℕ) : ℝ) = (g : ℝ) ^ 2 * ((x * y : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- What `rootParts` finds recovers the number, as `n = s² m`. -/
theorem rootParts_go_spec (fuel d s k m : ℕ) {x y : ℕ} (h : Flat.rootParts.go fuel d s k m = some (x, y)) :
    x ^ 2 * y = s ^ 2 * (k * m) := by
  induction fuel generalizing d s k m with
  | zero =>
    simp only [Flat.rootParts.go, Option.some.injEq] at h
    split_ifs at h with e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · linear_combination (s ^ 2 * k) * e
    · rfl
  | succ fuel ih =>
    simp only [Flat.rootParts.go] at h
    split_ifs at h with c e c2 c1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); linear_combination (s ^ 2 * k) * e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    · rw [ih _ _ _ _ h]
      obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero c2
      rcases Nat.eq_zero_or_pos (d * d) with z | z
      · rw [hw, z]; simp [mul_self_eq_zero.1 z]
      · rw [hw, Nat.mul_div_cancel_left _ z]; ring
    · rw [ih _ _ _ _ h]
      obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero c1
      rcases Nat.eq_zero_or_pos d with z | z
      · rw [hw, z]; simp
      · rw [hw, Nat.mul_div_cancel_left _ z]; ring
    · exact ih _ _ _ _ h

theorem rootParts_spec {n x y : ℕ} (h : Flat.rootParts n = some (x, y)) : x ^ 2 * y = n := by
  unfold Flat.rootParts at h
  simp only at h
  split_ifs at h with e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); linear_combination e
  · rw [rootParts_go_spec _ _ _ _ _ h]; ring

/-- `rootParts` always finds a way to write the root, as far as it gets with the divisors it tries. -/
theorem rootParts_go_isSome (fuel d s k m : ℕ) : (Flat.rootParts.go fuel d s k m).isSome := by
  induction fuel generalizing d s k m with
  | zero => simp only [Flat.rootParts.go]; split_ifs <;> rfl
  | succ fuel ih => simp only [Flat.rootParts.go]; split_ifs <;> first | rfl | exact ih ..

theorem rootParts_isSome (n : ℕ) : (Flat.rootParts n).isSome := by
  unfold Flat.rootParts; simp only; split_ifs
  · rfl
  · exact rootParts_go_isSome ..

/-- The root of a positive rational is always written. -/
theorem sqrtRat?_isSome {q : ℚ} (h : 0 < q) : (Flat.sqrtRat? q).isSome := by
  obtain ⟨⟨s, m⟩, hs⟩ := Option.isSome_iff_exists.1 (rootParts_isSome q.num.toNat)
  obtain ⟨⟨t, k⟩, ht⟩ := Option.isSome_iff_exists.1 (rootParts_isSome q.den)
  simp [Flat.sqrtRat?, not_lt.2 h.le, h.ne', hs, ht]

/-- Taking the square factors out of a square root leaves it unchanged. -/
theorem tidy_spec (large : Bool) (n : ℕ) (q : ℚ) :
    ((Flat.tidy large n q).2 : ℝ) * √((Flat.tidy large n q).1 : ℝ) = q * √(n : ℝ) := by
  unfold Flat.tidy
  split_ifs with c
  · split
    · rename_i s m h
      have e : ((s : ℝ) ^ 2) * m = n := by exact_mod_cast rootParts_spec h
      rw [← e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      push_cast; ring
    · rfl
  · rfl

theorem termsVal_scale (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Flat.scale n q l) = q * √(n : ℝ) * termsVal l := by
  unfold Flat.scale
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons, termsVal_insert, tidy_spec, ih, termsVal_cons]
    have h := sqrt_mul_sqrt_gcd n t.1
    push_cast at h ⊢
    linear_combination (-(q : ℝ) * t.2) * h

theorem termsVal_foldr_insert (l acc : List (ℕ × ℚ)) :
    termsVal (l.foldr (fun s acc => Flat.insert s.1 s.2 acc) acc) = termsVal l + termsVal acc := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.foldr_cons, termsVal_insert, ih, termsVal_cons]; ring

theorem Flat.val_mul (a b : Flat) : (a * b).val = a.val * b.val := by
  change termsVal (a.terms.foldr (fun t acc => (Flat.scale t.1 t.2 b.terms).foldr
    (fun s acc => Flat.insert s.1 s.2 acc) acc) []) = _
  unfold Flat.val
  induction a.terms with
  | nil => simp
  | cons t l ih =>
    rw [List.foldr_cons, termsVal_foldr_insert, termsVal_scale, ih, termsVal_cons]; ring

namespace Surd

/-- The real number that an exact number denotes. -/
noncomputable def val : Surd → ℝ
  | flat x => x.val
  | ext a b r => a.val + b.val * √r.val

/-- `x.Real` holds when no square root in `x` is of a negative number. -/
def Real : Surd → Prop
  | flat _ => True
  | ext a b r => a.Real ∧ b.Real ∧ r.Real ∧ 0 ≤ r.val

theorem val_ofRat (q : ℚ) : (ofRat q).val = q := Flat.val_ofRat q

theorem val_join (a b r : Surd) : (join a b r).val = a.val + b.val * √r.val := by
  unfold join
  split_ifs with h
  · subst h; simp [val, Flat.val]
  · rfl

theorem real_join {a b r : Surd} (ha : a.Real) (hb : b.Real) (hr : r.Real) (h : 0 ≤ r.val) : (join a b r).Real := by
  unfold join
  split_ifs
  · exact ha
  · exact ⟨ha, hb, hr, h⟩

/-- The step of `addIn` at two numbers `a + b√r` and `c + d√s`. -/
theorem addIn_ext (a b r c d s : Surd) : addIn (ext a b r) (ext c d s) =
    if r = s then join (addIn a c) (addIn b d) r
    else if before r s then ext (addIn (ext a b r) c) d s
    else ext (addIn a (ext c d s)) b r := rfl

/-- What holds along the recursion of `addIn` holds of all pairs of numbers. -/
theorem addIn_induct {P : Surd → Surd → Prop} (case1 : ∀ x y, P (flat x) (flat y))
    (case2 : ∀ x c d s, P (flat x) c → P (flat x) (ext c d s))
    (case3 : ∀ a b r y, P a (flat y) → P (ext a b r) (flat y))
    (case4 : ∀ a b r c d, P a c → P b d → P (ext a b r) (ext c d r))
    (case5 : ∀ a b r c d s, ¬ r = s → before r s = true → P (ext a b r) c → P (ext a b r) (ext c d s))
    (case6 : ∀ a b r c d s, ¬ r = s → ¬ before r s = true → P a (ext c d s) → P (ext a b r) (ext c d s)) (x y : Surd) : P x y := by
  induction x generalizing y with
  | flat x => induction y with
    | flat y => exact case1 x y
    | ext c d s ihc _ _ => exact case2 x c d s ihc
  | ext a b r iha ihb _ => induction y with
    | flat y => exact case3 a b r y (iha _)
    | ext c d s ihc _ _ =>
      by_cases h : r = s
      · subst h; exact case4 a b r c d (iha c) (ihb d)
      · by_cases k : before r s = true
        · exact case5 a b r c d s h k ihc
        · exact case6 a b r c d s h k (iha _)

theorem addIn_spec (x y : Surd) : (addIn x y).val = x.val + y.val ∧ (x.Real → y.Real → (addIn x y).Real) := by
  induction x, y using addIn_induct with
  | case1 x y => exact ⟨Flat.val_add x y, fun _ _ => trivial⟩
  | case2 x c d s ih =>
    rw [show addIn (flat x) (ext c d s) = ext (addIn (flat x) c) d s from rfl]; refine ⟨?_, fun hx hy => ⟨ih.2 hx hy.1, hy.2⟩⟩
    simp only [val] at ih ⊢; rw [ih.1]; ring
  | case3 a b r y ih =>
    rw [show addIn (ext a b r) (flat y) = ext (addIn a (flat y)) b r from rfl]; refine ⟨?_, fun hx hy => ⟨ih.2 hx.1 hy, hx.2⟩⟩
    simp only [val] at ih ⊢; rw [ih.1]; ring
  | case4 a b r c d ih1 ih2 =>
    rw [addIn_ext, ite_eq_left rfl]
    refine ⟨?_, fun hx hy => real_join (ih1.2 hx.1 hy.1) (ih2.2 hx.2.1 hy.2.1) hx.2.2.1 hx.2.2.2⟩
    rw [val_join, ih1.1, ih2.1]; simp only [val]; ring
  | case5 a b r c d s h1 h2 ih =>
    rw [addIn_ext, ite_eq_right h1, ite_eq_left h2]; refine ⟨?_, fun hx hy => ⟨ih.2 hx hy.1, hy.2⟩⟩
    simp only [val] at ih ⊢; rw [ih.1]; ring
  | case6 a b r c d s h1 h2 ih =>
    rw [addIn_ext, ite_eq_right h1, ite_eq_right h2]; refine ⟨?_, fun hx hy => ⟨ih.2 hx.1 hy, hx.2⟩⟩
    simp only [val] at ih ⊢; rw [ih.1]; ring

theorem add_spec (x y : Surd) : (x + y).val = x.val + y.val ∧ (x.Real → y.Real → (x + y).Real) := by
  cases x <;> cases y
  · exact ⟨Flat.val_add _ _, fun _ _ => trivial⟩
  all_goals exact addIn_spec _ _

theorem val_add (a b : Surd) : (a + b).val = a.val + b.val := (add_spec a b).1

theorem neg_spec (x : Surd) : (-x).val = -x.val ∧ (x.Real → (-x).Real) := by
  change (neg x).val = _ ∧ (_ → (neg x).Real)
  induction x with
  | flat x => exact ⟨Flat.val_neg x, fun _ => trivial⟩
  | ext a b r iha ihb _ =>
    refine ⟨?_, fun h => ⟨iha.2 h.1, ihb.2 h.2.1, h.2.2⟩⟩
    simp only [neg, val]; rw [iha.1, ihb.1]; ring

theorem val_neg (a : Surd) : (-a).val = -a.val := (neg_spec a).1

theorem val_sub (a b : Surd) : (a - b).val = a.val - b.val := by
  change (a + -b).val = _
  rw [val_add, val_neg]; ring

theorem mulOut_spec (x y : Surd) : (mulOut x y).val = x.val * y.val ∧ (x.Real → y.Real → (mulOut x y).Real) := by
  induction y with
  | flat y => induction x with
    | flat x => exact ⟨Flat.val_mul x y, fun _ _ => trivial⟩
    | ext a b r iha ihb _ =>
      rw [show mulOut (ext a b r) (flat y) = ext (mulOut a (flat y)) (mulOut b (flat y)) r from rfl]
      refine ⟨?_, fun hx hy => ⟨iha.2 hx.1 hy, ihb.2 hx.2.1 hy, hx.2.2⟩⟩
      simp only [val] at iha ihb ⊢; rw [iha.1, ihb.1]; ring
  | ext c d s ihc ihd _ =>
    rw [mulOut]; refine ⟨?_, fun hx hy => ⟨ihc.2 hx hy.1, ihd.2 hx hy.2.1, hy.2.2⟩⟩
    simp only [val]; rw [ihc.1, ihd.1]; ring

/-- The product of two exact numbers with no square roots of negative numbers is correct, whatever the step count. -/
theorem mulIn_spec (n : ℕ) (x y : Surd) (hx : x.Real) (hy : y.Real) :
    (mulIn n x y).val = x.val * y.val ∧ (mulIn n x y).Real := by
  induction n generalizing x y with
  | zero =>
    cases x with
    | flat x => cases y with
      | flat y => exact ⟨Flat.val_mul x y, trivial⟩
      | ext c d s => exact ⟨(mulOut_spec _ _).1, (mulOut_spec _ _).2 hx hy⟩
    | ext a b r => exact ⟨(mulOut_spec _ _).1, (mulOut_spec _ _).2 hx hy⟩
  | succ n ih =>
    cases x with
    | flat x => cases y with
      | flat y => exact ⟨Flat.val_mul x y, trivial⟩
      | ext c d s =>
        have h1 := ih (flat x) c hx hy.1
        have h2 := ih (flat x) d hx hy.2.1
        refine ⟨?_, real_join h1.2 h2.2 hy.2.2.1 hy.2.2.2⟩
        simp only [mulIn, val_join, h1.1, h2.1]; simp only [val]; ring
    | ext a b r => cases y with
      | flat y =>
        have h1 := ih a (flat y) hx.1 hy
        have h2 := ih b (flat y) hx.2.1 hy
        refine ⟨?_, real_join h1.2 h2.2 hx.2.2.1 hx.2.2.2⟩
        simp only [mulIn, val_join, h1.1, h2.1]; simp only [val]; ring
      | ext c d s =>
        simp only [mulIn]
        split_ifs with e b'
        · subst e
          have ac := ih a c hx.1 hy.1
          have bd := ih b d hx.2.1 hy.2.1
          have bdr := ih _ r bd.2 hx.2.2.1
          have ad := ih a d hx.1 hy.2.1
          have bc := ih b c hx.2.1 hy.1
          have l := add_spec (mulIn n a c) (mulIn n (mulIn n b d) r)
          have m := add_spec (mulIn n a d) (mulIn n b c)
          refine ⟨?_, real_join (l.2 ac.2 bdr.2) (m.2 ad.2 bc.2) hx.2.2.1 hx.2.2.2⟩
          rw [val_join]
          erw [l.1, m.1]
          rw [ac.1, bdr.1, bd.1, ad.1, bc.1]
          simp only [val]
          have q := Real.mul_self_sqrt hx.2.2.2
          linear_combination (-(b.val * d.val)) * q
        · have h1 := ih (ext a b r) c hx hy.1
          have h2 := ih (ext a b r) d hx hy.2.1
          refine ⟨?_, real_join h1.2 h2.2 hy.2.2.1 hy.2.2.2⟩
          rw [val_join, h1.1, h2.1]; simp only [val]; ring
        · have h1 := ih a (ext c d s) hx.1 hy
          have h2 := ih b (ext c d s) hx.2.1 hy
          refine ⟨?_, real_join h1.2 h2.2 hx.2.2.1 hx.2.2.2⟩
          rw [val_join, h1.1, h2.1]; simp only [val]; ring

theorem val_mul {a b : Surd} (ha : a.Real) (hb : b.Real) : (a * b).val = a.val * b.val := (mulIn_spec _ a b ha hb).1
theorem real_mul {a b : Surd} (ha : a.Real) (hb : b.Real) : (a * b).Real := (mulIn_spec _ a b ha hb).2
theorem real_add {a b : Surd} (ha : a.Real) (hb : b.Real) : (a + b).Real := (add_spec a b).2 ha hb
theorem real_neg {a : Surd} (ha : a.Real) : (-a).Real := (neg_spec a).2 ha
theorem real_ofRat (q : ℚ) : (ofRat q).Real := trivial

end Surd
end LeanKernel
