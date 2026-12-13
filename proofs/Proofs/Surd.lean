/-
The kernel's exact numbers are the real numbers they are written as: sums, differences and
products of them are the sums, differences and products of those.
-/
import Mathlib
import LeanKernel

namespace LeanKernel

/-- What a list of terms `(n, q)` stands for: the sum of `q √n`. -/
noncomputable def termsVal (l : List (ℕ × ℚ)) : ℝ := (l.map fun t => (t.2 : ℝ) * √(t.1 : ℝ)).sum

/-- The real number an exact one is. -/
noncomputable def Surd.val (a : Surd) : ℝ := termsVal a.terms

@[simp] theorem termsVal_nil : termsVal [] = 0 := rfl
@[simp] theorem termsVal_cons (t : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    termsVal (t :: l) = t.2 * √(t.1 : ℝ) + termsVal l := by simp [termsVal]

theorem termsVal_put (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Surd.put n q l) = q * √(n : ℝ) + termsVal l := by
  induction l with
  | nil => unfold Surd.put; split_ifs with h <;> simp [h]
  | cons t l ih =>
    obtain ⟨m, r⟩ := t
    unfold Surd.put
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

/-- Two roots taken for one's multiples are. -/
theorem ratio_spec {n m : ℕ} {k : ℚ} (h : Surd.ratio? n m = some k) : √(n : ℝ) = k * √(m : ℝ) := by
  unfold Surd.ratio? at h
  split_ifs at h with c
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
  have hm : m ≠ 0 := c.1.2
  simp only at h
  split_ifs at h with e
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have e' : ((Surd.isqrt (n * m) : ℕ) : ℝ) * (Surd.isqrt (n * m) : ℕ) = n * m := by exact_mod_cast e
  have k' : (k : ℝ) = (Surd.isqrt (n * m) : ℕ) / (m : ℝ) := by
    rw [← Option.some.inj h, Rat.mkRat_eq_div]; push_cast; rfl
  have s : √(n : ℝ) * √(m : ℝ) = (Surd.isqrt (n * m) : ℕ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← e', Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [k', ← s]
  have := Real.mul_self_sqrt m0.le
  field_simp
  linear_combination (-√(n : ℝ)) * this

theorem termsVal_insert (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Surd.insert n q l) = q * √(n : ℝ) + termsVal l := by
  unfold Surd.insert
  split
  · rename_i m k h
    obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at ht
    obtain ⟨k', hk, e⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [termsVal_put, ratio_spec hk]; push_cast; ring
  · exact termsVal_put n q l

theorem Surd.val_ofRat (q : ℚ) : (Surd.ofRat q).val = q := by
  unfold Surd.ofRat Surd.val
  split_ifs with h <;> simp [h]

theorem Surd.val_add (a b : Surd) : (a + b).val = a.val + b.val := by
  change termsVal (a.terms.foldr (fun t acc => Surd.insert t.1 t.2 acc) b.terms) = _
  unfold Surd.val
  induction a.terms with
  | nil => simp
  | cons t l ih => simp only [List.foldr_cons, termsVal_insert, ih, termsVal_cons]; ring

theorem Surd.val_neg (a : Surd) : (-a).val = -a.val := by
  change termsVal (a.terms.map fun t => (t.1, -t.2)) = _
  unfold Surd.val
  induction a.terms with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, termsVal_cons, ih]; push_cast; ring

theorem Surd.val_sub (a b : Surd) : (a - b).val = a.val - b.val := by
  change (a + -b).val = _
  rw [Surd.val_add, Surd.val_neg]; ring

/-- `√m √n = g √(m/g · n/g)`, `g` their greatest common divisor. -/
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

theorem termsVal_scale (n : ℕ) (q : ℚ) (l : List (ℕ × ℚ)) :
    termsVal (Surd.scale n q l) = q * √(n : ℝ) * termsVal l := by
  unfold Surd.scale
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons, termsVal_insert, ih, termsVal_cons]
    have h := sqrt_mul_sqrt_gcd n t.1
    push_cast at h ⊢
    linear_combination (-(q : ℝ) * t.2) * h

theorem termsVal_foldr_insert (l acc : List (ℕ × ℚ)) :
    termsVal (l.foldr (fun s acc => Surd.insert s.1 s.2 acc) acc) = termsVal l + termsVal acc := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.foldr_cons, termsVal_insert, ih, termsVal_cons]; ring

theorem Surd.val_mul (a b : Surd) : (a * b).val = a.val * b.val := by
  change termsVal (a.terms.foldr (fun t acc => (Surd.scale t.1 t.2 b.terms).foldr
    (fun s acc => Surd.insert s.1 s.2 acc) acc) []) = _
  unfold Surd.val
  induction a.terms with
  | nil => simp
  | cons t l ih =>
    rw [List.foldr_cons, termsVal_foldr_insert, termsVal_scale, ih, termsVal_cons]; ring

end LeanKernel
