import Proofs.Surd

/-!
# Signs and reciprocals of exact numbers

This file proves that the sign of an exact number is the sign of the real number it denotes, and that its reciprocal
is the reciprocal of that real. Both hold for sums of square roots of integers, whatever those integers are.

## Main definitions

* `LeanKernel.Flat.Of S n`: `n` is positive, and its prime factors are in `S`.
* `LeanKernel.Flat.Fit`: no number under a square root is zero.

## Main statements

* `LeanKernel.Flat.part_spec`: a number is `a + b√p`, where no number under a square root in `a` or `b` has a factor
  of `p`.
* `LeanKernel.Flat.sign_spec`: the sign test is correct.
* `LeanKernel.Flat.inv_spec`: the reciprocal of a number is the reciprocal of the real it denotes.

## Tags

sum of square roots, sign, reciprocal, exact arithmetic, field extension
-/

namespace LeanKernel.Flat

/-! ### Integer square roots -/

theorem isqrtBits_spec (n k r : ℕ) (h1 : r * r ≤ n) (h2 : n < (r + 2 ^ k) * (r + 2 ^ k)) :
    isqrtBits n k r * isqrtBits n k r ≤ n ∧ n < (isqrtBits n k r + 1) * (isqrtBits n k r + 1) := by
  induction k generalizing r with
  | zero => simpa [isqrtBits] using ⟨h1, h2⟩
  | succ k ih =>
    simp only [isqrtBits]
    split_ifs with c
    · exact ih _ c (by rw [pow_succ] at h2; convert h2 using 2 <;> ring)
    · exact ih _ h1 (not_le.1 c)

theorem isqrt_spec (n : ℕ) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  refine isqrtBits_spec n _ 0 (by simp) ?_
  have h := Nat.lt_log2_self (n := n)
  rw [Nat.zero_add, ← pow_add]
  exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem rootFrom_spec (n fuel r : ℕ) (h : n < (r + 1) * (r + 1)) :
    rootFrom n fuel r * rootFrom n fuel r ≤ n ∧ n < (rootFrom n fuel r + 1) * (rootFrom n fuel r + 1) := by
  induction fuel generalizing r with
  | zero => simpa [rootFrom, isqrt] using isqrt_spec n
  | succ fuel ih =>
    simp only [rootFrom]
    have d := Nat.div_add_mod n r
    split_ifs with c
    · apply ih
      have r0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
      have m := Nat.mod_lt n r0
      have t : r + n / r + 1 ≤ 2 * ((r + n / r) / 2 + 1) := by omega
      generalize (r + n / r) / 2 = u at t
      generalize n / r = q at *
      have a : n < r * (q + 1) := by rw [mul_add, mul_one]; omega
      have b : 4 * (r * (q + 1)) ≤ (r + (q + 1)) * (r + (q + 1)) := by
        zify; nlinarith [sq_nonneg ((r : ℤ) - (q + 1))]
      nlinarith [Nat.mul_le_mul t t]
    · refine ⟨?_, h⟩
      have : r ≤ n / r := by omega
      calc r * r ≤ r * (n / r) := Nat.mul_le_mul_left r this
        _ ≤ n := by omega

/-! ### What remains of a number once a factor is removed -/

theorem strip_dvd (p fuel n k : ℕ) : (strip p fuel n k).1 ∣ n := by
  induction fuel generalizing n k with
  | zero => simp [strip]
  | succ fuel ih =>
    simp only [strip]
    split_ifs with c
    · exact (ih _ _).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero c))
    · exact dvd_rfl

theorem strip_mul (p fuel n k : ℕ) : p ^ (strip p fuel n k).2 * (strip p fuel n k).1 = p ^ k * n := by
  induction fuel generalizing n k with
  | zero => simp [strip]
  | succ fuel ih =>
    simp only [strip]
    split_ifs with c
    · rw [ih, pow_succ, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c)]
    · rfl

theorem strip_free {p : ℕ} (hp : 1 < p) (fuel n k : ℕ) (h0 : n ≠ 0) (h : n < 2 ^ (fuel + 1)) :
    ¬ p ∣ (strip p fuel n k).1 := by
  induction fuel generalizing n k with
  | zero =>
    have : n = 1 := by simp at h; omega
    subst this; simpa [strip] using hp.ne'
  | succ fuel ih =>
    simp only [strip]
    split_ifs with c
    · obtain ⟨w, rfl⟩ := Nat.dvd_of_mod_eq_zero c
      rw [Nat.mul_div_cancel_left _ (by omega)]
      refine ih _ _ (by rintro rfl; simp at h0) ?_
      rw [pow_succ] at h
      nlinarith
    · exact fun d => c (Nat.mod_eq_zero_of_dvd d)

theorem stripped_dvd (p n : ℕ) : (stripped p n).1 ∣ n := by
  unfold stripped; split_ifs
  · exact dvd_rfl
  · exact strip_dvd ..

theorem stripped_mul (p n : ℕ) : p ^ (stripped p n).2 * (stripped p n).1 = n := by
  unfold stripped; split_ifs
  · simp
  · simpa using strip_mul p n.log2 n 0

theorem stripped_free {p n : ℕ} (hp : 1 < p) (h0 : n ≠ 0) : ¬ p ∣ (stripped p n).1 := by
  unfold stripped
  rw [ite_eq_right (by simp; omega)]
  exact strip_free hp _ _ _ h0 Nat.lt_log2_self

/-! ### A divisor that each number is free of, once it is divided out -/

theorem common_spec {p : ℕ} (n : ℕ) (hp : 1 < p) : common p n ∣ p ∧ 1 < common p n := by
  unfold common
  have g0 : Nat.gcd p n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  dsimp only
  split_ifs with a b
  · exact ⟨dvd_rfl, hp⟩
  · exact ⟨Nat.gcd_dvd_left .., by omega⟩
  · refine ⟨(Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..), ?_⟩
    have : Nat.gcd (Nat.gcd p n) (stripped (Nat.gcd p n) n).1 ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero g0)).ne'
    omega

theorem common_stays {p n : ℕ} (hp : 1 < p) (h0 : n ≠ 0) (h : common p n = p) :
    Nat.Coprime p (stripped p n).1 := by
  unfold common at h
  dsimp only at h
  split_ifs at h with a b
  · exact Nat.Coprime.coprime_dvd_right (stripped_dvd p n) a
  · rw [h] at b; exact b
  · have i := Nat.gcd_dvd_left (Nat.gcd p n) (stripped (Nat.gcd p n) n).1
    rw [h] at i
    have g : Nat.gcd p n = p := Nat.dvd_antisymm (Nat.gcd_dvd_left ..) i
    rw [g] at h
    exact absurd (Nat.gcd_eq_left_iff_dvd.1 h) (stripped_free hp h0)

theorem commonAll_spec (l : List (ℕ × ℚ)) {p : ℕ} (hp : 1 < p) :
    commonAll l p ∣ p ∧ 1 < commonAll l p ∧
      (commonAll l p = p → (∀ t ∈ l, t.1 ≠ 0) → ∀ t ∈ l, Nat.Coprime p (stripped p t.1).1) := by
  induction l generalizing p with
  | nil => simpa [commonAll] using hp
  | cons a l ih =>
    have c := common_spec a.1 hp
    have i := ih c.2
    change commonAll l (common p a.1) ∣ p ∧ 1 < commonAll l (common p a.1) ∧ (commonAll l (common p a.1) = p → _)
    refine ⟨i.1.trans c.1, i.2.1, fun e h0 => ?_⟩
    have q : common p a.1 = p := Nat.dvd_antisymm c.1 (by simpa [e] using i.1)
    rw [q] at i e
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact common_stays hp (h0 _ (by simp)) q
    · exact i.2.2 e (fun t h => h0 t (by simp [h])) t ht

theorem settled_spec (l : List (ℕ × ℚ)) (h0 : ∀ t ∈ l, t.1 ≠ 0) (fuel : ℕ) {p : ℕ} (hp : 1 < p) (h : p < 2 ^ (fuel + 1)) :
    settled l fuel p ∣ p ∧ 1 < settled l fuel p ∧
      ∀ t ∈ l, Nat.Coprime (settled l fuel p) (stripped (settled l fuel p) t.1).1 := by
  induction fuel generalizing p with
  | zero => simp at h; omega
  | succ fuel ih =>
    have c := commonAll_spec l hp
    simp only [settled]
    split_ifs with e
    · exact ⟨dvd_rfl, hp, c.2.2 e h0⟩
    · obtain ⟨w, hw⟩ := c.1
      have w2 : 2 ≤ w := by
        rcases w with _ | _ | w
        · omega
        · simp at hw; exact absurd hw.symm e
        · omega
      have i := ih c.2.1 (by rw [pow_succ] at h; nlinarith)
      exact ⟨i.1.trans c.1, i.2⟩

/-! ### The primes under the square roots -/

/-- `n` is positive, and its prime factors are in `S`. -/
def Of (S : Finset ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ n.primeFactors ⊆ S

/-- Every number under a square root is positive, and its prime factors are in `S`. -/
def Over (S : Finset ℕ) (l : List (ℕ × ℚ)) : Prop := ∀ t ∈ l, Of S t.1

variable {S : Finset ℕ}

theorem Of.dvd {m n : ℕ} (h : Of S n) (d : m ∣ n) : Of S m :=
  ⟨fun e => h.1 (by rw [e] at d; exact Nat.eq_zero_of_zero_dvd d), (Nat.primeFactors_mono d h.1).trans h.2⟩

theorem Of.mul {m n : ℕ} (hm : Of S m) (hn : Of S n) : Of S (m * n) :=
  ⟨mul_ne_zero hm.1 hn.1, by rw [Nat.primeFactors_mul hm.1 hn.1]; exact Finset.union_subset hm.2 hn.2⟩

theorem of_one : Of S 1 := ⟨one_ne_zero, by simp⟩

theorem over_put {n : ℕ} {q : ℚ} {l : List (ℕ × ℚ)} (hn : Of S n) (hl : Over S l) : Over S (put n q l) := by
  induction l with
  | nil => unfold put; split_ifs <;> simp [Over, hn]
  | cons t l ih =>
    obtain ⟨m, r⟩ := t
    have h1 : Of S m := hl (m, r) (by simp)
    have h2 : Over S l := fun t h => hl t (by simp [h])
    have h3 := ih h2
    unfold put
    split_ifs <;> simp only [Over, List.mem_cons, forall_eq_or_imp] at * <;> tauto

theorem over_insert {n : ℕ} {q : ℚ} {l : List (ℕ × ℚ)} (hn : Of S n) (hl : Over S l) : Over S (insert n q l) := by
  unfold insert
  split
  · rename_i m k h
    obtain ⟨t, tl, ht⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at ht
    obtain ⟨k', -, e⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact over_put (hl t tl) hl
  · exact over_put hn hl

theorem tidy_dvd (large : Bool) (n : ℕ) (q : ℚ) : (tidy large n q).1 ∣ n := by
  unfold tidy
  split_ifs
  · split
    · rename_i s m h; exact ⟨s ^ 2, by rw [← rootParts_spec h]; ring⟩
    · exact dvd_rfl
  · exact dvd_rfl

theorem over_foldr {l acc : List (ℕ × ℚ)} (hl : Over S l) (ha : Over S acc) :
    Over S (l.foldr (fun t acc => insert t.1 t.2 acc) acc) := by
  induction l with
  | nil => exact ha
  | cons t l ih => exact over_insert (hl t (by simp)) (ih fun t h => hl t (by simp [h]))

theorem over_scale {n : ℕ} {q : ℚ} {l : List (ℕ × ℚ)} (hn : Of S n) (hl : Over S l) : Over S (scale n q l) := by
  unfold scale
  induction l with
  | nil => simp [Over]
  | cons t l ih =>
    have ht : Of S t.1 := hl t (by simp)
    refine over_insert ?_ (ih fun t h => hl t (by simp [h]))
    exact ((hn.dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))).mul (ht.dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)))).dvd
      (tidy_dvd ..)

theorem over_add {a b : Flat} (ha : Over S a.terms) (hb : Over S b.terms) : Over S (a + b).terms := over_foldr ha hb

theorem over_neg {a : Flat} (ha : Over S a.terms) : Over S (-a).terms := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show t ∈ a.terms.map fun t => (t.1, -t.2) from ht)
  exact ha u hu

theorem over_sub {a b : Flat} (ha : Over S a.terms) (hb : Over S b.terms) : Over S (a - b).terms :=
  over_add ha (over_neg hb)

theorem over_mul {a b : Flat} (ha : Over S a.terms) (hb : Over S b.terms) : Over S (a * b).terms := by
  change Over S (a.terms.foldr (fun t acc => (scale t.1 t.2 b.terms).foldr (fun s acc => insert s.1 s.2 acc) acc) [])
  generalize a.terms = l at ha
  induction l with
  | nil => simp [Over]
  | cons t l ih => exact over_foldr (over_scale (ha t (by simp)) hb) (ih fun t h => ha t (by simp [h]))

theorem over_ofRat (q : ℚ) : Over S (ofRat q).terms := by
  unfold ofRat; intro t ht
  split_ifs at ht
  · simp at ht
  · simp only [List.mem_singleton] at ht; subst ht; exact of_one

/-! ### A number split into two parts -/

theorem strip_root (p n : ℕ) :
    √(n : ℝ) = ((p ^ ((stripped p n).2 / 2) : ℕ) : ℝ) * √((stripped p n).1 : ℝ) *
      (if (stripped p n).2 % 2 = 0 then 1 else √(p : ℝ)) := by
  have e : ((p : ℝ) ^ (stripped p n).2) * (stripped p n).1 = n := by exact_mod_cast stripped_mul p n
  generalize (stripped p n).2 = k at *
  generalize (stripped p n).1 = m at *
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega, ← e, pow_mul', Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    push_cast; ring
  · rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega, ← e, pow_succ, pow_mul', mul_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
    push_cast; ring

/-- A number is `a + b√p`, where no number under a square root in `a` or `b` has a factor of `p`. -/
theorem part_spec {p : ℕ} {x : Flat} (hx : Over S x.terms)
    (hp : ∀ t ∈ x.terms, Nat.Coprime p (stripped p t.1).1) :
    x.val = (part p x).1.val + (part p x).2.val * √(p : ℝ) ∧
      Over (S \ p.primeFactors) (part p x).1.terms ∧ Over (S \ p.primeFactors) (part p x).2.terms := by
  unfold part val
  dsimp only
  generalize x.terms = l at hx hp
  induction l with
  | nil => simp [Over]
  | cons t l ih =>
    have i := ih (fun t h => hx t (by simp [h])) (fun t h => hp t (by simp [h]))
    have c := hp t (by simp)
    have o : Of (S \ p.primeFactors) (stripped p t.1).1 := by
      have o := (hx t (by simp)).dvd (stripped_dvd p t.1)
      refine ⟨o.1, fun q hq => Finset.mem_sdiff.2 ⟨o.2 hq, fun h => ?_⟩⟩
      exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors h).one_lt (Nat.dvd_of_mem_primeFactors h)
        (Nat.dvd_of_mem_primeFactors hq) c
    have e := strip_root p t.1
    have y := tidy_spec (decide (t.1 ≥ told)) (stripped p t.1).1 (t.2 * ((p ^ ((stripped p t.1).2 / 2) : ℕ) : ℚ))
    have z := fun (q : ℚ) (l : List (ℕ × ℚ)) (hl : Over (S \ p.primeFactors) l) => over_insert (q := q)
      (o.dvd (tidy_dvd (decide (t.1 ≥ told)) (stripped p t.1).1 (t.2 * ((p ^ ((stripped p t.1).2 / 2) : ℕ) : ℚ)))) hl
    rw [List.foldr_cons, termsVal_cons, i.1]
    split_ifs with k
    · rw [ite_eq_left k] at e
      refine ⟨?_, z _ _ i.2.1, i.2.2⟩
      dsimp only
      rw [termsVal_insert, y, e]; push_cast; ring
    · rw [ite_eq_right k] at e
      refine ⟨?_, i.2.1, z _ _ i.2.2⟩
      dsimp only
      rw [termsVal_insert, y, e]; push_cast; ring

/-! ### The sign -/

theorem prime_none {x : Flat} (h : prime? x = none) : ∀ t ∈ x.terms, t.1 = 1 := by
  unfold prime? at h
  simpa using h

theorem prime_some {x : Flat} {p : ℕ} (hx : Over S x.terms) (h : prime? x = some p) :
    1 < p ∧ (S \ p.primeFactors).card < S.card ∧ ∀ t ∈ x.terms, Nat.Coprime p (stripped p t.1).1 := by
  unfold prime? at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some ht
  have n1 : t.1 ≠ 1 := by simpa using List.find?_some ht
  have o := hx t m
  have s := settled_spec x.terms (fun t h => (hx t h).1) t.1.log2 (p := t.1) (by have := o.1; omega) Nat.lt_log2_self
  refine ⟨s.2.1, ?_, s.2.2⟩
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (n := settled x.terms t.1.log2 t.1) (by have := s.2.1; omega)
  have q1 : q ∈ S := (o.dvd (d.trans s.1)).2 (Nat.mem_primeFactors.2 ⟨hq, dvd_rfl, hq.ne_zero⟩)
  have q2 : q ∈ (settled x.terms t.1.log2 t.1).primeFactors := Nat.mem_primeFactors.2 ⟨hq, d, by have := s.2.1; omega⟩
  exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (h q1)).2 q2⟩

theorem whole_val {x : Flat} (h : ∀ t ∈ x.terms, t.1 = 1) : x.val = x.whole := by
  unfold val whole
  generalize x.terms = l at h
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [termsVal_cons, ih fun t m => h t (by simp [m]), h t (by simp)]; simp

theorem signRat_spec (q : ℚ) : signRat q = (SignType.sign (q : ℝ) : ℤ) := by
  unfold signRat
  split_ifs with a b
  · rw [sign_neg (by exact_mod_cast a)]; rfl
  · simp [b]
  · rw [sign_pos (by exact_mod_cast lt_of_le_of_ne (not_lt.1 a) (Ne.symm b))]; rfl

/-- For positive `s`, the sign of `a + b s` is determined by the signs of `a`, `b` and `a² - s² b²`. -/
theorem sign_two (a b s : ℝ) (hs : 0 < s) :
    (SignType.sign (a + b * s) : ℤ) =
      if (SignType.sign b : ℤ) = 0 then (SignType.sign a : ℤ) else if (SignType.sign a : ℤ) = 0 then (SignType.sign b : ℤ)
      else if (SignType.sign a : ℤ) = SignType.sign b then (SignType.sign a : ℤ)
      else SignType.sign a * SignType.sign (a * a - s * s * b * b) := by
  have e : a * a - s * s * b * b = (a - b * s) * (a + b * s) := by ring
  rw [e, sign_mul]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · have : a + b * s < 0 := by nlinarith
    simp [sign_neg ha, sign_neg hb, sign_neg this]
  · simp
  · have : a - b * s < 0 := by nlinarith
    simp [sign_neg ha, sign_pos hb, sign_neg this]
  · have : b * s < 0 := by nlinarith
    simp [sign_neg hb, sign_neg this]
  · simp
  · have : 0 < b * s := by positivity
    simp [sign_pos hb, sign_pos this]
  · have : 0 < a - b * s := by nlinarith
    simp [sign_pos ha, sign_neg hb, sign_pos this]
  · simp
  · have : 0 < a + b * s := by positivity
    simp [sign_pos ha, sign_pos hb, sign_pos this]

theorem val_norm (a b : Flat) (p : ℕ) :
    (a * a - ofRat p * b * b).val = a.val * a.val - √(p : ℝ) * √(p : ℝ) * b.val * b.val := by
  rw [val_sub, val_mul, val_mul, val_mul, val_ofRat, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

theorem over_norm {a b : Flat} (p : ℕ) (ha : Over S a.terms) (hb : Over S b.terms) :
    Over S (a * a - ofRat p * b * b).terms :=
  over_sub (over_mul ha ha) (over_mul (over_mul (over_ofRat _) hb) hb)

theorem signIn_spec (fuel : ℕ) {S : Finset ℕ} {x : Flat} (hx : Over S x.terms) (h : S.card ≤ fuel) :
    signIn fuel x = (SignType.sign x.val : ℤ) := by
  induction fuel generalizing S x with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    rw [signIn, signRat_spec, whole_val]
    intro t ht
    have o := hx t ht
    rcases Nat.primeFactors_eq_empty.1 (Finset.subset_empty.1 o.2) with z | z
    · exact absurd z o.1
    · exact z
  | succ fuel ih =>
    rw [signIn]
    split
    · rename_i e; rw [signRat_spec, whole_val (prime_none e)]
    · rename_i p e
      have s := prime_some hx e
      have c := part_spec hx s.2.2
      have k : (S \ p.primeFactors).card ≤ fuel := by have := s.2.1; omega
      dsimp only
      rw [ih c.2.1 k, ih c.2.2 k, ih (over_norm p c.2.1 c.2.2) k, val_norm, c.1]
      exact (sign_two _ _ _ (Real.sqrt_pos.2 (by have := s.1; positivity))).symm

/-! ### The sign at a given number of bits -/

theorem about_spec (p : ℤ) (n : ℕ) (q : ℚ) :
    (about p n q : ℝ) ≤ |(q : ℝ)| * √(n : ℝ) * 2 ^ p ∧ |(q : ℝ)| * √(n : ℝ) * 2 ^ p < about p n q + 1 := by
  have key : ∀ (w r : ℕ) (T : ℝ), 0 ≤ T → (w : ℝ) ≤ T ^ 2 → T ^ 2 < w + 1 → r * r ≤ w → w < (r + 1) * (r + 1) →
      (r : ℝ) ≤ T ∧ T < r + 1 := by
    intro w r T t0 h1 h2 h3 h4
    have h3' : (r : ℝ) * r ≤ w := by exact_mod_cast h3
    have h4' : (w : ℝ) + 1 ≤ (r + 1) * (r + 1) := by exact_mod_cast h4
    constructor
    · by_contra c; push Not at c; nlinarith
    · by_contra c; push Not at c; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  unfold about
  dsimp only
  generalize hw : (if p ≥ 0 then (q.num.natAbs * q.num.natAbs * n) <<< (2 * p.toNat) / (q.den * q.den)
    else q.num.natAbs * q.num.natAbs * n / (q.den * q.den) <<< (2 * (-p).toNat)) = w
  have d0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have sq : (|(q : ℝ)| * √(n : ℝ) * 2 ^ p) ^ 2 =
      (q.num.natAbs * q.num.natAbs * n : ℝ) / (q.den * q.den) * ((2 : ℝ) ^ p) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have : ((q.num.natAbs : ℝ)) * q.num.natAbs = (q.num : ℝ) * q.num := by
      have z : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [z, abs_mul_abs_self]
    rw [this]
    have : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [this]; field_simp
  have fl : (w : ℝ) ≤ (|(q : ℝ)| * √(n : ℝ) * 2 ^ p) ^ 2 ∧ (|(q : ℝ)| * √(n : ℝ) * 2 ^ p) ^ 2 < w + 1 := by
    rw [sq]
    split_ifs at hw with c
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le c
      have e : (q.num.natAbs * q.num.natAbs * n : ℝ) / (q.den * q.den) * ((2 : ℝ) ^ (k : ℤ)) ^ 2 =
          ((q.num.natAbs * q.num.natAbs * n * 2 ^ (2 * k) : ℕ) : ℝ) / ((q.den * q.den : ℕ) : ℝ) := by
        push_cast; rw [zpow_natCast]; ring
      rw [e, ← hw, Nat.shiftLeft_eq, Int.toNat_natCast, ← Nat.floor_div_eq_div (K := ℝ)]
      exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -p by omega)
      have hp : p = -(k : ℤ) := by omega
      subst hp
      have e : (q.num.natAbs * q.num.natAbs * n : ℝ) / (q.den * q.den) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 =
          ((q.num.natAbs * q.num.natAbs * n : ℕ) : ℝ) / ((q.den * q.den * 2 ^ (2 * k) : ℕ) : ℝ) := by
        push_cast; rw [zpow_neg, zpow_natCast]; field_simp; ring
      rw [e, ← hw, Nat.shiftLeft_eq, neg_neg, Int.toNat_natCast, ← Nat.floor_div_eq_div (K := ℝ)]
      exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have rt := rootFrom_spec w 40 (2 ^ (w.log2 / 2 + 1)) (by
    have h := Nat.lt_log2_self (n := w)
    have : 2 ^ (w.log2 + 1) ≤ 2 ^ (w.log2 / 2 + 1) * 2 ^ (w.log2 / 2 + 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (h.trans_le this).trans_le (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  exact key w _ _ (by positivity) fl.1 fl.2 rt.1 rt.2

theorem signBy_spec (bits : ℕ) {x : Flat} {s : ℤ} (h0 : x.terms ≠ []) (h : signBy bits x = some s) :
    s = (SignType.sign x.val : ℤ) := by
  unfold signBy at h
  dsimp only at h
  generalize ((bits : ℤ) - _ / 2) = p at h
  have err : ∀ (l : List (ℕ × ℚ)) (s : ℤ),
      |((l.foldl (fun s t => let a : Int := about p t.1 t.2; if t.2.num < 0 then s - a else s + a) s : ℤ) : ℝ)
        - (s + 2 ^ p * termsVal l)| ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro s
      have a := about_spec p t.1 t.2
      rw [List.foldl_cons, termsVal_cons, List.length_cons]
      dsimp only at ih ⊢
      have i := abs_le.1 (ih (if t.2.num < 0 then s - about p t.1 t.2 else s + about p t.1 t.2))
      rw [abs_le]
      split_ifs at i ⊢ with c
      · have : |(t.2 : ℝ)| = -t.2 := abs_of_neg (by exact_mod_cast Rat.num_neg.1 c)
        rw [this] at a
        push_cast at i ⊢
        constructor <;> nlinarith
      · have : |(t.2 : ℝ)| = t.2 := abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.1 (not_lt.1 c))
        rw [this] at a
        push_cast at i ⊢
        constructor <;> nlinarith
  have e := err x.terms 0
  dsimp only at e
  generalize x.terms.foldl (fun (s : ℤ) t => if t.2.num < 0 then s - (about p t.1 t.2 : ℤ) else s + (about p t.1 t.2 : ℤ)) 0 = v at h e
  split_ifs at h with c d
  all_goals
    obtain rfl := Option.some.inj h
    have len : 0 < x.terms.length := List.length_pos_iff.2 h0
    have p0 : (0 : ℝ) < 2 ^ p := by positivity
    have e := abs_le.1 e
    have len' : (0 : ℝ) < x.terms.length := by exact_mod_cast len
    simp only [Int.cast_zero, zero_add] at e
  · have b : (v : ℝ) ≤ -(2 * x.terms.length) := by exact_mod_cast (show v ≤ -(2 * (x.terms.length : ℤ)) by omega)
    rw [sign_neg (show x.val < 0 from ?_)]; · rfl
    by_contra n; push Not at n
    have := mul_nonneg p0.le n
    unfold val at this; linarith [e.1]
  · have b : (2 * x.terms.length : ℝ) ≤ v := by exact_mod_cast (show 2 * (x.terms.length : ℤ) ≤ v by omega)
    rw [sign_pos (show 0 < x.val from ?_)]; · rfl
    by_contra n; push Not at n
    have := mul_nonpos_of_nonneg_of_nonpos p0.le n
    unfold val at this; linarith [e.2]

/-! ### The result -/

/-- No number under a square root is zero. This is true of every number that `ofRat` and `rootParts` produce. -/
def Fit (x : Flat) : Prop := ∀ t ∈ x.terms, t.1 ≠ 0

theorem over_of_fit {x : Flat} (h : Fit x) : ∃ S : Finset ℕ, Over S x.terms ∧ S.card ≤ x.primes := by
  unfold Fit at h
  unfold primes
  generalize x.terms = l at h
  induction l with
  | nil => exact ⟨∅, by simp [Over], by simp⟩
  | cons t l ih =>
    obtain ⟨S, hS, c⟩ := ih fun t m => h t (by simp [m])
    refine ⟨t.1.primeFactors ∪ S, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨h _ (by simp), Finset.subset_union_left⟩
      · exact ⟨(hS u hu).1, (hS u hu).2.trans Finset.subset_union_right⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ c
      have n0 : t.1 ≠ 0 := h t (by simp)
      have a : 2 ^ t.1.primeFactors.card ≤ t.1 := calc
        2 ^ t.1.primeFactors.card ≤ ∏ p ∈ t.1.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ t.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero n0) (Nat.prod_primeFactors_dvd _)
      exact (Nat.le_log2 n0).2 a

/-- The sign test is correct. -/
theorem sign_spec {x : Flat} (h : Fit x) : sign x = (SignType.sign x.val : ℤ) := by
  unfold sign
  split
  · rename_i e; simp [val, e]
  · rename_i t e
    have v : x.val = t.2 * √(t.1 : ℝ) := by simp [val, e]
    have n0 : t.1 ≠ 0 := h t (by simp [e])
    have r : (0 : ℝ) < √(t.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero n0)
    rw [v, sign_mul, sign_pos r, mul_one, ← signRat_spec]
    unfold signRat
    simp [Rat.num_neg, n0]
  · rename_i n1 n2
    have h0 : x.terms ≠ [] := fun e => n1 e
    obtain ⟨S, hS, c⟩ := over_of_fit h
    cases e : signBy 60 x with
    | some s => simpa using signBy_spec 60 h0 e
    | none => cases e2 : signBy 240 x with
      | some s => simpa using signBy_spec 240 h0 e2
      | none => simpa using signIn_spec x.primes hS c

theorem isZero_spec {x : Flat} (h : Fit x) : isZero x = true ↔ x.val = 0 := by
  unfold isZero
  have z : ∀ s : SignType, (s : ℤ) = 0 ↔ s = 0 := by decide
  rw [sign_spec h, beq_iff_eq, z, sign_eq_zero_iff]

/-! ### The reciprocal -/

theorem val_zero : (ofRat 0).val = 0 := by rw [val_ofRat]; simp

theorem invIn_spec (fuel : ℕ) {S : Finset ℕ} {x : Flat} (hx : Over S x.terms) (h : S.card ≤ fuel) :
    (invIn fuel x).val = x.val⁻¹ := by
  have z : ∀ s : SignType, (s : ℤ) = 0 ↔ s = 0 := by decide
  induction fuel generalizing S x with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    rw [invIn, val_ofRat, whole_val]
    · push_cast; rfl
    intro t ht
    have o := hx t ht
    rcases Nat.primeFactors_eq_empty.1 (Finset.subset_empty.1 o.2) with z | z
    · exact absurd z o.1
    · exact z
  | succ fuel ih =>
    rw [invIn]
    split
    · rename_i e; rw [val_ofRat, whole_val (prime_none e)]; push_cast; rfl
    · rename_i p e
      have s := prime_some hx e
      have c := part_spec hx s.2.2
      have k : (S \ p.primeFactors).card ≤ fuel := by have := s.2.1; omega
      have n := over_norm p c.2.1 c.2.2
      have q : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt (by positivity)
      have f : ((part p x).1.val - (part p x).2.val * √(p : ℝ)) * x.val =
          ((part p x).1 * (part p x).1 - ofRat p * (part p x).2 * (part p x).2).val := by
        rw [val_norm, c.1]; ring
      dsimp only
      split_ifs with n0 x0
      · rw [signIn_spec (fuel + 1) hx h, z, sign_eq_zero_iff] at x0
        rw [val_zero, x0, inv_zero]
      · rw [signIn_spec (fuel + 1) hx h, z, sign_eq_zero_iff] at x0
        rw [signIn_spec fuel n k, z, sign_eq_zero_iff, ← f] at n0
        have a : (part p x).1.val = (part p x).2.val * √(p : ℝ) := by
          rcases mul_eq_zero.1 n0 with h | h
          · linarith
          · exact absurd h x0
        rw [ih (over_add c.2.1 c.2.1) k, val_add, c.1, ← a]
      · rw [signIn_spec fuel n k, z, sign_eq_zero_iff, ← f] at n0
        have y := tidy_spec true p 1
        have w : (Flat.mk [tidy true p 1]).val = √(p : ℝ) := by
          simp only [val, termsVal_cons, termsVal_nil, add_zero]; rw [y]; simp
        rw [val_mul, ih n k, val_sub, val_mul, w, ← f]
        have x0 := right_ne_zero_of_mul n0
        have l0 := left_ne_zero_of_mul n0
        rw [mul_comm (√(p : ℝ))]
        field_simp

/-- The reciprocal of a number is the reciprocal of the real it denotes, and it is zero for zero. -/
theorem inv_spec {x : Flat} (h : Fit x) : (inv x).val = x.val⁻¹ := by
  obtain ⟨S, hS, c⟩ := over_of_fit h
  exact invIn_spec _ hS c

/-! ### Whatever is built from fit numbers is fit -/

theorem fit_iff {x : Flat} : Fit x ↔ ∃ S, Over S x.terms :=
  ⟨fun h => (over_of_fit h).imp fun _ h => h.1, fun ⟨_, h⟩ t ht => (h t ht).1⟩

theorem Of.mono {S T : Finset ℕ} (h : S ⊆ T) {n : ℕ} (o : Of S n) : Of T n := ⟨o.1, o.2.trans h⟩

theorem fit_two {a b : Flat} (ha : Fit a) (hb : Fit b) : ∃ S, Over S a.terms ∧ Over S b.terms := by
  obtain ⟨S, hS⟩ := fit_iff.1 ha
  obtain ⟨T, hT⟩ := fit_iff.1 hb
  exact ⟨S ∪ T, fun t h => (hS t h).mono Finset.subset_union_left, fun t h => (hT t h).mono Finset.subset_union_right⟩

theorem fit_add {a b : Flat} (ha : Fit a) (hb : Fit b) : Fit (a + b) :=
  let ⟨_, h, k⟩ := fit_two ha hb; fit_iff.2 ⟨_, over_add h k⟩
theorem fit_sub {a b : Flat} (ha : Fit a) (hb : Fit b) : Fit (a - b) :=
  let ⟨_, h, k⟩ := fit_two ha hb; fit_iff.2 ⟨_, over_sub h k⟩
theorem fit_mul {a b : Flat} (ha : Fit a) (hb : Fit b) : Fit (a * b) :=
  let ⟨_, h, k⟩ := fit_two ha hb; fit_iff.2 ⟨_, over_mul h k⟩
theorem fit_neg {a : Flat} (ha : Fit a) : Fit (-a) :=
  let ⟨_, h⟩ := fit_iff.1 ha; fit_iff.2 ⟨_, over_neg h⟩
theorem fit_ofRat (q : ℚ) : Fit (ofRat q) := fit_iff.2 ⟨∅, over_ofRat q⟩

theorem over_invIn (fuel : ℕ) {S : Finset ℕ} {x : Flat} (hx : Over S x.terms) : Over S (invIn fuel x).terms := by
  induction fuel generalizing S x with
  | zero => exact over_ofRat _
  | succ fuel ih =>
    rw [invIn]
    split
    · exact over_ofRat _
    · rename_i p e
      have s := prime_some hx e
      have c := part_spec hx s.2.2
      have up : ∀ {l : List (ℕ × ℚ)}, Over (S \ p.primeFactors) l → Over S l := fun h t m => (h t m).mono Finset.sdiff_subset
      have pS : Of S p := by
        unfold prime? at e
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
        have m := List.mem_of_find?_eq_some ht
        have n1 : t.1 ≠ 1 := by simpa using List.find?_some ht
        have o := hx t m
        exact o.dvd (settled_spec x.terms (fun t h => (hx t h).1) t.1.log2 (p := t.1) (by have := o.1; omega)
          Nat.lt_log2_self).1
      dsimp only
      split_ifs
      · exact over_ofRat _
      · exact ih (over_add (up c.2.1) (up c.2.1))
      · refine over_mul (over_sub (up c.2.1) (over_mul ?_ (up c.2.2))) (ih (up (over_norm p c.2.1 c.2.2)))
        intro t ht
        rw [List.mem_singleton.1 ht]
        exact pS.dvd (tidy_dvd ..)

theorem fit_inv {a : Flat} (ha : Fit a) : Fit (inv a) :=
  let ⟨_, h⟩ := fit_iff.1 ha; fit_iff.2 ⟨_, over_invIn _ h⟩

end LeanKernel.Flat
