import Proofs.TightPoly

/-!
# Polynomials with whole numbers as coefficients

The kernel follows a surface through a cell by a polynomial with whole numbers as coefficients and an error. This file proves that
the error is kept right: when the coefficients are rounded, when the polynomial is moved to a part of the cell, and in its range.

## Main definitions

* `LeanKernel.Tight.Poly.Near`: the value of the polynomial at a point is within its error of a number.

## Main statements

* `LeanKernel.Tight.Poly.near_ofCube`: a polynomial with enclosures as coefficients, rounded.
* `LeanKernel.Tight.Poly.near_moved`: a polynomial over a part of the cell.
* `LeanKernel.Tight.Poly.range_spec`: the range over the cell.

## Tags

polynomial, interval arithmetic, rounding error, Horner's rule
-/

namespace LeanKernel
namespace Tight

open Finset

theorem one_pos : (0 : ℝ) < (one : ℤ) := by unfold one; positivity

/-- The number that a multiple of `2⁻ᵇ` stands for. -/
noncomputable def real (m : ℤ) : ℝ := m / (one : ℤ)

theorem real_one : real one = 1 := div_self one_pos.ne'

/-- A product is rounded down by less than one unit. -/
theorem scaled_spec (r x : ℤ) : (scaled (r * x) : ℝ) ≤ real r * x ∧ real r * x - 1 ≤ scaled (r * x) := by
  have e : scaled (r * x) = (r * x) / one := by simp [scaled, one, Int.shiftRight_eq_div_pow]
  have h : real r * x = ((r * x : ℤ) : ℝ) / (one : ℤ) := by rw [real]; push_cast; ring
  have p : 0 < one := by unfold one; positivity
  have a : one * (r * x / one) ≤ r * x := Int.mul_ediv_self_le p.ne'
  have b : r * x < one * (r * x / one) + one := Int.lt_mul_ediv_self_add p
  have a : ((one : ℤ) : ℝ) * (r * x / one : ℤ) ≤ (r * x : ℤ) := by exact_mod_cast a
  have b : ((r * x : ℤ) : ℝ) < (one : ℤ) * (r * x / one : ℤ) + (one : ℤ) := by exact_mod_cast b
  rw [e, h]
  exact ⟨by rw [le_div_iff₀ one_pos]; linarith, by rw [sub_le_iff_le_add, div_le_iff₀ one_pos]; linarith⟩

theorem mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

/-! ### Sums over the coefficients -/

/-- The sum of all coefficients, each times a weight for each of its powers. -/
def weigh (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (f g h : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), f i * ∑ j ∈ range (n + 1), g j * ∑ k ∈ range (n + 1), h k * c i j k

theorem weigh_flat (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (f g h : ℕ → ℝ) :
    weigh n c f g h = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), f i * g j * h k * c i j k := by
  simp only [weigh, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Coefficients that differ little give sums that differ little, where no weight is above one. -/
theorem weigh_near {n : ℕ} {c d : ℕ → ℕ → ℕ → ℝ} {f g h : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (hh : ∀ i, |h i| ≤ 1)
    {e : ℕ → ℕ → ℕ → ℝ} (he : ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, |c i j k - d i j k| ≤ e i j k) :
    |weigh n c f g h - weigh n d f g h| ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), e i j k := by
  rw [weigh_flat, weigh_flat, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul]
  simp only [mem_range, Nat.lt_succ_iff] at hi hj hk
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le (mul_le (hf i) (hg j)) (hh k))).trans (he i hi j hj k hk)

namespace Poly

/-- The coefficients as real numbers. -/
def coeff (p : Cube ℤ) (i j k : ℕ) : ℝ := p.at_ i j k

/-- The value of a polynomial at a point of the cell is within its error of the number `r`. -/
def Near (p : Poly) (t : V3 ℝ) (r : ℝ) : Prop := |Cube.val p.n (coeff p.toCube) t - r| ≤ p.off

theorem pow_le {x : ℝ} (h : |x| ≤ 1) (i : ℕ) : |x ^ i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h

theorem near_neg {p : Poly} {t : V3 ℝ} {r : ℝ} (h : p.Near t r) : p.neg.Near t (-r) := by
  have e : ∀ i j k, coeff p.neg.toCube i j k = -coeff p.toCube i j k := fun i j k => by
    have g : ∀ (l : Array ℤ) (x : ℕ), (l.map (- ·))[x]! = -l[x]! := fun l x => by
      by_cases h : x < l.size
      · rw [getElem!_pos _ _ (by simpa using h), getElem!_pos l x h]; simp
      · rw [getElem!_neg _ _ (by simpa using h), getElem!_neg l x h]; rfl
    simp only [coeff, Cube.at_, neg, g, Int.cast_neg]
  have v : Cube.val p.neg.n (coeff p.neg.toCube) t = -Cube.val p.n (coeff p.toCube) t := by
    have := Cube.val_smul p.n (-1) (coeff p.toCube) t
    simp only [neg_one_mul] at this
    rw [← this]; exact congrArg (Cube.val p.n · t) (by funext i j k; exact e i j k)
  unfold Near at *
  rw [v, show (p.neg.off : ℝ) = p.off from rfl, ← abs_neg]; convert h using 2; ring

/-! ### Rounding -/

theorem scale_pos (q : ℚ) : 0 < scale q := by
  unfold scale; dsimp only
  split_ifs
  · positivity
  · rw [Rat.mkRat_eq_div]; positivity

theorem le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (n : ℕ), n ≤ l.foldl (fun n x => max n (f x)) n ∧ ∀ x ∈ l, f x ≤ l.foldl (fun n x => max n (f x)) n
  | [], n => by simp
  | a :: l, n => by
    have h := le_foldl_max f l (max n (f a))
    refine ⟨(le_max_left _ _).trans h.1, fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x m

theorem mem_terms {p : Cube Iv} {i j k : ℕ} (z : Cube.isZero (p.got i j k) = false) : (i, j, k, p.got i j k) ∈ p.terms := by
  have b : i ≤ p.n ∧ j ≤ p.n ∧ k ≤ p.n := by
    by_contra b
    rw [Cube.got_above (by omega)] at z; exact absurd z (by decide)
  have g : p.got i j k = p.at_ i j k := Cube.got_at (by simpa [Nat.lt_succ_iff] using b.1) (by simpa [Nat.lt_succ_iff] using b.2.1) (by simpa [Nat.lt_succ_iff] using b.2.2)
  rw [g] at z ⊢
  simp only [Cube.terms, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨i, by omega, j, by omega, k, by omega, by simp [z]⟩

theorem below_degree {p : Cube Iv} {c : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, (p.got i j k).Holds (c i j k)) : Cube.Below p.degree c := fun i j k l => by
  cases z : Cube.isZero (p.got i j k)
  · have := (le_foldl_max (fun e : ℕ × ℕ × ℕ × Iv => max e.1 (max e.2.1 e.2.2.1)) p.terms 0).2 _ (mem_terms z)
    change max i (max j k) ≤ p.degree at this
    omega
  · exact Cube.coeff_zero h z

theorem degree_le (p : Cube Iv) : p.degree ≤ p.n := by
  have : ∀ (l : List (ℕ × ℕ × ℕ × Iv)) (n : ℕ), (∀ e ∈ l, e ∈ p.terms) → n ≤ p.n →
      l.foldl (fun n (i, j, k, _) => max n (max i (max j k))) n ≤ p.n := fun l => by
    induction l with
    | nil => intro n _ h; exact h
    | cons a l ih =>
      intro n m h
      have := Cube.terms_mem (m a (by simp))
      exact ih _ (fun e h => m e (by simp [h])) (by simp only [max_le_iff]; exact ⟨h, this.1, this.2.1, this.2.2.1⟩)
  exact this _ 0 (fun _ h => h) (Nat.zero_le _)

/-- A polynomial with enclosures as coefficients, rounded, is near a positive multiple of each number it holds. -/
theorem near_ofCube {p : Cube Iv} {t : V3 ℝ} {r : ℝ} (ht : Linear.Within t) (h : Cube.Holds t p r) :
    ∃ s : ℝ, 0 < s ∧ (ofCube p).Near t (s * r) := by
  obtain ⟨c, hc, rfl⟩ := h
  set q := scale (p.terms.foldl (fun s (_, _, _, x) => max s (max x.hi (-x.lo))) 0) with hq
  have q0 : (0 : ℝ) < q := by exact_mod_cast scale_pos _
  refine ⟨q, q0, ?_⟩
  rw [Cube.val_more (degree_le p) (below_degree hc), ← Cube.val_smul]
  change |weigh p.degree (coeff (ofCube p).toCube) (t.x ^ ·) (t.y ^ ·) (t.z ^ ·) - weigh p.degree _ (t.x ^ ·) (t.y ^ ·) (t.z ^ ·)| ≤ _
  refine (weigh_near (pow_le ht.1) (pow_le ht.2.1) (pow_le ht.2.2)
    (e := fun i j k => (((p.got i j k).hi * q).ceil - ((p.got i j k).lo * q).floor : ℤ)) fun i hi j hj k hk => ?_).trans (le_of_eq ?_)
  · have e : coeff (ofCube p).toCube i j k = (((p.got i j k).lo * q).floor : ℤ) := by
      simp only [coeff, ofCube, ← hq]; rw [Cube.build_at _ hi hj hk]
    have l : ((((p.got i j k).lo * q).floor : ℤ) : ℝ) ≤ q * c i j k := by
      have a : ((((p.got i j k).lo * q).floor : ℤ) : ℝ) ≤ (p.got i j k).lo * q := by exact_mod_cast Rat.floor_le _
      nlinarith [(hc i j k).1]
    have u : q * c i j k ≤ (((p.got i j k).hi * q).ceil : ℤ) := by
      have a : ((p.got i j k).hi * q : ℝ) ≤ (((p.got i j k).hi * q).ceil : ℤ) := by exact_mod_cast Rat.le_ceil
      nlinarith [(hc i j k).2]
    rw [e, abs_le]; push_cast; constructor <;> linarith
  · simp only [ofCube, ← hq]
    rw [Cube.total_eq]; push_cast
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    simp only [Cube.build_n, mem_range, Nat.lt_succ_iff] at hi hj hk
    rw [Cube.build_at _ hi hj hk]; push_cast; rfl

/-! ### Range -/

/-- The function is between the bounds of its range throughout the cell. -/
theorem range_spec {p : Poly} {t : V3 ℝ} {r : ℝ} (ht : Linear.Within t) (h : p.Near t r) : (p.range.1 : ℝ) ≤ r ∧ r ≤ p.range.2 := by
  have h := abs_le.1 h
  have z : (0 : ℕ) ∈ Finset.range (p.n + 1) := by simp
  -- The value is the first coefficient and the sum of the other terms.
  have first : (p.at_ 0 0 0 : ℝ) = ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), ∑ k ∈ Finset.range (p.n + 1),
      if i + j + k = 0 then (p.at_ i j k : ℝ) else 0 := by
    rw [sum_eq_single_of_mem 0 z fun i _ hi => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ite_eq_right (by omega),
      sum_eq_single_of_mem 0 z fun j _ hj => sum_eq_zero fun k _ => ite_eq_right (by omega),
      sum_eq_single_of_mem 0 z fun k _ hk => ite_eq_right (by omega)]; simp
  have v : Cube.val p.n (coeff p.toCube) t = ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), ∑ k ∈ Finset.range (p.n + 1),
      t.x ^ i * t.y ^ j * t.z ^ k * p.at_ i j k := weigh_flat p.n _ (t.x ^ ·) (t.y ^ ·) (t.z ^ ·)
  have term : ∀ (i j k : ℕ) (x : ℤ),
      ((if i + j + k = 0 then 0 else if x < 0 then x else if even i j k then 0 else -x : ℤ) : ℝ) + (if i + j + k = 0 then (x : ℝ) else 0) ≤
        t.x ^ i * t.y ^ j * t.z ^ k * x ∧ t.x ^ i * t.y ^ j * t.z ^ k * x ≤
      ((if i + j + k = 0 then 0 else if x > 0 then x else if even i j k then 0 else -x : ℤ) : ℝ) + (if i + j + k = 0 then (x : ℝ) else 0) := by
    intro i j k x
    have m : |t.x ^ i * t.y ^ j * t.z ^ k| ≤ 1 := mul_le (mul_le (pow_le ht.1 i) (pow_le ht.2.1 j)) (pow_le ht.2.2 k)
    have e : even i j k = true → 0 ≤ t.x ^ i * t.y ^ j * t.z ^ k := fun e => by
      simp only [even, Bool.and_eq_true, beq_iff_eq, ← Nat.even_iff] at e
      exact mul_nonneg (mul_nonneg (e.1.1.pow_nonneg _) (e.1.2.pow_nonneg _)) (e.2.pow_nonneg _)
    by_cases o : i + j + k = 0
    · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
      simp
    · generalize t.x ^ i * t.y ^ j * t.z ^ k = w at m e
      obtain ⟨m1, m2⟩ := abs_le.1 m
      simp only [o, ite_false, add_zero]
      constructor
      · split_ifs with a b
        · have : (x : ℝ) < 0 := by exact_mod_cast a
          nlinarith
        · have : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.1 a
          have := e b; push_cast; positivity
        · have : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.1 a
          push_cast; nlinarith
      · split_ifs with a b
        · have : (0 : ℝ) < x := by exact_mod_cast a
          nlinarith
        · have : (x : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 a
          have := e b; push_cast; nlinarith
        · have : (x : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 a
          push_cast; nlinarith
  have lo := sum_le_sum fun i (_ : i ∈ Finset.range (p.n + 1)) => sum_le_sum fun j (_ : j ∈ Finset.range (p.n + 1)) =>
    sum_le_sum fun k (_ : k ∈ Finset.range (p.n + 1)) => (term i j k (p.at_ i j k)).1
  have hi := sum_le_sum fun i (_ : i ∈ Finset.range (p.n + 1)) => sum_le_sum fun j (_ : j ∈ Finset.range (p.n + 1)) =>
    sum_le_sum fun k (_ : k ∈ Finset.range (p.n + 1)) => (term i j k (p.at_ i j k)).2
  simp only [sum_add_distrib] at lo hi
  rw [← first, ← v] at lo hi
  unfold range
  simp only [Cube.total_eq]
  push_cast at lo hi ⊢
  constructor <;> linarith [h.1, h.2]

/-! ### A part of the cell -/

/-- The weight of the power `e` in a polynomial of which the places from `t` on are in the new coordinate `x` already, and those below it
in the old one, `w`. -/
def mixed (w x : ℝ) (t e : ℕ) : ℝ := if e < t then w ^ e else w ^ t * x ^ (e - t)

theorem mixed_zero (w x : ℝ) : mixed w x 0 = (x ^ ·) := by funext e; simp [mixed]

theorem mixed_le {w x : ℝ} (hw : |w| ≤ 1) (hx : |x| ≤ 1) (t e : ℕ) : |mixed w x t e| ≤ 1 := by
  unfold mixed
  split_ifs
  · exact pow_le hw _
  · exact mul_le (pow_le hw _) (pow_le hx _)

/-- One step of Horner's rule along one axis. -/
theorem mixed_step {m r x : ℝ} {n t : ℕ} (ht : t < n) (c : ℕ → ℝ) :
    ∑ e ∈ Finset.range (n + 1), mixed (m + r * x) x t e * (if e < t then c e else (if e = t then c e else r * c e) + m * if e = n then 0 else c (e + 1)) =
      ∑ e ∈ Finset.range (n + 1), mixed (m + r * x) x (t + 1) e * c e := by
  set w := m + r * x with hw
  have a : ∀ e ∈ Finset.range (n + 1), mixed w x t e * (if e < t then c e else (if e = t then c e else r * c e) + m * if e = n then 0 else c (e + 1)) =
      mixed w x t e * (if e ≤ t then c e else r * c e) + mixed w x t e * (if e < t then 0 else m * if e = n then 0 else c (e + 1)) := fun e _ => by
    rcases lt_trichotomy e t with h | h | h
    · simp [h, h.le]
    · simp [h, mul_add]
    · simp [h.not_gt, h.ne', h.not_ge, mul_add]
  rw [sum_congr rfl a, sum_add_distrib, sum_range_succ (fun e => mixed w x t e * (if e < t then 0 else m * if e = n then 0 else c (e + 1)))]
  have b : ∑ e ∈ Finset.range n, mixed w x t e * (if e < t then 0 else m * if e = n then 0 else c (e + 1)) =
      ∑ e ∈ Finset.range (n + 1), if t < e then mixed w x t (e - 1) * (m * c e) else 0 := by
    rw [sum_range_succ']
    simp only [Nat.not_lt_zero, ite_false, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun e h => ?_
    have := (mem_range.1 h).ne
    by_cases l : e < t
    · rw [ite_eq_left l, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right l, ite_eq_right this, ite_eq_left (by omega)]
  rw [b]
  simp only [ht.not_gt, ite_false, ite_true, mul_zero, add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy e t with h | h | h
  · simp [mixed, h, h.le, h.not_gt, show e < t + 1 by omega]
  · subst h; simp [mixed]
  · obtain ⟨d, rfl⟩ : ∃ d, e = t + 1 + d := ⟨e - (t + 1), by omega⟩
    have e1 : t + 1 + d - t = d + 1 := by omega
    have e2 : t + 1 + d - 1 - t = d := by omega
    have e3 : t + 1 + d - (t + 1) = d := by omega
    simp only [mixed, h, h.not_ge, show ¬ t + 1 + d < t by omega, show ¬ t + 1 + d - 1 < t by omega, show ¬ t + 1 + d < t + 1 by omega, ite_true, ite_false, e1, e2, e3]
    rw [hw]; ring

/-- The point of the cell that the point `t` of its part along the axis `a` is. -/
noncomputable def into (a : ℕ) (m r : ℤ) (t : V3 ℝ) : V3 ℝ :=
  if a = 0 then ⟨real m + real r * t.x, t.y, t.z⟩ else if a = 1 then ⟨t.x, real m + real r * t.y, t.z⟩ else ⟨t.x, t.y, real m + real r * t.z⟩

theorem into_le {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {x : ℝ} (hx : |x| ≤ 1) : |real m + real r * x| ≤ 1 := by
  have h : |(m : ℝ)| + r ≤ (one : ℤ) := by exact_mod_cast h
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have e : real m + real r * x = (m + r * x) / (one : ℤ) := by simp only [real]; ring
  rw [e, abs_div, abs_of_pos one_pos, div_le_one one_pos]
  calc |(m : ℝ) + r * x| ≤ |(m : ℝ)| + |r * x| := abs_add_le _ _
    _ ≤ |(m : ℝ)| + r := by rw [abs_mul, abs_of_nonneg r0]; nlinarith
    _ ≤ _ := h

theorem into_within {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {t : V3 ℝ} (ht : Linear.Within t) : Linear.Within (into a m r t) := by
  unfold into; split_ifs
  exacts [⟨into_le r0 h ht.1, ht.2.1, ht.2.2⟩, ⟨ht.1, into_le r0 h ht.2.1, ht.2.2⟩, ⟨ht.1, ht.2.1, into_le r0 h ht.2.2⟩]

/-- The value with the places from `t` on along the axis `a` in the new coordinate. -/
noncomputable def part (n a : ℕ) (m r : ℤ) (u : V3 ℝ) (t : ℕ) (c : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  if a = 0 then weigh n c (mixed (real m + real r * u.x) u.x t) (u.y ^ ·) (u.z ^ ·)
  else if a = 1 then weigh n c (u.x ^ ·) (mixed (real m + real r * u.y) u.y t) (u.z ^ ·)
  else weigh n c (u.x ^ ·) (u.y ^ ·) (mixed (real m + real r * u.z) u.z t)

theorem scaledBy_eq (m x : ℤ) : scaledBy m x = scaled (m * x) := by
  unfold scaledBy; split_ifs with h
  · subst h; simp [scaled]
  · rfl

theorem near_shifted {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {u : V3 ℝ} (hu : Linear.Within u) {p : Cube ℤ} {t : ℕ} (ht : t < p.n) :
    |part p.n a m r u t (coeff (shifted a m r t p)) - part p.n a m r u (t + 1) (coeff p)| ≤ 2 * ((p.n + 1) * (p.n + 1) * (p.n + 1) : ℕ) := by
  let e : ℕ → ℕ → ℕ → ℕ := fun i j k => if a = 0 then i else if a = 1 then j else k
  let up : ℕ → ℕ → ℕ → ℝ := fun i j k =>
    if e i j k = p.n then 0 else if a = 0 then coeff p (i + 1) j k else if a = 1 then coeff p i (j + 1) k else coeff p i j (k + 1)
  -- The step without rounding.
  let d : ℕ → ℕ → ℕ → ℝ := fun i j k =>
    if e i j k < t then coeff p i j k else (if e i j k = t then coeff p i j k else real r * coeff p i j k) + real m * up i j k
  have close : ∀ i ≤ p.n, ∀ j ≤ p.n, ∀ k ≤ p.n, |coeff (shifted a m r t p) i j k - d i j k| ≤ 2 := fun i hi j hj k hk => by
    have s : coeff (shifted a m r t p) i j k = ((if e i j k < t then p.at_ i j k else
        (if e i j k = t then p.at_ i j k else scaled (r * p.at_ i j k)) + scaled (m * (if e i j k = p.n then 0 else if a = 0 then p.at_ (i + 1) j k
          else if a = 1 then p.at_ i (j + 1) k else p.at_ i j (k + 1))) : ℤ) : ℝ) := by
      simp only [coeff, shifted, scaledBy_eq]; rw [Cube.build_at _ hi hj hk]
    have q : up i j k = ((if e i j k = p.n then 0 else if a = 0 then p.at_ (i + 1) j k else if a = 1 then p.at_ i (j + 1) k else p.at_ i j (k + 1) : ℤ) : ℝ) := by
      simp only [up, coeff]; split_ifs <;> simp
    rw [s]
    simp only [d]
    rw [q]
    generalize (if e i j k = p.n then 0 else if a = 0 then p.at_ (i + 1) j k else if a = 1 then p.at_ i (j + 1) k else p.at_ i j (k + 1) : ℤ) = y
    have h1 := scaled_spec r (p.at_ i j k); have h2 := scaled_spec m y
    simp only [coeff]
    split_ifs
    · simp
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
  have exact_ : part p.n a m r u t d = part p.n a m r u (t + 1) (coeff p) := by
    unfold part
    split_ifs with a0 a1
    · have l : ∀ i, (∑ j ∈ Finset.range (p.n + 1), u.y ^ j * ∑ k ∈ Finset.range (p.n + 1), u.z ^ k * d i j k) =
          (fun f : ℕ → ℝ => if i < t then f i else (if i = t then f i else real r * f i) + real m * if i = p.n then 0 else f (i + 1))
            (fun i => ∑ j ∈ Finset.range (p.n + 1), u.y ^ j * ∑ k ∈ Finset.range (p.n + 1), u.z ^ k * coeff p i j k) := fun i => by
        simp only [d, up, e, a0, ite_true]
        split_ifs <;> simp only [mul_add, sum_add_distrib, mul_zero, add_zero, mul_sum] <;>
          first | (congr 1 <;> exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring) | (exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring)
      unfold weigh
      simp only [l]
      exact mixed_step ht _
    · unfold weigh
      refine sum_congr rfl fun i _ => congrArg _ ?_
      have l : ∀ j, (∑ k ∈ Finset.range (p.n + 1), u.z ^ k * d i j k) =
          (fun f : ℕ → ℝ => if j < t then f j else (if j = t then f j else real r * f j) + real m * if j = p.n then 0 else f (j + 1))
            (fun j => ∑ k ∈ Finset.range (p.n + 1), u.z ^ k * coeff p i j k) := fun j => by
        simp only [d, up, e, a1, ite_true, ite_false, one_ne_zero]
        split_ifs <;> simp only [mul_add, sum_add_distrib, mul_zero, add_zero, mul_sum] <;>
          first | (congr 1 <;> exact sum_congr rfl fun j _ => by ring) | (exact sum_congr rfl fun j _ => by ring)
      simp only [l]
      exact mixed_step ht _
    · unfold weigh
      refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j _ => congrArg _ ?_)
      simp only [d, up, e, a0, a1, ite_false]
      exact mixed_step ht (coeff p i j)
  rw [← exact_]
  have w0 := fun {x : ℝ} (hx : |x| ≤ 1) => mixed_le (into_le r0 h hx) hx t
  have total : ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), ∑ k ∈ Finset.range (p.n + 1), (2 : ℝ) = 2 * ((p.n + 1) * (p.n + 1) * (p.n + 1) : ℕ) := by
    simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [← total]
  unfold part
  split_ifs
  · exact weigh_near (w0 hu.1) (pow_le hu.2.1) (pow_le hu.2.2) close
  · exact weigh_near (pow_le hu.1) (w0 hu.2.1) (pow_le hu.2.2) close
  · exact weigh_near (pow_le hu.1) (pow_le hu.2.1) (w0 hu.2.2) close

theorem near_go {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {u : V3 ℝ} (hu : Linear.Within u) : ∀ (t : ℕ) (p : Cube ℤ), t ≤ p.n →
    (moved.go a m r t p).n = p.n ∧ |part p.n a m r u 0 (coeff (moved.go a m r t p)) - part p.n a m r u t (coeff p)| ≤
      t * (2 * ((p.n + 1) * (p.n + 1) * (p.n + 1) : ℕ))
  | 0, p, _ => by simp [moved.go]
  | t + 1, p, ht => by
    have i := near_go (a := a) r0 h hu t (shifted a m r t p) (Nat.le_of_succ_le ht)
    have s := near_shifted (a := a) r0 h hu ht
    refine ⟨i.1, ?_⟩
    have i := i.2
    simp only [show (shifted a m r t p).n = p.n from rfl] at i
    have := abs_sub_le (part p.n a m r u 0 (coeff (moved.go a m r (t + 1) p))) (part p.n a m r u t (coeff (shifted a m r t p))) (part p.n a m r u (t + 1) (coeff p))
    refine this.trans ((add_le_add i s).trans (le_of_eq ?_))
    push_cast; ring

/-- A polynomial moved to a part of the cell is near what it was near, at the same point. -/
theorem near_moved {p : Poly} {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {u : V3 ℝ} (hu : Linear.Within u) {x : ℝ}
    (k : p.Near (into a m r u) x) : (p.moved a m r).Near u x := by
  have g := near_go (a := a) r0 h hu p.n p.toCube le_rfl
  have first : part p.n a m r u 0 (coeff (moved.go a m r p.n p.toCube)) = Cube.val p.n (coeff (moved.go a m r p.n p.toCube)) u := by
    unfold part; simp only [mixed_zero]; split_ifs <;> rfl
  have last : part p.n a m r u p.n (coeff p.toCube) = Cube.val p.n (coeff p.toCube) (into a m r u) := by
    have e : ∀ w x : ℝ, ∀ i ∈ Finset.range (p.n + 1), mixed w x p.n i = w ^ i := fun w x i hi => by
      unfold mixed; split_ifs with l
      · rfl
      · rw [show i = p.n by have := mem_range.1 hi; omega]; simp
    unfold part into
    split_ifs <;> simp only [weigh, Cube.val]
    · exact sum_congr rfl fun i hi => by rw [e _ _ i hi]
    · exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j hj => by rw [e _ _ j hj])
    · exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun k hk => by rw [e _ _ k hk]))
  unfold Near at k ⊢
  have n : (p.moved a m r).n = p.n := g.1
  rw [n]
  have g := g.2
  rw [first, last] at g
  have := abs_sub_le (Cube.val p.n (coeff (p.moved a m r).toCube) u) (Cube.val p.n (coeff p.toCube) (into a m r u)) x
  refine this.trans ((add_le_add g k).trans (le_of_eq ?_))
  simp only [moved]; push_cast; ring

end Poly
end Tight
end LeanKernel
