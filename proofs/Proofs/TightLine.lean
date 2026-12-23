import Proofs.TightTwo

/-!
# Polynomials in one variable with whole numbers as coefficients

This file proves two steps of the kernel's integrals over a square that are about functions of one variable: the bounds of the
integral of a polynomial between two places, and on which side of a level a polynomial is.

## Main statements

* `LeanKernel.Tight.Line.between_spec`: the integral between two places.
* `LeanKernel.Tight.Line.atLeast_spec`: where a polynomial is above a level, but for an error.

## Tags

polynomial, integral, synthetic division, Horner's rule, interval arithmetic
-/

namespace LeanKernel
namespace Tight
namespace Line

open Finset MeasureTheory

/-- The value of a polynomial in one variable. -/
noncomputable def line (n : ℕ) (p : Two) (u : ℝ) : ℝ := ∑ i ∈ Finset.range n, (p.at_ 1 i 0 : ℝ) * u ^ i

theorem poly_line (n : ℕ) (c : ℕ → ℕ → ℝ) (u v : ℝ) : Two.poly n 1 c u v = ∑ i ∈ Finset.range n, c i 0 * u ^ i := by
  rw [Two.poly]
  refine sum_nbij' (fun k => k.1) (fun i => (i, 0)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have := Two.mem_places.1 hk; simp only [Finset.mem_range]; omega
  · intro i hi; have := Finset.mem_range.1 hi; exact Two.mem_places.2 ⟨by simpa using this, by simp⟩
  · rintro ⟨i, j⟩ hk; have := Two.mem_places.1 hk; simp only [Prod.mk.injEq, true_and]; omega
  · intro i _; rfl
  · rintro ⟨i, j⟩ hk
    obtain rfl : j = 0 := by have := Two.mem_places.1 hk; dsimp only at this; omega
    simp

theorem val_line (n : ℕ) (p : Two) (u v : ℝ) : Two.val n 1 p u v = line n p u := poly_line n _ u v

theorem line_continuous (n : ℕ) (p : Two) : Continuous (line n p) := by unfold line; fun_prop

/-! ### Integrals -/

/-- Horner's rule with rounding, on coefficients that are off by at most one. -/
theorem value_spec {x : ℤ} (hx : |(x : ℝ) / (unit : ℤ)| ≤ 1) {c : ℕ → ℤ} {d : ℕ → ℝ} (h : ∀ i, |(c i : ℝ) - d i| ≤ 1) :
    ∀ (m : ℕ) {y : ℤ} {z e : ℝ}, |(y : ℝ) - z| ≤ e →
      |(value x c m y : ℝ) - (z * ((x : ℝ) / (unit : ℤ)) ^ m + ∑ i ∈ Finset.range m, d i * ((x : ℝ) / (unit : ℤ)) ^ i)| ≤ e + 2 * m
  | 0, y, z, e, k => by simpa [value] using k
  | m + 1, y, z, e, k => by
    have s := shrunk_spec (y * x)
    have e1 : ((y * x : ℤ) : ℝ) / (unit : ℤ) = y * ((x : ℝ) / (unit : ℤ)) := by push_cast; ring
    rw [e1] at s
    have ih := fun {y z e} => value_spec hx h m (y := y) (z := z) (e := e)
    generalize (x : ℝ) / (unit : ℤ) = X at *
    have k' : |(y : ℝ) * X - z * X| ≤ e := by
      rw [← sub_mul, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans k
    have a := abs_le.1 k'; have b := abs_le.1 (h m)
    have := ih (y := shrunk (y * x) + c m) (z := z * X + d m) (e := e + 2) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    rw [value, sum_range_succ]
    have g : (z * X + d m) * X ^ m + ∑ i ∈ Finset.range m, d i * X ^ i = z * X ^ (m + 1) + (∑ i ∈ Finset.range m, d i * X ^ i + d m * X ^ m) := by ring
    rw [g] at this
    push_cast; linarith

/-- The antiderivative of a polynomial that is zero at zero. -/
noncomputable def primitive (n : ℕ) (p : Two) (u : ℝ) : ℝ := ∑ i ∈ Finset.range n, (p.at_ 1 i 0 : ℝ) / (i + 1) * u ^ (i + 1)

theorem integral_line (n : ℕ) (p : Two) (s t : ℝ) : ∫ u in s..t, line n p u = primitive n p t - primitive n p s := by
  unfold line primitive
  rw [intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous fun u : ℝ => (p.at_ 1 i 0 : ℝ) * u ^ i).intervalIntegrable _ _, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem floor_div (x : ℤ) (i : ℕ) : |((x / ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (x : ℝ) / (i + 1)| ≤ 1 := by
  have p : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) := by positivity
  have q : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have a := Int.mul_ediv_self_le (x := x) p.ne'
  have b := Int.lt_mul_ediv_self_add (x := x) p
  have a : ((i : ℝ) + 1) * ((x / ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ x := by exact_mod_cast a
  have b : (x : ℝ) < ((i : ℝ) + 1) * ((x / ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) + ((i : ℝ) + 1) := by exact_mod_cast b
  generalize ((x / ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) = z at *
  rw [abs_le]; constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ q]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ q]; linarith

/-- The integral of a function that is near a polynomial lies between the bounds. -/
theorem between_spec {n : ℕ} {p : Two} {s t : ℤ} {f : ℝ → ℝ} (hs : -unit ≤ s) (st : s ≤ t) (ht : t ≤ unit)
    (hf : IntervalIntegrable f volume ((s : ℝ) / (unit : ℤ)) ((t : ℝ) / (unit : ℤ)))
    (near : ∀ u ∈ Set.Ioo ((s : ℝ) / (unit : ℤ)) ((t : ℝ) / (unit : ℤ)), |line n p u - f u| ≤ p.off) (off : 0 ≤ p.off) :
    ((between n p s t).1 : ℝ) ≤ ∫ u in ((s : ℝ) / (unit : ℤ))..((t : ℝ) / (unit : ℤ)), f u ∧
      ∫ u in ((s : ℝ) / (unit : ℤ))..((t : ℝ) / (unit : ℤ)), f u ≤ (between n p s t).2 := by
  have U := unit_pos
  have off : (0 : ℝ) ≤ p.off := by exact_mod_cast off
  have in_ : ∀ {x : ℤ}, -unit ≤ x → x ≤ unit → |(x : ℝ) / (unit : ℤ)| ≤ 1 := fun {x} a b => by
    have a : (-(unit : ℤ) : ℝ) ≤ x := by exact_mod_cast a
    rw [abs_le, le_div_iff₀ U, div_le_iff₀ U]
    exact ⟨by linarith, by rw [one_mul]; exact_mod_cast b⟩
  have at_ : ∀ {x : ℤ}, |(x : ℝ) / (unit : ℤ)| ≤ 1 →
      |(shrunk (value x (fun i => p.at_ 1 i 0 / ((i + 1 : ℕ) : ℤ)) n 0 * x) : ℝ) - primitive n p ((x : ℝ) / (unit : ℤ))| ≤ 2 * n + 1 := fun {x} hx => by
    have v := value_spec hx (c := fun i => p.at_ 1 i 0 / ((i + 1 : ℕ) : ℤ)) (d := fun i => (p.at_ 1 i 0 : ℝ) / (i + 1)) (fun i => floor_div _ i) n (y := 0) (z := 0)
      (e := 0) (by simp)
    generalize value x _ n 0 = y at *
    have s := shrunk_spec (y * x)
    have e1 : ((y * x : ℤ) : ℝ) / (unit : ℤ) = y * ((x : ℝ) / (unit : ℤ)) := by push_cast; ring
    rw [e1] at s
    generalize (x : ℝ) / (unit : ℤ) = X at *
    have e2 : primitive n p X = (∑ i ∈ Finset.range n, (p.at_ 1 i 0 : ℝ) / (i + 1) * X ^ i) * X := by
      rw [primitive, sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [zero_mul, zero_add, zero_add] at v
    have w : |(y : ℝ) * X - primitive n p X| ≤ 2 * n := by
      rw [e2, ← sub_mul, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans v
    have w := abs_le.1 w
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have s1 := in_ hs (st.trans ht); have t1 := in_ (hs.trans st) ht
  have a := abs_le.1 (at_ s1); have b := abs_le.1 (at_ t1)
  have le : (s : ℝ) / (unit : ℤ) ≤ (t : ℝ) / (unit : ℤ) := div_le_div_of_nonneg_right (by exact_mod_cast st) U.le
  have c : |(∫ u in ((s : ℝ) / (unit : ℤ))..((t : ℝ) / (unit : ℤ)), line n p u) - ∫ u in ((s : ℝ) / (unit : ℤ))..((t : ℝ) / (unit : ℤ)), f u| ≤ 2 * p.off := by
    rw [← intervalIntegral.integral_sub ((line_continuous n p).intervalIntegrable _ _) hf]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := fun u => line n p u - f u) (C := p.off) (a := (s : ℝ) / (unit : ℤ)) (b := (t : ℝ) / (unit : ℤ)) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 le)] at this
      have l : (t : ℝ) / (unit : ℤ) - (s : ℝ) / (unit : ℤ) ≤ 2 := by linarith [(abs_le.1 s1).1, (abs_le.1 t1).2]
      nlinarith
    · have ne : ∀ᵐ u : ℝ, u ≠ (t : ℝ) / (unit : ℤ) := by simp [ae_iff, measure_singleton]
      filter_upwards [ne] with u hu m
      rw [Set.uIoc_of_le le] at m
      exact near u ⟨m.1, lt_of_le_of_ne m.2 hu⟩
  rw [integral_line] at c
  have c := abs_le.1 c
  unfold between
  dsimp only
  generalize shrunk (value t _ n 0 * t) = T at b ⊢
  generalize shrunk (value s _ n 0 * s) = S at a ⊢
  push_cast
  constructor <;> linarith

/-! ### The side of a level -/

/-- The value of a polynomial with the coefficients of a list. -/
def sum (u : ℝ) : List ℤ → ℝ
  | [] => 0
  | x :: l => x + u * sum u l

theorem sum_eq (u : ℝ) : ∀ l : List ℤ, sum u l = ∑ i ∈ Finset.range l.length, (l[i]! : ℝ) * u ^ i
  | [] => by simp [sum]
  | x :: l => by
    rw [sum, sum_eq u l, List.length_cons, sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [List.getElem!_cons_succ]; ring
    · simp

theorem divided_length (x : ℤ) (c : ℕ → ℤ) : ∀ (m : ℕ) (y : ℤ) (l : List ℤ), (divided x c m y l).2.length = m + l.length
  | 0, y, l => by simp [divided]
  | m + 1, y, l => by rw [divided, divided_length x c m]; simp; omega

theorem divided_spec {x : ℤ} {u : ℝ} (hu : |u| ≤ 1) (c : ℕ → ℤ) : ∀ (m : ℕ) (y : ℤ) (l : List ℤ),
    |(u - (x : ℝ) / (unit : ℤ)) * sum u (divided x c m y l).2 - ((u - (x : ℝ) / (unit : ℤ)) * (u ^ m * sum u l) + ∑ i ∈ Finset.range m, (c (i + 1) : ℝ) * u ^ (i + 1) +
      (x : ℝ) / (unit : ℤ) * y * u ^ m - (x : ℝ) / (unit : ℤ) * (divided x c m y l).1)| ≤ m
  | 0, y, l => by simp [divided]
  | m + 1, y, l => by
    have h := divided_spec (x := x) hu c m (shrunk (y * x) + c (m + 1)) ((shrunk (y * x) + c (m + 1)) :: l)
    rw [divided]
    generalize divided x c m _ _ = r at *
    have s := shrunk_spec (y * x)
    have e1 : ((y * x : ℤ) : ℝ) / (unit : ℤ) = (x : ℝ) / (unit : ℤ) * y := by push_cast; ring
    rw [e1] at s
    generalize shrunk (y * x) = z at *
    generalize (x : ℝ) / (unit : ℤ) = X at *
    have w : |(z - X * y) * u ^ (m + 1)| ≤ 1 := mul_le (abs_le.2 ⟨by linarith, by linarith⟩) (Poly.pow_le hu _)
    have w := abs_le.1 w; have h := abs_le.1 h
    rw [sum] at h
    rw [sum_range_succ]
    push_cast at h ⊢
    have g : (u - X) * (u ^ m * ((z : ℝ) + c (m + 1) + u * sum u l)) + ∑ i ∈ Finset.range m, (c (i + 1) : ℝ) * u ^ (i + 1) + X * ((z : ℝ) + c (m + 1)) * u ^ m - X * r.1 =
        ((u - X) * (u ^ (m + 1) * sum u l) + (∑ i ∈ Finset.range m, (c (i + 1) : ℝ) * u ^ (i + 1) + (c (m + 1) : ℝ) * u ^ (m + 1)) + X * y * u ^ (m + 1) - X * r.1) +
          (z - X * y) * u ^ (m + 1) := by ring
    rw [g] at h
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem atLeast_spec {n : ℕ} (hn : 0 < n) {p : Two} (off : 0 ≤ p.off) {level : ℤ} {guess : Option ℤ} {x y e : ℤ}
    (h : atLeast n p level guess = some ((x, y), e)) :
    (-unit ≤ x ∧ x ≤ unit ∧ -unit ≤ y ∧ y ≤ unit) ∧ (x = -unit ∨ y = unit) ∧ 0 ≤ e ∧ ∀ u : ℝ, |u| ≤ 1 →
      ((x : ℝ) / (unit : ℤ) < u → u < (y : ℝ) / (unit : ℤ) → level - e ≤ line n p u) ∧ (u < (x : ℝ) / (unit : ℤ) ∨ (y : ℝ) / (unit : ℤ) < u → line n p u ≤ level + e) := by
  have U := unit_pos
  have U' := unit_pos'
  have u1 : ((unit : ℤ) : ℝ) / (unit : ℤ) = 1 := div_self U.ne'
  have u2 : ((-unit : ℤ) : ℝ) / (unit : ℤ) = -1 := by push_cast; rw [neg_div, u1]
  have rg := fun (u : ℝ) (hu : |u| ≤ 1) => Two.range_spec (n := n) (w := 1) hn zero_lt_one (p := p) (v := 0) hu (by simp) (Two.near_val off u 0)
  simp only [val_line] at rg
  unfold atLeast at h
  split at h
  rename_i lo hi er
  rw [er] at rg
  split_ifs at h with c1 c2
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (-unit = x ∧ unit = y) ∧ 0 = e := by simpa using h
    refine ⟨⟨le_rfl, by omega, by omega, le_rfl⟩, .inl rfl, le_rfl, fun u hu => ⟨fun _ _ => ?_, fun k => ?_⟩⟩
    · have : (level : ℝ) ≤ lo := by exact_mod_cast c1
      push_cast; linarith [(rg u hu).1]
    · rw [u1, u2] at k; have := abs_le.1 hu
      rcases k with k | k <;> linarith
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (unit = x ∧ unit = y) ∧ 0 = e := by simpa using h
    refine ⟨⟨by omega, le_rfl, by omega, le_rfl⟩, .inr rfl, le_rfl, fun u hu => ⟨fun a b => by linarith, fun _ => ?_⟩⟩
    have : (hi : ℝ) ≤ level := by exact_mod_cast c2
    push_cast; linarith [(rg u hu).2]
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, -, h⟩ := h
    generalize hz : max (-unit) (min unit g) = z at h
    have z1 : -unit ≤ z := by omega
    have z2 : z ≤ unit := by omega
    have dl := divided_length z (p.at_ 1 · 0) (n - 1) 0 [0]
    have ds := fun (u : ℝ) (hu : |u| ≤ 1) => divided_spec (x := z) hu (p.at_ 1 · 0) (n - 1) 0 [0]
    generalize divided z (p.at_ 1 · 0) (n - 1) 0 [0] = r at h dl ds
    obtain ⟨y', l⟩ := r
    dsimp only at h dl ds
    have dl : l.length = n := by rw [dl]; simp; omega
    have gr := fun (u : ℝ) (hu : |u| ≤ 1) => Two.range_spec (n := n) (w := 1) hn zero_lt_one (p := ⟨l.toArray, 0⟩) (v := 0) hu (by simp) (Two.near_val le_rfl u 0)
    have gl : ∀ u, line n ⟨l.toArray, 0⟩ u = sum u l := fun u => by
      rw [sum_eq, dl, line]; refine sum_congr rfl fun i _ => ?_
      simp [Two.at_]
    simp only [val_line, gl] at gr
    generalize Two.range n 1 ⟨l.toArray, 0⟩ = ab at h gr
    obtain ⟨a, b⟩ := ab
    dsimp only at h gr
    have sh := shrunk_spec (y' * z)
    have e1 : ((y' * z : ℤ) : ℝ) / (unit : ℤ) = (z : ℝ) / (unit : ℤ) * y' := by push_cast; ring
    rw [e1] at sh
    -- The polynomial less the level is the product and a small remainder.
    have key : ∀ u : ℝ, |u| ≤ 1 → |line n p u - level - (u - (z : ℝ) / (unit : ℤ)) * sum u l| ≤
        ((size (p.at_ 1 0 0 - level + shrunk (y' * z)) + p.off + n : ℤ) : ℝ) := fun u hu => by
      have d := abs_le.1 (ds u hu)
      have e2 : line n p u = p.at_ 1 0 0 + ∑ i ∈ Finset.range (n - 1), (p.at_ 1 (i + 1) 0 : ℝ) * u ^ (i + 1) := by
        rw [line, show n = n - 1 + 1 by omega, sum_range_succ', add_comm]; simp
      have s := cast_size (p.at_ 1 0 0 - level + shrunk (y' * z))
      have s2 := abs_le.1 (le_refl |((p.at_ 1 0 0 - level + shrunk (y' * z) : ℤ) : ℝ)|)
      have o : (0 : ℝ) ≤ p.off := by exact_mod_cast off
      have c : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      rw [c] at d
      push_cast at s s2 ⊢
      rw [s, e2]
      simp only [sum, Int.cast_zero, mul_zero, add_zero, zero_mul, zero_add] at d
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have e0 : 0 ≤ size (p.at_ 1 0 0 - level + shrunk (y' * z)) + p.off + n := by
      have : 0 ≤ size (p.at_ 1 0 0 - level + shrunk (y' * z)) := by rw [Two.size_eq]; exact abs_nonneg _
      omega
    split_ifs at h with c3 c4
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using h
      refine ⟨⟨z1, z2, by omega, le_rfl⟩, .inr rfl, e0, fun u hu => ⟨fun k _ => ?_, fun k => ?_⟩⟩
      · have := mul_nonneg (sub_nonneg.2 k.le) ((show (0 : ℝ) ≤ a by exact_mod_cast c3).trans (gr u hu).1)
        linarith [(abs_le.1 (key u hu)).1]
      · have k : u < (z : ℝ) / (unit : ℤ) := k.resolve_right fun k => by rw [u1] at k; linarith [(abs_le.1 hu).2]
        have := mul_nonneg (sub_nonneg.2 k.le) ((show (0 : ℝ) ≤ a by exact_mod_cast c3).trans (gr u hu).1)
        linarith [(abs_le.1 (key u hu)).2]
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using h
      have neg : ∀ u : ℝ, |u| ≤ 1 → sum u l ≤ 0 := fun u hu => (gr u hu).2.trans (by exact_mod_cast c4)
      refine ⟨⟨le_rfl, by omega, z1, z2⟩, .inl rfl, e0, fun u hu => ⟨fun _ k => ?_, fun k => ?_⟩⟩
      · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 k.le) (neg u hu)
        linarith [(abs_le.1 (key u hu)).1]
      · have k : (z : ℝ) / (unit : ℤ) < u := k.resolve_left fun k => by rw [u2] at k; linarith [(abs_le.1 hu).1]
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 k.le) (neg u hu)
        linarith [(abs_le.1 (key u hu)).2]

end Line
end Tight
end LeanKernel
