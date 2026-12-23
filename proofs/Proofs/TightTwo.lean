import LeanKernel.TightGraph
import Proofs.TightNear

/-!
# Polynomials in two variables with whole numbers as coefficients

The kernel follows the graph of a surface by polynomials in two variables, or in one, with whole numbers as coefficients and an error.
This file proves that the error is kept right in sums and products, although the products are computed in machine integers.

## Main definitions

* `LeanKernel.Tight.Two.val`: the value of such a polynomial.
* `LeanKernel.Tight.Two.Near`: this value is within its error of a number.

## Main statements

* `LeanKernel.Tight.Two.near_mul`: products.
* `LeanKernel.Tight.Two.near_horner`: polynomials with such coefficients.
* `LeanKernel.Tight.Two.range_spec`: the range over the square.

## Tags

polynomial, interval arithmetic, rounding error, machine integer, Cauchy product
-/

namespace LeanKernel
namespace Tight

open Finset

theorem unit_pos : (0 : ℝ) < (unit : ℤ) := by unfold unit; positivity

theorem cast_size (x : ℤ) : (size x : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs, abs_eq_max_neg]; congr 1; unfold size; split_ifs <;> omega

theorem le_over {x y : ℤ} (h : 0 < y) : (x : ℝ) / y ≤ «over» x y := by
  have p : (0 : ℝ) < y := by exact_mod_cast h
  have : y * (-x / y) ≤ -x := Int.mul_ediv_self_le h.ne'
  have : (y : ℝ) * ((-x / y : ℤ) : ℝ) ≤ -x := by exact_mod_cast this
  rw [div_le_iff₀ p]; unfold «over»; push_cast; linarith

theorem unit_pos' : 0 < unit := by unfold unit; positivity

theorem over2_spec (x : ℤ) (k : ℕ) : (x : ℝ) / 2 ^ k ≤ over2 x k := by
  have h : ((2 ^ k : ℤ) * (-x / 2 ^ k) : ℤ) ≤ -x := Int.mul_ediv_self_le (by positivity)
  have h : (2 : ℝ) ^ k * ((-x / 2 ^ k : ℤ) : ℝ) ≤ -x := by exact_mod_cast h
  rw [over2, Int.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
  push_cast; linarith

theorem shrunk_spec (x : ℤ) : (shrunk x : ℝ) ≤ x / (unit : ℤ) ∧ (x : ℝ) / (unit : ℤ) - 1 ≤ shrunk x := by
  have e : shrunk x = x / unit := by simp [shrunk, unit, Int.shiftRight_eq_div_pow]
  have a : unit * (x / unit) ≤ x := Int.mul_ediv_self_le unit_pos'.ne'
  have b : x < unit * (x / unit) + unit := Int.lt_mul_ediv_self_add unit_pos'
  have a : ((unit : ℤ) : ℝ) * (x / unit : ℤ) ≤ x := by exact_mod_cast a
  have b : (x : ℝ) < (unit : ℤ) * (x / unit : ℤ) + (unit : ℤ) := by exact_mod_cast b
  rw [e]
  exact ⟨by rw [le_div_iff₀ unit_pos]; linarith, by rw [sub_le_iff_le_add, div_le_iff₀ unit_pos]; linarith⟩

namespace Two

/-! ### Values -/

/-- The places of the coefficients. -/
def places (n w : ℕ) : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range w).filter fun k => k.1 + k.2 < n

theorem mem_places {n w : ℕ} {k : ℕ × ℕ} : k ∈ places n w ↔ k.1 + k.2 < n ∧ k.2 < w := by
  simp only [places, mem_filter, mem_product, Finset.mem_range]; omega

theorem total_eq (n w : ℕ) (f : ℕ → ℕ → ℤ) : total n w f = ∑ k ∈ places n w, f k.1 k.2 := by
  rw [places, Finset.sum_filter, Finset.sum_product]; simp only [total, plus_eq, zero_add]

theorem build_at {n w i j : ℕ} (h : (i, j) ∈ places n w) (f : ℕ → ℕ → ℤ) (off : ℤ) : (⟨build n w f, off⟩ : Two).at_ w i j = f i j := by
  obtain ⟨h, hj⟩ := mem_places.1 h
  dsimp only at h hj
  have w0 : 0 < w := by omega
  have l : i * w + j < n * w := by nlinarith [show i + 1 ≤ n by omega]
  simp only [at_, build]
  rw [getElem!_pos _ _ (by simpa using l), Array.getElem_ofFn]
  simp only [show (i * w + j) / w = i by rw [mul_comm, Nat.mul_add_div w0, Nat.div_eq_of_lt hj, add_zero],
    show (i * w + j) % w = j by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj], h, ite_true]

/-- The value of the polynomial with the coefficients `c`. -/
noncomputable def poly (n w : ℕ) (c : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ := ∑ k ∈ places n w, c k.1 k.2 * (u ^ k.1 * v ^ k.2)

/-- The value of a polynomial. -/
noncomputable def val (n w : ℕ) (p : Two) (u v : ℝ) : ℝ := poly n w (fun i j => p.at_ w i j) u v

theorem poly_congr {n w : ℕ} {c d : ℕ → ℕ → ℝ} (h : ∀ i j, (i, j) ∈ places n w → c i j = d i j) (u v : ℝ) : poly n w c u v = poly n w d u v :=
  sum_congr rfl fun k m => by rw [h k.1 k.2 m]

theorem val_build (n w : ℕ) (f : ℕ → ℕ → ℤ) (off : ℤ) (u v : ℝ) : val n w ⟨build n w f, off⟩ u v = poly n w (fun i j => f i j) u v :=
  poly_congr (fun i j m => by rw [build_at m]) u v

/-- The value of `p` at the point is within its error of `r`. -/
def Near (n w : ℕ) (p : Two) (u v r : ℝ) : Prop := |val n w p u v - r| ≤ p.off

theorem Near.nonneg {n w : ℕ} {p : Two} {u v r : ℝ} (h : Near n w p u v r) : (0 : ℝ) ≤ p.off := (abs_nonneg _).trans h

theorem near_val {n w : ℕ} {p : Two} (h : 0 ≤ p.off) (u v : ℝ) : Near n w p u v (val n w p u v) := by
  unfold Near; rw [sub_self, abs_zero]; exact_mod_cast h

theorem near_add {n w : ℕ} {p q : Two} {u v r s : ℝ} (h : Near n w p u v r) (k : Near n w q u v s) : Near n w (add n w p q) u v (r + s) := by
  have e : val n w (add n w p q) u v = val n w p u v + val n w q u v := by
    rw [add, val_build, val, val, poly, poly, poly, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by push_cast; ring
  unfold Near at *
  rw [e, show (add n w p q).off = p.off + q.off from rfl, show ∀ a b : ℝ, a + b - (r + s) = a - r + (b - s) from fun a b => by ring]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem near_sub {n w : ℕ} {p q : Two} {u v r s : ℝ} (h : Near n w p u v r) (k : Near n w q u v s) : Near n w (sub n w p q) u v (r - s) := by
  have e : val n w (sub n w p q) u v = val n w p u v - val n w q u v := by
    rw [sub, val_build, val, val, poly, poly, poly, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by push_cast; ring
  unfold Near at *
  rw [e, show (sub n w p q).off = p.off + q.off from rfl, show ∀ a b : ℝ, a - b - (r - s) = a - r - (b - s) from fun a b => by ring]
  push_cast
  exact (abs_sub _ _).trans (add_le_add h k)

theorem val_const {n w : ℕ} (hn : 0 < n) (hw : 0 < w) (x : ℤ) (u v : ℝ) : val n w (const n w x) u v = x := by
  rw [const, val_build, poly, sum_eq_single_of_mem (0, 0) (mem_places.2 ⟨hn, hw⟩)]
  · simp
  · rintro ⟨i, j⟩ _ ne
    have : ¬ i + j = 0 := fun e => ne (by simp; omega)
    dsimp only; rw [ite_eq_right this]; simp

theorem near_const {n w : ℕ} (hn : 0 < n) (hw : 0 < w) (x : ℤ) (u v : ℝ) : Near n w (const n w x) u v x := by
  unfold Near; rw [val_const hn hw]; simp [const]

theorem power_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (i j : ℕ) : |u ^ i * v ^ j| ≤ 1 := mul_le (Poly.pow_le hu i) (Poly.pow_le hv j)

theorem poly_le {n w : ℕ} (c : ℕ → ℕ → ℝ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |poly n w c u v| ≤ ∑ k ∈ places n w, |c k.1 k.2| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (power_le hu hv _ _))

theorem cast_total (n w : ℕ) (f : ℕ → ℕ → ℤ) : (total n w f : ℝ) = ∑ k ∈ places n w, (f k.1 k.2 : ℝ) := by rw [total_eq]; push_cast; rfl

theorem val_le {n w : ℕ} (p : Two) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |val n w p u v| ≤ norm n w p - p.off := by
  refine (poly_le _ hu hv).trans (le_of_eq ?_)
  rw [norm]; push_cast; rw [cast_total, add_sub_cancel_left]
  exact sum_congr rfl fun k _ => (cast_size _).symm

theorem norm_spec {n w : ℕ} {p : Two} {u v r : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : Near n w p u v r) : |r| ≤ norm n w p := by
  have a := abs_le.1 (val_le (n := n) (w := w) p hu hv)
  have b := abs_le.1 h
  exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-! ### Range -/

theorem even_pow {i j : ℕ} (e : even i j = true) (u v : ℝ) : 0 ≤ u ^ i * v ^ j := by
  simp only [even, Bool.and_eq_true, beq_iff_eq, ← Nat.even_iff] at e
  exact mul_nonneg (e.1.pow_nonneg _) (e.2.pow_nonneg _)

theorem range_spec {n w : ℕ} (hn : 0 < n) (hw : 0 < w) {p : Two} {u v r : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : Near n w p u v r) :
    ((range n w p).1 : ℝ) ≤ r ∧ r ≤ (range n w p).2 := by
  have h := abs_le.1 h
  have first : (p.at_ w 0 0 : ℝ) = ∑ k ∈ places n w, if k.1 + k.2 = 0 then (p.at_ w k.1 k.2 : ℝ) else 0 := by
    rw [sum_eq_single_of_mem (0, 0) (mem_places.2 ⟨hn, hw⟩)]
    · simp
    · rintro ⟨i, j⟩ _ ne
      exact ite_eq_right fun e => ne (by simp at e ⊢; omega)
  have term : ∀ (i j : ℕ) (x : ℤ),
      ((if i + j = 0 then 0 else if x < 0 then x else if even i j then 0 else -x : ℤ) : ℝ) + (if i + j = 0 then (x : ℝ) else 0) ≤ x * (u ^ i * v ^ j) ∧
      x * (u ^ i * v ^ j) ≤ ((if i + j = 0 then 0 else if x > 0 then x else if even i j then 0 else -x : ℤ) : ℝ) + (if i + j = 0 then (x : ℝ) else 0) := by
    intro i j x
    have m := power_le hu hv i j
    have e := fun e => even_pow (i := i) (j := j) e u v
    by_cases o : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp
    · generalize u ^ i * v ^ j = w at m e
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
  have lo := sum_le_sum fun k (_ : k ∈ places n w) => (term k.1 k.2 (p.at_ w k.1 k.2)).1
  have hi := sum_le_sum fun k (_ : k ∈ places n w) => (term k.1 k.2 (p.at_ w k.1 k.2)).2
  rw [sum_add_distrib, ← first] at lo hi
  change _ ≤ val n w p u v at lo; change val n w p u v ≤ _ at hi
  unfold range
  dsimp only
  push_cast
  rw [cast_total, cast_total]
  constructor <;> linarith [h.1, h.2]

/-! ### Products of machine integers -/

theorem joined_spec {x y z : ℤ} (hx : |x| ≤ 2 ^ 61) (hy : |y| ≤ 2 ^ 61) (z0 : 0 ≤ z) (hz : z < 2 ^ 63) :
    joined (.ofInt x) (.ofInt y) (.ofInt z) = x + (y + z / 2 ^ half) / 2 ^ half := by
  have shift : ∀ {t : ℤ}, -2 ^ 63 ≤ t → t < 2 ^ 63 → Int64.ofInt t >>> half.toInt64 = Int64.ofInt (t / 2 ^ half) := by
    intro t a b
    have c : -2 ^ 63 ≤ t / 2 ^ half ∧ t / 2 ^ half < 2 ^ 63 := by unfold half; omega
    rw [← Int64.toInt_inj, Int64.toInt_ofInt_of_le c.1 c.2, ← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
      Int64.toInt_toBitVec, Int64.toInt_ofInt_of_le a b, Int.shiftRight_eq_div_pow]
    rfl
  have x1 := abs_le.1 hx; have y1 := abs_le.1 hy
  have z1 : 0 ≤ z / 2 ^ half ∧ z / 2 ^ half < 2 ^ 36 := by unfold half; omega
  have w : -2 ^ 63 ≤ y + z / 2 ^ half ∧ y + z / 2 ^ half < 2 ^ 63 := by omega
  unfold joined
  rw [shift (by omega) hz, ← Int64.ofInt_add, shift w.1 w.2, ← Int64.ofInt_add]
  generalize z / 2 ^ half = z' at *
  exact Int64.toInt_ofInt_of_le (by unfold half; omega) (by unfold half; omega)

/-- What is still to be added in `conv`. -/
def rest (f : ℕ → ℕ → ℤ) (j r s : ℕ) : ℤ := (∑ a ∈ Finset.range r, ∑ b ∈ Finset.range (j + 1), f a b) + ∑ b ∈ Finset.range s, f r b

theorem conv_eq (a a' b b' : Array ℤ) (w i j : ℕ) : ∀ (r s : ℕ) (x y z : ℤ),
    conv a a' b b' w i j r s (.ofInt x) (.ofInt y) (.ofInt z) =
      joined (.ofInt (x + rest (fun r s => a[r * w + s]! * b[(i - r) * w + (j - s)]!) j r s))
        (.ofInt (y + rest (fun r s => a[r * w + s]! * b'[(i - r) * w + (j - s)]! + a'[r * w + s]! * b[(i - r) * w + (j - s)]!) j r s))
        (.ofInt (z + rest (fun r s => a'[r * w + s]! * b'[(i - r) * w + (j - s)]!) j r s))
  | 0, 0, x, y, z => by rw [conv]; simp [rest]
  | r + 1, 0, x, y, z => by
    rw [conv, conv_eq a a' b b' w i j r (j + 1)]
    simp only [rest, sum_range_succ _ r, range_zero, sum_empty, add_zero]
  | r, s + 1, x, y, z => by
    rw [conv]
    simp only [Int.toInt64, ← Int64.ofInt_mul, ← Int64.ofInt_add]
    rw [conv_eq a a' b b' w i j r s]
    simp only [rest, sum_range_succ _ s]
    congr 2 <;> ring
termination_by r s => (r, s)

/-- The sum of products that is the coefficient of `uⁱ vʲ` in a product. -/
def cauchy {R : Type} [CommSemiring R] (a b : ℕ → ℕ → R) (i j : ℕ) : R := ∑ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), a k.1 k.2 * b (i - k.1) (j - k.2)

theorem rest_start (f : ℕ → ℕ → ℤ) (i j : ℕ) : rest f j i (j + 1) = ∑ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), f k.1 k.2 := by
  rw [rest, ← sum_range_succ (fun a => ∑ b ∈ Finset.range (j + 1), f a b) i, sum_product]

theorem halves_eq (x : ℤ) : x = (x >>> half) * 2 ^ half + x % 2 ^ half := by
  rw [Int.shiftRight_eq_div_pow]; exact_mod_cast (Int.ediv_mul_add_emod x (2 ^ half)).symm

/-- A coefficient of the product is rounded down by less than a unit. -/
theorem conv_spec {n w : ℕ} (hs : n * w ≤ 512) {p q : Two}
    (hp : ∑ k ∈ places n w, |p.at_ w k.1 k.2| ≤ 8 * unit) (hq : ∑ k ∈ places n w, |q.at_ w k.1 k.2| ≤ 8 * unit) {i j : ℕ} (m : (i, j) ∈ places n w) :
    let x := conv (p.c.map fun (x : ℤ) => (x >>> half : ℤ)) (p.c.map fun (x : ℤ) => (x % 2 ^ half : ℤ)) (q.c.map fun (x : ℤ) => (x >>> half : ℤ))
      (q.c.map fun (x : ℤ) => (x % 2 ^ half : ℤ)) w i j i (j + 1) 0 0 0
    x = cauchy (p.at_ w) (q.at_ w) i j / unit := by
  obtain ⟨h1, h2⟩ := mem_places.1 m
  dsimp only at h1 h2
  intro x
  -- The places that are looked at lie among those of the coefficients.
  have inp : ∀ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), k ∈ places n w ∧ (i - k.1, j - k.2) ∈ places n w := fun k hk => by
    simp only [mem_product, mem_range] at hk
    exact ⟨mem_places.2 ⟨by omega, by omega⟩, mem_places.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  have get : ∀ (l : Array ℤ) (f : ℤ → ℤ) (t : ℕ), f 0 = 0 → (l.map f)[t]! = f l[t]! := by
    intro l f t z
    by_cases h : t < l.size
    · rw [getElem!_pos (l.map f) t (by simpa using h), getElem!_pos l t h, Array.getElem_map]
    · rw [getElem!_neg (l.map f) t (by simpa using h), getElem!_neg l t h]; exact z.symm
  let H := fun (p : Two) (i j : ℕ) => (p.at_ w i j) >>> half
  let L := fun (p : Two) (i j : ℕ) => p.at_ w i j % 2 ^ half
  have hw : (n * w : ℕ) ≤ 512 := hs
  have card : (Finset.range (i + 1) ×ˢ Finset.range (j + 1)).card ≤ 512 := by
    rw [card_product, card_range, card_range]
    exact (Nat.mul_le_mul (show i + 1 ≤ n by omega) (show j + 1 ≤ w by omega)).trans hs
  have lb : ∀ (p : Two) i j, 0 ≤ L p i j ∧ L p i j < 2 ^ 27 := fun p i j =>
    ⟨Int.emod_nonneg _ (by unfold half; norm_num), Int.emod_lt_of_pos _ (by unfold half; norm_num)⟩
  have hb : ∀ (p : Two) i j, |H p i j| * 2 ^ 27 ≤ |p.at_ w i j| + 2 ^ 27 := fun p i j => by
    have e := halves_eq (p.at_ w i j); have := lb p i j
    change p.at_ w i j = H p i j * 2 ^ 27 + L p i j at e
    generalize H p i j = h at *; generalize L p i j = l at *
    rw [e]
    rcases abs_cases h with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (h * 2 ^ 27 + l) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega
  -- The sizes of the high halves add up to little, for each polynomial.
  have sums : ∀ (p : Two), ∑ k ∈ places n w, |p.at_ w k.1 k.2| ≤ 8 * unit → ∀ (g : ℕ × ℕ → ℕ × ℕ),
      Set.InjOn g (Finset.range (i + 1) ×ˢ Finset.range (j + 1) : Finset (ℕ × ℕ)) → (∀ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), g k ∈ places n w) →
      ∑ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), |H p (g k).1 (g k).2| ≤ 2 ^ 30 + 512 := by
    intro p hp g inj into
    have a : ∑ k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), |p.at_ w (g k).1 (g k).2| ≤ 8 * unit := by
      refine le_trans ?_ hp
      rw [← sum_image (f := fun k : ℕ × ℕ => |p.at_ w k.1 k.2|) inj]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 into) fun _ _ _ => abs_nonneg _
    have b := sum_le_sum fun k (_ : k ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1)) => hb p (g k).1 (g k).2
    rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at b
    have c : ((Finset.range (i + 1) ×ˢ Finset.range (j + 1)).card : ℤ) ≤ 512 := by exact_mod_cast card
    have u : unit = 2 ^ 54 := rfl
    rw [u] at a
    nlinarith
  have injp : Set.InjOn (id : ℕ × ℕ → ℕ × ℕ) (Finset.range (i + 1) ×ˢ Finset.range (j + 1) : Finset (ℕ × ℕ)) := Function.injective_id.injOn
  have injq : Set.InjOn (fun k : ℕ × ℕ => (i - k.1, j - k.2)) (Finset.range (i + 1) ×ˢ Finset.range (j + 1) : Finset (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc e
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, Prod.mk.injEq] at ha hc e ⊢
    omega
  have sp' := sums p hp id injp fun k hk => (inp k hk).1
  have sq' := sums q hq _ injq fun k hk => (inp k hk).2
  dsimp only [id] at sp' sq'
  set K := Finset.range (i + 1) ×ˢ Finset.range (j + 1) with hK
  have card : (K.card : ℤ) ≤ 512 := by exact_mod_cast card
  have ex : x = joined (.ofInt (∑ k ∈ K, H p k.1 k.2 * H q (i - k.1) (j - k.2)))
      (.ofInt (∑ k ∈ K, (H p k.1 k.2 * L q (i - k.1) (j - k.2) + L p k.1 k.2 * H q (i - k.1) (j - k.2))))
      (.ofInt (∑ k ∈ K, L p k.1 k.2 * L q (i - k.1) (j - k.2))) := by
    have := conv_eq (p.c.map fun (x : ℤ) => (x >>> half : ℤ)) (p.c.map fun (x : ℤ) => (x % 2 ^ half : ℤ)) (q.c.map fun (x : ℤ) => (x >>> half : ℤ))
      (q.c.map fun (x : ℤ) => (x % 2 ^ half : ℤ)) w i j i (j + 1) 0 0 0
    simp only [rest_start, zero_add] at this
    refine this.trans ?_
    simp only [get _ (fun x : ℤ => (x >>> half : ℤ)) _ (by decide), get _ (fun x : ℤ => (x % 2 ^ half : ℤ)) _ (by decide)]
    rfl
  have most : ∀ (f g : ℕ × ℕ → ℤ) (F G : ℤ), 0 ≤ G → ∑ k ∈ K, |f k| ≤ F → (∀ k ∈ K, |g k| ≤ G) → |∑ k ∈ K, f k * g k| ≤ F * G := fun f g F G G0 hf hg =>
    (abs_sum_le_sum_abs _ _).trans (((sum_le_sum fun k hk => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg k hk) (abs_nonneg _)).trans
      (sum_mul _ _ _).symm.le).trans (mul_le_mul_of_nonneg_right hf G0))
  have one : ∀ (f : ℕ × ℕ → ℤ) (F : ℤ), ∑ k ∈ K, |f k| ≤ F → ∀ k ∈ K, |f k| ≤ F := fun f F h k hk =>
    (single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) hk).trans h
  have low : ∀ (p : Two) i j, |L p i j| ≤ 2 ^ 27 := fun p i j => by rw [abs_of_nonneg (lb p i j).1]; exact (lb p i j).2.le
  have X := most _ _ _ _ (by norm_num) sp' (one _ _ sq')
  have Y1 := most _ (fun k => L q (i - k.1) (j - k.2)) _ (2 ^ 27) (by norm_num) sp' fun k _ => low q _ _
  have Y2 := most _ (fun k => L p k.1 k.2) _ (2 ^ 27) (by norm_num) sq' fun k _ => low p _ _
  have Z0 : 0 ≤ ∑ k ∈ K, L p k.1 k.2 * L q (i - k.1) (j - k.2) := sum_nonneg fun k _ => mul_nonneg (lb p _ _).1 (lb q _ _).1
  have Z1 : ∑ k ∈ K, L p k.1 k.2 * L q (i - k.1) (j - k.2) ≤ K.card * (2 ^ 27 - 1) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun k _ => ?_
    have a := lb p k.1 k.2; have b := lb q (i - k.1) (j - k.2)
    nlinarith
  have YY : ∑ k ∈ K, (H p k.1 k.2 * L q (i - k.1) (j - k.2) + L p k.1 k.2 * H q (i - k.1) (j - k.2)) =
      ∑ k ∈ K, H p k.1 k.2 * L q (i - k.1) (j - k.2) + ∑ k ∈ K, H q (i - k.1) (j - k.2) * L p k.1 k.2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [ex, joined_spec (X.trans (by norm_num)) (by rw [YY]; exact (abs_add_le _ _).trans ((add_le_add Y1 Y2).trans (by norm_num))) Z0 (by nlinarith)]
  -- The three sums make up the whole.
  have whole : cauchy (p.at_ w) (q.at_ w) i j = (∑ k ∈ K, H p k.1 k.2 * H q (i - k.1) (j - k.2)) * 2 ^ 54 +
      (∑ k ∈ K, (H p k.1 k.2 * L q (i - k.1) (j - k.2) + L p k.1 k.2 * H q (i - k.1) (j - k.2))) * 2 ^ 27 +
      ∑ k ∈ K, L p k.1 k.2 * L q (i - k.1) (j - k.2) := by
    rw [cauchy, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have a := halves_eq (p.at_ w k.1 k.2); have b := halves_eq (q.at_ w (i - k.1) (j - k.2))
    change p.at_ w k.1 k.2 = H p k.1 k.2 * 2 ^ 27 + L p k.1 k.2 at a
    change q.at_ w (i - k.1) (j - k.2) = H q (i - k.1) (j - k.2) * 2 ^ 27 + L q (i - k.1) (j - k.2) at b
    rw [a, b]; ring
  rw [whole]
  have u : unit = 2 ^ 54 := rfl
  rw [u]; unfold half
  omega

/-! ### Products -/

/-- Two sums over places multiply to the sum over the places of the products, and what falls outside. -/
theorem poly_mul {n w : ℕ} (hw : w = 1 ∨ n ≤ w) (a b : ℕ → ℕ → ℝ) (u v : ℝ) :
    poly n w a u v * poly n w b u v = poly n w (cauchy a b) u v +
      ∑ x ∈ (places n w ×ˢ places n w).filter (fun x => ¬ x.1.1 + x.1.2 + (x.2.1 + x.2.2) < n),
        a x.1.1 x.1.2 * (u ^ x.1.1 * v ^ x.1.2) * (b x.2.1 x.2.2 * (u ^ x.2.1 * v ^ x.2.2)) := by
  rw [poly, poly, sum_mul_sum, ← sum_product', ← sum_filter_add_sum_filter_not _ (fun x => x.1.1 + x.1.2 + (x.2.1 + x.2.2) < n)]
  congr 1
  rw [poly, ← sum_fiberwise_of_maps_to (t := places n w) (g := fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1 + x.2.1, x.1.2 + x.2.2))]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨i, j⟩ := m
    obtain ⟨h1, h2⟩ := mem_places.1 hm
    dsimp only at h1 h2 ⊢
    rw [cauchy, sum_mul]
    refine sum_nbij' (fun x => x.1) (fun k => (k, (i - k.1, j - k.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [mem_filter, mem_product, Prod.mk.injEq] at h
      simp only [mem_product, Finset.mem_range]; omega
    · rintro ⟨a, b⟩ h
      simp only [mem_product, Finset.mem_range] at h
      simp only [mem_filter, mem_product, mem_places, Prod.mk.injEq]; omega
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [mem_filter, mem_product, Prod.mk.injEq] at h
      simp only [Prod.mk.injEq, true_and]; omega
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨⟨a', b'⟩, ⟨c, d⟩⟩ h
      simp only [mem_filter, mem_product, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp only [Nat.add_sub_cancel_left, pow_add]; ring
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_filter, mem_product, mem_places] at h
    exact mem_places.2 ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The sizes of the coefficients of one degree. -/
def level (n w : ℕ) (p : Two) (t : ℕ) : ℤ := ∑ k ∈ (places n w).filter (fun k => k.1 + k.2 = t), |p.at_ w k.1 k.2|

theorem size_eq (x : ℤ) : size x = |x| := by rw [abs_eq_max_neg]; unfold size; split_ifs <;> omega

theorem norms_at {n w : ℕ} (p : Two) {t : ℕ} (h : t < n) : (norms n w p)[t]! = level n w p t := by
  rw [norms, getElem!_pos _ _ (by simpa using h), Array.getElem_ofFn, plus_eq, zero_add, level]
  refine sum_nbij' (fun j => (t - j, j)) (fun k => k.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [mem_filter, mem_places]; omega
  · rintro ⟨i, j⟩ hj
    simp only [mem_filter, mem_places] at hj
    simp only [Finset.mem_range]; omega
  · intro j _; rfl
  · rintro ⟨i, j⟩ hj
    simp only [mem_filter, mem_places] at hj
    simp only [Prod.mk.injEq, and_true]; omega
  · intro j _; exact size_eq _

theorem sum_level {n w : ℕ} (p : Two) : ∑ t ∈ Finset.range n, level n w p t = ∑ k ∈ places n w, |p.at_ w k.1 k.2| :=
  sum_fiberwise_of_maps_to (fun k hk => by have := mem_places.1 hk; simp only [Finset.mem_range]; omega) _

theorem spill_eq (f g : ℕ → ℤ) : ∀ t, spill f g t = (∑ a ∈ Finset.range t, f a * ∑ b ∈ Finset.range a, g b, ∑ b ∈ Finset.range t, g b)
  | 0 => rfl
  | t + 1 => by rw [spill, spill_eq f g t, sum_range_succ, sum_range_succ _ t]

theorem spill_congr {f g f' g' : ℕ → ℤ} {n : ℕ} (h : ∀ t < n, f t = f' t) (k : ∀ t < n, g t = g' t) : spill f g n = spill f' g' n := by
  rw [spill_eq, spill_eq]
  refine congrArg₂ Prod.mk (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => k a (Finset.mem_range.1 ha))
  rw [h a (Finset.mem_range.1 ha)]
  exact congrArg _ (sum_congr rfl fun b hb => k b ((Finset.mem_range.1 hb).trans (Finset.mem_range.1 ha)))

/-- What falls outside is bounded by the products of the sizes of degrees that add up to too much. -/
theorem spill_spec {n w : ℕ} (p q : Two) :
    ∑ x ∈ (places n w ×ˢ places n w).filter (fun x => ¬ x.1.1 + x.1.2 + (x.2.1 + x.2.2) < n), |p.at_ w x.1.1 x.1.2| * |q.at_ w x.2.1 x.2.2| =
      (spill (level n w p) (fun t => level n w q (n - 1 - t)) n).1 := by
  rw [spill_eq, Finset.sum_filter, Finset.sum_product]
  dsimp only
  rw [← sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun k : ℕ × ℕ => k.1 + k.2)
    (fun k hk => by have := mem_places.1 hk; simp only [Finset.mem_range]; omega)]
  refine sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  rw [level, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_filter.1 hk).2
  rw [← Finset.sum_filter, ← mul_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (t := Finset.range t) (g := fun l : ℕ × ℕ => n - 1 - (l.1 + l.2)) (fun l hl => by
    simp only [mem_filter, mem_places] at hl; simp only [Finset.mem_range]; omega)]
  refine sum_congr rfl fun s hs => ?_
  have hs := Finset.mem_range.1 hs
  rw [level, filter_filter]
  refine sum_congr (filter_congr fun l hl => ?_) fun _ _ => rfl
  have := mem_places.1 hl
  omega

theorem card_places (n w : ℕ) : (places n w).card ≤ n * w := by
  refine (card_filter_le _ _).trans (le_of_eq ?_); rw [card_product, card_range, card_range]

/-- The value of a product is near the product of the values. -/
theorem near_mul {n w : ℕ} (hs : n * w ≤ 512) (hw : w = 1 ∨ n ≤ w) {p q : Two} {u v r s : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : Near n w p u v r) (k : Near n w q u v s) : Near n w (mul n w p q) u v (r * s / (unit : ℤ)) := by
  have U := unit_pos
  have U2 : ((unit : ℤ) : ℝ) = 2 ^ fine := by simp [unit]
  have np : ∀ p : Two, plus (fun t => (norms n w p)[t]!) n 0 = ∑ k ∈ places n w, |p.at_ w k.1 k.2| := fun p => by
    rw [plus_eq, zero_add, ← sum_level]
    exact sum_congr rfl fun t ht => norms_at p (Finset.mem_range.1 ht)
  have P : |val n w p u v| ≤ ((∑ k ∈ places n w, |p.at_ w k.1 k.2| : ℤ) : ℝ) := by push_cast; exact poly_le _ hu hv
  have Q : |val n w q u v| ≤ ((∑ k ∈ places n w, |q.at_ w k.1 k.2| : ℤ) : ℝ) := by push_cast; exact poly_le _ hu hv
  have po := h.nonneg; have qo := k.nonneg
  unfold Near at h k
  unfold mul
  dsimp only
  rw [np, np]
  split_ifs with big
  · -- Only the sizes are used.
    unfold Near
    rw [val_build]
    simp only [Int.cast_zero, poly, zero_mul, sum_const_zero, zero_sub, abs_neg]
    refine le_trans ?_ (over2_spec _ _)
    rw [abs_div, abs_of_pos U, U2, abs_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at P Q ⊢
    have r1 : |r| ≤ |val n w p u v| + p.off := by
      have := abs_sub_abs_le_abs_sub r (val n w p u v); rw [abs_sub_comm] at this; linarith
    have s1 : |s| ≤ |val n w q u v| + q.off := by
      have := abs_sub_abs_le_abs_sub s (val n w q u v); rw [abs_sub_comm] at this; linarith
    exact mul_le_mul (r1.trans (by linarith)) (s1.trans (by linarith)) (abs_nonneg _) ((abs_nonneg _).trans (r1.trans (by linarith)))
  · have big := not_lt.1 big
    have hp := (le_max_left _ _).trans big; have hq := (le_max_right _ _).trans big
    set A := ∑ k ∈ places n w, |p.at_ w k.1 k.2| with hA
    set B := ∑ k ∈ places n w, |q.at_ w k.1 k.2| with hB
    rw [spill_congr (fun t ht => norms_at p ht) (g' := fun t => level n w q (n - 1 - t)) (fun t ht => norms_at q (by omega)), ← spill_spec]
    set out := ∑ x ∈ (places n w ×ˢ places n w).filter (fun x => ¬ x.1.1 + x.1.2 + (x.2.1 + x.2.2) < n),
      |p.at_ w x.1.1 x.1.2| * |q.at_ w x.2.1 x.2.2| with ho
    -- The product of the two values, as the polynomial that is computed, before it is rounded.
    have e := poly_mul hw (fun i j => (p.at_ w i j : ℝ)) (fun i j => (q.at_ w i j : ℝ)) u v
    have o : |val n w p u v * val n w q u v - poly n w (cauchy (fun i j => (p.at_ w i j : ℝ)) (fun i j => (q.at_ w i j : ℝ))) u v| ≤ out := by
      unfold val
      rw [e, add_sub_cancel_left]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [ho]; push_cast
      refine sum_le_sum fun x _ => ?_
      exact (abs_mul _ _).trans_le (mul_le_mul ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (power_le hu hv _ _)))
        ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (power_le hu hv _ _))) (abs_nonneg _) (abs_nonneg _))
    -- The rounding.
    have f : |val n w ⟨products n w p.c q.c, 0⟩ u v -
        poly n w (cauchy (fun i j => (p.at_ w i j : ℝ)) (fun i j => (q.at_ w i j : ℝ))) u v / (unit : ℤ)| ≤ (n * w : ℕ) := by
      unfold products
      rw [val_build, poly, poly, sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun m hm => ?_).trans ?_)
      · have c := conv_spec hs hp hq hm
        dsimp only at c
        rw [c, mul_div_right_comm, ← sub_mul, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (power_le hu hv _ _)).trans ?_
        have cast : cauchy (fun i j => (p.at_ w i j : ℝ)) (fun i j => (q.at_ w i j : ℝ)) m.1 m.2 = (cauchy (p.at_ w) (q.at_ w) m.1 m.2 : ℤ) := by
          simp only [cauchy]; push_cast; rfl
        rw [cast]
        generalize cauchy (p.at_ w) (q.at_ w) m.1 m.2 = x
        have a : unit * (x / unit) ≤ x := Int.mul_ediv_self_le unit_pos'.ne'
        have b : x < unit * (x / unit) + unit := Int.lt_mul_ediv_self_add unit_pos'
        have a : ((unit : ℤ) : ℝ) * (x / unit : ℤ) ≤ x := by exact_mod_cast a
        have b : (x : ℝ) < (unit : ℤ) * (x / unit : ℤ) + (unit : ℤ) := by exact_mod_cast b
        rw [abs_le]; constructor
        · rw [neg_le_sub_iff_le_add, div_le_iff₀ U]; linarith
        · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ U]; linarith
      · rw [nsmul_eq_mul, mul_one]; exact_mod_cast card_places n w
    unfold Near
    have vv : val n w ⟨products n w p.c q.c, over2 (out + A * q.off + B * p.off + p.off * q.off) fine + (n * w : ℕ)⟩ u v = val n w ⟨products n w p.c q.c, 0⟩ u v := rfl
    rw [vv]
    have g : |val n w p u v * val n w q u v - r * s| ≤ A * q.off + B * p.off + p.off * q.off := by
      have : val n w p u v * val n w q u v - r * s = val n w p u v * (val n w q u v - s) + val n w q u v * (val n w p u v - r) - (val n w p u v - r) * (val n w q u v - s) := by ring
      rw [this]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;> rw [abs_mul]
      · exact mul_le_mul P k (abs_nonneg _) ((abs_nonneg _).trans P)
      · exact mul_le_mul Q h (abs_nonneg _) ((abs_nonneg _).trans Q)
      · exact mul_le_mul h k (abs_nonneg _) po
    have z := over2_spec (out + A * q.off + B * p.off + p.off * q.off) fine
    rw [← U2] at z
    set C := poly n w (cauchy (fun i j => (p.at_ w i j : ℝ)) (fun i j => (q.at_ w i j : ℝ))) u v
    have y : |C / (unit : ℤ) - r * s / (unit : ℤ)| ≤ ((out + A * q.off + B * p.off + p.off * q.off : ℤ) : ℝ) / (unit : ℤ) := by
      rw [← sub_div, abs_div, abs_of_pos U]
      refine div_le_div_of_nonneg_right ?_ U.le
      have := abs_sub_le C (val n w p u v * val n w q u v) (r * s)
      rw [abs_sub_comm C (val n w p u v * val n w q u v)] at this
      push_cast; linarith
    have := abs_sub_le (val n w ⟨products n w p.c q.c, 0⟩ u v) (C / (unit : ℤ)) (r * s / (unit : ℤ))
    push_cast at f y z this ⊢
    linarith

/-- Horner's rule. -/
theorem near_horner {n w : ℕ} (hs : n * w ≤ 512) (hw : w = 1 ∨ n ≤ w) {q : Two} {u v t : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hq : Near n w q u v t)
    {c : ℕ → Two} {s : ℕ → ℝ} : ∀ (m : ℕ) {y : Two} {r : ℝ}, Near n w y u v r → (∀ k < m, Near n w (c k) u v (s k)) →
      Near n w (horner n w q c m y) u v (r * (t / (unit : ℤ)) ^ m + ∑ k ∈ Finset.range m, s k * (t / (unit : ℤ)) ^ k)
  | 0, y, r, h, _ => by simpa [horner] using h
  | m + 1, y, r, h, k => by
    have := near_horner hs hw hu hv hq m (near_add (near_mul hs hw hu hv h hq) (k m (Nat.lt_succ_self m))) fun i hi => k i (Nat.lt_succ_of_lt hi)
    rw [horner]
    convert this using 1
    rw [sum_range_succ, pow_succ]; ring

theorem val_turned (n : ℕ) (p : Two) (u v : ℝ) : val n n (turned n p) u v = val n n p v u := by
  rw [turned, val_build, val, poly, poly]
  refine sum_nbij' (fun k => (k.2, k.1)) (fun k => (k.2, k.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun k _ => by dsimp only; ring
  all_goals
    intro k hk
    have := mem_places.1 hk
    exact mem_places.2 ⟨by dsimp only; omega, by dsimp only; omega⟩

end Two
end Tight
end LeanKernel
