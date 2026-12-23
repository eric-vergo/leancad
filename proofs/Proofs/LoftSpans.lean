import LeanKernel.LoftBody
import Proofs.Loft
import Proofs.TightLine

/-!
# The kernel's polynomials for a loft

In this file we prove that the polynomials with a bound of the error that the kernel makes for the pieces of a loft's
outlines, for its weights, and for its skin over a stretch and a layer, are near these functions.

## Main definitions

* `LeanKernel.Span.Follows`: polynomials that are near a curve and its derivative over a stretch.
* `LeanKernel.Loft.Cubic.at_`: the value of a weight.

## Main statements

* `LeanKernel.Span.lines_line`: those of a straight piece.
* `LeanKernel.Loft.near_upOf`, `LeanKernel.Loft.near_grid`: those of a weight, and of a sum with weights.

## Tags

loft, enclosure, Taylor polynomial
-/

open Finset

namespace LeanKernel

open Tight Tight.Two

local notation "B" => Loft.Outline.bits

namespace Span

/-- The unit of the numbers of `Tight`. -/
local notation "U" => ((unit : ℤ) : ℝ)

theorem unit_eq : U = 2 ^ fine := by simp [unit]

theorem shift_near (z : ℤ) (k : ℕ) :
    (z : ℝ) / 2 ^ k - 1 ≤ ((Int.shiftRight z k : ℤ) : ℝ) ∧ ((Int.shiftRight z k : ℤ) : ℝ) ≤ z / 2 ^ k := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have q : (0 : ℤ) < 2 ^ k := by positivity
  change (z : ℝ) / 2 ^ k - 1 ≤ ((z >>> k : ℤ) : ℝ) ∧ ((z >>> k : ℤ) : ℝ) ≤ z / 2 ^ k
  rw [Int.shiftRight_eq_div_pow]
  have a : (2 : ℤ) ^ k * (z / 2 ^ k) ≤ z := Int.mul_ediv_self_le q.ne'
  have b : z < (2 : ℤ) ^ k * (z / 2 ^ k) + 2 ^ k := Int.lt_mul_ediv_self_add q
  have a : (2 : ℝ) ^ k * ((z / 2 ^ k : ℤ) : ℝ) ≤ z := by exact_mod_cast a
  have b : (z : ℝ) < 2 ^ k * ((z / 2 ^ k : ℤ) : ℝ) + 2 ^ k := by exact_mod_cast b
  push_cast at a b ⊢
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ p]; linarith
  · rw [le_div_iff₀ p]; linarith

/-- One rounded coefficient. -/
theorem coeff_near {b f : ℕ} (hb : f ≤ b) {x : Fix} {r : ℝ} (h : x.Holds b r) :
    |((Int.shiftRight x.mid (b - f) : ℤ) : ℝ) - 2 ^ f * r| ≤ ((Fix.up (x.hi - x.lo) (b - f) + 2 : ℤ) : ℝ) := by
  have p : (0 : ℝ) < 2 ^ (b - f) := by positivity
  have s := shift_near x.mid (b - f)
  have w := Fix.le_up (x.hi - x.lo) (b - f)
  have m1 : 2 * ((x.lo + x.hi) / 2) ≤ x.lo + x.hi := Int.mul_ediv_self_le (by norm_num)
  have m2 : x.lo + x.hi < 2 * ((x.lo + x.hi) / 2) + 2 := Int.lt_mul_ediv_self_add (by norm_num)
  have m1 : 2 * (x.mid : ℝ) ≤ x.lo + x.hi := by exact_mod_cast m1
  have m2 : (x.lo : ℝ) + x.hi < 2 * (x.mid : ℝ) + 2 := by exact_mod_cast m2
  have e : r * 2 ^ b = 2 ^ f * r * 2 ^ (b - f) := by
    rw [show (2 : ℝ) ^ b = 2 ^ f * 2 ^ (b - f) by rw [← pow_add, Nat.add_sub_cancel' hb]]; ring
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2
  have one : (1 : ℝ) ≤ 2 ^ (b - f) := one_le_pow₀ (by norm_num)
  push_cast at w ⊢
  generalize ((Int.shiftRight x.mid (b - f) : ℤ) : ℝ) = S at *
  generalize ((Fix.up (x.hi - x.lo) (b - f) : ℤ) : ℝ) = V at *
  generalize (x.mid : ℝ) = M at *
  generalize (2 : ℝ) ^ f * r = R at *
  generalize (2 : ℝ) ^ (b - f) = P at *
  have s1 : M ≤ (S + 1) * P := by
    have := s.1; rwa [sub_le_iff_le_add, div_le_iff₀ p] at this
  have s2 : S * P ≤ M := (le_div_iff₀ p).1 s.2
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ p
    linarith
  · refine le_of_mul_le_mul_right ?_ p
    linarith

theorem off_rounded (n : ℕ) (p : Array Fix) :
    (rounded B n p).off = ∑ i ∈ range n, (Fix.up ((p.getD i Fix.zero).hi - (p.getD i Fix.zero).lo) (B - fine) + 2) := by
  have k : ∀ (l : List Fix) (s : ℤ), l.foldl (fun s x => s + Fix.up (x.hi - x.lo) (B - fine) + 2) s =
      s + (l.map fun x => Fix.up (x.hi - x.lo) (B - fine) + 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  simp only [rounded, ← Array.foldl_toList, Array.toList_map, Array.toList_range, k, zero_add, List.map_map]
  rfl

/-- The polynomial of a power series with enclosures as coefficients is near the sum. -/
theorem near_rounded {n : ℕ} {p : Array Fix} {c : ℕ → ℝ} (h : ∀ i < n, (p.getD i Fix.zero).Holds B (c i)) {u v : ℝ}
    (hu : |u| ≤ 1) :
    Near n 1 (rounded B n p) u v (U * ∑ i ∈ range n, c i * u ^ i) := by
  unfold Near
  rw [Line.val_line, Line.line, mul_sum, ← sum_sub_distrib, off_rounded, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  have at' : (rounded B n p).at_ 1 i 0 = Int.shiftRight (p.getD i Fix.zero).mid (B - fine) := by
    simp only [rounded, Two.at_, mul_one, add_zero]
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  rw [at', show ∀ a b d : ℝ, a * d - U * (b * d) = (a - U * b) * d from fun a b d => by ring, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu)).trans
    (unit_eq ▸ coeff_near (by simp [Loft.Outline.bits, fine, half]) (h i hi))

/-- `l.Follows n m h f f'`: over the stretch from `m - h` to `m + h`, with a place there as `m + h u`, the polynomials `l` of
`n` coefficients are near the curve `f`, and near its derivative `f'` times `h`. -/
def Follows (l : Lines) (n : ℕ) (m h : ℝ) (f f' : ℝ → ℝ × ℝ) : Prop := ∀ u v : ℝ, |u| ≤ 1 →
  (Near n 1 l.x u v (U * (f (m + h * u)).1) ∧ Near n 1 l.y u v (U * (f (m + h * u)).2)) ∧
  Near n 1 l.dx u v (U * (h * (f' (m + h * u)).1)) ∧ Near n 1 l.dy u v (U * (h * (f' (m + h * u)).2))

theorem lines_line {p q : Fix × Fix} {a b : ℝ × ℝ} (p1 : p.1.Holds B a.1) (p2 : p.2.Holds B a.2) (q1 : q.1.Holds B b.1)
    (q2 : q.2.Holds B b.2) {n : ℕ} (hn : 0 < n) (m h : ℚ) :
    Follows ((Span.line p q).lines B n m h) (n + 1) m h (fun s => (1 - s) • a + s • b) fun _ => b - a := by
  have two : ∀ {p q : Fix} {a b : ℝ}, p.Holds B a → q.Holds B b → ∀ {u v : ℝ}, |u| ≤ 1 →
      Near (n + 1) 1 (rounded B (n + 1) #[p + Fix.mul B (q - p) (Fix.ofRat B m), Fix.mul B (q - p) (Fix.ofRat B h)]) u v
        (U * ((1 - (m + h * u)) * a + (m + h * u) * b)) ∧
      Near (n + 1) 1 (rounded B (n + 1) #[Fix.mul B (q - p) (Fix.ofRat B h)]) u v (U * (h * (b - a))) := by
    intro p q a b hp hq u v hu
    have hd := Fix.holds_sub hq hp
    have h0 := Fix.holds_add hp (Fix.holds_mul hd (Fix.holds_ofRat (b := B) m))
    have h1 := Fix.holds_mul hd (Fix.holds_ofRat (b := B) h)
    have z : (Fix.zero).Holds B 0 := Fix.holds_zero
    constructor
    · convert near_rounded (n := n + 1) (c := fun i => if i = 0 then a + (b - a) * m else if i = 1 then (b - a) * h else 0)
        (v := v) ?_ hu using 2
      · rw [sum_range_succ', sum_eq_single_of_mem 0 (Finset.mem_range.2 hn) (fun i _ ne => by simp [ne])]
        simp; ring
      · rintro (_ | _ | i) _
        · exact h0
        · exact h1
        · simpa using z
    · convert near_rounded (n := n + 1) (c := fun i => if i = 0 then (b - a) * h else 0) (v := v) ?_ hu using 2
      · rw [sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) (fun i _ ne => by simp [ne])]
        simp; ring
      · rintro (_ | i) _
        · exact h1
        · simpa using z
  intro u v hu
  obtain ⟨x, dx⟩ := two p1 q1 (u := u) (v := v) hu
  obtain ⟨y, dy⟩ := two p2 q2 (u := u) (v := v) hu
  exact ⟨⟨x, y⟩, dx, dy⟩

end Span

namespace Loft

local notation "U" => ((unit : ℤ) : ℝ)

/-- The value of a weight at the share `u` of its layer's height. -/
noncomputable def Cubic.at_ (k : Cubic) (u : ℝ) : ℝ := k[0]! + k[1]! * u + k[2]! * u ^ 2 + k[3]! * u ^ 3

theorem Cubic.about_at (k : Cubic) (m h : ℚ) (v : ℝ) : (Cubic.about k m h).at_ v = k.at_ (m + h * v) := by
  simp only [about, Cubic.at_]
  simp
  ring

theorem near_upOf (k : Cubic) {u v : ℝ} (hv : |v| ≤ 1) : Near terms terms (upOf k) u v (U * k.at_ v) := by
  have e : val terms terms (upOf k) u v = ∑ j ∈ range 4, ((k[j]! * unit).floor : ℝ) * v ^ j := by
    rw [upOf, val_build, poly]
    refine (sum_of_injOn (fun j => (0, j)) (fun a _ b _ h => by simpa using h) (fun j hj => ?_) (fun x _ hk => ?_) fun j hj =>
      ?_).symm
    · have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      exact mem_places.2 ⟨by simp only [terms, order]; omega, by simp only [terms, order]; omega⟩
    · have : ¬ (x.1 = 0 ∧ x.2 < 4) := fun ⟨a, b⟩ => hk ⟨x.2, by simpa using b, Prod.ext a.symm rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, this, ite_false, Int.cast_zero, zero_mul]
    · have := Finset.mem_range.1 hj
      simp [this]
  unfold Near
  have s : U * k.at_ v = ∑ j ∈ range 4, (((k[j]! * unit : ℚ)) : ℝ) * v ^ j := by
    simp only [Cubic.at_, sum_range_succ, range_zero, sum_empty]; push_cast; ring
  rw [e, s, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ range 4, (1 : ℝ) := sum_le_sum fun j _ => by
        rw [← sub_mul, abs_mul]
        have a : (((k[j]! * unit).floor : ℚ)) ≤ k[j]! * unit := Rat.floor_le _
        have b : k[j]! * unit < ((k[j]! * unit).floor : ℚ) + 1 := by simpa using Rat.lt_floor_add_one (k[j]! * (unit : ℚ))
        have a : (((k[j]! * unit).floor : ℤ) : ℝ) ≤ ((k[j]! * unit : ℚ) : ℝ) := by exact_mod_cast a
        have b : ((k[j]! * unit : ℚ) : ℝ) < (((k[j]! * unit).floor : ℤ) : ℝ) + 1 := by exact_mod_cast b
        refine mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) ?_
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
    _ = _ := by simp [upOf]

theorem off_alongOf (p : Two) : (alongOf p).off = p.off := by simp only [alongOf]

theorem near_alongOf {p : Two} {u v r : ℝ} (h : Near terms 1 p u 0 r) : Near terms terms (alongOf p) u v r := by
  have e : val terms terms (alongOf p) u v = val terms 1 p u 0 := by
    rw [Line.val_line, Line.line, alongOf, val_build, poly]
    refine (sum_of_injOn (fun i => (i, 0)) (fun a _ b _ h => by simpa using h) (fun i hi => ?_) (fun k _ hk => ?_) fun j hj =>
      ?_).symm
    · exact mem_places.2 ⟨by simpa using hi, by simp [terms]⟩
    · by_cases z : k.2 = 0
      · exact absurd ⟨k.1, by have := (mem_places.1 ‹_›).1; simp only [z] at this; simpa using this, Prod.ext rfl z.symm⟩ hk
      · simp [z]
    · simp
  unfold Near at *
  rw [e, off_alongOf]
  exact h

/-- A sum of polynomials along a stretch with weights is near the sum of the functions with the weights' values. -/
theorem near_grid {w l : Array Two} {n : ℕ} (hw : w.size = n) (hl : l.size = n) {u v : ℝ} (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) {W X : ℕ → ℝ}
    (kw : ∀ i < n, Near terms terms w[i]! u v (U * W i)) (kl : ∀ i < n, Near terms 1 l[i]! u 0 (U * X i)) :
    Near terms terms (grid w l) u v (U * ∑ i ∈ range n, W i * X i) := by
  have go : ∀ (m : ℕ), m ≤ n → Near terms terms (((l.zip w).toList.take m).foldl
      (fun s (p, w) => .add terms terms s (.mul terms terms (alongOf p) w)) (Two.const terms terms 0)) u v
        (U * ∑ i ∈ range m, W i * X i) := by
    intro m
    induction m with
    | zero => intro _; simpa using near_const (n := terms) (w := terms) (by simp [terms]) (by simp [terms]) 0 u v
    | succ m ih =>
      intro hm
      have hm' : m < (l.zip w).toList.length := by simp; omega
      have g : (l.zip w).toList[m] = (l[m]'(by omega), w[m]'(by omega)) := by simp
      have e : U * (W m * X m) = U * X m * (U * W m) / U := by have := unit_pos; field_simp
      rw [List.take_succ_eq_append_getElem hm', g, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ, mul_add, e]
      refine near_add (ih (by omega)) ?_
      have a := kl m (by omega); have b := kw m (by omega)
      rw [getElem!_pos _ _ (by omega)] at a b
      exact near_mul (n := terms) (w := terms) (by simp [terms, order]) (.inr le_rfl) hu hv (near_alongOf (v := v) a) b
  have := go n le_rfl
  rw [List.take_of_length_le (by simp; omega), Array.foldl_toList] at this
  rw [grid]
  exact this

theorem size_grid (w l : Array Two) : (grid w l).c.size = terms * terms := by
  have go : ∀ (n m : ℕ) (k : List (Two × Two)) (s : Two), s.c.size = n * m →
      (k.foldl (fun s (p, w) => .add n m s (.mul n m (alongOf p) w)) s).c.size = n * m := by
    intro n m k
    induction k with
    | nil => intro s h; simpa using h
    | cons x k ih => intro s _; rw [List.foldl_cons]; exact ih _ (by simp [Two.add, Two.build])
  rw [grid, ← Array.foldl_toList]
  exact go _ _ _ _ (by simp [Two.const, Two.build])

end Loft

end LeanKernel
