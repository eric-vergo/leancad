import LeanKernel.TightPoly
import Proofs.Bounds
import Proofs.Reported

/-!
# Polynomials over a cell

The kernel computes a surface's polynomial over a cell with enclosures as coefficients. This file proves that these hold the
coefficients of the polynomial that they stand for, through every operation.

## Main definitions

* `LeanKernel.Tight.Cube.val`: the value of a polynomial at a point.
* `LeanKernel.Tight.Cube.Holds`: a polynomial with enclosures as coefficients holds a number, at a point.

## Main statements

* `LeanKernel.Tight.cube_alike`: arithmetic with enclosed coefficients is that of the numbers held.

## Tags

polynomial, interval arithmetic, enclosure
-/

namespace LeanKernel
namespace Tight

open Finset

theorem plus_eq (f : ℕ → ℤ) : ∀ n s, plus f n s = s + ∑ k ∈ range n, f k
  | 0, s => by simp [plus]
  | n + 1, s => by rw [plus, plus_eq f n, sum_range_succ]; ring

namespace Cube

theorem total_eq (p : Cube ℤ) (f : ℕ → ℕ → ℕ → ℤ → ℤ) :
    p.total f = ∑ i ∈ range (p.n + 1), ∑ j ∈ range (p.n + 1), ∑ k ∈ range (p.n + 1), f i j k (p.at_ i j k) := by
  simp [total, plus_eq]

theorem build_at {α : Type} [Inhabited α] {n : ℕ} (f : ℕ → ℕ → ℕ → α) {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) :
    (build n f).at_ i j k = f i j k := by
  have hj := Nat.lt_succ_of_le hj; have hk := Nat.lt_succ_of_le hk
  have d : ((i * (n + 1) + j) * (n + 1) + k) / (n + 1) = i * (n + 1) + j := by
    rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hk, add_zero]
  have e : (i * (n + 1) + j) / (n + 1) = i := by
    rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hj, add_zero]
  have l : (i * (n + 1) + j) * (n + 1) + k < (n + 1) * (n + 1) * (n + 1) := by
    have : i * (n + 1) + j < (n + 1) * (n + 1) := by nlinarith
    nlinarith
  simp only [at_, build]
  rw [getElem!_pos _ _ (by simpa using l), Array.getElem_ofFn]
  simp only [← Nat.div_div_eq_div_mul, d, e]
  rw [show (i * (n + 1) + j) % (n + 1) = j by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj], show ((i * (n + 1) + j) * (n + 1) + k) % (n + 1) = k by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]]

@[simp] theorem build_n {α : Type} (n : ℕ) (f : ℕ → ℕ → ℕ → α) : (build n f).n = n := rfl

/-- The value of a polynomial of degree at most `n` in each variable. -/
noncomputable def val (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (t : V3 ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), t.x ^ i * ∑ j ∈ range (n + 1), t.y ^ j * ∑ k ∈ range (n + 1), t.z ^ k * c i j k

/-- The coefficients beyond `n` are zero. -/
def Below (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ i j k, n < i ∨ n < j ∨ n < k → c i j k = 0

theorem sum_more {n N : ℕ} (h : n ≤ N) {f : ℕ → ℝ} (z : ∀ i, n < i → f i = 0) : ∑ i ∈ range (N + 1), f i = ∑ i ∈ range (n + 1), f i :=
  (sum_subset (range_mono (by omega)) fun i _ k => z i (by simpa using k)).symm

theorem val_more {n N : ℕ} (h : n ≤ N) {c : ℕ → ℕ → ℕ → ℝ} (z : Below n c) (t : V3 ℝ) : val N c t = val n c t := by
  unfold val
  rw [sum_more h fun i l => by simp [z i _ _ (.inl l)]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_more h fun j l => by simp [z i j _ (.inr (.inl l))]]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [sum_more h fun k l => by simp [z i j k (.inr (.inr l))]]

theorem val_add (n : ℕ) (c d : ℕ → ℕ → ℕ → ℝ) (t : V3 ℝ) : val n (fun i j k => c i j k + d i j k) t = val n c t + val n d t := by
  simp only [val, mul_add, sum_add_distrib]

theorem val_smul (n : ℕ) (a : ℝ) (c : ℕ → ℕ → ℕ → ℝ) (t : V3 ℝ) : val n (fun i j k => a * c i j k) t = a * val n c t := by
  simp only [val, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem val_sub (n : ℕ) (c d : ℕ → ℕ → ℕ → ℝ) (t : V3 ℝ) : val n (fun i j k => c i j k - d i j k) t = val n c t - val n d t := by
  simp only [val, mul_sub, sum_sub_distrib]

/-- The polynomial `p` with enclosures as coefficients holds `r` at the point `t`: `r` is the value there of a polynomial whose
coefficients are in the enclosures. -/
def Holds (t : V3 ℝ) (p : Cube Iv) (r : ℝ) : Prop :=
  ∃ c : ℕ → ℕ → ℕ → ℝ, (∀ i j k, (p.got i j k).Holds (c i j k)) ∧ r = val p.n c t

theorem holds_zero {x : ℝ} : zero.Holds x ↔ x = 0 := by
  simp only [Iv.Holds, zero, Rat.cast_zero]; exact ⟨fun h => le_antisymm h.2 h.1, by rintro rfl; simp⟩

theorem isZero_spec {x : Iv} {r : ℝ} (h : isZero x = true) (k : x.Holds r) : r = 0 := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  have a := k.1; have b := k.2
  rw [h.1] at a; rw [h.2] at b
  exact le_antisymm (by simpa using b) (by simpa using a)

theorem got_build {n : ℕ} (f : ℕ → ℕ → ℕ → Iv) (i j k : ℕ) :
    (build n f).got i j k = if i ≤ n ∧ j ≤ n ∧ k ≤ n then f i j k else zero := by
  by_cases h : i ≤ n ∧ j ≤ n ∧ k ≤ n
  · rw [ite_eq_left h, ← build_at f h.1 h.2.1 h.2.2]; simp [got, h]
  · refine (ite_eq_right fun e => h ?_).trans (ite_eq_right h).symm
    rw [Bool.and_eq_true, Bool.and_eq_true] at e
    exact ⟨of_decide_eq_true e.1.1, of_decide_eq_true e.1.2, of_decide_eq_true e.2⟩

theorem got_above {p : Cube Iv} {i j k : ℕ} (h : p.n < i ∨ p.n < j ∨ p.n < k) : p.got i j k = zero := by
  simp only [got, Bool.and_eq_true, decide_eq_true_eq]
  rw [ite_eq_right (by omega)]

theorem below {p : Cube Iv} {c : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, (p.got i j k).Holds (c i j k)) : Below p.n c :=
  fun i j k l => holds_zero.1 (got_above l ▸ h i j k)

theorem coeff_zero {p : Cube Iv} {c : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, (p.got i j k).Holds (c i j k)) {i j k : ℕ}
    (z : isZero (p.got i j k) = true) : c i j k = 0 := isZero_spec z (h i j k)

/-- A sum shifted by a power. -/
theorem sum_shift (x : ℝ) {n a N : ℕ} (h : a + n ≤ N) {g : ℕ → ℝ} (z : ∀ i, n < i → g i = 0) :
    ∑ i ∈ range (N + 1), x ^ i * (if a ≤ i then g (i - a) else 0) = x ^ a * ∑ i ∈ range (n + 1), x ^ i * g i := by
  obtain ⟨m, rfl⟩ : ∃ m, N = a + m := ⟨N - a, by omega⟩
  rw [add_assoc, sum_range_add, sum_eq_zero fun i k => by rw [ite_eq_right (by simpa using k)]; simp, zero_add, mul_sum,
    sum_more (n := n) (by omega) fun i l => by simp [z i l]]
  exact sum_congr rfl fun i _ => by rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add, mul_assoc]

theorem val_shift {n N a b e : ℕ} (ha : a + n ≤ N) (hb : b + n ≤ N) (he : e + n ≤ N) {c : ℕ → ℕ → ℕ → ℝ} (z : Below n c) (t : V3 ℝ) :
    val N (fun i j k => if a ≤ i ∧ b ≤ j ∧ e ≤ k then c (i - a) (j - b) (k - e) else 0) t = t.x ^ a * t.y ^ b * t.z ^ e * val n c t := by
  have e1 : ∀ i j, ∑ k ∈ range (N + 1), t.z ^ k * (if a ≤ i ∧ b ≤ j ∧ e ≤ k then c (i - a) (j - b) (k - e) else 0) =
      if a ≤ i then (if b ≤ j then t.z ^ e * ∑ k ∈ range (n + 1), t.z ^ k * c (i - a) (j - b) k else 0) else 0 := fun i j => by
    split_ifs with h1 h2
    · simp only [h1, h2, true_and]; exact sum_shift _ he fun k l => z _ _ _ (.inr (.inr l))
    · simp [h2]
    · simp [h1]
  have e2 : ∀ i, ∑ j ∈ range (N + 1), t.y ^ j * (if a ≤ i then (if b ≤ j then t.z ^ e * ∑ k ∈ range (n + 1), t.z ^ k * c (i - a) (j - b) k else 0) else 0) =
      if a ≤ i then t.y ^ b * ∑ j ∈ range (n + 1), t.y ^ j * (t.z ^ e * ∑ k ∈ range (n + 1), t.z ^ k * c (i - a) j k) else 0 := fun i => by
    split_ifs with h1
    · exact sum_shift (g := fun j => t.z ^ e * ∑ k ∈ range (n + 1), t.z ^ k * c (i - a) j k) _ hb fun j l => by
        simp [z _ j _ (.inr (.inl l))]
    · simp
  simp only [val, e1, e2]
  rw [sum_shift (g := fun i => t.y ^ b * ∑ j ∈ range (n + 1), t.y ^ j * (t.z ^ e * ∑ k ∈ range (n + 1), t.z ^ k * c i j k)) _ ha
    fun i l => by simp [z i _ _ (.inl l)]]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem sum_terms {p : Cube Iv} {f : ℕ × ℕ × ℕ × Iv → ℝ} (z : ∀ i j k, isZero (p.at_ i j k) = true → f (i, j, k, p.at_ i j k) = 0) :
    (p.terms.map f).sum = ∑ i ∈ range (p.n + 1), ∑ j ∈ range (p.n + 1), ∑ k ∈ range (p.n + 1), f (i, j, k, p.at_ i j k) := by
  have s : ∀ (n : ℕ) (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ i ∈ range n, g i := fun n g => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have m : ∀ (l : List ℕ) (g : ℕ → List (ℕ × ℕ × ℕ × Iv)), ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := fun l g => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have q : ∀ (i j : ℕ) (l : List ℕ), ((l.filterMap fun k => if isZero (p.at_ i j k) then none else some (i, j, k, p.at_ i j k)).map f).sum =
      (l.map fun k => f (i, j, k, p.at_ i j k)).sum := fun i j l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : isZero (p.at_ i j a) = true
      · simp [h, ih, z _ _ _ h]
      · simp [h, ih]
  simp only [terms, m, q, s]

theorem terms_mem {p : Cube Iv} {e : ℕ × ℕ × ℕ × Iv} (h : e ∈ p.terms) :
    e.1 ≤ p.n ∧ e.2.1 ≤ p.n ∧ e.2.2.1 ≤ p.n ∧ e.2.2.2 = p.got e.1 e.2.1 e.2.2.1 := by
  simp only [terms, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨i, hi, j, hj, k, hk, h⟩ := h
  split_ifs at h with z
  obtain rfl := Option.some.inj h
  refine ⟨Nat.le_of_lt_succ hi, Nat.le_of_lt_succ hj, Nat.le_of_lt_succ hk, ?_⟩
  simp [got, Nat.le_of_lt_succ hi, Nat.le_of_lt_succ hj, Nat.le_of_lt_succ hk]

theorem got_at {p : Cube Iv} {i j k : ℕ} (hi : i ∈ range (p.n + 1)) (hj : j ∈ range (p.n + 1)) (hk : k ∈ range (p.n + 1)) :
    p.got i j k = p.at_ i j k := by
  simp only [mem_range, Nat.lt_succ_iff] at hi hj hk; simp [got, hi, hj, hk]

/-- The value as a sum over the terms that are not zero. -/
theorem val_terms {p : Cube Iv} {c : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, (p.got i j k).Holds (c i j k)) (t : V3 ℝ) :
    val p.n c t = (p.terms.map fun e => c e.1 e.2.1 e.2.2.1 * (t.x ^ e.1 * t.y ^ e.2.1 * t.z ^ e.2.2.1)).sum := by
  have e : (p.terms.map fun e => c e.1 e.2.1 e.2.2.1 * (t.x ^ e.1 * t.y ^ e.2.1 * t.z ^ e.2.2.1)) =
      p.terms.map fun e => if isZero e.2.2.2 then 0 else c e.1 e.2.1 e.2.2.1 * (t.x ^ e.1 * t.y ^ e.2.1 * t.z ^ e.2.2.1) :=
    List.map_congr_left fun e m => by
      split_ifs with z
      · rw [(terms_mem m).2.2.2] at z; rw [coeff_zero h z, zero_mul]
      · rfl
  rw [e, sum_terms fun i j k z => by simp [z]]
  simp only [val, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  split_ifs with z
  · rw [← got_at hi hj hk] at z; rw [coeff_zero h z]; ring
  · ring

theorem holds_times {t : V3 ℝ} {p q : Cube Iv} {r s : ℝ} (h : Holds t p r) (k : Holds t q s) : Holds t (times p q) (r * s) := by
  obtain ⟨c, hc, rfl⟩ := h; obtain ⟨d, hd, rfl⟩ := k
  let g : ℕ × ℕ × ℕ × Iv → ℕ → ℕ → ℕ → ℝ := fun e i j k =>
    c e.1 e.2.1 e.2.2.1 * if e.1 ≤ i ∧ e.2.1 ≤ j ∧ e.2.2.1 ≤ k then d (i - e.1) (j - e.2.1) (k - e.2.2.1) else 0
  have hv : ∀ l : List (ℕ × ℕ × ℕ × Iv), (∀ e ∈ l, e ∈ p.terms) → val (p.n + q.n) (fun i j k => (l.map fun e => g e i j k).sum) t =
      (l.map fun e => c e.1 e.2.1 e.2.2.1 * (t.x ^ e.1 * t.y ^ e.2.1 * t.z ^ e.2.2.1)).sum * val q.n d t := fun l => by
    induction l with
    | nil => intro _; simp [val]
    | cons e l ih =>
      intro m
      have b := terms_mem (m e (by simp))
      simp only [List.map_cons, List.sum_cons]
      rw [val_add, ih fun e h => m e (by simp [h]), val_smul, val_shift (by omega) (by omega) (by omega) (below hd)]; ring
  refine ⟨fun i j k => if i ≤ p.n + q.n ∧ j ≤ p.n + q.n ∧ k ≤ p.n + q.n then (p.terms.map fun e => g e i j k).sum else 0, fun i j k => ?_, ?_⟩
  · rw [times, got_build]
    dsimp only
    split_ifs with b
    · have go : ∀ (l : List (ℕ × ℕ × ℕ × Iv)) (a : Iv) (x : ℝ), (∀ e ∈ l, e ∈ p.terms) → a.Holds x →
          (l.foldl (fun s (i', j', k', x) => if (decide (i' ≤ i) && decide (j' ≤ j) && decide (k' ≤ k)) = true then
            let y := q.got (i - i') (j - j') (k - k')
            if isZero y then s else s + Iv.mul x y fine else s) a).Holds (x + (l.map fun e => g e i j k).sum) := fun l => by
        induction l with
        | nil => intro a x _ h; simpa using h
        | cons e l ih =>
          intro a x m h
          rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
          refine ih _ _ (fun e h => m e (by simp [h])) ?_
          have b := (terms_mem (m e (by simp))).2.2.2
          simp only [g, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
          split_ifs with u z
          · rw [coeff_zero hd z]; simpa using h
          · exact Iv.holds_add h (Iv.holds_mulTo _ (b ▸ hc _ _ _) (hd _ _ _))
          · simpa using h
      simpa using go p.terms zero 0 (fun _ h => h) (holds_zero.2 rfl)
    · exact holds_zero.2 rfl
  · rw [val_terms hc, ← hv p.terms fun _ h => h]
    refine sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun j hj => congrArg _ (sum_congr rfl fun k hk => ?_))
    simp only [mem_range, Nat.lt_succ_iff] at hi hj hk
    dsimp only
    rw [ite_eq_left ⟨by simpa [times] using hi, by simpa [times] using hj, by simpa [times] using hk⟩]

theorem holds_zipped {t : V3 ℝ} {f : Iv → Iv → Iv} {g : ℝ → ℝ → ℝ} (hf : ∀ {a b x y}, Iv.Holds a x → Iv.Holds b y → (f a b).Holds (g x y))
    (z : g 0 0 = 0) (hg : ∀ n c d, val n (fun i j k => g (c i j k) (d i j k)) t = g (val n c t) (val n d t)) {p q : Cube Iv} {r s : ℝ}
    (h : Holds t p r) (k : Holds t q s) : Holds t (zipped f p q) (g r s) := by
  obtain ⟨c, hc, rfl⟩ := h; obtain ⟨d, hd, rfl⟩ := k
  refine ⟨fun i j k => g (c i j k) (d i j k), fun i j k => ?_, ?_⟩
  · rw [zipped, got_build]
    dsimp only
    split_ifs with b
    · exact hf (hc _ _ _) (hd _ _ _)
    · rw [below hc i j k (by omega), below hd i j k (by omega), z]; exact holds_zero.2 rfl
  · rw [zipped, build_n, hg, val_more (le_max_left _ _) (below hc), val_more (le_max_right _ _) (below hd)]

end Cube

/-- Arithmetic with polynomials that have enclosures as coefficients is that of the numbers they hold at a point. -/
theorem cube_alike (t : V3 ℝ) : Alike (Cube.Holds t) where
  add := Cube.holds_zipped (g := (· + ·)) Iv.holds_add (add_zero _) fun n c d => Cube.val_add n c d t
  sub := Cube.holds_zipped (g := (· - ·)) Iv.holds_sub (sub_zero _) fun n c d => Cube.val_sub n c d t
  mul := Cube.holds_times
  of {x} h := ⟨fun i j k => if i ≤ 0 ∧ j ≤ 0 ∧ k ≤ 0 then x.val else 0, fun i j k => by
    change (Cube.got (Cube.build 0 _) i j k).Holds _
    rw [Cube.got_build]
    dsimp only
    split_ifs
    · exact Iv.ofSurd_spec _ h.real
    · exact Cube.holds_zero.2 rfl, by change x.val = Cube.val 0 _ t; simp [Cube.val]⟩

end Tight
end LeanKernel
