import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic
import LeanKernel.Interval

/-!
# The quick forms of the arithmetic are the plain ones

The kernel adds and multiplies rationals, sums of roots and enclosures by forms that Lean's kernel computes in few steps. In this file we
prove that each of them gives exactly what the plain form gives, for every argument. The forms for integers and rationals themselves are
proved equal to Lean's own where they are defined, in `LeanKernel/Quick.lean`.

## Main results

* `LeanKernel.Flat.add_eq`, `LeanKernel.Flat.mul_eq`: sums and products of sums of roots.
* `LeanKernel.Surd.mul_eq`: products of exact numbers.
* `LeanKernel.Iv.times_eq`: products of enclosures.

## Tags

kernel reduction, rational arithmetic, interval arithmetic
-/

namespace LeanKernel

open Quick

namespace Flat

theorem isZero_eq (q : ℚ) : Quick.isZero q = decide (q = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact Quick.isZero_iff q

theorem insert_nil (n : ℕ) (q : ℚ) : insert n q [] = if q = 0 then [] else [(n, q)] := by simp [insert, put]

theorem insert_self (n : ℕ) (p q : ℚ) :
    insert n p [(n, q)] = if p = 0 then [(n, q)] else if p + q = 0 then [] else [(n, p + q)] := by
  simp [insert, put]

theorem add_eq (a b : Flat) : add a b = join a b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  unfold add
  split
  · next h => cases h; rfl
  · next p h k =>
    cases h; cases k
    rw [isZero_eq]; by_cases z : p = 0 <;> simp [join, insert_nil, z]
  · next p q h k =>
    cases h; cases k
    simp only [isZero_eq, radd_eq]
    by_cases z : p = 0
    · simp [join, insert_self, z]
    · by_cases w : p + q = 0 <;> simp [join, insert_self, z, w]
  · rfl

theorem mul_eq (a b : Flat) : mul a b = spread a b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  unfold mul
  split
  · next h => cases h; rfl
  · next h _ =>
    cases h
    have : ∀ l : List (ℕ × ℚ), l.foldr (fun t acc => (scale t.1 t.2 []).foldr (fun s acc => insert s.1 s.2 acc) acc) [] = [] := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih => rw [List.foldr_cons, ih]; rfl
    exact congrArg Flat.mk (this a).symm
  · next p q h k =>
    cases h; cases k
    simp only [isZero_eq, rmul_eq]
    have s : scale 1 p [(1, q)] = if p * q = 0 then [] else [(1, p * q)] := by simp [scale, tidy, told, insert_nil]
    by_cases z : p * q = 0
    · simp only [spread, List.foldr_cons, List.foldr_nil, s, z, decide_true, Bool.cond_true, if_true]
    · simp only [spread, List.foldr_cons, List.foldr_nil, s, z, decide_false, Bool.cond_false, if_false, insert_nil]
  · rfl

theorem terms_add (a b : Flat) : (a + b).terms = a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms :=
  congrArg terms (add_eq a b)

theorem terms_mul (a b : Flat) : (a * b).terms =
    a.terms.foldr (fun t acc => (scale t.1 t.2 b.terms).foldr (fun s acc => insert s.1 s.2 acc) acc) [] :=
  congrArg terms (mul_eq a b)

end Flat

theorem Surd.mul_eq (x y : Surd) : Surd.mul x y = Surd.mulIn (x.count + y.count) x y := by
  cases x <;> cases y <;> rfl

namespace Iv

/-- Where the products `l` and `u` at two corners are the least and the greatest of the four, they are the ends of `corners`. -/
theorem corners_eq {a b : Iv} {l u : ℚ}
    (hl : l = a.lo * b.lo ∨ l = a.lo * b.hi ∨ l = a.hi * b.lo ∨ l = a.hi * b.hi)
    (hu : u = a.lo * b.lo ∨ u = a.lo * b.hi ∨ u = a.hi * b.lo ∨ u = a.hi * b.hi)
    (h : (l ≤ a.lo * b.lo ∧ l ≤ a.lo * b.hi ∧ l ≤ a.hi * b.lo ∧ l ≤ a.hi * b.hi) ∧
      a.lo * b.lo ≤ u ∧ a.lo * b.hi ≤ u ∧ a.hi * b.lo ≤ u ∧ a.hi * b.hi ≤ u) : (⟨l, u⟩ : Iv) = corners a b := by
  obtain ⟨⟨l1, l2, l3, l4⟩, u1, u2, u3, u4⟩ := h
  unfold corners
  congr 1
  · apply le_antisymm
    · exact le_min (le_min l1 l2) (le_min l3 l4)
    · rcases hl with h | h | h | h <;> rw [h] <;> simp
  · apply le_antisymm
    · rcases hu with h | h | h | h <;> rw [h] <;> simp
    · exact max_le (max_le u1 u2) (max_le u3 u4)

theorem times_eq (a b : Iv) : times a b = corners a b := by
  have no : ∀ {p q : ℚ}, ratLe p q = false → q < p := fun h => not_le.1 fun k => by simp [(ratLe_iff _ _).2 k] at h
  unfold times
  simp only [rmul_eq]
  cases ha : ratLe a.lo a.hi
  · rfl
  cases hb : ratLe b.lo b.hi
  · rfl
  replace ha := (ratLe_iff _ _).1 ha
  replace hb := (ratLe_iff _ _).1 hb
  simp only [Bool.and_true, Bool.cond_true]
  cases a0 : ratLe 0 a.lo
  · replace a0 := no a0
    cases a1 : ratLe a.hi 0
    · replace a1 := no a1
      cases b0 : ratLe 0 b.lo
      · cases b1 : ratLe b.hi 0
        · rfl
        · replace b1 := (ratLe_iff _ _).1 b1
          exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
      · replace b0 := (ratLe_iff _ _).1 b0
        exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
    · replace a1 := (ratLe_iff _ _).1 a1
      cases b0 : ratLe 0 b.lo
      · replace b0 := no b0
        cases b1 : ratLe b.hi 0
        · replace b1 := no b1
          exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
        · replace b1 := (ratLe_iff _ _).1 b1
          exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
      · replace b0 := (ratLe_iff _ _).1 b0
        exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
  · replace a0 := (ratLe_iff _ _).1 a0
    cases b0 : ratLe 0 b.lo
    · replace b0 := no b0
      cases b1 : ratLe b.hi 0
      · replace b1 := no b1
        exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
      · replace b1 := (ratLe_iff _ _).1 b1
        exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)
    · replace b0 := (ratLe_iff _ _).1 b0
      exact corners_eq (by simp) (by simp) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith)

theorem add_eq (a b : Iv) : a + b = ⟨a.lo + b.lo, a.hi + b.hi⟩ := by
  change add a b = _; rw [add, radd_eq, radd_eq]

theorem mul_eq (a b : Iv) : a * b = corners a b := times_eq a b

end Iv
end LeanKernel
