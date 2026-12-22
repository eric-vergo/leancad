import Proofs.Bounds
import Proofs.Closed

/-!
# Tests that a number, a surface or a measure is well formed

Nearly every theorem about the kernel asks that the numbers it is about are well formed: `Surd.Fit`, `Surf.Fit`,
`Solid.Fit` and `Val.Fit`. The kernel tests this where a report or a sign rests on it. This file proves that each of its
tests decides exactly that property.

## Main statements

* `LeanKernel.Surd.sign_pos_iff`, `sign_neg_iff`, `sign_nonneg_iff`, `sign_nonpos_iff`: a test of the sign of a
  well-formed number is the comparison of its value with zero.
* `LeanKernel.Surd.fits_iff`, `LeanKernel.Surf.fits_iff`, `LeanKernel.Swing.fits_iff`, `LeanKernel.Val.fits_iff`: the
  tests of a number, a surface, an integral and a measure are right.

## Tags

well formed, square root, surface, measure, decision procedure
-/

namespace LeanKernel

/-! ### The sign of a number as a comparison of real numbers -/

namespace Surd

variable {x : Surd}

/-- The sign of a well-formed number is `-1`, `0` or `1` as its value is below, at or above zero. -/
theorem sign_cases (h : x.Fit) : (x.sign = -1 ∧ x.val < 0) ∨ (x.sign = 0 ∧ x.val = 0) ∨ (x.sign = 1 ∧ 0 < x.val) := by
  rw [sign_spec h]
  rcases lt_trichotomy x.val 0 with n | z | p
  · exact .inl ⟨by simp [sign_neg n], n⟩
  · exact .inr (.inl ⟨by simp [z], z⟩)
  · exact .inr (.inr ⟨by simp [sign_pos p], p⟩)

theorem sign_pos_iff (h : x.Fit) : 0 < x.sign ↔ 0 < x.val := by
  rcases sign_cases h with ⟨s, v⟩ | ⟨s, v⟩ | ⟨s, v⟩ <;> rw [s] <;> simp [v, v.not_gt]

theorem sign_neg_iff (h : x.Fit) : x.sign < 0 ↔ x.val < 0 := by
  rcases sign_cases h with ⟨s, v⟩ | ⟨s, v⟩ | ⟨s, v⟩ <;> rw [s] <;> simp [v, v.not_gt]

theorem sign_nonneg_iff (h : x.Fit) : 0 ≤ x.sign ↔ 0 ≤ x.val := by
  rw [← not_lt, ← not_lt, sign_neg_iff h]

theorem sign_nonpos_iff (h : x.Fit) : x.sign ≤ 0 ↔ x.val ≤ 0 := by
  rw [← not_lt, ← not_lt, sign_pos_iff h]

/-! ### The tests -/

/-- `rootList` lists the numbers in `roots`. -/
theorem mem_rootList {g : Surd} : ∀ {x : Surd}, g ∈ x.rootList ↔ g ∈ x.roots
  | flat _ => by simp [rootList, roots]
  | ext a b r => by
    simp only [rootList, roots, List.mem_cons, List.mem_append, Finset.mem_insert, Finset.mem_union,
      mem_rootList (x := a), mem_rootList (x := b), mem_rootList (x := r)]

/-- `Surd.fits` holds for a number just when it is well formed. -/
theorem fits_iff : ∀ {x : Surd}, x.fits = true ↔ x.Fit
  | flat x => by simp [fits, Fit, Flat.Fit]
  | ext a b r => by
    simp only [fits, Fit, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_append, Finset.mem_union,
      fits_iff (x := a), fits_iff (x := b), fits_iff (x := r), mem_rootList]
    constructor
    · rintro ⟨⟨⟨⟨ha, hb⟩, hr⟩, p⟩, o⟩
      exact ⟨ha, hb, hr, (sign_pos_iff hr).1 p, o⟩
    · rintro ⟨ha, hb, hr, p, o⟩
      exact ⟨⟨⟨⟨ha, hb⟩, hr⟩, (sign_pos_iff hr).2 p⟩, o⟩

end Surd

/-- `V3.fits` holds for a point just when its coordinates are well formed. -/
theorem V3.fits_iff {a : P3} : V3.fits a = true ↔ V3.Fit a := by
  simp [V3.fits, V3.Fit, Surd.fits_iff, and_assoc]

/-- `Conic.fits` holds for a conic just when its coefficients are well formed. -/
theorem Conic.fits_iff {q : Conic} : q.fits = true ↔ q.Fit := by
  simp [Conic.fits, Conic.Fit, Surd.fits_iff, and_assoc]

/-- `Surf.fits` holds for a surface just when its numbers are well formed. -/
theorem Surf.fits_iff {f : Surf} : f.fits = true ↔ f.Fit := by
  cases f <;> simp [Surf.fits, Surf.Fit, V3.fits_iff, Conic.fits_iff, Surd.fits_iff, and_assoc]

/-- `Swing.fits` holds for an integral just when it is well formed. -/
theorem Swing.fits_iff {x : Swing} : x.fits = true ↔ x.Fit := by
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have neg : (-1 : Surd).Fit := (Surd.neg_fit one).1
  have v1 : (1 : Surd).val = 1 := Val.val_one
  have vn : (-1 : Surd).val = -1 := by rw [Surd.val_neg, v1]
  simp only [Swing.fits, Swing.Fit, Bool.and_eq_true, Surd.fits_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hl⟩, hh⟩, a⟩, b⟩, c⟩, w⟩
    rw [Surd.le_spec neg hl, vn] at a
    rw [Surd.le_spec hl hh] at b
    rw [Surd.le_spec hh one, v1] at c
    refine ⟨hp, hq, hr, hl, hh, a, b, c, fun k e => ?_⟩
    rw [e] at w
    simp only [Bool.and_eq_true, Surd.fits_iff] at w
    exact ⟨w.1, by have := (Surd.lt_spec one w.1).1 w.2; rwa [v1] at this⟩
  · rintro ⟨hp, hq, hr, hl, hh, a, b, c, w⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hl⟩, hh⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rwa [Surd.le_spec neg hl, vn]
    · rwa [Surd.le_spec hl hh]
    · rwa [Surd.le_spec hh one, v1]
    · split
      · next k e =>
        have := w k e
        simp only [Bool.and_eq_true, Surd.fits_iff]
        exact ⟨this.1, (Surd.lt_spec one this.1).2 (by rw [v1]; exact this.2)⟩
      · rfl

/-- `Val.fits` holds for a measure just when it is well formed. -/
theorem Val.fits_iff {v : Val} : v.fits = true ↔ v.Fit := by
  simp only [Val.fits, Val.Fit, Val.Mono.Fit, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff, Surd.fits_iff,
    Swing.fits_iff, and_assoc]
  refine forall₂_congr fun t _ => and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun x _ => ?_
  exact and_congr_right fun h => Surd.sign_nonneg_iff h

/-- Either side of the test of a number can hold: `√2` is well formed, and `√(-1)`, written by hand, is not. -/
example : (Surd.ext 0 1 2).fits = true ∧ (Surd.ext 0 1 (-1)).fits = false := by decide +kernel

end LeanKernel
