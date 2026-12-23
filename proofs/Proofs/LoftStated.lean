import LeanKernel.LoftStated
import Proofs.LoftNatural
import Proofs.WellFormed

/-!
# The word "guaranteed" for the volume of a loft

In this file we prove that `Loft.stated` says of the volume of a loft that it is guaranteed only where the theorems on lofts
through untilted outlines of lines and arcs apply.

## Main definitions

* `LeanKernel.Loft.solid`: the solid with a straight skin, or with a smooth one that is free at both ends.

## Main statements

* `LeanKernel.Loft.stated_spec`: where `Loft.stated` says "guaranteed", closed curves trace the outlines, and the volume of the
solid between them is no further from the number that is written than what is written after the ±.
* `LeanKernel.Loft.exact_of_proved`: it says so without "as rounded" only where no outline is marked as rounded.

## Tags

loft, volume, label
-/

namespace LeanKernel.Loft

/-! ### The word -/

/-- What `standing` has checked where it names no reason. -/
theorem standing_spec {l : List Outline} {below above : End} (h : (standing l below above).why? = none) :
    below = .free ∧ above = .free ∧ (∀ s ∈ l, s.tilt = none) ∧
      ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, Spec.legFit g := by
  unfold standing at h
  split at h
  swap
  · cases h
  split_ifs at h with c2 c3 c4 <;> try cases h
  have tilt : ∀ s ∈ l, s.tilt = none := fun s m => by
    by_contra q
    exact c2 (List.any_eq_true.2 ⟨s, m, Option.isSome_iff_ne_none.2 q⟩)
  have fits : ∀ s ∈ l, s.fits = true := by simpa using c4
  refine ⟨rfl, rfl, tilt, fun s m => ?_⟩
  have := fits s m
  simp only [Outline.fits, Bool.and_eq_true, Surd.fits_iff, List.all_eq_true] at this
  refine ⟨this.1.1, this.1.2, fun g mg => ?_⟩
  have := this.2 g mg
  cases g with
  | «to» p =>
    simp only [Bool.and_eq_true, Surd.fits_iff] at this
    exact this
  | arc c w p =>
    simp only [Bool.and_eq_true, Surd.fits_iff] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  | bend => cases this

/-- Where `Loft.stated` names no reason against it, the loft is one that the theorems on untilted outlines of lines and arcs are
about. -/
theorem given_of_stated {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {s : Stated}
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) : Spec.Given l skin matching s.loft := by
  unfold stated at h
  cases e : through l skin matching below above with
  | error => rw [e] at h; cases h
  | ok t =>
    rw [e] at h
    cases h
    obtain ⟨rfl, rfl, tilt, fit⟩ := standing_spec w
    exact ⟨tilt, fit, e⟩

/-- The solid between the outlines `c`, with a straight skin, or with a smooth one that is free at both ends. -/
def solid (t : Loft) : Skin → (ℕ → ℕ → Piece) → Set R3
  | .straight => t.body
  | .smooth => t.smoothBody

/-- Where `Loft.stated` names no reason against it, closed curves trace the outlines as they are given, and the volume of the
solid between them with the skin that was asked for is finite and no further from the number that is written than what is written
after the ±. -/
theorem stated_spec {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {s : Stated}
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) :
    ∃ c, s.loft.Fits c ∧ Traces s.loft.around c l ∧ MeasureTheory.volume (s.loft.solid skin c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (s.loft.solid skin c) - (s.bounds.shown.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ)| ≤
        (s.bounds.shown.2.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ) := by
  have g := given_of_stated h w
  cases skin with
  | straight => exact volume_shown ⟨g.flat, g.fit, g.made⟩
  | smooth => exact smooth_shown ⟨g.flat, g.fit, g.made⟩

theorem min_exact : ∀ a b : Exactness, a.min b = .exact → a = .exact ∧ b = .exact
  | .exact, .exact, _ => ⟨rfl, rfl⟩
  | .exact, .rounded, h | .exact, .approximate, h | .rounded, .exact, h | .rounded, .rounded, h | .rounded, .approximate, h
  | .approximate, .exact, h | .approximate, .rounded, h | .approximate, .approximate, h => nomatch h

/-- `Loft.standing` says `proved` only where no outline is marked as less than exact. -/
theorem exact_of_proved {l : List Outline} {below above : End} (h : standing l below above = .proved) :
    ∀ s ∈ l, s.mark = .exact := by
  have fold : ∀ (l : List Outline) (m : Exactness), l.foldl (fun m s => m.min s.mark) m = .exact → m = .exact ∧ ∀ s ∈ l,
      s.mark = .exact := by
    intro l
    induction l with
    | nil => intro m h; exact ⟨h, by simp⟩
    | cons a l ih =>
      intro m h
      obtain ⟨h1, h2⟩ := ih _ h
      have := min_exact _ _ h1
      exact ⟨this.1, List.forall_mem_cons.2 ⟨this.2, h2⟩⟩
  unfold standing at h
  split at h
  swap
  · cases h
  split_ifs at h
  split at h
  · rename_i e
    exact (fold l _ e).2
  · cases h
  · cases h

end LeanKernel.Loft
