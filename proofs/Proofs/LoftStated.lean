import LeanKernel.LoftStated
import Proofs.LoftNatural
import Proofs.WellFormed

/-!
# The word "guaranteed" for the volume of a loft

In this file we prove that `Loft.stated` says of the volume of a loft that it is guaranteed only where the theorems on lofts
through untilted outlines of lines and arcs apply.

## Main definitions

* `LeanKernel.Loft.solid`: the solid with a straight skin, or with a smooth one that is free or upright at each end.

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
theorem standing_spec {l : List Outline} {matching : Matching} {below above : End} (h : (standing l matching below above).why? = none) :
    ∃ low high, below.rest? = some low ∧ above.rest? = some high ∧ (∀ s ∈ l, s.tilt = none) ∧
      ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, Spec.legFit g := by
  unfold standing at h
  split at h
  swap
  · cases h
  rename_i low high e1 e2
  refine ⟨low, high, e1, e2, ?_⟩
  split_ifs at h with c2 c3 c4 <;> try cases h
  have tilt : ∀ s ∈ l, s.tilt = none := fun s m => by
    by_contra q
    exact c2 (List.any_eq_true.2 ⟨s, m, Option.isSome_iff_ne_none.2 q⟩)
  have fits : ∀ s ∈ l, s.fits = true := by simpa using c4
  refine ⟨tilt, fun s m => ?_⟩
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
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) :
    ∃ low high, Spec.Given l skin matching below above low high s.loft := by
  unfold stated at h
  cases e : through l skin matching below above with
  | error => rw [e] at h; cases h
  | ok t =>
    rw [e] at h
    cases h
    obtain ⟨low, high, h1, h2, tilt, fit⟩ := standing_spec w
    exact ⟨low, high, tilt, fit, h1, h2, e⟩

/-- The solid between the outlines `c`, at the heights of `l`, with a straight skin, or with a smooth one that is free or upright
at each end. -/
noncomputable def solid (t : Loft) (l : List Outline) (below above : End) : Skin → (ℕ → ℕ → Piece) → Set R3
  | .straight => t.straightBody
  | .smooth => Spec.heldSolid l below.rest?.join above.rest?.join t

/-- Where `Loft.stated` names no reason against it, closed curves trace the outlines as they are given, and the volume of the
solid between them with the skin that was asked for is finite and no further from the number that is written than what is written
after the ±. -/
theorem stated_spec {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {s : Stated}
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) :
    ∃ c, s.loft.Keeps c ∧ Traces s.loft.around c l ∧ MeasureTheory.volume (s.loft.solid l below above skin c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (s.loft.solid l below above skin c) -
          (s.bounds.shown.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ)| ≤
        (s.bounds.shown.2.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ) := by
  obtain ⟨low, high, g⟩ := given_of_stated h w
  obtain ⟨-, c, keeps, traces⟩ := g.keeps
  have inside : s.loft.Within (s.loft.solid l below above skin c) := by
    cases skin with
    | straight =>
      obtain ⟨m, st, -⟩ := from_steps g.flat g.low g.high g.made
      change s.loft.Within (s.loft.straightBody c)
      rw [← (st rfl).1.stacked_eq m c]
      exact m.within keeps
    | smooth =>
      have := Spec.heldVolume_holds l matching below above low high s.loft ⟨g.flat, g.fit, g.low, g.high, g.made⟩ c keeps
      simpa only [solid, g.low, g.high, Option.join_some] using this
  exact ⟨c, keeps, traces, inside.1, inside.shown⟩

theorem min_exact : ∀ a b : Exactness, a.min b = .exact → a = .exact ∧ b = .exact
  | .exact, .exact, _ => ⟨rfl, rfl⟩
  | .exact, .rounded, h | .exact, .approximate, h | .rounded, .exact, h | .rounded, .rounded, h | .rounded, .approximate, h
  | .approximate, .exact, h | .approximate, .rounded, h | .approximate, .approximate, h => nomatch h

theorem fold_exact : ∀ (l : List Outline) (m : Exactness), l.foldl (fun m s => m.min s.mark) m = .exact → m = .exact ∧ ∀ s ∈ l,
    s.mark = .exact
  | [], _, h => ⟨h, by simp⟩
  | _ :: l, _, h =>
    have ⟨h1, h2⟩ := fold_exact l _ h
    have h3 := min_exact _ _ h1
    ⟨h3.1, List.forall_mem_cons.2 ⟨h3.2, h2⟩⟩

/-- `Loft.standing` says `proved` only where no outline is marked as less than exact, and the matching joins the very places that it
asks for. -/
theorem exact_of_proved {l : List Outline} {matching : Matching} {below above : End}
    (h : standing l matching below above = .proved) : (∀ s ∈ l, s.mark = .exact) ∧ joinsExactly l matching = true := by
  unfold standing at h
  split at h
  swap
  · cases h
  split_ifs at h
  split at h
  · rename_i e j
    exact ⟨(fold_exact l _ e).2, j⟩
  all_goals cases h

end LeanKernel.Loft
