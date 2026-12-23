import LeanKernel.LoftStated
import Proofs.LoftTraced
import Proofs.WellFormed

/-!
# The word "guaranteed" for the volume of a loft

In this file we prove that `Loft.stated` says of the volume of a loft that it is guaranteed only where the theorem on lofts
through outlines of straight sides applies.

## Main statements

* `LeanKernel.Loft.through_two`: through two outlines a smooth skin that is free at both ends is the straight one.
* `LeanKernel.Loft.stated_spec`: where `Loft.stated` says "guaranteed", closed curves trace the outlines, and the volume of the
solid between them is no further from the number that is written than what is written after the ±.
* `LeanKernel.Loft.exact_of_proved`: it says so without "as rounded" only where no outline is marked as rounded.

## Tags

loft, volume, label
-/

namespace LeanKernel.Loft

/-! ### Two outlines -/

theorem bends_two {z : Array ℚ} (h : z.size = 2) (y : Array ℚ) : bends z y none none = #[0, 0] := by
  unfold bends
  simp [h, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run, Array.replicate_succ]
  rfl

/-- With two outlines the weights of a smooth skin that is free at both ends are those of the straight one. -/
theorem weigh_two {z : Array ℚ} (h : z.size = 2) (n : ℕ) : weigh z n .smooth none none = weigh z n .straight none none := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, z = #[a, b] := by
    obtain ⟨l⟩ := z
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h
    exact ⟨a, b, rfl⟩
  unfold weigh
  have e : ∀ y : Array ℚ, spline #[a, b] y none none = #[#[y[0]!, y[1]! - y[0]!, 0, 0]] := fun y => by
    unfold spline; rw [bends_two (by simp)]; simp [show Array.range 1 = #[0] from rfl]
  simp [show (Skin.smooth == Skin.straight) = false from rfl, show (Skin.straight == Skin.straight) = true from rfl, e]

theorem held_free (l : Array Span) (p : Option Plane) (k : ℤ) (h s : ℚ) (i : ℕ) : End.free.held l p k h s i = .ok (none, #[]) :=
  rfl

theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : ((.ok a : Res α) >>= f) = f a := rfl

/-- Through two outlines a smooth skin that is free at both ends is the straight one. -/
theorem through_two {l : List Outline} (h : l.length = 2) (matching : Matching) :
    through l .smooth matching .free .free = through l .straight matching .free .free := by
  have o : orderly l.toArray .smooth .free .free = orderly l.toArray .straight .free .free := rfl
  unfold through
  rw [o]
  refine congrArg _ (bind_congr fun k => ?_)
  dsimp only
  refine bind_congr fun planes => bind_congr fun traced => bind_congr fun real => ?_
  simp only [held_free, ok_bind]
  have e : ∀ n, layered (l.toArray.map (·.height)) n .smooth none none = layered
      (l.toArray.map (·.height)) n .straight none none :=
    fun n => by unfold layered; rw [weigh_two (by simpa using h)]
  rw [e]

/-! ### The word -/

/-- What `standing` has checked where it names no reason. -/
theorem standing_spec {l : List Outline} {skin : Skin} {below above : End} (h : (standing l skin below above).why? = none) :
    below = .free ∧ above = .free ∧ (skin = .straight ∨ l.length = 2) ∧ (∀ s ∈ l, s.tilt = none) ∧ (∀ s ∈ l, s.Polygonal) ∧
      ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, Spec.legFit g := by
  unfold standing at h
  split at h
  swap
  · cases h
  split_ifs at h with c1 c2 c3 c4 <;> try cases h
  have tilt : ∀ s ∈ l, s.tilt = none := fun s m => by
    by_contra q
    exact c2 (List.any_eq_true.2 ⟨s, m, Option.isSome_iff_ne_none.2 q⟩)
  have fits : ∀ s ∈ l, s.fits = true := by simpa using c4
  have legs : ∀ s ∈ l, ∀ g ∈ s.legs, ∃ p, g = .to p ∧ p.1.Fit ∧ p.2.Fit := fun s m g mg => by
    have := fits s m
    simp only [Outline.fits, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 g mg
    split at this
    · rename_i p
      simp only [Bool.and_eq_true, Surd.fits_iff] at this
      exact ⟨p, rfl, this⟩
    · cases this
  refine ⟨rfl, rfl, ?_, tilt, fun s m g mg => (legs s m g mg).imp fun _ k => k.1, fun s m => ?_⟩
  · cases skin with
    | straight => exact .inl rfl
    | smooth => exact .inr (by simpa using c1)
  · have := fits s m
    simp only [Outline.fits, Bool.and_eq_true, Surd.fits_iff] at this
    refine ⟨this.1.1, this.1.2, fun g mg => ?_⟩
    obtain ⟨p, rfl, k⟩ := legs s m g mg
    exact k

/-- Where `Loft.stated` names no reason against it, the loft is one that the theorem on outlines of straight sides is about. -/
theorem straight_of_stated {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {s : Stated}
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) :
    Spec.Straight Outline.Polygonal l matching s.loft := by
  unfold stated at h
  cases e : through l skin matching below above with
  | error => rw [e] at h; cases h
  | ok t =>
    rw [e] at h
    cases h
    obtain ⟨rfl, rfl, k, tilt, poly, fit⟩ := standing_spec w
    refine ⟨tilt, poly, fit, ?_⟩
    rcases k with rfl | k
    · exact e
    · cases skin with
      | straight => exact e
      | smooth => rwa [through_two k] at e

/-- Where `Loft.stated` names no reason against it, closed curves trace the outlines as they are given, and the volume of the
solid between them is finite and no further from the number that is written than what is written after the ±. -/
theorem stated_spec {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {s : Stated}
    (h : stated l skin matching below above = .ok s) (w : s.standing.why? = none) :
    ∃ c, s.loft.Fits c ∧ Traces s.loft.around c l ∧ MeasureTheory.volume (s.loft.body c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (s.loft.body c) - (s.bounds.shown.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ)| ≤
        (s.bounds.shown.2.1 * Tight.Answer.place s.bounds.shown.2.2 : ℚ) :=
  volume_shown (straight_of_stated h w)

theorem min_exact : ∀ a b : Exactness, a.min b = .exact → a = .exact ∧ b = .exact
  | .exact, .exact, _ => ⟨rfl, rfl⟩
  | .exact, .rounded, h | .exact, .approximate, h | .rounded, .exact, h | .rounded, .rounded, h | .rounded, .approximate, h
  | .approximate, .exact, h | .approximate, .rounded, h | .approximate, .approximate, h => nomatch h

/-- `Loft.standing` says `proved` only where no outline is marked as less than exact. -/
theorem exact_of_proved {l : List Outline} {skin : Skin} {below above : End} (h : standing l skin below above = .proved) :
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
