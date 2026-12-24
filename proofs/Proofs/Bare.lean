import Proofs.Meaning
import Proofs.Note
import Proofs.Points

/-!
# Reports of recipes without their notes

A note in a recipe can lower the mark of its report and changes no number in it. In this file we prove that a report
marked `rounded` is the report of the recipe without its notes, which is marked `exact` and has the same points. So the
goals about reports that are not marked `approximate` say no more than the same goals for the mark `exact` alone.

## Main statements

* `LeanKernel.Solid.report_bare`: the report of a recipe without its notes.
* `LeanKernel.Spec.volume_iff_exact`, `LeanKernel.Spec.area_iff_exact`, `LeanKernel.Spec.sameMeaning_iff_exact`:
  `Spec.volume`, `Spec.area` and `Spec.sameMeaning` are equivalent to their cases for the mark `exact`. None of the three
  goals is proved here.

## Tags

note, exactness, report, specification
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### A recipe without its notes -/

theorem Solid.bare_bare (s : Solid) : s.bare.bare = s.bare := by
  induction s <;> simp_all [Solid.bare]

theorem Solid.exactness_bare (s : Solid) : s.bare.exactness = .exact := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => simp only [Solid.bare, Solid.exactness, iha, ihb]; rfl
  | note n s ih => exact ih

theorem Solid.points_bare (s : Solid) : s.bare.points = s.points := by
  induction s <;> simp_all [Solid.bare, Solid.points]

theorem Solid.body_bare (s : Solid) : s.bare.body = s.body := by
  induction s <;> simp_all [Solid.bare, Solid.body]

theorem Solid.regular_bare (s : Solid) : s.bare.regular = s.regular := by
  simp only [Solid.regular, Solid.points_bare]

theorem Solid.fit_bare {s : Solid} (h : s.Fit) : s.bare.Fit := by
  induction s with
  | prim | refused => exact h
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | note n s ih => exact ih h

theorem Solid.boxed_bare {s : Solid} (h : s.Boxed) : s.bare.Boxed := by
  induction s with
  | prim | refused => exact h
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | note n s ih => exact ih h

theorem Solid.surfsOf_bare (s : Solid) : s.bare.surfsOf = s.surfsOf := by
  induction s <;> simp_all [Solid.bare, Solid.surfsOf]

theorem Solid.proper_bare {s : Solid} (h : s.Proper) : s.bare.Proper := by
  unfold Solid.Proper at *; rwa [Solid.surfsOf_bare]

theorem Solid.sides?_bare (s : Solid) : s.bare.sides? = s.sides? := by
  induction s <;> simp_all [Solid.bare, Solid.sides?]

theorem Solid.bounded_bare (s : Solid) : s.bare.bounded = s.bounded := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb | diff a b iha ihb => simp_all [Solid.bare, Solid.bounded]
  | inter a b iha ihb =>
    have h := Solid.sides?_bare (.inter a b)
    simp only [Solid.bare] at h
    simp only [Solid.bare, Solid.bounded, iha, ihb, h]
  | note n s ih => exact ih

/-! ### The mark of a boundary built without notes -/

private theorem exists_of_bind {ε α β : Type*} {x : Except ε α} {f : α → Except ε β} {b : β} (h : x.bind f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The mark is `exact` or `approximate`, and not `rounded`. -/
private def Plain (e : Exactness) : Prop := e = .exact ∨ e = .approximate

private theorem plain_ite (p : Prop) [Decidable p] : Plain (if p then .approximate else .exact) := by
  by_cases h : p
  · exact .inr (ite_eq_left h)
  · exact .inl (ite_eq_right h)

private theorem Brep.assemble_plain {tab rule asked left met} {b : Brep} (h : Brep.assemble tab rule asked left met = .ok b) :
    Plain b.exactness := by
  unfold Brep.assemble at h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain rfl := Except.ok.inj h
  exact plain_ite _

private theorem Brep.makeAs_plain {s : Solid} {b : Brep} (h : Brep.makeAs s = .ok b) : Plain b.exactness := by
  unfold Brep.makeAs at h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  exact Brep.assemble_plain h

theorem Brep.scaledBack_exactness {b c : Brep} {k : Rat} (h : b.scaledBack k = .ok c) : c.exactness = b.exactness := by
  unfold Brep.scaledBack at h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain rfl := Except.ok.inj h
  rfl

private theorem ok_of_mapError {ε ε' α : Type*} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact congrArg _ (Except.ok.inj h)

private theorem Brep.makeSized_plain {s : Solid} {b : Brep} (h : Brep.makeSized s = .ok b) : Plain b.exactness := by
  unfold Brep.makeSized at h
  cases hn : s.no with
  | some why =>
    simp only [hn] at h
    split at h <;> cases h
  | none =>
    simp only [hn] at h
    split at h
    · split at h
      · exact Brep.makeAs_plain h
      · obtain ⟨_, -, h⟩ := exists_of_bind h
        obtain ⟨c, hc, h⟩ := exists_of_bind h
        rw [Plain, Brep.scaledBack_exactness h]
        exact Brep.makeAs_plain (ok_of_mapError hc)
    · exact Brep.makeAs_plain h

private theorem Brep.makeScaled_plain {s : Solid} {b : Brep} (h : Brep.makeScaled s = .ok b) : Plain b.exactness := by
  unfold Brep.makeScaled at h
  dsimp only at h
  split at h
  · exact Brep.makeSized_plain h
  · split at h
    · rename_i c hc
      obtain rfl := Except.ok.inj h
      split at hc
      · exact Brep.makeSized_plain hc
      · cases hc
    · cases hs : Brep.makeSized s with
      | error e => rw [hs] at h; cases h
      | ok c =>
        rw [hs] at h
        obtain rfl := Except.ok.inj h
        exact .inr (by dsimp only; cases c.exactness <;> rfl)

/-! ### The report of a recipe and of the same recipe without notes -/

/-- Where the report of a recipe is not marked `approximate`, the recipe without its notes has the same report, marked
`exact`. -/
theorem Solid.report_bare {s : Solid} {r : Report} (h : s.report = .ok r) (hr : r.exactness ≠ .approximate) :
    s.bare.report = .ok { r with exactness := .exact } := by
  unfold Solid.report at h ⊢
  rw [Brep.make_eq] at h ⊢
  have hc : Brep.checked s.bare = Brep.checked s ∨ ∃ e, Brep.checked s = .error e := by
    unfold Brep.checked
    rw [Solid.no_bare, Solid.bounded_bare]
    cases s.no with
    | some e => exact .inl rfl
    | none =>
      cases s.bounded with
      | true => exact .inl rfl
      | false => exact .inr ⟨_, rfl⟩
  cases hs : Brep.checked s with
  | error e => rw [hs] at h; cases h
  | ok u =>
    rcases hc with hc | ⟨e, he⟩
    swap
    · rw [he] at hs; cases hs
    rw [hc, hs, Solid.bare_bare, Solid.exactness_bare]
    rw [hs] at h
    cases hb : Brep.makeScaled s.bare with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      change Brep.measure { b with exactness := b.exactness.min s.exactness } = .ok r at h
      change Brep.measure { b with exactness := b.exactness.min .exact } = _
      rw [Brep.measure_exactness] at h ⊢
      have hp := Brep.makeScaled_plain hb
      cases hm : b.measure with
      | error e => rw [hm] at h; cases h
      | ok q =>
        rw [hm] at h
        obtain rfl := Except.ok.inj h
        have he : b.exactness = .exact := by
          rcases hp with hp | hp
          · exact hp
          · refine absurd ?_ hr
            change b.exactness.min s.exactness = .approximate
            rw [hp]; cases s.exactness <;> rfl
        rw [he]; rfl

/-! ### The goals, for the mark `exact` alone -/

/-- `Spec.volume` holds if it holds for reports marked `exact`. -/
theorem Spec.volume_iff_exact : Spec.volume ↔ ∀ (s : Solid) (r : Report), s.Fit → s.Proper → s.Boxed →
    Bornology.IsBounded s.points → s.report = .ok r → r.exactness = .exact →
      0 ≤ r.volume.val ∧ MeasureTheory.volume s.regular = ENNReal.ofReal r.volume.val := by
  constructor
  · intro h s r hf hp hb hd hr he
    exact h s r hf hp hb hd hr (by rw [he]; decide)
  · intro h s r hf hp hb hd hr he
    have := h s.bare _ (Solid.fit_bare hf) (Solid.proper_bare hp) (Solid.boxed_bare hb)
      (by rwa [Solid.points_bare]) (Solid.report_bare hr he) rfl
    rwa [Solid.regular_bare] at this

/-- `Spec.area` holds if it holds for reports marked `exact`. -/
theorem Spec.area_iff_exact : Spec.area ↔ ∀ (s : Solid) (r : Report) (a : Val), s.Fit → s.Proper → s.Boxed →
    Bornology.IsBounded s.points → s.report = .ok r → r.exactness = .exact → r.area = some a →
      0 ≤ a.val ∧ μHE[2] (frontier s.regular) = ENNReal.ofReal a.val := by
  constructor
  · intro h s r a hf hp hb hd hr he ha
    exact h s r a hf hp hb hd hr (by rw [he]; decide) ha
  · intro h s r a hf hp hb hd hr he ha
    have := h s.bare _ a (Solid.fit_bare hf) (Solid.proper_bare hp) (Solid.boxed_bare hb)
      (by rwa [Solid.points_bare]) (Solid.report_bare hr he) rfl ha
    rwa [Solid.regular_bare] at this

/-- `Spec.sameMeaning` holds if it holds for reports marked `exact`. -/
theorem Spec.sameMeaning_iff_exact : Spec.sameMeaning ↔ ∀ (s t : Solid) (r r' : Report),
    s.Fit → s.Proper → s.Boxed → Bornology.IsBounded s.points →
    t.Fit → t.Proper → t.Boxed → Bornology.IsBounded t.points →
    s.report = .ok r → t.report = .ok r' → r.exactness = .exact → r'.exactness = .exact →
    s.regular = t.regular →
    r.volume.val = r'.volume.val ∧ ∀ a a' : Val, r.area = some a → r'.area = some a' → a.val = a'.val := by
  constructor
  · intro h s t r r' hf hp hb hd kf kp kb kd hr kr he ke e
    exact h s t r r' hf hp hb hd kf kp kb kd hr kr (by rw [he]; decide) (by rw [ke]; decide) e
  · intro h s t r r' hf hp hb hd kf kp kb kd hr kr he ke e
    exact h s.bare t.bare { r with exactness := .exact } { r' with exactness := .exact } (Solid.fit_bare hf)
      (Solid.proper_bare hp) (Solid.boxed_bare hb) (by rwa [Solid.points_bare]) (Solid.fit_bare kf)
      (Solid.proper_bare kp) (Solid.boxed_bare kb) (by rwa [Solid.points_bare]) (Solid.report_bare hr he)
      (Solid.report_bare kr ke) rfl rfl (by rwa [Solid.regular_bare, Solid.regular_bare])

end LeanKernel
