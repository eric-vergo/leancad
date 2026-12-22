import LeanKernel.Draw
import Proofs.Space

/-!
# Notes on parts of a recipe

A note (`Note`) rides along a part of a recipe, `Solid.note n s`, as Lean's `Expr.mdata` rides along a term: it
carries a mark of how exact the numbers of the part are, and tags, and the meaning of the part ignores it. In this file
we state that a note changes no point and nothing that the kernel computes from the points, and that the boundary and
the report change only in their mark, which is the least of how the boundary was found and of every mark in the recipe.

## Main statements

* `LeanKernel.Spec.exactnessOrder`: the marks are ordered `approximate < rounded < exact`, and `Exactness.min` is the
  lesser of two (`Spec.exactnessOrder_holds`, from `Exactness.min_comm`, `Exactness.min_assoc`,
  `Exactness.min_exact`, `Exactness.min_le_left` and the others below).
* `LeanKernel.Spec.notePoints`: a note changes no point, in space, in coordinates or regularized
  (`Solid.points_note`, `Solid.body_note`, `Solid.regular_note`).
* `LeanKernel.Spec.noteSeen`: the kernel's queries and the conditions on a recipe see through a note (`Solid.no_note`,
  `Solid.holds_note`, `Solid.fit_note` and the others below).
* `LeanKernel.Spec.noteDrawn`: a note changes neither the picture of a recipe nor the bounds on its volume
  (`Solid.picture_note`, `Solid.volumeBetween_note`).
* `LeanKernel.Spec.noteMake`: a note changes the boundary and the report in their mark alone (`Brep.make_note`,
  `Solid.report_note`).
* `LeanKernel.Spec.noteExact`: a note whose mark is `exact`, such as one that only gives tags, changes neither.
* `LeanKernel.Spec.reportMark`: a report is no more exact than the least mark of its recipe, `Solid.exactness`
  (`Solid.exactness_le_of_report`).
* `LeanKernel.Spec.reportNoteMarks`: a report is no more exact than any note in its recipe, on any part of it
  (`Solid.exactness_le_of_mem`, `Solid.report_le_of_mem`).

Each statement is proved here, as `Spec.notePoints_holds` and so on.

## Tags

note, metadata, exactness, mark, tag
-/

namespace LeanKernel

/-- The notes in the recipe `s`, on every part of it, also on a part that turns out not to matter, the outermost
first. -/
def Solid.notes : Solid → List Note
  | .prim .. | .refused _ => []
  | .union a b | .inter a b | .diff a b => a.notes ++ b.notes
  | .note n s => n :: s.notes

namespace Spec

/-- The marks are ordered from the least exact up, `approximate < rounded < exact`, and the order is linear: reflexive,
transitive, antisymmetric and total. `Exactness.min` is the lesser of two marks: it is commutative and associative,
`exact` changes nothing, it is below each of the two, and a mark below both is below it. -/
def exactnessOrder : Prop :=
  Exactness.approximate < .rounded ∧ Exactness.rounded < .exact ∧
  (∀ a : Exactness, a ≤ a) ∧ (∀ a b c : Exactness, a ≤ b → b ≤ c → a ≤ c) ∧
  (∀ a b : Exactness, a ≤ b → b ≤ a → a = b) ∧ (∀ a b : Exactness, a ≤ b ∨ b ≤ a) ∧
  (∀ a b : Exactness, a.min b = b.min a) ∧ (∀ a b c : Exactness, (a.min b).min c = a.min (b.min c)) ∧
  (∀ a : Exactness, a.min .exact = a) ∧ (∀ a b : Exactness, a.min b ≤ a) ∧
  (∀ a b c : Exactness, c ≤ a.min b ↔ c ≤ a ∧ c ≤ b)

/-- A note changes no point: the recipe `s` with the note `n` on it has the point set of `s`, its point set in
coordinates and its regularized point set. -/
def notePoints : Prop := ∀ (n : Note) (s : Solid),
  (Solid.note n s).points = s.points ∧ (Solid.note n s).body = s.body ∧ (Solid.note n s).regular = s.regular

/-- The kernel sees through a note: the reason against the recipe `s` with the note `n` on it, its surfaces, its box,
the boxes of its parts and the kernel's test of a point are those of `s`, and it is boxed (`Solid.Boxed`), fit, proper
and tame just when `s` is. -/
def noteSeen : Prop := ∀ (n : Note) (s : Solid) (p : P3),
  (Solid.note n s).no = s.no ∧ (Solid.note n s).surfsOf = s.surfsOf ∧ (Solid.note n s).extent = s.extent ∧
  (Solid.note n s).boxes = s.boxes ∧ (Solid.note n s).holds p = s.holds p ∧ ((Solid.note n s).Boxed ↔ s.Boxed) ∧
  ((Solid.note n s).Fit ↔ s.Fit) ∧ ((Solid.note n s).Proper ↔ s.Proper) ∧ ((Solid.note n s).Tame ↔ s.Tame)

/-- A note changes neither the picture of a recipe nor the bounds on its volume: the recipe `s` with the note `n` on it
is drawn as `s` is, along any way and at any size (`Solid.picture`), and gets the bounds on its volume that `s` gets,
at any depth (`Solid.volumeBetween`), or none where `s` gets none. -/
def noteDrawn : Prop := ∀ (n : Note) (s : Solid) (way : P3) (size depth : Nat),
  (Solid.note n s).picture way size = s.picture way size ∧
    (Solid.note n s).volumeBetween depth = s.volumeBetween depth

/-- A note changes the boundary of a recipe and its report in their mark alone: the boundary of the recipe `s` with the
note `n` on it is that of `s`, or the same refusal, with its mark no more exact than `n.mark`, and so is the report. -/
def noteMake : Prop := ∀ (n : Note) (s : Solid),
  Brep.make (.note n s) = (Brep.make s).map (fun b => { b with exactness := b.exactness.min n.mark }) ∧
  (Solid.note n s).report = s.report.map (fun r => { r with exactness := r.exactness.min n.mark })

/-- A note whose mark is `exact`, such as one that only gives tags, changes neither the boundary nor the report. -/
def noteExact : Prop := ∀ (n : Note) (s : Solid), n.mark = .exact →
  Brep.make (.note n s) = Brep.make s ∧ (Solid.note n s).report = s.report

/-- A report is no more exact than the least mark of its recipe: where the kernel gives the report `r` for the
recipe `s`, its mark is at most `Solid.exactness s`. -/
def reportMark : Prop := ∀ (s : Solid) (r : Report), s.report = .ok r → r.exactness ≤ s.exactness

/-- A report is no more exact than any note in its recipe: where the kernel gives the report `r` for the recipe `s`,
its mark is at most the mark of each note on any part of `s` (`Solid.notes`), also on a part that turns out not to
matter. -/
def reportNoteMarks : Prop :=
  ∀ (s : Solid) (r : Report) (n : Note), s.report = .ok r → n ∈ s.notes → r.exactness ≤ n.mark

end Spec

/-! ### Marks -/

namespace Exactness

theorem le_def {a b : Exactness} : a ≤ b ↔ a.min b = a := Iff.rfl

theorem lt_iff {a b : Exactness} : a < b ↔ a ≤ b ∧ ¬b ≤ a := Iff.rfl

theorem min_comm (a b : Exactness) : a.min b = b.min a := by cases a <;> cases b <;> rfl

theorem min_assoc (a b c : Exactness) : (a.min b).min c = a.min (b.min c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem min_exact (a : Exactness) : a.min .exact = a := by cases a <;> rfl

@[simp] theorem exact_min (a : Exactness) : Exactness.exact.min a = a := by cases a <;> rfl

theorem le_refl (a : Exactness) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : Exactness} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : Exactness} : a ≤ b → b ≤ a → a = b := by cases a <;> cases b <;> decide

theorem le_total (a b : Exactness) : a ≤ b ∨ b ≤ a := by cases a <;> cases b <;> decide

theorem min_le_left (a b : Exactness) : a.min b ≤ a := by cases a <;> cases b <;> decide

theorem min_le_right (a b : Exactness) : a.min b ≤ b := by cases a <;> cases b <;> decide

theorem le_min_iff {a b c : Exactness} : c ≤ a.min b ↔ c ≤ a ∧ c ≤ b := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_exact (a : Exactness) : a ≤ .exact := min_exact a

end Exactness

theorem Spec.exactnessOrder_holds : Spec.exactnessOrder :=
  ⟨by decide, by decide, Exactness.le_refl, fun _ _ _ => Exactness.le_trans, fun _ _ => Exactness.le_antisymm,
    Exactness.le_total, Exactness.min_comm, Exactness.min_assoc, Exactness.min_exact, Exactness.min_le_left,
    fun _ _ _ => Exactness.le_min_iff⟩

/-! ### Points and queries -/

namespace Solid

variable (n : Note) (s : Solid)

@[simp] theorem points_note : (note n s).points = s.points := rfl

@[simp] theorem body_note : (note n s).body = s.body := rfl

@[simp] theorem regular_note : (note n s).regular = s.regular := rfl

@[simp] theorem no_note : (note n s).no = s.no := rfl

@[simp] theorem surfsOf_note : (note n s).surfsOf = s.surfsOf := rfl

@[simp] theorem extent_note : (note n s).extent = s.extent := rfl

@[simp] theorem boxes_note : (note n s).boxes = s.boxes := rfl

@[simp] theorem holds_note (p : P3) : (note n s).holds p = s.holds p := rfl

@[simp] theorem boxed_note : (note n s).Boxed ↔ s.Boxed := Iff.rfl

@[simp] theorem fit_note : (note n s).Fit ↔ s.Fit := Iff.rfl

@[simp] theorem proper_note : (note n s).Proper ↔ s.Proper := Iff.rfl

@[simp] theorem tame_note : (note n s).Tame ↔ s.Tame := Iff.rfl

@[simp] theorem exactness_note : (note n s).exactness = n.mark.min s.exactness := rfl

@[simp] theorem bare_note : (note n s).bare = s.bare := rfl

end Solid

theorem Spec.notePoints_holds : Spec.notePoints := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem Spec.noteSeen_holds : Spec.noteSeen := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, .rfl, .rfl, .rfl, .rfl⟩

/-! ### Pictures and bounds -/

@[simp] theorem Solid.picture_note (n : Note) (s : Solid) (way : P3) (size : Nat) :
    (note n s).picture way size = s.picture way size := rfl

@[simp] theorem Solid.bounds_note (fine : Rat) (k : Nat) (n : Note) (s : Solid) (b : Box) :
    (note n s).bounds fine k b = s.bounds fine k b := by
  rw [Solid.bounds, Solid.bounds, Solid.allOver]

@[simp] theorem Solid.volumeBetweenUnchecked_note (n : Note) (s : Solid) (k : Nat) :
    (note n s).volumeBetweenUnchecked k = s.volumeBetweenUnchecked k := by
  simp only [Solid.volumeBetweenUnchecked, Solid.extent_note, Solid.bounds_note]

@[simp] theorem Solid.volumeBetween_note (n : Note) (s : Solid) (k : Nat) :
    (note n s).volumeBetween k = s.volumeBetween k := by
  simp only [Solid.volumeBetween, Solid.no_note, Solid.volumeBetweenUnchecked_note]

theorem Spec.noteDrawn_holds : Spec.noteDrawn := fun n s way size depth =>
  ⟨Solid.picture_note n s way size, Solid.volumeBetween_note n s depth⟩

/-! ### Boundaries and reports -/

/-- The boundary of a part, built without the test that it has an end, is that of the part without its notes, marked no
more exact than any of them. -/
theorem Brep.makeUnbounded_eq (s : Solid) :
    Brep.makeUnbounded s =
      (Brep.makeScaled s.bare).map fun b => { b with exactness := b.exactness.min s.exactness } := by
  unfold Brep.makeUnbounded
  cases Brep.makeScaled s.bare <;> rfl

/-- The boundary of a recipe is that of the recipe without its notes, marked no more exact than any of them, where the
recipe passes the kernel's checks (`Brep.checked`), and the refusal of those checks otherwise. -/
theorem Brep.make_eq (s : Solid) :
    Brep.make s = (Brep.checked s).bind fun _ =>
      (Brep.makeScaled s.bare).map fun b => { b with exactness := b.exactness.min s.exactness } := by
  rw [← Brep.makeUnbounded_eq]
  rfl

/-- A note changes neither the reason a recipe is refused nor whether it is shown to have an end. -/
@[simp] theorem Brep.checked_note (n : Note) (s : Solid) : Brep.checked (.note n s) = Brep.checked s := rfl

theorem Brep.makeUnbounded_note (n : Note) (s : Solid) :
    Brep.makeUnbounded (.note n s) =
      (Brep.makeUnbounded s).map fun b => { b with exactness := b.exactness.min n.mark } := by
  rw [Brep.makeUnbounded_eq, Brep.makeUnbounded_eq, Solid.bare_note, Solid.exactness_note]
  cases Brep.makeScaled s.bare with
  | error => rfl
  | ok b =>
    change Except.ok _ = Except.ok _
    dsimp only
    rw [Exactness.min_assoc, Exactness.min_comm s.exactness]

theorem Brep.make_note (n : Note) (s : Solid) :
    Brep.make (.note n s) = (Brep.make s).map fun b => { b with exactness := b.exactness.min n.mark } := by
  change (Brep.checked (.note n s)).bind (fun _ => Brep.makeUnbounded (.note n s)) =
    ((Brep.checked s).bind fun _ => Brep.makeUnbounded s).map _
  rw [Brep.checked_note, Brep.makeUnbounded_note]
  cases Brep.checked s <;> rfl

/-- Measuring a boundary copies its mark into the report, and reads nothing else of it. -/
theorem Brep.measure_exactness (b : Brep) (e : Exactness) :
    ({ b with exactness := e } : Brep).measure = b.measure.map fun r => { r with exactness := e } := by
  have hc : ({ b with exactness := e } : Brep).closed = b.closed := rfl
  have hf : ({ b with exactness := e } : Brep).faces = b.faces := rfl
  have hv : ∀ f, ({ b with exactness := e } : Brep).vertices f = b.vertices f := fun _ => rfl
  simp only [Brep.measure, hc, hf, hv]
  cases b.closed <;> cases b.faces <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, bind, Except.bind, Except.map,
      pure, Except.pure] <;>
    split <;> simp_all
  split <;> rfl

/-- A report has the mark of the boundary it measures. -/
theorem Brep.exactness_of_measure {b : Brep} {r : Report} (h : b.measure = .ok r) : r.exactness = b.exactness := by
  have k : b.measure = b.measure.map fun r => { r with exactness := b.exactness } :=
    Brep.measure_exactness b b.exactness
  rw [h] at k
  have := congrArg (fun x => x.toOption.map Report.exactness) k
  simpa [Except.map, Except.toOption] using this

theorem Solid.report_note (n : Note) (s : Solid) :
    (note n s).report = s.report.map fun r => { r with exactness := r.exactness.min n.mark } := by
  unfold Solid.report
  rw [Brep.make_note]
  cases Brep.make s with
  | error => rfl
  | ok b =>
    change Brep.measure { b with exactness := b.exactness.min n.mark } = (b.measure).map _
    rw [Brep.measure_exactness]
    cases hm : b.measure with
    | error => rfl
    | ok r =>
      change Except.ok _ = Except.ok _
      dsimp only
      rw [Brep.exactness_of_measure hm]

theorem Spec.noteMake_holds : Spec.noteMake := fun n s => ⟨Brep.make_note n s, Solid.report_note n s⟩

theorem Spec.noteExact_holds : Spec.noteExact := fun n s h => by
  have e : ∀ x : Exactness, x.min n.mark = x := fun x => by rw [h]; exact Exactness.min_exact x
  refine ⟨?_, ?_⟩
  · rw [Brep.make_note]; cases Brep.make s <;> simp [Except.map, e]
  · rw [Solid.report_note]; cases s.report <;> simp [Except.map, e]

theorem Solid.exactness_le_of_report {s : Solid} {r : Report} (h : s.report = .ok r) :
    r.exactness ≤ s.exactness := by
  unfold Solid.report Brep.make at h
  cases hc : Brep.checked s with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc, Brep.makeUnbounded_eq] at h
    cases hb : Brep.makeScaled s.bare with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      change Brep.measure { b with exactness := b.exactness.min s.exactness } = .ok r at h
      rw [Brep.exactness_of_measure h]
      exact Exactness.min_le_right _ _

theorem Spec.reportMark_holds : Spec.reportMark := fun _ _ h => Solid.exactness_le_of_report h

/-- The least mark of a recipe is no more exact than any note in it. -/
theorem Solid.exactness_le_of_mem {s : Solid} {n : Note} (h : n ∈ s.notes) : s.exactness ≤ n.mark := by
  induction s with
  | prim => cases h
  | refused => cases h
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    rcases List.mem_append.mp h with h | h
    · exact Exactness.le_trans (Exactness.min_le_left _ _) (iha h)
    · exact Exactness.le_trans (Exactness.min_le_right _ _) (ihb h)
  | note m s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Exactness.min_le_left _ _
    · exact Exactness.le_trans (Exactness.min_le_right _ _) (ih h)

/-- A report is no more exact than any note in its recipe. -/
theorem Solid.report_le_of_mem {s : Solid} {r : Report} {n : Note} (h : s.report = .ok r) (hn : n ∈ s.notes) :
    r.exactness ≤ n.mark :=
  Exactness.le_trans (exactness_le_of_report h) (exactness_le_of_mem hn)

theorem Spec.reportNoteMarks_holds : Spec.reportNoteMarks := fun _ _ _ h hn => Solid.report_le_of_mem h hn

end LeanKernel
