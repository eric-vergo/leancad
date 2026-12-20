import Proofs.Space

/-!
# Notes on parts of a recipe

A note (`Note`) rides along a part of a recipe, `Solid.note n s`, as Lean's `Expr.mdata` rides along a term: it
carries a mark of how exact the numbers of the part are, and tags, and the meaning of the part ignores it. In this file
we state that a note changes no point and nothing that the kernel computes from the points, and that the boundary and
the report change only in their mark, which is the least of how the boundary was found and of every mark in the recipe.

## Main statements

* `LeanKernel.Spec.exactnessOrder`: the marks are ordered `approximate < rounded < exact`, and `Exactness.min` is the
  lesser of two.
* `LeanKernel.Spec.notePoints`: a note changes no point, in space, in coordinates or regularized.
* `LeanKernel.Spec.noteSeen`: the kernel's queries and the conditions on a recipe see through a note.
* `LeanKernel.Spec.noteMake`: a note changes the boundary and the report in their mark alone.
* `LeanKernel.Spec.noteExact`: a note whose mark is `exact`, such as one that only gives tags, changes neither.
* `LeanKernel.Spec.reportMark`: a report is no more exact than any note in its recipe.

## Tags

note, metadata, exactness, mark, tag
-/

namespace LeanKernel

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

/-- A note changes the boundary of a recipe and its report in their mark alone: the boundary of the recipe `s` with the
note `n` on it is that of `s`, or the same refusal, with its mark no more exact than `n.mark`, and so is the report. -/
def noteMake : Prop := ∀ (n : Note) (s : Solid),
  Brep.make (.note n s) = (Brep.make s).map (fun b => { b with exactness := b.exactness.min n.mark }) ∧
  (Solid.note n s).report = s.report.map (fun r => { r with exactness := r.exactness.min n.mark })

/-- A note whose mark is `exact`, such as one that only gives tags, changes neither the boundary nor the report. -/
def noteExact : Prop := ∀ (n : Note) (s : Solid), n.mark = .exact →
  Brep.make (.note n s) = Brep.make s ∧ (Solid.note n s).report = s.report

/-- A report is no more exact than any note in its recipe: where the kernel gives the report `r` for the recipe `s`,
its mark is at most the least mark of the notes in `s` (`Solid.exactness`). -/
def reportMark : Prop := ∀ (s : Solid) (r : Report), s.report = .ok r → r.exactness ≤ s.exactness

end Spec

end LeanKernel
