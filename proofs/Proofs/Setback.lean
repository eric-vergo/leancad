import LeanKernel.Setback
import Proofs.Marks

/-!
# A set-back is no more exact than what it is read from

A solid with some of its faces set back is found from the boundary of the solid: that tells which faces a pick means. In this file we
prove that its mark is no better than that of this boundary, and that a set-back of several bodies gives in the place of each either
that body, or what the set-back makes of its recipe, under the same name.

## Main definitions

* `LeanKernel.Spec.setbackOnMark`, `LeanKernel.Spec.setbackMark`: the mark of a set-back.
* `LeanKernel.Spec.setbackBody`, `LeanKernel.Spec.setbackBodies`: which bodies a set-back gives.

## Tags

set back, exactness, mark, bodies
-/

namespace LeanKernel

namespace Spec

/-- A solid with faces set back is no more exact than the boundary that the faces are found on. -/
def setbackOnMark : Prop := ∀ (s t : Solid) (b : Brep) faces d madeBy,
  Brep.make s = .ok b → s.setbackOn faces d madeBy = .ok t → t.exactness ≤ b.exactness

/-- So is one whose faces are told by the features that made them. -/
def setbackMark : Prop := ∀ (s t : Solid) (b : Brep) features d,
  Brep.make s = .ok b → s.setback features d = .ok t → t.exactness ≤ b.exactness

/-- A set-back of a body gives that body, or the set-back of its recipe under the same name, which holds no refusal. -/
def setbackBody : Prop := ∀ (x y : Body) (l : List String) (d : Surd), x.setback l d = .ok y →
  y = x ∨ ∃ s, x.solid.setbackOn [] d l = .ok s ∧ s.refusal? = none ∧ y = .of x.name s

/-- A set-back of several bodies gives in the place of each, in order, that body, or the set-back of its recipe under the same name. A
body that is not asked for stays as it is. -/
def setbackBodies : Prop := ∀ (b t : Bodies) (l only : List String) (d : Surd), b.setback l d only = .ok t →
  List.Forall₂ (fun x y => y = x ∨ (only = [] ∨ x.name ∈ only) ∧ ∃ s, x.solid.setbackOn [] d l = .ok s ∧ s.refusal? = none ∧ y = .of x.name s)
    b.list t.list

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem mapM_forall₂ {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun x y => f x = .ok y) l r
  | [], _, h => by cases h; exact .nil
  | x :: l, r, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys, hs, h⟩ := bind_eq_ok.1 h
    cases h
    exact .cons hy (mapM_forall₂ hs)

private theorem ok_withMark {s t : Solid} {m : Exactness} (h : (pure (s.withMark m) : Res Solid) = .ok t) : t.exactness ≤ m := by
  cases h
  exact Solid.withMark_le s m

theorem Spec.setbackOnMark_holds : Spec.setbackOnMark := fun s t b faces d madeBy h1 h => by
  simp only [Solid.setbackOn, h1, Res.asked_eq_ok] at h
  repeat' first
    | exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_left _ _)
    | cases h
    | obtain ⟨_, hb, h⟩ := bind_eq_ok.1 h
      first | cases hb | skip
    | split at h

theorem Spec.setbackMark_holds : Spec.setbackMark := fun s t b features d h1 h => by
  simp only [Solid.setback] at h
  repeat' first
    | exact Spec.setbackOnMark_holds s t b [] d features h1 h
    | cases h
    | split at h

theorem Spec.setbackBody_holds : Spec.setbackBody := fun x y l d h => by
  simp only [Body.setback] at h
  split at h
  · cases h; exact .inl rfl
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h; exact .inl rfl
  obtain ⟨s, hs, h⟩ := bind_eq_ok.1 h
  obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
  cases h
  have hu : s.refusal? = none ∧ u = s := by
    unfold Solid.sound at hu
    cases hr : s.refusal? with
    | some why => simp [hr] at hu
    | none => rw [hr] at hu; cases hu; exact ⟨rfl, rfl⟩
  refine .inr ⟨s, ?_, hu.1, by rw [hu.2]⟩
  cases hc : x.solid.setbackOn [] d l with
  | ok v => rw [hc] at hs; cases hs; rfl
  | error => rw [hc] at hs; cases hs

theorem Spec.setbackBodies_holds : Spec.setbackBodies := fun b t l only d h => by
  simp only [Bodies.setback, Res.asked_eq_ok] at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (List.forall₂_map_left_iff.1 (List.forall₂_map_left_iff.1 (mapM_forall₂ hr))).imp fun x y hx => ?_
  simp only [id_eq] at hx
  split at hx
  · rename_i ha
    refine (Spec.setbackBody_holds x y l d hx).imp id fun ⟨s, hs⟩ => ⟨?_, s, hs⟩
    simpa using ha
  · cases hx; exact .inl rfl

end LeanKernel
