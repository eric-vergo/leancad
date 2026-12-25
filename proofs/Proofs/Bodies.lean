import LeanKernel.Several
import Mathlib.Data.List.Forall2
import Proofs.Refusals

/-!
# What a split and a change of bodies give

In this file we state and prove which bodies `Bodies.split` and `Bodies.onEach` give. They read the boundaries of bodies,
but only to choose: every recipe they give is one they were given, or its part inside or outside the cutter, or what the
change makes of it. So a boundary that is approximate puts nothing approximate into a recipe.

## Main definitions

* `LeanKernel.Spec.splitBodies`, `LeanKernel.Spec.solidSplitBodies`: a split gives in the place of each body either that
  body, or its two halves on either side of one cutter.
* `LeanKernel.Spec.cutBody`: the same of a body by itself.
* `LeanKernel.Spec.onEachBodies`, `LeanKernel.Spec.onBodies`: a change gives in the place of each body either that body, or
  what the change makes of it under the same name.
* `LeanKernel.Spec.calledBodies`: names of faces that are given to bodies change neither their names nor their shapes.
* `LeanKernel.Spec.wholeBody`: a part of one solid is one body of that solid.

## Tags

body, bodies, split
-/

namespace LeanKernel

namespace Spec

/-- A split gives in the place of each body, in order, either that body or its two halves on either side of one cutter. -/
def splitBodies : Prop := ∀ (b t : Bodies) (tool : Cutter) (only : List String) (f : String),
  b.split tool only f = .ok t →
    ∃ (c : Solid) (l : List (List Body)), t.list = l.flatten ∧
      List.Forall₂ (fun x m => m = [x] ∨ m = x.halves c f) b.list l

/-- A split of a solid gives its two halves on either side of the cutter, or the solid. -/
def solidSplitBodies : Prop := ∀ (s : Solid) (t : Bodies) (tool : Cutter) (f : String),
  s.split tool f = .ok t → ∃ c : Solid, t.list = [.of "" s] ∨ t.list = (Body.of "" s).halves c f

/-- A change gives in the place of each body, in order, that body where its name is not asked for, and else what the change
makes of its recipe, under the same name. -/
def onEachBodies : Prop := ∀ (b t : Bodies) (l : List String) (change : Solid → Res Solid),
  b.onEach l change = .ok t →
    List.Forall₂ (fun x y => x.name ∉ l ∧ y = x ∨ x.name ∈ l ∧ ∃ s, change x.solid = .ok s ∧ y = .of x.name s) b.list t.list

/-- A change of one body leaves the bodies of other names as they are. -/
def onBodies : Prop := ∀ (b t : Bodies) (n : String) (change : Solid → Res Solid),
  b.on n change = .ok t →
    List.Forall₂ (fun x y => x.name ≠ n ∧ y = x ∨ x.name = n ∧ ∃ s, change x.solid = .ok s ∧ y = .of x.name s) b.list t.list

/-- A body made of a recipe has that recipe, and the name it is given. -/
def bodyOf : Prop := ∀ (n : String) (s : Solid), (Body.of n s).solid = s ∧ (Body.of n s).name = n

/-- The body that stands for one that is missing is the empty recipe. -/
def noBody : Prop := (instInhabitedBody.default).solid = (default : Solid)

/-- The two halves of a body are its parts inside and outside the cutter. -/
def halvesOf : Prop := ∀ (x : Body) (c : Solid) (f : String),
  (x.halves c f).map (·.solid) = [x.solid ∩ c, x.solid \ c]

/-- A cut of a body gives that body, or its two halves on either side of the cutter. -/
def cutBody : Prop := ∀ (x : Body) (tool : Solid) (carried : List Carried) (f : String) (m : List Body),
  x.cut tool carried f = .ok m → m = [x] ∨ m = x.halves tool f

/-- A split of the bodies that are named gives in the place of each of them its two halves, and leaves the others. -/
def splitAsBodies : Prop := ∀ (b : Bodies) (c : Solid) (f : String) (l : List String),
  (b.splitAs c f l).list = (b.list.map fun x => if x.name ∈ l then x.halves c f else [x]).flatten

/-- Names of faces that a feature gives to bodies leave each body its name and its shape. -/
def calledBodies : Prop := ∀ (b t : Bodies) (f : String), instNamedBodies.called f b = .ok t →
  List.Forall₂ (fun x y => y.name = x.name ∧ y.solid.bare = x.solid.bare) b.list t.list

/-- A part of one solid, where one of several bodies is wanted, is the one body of that solid, without a name. -/
def wholeBody : Prop := ∀ (x : Res Solid) (t : Bodies), Res.whole x = .ok t ∨ instCoeResSolidBodies.coe x = .ok t →
  ∃ s, x = .ok s ∧ t.list = [.of "" s]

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

theorem Spec.cutBody_holds : Spec.cutBody := fun x tool carried f m h => by
  simp only [Body.cut] at h
  split at h <;> obtain ⟨w, _, h⟩ := bind_eq_ok.1 h <;> split at h
  · cases h; exact .inl rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    cases h; exact .inr rfl
  · cases h; exact .inl rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    cases h; exact .inr rfl

theorem Spec.splitBodies_holds : Spec.splitBodies := fun b t tool only f h => by
  simp only [Bodies.split, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨c, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  refine ⟨c.called f, l, ?_, (List.forall₂_map_left_iff.1 (mapM_forall₂ hl)).imp fun x m hx => ?_⟩
  · split at h
    · cases h
    · cases h; rfl
  · split at hx
    · cases hx; exact .inl rfl
    · exact Spec.cutBody_holds _ _ _ _ _ hx

theorem Spec.solidSplitBodies_holds : Spec.solidSplitBodies := fun s t tool f h => by
  obtain ⟨c, l, ht, hl⟩ := Spec.splitBodies_holds _ _ _ _ _ h
  cases hl with
  | cons h1 h2 =>
    cases h2
    refine ⟨c, ?_⟩
    rw [ht]
    exact h1.imp (fun e => by simp [e]) fun e => by simp [e]

theorem Spec.onEachBodies_holds : Spec.onEachBodies := fun b t l change h => by
  simp only [Bodies.onEach] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (mapM_forall₂ hr).imp fun x y hx => ?_
  split at hx
  · rename_i hn
    cases hx
    exact .inl ⟨by simpa using hn, rfl⟩
  · rename_i hn
    obtain ⟨s, hs, hx⟩ := bind_eq_ok.1 hx
    cases hx
    refine .inr ⟨by simpa using hn, s, ?_, rfl⟩
    cases hc : change x.solid with
    | ok u => rw [hc] at hs; cases hs; rfl
    | error => rw [hc] at hs; cases hs

theorem Spec.onBodies_holds : Spec.onBodies := fun b t n change h =>
  (Spec.onEachBodies_holds b t [n] change h).imp fun _ _ hx => by simpa using hx

theorem Spec.bodyOf_holds : Spec.bodyOf := fun _ _ => ⟨rfl, rfl⟩

theorem Spec.wholeBody_holds : Spec.wholeBody := fun x t h => by
  replace h : Res.whole x = .ok t := h.elim id id
  cases x with
  | error e => cases h
  | ok s => cases h; exact ⟨s, rfl, rfl⟩

theorem Spec.noBody_holds : Spec.noBody := rfl

theorem Spec.halvesOf_holds : Spec.halvesOf := fun _ _ _ => rfl

theorem Spec.splitAsBodies_holds : Spec.splitAsBodies := fun b c f l => by
  simp only [Bodies.splitAs, List.flatMap, List.contains_iff_mem]

theorem Spec.calledBodies_holds : Spec.calledBodies := fun b t f h => by
  simp only [Named.called] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (mapM_forall₂ hr).imp fun x y hx => ?_
  split at hx
  · cases hx; exact ⟨rfl, rfl⟩
  · obtain ⟨s, hs, hx⟩ := bind_eq_ok.1 hx
    split at hs <;> cases hs
    cases hx
    exact ⟨rfl, x.solid.bare_called f⟩

end LeanKernel
