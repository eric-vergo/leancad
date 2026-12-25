import LeanKernel.Holes
import Proofs.Copies

/-!
# Holes, and solids added to a part of several bodies

In this file we state and prove which recipes come out where a new solid is cut from the bodies of a part, meets them, is joined to one or stands
beside them, and which one comes out of a hole. The kernel reads boundaries only to tell how the solid lies to a body, and puts nothing of
them into a recipe. The frame of a face is read from a boundary, so holes placed by it are marked.

## Main statements

* `LeanKernel.Spec.metBodies`: a body stays, or what the change makes of it takes its place.
* `LeanKernel.Spec.cutByBodies`, `LeanKernel.Spec.keptInBodies`: a body stays, or is cut by the solid, or met with it.
* `LeanKernel.Spec.joinToBodies`: the bodies stay but for the one that the solid is joined to.
* `LeanKernel.Spec.withBodyBodies`, `LeanKernel.Spec.withBodySolid`: the bodies stay, and the solid is one more, the last.
* `LeanKernel.Spec.drilledRecipe`: holes cut the solid by their tools, one at each place.
* `LeanKernel.Spec.drilledOnMark`: holes on a face are no more exact than the boundary that the face is read from.

## Tags

bodies, union, hole, drill, mark
-/

namespace LeanKernel

namespace Spec

/-- A change of the bodies that a solid meets gives in the place of each body, in order, that body or what the change makes of it. Where
bodies are named, only those change. -/
def metBodies : Prop := ∀ (b t : Bodies) (tool : Solid) (only : List String) (change : Body → Solid.Seen × Exactness → Res Body),
  b.met tool only change = .ok t →
    List.Forall₂ (fun x y => y = x ∨ (only = [] ∨ x.name ∈ only) ∧ ∃ s, change x s = .ok y) b.list t.list

/-- A solid cut from the bodies of a part leaves each body, in order, as it is, marked no more exact than some `k`, or without the solid.
Where bodies are named, only those change. -/
def cutByBodies : Prop := ∀ (b t : Bodies) (tool : Solid) (only : List String) (f : String), b.cutBy tool only f = .ok t →
  List.Forall₂ (fun x y => y = x ∨ (only = [] ∨ x.name ∈ only) ∧
    ((∃ k, y = x.marked k) ∨ y = .of x.name (x.solid \ tool.called f))) b.list t.list

/-- What the bodies of a part have in common with a solid is, for each body in order, that body, marked no more exact than some `k`, or its part in
the solid. Where bodies are named, only those change. -/
def keptInBodies : Prop := ∀ (b t : Bodies) (tool : Solid) (only : List String) (f : String), b.keptIn tool only f = .ok t →
  List.Forall₂ (fun x y => y = x ∨ (only = [] ∨ x.name ∈ only) ∧
    ((∃ k, y = x.marked k) ∨ y = .of x.name (x.solid ∩ tool.called f))) b.list t.list

/-- A solid joined to the body `n` leaves all others as they are, marks and names of faces aside, and in the place of `n` is its union with the solid. -/
def joinToBodies : Prop := ∀ (b t : Bodies) (n : String) (piece : Solid) (f : String), b.joinTo n piece f = .ok t →
  List.Forall₂ (fun x y => y.name = x.name ∧
    y.solid.bare = if x.name = n then (x.solid ∪ piece.called f).bare else x.solid.bare) b.list t.list

/-- A solid as one more body leaves the others as they are, marks and names of faces aside, and is the last, with the name of the feature.
No body had that name. -/
def withBodyBodies : Prop := ∀ (b t : Bodies) (s : Solid) (f : String), b.withBody s f = .ok t →
  f ∉ b.names ∧ ∃ l y, t.list = l ++ [y] ∧ List.Forall₂ (fun x y => y.name = x.name ∧ y.solid.bare = x.solid.bare) b.list l ∧
    y.name = f ∧ y.solid.bare = s.bare

/-- Two solids as two bodies are these solids, marks and names of faces aside. -/
def withBodySolid : Prop := ∀ (s new : Solid) (t : Bodies) (f : String), s.withBody new f = .ok t →
  ∃ x y, t.list = [x, y] ∧ x.solid.bare = s.bare ∧ y.name = f ∧ y.solid.bare = new.bare

/-- Holes in a plane cut the solid by their tools, one at each place, numbered. With `flip` they go in along the normal. -/
def drilledRecipe : Prop := ∀ (s t : Solid) (f : FaceFrame) (places : List Solid.P2) (h : Hole) (flip : Bool),
  s.drilled f places h flip = .ok t →
    t = Solid.cuts s (Solid.numbered (places.map (h.tool (if flip then { f with k := -f.k } else f))))

/-- Holes on a face are no more exact than the boundary that the face is read from. -/
def drilledOnMark : Prop := ∀ (s t : Solid) (b : Brep) (face : FacePick) (places : List Solid.P2) (h : Hole),
  Brep.make s = .ok b → s.drilledOn face places h = .ok t → t.exactness ≤ b.exactness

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

private theorem forall₂_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} : ∀ {l : List α} {m : List β} {r : List γ},
    List.Forall₂ R l m → List.Forall₂ S m r → List.Forall₂ (fun x z => ∃ y, R x y ∧ S y z) l r
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h l, .cons k r => .cons ⟨_, h, k⟩ (forall₂_trans l r)

private theorem forall₂_last {α β : Type} {R : α → β → Prop} {a : α} : ∀ {l : List α} {r : List β}, List.Forall₂ R (l ++ [a]) r →
    ∃ m y, r = m ++ [y] ∧ List.Forall₂ R l m ∧ R a y
  | [], _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, .cons h t =>
    let ⟨m, y, e, hm, hy⟩ := forall₂_last t
    ⟨_ :: m, y, by rw [e, List.cons_append], .cons h hm, hy⟩

/-- The bodies that `Bodies.apart` gives are those that it looks at, in order, marks aside. -/
private theorem apart_forall₂ {l : List (Body × Bool)} {r : List Body} (h : Bodies.apart l = .ok r) :
    List.Forall₂ (fun x y => y.name = x.1.name ∧ y.solid.bare = x.1.solid.bare) l r := by
  simp only [Bodies.apart] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  cases h
  refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => ?_)
  unfold Body.marked
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, Solid.bare_withMark _ _⟩

theorem Spec.metBodies_holds : Spec.metBodies := fun b t tool only change h => by
  simp only [Bodies.met] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (forall₂_trans (List.forall₂_map_left_iff.1 (List.forall₂_map_left_iff.1 (mapM_forall₂ hl))) (mapM_forall₂ hr)).imp
    fun x y ⟨⟨z, m⟩, hz, hy⟩ => ?_
  by_cases o : (!only.isEmpty && !only.contains x.name) = true
  · simp only [o, ite_true, Option.map_none] at hz
    cases hz; cases hy; exact .inl rfl
  · have named : only = [] ∨ x.name ∈ only := by
      cases only with
      | nil => exact .inl rfl
      | cons => exact .inr (by simpa [or_iff_not_imp_left] using o)
    simp only [o] at hz
    obtain ⟨s, _, hz⟩ := bind_eq_ok.1 hz
    cases hz
    exact .inr ⟨named, s, hy⟩

theorem Spec.cutByBodies_holds : Spec.cutByBodies := fun b t tool only f h => by
  simp only [Bodies.cutBy, Res.during_eq_ok] at h
  refine (Spec.metBodies_holds _ _ _ _ _ h).imp fun x y hy => ?_
  obtain e | ⟨named, s, e⟩ := hy
  · exact .inl e
  · obtain ⟨_ | _ | _, k⟩ := s <;> cases e
    · exact .inr ⟨named, .inl ⟨k, rfl⟩⟩
    · exact .inr ⟨named, .inr rfl⟩

theorem Spec.keptInBodies_holds : Spec.keptInBodies := fun b t tool only f h => by
  simp only [Bodies.keptIn, Res.during_eq_ok] at h
  refine (Spec.metBodies_holds _ _ _ _ _ h).imp fun x y hy => ?_
  obtain e | ⟨named, s, e⟩ := hy
  · exact .inl e
  · obtain ⟨_ | _ | _, k⟩ := s <;> cases e
    · exact .inr ⟨named, .inl ⟨k, rfl⟩⟩
    · exact .inr ⟨named, .inr rfl⟩

theorem Spec.joinToBodies_holds : Spec.joinToBodies := fun b t n piece f h => by
  simp only [Bodies.joinTo, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (List.forall₂_map_left_iff.1 (apart_forall₂ hr)).imp fun x y hy => ?_
  by_cases e : x.name = n
  · subst e
    simpa [Body.of] using hy
  · simpa [e] using hy

theorem Spec.withBodyBodies_holds : Spec.withBodyBodies := fun b t s f h => by
  simp only [Bodies.withBody, Res.during_eq_ok] at h
  split at h
  · cases h
  rename_i own
  split at h
  · cases h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  obtain ⟨l, y, e, hl, hy⟩ := forall₂_last (apart_forall₂ hr)
  exact ⟨by simp_all, l, y, e, List.forall₂_map_left_iff.1 hl, hy.1, hy.2.trans (Solid.bare_called s f)⟩

theorem Spec.withBodySolid_holds : Spec.withBodySolid := fun s new t f h => by
  obtain ⟨_, l, y, e, hl, hy⟩ := Spec.withBodyBodies_holds _ _ _ _ h
  cases hl with
  | cons hx hl =>
    cases hl
    exact ⟨_, y, e, hx.2, hy⟩

theorem Spec.drilledRecipe_holds : Spec.drilledRecipe := fun s t f places h flip e => by
  simp only [Solid.drilled, Res.asked_eq_ok] at e
  repeat' first
    | (cases e; done)
    | (cases e; rfl)
    | (obtain rfl := Except.ok.inj e; simp only [*, ite_true, ite_false, Bool.false_eq_true]; done)
    | obtain ⟨_, _, e⟩ := bind_eq_ok.1 e
    | split at e

theorem Spec.drilledOnMark_holds : Spec.drilledOnMark := fun s t b face places h hb e => by
  simp only [Solid.drilledOn] at e
  obtain ⟨⟨f, m⟩, hf, e⟩ := bind_eq_ok.1 e
  obtain ⟨u, _, e⟩ := bind_eq_ok.1 e
  cases e
  refine Exactness.le_trans (Solid.withMark_le u m) ?_
  simp only [Solid.faceFrameTold, Res.asked_eq_ok] at hf
  obtain ⟨b', hb', hf⟩ := bind_eq_ok.1 hf
  obtain rfl : b = b' := Except.ok.inj (hb.symm.trans hb')
  repeat' first
    | (cases hf; done)
    | (cases hf; exact Exactness.le_refl _)
    | obtain ⟨_, _, hf⟩ := bind_eq_ok.1 hf
    | split at hf

end LeanKernel
