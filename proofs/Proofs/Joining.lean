import LeanKernel.Holes
import Proofs.Copies
import Proofs.Split.Runs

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
* `LeanKernel.Spec.withBodyBuilt`, `LeanKernel.Spec.withBodyNeverExact`, `LeanKernel.Spec.builtWithBody`: the same for a recipe with a gear, a
  thread or a loft in it, whose body has no exact solid.
* `LeanKernel.Spec.drilledRecipe`: holes cut the solid by their tools, one at each place.
* `LeanKernel.Spec.cutByEachBodies`, `LeanKernel.Spec.drilledBodies`: of several bodies, each is cut by some of the tools.
* `LeanKernel.Spec.drilledOnBodies`: a body that holes on a face change is no more exact than the boundaries that the face is read from.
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

/-- A solid as one more body leaves the others as they are, and is the last, with the name of the feature. No body had that name. -/
def withBodyBodies : Prop := ∀ (b t : Bodies) (s : Solid) (f : String), b.withBody s f = .ok t →
  f ∉ b.names ∧ t.list = b.list ++ [.of f (s.called f)]

/-- Two solids as two bodies are these solids, the first as it is and the second with the name of the feature. -/
def withBodySolid : Prop := ∀ (s new : Solid) (t : Bodies) (f : String), s.withBody new f = .ok t →
  t.list = [.of s!"{f}.base" s, .of f (new.called f)]

/-- A recipe as one more body leaves the others as they are, and is the last, with the name of the feature. No body had that name. -/
def withBodyBuilt : Prop := ∀ (b t : Bodies) (x : Loft.Built) (f : String), b.withBody x f = .ok t →
  f ∉ b.names ∧ ∃ y, Body.ofAny f (x.nameAll f) = .ok y ∧ y.name = f ∧ t.list = b.list ++ [y]

/-- A body made of a recipe that is not a solid alone holds a refusal in the place of a solid, so that nothing exact is told of it. -/
def withBodyNeverExact : Prop := ∀ (b t : Bodies) (x : Loft.Built) (f : String), (∀ s, x ≠ .solid s) → b.withBody x f = .ok t →
  ∃ y why, t.list = b.list ++ [y] ∧ y.solid = .refused why

/-- A recipe and a body more as two bodies are these, with the names `f.base` and `f`. -/
def builtWithBody : Prop := ∀ (x : Loft.Built) (new : Solid) (t : Bodies) (f : String), x.withBody new f = .ok t →
  ∃ y, Body.ofAny s!"{f}.base" x = .ok y ∧ t.list = [y, .of f (new.called f)]

/-- Holes in a plane cut the solid by their tools, one at each place, numbered. With `flip` they go in along the normal. -/
def drilledRecipe : Prop := ∀ (s t : Solid) (f : FaceFrame) (places : List Solid.P2) (h : Hole) (flip : Bool),
  s.drilled f places h flip = .ok t →
    t = Solid.cuts s (Solid.numbered (places.map (h.tool (if flip then { f with k := -f.k } else f))))

/-- Holes on a face are no more exact than the boundary that the face is read from. -/
def drilledOnMark : Prop := ∀ (s t : Solid) (b : Brep) (face : FacePick) (places : List Solid.P2) (h : Hole),
  Brep.make s = .ok b → s.drilledOn face places h = .ok t → t.exactness ≤ b.exactness

/-- Each body that is cut by several solids, one after the other, keeps its place and its name, and is without some of them. -/
def cutByEachBodies : Prop := ∀ (b t : Bodies) (tools : List Solid) (only : List String) (f : String), b.cutByEach tools only f = .ok t →
  List.Forall₂ (fun x y => y.name = x.name ∧ ∃ l, l.Sublist tools ∧ y.solid.bare = (Solid.cuts x.solid l).bare) b.list t.list

/-- Holes in a plane cut each body by some of their tools, which are those of `drilledRecipe`. -/
def drilledBodies : Prop := ∀ (b t : Bodies) (f : FaceFrame) (places : List Solid.P2) (h : Hole) (flip : Bool) (only : List String) (n : String),
  b.drilled f places h flip only n = .ok t →
    List.Forall₂ (fun x y => y.name = x.name ∧
      ∃ l, l.Sublist (Solid.numbered (places.map (h.tool (if flip then { f with k := -f.k } else f)))) ∧
        y.solid.bare = (Solid.cuts x.solid l).bare) b.list t.list

/-- Holes on a face of several bodies: there is one body, no less exact than what the face is read from it, such that each body has the recipe
that it had, or is no more exact than the boundary of that one. None gets more exact. -/
def drilledOnBodies : Prop := ∀ (b t : Bodies) (face : FacePick) (places : List Solid.P2) (h : Hole) (only : List String) (n : String),
  b.drilledOn face places h only n = .ok t → ∃ x ∈ b.list, ∃ c, Brep.make x.solid = .ok c ∧
    List.Forall₂ (fun x y => y.name = x.name ∧ y.solid.exactness ≤ x.solid.exactness ∧
      (y.solid.bare = x.solid.bare ∨ y.solid.exactness ≤ c.exactness)) b.list t.list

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

private theorem forall₂_zipWith {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {g : α → β → γ} (h : ∀ x y, R x y → S x (g x y)) :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ S l (List.zipWith g l m)
  | [], _, .nil => .nil
  | _ :: _, _, .cons a t => .cons (h _ _ a) (forall₂_zipWith h t)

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
  refine forall₂_zipWith (fun x y hy => ?_) (List.forall₂_map_left_iff.1 (apart_forall₂ hr))
  by_cases e : x.name = n
  · subst e
    have same : y.solid.bare = (piece.called f).bare := by simpa [Body.of] using hy.2
    have both : (x.solid ∪ y.solid).bare = (x.solid ∪ piece.called f).bare := congrArg (Solid.union x.solid.bare) same
    exact ⟨by simp [Body.of], by simpa [Body.of] using both⟩
  · simpa [e] using hy

theorem Spec.withBodyBodies_holds : Spec.withBodyBodies := fun b t s f h => by
  simp only [Bodies.withBody, Res.during_eq_ok] at h
  split at h
  · cases h
  rename_i own
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  cases h
  simp only [AsBody.asBody] at hy
  split at hy
  · cases hy
  cases hy
  exact ⟨by simp_all, rfl⟩

theorem Spec.withBodySolid_holds : Spec.withBodySolid := fun _ _ _ _ h => (Spec.withBodyBodies_holds _ _ _ _ h).2

private theorem ofAny_eq_ok {f : String} {x : Loft.Built} {y : Body} (h : Body.ofAny f x = .ok y) :
    y.name = f ∧ ((∃ s, x = .solid s) ∨ ∃ why, y.solid = .refused why) := by
  simp only [Body.ofAny] at h
  split at h
  · cases h
  cases h
  cases x
  case solid => exact ⟨rfl, .inl ⟨_, rfl⟩⟩
  all_goals exact ⟨rfl, .inr ⟨_, rfl⟩⟩

theorem Spec.withBodyBuilt_holds : Spec.withBodyBuilt := fun b t x f h => by
  simp only [Bodies.withBody, Res.during_eq_ok] at h
  split at h
  · cases h
  rename_i own
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨by simp_all, y, hy, (ofAny_eq_ok hy).1, rfl⟩

theorem Spec.withBodyNeverExact_holds : Spec.withBodyNeverExact := fun b t x f hx h => by
  obtain ⟨-, y, hy, -, e⟩ := Spec.withBodyBuilt_holds b t x f h
  rcases (ofAny_eq_ok hy).2 with ⟨s, hs⟩ | ⟨why, hw⟩
  · cases x
    case solid s' => exact absurd rfl (hx s')
    all_goals cases hs
  · exact ⟨y, why, e, hw⟩

theorem Spec.builtWithBody_holds : Spec.builtWithBody := fun x new t f h => by
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  exact ⟨y, hy, (Spec.withBodyBodies_holds _ _ _ _ h).2⟩

private theorem tools_eq {h : Hole} {f : FaceFrame} {places : List Solid.P2} {flip : Bool} {l : List Solid}
    (e : h.tools f places flip = .ok l) :
    l = Solid.numbered (places.map (h.tool (if flip then { f with k := -f.k } else f))) := by
  simp only [Hole.tools] at e
  repeat' first
    | (cases e; done)
    | (cases e; rfl)
    | obtain ⟨_, _, e⟩ := bind_eq_ok.1 e
    | split at e

theorem Spec.drilledRecipe_holds : Spec.drilledRecipe := fun s t f places h flip e => by
  simp only [Solid.drilled, Res.asked_eq_ok] at e
  obtain ⟨l, hl, e⟩ := bind_eq_ok.1 e
  rw [← tools_eq hl]
  repeat' first
    | (cases e; done)
    | (cases e; rfl)
    | obtain ⟨_, _, e⟩ := bind_eq_ok.1 e
    | split at e

/-- The frame of a face has the mark of the boundary that it is read from. -/
private theorem faceFrameTold_mark {s : Solid} {face : FacePick} {f : FaceFrame} {m : Exactness}
    (h : s.faceFrameTold face = .ok (f, m)) : ∃ b, Brep.make s = .ok b ∧ m = b.exactness := by
  simp only [Solid.faceFrameTold, Res.asked_eq_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
  refine ⟨b, hb, ?_⟩
  repeat' first
    | (cases h; done)
    | (cases h; rfl)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h

theorem Spec.drilledOnMark_holds : Spec.drilledOnMark := fun s t b face places h hb e => by
  simp only [Solid.drilledOn] at e
  obtain ⟨⟨f, m⟩, hf, e⟩ := bind_eq_ok.1 e
  obtain ⟨u, _, e⟩ := bind_eq_ok.1 e
  cases e
  refine Exactness.le_trans (Solid.withMark_le u m) ?_
  obtain ⟨b', hb', e⟩ := faceFrameTold_mark hf
  obtain rfl : b = b' := Except.ok.inj (hb.symm.trans hb')
  exact e ▸ Exactness.le_refl _

/-! ### Holes in several bodies -/

private theorem name_marked (x : Body) (k : Exactness) : (x.marked k).name = x.name := by
  unfold Body.marked
  split <;> rfl

private theorem cuts_bare {s t : Solid} (h : s.bare = t.bare) : ∀ l : List Solid, (Solid.cuts s l).bare = (Solid.cuts t l).bare
  | [] => h
  | a :: l => cuts_bare (s := s \ a) (t := t \ a) (show Solid.diff _ _ = Solid.diff _ _ by rw [h]) l

theorem Spec.cutByEachBodies_holds : Spec.cutByEachBodies := fun b t tools only f h => by
  induction tools generalizing b with
  | nil =>
    cases h
    exact List.forall₂_same.2 fun x _ => ⟨rfl, [], .slnil, rfl⟩
  | cons a l ih =>
    obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
    refine (forall₂_trans (Spec.cutByBodies_holds _ _ _ _ _ hc) (ih c h)).imp fun x y ⟨z, hz, n, m, hm, hy⟩ => ?_
    obtain rfl | ⟨-, ⟨k, rfl⟩ | rfl⟩ := hz
    · exact ⟨n, m, hm.cons a, hy⟩
    · refine ⟨n.trans (name_marked x k), m, hm.cons a, hy.trans (cuts_bare ?_ m)⟩
      unfold Body.marked
      split
      exacts [rfl, Solid.bare_withMark _ _]
    · refine ⟨n, a :: m, hm.cons_cons a, hy.trans (cuts_bare ?_ m)⟩
      exact congrArg (Solid.diff _) (Solid.bare_called _ _)

theorem Spec.drilledBodies_holds : Spec.drilledBodies := fun b t f places h flip only n e => by
  simp only [Bodies.drilled, Res.asked_eq_ok] at e
  obtain ⟨l, hl, e⟩ := bind_eq_ok.1 e
  rw [← tools_eq hl]
  exact Spec.cutByEachBodies_holds _ _ _ _ _ e

private theorem min_le_left' (a b : Exactness) : a.min b ≤ a := by cases a <;> cases b <;> decide

private theorem min_le_right' (a b : Exactness) : a.min b ≤ b := by cases a <;> cases b <;> decide

private theorem cutByEach_exactness {m : Exactness} {only : List String} {f : String} : ∀ {tools : List Solid} {b t : Bodies},
    (∀ a ∈ tools, a.exactness ≤ m) → b.cutByEach tools only f = .ok t →
    List.Forall₂ (fun x y => y.name = x.name ∧ y.solid.exactness ≤ x.solid.exactness ∧
      (y.solid.bare = x.solid.bare ∨ y.solid.exactness ≤ m)) b.list t.list
  | [], _, _, _, h => by
    cases h
    exact List.forall₂_same.2 fun x _ => ⟨rfl, Exactness.le_refl _, .inl rfl⟩
  | a :: l, b, t, hl, h => by
    obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
    refine (forall₂_trans (Spec.cutByBodies_holds _ _ _ _ _ hc)
      (cutByEach_exactness (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h)).imp fun x y ⟨z, hz, n, le, hy⟩ => ?_
    obtain rfl | ⟨-, ⟨k, rfl⟩ | rfl⟩ := hz
    · exact ⟨n, le, hy⟩
    · refine ⟨n.trans (name_marked x k), Exactness.le_trans le ?_, hy.imp_left fun e => e.trans ?_⟩ <;>
        unfold Body.marked <;> split
      exacts [Exactness.le_refl _, Solid.withMark_le_self _ _, rfl, Solid.bare_withMark _ _]
    · refine ⟨n, Exactness.le_trans le (min_le_left' _ _), .inr (Exactness.le_trans le (Exactness.le_trans (min_le_right' _ _) ?_))⟩
      rw [Solid.exactness_called]
      exact hl a List.mem_cons_self

/-- The frame of a face of several bodies is no more exact than the boundary of one of them. -/
private theorem bodies_faceFrameTold {b : Bodies} {face : FacePick} {only : List String} {f : FaceFrame} {m : Exactness}
    (h : b.faceFrameTold face only = .ok (f, m)) : ∃ x ∈ b.list, ∃ c, Brep.make x.solid = .ok c ∧ m ≤ c.exactness := by
  simp only [Bodies.faceFrameTold] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · rename_i _ g k rest e
    split at h
    · cases h
    cases h
    obtain ⟨r, hr, er⟩ := List.mem_filterMap.1 (e ▸ List.mem_cons_self : (f, k) ∈ _)
    obtain ⟨_, ht, rfl⟩ := List.mem_map.1 hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    have hf : x.solid.faceFrameTold face = .ok (f, k) := by
      change (x.solid.faceFrameTold face).toOption = _ at er
      cases o : x.solid.faceFrameTold face with
      | ok => rw [o] at er; exact congrArg Except.ok (Option.some.inj er)
      | error => rw [o] at er; cases er
    obtain ⟨c, hc, rfl⟩ := faceFrameTold_mark hf
    refine ⟨x, List.mem_of_mem_filter hx, c, hc, ?_⟩
    have fold : ∀ (l : List (FaceFrame × Exactness)) (a : Exactness), l.foldl (fun m (_, n) => m.min n) a ≤ a := by
      intro l
      induction l with
      | nil => exact Exactness.le_refl
      | cons y l ih => exact fun a => Exactness.le_trans (ih _) (min_le_left' _ _)
    exact fold _ _
  · cases h
  · cases h

theorem Spec.drilledOnBodies_holds : Spec.drilledOnBodies := fun b t face places h only n e => by
  simp only [Bodies.drilledOn, Res.asked_eq_ok] at e
  obtain ⟨⟨f, m⟩, hf, e⟩ := bind_eq_ok.1 e
  obtain ⟨l, -, e⟩ := bind_eq_ok.1 e
  obtain ⟨x, hx, c, hc, hm⟩ := bodies_faceFrameTold hf
  refine ⟨x, hx, c, hc, (cutByEach_exactness (fun a ha => ?_) e).imp fun y z ⟨n, le, k⟩ =>
    ⟨n, le, k.imp_right fun k => Exactness.le_trans k hm⟩⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
  exact Solid.withMark_le _ _

end LeanKernel
