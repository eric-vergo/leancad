import Proofs.BodyNaming
import LeanKernel.ApproxFeature
import LeanKernel.Several
import Mathlib.Data.List.Forall2
import Proofs.Marks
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
* `LeanKernel.Spec.markedBody`: a mark changes nothing else of a body.
* `LeanKernel.Spec.onEachBodies`, `LeanKernel.Spec.onBodies`: a change gives in the place of each body either that body, or
  what the change makes of it under the same name.
* `LeanKernel.Spec.besideBodies`, `LeanKernel.Spec.builtBody`: a body that is set beside others leaves them as they are, and has no
  exact recipe where it is no exact solid.
* `LeanKernel.Spec.roundBuilt`, `LeanKernel.Spec.easedBuilt`, `LeanKernel.Spec.chamferBuilt`, `LeanKernel.Spec.shellBuilt`,
  `LeanKernel.Spec.draftBuilt`, `LeanKernel.Spec.splitBuilt`: a change of a recipe that may hold a shape in floating point gives only what the same change gives of
  a solid.
* `LeanKernel.Spec.calledBodies`: names of faces that are given to bodies change neither their names nor their shapes.
* `LeanKernel.Spec.wholeBody`: a part of one solid is one body of that solid.
* `LeanKernel.Spec.soundBodies`: no exact body that a feature gives holds a refusal.

## Tags

body, bodies, split
-/

namespace LeanKernel

namespace Spec

/-- A split gives in the place of each body, in order, either that body or its two halves on either side of one solid, marked no more
exact than some `k` (`Body.marked`). That solid is what the cutter gives for some box, but for the names in it, and the kernel accepts
it. A generated name may gain underscores to keep it distinct. -/
def splitBodies : Prop := ∀ (b t : Bodies) (tool : Cutter) (only : List String) (f : String),
  b.split tool only f = .ok t →
    ∃ (box : Option Box) (c₀ c : Solid) (l : List (List Body)), tool.solidFor box = .ok c₀ ∧ c₀.no = none ∧ c.bare = c₀.bare ∧
      t.list = Bodies.cutList b.names l ∧ List.Forall₂ (fun x m => ∃ k, m = [x.marked k] ∨ m = (x.halves c f).map (·.marked k)) b.list l

/-- A split of a solid gives its two halves on either side of what the cutter gives, or the solid, marked no more exact than some
`k`. -/
def solidSplitBodies : Prop := ∀ (s : Solid) (t : Bodies) (tool : Cutter) (f : String),
  s.split tool f = .ok t → ∃ (box : Option Box) (c₀ c : Solid), tool.solidFor box = .ok c₀ ∧ c₀.no = none ∧ c.bare = c₀.bare ∧
    ∃ k, t.list = [(Body.of "" s).marked k] ∨ t.list = ((Body.of "" s).halves c f).map (·.marked k)

/-- A change gives in the place of each body, in order, that body where its name is not asked for, and else what the change
makes of its recipe, under the same name. What the change makes holds no refusal. -/
def onEachBodies : Prop := ∀ (b t : Bodies) (l : List String) (change : Solid → Res Solid),
  b.onEach l change = .ok t →
    List.Forall₂ (fun x y => x.name ∉ l ∧ y = x ∨ x.name ∈ l ∧ ∃ s, change x.solid = .ok s ∧ s.refusal? = none ∧ y = .of x.name s)
      b.list t.list

/-- A change of one body leaves the bodies of other names as they are. -/
def onBodies : Prop := ∀ (b t : Bodies) (n : String) (change : Solid → Res Solid),
  b.on n change = .ok t →
    List.Forall₂ (fun x y => x.name ≠ n ∧ y = x ∨ x.name = n ∧ ∃ s, change x.solid = .ok s ∧ s.refusal? = none ∧ y = .of x.name s)
      b.list t.list

/-- A body made of a recipe has that recipe, and the name it is given. -/
def bodyOf : Prop := ∀ (n : String) (s : Solid), (Body.of n s).solid = s ∧ (Body.of n s).name = n

/-- The body that stands for one that is missing is the empty recipe. -/
def noBody : Prop := (instInhabitedBody.default).solid = (default : Solid)

/-- The two halves of a body are its parts inside and outside the cutter. -/
def halvesOf : Prop := ∀ (x : Body) (c : Solid) (f : String),
  (x.halves c f).map (·.solid) = [x.solid ∩ c, x.solid \ c]

/-- A body marked no more exact than `m` keeps its name, and its recipe but for the notes in it. It is itself where `m` is `exact`, and
else no more exact than `m`. -/
def markedBody : Prop := ∀ (x : Body) (m : Exactness),
  (x.marked m).name = x.name ∧ (x.marked m).solid.bare = x.solid.bare ∧ (m = .exact → x.marked m = x) ∧
    (m ≠ .exact → (x.marked m).solid.exactness ≤ m)

/-- A cut of a body gives that body, or its two halves on either side of the cutter. -/
def cutBody : Prop := ∀ (x : Body) (tool : Solid) (carried : List Carried) (f : String) (m : List Body),
  x.cut tool carried f = .ok m → m = [x] ∨ m = x.halves tool f

/-- A split of the bodies that are named gives in the place of each of them its two halves, and leaves the others. -/
def splitAsBodies : Prop := ∀ (b : Bodies) (c : Solid) (f : String) (l : List String),
  (b.splitAs c f l).list = Bodies.cutList b.names
    (b.list.map fun x => if x.name ∈ l then x.halves c f else [x])

/-- Names of faces that a feature gives to bodies leave each body its name and its shape. -/
def calledBodies : Prop := ∀ (b t : Bodies) (f : String), instNamedBodies.called f b = .ok t →
  List.Forall₂ (fun x y => y.name = x.name ∧ y.solid.bare = x.solid.bare) b.list t.list

/-- A part of one solid, where one of several bodies is wanted, is the one body of that solid, without a name. -/
def wholeBody : Prop := ∀ (x : Res Solid) (t : Bodies), Res.whole x = .ok t ∨ instCoeResSolidBodies.coe x = .ok t →
  ∃ s, x = .ok s ∧ t.list = [.of "" s]

/-- A solid as a part of one body is that solid. -/
def oneBody : Prop := ∀ (s : Solid) (n : String), (s.bodies n).list = [.of n s]

/-- The body of a recipe in floating point, or with a loft in it, has no exact recipe: in its place is a refusal. -/
def builtBody : Prop := ∀ (n : String) (x : Loft.Built), ∃ why, (Body.ofBuilt n x).solid = .refused why

/-- The body of a recipe has the name that is given. It is a solid where the recipe is one alone, and else has no exact recipe. -/
def anyBody : Prop := ∀ (n : String) (x : Loft.Built) (y : Body), Body.ofAny n x = .ok y →
  y.name = n ∧ ((∃ s, x = .solid s ∧ y = .of n s) ∨ ∃ why, y.solid = .refused why)

/-- A recipe as a part of one body is that body. -/
def oneBuilt : Prop := ∀ (x : Loft.Built) (n : String) (t : Bodies), x.bodies n = .ok t →
  ∃ y, Body.ofAny n x = .ok y ∧ t.list = [y]

/-- A body that is set beside others leaves them as they are, in order. It is a solid where it is given as one alone, and
else has no exact recipe. -/
def besideBodies : Prop := ∀ (b t : Bodies) (n : String) (x : Loft.Built), b.beside n x = .ok t →
  ∃ y, t.list = b.list ++ [y] ∧ ((∃ s, x = .solid s ∧ y = .of n s) ∨ ∃ why, y.solid = .refused why)

/-- A round of a recipe that may hold a shape in floating point is that of a solid. -/
def roundBuilt : Prop := ∀ (b t : Loft.Built) (l : List EdgePick) (r : Surd), b.filletedOn l r = .ok t →
  ∃ s u, b = .solid s ∧ s.filletedOn l r = .ok u ∧ t = .solid u

/-- A round that grows from the tip of a cone, of a recipe that is a solid, is that of the solid. -/
def easedBuilt : Prop := ∀ (b t : Loft.Built) (l : List EdgePick) (r : Surd), b.easedOn l r = .ok t →
  ∃ s u, b = .solid s ∧ s.easedOn l r = .ok u ∧ t = .solid u

/-- A chamfer of a recipe that may hold a shape in floating point is that of a solid. -/
def chamferBuilt : Prop := ∀ (b t : Loft.Built) (l : List EdgePick) (v : Solid.Bevel) (first : List FacePick),
  b.chamferedOn l v first = .ok t → ∃ s u, b = .solid s ∧ s.chamferedOn l v first = .ok u ∧ t = .solid u

/-- A shell of a recipe that may hold a shape in floating point is that of a solid. -/
def shellBuilt : Prop := ∀ (b t : Loft.Built) (l : List FacePick) (d : Surd), b.shelledOn l d = .ok t →
  ∃ s u, b = .solid s ∧ s.shelledOn l d = .ok u ∧ t = .solid u

/-- A draft of a recipe that may hold a shape in floating point is that of a solid. -/
def draftBuilt : Prop := ∀ (b t : Loft.Built) (l : List FacePick) (pull : P3) (level : Surd) (a : Angle),
  b.draftedOn l pull level a = .ok t → ∃ s u, b = .solid s ∧ s.draftedOn l pull level a = .ok u ∧ t = .solid u

/-- A split of a recipe that may hold a shape in floating point is that of a solid. -/
def splitBuilt : Prop := ∀ (b : Loft.Built) (t : Bodies) (tool : Cutter) (f : String), b.split tool f = .ok t →
  ∃ s, b = .solid s ∧ s.split tool f = .ok t

/-- No body that a feature gives holds a refusal, but for one that is no exact solid, whose place a refusal takes. So a theorem that a
part is made speaks of no step that was refused. -/
def soundBodies : Prop := ∀ (x : Res Bodies) (t : Bodies) (f : String), feature x f = .ok t →
  ∀ y ∈ t.list, y.shown = none → y.solid.refusal? = none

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

theorem Spec.markedBody_holds : Spec.markedBody := fun x m => by
  unfold Body.marked
  cases m
  · exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
  all_goals exact ⟨rfl, Solid.bare_withMark _ _, nofun, fun _ => Solid.withMark_le _ _⟩

private theorem sound_eq_ok {s t : Solid} {n : String} : s.sound n = .ok t ↔ s.refusal? = none ∧ t = s := by
  unfold Solid.sound
  cases s.refusal? with
  | some why => simp
  | none => simp only [Except.ok.injEq, true_and]; exact eq_comm

theorem Spec.splitBodies_holds : Spec.splitBodies := fun b t tool only f h => by
  unfold Bodies.split at h
  obtain ⟨⟨d, flags⟩, hs, h⟩ := bind_eq_ok.1 h
  cases h
  unfold Bodies.splitStep at hs
  obtain ⟨_, _, h₁⟩ := bind_eq_ok.1 hs
  simp only [Bodies.splitMask, Res.during_eq_ok, List.length_map, ne_eq, not_true_eq_false,
    ite_false, Bodies.zip_choices, List.map_map, Function.comp_def] at h₁
  obtain ⟨c, hc, h₂⟩ := bind_eq_ok.1 h₁
  split at h₂
  · cases h₂
  rename_i hn
  obtain ⟨l, hl, h₄⟩ := bind_eq_ok.1 h₂
  refine ⟨_, c, b.knife c f, l, hc, Option.eq_none_iff_forall_ne_some.2 hn, b.bare_knife c f, ?_,
    (List.forall₂_map_left_iff.1 (mapM_forall₂ hl)).imp fun x m hx => ?_⟩
  · split at h₄
    · cases h₄
    · cases h₄; rfl
  · simp only [id_eq] at hx
    cases choice : (if only.isEmpty then x.shown.isNone else only.contains x.name) with
    | false =>
      rw [choice] at hx
      cases hx
      exact ⟨.exact, .inl rfl⟩
    | true =>
      rw [choice] at hx
      replace hx : (x.cut (b.knife c f) _ f).map _ = .ok m := hx
      cases e : x.cut (b.knife c f) (tool.carried _) f with
      | error _ => rw [e] at hx; cases hx
      | ok l =>
        rw [e] at hx
        cases hx
        obtain rfl | rfl := Spec.cutBody_holds _ _ _ _ _ e
        exacts [⟨_, .inl rfl⟩, ⟨_, .inr rfl⟩]

theorem Spec.solidSplitBodies_holds : Spec.solidSplitBodies := fun s t tool f h => by
  obtain ⟨box, c₀, c, l, h₀, hn, hc, ht, hl⟩ := Spec.splitBodies_holds _ _ _ _ _ h
  cases hl with
  | cons h1 h2 =>
    cases h2
    refine ⟨box, c₀, c, h₀, hn, hc, ?_⟩
    rw [ht, Bodies.cutList_eq]
    · exact h1.imp fun _ => Or.imp (fun e => by simp [e]) fun e => by simp [e]
    · obtain ⟨k, rfl | rfl⟩ := h1
      · simp
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map]
        have e : Body.name ∘ (·.marked k) = Body.name := funext fun x => (Spec.markedBody_holds x k).1
        rw [e]
        exact Bodies.halves_nodup ..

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
    obtain ⟨s, hs, hy⟩ := bind_eq_ok.1 hx
    obtain ⟨_, ht, hz⟩ := bind_eq_ok.1 hy
    obtain ⟨hr, e⟩ := sound_eq_ok.1 ht
    cases hz
    refine .inr ⟨by simpa using hn, s, ?_, hr, by rw [e]⟩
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
  simp only [Bodies.splitAs, List.contains_iff_mem]

theorem Spec.oneBody_holds : Spec.oneBody := fun _ _ => rfl

theorem Spec.builtBody_holds : Spec.builtBody := fun _ _ => ⟨_, rfl⟩

theorem Spec.anyBody_holds : Spec.anyBody := fun n x y h => by
  simp only [Body.ofAny] at h
  split at h
  · cases h
  cases h
  cases x
  case solid => exact ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩
  all_goals exact ⟨rfl, .inr ⟨_, rfl⟩⟩

theorem Spec.oneBuilt_holds : Spec.oneBuilt := fun x n t h => by
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨y, hy, rfl⟩

theorem Spec.besideBodies_holds : Spec.besideBodies := fun b t n x h => by
  simp only [Bodies.beside] at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  cases h
  exact ⟨y, rfl, (Spec.anyBody_holds _ _ _ hy).2⟩

private theorem ifSolid_eq_ok {α : Type} {b : Loft.Built} {o w : String} {f : Solid → Res α} {t : α}
    (h : b.ifSolid o w f = .ok t) : ∃ s, b = .solid s ∧ f s = .ok t := by
  cases b
  case solid => exact ⟨_, rfl, h⟩
  all_goals cases h

private theorem ifSolid_map {b t : Loft.Built} {o w : String} {f : Solid → Res Solid}
    (h : b.ifSolid o w (fun s => return .solid (← f s)) = .ok t) : ∃ s u, b = .solid s ∧ f s = .ok u ∧ t = .solid u := by
  obtain ⟨s, hs, h⟩ := ifSolid_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨s, u, hs, hu, rfl⟩

theorem Spec.roundBuilt_holds : Spec.roundBuilt := fun _ _ _ _ h => ifSolid_map h

theorem Spec.easedBuilt_holds : Spec.easedBuilt := fun _ _ _ _ h => ifSolid_map h

theorem Spec.chamferBuilt_holds : Spec.chamferBuilt := fun _ _ _ _ _ h => ifSolid_map h

theorem Spec.shellBuilt_holds : Spec.shellBuilt := fun _ _ _ _ h => ifSolid_map h

theorem Spec.draftBuilt_holds : Spec.draftBuilt := fun _ _ _ _ _ _ h => ifSolid_map h

theorem Spec.splitBuilt_holds : Spec.splitBuilt := fun _ _ _ _ h => ifSolid_eq_ok h

theorem Spec.calledBodies_holds : Spec.calledBodies := fun b t f h => by
  simp only [Named.called] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  refine (mapM_forall₂ hr).imp fun x y hx => ?_
  split at hx
  · cases hx; exact ⟨rfl, rfl⟩
  obtain ⟨_, hs, hx⟩ := bind_eq_ok.1 hx
  obtain ⟨-, rfl⟩ := sound_eq_ok.1 hs
  split at hx <;> cases hx
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, x.solid.bare_called f⟩

theorem Spec.soundBodies_holds : Spec.soundBodies := fun x t f h => by
  cases x with
  | error e => simp [feature, Except.bind, Except.mapError] at h
  | ok b =>
    have h : instNamedBodies.called f b = .ok t := by
      simp only [feature, Except.bind] at h
      cases hb : instNamedBodies.called f b with
      | error e => rw [hb] at h; cases h
      | ok u => rw [hb] at h; exact h
    simp only [Named.called] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
    cases h
    have made : List.Forall₂ (fun (_ y : Body) => y.shown = none → y.solid.refusal? = none) b.list r := (mapM_forall₂ hr).imp fun x y hx hy => by
      split at hx
      · rename_i shown
        cases hx
        simp [hy] at shown
      obtain ⟨_, hs, hx⟩ := bind_eq_ok.1 hx
      obtain ⟨hn, rfl⟩ := sound_eq_ok.1 hs
      split at hx <;> cases hx
      · exact hn
      · exact (x.solid.refusal?_called f).trans hn
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact List.Forall₂.get made (made.length_eq ▸ hi) hi

end LeanKernel
