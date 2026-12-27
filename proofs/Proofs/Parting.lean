import LeanKernel.Parting
import Proofs.Split.Bodies

/-!
# What several cuts in one feature give, and bodies left out

In this file we state and prove which bodies `Bodies.splitEach`, `Bodies.keep` and `Bodies.without` give. They choose by boundaries,
through `Bodies.split`, and put nothing of these into a recipe.

## Main definitions

* `LeanKernel.Bodies.Cuts`: the parts that splits by the tools of a list make of a part.

## Main statements

* `LeanKernel.Spec.splitEachBodies`: `splitEach` gives the recipes that splits by its tools, one after another, do.
* `LeanKernel.Spec.splitEachDivide`: the bodies that it gives divide what the bodies before did.
* `LeanKernel.Spec.keepBodies`, `LeanKernel.Spec.withoutBodies`: the bodies that are named, and the others, as they are.

## Tags

bodies, split, partition
-/

namespace LeanKernel

/-- `b.Cuts tools c` says that `c` is the part `b` after some splits, each by a tool of `tools`. -/
inductive Bodies.Cuts (b : Bodies) (tools : List Cutter) : Bodies → Prop
  | none : Cuts b tools b
  | split {c d : Bodies} (tool : Cutter) (only : List String) (name : String) :
    Cuts b tools c → tool ∈ tools → c.split tool only name = .ok d → Cuts b tools d

namespace Spec

/-- `splitEach` gives, in order, the recipes of a part that splits by its tools make. Only the names of the bodies are other ones. -/
def splitEachBodies : Prop := ∀ (b t : Bodies) (tools : List (String × Cutter)) (only : List String) (f : String),
  b.splitEach tools only f = .ok t → ∃ c, b.Cuts (tools.map (·.2)) c ∧ t.list.map (·.solid) = c.list.map (·.solid)

/-- The same of one solid. -/
def splitEachSolid : Prop := ∀ (s : Solid) (t : Bodies) (tools : List (String × Cutter)) (f : String),
  s.splitEach tools f = .ok t → ∃ c, (Bodies.mk [.of "" s]).Cuts (tools.map (·.2)) c ∧ t.list.map (·.solid) = c.list.map (·.solid)

/-- What `splitEach` gives divides what the bodies before did, if the tools are tame: together they are the same set, no two have an
interior point in common, and the volumes add up. -/
def splitEachDivide : Prop := ∀ (b t : Bodies) (A : Set Space) (tools : List (String × Cutter)) (only : List String) (f : String),
  b.Divide A → (∀ c ∈ tools, c.2.Tame) → b.splitEach tools only f = .ok t → t.Divide A

/-- `keep` gives the bodies that are named, as they are and in order, and there is one. -/
def keepBodies : Prop := ∀ (b t : Bodies) (l : List String), b.keep l = .ok t → t.list = b.list.filter (·.name ∈ l) ∧ l ≠ []

/-- `without` gives the bodies that are not named, as they are and in order, and there is one. -/
def withoutBodies : Prop := ∀ (b t : Bodies) (l : List String), b.without l = .ok t → t.list = b.list.filter (·.name ∉ l) ∧ t.list ≠ []

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

/-- What holds before a loop and is kept by each round that does not refuse holds after it. -/
private theorem forIn_eq_ok {α β : Type} {f : α → β → Res (ForInStep β)} {P : β → Prop} : ∀ {l : List α} {s t : β},
    (∀ a ∈ l, ∀ s r, P s → f a s = .ok r → ∃ u, r = .yield u ∧ P u) → P s → forIn l s f = .ok t → P t
  | [], _, _, _, hs, h => by cases h; exact hs
  | a :: l, s, t, hf, hs, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
    obtain ⟨u, rfl, hu⟩ := hf a List.mem_cons_self s r hs hr
    exact forIn_eq_ok (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hu h

private theorem of_mapError {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => exact congrArg _ (Except.ok.inj h)

private theorem named_solids (old : List String) (xs : List (Body × Bool)) :
    ((Bodies.distinguish old xs).map Prod.fst).map Body.solid = xs.map (·.1.solid) := by
  rw [List.map_map]
  symm
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (Bodies.distinguish_order old xs).imp fun _ _ he => (congrArg Body.solid he).symm

theorem Spec.splitEachBodies_holds : Spec.splitEachBodies := fun b t tools only f h => by
  unfold Bodies.splitEach at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  generalize List.map _ (List.filter _ b.list) = l at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨s, hs, h⟩ := bind_eq_ok.1 h
  cases h
  refine ⟨s.1, forIn_eq_ok (P := fun s => b.Cuts (tools.map (·.2)) s.1) (fun a ha s r hp hr => ?_) .none hs, ?_⟩
  · obtain ⟨d, hd, hr⟩ := bind_eq_ok.1 hr
    cases hr
    exact ⟨_, rfl, .split _ _ _ hp (List.mem_map_of_mem ha) (of_mapError hd)⟩
  · rw [named_solids, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    dsimp only [Function.comp_apply]
    split <;> rfl

theorem Spec.splitEachSolid_holds : Spec.splitEachSolid := fun _ _ tools f h =>
  Spec.splitEachBodies_holds _ _ tools [] f h

theorem Bodies.Cuts.divide {b c : Bodies} {tools : List Cutter} (h : b.Cuts tools c) {A : Set Space} (hb : b.Divide A)
    (ht : ∀ t ∈ tools, t.Tame) : c.Divide A := by
  induction h with
  | none => exact hb
  | split _ _ _ _ m e ih => exact ih.split (ht _ m) e

theorem Spec.splitEachDivide_holds : Spec.splitEachDivide := fun b t A tools only f hb ht h => by
  obtain ⟨c, hc, e⟩ := Spec.splitEachBodies_holds b t tools only f h
  have d := hc.divide hb fun t m => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact ht a ha
  refine d.congr ?_
  simpa [Function.comp_def] using congrArg (List.map Solid.regular) e

theorem Spec.keepBodies_holds : Spec.keepBodies := fun b t l h => by
  simp only [Bodies.keep, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  rename_i n
  cases h
  exact ⟨by simp, by simpa using n⟩

theorem Spec.withoutBodies_holds : Spec.withoutBodies := fun b t l h => by
  simp only [Bodies.without, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  rename_i n
  cases h
  exact ⟨by simp, by simpa using n⟩

end LeanKernel
