import LeanKernel.Repeats
import Proofs.Copies
import Proofs.Joining

/-!
# Holes repeated in a pattern

In this file we prove what a repeated hole takes away: nothing but images, by isometries of space, of solids that the features it
repeats took away from the part. That each copy is there is tested and not proved.

## Main definitions

* `LeanKernel.IsTakenCopy`: a solid is the image by an isometry of one that a feature took away.

## Main statements

* `LeanKernel.Spec.repeatedRecipe`: a solid with a repeated hole is the solid with such images cut away.
* `LeanKernel.Spec.repeatedBodies`: each body keeps its place and its name, and has some of these images cut away.

Each is a `Prop`, proved by the theorem named after it with `_holds`, and so are those for the patterns along directions, round
an axis and in six directions.

## Tags

hole, pattern, copy, isometry
-/

open Set

namespace LeanKernel

/-- The points of `u` are the image, by an isometry of space, of a solid that one of `features` took away from one of `parts`. -/
def IsTakenCopy (parts : List Solid) (features : List String) (u : Solid) : Prop :=
  ∃ f ∈ features, ∃ s ∈ parts, ∃ a ∈ s.takenBy f, ∃ e : Space ≃ᵢ Space, u.points = e '' a.points

namespace Spec

/-- A solid with a repeated hole is the solid with images of what the features took away from it cut away. -/
def repeatedRecipe : Prop := ∀ (s t : Solid) (features : List String) (p : Pattern) (without : List String) (n : String),
  s.Fit → p.Fit → s.repeated features p without n = .ok t →
    ∃ l, t = Solid.cuts s l ∧ ∀ u ∈ l, IsTakenCopy [s] features u

/-- `repeatedRecipe` for the pattern along directions. -/
def repeatedAlongRecipe : Prop := ∀ (s t : Solid) (features : List String) (d e : P3) (x y : Surd) (m k : ℕ) (without : List String)
  (n : String), s.Fit → d.Fit → x.Fit → e.Fit → y.Fit → s.repeatedAlong features d x m e y k without n = .ok t →
    ∃ l, t = Solid.cuts s l ∧ ∀ u ∈ l, IsTakenCopy [s] features u

/-- `repeatedRecipe` for the pattern round an axis. -/
def repeatedAroundRecipe : Prop := ∀ (s t : Solid) (features : List String) (axis : Axis) (count : ℕ) (angle : ℚ) (without : List String)
  (n : String), s.Fit → axis.point.Fit → axis.dir.Fit → s.repeatedAround features axis count angle without n = .ok t →
    ∃ l, t = Solid.cuts s l ∧ ∀ u ∈ l, IsTakenCopy [s] features u

/-- `repeatedRecipe` for the pattern in six directions. -/
def repeatedSixWaysRecipe : Prop := ∀ (s t : Solid) (features : List String) (centre : P3) (without : List String) (n : String),
  s.Fit → centre.Fit → s.repeatedSixWays features centre without n = .ok t →
    ∃ l, t = Solid.cuts s l ∧ ∀ u ∈ l, IsTakenCopy [s] features u

/-- What `t` is of `b` where images of what `features` took away from the bodies of `b` are cut away from some of them: each body
keeps its place and its name. -/
def RepeatedIn (b t : Bodies) (features : List String) : Prop :=
  ∃ tools, (∀ u ∈ tools, IsTakenCopy (b.list.map (·.solid)) features u) ∧
    List.Forall₂ (fun x y => y.name = x.name ∧ ∃ l, l.Sublist tools ∧ y.solid.bare = (Solid.cuts x.solid l).bare) b.list t.list

/-- A hole repeated in a part of several bodies cuts images of what the features took away from some of the bodies. -/
def repeatedBodies : Prop := ∀ (b t : Bodies) (features : List String) (p : Pattern) (only without : List String) (n : String),
  (∀ x ∈ b.list, x.solid.Fit) → p.Fit → b.repeated features p only without n = .ok t → RepeatedIn b t features

/-- `repeatedBodies` for the pattern along directions. -/
def repeatedAlongBodies : Prop := ∀ (b t : Bodies) (features : List String) (d e : P3) (x y : Surd) (m k : ℕ)
  (only without : List String) (n : String), (∀ x ∈ b.list, x.solid.Fit) → d.Fit → x.Fit → e.Fit → y.Fit →
    b.repeatedAlong features d x m e y k only without n = .ok t → RepeatedIn b t features

/-- `repeatedBodies` for the pattern round an axis. -/
def repeatedAroundBodies : Prop := ∀ (b t : Bodies) (features : List String) (axis : Axis) (count : ℕ) (angle : ℚ)
  (only without : List String) (n : String), (∀ x ∈ b.list, x.solid.Fit) → axis.point.Fit → axis.dir.Fit →
    b.repeatedAround features axis count angle only without n = .ok t → RepeatedIn b t features

/-- `repeatedBodies` for the pattern in six directions. -/
def repeatedSixWaysBodies : Prop := ∀ (b t : Bodies) (features : List String) (centre : P3) (only without : List String) (n : String),
  (∀ x ∈ b.list, x.solid.Fit) → centre.Fit → b.repeatedSixWays features centre only without n = .ok t → RepeatedIn b t features

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem mem_mapM {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], _, h, y, hy => by cases h; simp at hy
  | x :: l, r, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨z, hz, h⟩ := bind_eq_ok.1 h
    obtain ⟨zs, hs, h⟩ := bind_eq_ok.1 h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨w, hw, h⟩ := mem_mapM hs y hy
      exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

namespace Solid

/-- What a feature took away from a solid of fit numbers has fit numbers. -/
theorem fit_takenBy {s a : Solid} {f : String} (hs : s.Fit) (h : a ∈ s.takenBy f) : a.Fit := by
  have go : ∀ (s : Solid) (m : Exactness), s.Fit → a ∈ Solid.takenBy.go f m s → a.Fit := by
    intro s
    induction s with
    | prim | refused => intro m _ h; simp [Solid.takenBy.go] at h
    | union b c hb hc | inter b c hb hc =>
      intro m hs h
      simp only [Solid.takenBy.go, List.mem_append] at h
      exact h.elim (hb m hs.1) (hc m hs.2)
    | diff b c hb _ =>
      intro m hs h
      simp only [Solid.takenBy.go, List.mem_append] at h
      refine h.elim (hb m hs.1) fun h => ?_
      split at h
      · rw [List.mem_singleton.1 h]
        exact fit_of_bare (bare_withMark _ _) hs.2
      · simp at h
    | note n s ih => intro m hs h; exact ih _ hs h
  exact go s .exact hs h

private theorem mem_once {g : List Solid → Solid → Bool} : ∀ (l r : List Solid) (a : Solid),
    a ∈ l.foldl (fun l t => if g l t then l else l ++ [t]) r → a ∈ r ∨ a ∈ l
  | [], _, _, h => .inl h
  | t :: l, r, a, h => by
    rcases mem_once l _ a h with h | h
    · dsimp only at h
      split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
    · exact .inr (List.mem_cons_of_mem _ h)

/-- Each copy is the image by an isometry of something that one of the features took away. -/
theorem isTakenCopy_of_mem {parts l : List Solid} {features : List String} {c : List Copy} {n : String} (hs : ∀ s ∈ parts, s.Fit)
    (hc : ∀ x ∈ c, x.Fit) (h : Solid.takenCopies parts features c n = .ok l) : ∀ u ∈ l, IsTakenCopy parts features u := by
  simp only [Solid.takenCopies] at h
  split at h
  · simp [bind, Except.bind] at h
  obtain ⟨tools, ht, h⟩ := bind_eq_ok.1 h
  split at h
  · simp [bind, Except.bind] at h
  obtain ⟨made, hm, h⟩ := bind_eq_ok.1 h
  cases h
  intro u hu
  obtain ⟨m, hmem, hu⟩ := List.mem_flatten.1 hu
  obtain ⟨a, ha, hm⟩ := mem_mapM hm m hmem
  obtain ⟨x, hx, hu⟩ := mem_mapM hm u hu
  obtain ⟨k, hk, ha⟩ := List.mem_flatten.1 ha
  obtain ⟨f, hf, hk⟩ := mem_mapM ht k hk
  split at hk
  · simp [bind, Except.bind] at hk
  cases hk
  obtain ⟨s, hsm, ha⟩ := List.mem_flatMap.1 ((mem_once _ _ _ ha).resolve_left (by simp))
  have fa : (a.numberedBy n x.number (features.length == 1)).Fit := fit_of_bare (bare_numberedBy ..) (fit_takenBy (hs s hsm) ha)
  obtain ⟨e, he, -⟩ := Spec.copyPlaced_holds x _ u (hc x (List.mem_of_mem_filter hx)) fa hu
  exact ⟨f, hf, s, hsm, a, ha, e, he.trans (by rw [points_of_bare (bare_numberedBy a n x.number _)])⟩

end Solid

theorem Spec.repeatedRecipe_holds : Spec.repeatedRecipe := fun s t features p without n hs hp h => by
  simp only [Solid.repeated, Res.asked_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  refine ⟨l, ?_, Solid.isTakenCopy_of_mem (by simpa using hs) (Pattern.fit_copiesBut hp hc) hl⟩
  repeat' first
    | (cases h; done)
    | (cases h; rfl)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h

theorem Spec.repeatedAlongRecipe_holds : Spec.repeatedAlongRecipe := fun s t features d e x y m k without n hs hd hx he hy h =>
  Spec.repeatedRecipe_holds s t features (.along d x m e y k) without n hs ⟨hd, hx, he, hy⟩ h

theorem Spec.repeatedAroundRecipe_holds : Spec.repeatedAroundRecipe := fun s t features axis count angle without n hs hp hd h =>
  Spec.repeatedRecipe_holds s t features (.around axis count angle) without n hs ⟨hp, hd⟩ h

theorem Spec.repeatedSixWaysRecipe_holds : Spec.repeatedSixWaysRecipe := fun s t features centre without n hs hc h =>
  Spec.repeatedRecipe_holds s t features (.sixWays centre) without n hs hc h

theorem Spec.repeatedBodies_holds : Spec.repeatedBodies := fun b t features p only without n hs hp h => by
  simp only [Bodies.repeated, Res.asked_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  exact ⟨l, Solid.isTakenCopy_of_mem (by simpa using hs) (Pattern.fit_copiesBut hp hc) hl, Spec.cutByEachBodies_holds _ _ _ _ _ h⟩

theorem Spec.repeatedAlongBodies_holds : Spec.repeatedAlongBodies :=
  fun b t features d e x y m k only without n hs hd hx he hy h =>
    Spec.repeatedBodies_holds b t features (.along d x m e y k) only without n hs ⟨hd, hx, he, hy⟩ h

theorem Spec.repeatedAroundBodies_holds : Spec.repeatedAroundBodies := fun b t features axis count angle only without n hs hp hd h =>
  Spec.repeatedBodies_holds b t features (.around axis count angle) only without n hs ⟨hp, hd⟩ h

theorem Spec.repeatedSixWaysBodies_holds : Spec.repeatedSixWaysBodies := fun b t features centre only without n hs hc h =>
  Spec.repeatedBodies_holds b t features (.sixWays centre) only without n hs hc h

end LeanKernel
