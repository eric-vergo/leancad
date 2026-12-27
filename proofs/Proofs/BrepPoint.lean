import LeanKernel.Brep

/-!
# Excluding face uses from the known sides

When the interval sides alone decide the recipe, `usesAt_eq_nil_of_noUse`
excludes a boundary in either direction at the sample. Thus `guardedUsesAt_eq`
holds for every input, including those for which `usesAt` refuses a decision.
-/

namespace LeanKernel.Brep

open scoped LeanKernel.Quick

/-- An unknown side may become known. A known side must stay the same. -/
private abbrev Preserves (x y : Option Bool) : Prop := x = none ∨ x = y

private theorem tell_preserves {f g : Nat → Option Bool} (h : ∀ i, Preserves (f i) (g i))
    (r : Rule) : Preserves (tell f r) (tell g r) := by
  induction r with
  | lit i flip =>
    rcases h i with e | e <;> simp [Preserves, tell, e]
  | all l =>
    simp only [tell]
    induction l with
    | nil => exact .inr rfl
    | cons p l ih =>
      obtain ⟨i, flip⟩ := p
      have hi := h i
      simp only [tell.all, Preserves] at hi ih ⊢
      grind
  | or a b ha hb | and a b ha hb | but a b ha hb =>
    simp only [tell, Preserves] at ha hb ⊢
    grind

private theorem faceAt_of_known {rule : Rule} {f g : Nat → Option Bool} {n i : Nat}
    (h : (tell f rule).isSome = true) (hi : f i = none) (ext : ∀ j, Preserves (f j) (g j)) :
    faceAt rule n i g = some none := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  have he (v : Bool) : settle rule (fun j => if j = i then some v else g j) n = some b := by
    have hp : ∀ j, Preserves (f j) (if j = i then some v else g j) := by
      intro j
      split
      · subst j; exact .inl hi
      · exact ext j
    have ht := tell_preserves (g := fun j => if j = i then some v else g j) hp rule
    rw [hb] at ht
    have eq := (ht.resolve_left (by simp)).symm
    rw [settle, eq]
    rfl
  rw [faceAt, he true, he false]
  simp

private def intervalSides (tab : List Surf) (on : List Nat) (p : P3) (i : Nat) : Option Bool :=
  let about : V3 Iv := V3.of p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, j) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains j then none else s.sideIv about).toArray
  (far[i]?).bind (·.get)

-- The exact check keeps only some of the indices masked by the interval check.
-- At those indices any result of stepping to either side preserves the decision.
private theorem no_face {tab : List Surf} {rule : Rule} {on kept : List Nat} {p : P3} {i : Nat}
    (h : noUse tab rule on p = true) (sub : ∀ j ∈ kept, j ∈ on) (hi : i ∈ kept)
    (jet : Surf → Option Bool) :
    let about : V3 Iv := V3.of p
    let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, j) : Surf × Nat) =>
      Thunk.mk fun _ => if kept.contains j then none else
        (s.sideIv about).orElse fun _ => told (s.side p)).toArray
    let near := (kept.filter (· ≠ i)).filterMap fun j => (tab[j]?).map fun t => (j, jet t)
    faceAt rule tab.length i (fun j => match near.lookup j with
      | some side => side
      | none => (far[j]?).bind (·.get)) = some none := by
  intro about far near
  have masked (j : Nat) (hj : j ∈ on) : intervalSides tab on p j = none := by
    cases ht : tab[j]? <;> simp [intervalSides, Thunk.get, ht, hj]
  refine faceAt_of_known (f := intervalSides tab on p) h (masked i (sub i hi)) ?_
  intro j
  by_cases hon : j ∈ on
  · exact .inl (masked j hon)
  have hk : j ∉ kept := fun h => hon (sub j h)
  have hn : near.lookup j = none := by
    apply List.lookup_eq_none_iff.mpr
    intro q hq
    obtain ⟨k, hmem, he⟩ := List.mem_filterMap.mp hq
    obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp he
    have hne : j ≠ k := by
      intro e
      exact hk (e.symm ▸ (List.mem_filter.mp hmem).1)
    simp [hne]
  rw [hn]
  cases ht : tab[j]? with
  | none => left; simp [intervalSides, ht]
  | some s =>
    cases hs : s.sideIv (V3.of p : V3 Iv) <;>
      simp [Preserves, intervalSides, far, about, ht, Thunk.get, hon, hk, hs]

private theorem empty_bind {α β : Type} {l : List α} {f : α → Res (List β)}
    {k : List (List β) → Res (List Use)}
    (h : ∀ i ∈ l, f i = .ok []) (hk : ∀ x, x.flatten = [] → k x = .ok []) :
    (l.mapM f >>= k) = .ok [] := by
  suffices ∃ x, l.mapM f = .ok x ∧ x.flatten = [] by
    obtain ⟨x, hx, ht⟩ := this
    rw [hx]
    exact hk x ht
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨x, hx, he⟩ := ih (fun j hj => h j (.tail _ hj))
    refine ⟨[] :: x, ?_, by simp [he]⟩
    rw [List.mapM_cons, h i (.head _), hx]
    rfl

/-- If the other surfaces decide the recipe, the current exact check
succeeds with no face uses, in every direction. -/
theorem usesAt_eq_nil_of_noUse {tab : List Surf} {rule : Rule} {on : List Nat} {p : P3}
    (h : noUse tab rule on p = true) (way : P3) :
    usesAt tab rule on p way = .ok [] := by
  unfold usesAt
  refine empty_bind ?_ ?_
  · intro i hi
    obtain ⟨s, hs, _⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true (List.mem_filter.mp hi).2)
    have stop := no_face h (fun _ hj => (List.mem_filter.mp hj).1) hi
    dsimp only
    rw [hs]
    dsimp only
    have left := stop (fun t => told (t.sideJet (s.step p ((s.grad p).cross way))))
    have right := stop (fun t => told (t.sideJet (s.step p (-((s.grad p).cross way)))))
    dsimp only at left right
    first
    | erw [left, right]
    | rw (config := { transparency := .all }) [left, right]
    rfl
  · intro x hx
    rw [hx]
    rfl

/-- The faster check gives exactly the existing answer, including refusals. -/
theorem guardedUsesAt_eq (g : Curve) (tab : List Surf) (rule : Rule) (on : List Nat)
    (p way : P3) :
    guardedUsesAt g tab rule on p way = usesAt tab rule on p way := by
  by_cases h : noUse tab rule on p = true
  · simp [guardedUsesAt, usesAt_eq_nil_of_noUse h]
  · simp [guardedUsesAt, h]

end LeanKernel.Brep
