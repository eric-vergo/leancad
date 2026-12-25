import LeanKernel.Edit
import Proofs.Bare

/-!
# Names of surfaces change nothing but names

An operation that makes a solid from another puts the names of its surfaces in a note around it (`Note.sides`). In this
file we state and prove that this changes no point, no boundary and no report, that a face carries only names that the
recipe gives, and that a placed recipe has its notes placed with it.

## Main statements

* `LeanKernel.Spec.namesAlone`: `Solid.renamed`, `Solid.carrying` and `Solid.withSides` change neither a recipe without
  its notes nor its least mark.
* `LeanKernel.Spec.sameBare`: two recipes that differ in their names alone have one boundary and one report. So a name
  may be left out of what a recipe is looked up by, and its least mark may not.
* `LeanKernel.Spec.namingAlone`: `Solid.naming` changes only names, for an operation that does not read them.
* `LeanKernel.Spec.faceTagsGiven`: a face carries only tags of the recipe.
* `LeanKernel.Spec.placedNote`: the notes of a placed recipe are its notes, with the surfaces they name placed.

Each statement is proved here, as `Spec.namesAlone_holds` and so on. Which names a new face gets is not stated here: that
rests on the tests in `Tests/Names.lean`.

## Tags

name, tag, note, face
-/

namespace LeanKernel

namespace Spec

/-- What gives a recipe names changes neither the recipe without its notes nor its least mark. -/
def namesAlone : Prop := ∀ (made s : Solid) (shown : List Surf) (l : Unit → List (Surf × List String)),
  ((made.withSides (l ())).bare = made.bare ∧ (made.withSides (l ())).exactness = made.exactness) ∧
  ((made.renamed s l).bare = made.bare ∧ (made.renamed s l).exactness = made.exactness) ∧
  (made.carrying shown s l).bare = made.bare ∧ (made.carrying shown s l).exactness = made.exactness

/-- Two recipes that are the same without their notes, and whose least marks are the same, have the same points, and the
kernel finds the same boundary and gives the same report for them. -/
def sameBare : Prop := ∀ s t : Solid, s.bare = t.bare → s.exactness = t.exactness →
  s.points = t.points ∧ Brep.make s = Brep.make t ∧ s.report = t.report

/-- Where an operation gives the same for two recipes that differ in their names alone, up to names, `Solid.naming` gives
what the operation gives, up to names, or the same refusal. -/
def namingAlone : Prop := ∀ (s : Solid) (name : String) (change : Solid → Res Solid),
  (∀ t : Solid, t.bare = s.bare → t.exactness = s.exactness →
    (change t).map (fun u => (u.bare, u.exactness)) = (change s).map fun u => (u.bare, u.exactness)) →
  (s.naming name change).map (fun u => (u.bare, u.exactness)) = (change s).map fun u => (u.bare, u.exactness)

/-- Every tag that a face of a boundary carries is a tag of the recipe. -/
def faceTagsGiven : Prop := ∀ (b : Brep) (s : Solid), ∀ f ∈ b.faceTags s, ∀ x ∈ f.tags, x ∈ s.tags

/-- Where a recipe is mapped, so is the recipe with a note on it, and its note names the images of the surfaces. -/
def placedNote : Prop := ∀ (G : Surf → Surf) (g : Box → Box) (n : Note) (s t : Solid),
  s.mapped (fun u => .ok (G u, false)) g = .ok t →
    (Solid.note n s).mapped (fun u => .ok (G u, false)) g =
      .ok (.note { n with sides := n.sides.map fun (u, l) => (G u, l) } t)

end Spec

namespace Solid

theorem bare_renoted (g : Note → Note) (s : Solid) : (s.renoted g).bare = s.bare := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => simp only [renoted, bare, iha, ihb]
  | note n s ih =>
    simp only [renoted]
    split <;> exact ih

theorem exactness_renoted {g : Note → Note} (hg : ∀ n, (g n).mark = n.mark) (s : Solid) :
    (s.renoted g).exactness = s.exactness := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => simp only [renoted, exactness, iha, ihb]
  | note n s ih =>
    simp only [renoted]
    split
    · rename_i h
      have hm : n.mark = .exact := by rw [← hg n, h]
      rw [ih, exactness_note, hm, Exactness.exact_min]
    · rw [exactness_note, exactness_note, hg, ih]

theorem bare_withSides (s : Solid) (l : List (Surf × List String)) : (s.withSides l).bare = s.bare := by
  unfold withSides; split <;> rfl

theorem exactness_withSides (s : Solid) (l : List (Surf × List String)) :
    (s.withSides l).exactness = s.exactness := by
  unfold withSides
  split
  · rfl
  · exact Exactness.exact_min _

theorem bare_unnamed (s : Solid) : s.unnamed.bare = s.bare := bare_renoted _ s

theorem exactness_unnamed (s : Solid) : s.unnamed.exactness = s.exactness :=
  exactness_renoted (g := fun n => { mark := n.mark, remarks := n.remarks }) (fun _ => rfl) s

theorem bare_renamed (made s : Solid) (l : Unit → List (Surf × List String)) : (made.renamed s l).bare = made.bare := by
  unfold renamed
  split
  · rfl
  · rw [bare_withSides, bare_unnamed]

theorem exactness_renamed (made s : Solid) (l : Unit → List (Surf × List String)) :
    (made.renamed s l).exactness = made.exactness := by
  unfold renamed
  split
  · rfl
  · rw [exactness_withSides, exactness_unnamed]

theorem bare_carrying (made : Solid) (shown : List Surf) (s : Solid)
    (l : Unit → List (Surf × List String)) : (made.carrying shown s l).bare = made.bare := by
  simp only [carrying]
  split
  · rw [bare_withSides]
  · split
    · rfl
    · rw [bare_withSides, bare_unnamed]

theorem exactness_carrying (made : Solid) (shown : List Surf) (s : Solid)
    (l : Unit → List (Surf × List String)) : (made.carrying shown s l).exactness = made.exactness := by
  simp only [carrying]
  split
  · rw [exactness_withSides]
  · split
    · rfl
    · rw [exactness_withSides, exactness_unnamed]

theorem endless_bare (s : Solid) : s.bare.endless = s.endless := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb => simp only [bare, endless, iha, ihb]
  | diff a b iha ihb => simp only [bare, endless, iha]
  | inter a b iha ihb =>
    have h := sides?_bare (.inter a b)
    simp only [bare] at h
    simp only [bare, endless, iha, ihb, h]
  | note n s ih => exact ih

end Solid

theorem Brep.checked_bare (s : Solid) : Brep.checked s.bare = Brep.checked s := by
  have e : Brep.endless s.bare = Brep.endless s := by
    unfold Brep.endless; rw [Solid.endlessSurfs, Solid.endless_bare]; rfl
  unfold Brep.checked
  rw [Solid.no_bare, Solid.bounded_bare, e]

/-- The boundary of a recipe is told by the recipe without its notes and its least mark. -/
theorem Brep.make_eq_of_bare {s t : Solid} (h : s.bare = t.bare) (e : s.exactness = t.exactness) :
    Brep.make s = Brep.make t := by
  rw [Brep.make_eq, Brep.make_eq, ← Brep.checked_bare s, ← Brep.checked_bare t, h, e]

theorem Solid.report_eq_of_bare {s t : Solid} (h : s.bare = t.bare) (e : s.exactness = t.exactness) :
    s.report = t.report := by
  unfold Solid.report
  rw [Brep.make_eq_of_bare h e]

theorem Spec.namesAlone_holds : Spec.namesAlone := fun made s shown l =>
  ⟨⟨made.bare_withSides _, made.exactness_withSides _⟩, ⟨made.bare_renamed s l, made.exactness_renamed s l⟩,
    made.bare_carrying shown s l, made.exactness_carrying shown s l⟩

theorem Spec.sameBare_holds : Spec.sameBare := fun s t h e =>
  ⟨by rw [← s.points_bare, ← t.points_bare, h], Brep.make_eq_of_bare h e, Solid.report_eq_of_bare h e⟩

/-- The least mark is needed in `Spec.sameBare`: a ball and the ball with a note that says it is rounded are the same
without notes, and their least marks differ. -/
example : ∃ s t : Solid, s.bare = t.bare ∧ s.exactness ≠ t.exactness :=
  ⟨.prim [(.sphere (vec 0 0 0) 1, false)] none, .note { mark := .rounded } (.prim [(.sphere (vec 0 0 0) 1, false)] none),
    rfl, nofun⟩

theorem Spec.namingAlone_holds : Spec.namingAlone := fun s name change h => by
  simp only [Solid.naming]
  rw [← h _ (s.bare_withSides _) (s.exactness_withSides _)]
  generalize change _ = r
  cases r with
  | error => rfl
  | ok u =>
    change Except.ok _ = Except.ok _
    dsimp only
    rw [Solid.bare_withSides, Solid.exactness_withSides, Solid.bare_renoted, Solid.exactness_renoted]
    exact fun _ => rfl

/-! ### Names that faces carry -/

theorem Surf.mem_of_mem_tagsIn {t : Surf} {l : List (Surf × List String)} {x : String} (h : x ∈ t.tagsIn l) :
    ∃ p ∈ l, x ∈ p.2 := by
  simp only [Surf.tagsIn, List.mem_eraseDups, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨p, ⟨hp, -⟩, hx⟩ := h
  exact ⟨p, hp, hx⟩

theorem Solid.mem_tags_of_go (s : Solid) :
    ∀ (above : Surf → List String), ∀ p ∈ Solid.surfTags.go above s, ∀ x ∈ p.2, x ∈ above p.1 ∨ x ∈ s.tags := by
  induction s with
  | prim sides =>
    intro above p hp x hx
    simp only [Solid.surfTags.go, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact .inl hx
  | refused => intro _ p hp; cases hp
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    intro above p hp x hx
    simp only [Solid.surfTags.go, List.mem_append] at hp
    simp only [Solid.tags, List.mem_eraseDups, List.mem_append]
    rcases hp with hp | hp
    · exact (iha above p hp x hx).imp_right .inl
    · exact (ihb above p hp x hx).imp_right .inr
  | note n s ih =>
    intro above p hp x hx
    simp only [Solid.surfTags.go] at hp
    simp only [Solid.tags, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    rcases ih _ p hp x hx with h | h
    · split at h
      · obtain ⟨q, hq, hx⟩ := Surf.mem_of_mem_tagsIn h
        exact .inr (.inl (.inr ⟨q, hq, hx⟩))
      · simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (.inl (.inl h))
        · obtain ⟨q, hq, hx⟩ := Surf.mem_of_mem_tagsIn h
          exact .inr (.inl (.inr ⟨q, hq, hx⟩))
    · exact .inr (.inr h)

theorem Spec.faceTagsGiven_holds : Spec.faceTagsGiven := fun b s f hf x hx => by
  simp only [Brep.faceTags, List.mem_map] at hf
  obtain ⟨⟨i, out⟩, -, rfl⟩ := hf
  simp only [List.getElem?_map] at hx
  cases h : b.surfs[i]? with
  | none => simp [h] at hx
  | some t =>
    simp only [h, Option.map_some, Option.getD_some] at hx
    obtain ⟨p, hp, hx⟩ := Surf.mem_of_mem_tagsIn hx
    exact (s.mem_tags_of_go _ p hp x hx).resolve_left (List.not_mem_nil)

theorem Spec.placedNote_holds : Spec.placedNote := fun G g n s t h => by
  simp only [Solid.mapped, h, bind, Except.bind, pure, Except.pure, Note.moved, List.map_cons, List.map_nil,
    ← List.map_eq_flatMap]

end LeanKernel
