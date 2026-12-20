import LeanKernel.Tags

/-!
# The names of the faces line up with the faces

`Brep.faceTags` names the faces of a boundary, and a reader matches each name to a face by its place in `Brep.faces`.
In this file we state that the two lists line up: they have the same length, and each name gives the surface and the
side of the face in its place.

## Main statements

* `LeanKernel.Spec.faceTagsAligned`: the names of `Brep.faceTags` and the faces of `Brep.faces` line up, entry for entry.

The statement is proved here, as `Brep.faceTags_faces`.

## Tags

tag, name, face, provenance
-/

/-- Where `l.filterMapM f` gives `r` in `Except`, and every value `f` gives on a member of `l` is, after `h`, what `g`
gives there, `r` after `h` is `l.filterMap g`. -/
private theorem List.map_of_filterMapM_eq_ok {α β γ ε : Type _} {f : α → Except ε (Option β)} {g : α → Option γ}
    {h : β → γ} : ∀ (l : List α) {r : List β}, (∀ a ∈ l, ∀ x, f a = .ok x → x.map h = g a) →
      l.filterMapM f = .ok r → r.map h = l.filterMap g
  | [], r, _, hr => by
    simp only [List.filterMapM_nil] at hr
    cases hr; rfl
  | a :: l, r, hf, hr => by
    rw [List.filterMapM_cons] at hr
    cases hfa : f a with
    | error e => rw [hfa] at hr; cases hr
    | ok x =>
      have hx := hf a (List.mem_cons_self ..) x hfa
      rw [hfa] at hr
      cases hl : l.filterMapM f with
      | error e => cases x <;> simp [hl] at hr <;> cases hr
      | ok r' =>
        have ih := List.map_of_filterMapM_eq_ok l (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hl
        cases x with
        | none =>
          simp only [hl] at hr
          cases hr
          simp only [Option.map_none] at hx
          simp [← hx, ih]
        | some y =>
          simp only [hl] at hr
          cases hr
          simp only [Option.map_some] at hx
          simp [← hx, ih]

namespace LeanKernel

namespace Spec

/-- Where the faces of the boundary `b` are `fs`, the names that `b.faceTags s` gives line up with them, for any recipe
`s`: there are as many, and the name in each place gives the surface of `b` and the side of the face in that place. -/
def faceTagsAligned : Prop := ∀ (b : Brep) (s : Solid) (fs : List Face), b.faces = .ok fs →
  (b.faceTags s).map (fun t => (b.surfs[t.surf]?, t.out)) = fs.map fun f => (some f.surf, f.out)

end Spec

/-- The hypothesis of `Spec.faceTagsAligned` can be met by a boundary with a face: that of a ball, one whole sphere, has
one face. -/
example : ∃ fs, (⟨[.sphere (vec 0 0 0) 1], [], [(0, true)], .exact⟩ : Brep).faces = .ok fs ∧ fs.length = 1 :=
  ⟨_, rfl, rfl⟩

/-- The names that `Brep.faceTags` gives line up with the faces of `Brep.faces`. -/
theorem Brep.faceTags_faces : Spec.faceTagsAligned := by
  intro b s fs hfs
  simp only [Brep.faces, bind, Except.bind, pure, Except.pure] at hfs
  split at hfs
  · cases hfs
  rename_i made hm
  cases hfs
  simp only [Brep.faceTags, Brep.faceSides, List.map_map, List.map_append]
  congr 1
  · rw [List.map_of_filterMapM_eq_ok _ _ hm, List.map_filterMap]
    rintro ⟨t, i, out⟩ ha x hx
    have hi : b.surfs[i]? = some t := by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨⟨t', i'⟩, hm', h | h⟩ := ha <;> cases h <;> exact List.mem_zipIdx_iff_getElem?.1 hm'
    simp only at hx ⊢
    split at hx
    · rename_i h
      cases hx
      simp only [List.isEmpty_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
      have : (b.edges.any fun e => e.uses.any fun u => decide (u.surf = i) && decide (u.out = out)) = false := by
        simpa [List.any_eq_false] using h
      simp [this]
    · rename_i h
      split at hx
      · cases hx
      · cases hx
        simp only [List.isEmpty_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
        have : (b.edges.any fun e => e.uses.any fun u => decide (u.surf = i) && decide (u.out = out)) = true := by
          simpa [List.any_eq_true] using h
        simp [this, hi]
  · generalize b.whole = l
    induction l with
    | nil => rfl
    | cons w l ih =>
      obtain ⟨i, out⟩ := w
      simp only [List.getElem?_map] at ih
      by_cases h : i < b.surfs.length
      · simp [h, ih]
      · simp [h, ih]

end LeanKernel
