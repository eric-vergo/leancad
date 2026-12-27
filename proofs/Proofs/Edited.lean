import Proofs.Alike
import Proofs.Bare
import Proofs.Between
import Proofs.Names

/-!
# Faces deleted and moved

The kernel edits the faces of a solid by `Solid.edited`. In this file we prove that it loses nothing: an edit that changes no face
gives the solid itself, whatever its surfaces, and one that only moves faces gives the recipe with these surfaces
replaced in it. Where a surface without a face would bound that, it may give the solid that the faces describe instead,
moved with every face, edge and corner kept. Where faces are deleted, the solid is described by the faces left first
(`Solid.fromFaces`), and we prove that this has the points of the solid outside the regions that it names.

## Main statements

* `LeanKernel.Solid.edited_unchanged`: an edit that gives every surface back gives the same points.
* `LeanKernel.Solid.edited_moved`: an edit that deletes no face replaces surfaces in the recipe, or keeps the shape of the boundary
  (`LeanKernel.Solid.Follows`).
* `LeanKernel.Solid.fromFaces_spec`: a flat solid described by its faces is the same outside the regions named.
* `LeanKernel.Solid.fromFaces_regular`: where no face is left out, it is the same solid, with the same volume.

## Goals

* `LeanKernel.Spec.fromFacesOpen`: in each region named, a deleted face passes: the solid has points there and lacks some.
* `LeanKernel.Spec.fromFacesCurved`: `fromFaces_spec` for every kind of surface. The kernel finds this by the boundaries
  of what one recipe has and the other has not (`Solid.matched`), so it rests on `Brep.make`.
* `LeanKernel.Spec.movesAlone`: a boundary moved with its shape kept bounds one solid at most.

All are stated here and not proved.

## Tags

face, edit, deletion, recipe
-/

open Set MeasureTheory

namespace LeanKernel

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

namespace Solid

private theorem no_of_make {s : Solid} {b : Brep} (h : Brep.make s = .ok b) : s.no = none := by
  unfold Brep.make Brep.checked at h
  cases k : s.no with
  | none => rfl
  | some w =>
    rw [k] at h
    cases h

theorem points_renamed (made s : Solid) (l : Unit → List (Surf × List String)) : (made.renamed s l).points = made.points := by
  rw [← points_bare, bare_renamed, points_bare]

/-- What `fromFaces` makes of a flat solid is a recipe shown to be alike with it outside the regions that come with it. -/
theorem fromFaces_alike {s t : Solid} (hs : s.Planar) {b c : Brep} {gone : List ℕ} {all : Bool}
    {left : List (List (Surf × Bool))} (h : s.fromFaces b gone all = .ok (t, c, left)) :
    ∃ made mark, t = made.withMark mark ∧ s.alike made left = true := by
  have flat : (s.surfsOf.all fun f => f matches .plane ..) = true := List.all_eq_true.2 fun f hf => by
    obtain ⟨n, d, rfl, -⟩ := hs f hf; rfl
  unfold fromFaces at h
  dsimp only at h
  obtain ⟨⟨made, c', open_, mark⟩, -, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
  cases h
  refine ⟨made, _, rfl, ?_⟩
  generalize (if gone.isEmpty = true then ([] : List Cell) else open_) = cells at hm ⊢
  split at hm
  next k => exact k
  · split at hm
    · cases hm
    next k => exact absurd flat k

/-- **Described by the faces left.** What `fromFaces` makes of a flat solid has its points, off its planes, outside the regions
that come with it. -/
theorem fromFaces_spec {s t : Solid} (hs : s.Planar) (no : s.no = none) {b c : Brep} {gone : List ℕ} {all : Bool}
    {left : List (List (Surf × Bool))} (h : s.fromFaces b gone all = .ok (t, c, left)) {z : Space}
    (hz : ∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0) :
    (∃ l ∈ left, z ∈ (prim l none).points) ∨ (z ∈ t.points ↔ z ∈ s.points) := by
  obtain ⟨made, mark, rfl, k⟩ := fromFaces_alike hs h
  rw [points_withMark']
  exact alike_spec hs no k hz

/-- With no face left out, no region is named. -/
theorem fromFaces_nil {s t : Solid} {b c : Brep} {all : Bool} {left : List (List (Surf × Bool))}
    (h : s.fromFaces b [] all = .ok (t, c, left)) : left = [] := by
  unfold fromFaces at h
  dsimp only at h
  obtain ⟨⟨made, c', open_, mark⟩, -, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
  cases h
  rfl

/-- **Described by all its faces, a flat solid is itself**, with the volume that it has. -/
theorem fromFaces_regular {s t : Solid} (hs : s.Planar) (no : s.no = none) {b c : Brep} {all : Bool}
    {left : List (List (Surf × Bool))} (h : s.fromFaces b [] all = .ok (t, c, left)) :
    t.regular = s.regular ∧ volume t.points = volume s.points := by
  obtain rfl := fromFaces_nil h
  obtain ⟨made, mark, rfl, k⟩ := fromFaces_alike hs h
  rw [regular, points_withMark']
  exact alike_regular hs no k

theorem swapped_spec {u t : Solid} {c : Brep} {moves : List (Surf × Surf)} {left : List (Surf × Bool)}
    (h : edited.swapped u moves left = .ok (t, c)) :
    ∃ r, replacing moves u = .ok r ∧ Brep.makeUnbounded r = .ok c ∧ t.points = r.points := by
  unfold edited.swapped at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  obtain ⟨c', hc, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  · cases h
    exact ⟨r, hr, hc, points_withMark' r _⟩

/-- The solid `t` has the points of the recipe `u` with the surfaces `moves` replaced, and its boundary is found to be `b` with
its faces moved, each face, edge and corner of it (`Brep.moves`). -/
def KeepsShape (u t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop := ∃ (r : Solid) (c : Brep),
  replacing moves u = .ok r ∧ Brep.makeUnbounded r = .ok c ∧ b.moves c (some <| edited.movedTo moves ·) = true ∧ t.points = r.points

theorem kept_spec {u t : Solid} {b : Brep} {moves : List (Surf × Surf)} (h : edited.kept u b moves = .ok t) :
    u.KeepsShape t b moves := by
  unfold edited.kept at h
  obtain ⟨⟨t', c⟩, hc, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · cases h
  next k =>
    cases h
    obtain ⟨r, hr, hc, e⟩ := swapped_spec hc
    exact ⟨r, c, hr, hc, by simpa using k, e⟩

/-- **What an edit that moves faces means.** The points of `t` are those of the recipe `s` with the surfaces `moves` replaced wherever
it has them. Or else they are those of what the faces of the boundary `b` of `s` describe, moved with their shape kept. -/
def Follows (s t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop :=
  (∃ r, replacing moves s = .ok r ∧ t.points = r.points) ∨
    ∃ u c all left, s.fromFaces b [] all = .ok (u, c, left) ∧ u.KeepsShape t b moves

theorem byFaces_spec {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (h : edited.byFaces s b moves = .ok t) :
    s.Follows t b moves := by
  have faces : ∀ {all t}, (do edited.kept (← s.fromFaces b [] all).1 b moves : Res Solid) = .ok t → s.Follows t b moves :=
    fun {all t} h => by
      obtain ⟨⟨u, c, l⟩, hu, h⟩ := bind_eq_ok.1 h
      exact .inr ⟨u, c, all, l, hu, kept_spec h⟩
  unfold edited.byFaces at h
  dsimp only at h
  split at h
  next h2 => cases h; exact faces h2
  · exact faces h

theorem replaced_spec {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (h : edited.replaced s b moves = .ok t) :
    s.Follows t b moves := by
  unfold edited.replaced at h
  split at h
  · exact byFaces_spec h
  next h1 =>
    obtain ⟨r, hr, -, e⟩ := swapped_spec h1
    split at h
    · cases h; exact .inl ⟨r, hr, e⟩
    · split at h
      · cases h
      · cases h; exact .inl ⟨r, hr, e⟩

/-- Where every surface is given back, what `changedOn` makes of the surfaces is these. -/
theorem changedOn_eq {b : Brep} {change : Surf → Res (Option Surf)} (hc : ∀ f, change f = .ok (some f)) {l : List (Option Surf)}
    (h : changedOn b change = .ok l) : l = b.surfs.map some := by
  have go : ∀ (k : ℕ) (surfs : List Surf) (l : List (Option Surf)), (surfs.zipIdx k).mapM (fun (s, i) => do
      let outs := (b.faceSides.filter (·.1 = i)).map (·.2)
      let asked := fun (out : Bool) => do
        let u := s.facingOut out
        return (← change u).map fun t => if t = u then s else t.facingOut out
      if !outs.contains false then return ← asked true
      let t ← asked false
      if outs.contains true then
        let one := match ← asked true, t with
          | some x, some y => x.same y == some false
          | none, none => true
          | _, _ => false
        if !one then refuse .invalid "a surface to be changed has the solid on either side of it, in faces that would not stay on one surface; change both alike, or neither" [.surf s]
      return t : Surf × ℕ → Res (Option Surf)) = .ok l → l = surfs.map some := by
    intro k surfs
    induction surfs generalizing k with
    | nil => intro l h; cases h; rfl
    | cons s surfs ih =>
      intro l h
      rw [List.zipIdx_cons, List.mapM_cons] at h
      obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
      obtain ⟨xs, hxs, h⟩ := bind_eq_ok.1 h
      cases h
      rw [ih _ _ hxs, List.map_cons]
      congr 1
      have asked : ∀ out, (do
          let u := s.facingOut out
          return (← change u).map fun t => if t = u then s else t.facingOut out : Res (Option Surf)) = .ok (some s) := fun out => by
        simp only [hc]
        change Except.ok (some (if _ then s else _)) = _
        rw [ite_eq_left rfl]
      dsimp only at hx
      split at hx
      · obtain ⟨y, hy, hx⟩ := bind_eq_ok.1 hx
        rw [hc] at hy
        cases hy
        cases hx
        exact congrArg some (ite_eq_left rfl)
      · obtain ⟨y, hy, hx⟩ := bind_eq_ok.1 hx
        obtain rfl := Except.ok.inj (hy.symm.trans (asked false))
        repeat' first
          | (cases hx; done)
          | (cases hx; rfl)
          | obtain ⟨_, _, hx⟩ := bind_eq_ok.1 hx
          | split at hx
  exact go 0 b.surfs l h

/-- An edit that deletes no face and moves none gives a recipe with the same points. -/
theorem edited_still {s t : Solid} {change : Surf → Res (Option Surf)} {b : Brep} {changed : List (Option Surf)}
    (hb : Brep.make s = .ok b) (hl : changedOn b change = .ok changed) (gone : edited.goneOf b changed = [])
    (moves : edited.movesOf b changed = []) (h : s.edited change = .ok t) : t.points = s.points := by
  rw [edited, Res.asked_eq_ok, hb] at h
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases e
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases hl.symm.trans e
  dsimp only at h
  rw [gone, moves] at h
  cases h
  exact points_withMark' s _

/-- **An edit that changes nothing gives the solid.** Where `change` gives every surface back, the result has the points of
the solid, whatever its surfaces are. -/
theorem edited_unchanged {s t : Solid} {change : Surf → Res (Option Surf)} (hc : ∀ f, change f = .ok (some f))
    (h : s.edited change = .ok t) : t.points = s.points := by
  have h' := h
  rw [edited, Res.asked_eq_ok] at h'
  obtain ⟨b, hb, h'⟩ := bind_eq_ok.1 h'
  obtain ⟨l, hl, -⟩ := bind_eq_ok.1 h'
  obtain rfl := changedOn_eq hc hl
  refine edited_still hb hl ?_ ?_ h
  · have : ((b.faceSides.map (·.1)).filter fun i => (b.surfs.map some)[i]? matches some none) = [] := by
      refine List.filter_eq_nil_iff.2 fun i _ => ?_
      rw [List.getElem?_map]
      cases b.surfs[i]? <;> simp
    exact congrArg List.eraseDups this
  · rw [edited.movesOf, List.filterMap_eq_nil_iff]
    rintro ⟨f, t⟩ m
    rw [List.zip_map_right, List.mem_map] at m
    obtain ⟨⟨g, g'⟩, m, e⟩ := m
    cases e
    obtain rfl : g = g' := by
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
      rw [List.getElem_zip] at e
      cases e; rfl
    simp

/-- **An edit that moves faces.** Where an edit deletes no face, it gives the recipe with the surfaces that it moves replaced, or else
the solid that the faces describe, moved with its shape kept. For a flat solid, that one is `s` itself before the
move (`fromFaces_regular`). -/
theorem edited_moved {s t : Solid} {change : Surf → Res (Option Surf)} {b : Brep} {changed : List (Option Surf)}
    (hb : Brep.make s = .ok b) (hl : changedOn b change = .ok changed) (gone : edited.goneOf b changed = [])
    (moves : edited.movesOf b changed ≠ []) (h : s.edited change = .ok t) :
    s.Follows t b (edited.movesOf b changed) := by
  rw [edited, Res.asked_eq_ok, hb] at h
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases e
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases hl.symm.trans e
  dsimp only at h
  rw [gone] at h
  split at h
  next c => exact absurd (by simpa using c) moves
  · obtain ⟨made, hm, h⟩ := bind_eq_ok.1 h
    cases h
    have e : ((made.renamed s fun _ => goneTo changed (b.faceSides.map (·.1)) (b.tagsOn s.surfTags)).withMark b.exactness).points =
        made.points := by rw [points_withMark', points_renamed]
    rcases replaced_spec hm with ⟨r, hr, k⟩ | ⟨u, c, all, l, hu, r, c', hr, hc, hm, k⟩
    · exact .inl ⟨r, hr, e.trans k⟩
    · exact .inr ⟨u, c, all, l, hu, r, c', hr, hc, hm, e.trans k⟩

/-- The theorem is about something: the block with two steps, flat and written with rational numbers, is edited with its side at
`x = 10` moved out to `11`. -/
example : (stepped true).Flat ∧ ((stepped true).edited fun t => .ok <| some <|
    if t = .plane (vec 1 0 0) 10 then .plane (vec 1 0 0) 11 else t).isOk = true := by
  refine ⟨fun f hf => ?_, by decide +kernel⟩
  have : ((stepped true).surfsOf.all fun f => f matches .plane ..) = true := by decide +kernel
  have := List.all_eq_true.1 this f hf
  cases f <;> simp at this ⊢

end Solid

namespace Spec

/-- Where faces of a flat solid are deleted, each region that `fromFaces` leaves open holds points of the solid and points that it
lacks. So a region that no deleted face passes through is never open, and stays as it is (`Solid.fromFaces_spec`). -/
def fromFacesOpen : Prop := ∀ (s t : Solid) (b c : Brep) (gone : List ℕ) (all : Bool) (left : List (List (Surf × Bool))),
  s.Fit → s.Flat → Brep.make s = .ok b → s.fromFaces b gone all = .ok (t, c, left) → ∀ l ∈ left,
    (interior ((Solid.prim l none).points ∩ s.points)).Nonempty ∧ (interior ((Solid.prim l none).points \ s.points)).Nonempty

/-- What `fromFaces` makes of a solid with curved faces, where it is not marked approximate, has its points, off its surfaces,
outside the regions that come with it. -/
def fromFacesCurved : Prop := ∀ (s t : Solid) (b c : Brep) (gone : List ℕ) (all : Bool) (left : List (List (Surf × Bool))),
  s.Fit → s.Proper → Brep.make s = .ok b → s.fromFaces b gone all = .ok (t, c, left) → t.exactness ≠ .approximate →
    ∀ z : Space, (∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0) →
      (∃ l ∈ left, z ∈ (Solid.prim l none).points) ∨ (z ∈ t.points ↔ z ∈ s.points)

/-- Two flat solids whose boundaries are both found to be `b` with its faces moved in the same way are one solid. So the moved
boundary says which solid it is, in whatever recipe that is written. -/
def movesAlone : Prop := ∀ (r r' : Solid) (b c c' : Brep) (move : Surf × Bool → Option (Surf × Bool)),
  r.Fit → r.Flat → r'.Fit → r'.Flat → Brep.make r = .ok c → Brep.make r' = .ok c' →
    b.moves c move = true → b.moves c' move = true → r.regular = r'.regular

end Spec
end LeanKernel
