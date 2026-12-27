import Proofs.Alike
import Proofs.Bare
import Proofs.Between
import Proofs.Names
import Proofs.Recipe

/-!
# Faces deleted and moved

The kernel edits the faces of a solid by `Solid.edited`. In this file we prove that it loses nothing and adds nothing. An edit that
changes no face gives the solid itself, whatever its surfaces. One that only moves faces of a flat solid keeps every face, edge and
corner, in each shell of the boundary. Or else faces pass others, and the result is the solid less all that its faces pass over going
in, and with all that they pass over going out (`Solid.swept`). What that is depends on the boundary of the solid alone, and not on how its recipe is
written. Where faces are deleted, the solid is described by the faces left first (`Solid.fromFaces`), and we prove that this
has the points of the solid outside the regions that it names, and bares no face that was covered.

## Main statements

* `LeanKernel.Solid.edited_unchanged`: an edit that gives every surface back gives the same points.
* `LeanKernel.Solid.edited_moved`: an edit of a flat solid that deletes no face keeps the shape of the boundary, or takes away and adds
  what the faces pass over (`LeanKernel.Solid.Follows`).
* `LeanKernel.Solid.edited_moved_straight`: the same for planes and circular cylinders, where the faces next to a moved one cross it, or the
  result was compared with that by boundaries alone (`LeanKernel.Solid.ByBoundaries`).
* `LeanKernel.Solid.sweeps_of_agrees`: so does any recipe that is found to agree with what `Solid.swept` gives.
* `LeanKernel.Solid.fromFaces_spec`: a flat solid described by its faces is the same outside the regions named.
* `LeanKernel.Solid.fromFaces_walls`: a deletion bares no face that was covered.
* `LeanKernel.Solid.fromFaces_regular`: where no face is left out, it is the same solid, with the same volume.

## Goals

* `LeanKernel.Spec.fromFacesOpen`: in each region named, a deleted face passes: the solid has points there and lacks some.
* `LeanKernel.Spec.fromFacesCurved`: `fromFaces_spec` for every kind of surface. The kernel finds this by the boundaries
  of what one recipe has and the other has not (`Solid.matched`), so it rests on `Brep.make`.
* `LeanKernel.Spec.editedCurved`: `edited_moved` for every kind of surface. For a flat face with cylinders standing on it, what is missing is
  that two recipes are the same where the boundaries of what one has and the other has not are found empty, for which `Brep.make` has to be
  proved to find every face.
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

private theorem ok_of_toOption {ε α : Type} {m : Except ε α} {x : α} (h : m.toOption = some x) : m = .ok x := by
  cases m <;> simp_all [Except.toOption]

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
  split at h
  · cases h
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
  exact alike_spec hs.straight no k hz

/-- With no face left out, no region is named. -/
theorem fromFaces_nil {s t : Solid} {b c : Brep} {all : Bool} {left : List (List (Surf × Bool))}
    (h : s.fromFaces b [] all = .ok (t, c, left)) : left = [] := by
  unfold fromFaces at h
  dsimp only at h
  obtain ⟨⟨made, c', open_, mark⟩, -, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
  cases h
  rfl

/-- **No face is bared that was covered.** Where faces are deleted, two regions between the faces left that meet at a surface have a face
between them only where the faces left have one, and have it where they do, unless a deleted face passes through one of the two. -/
theorem fromFaces_walls {s t : Solid} {b c : Brep} {gone : List ℕ} {all : Bool} {left : List (List (Surf × Bool))}
    (h : s.fromFaces b gone all = .ok (t, c, left)) (some_ : gone ≠ []) : ∃ (made : Brep) (open_ : List Cell),
      c = { made with exactness := c.exactness } ∧
      left = open_.map (fun l => l.filterMap fun (i, within) => ((s.cutsOf b gone all).lookup i).map (·, !within)) ∧
      wallsKept (b.wallsOn (s.cutsOf b gone false) gone) (made.wallsOn (s.cutsOf b gone false))
        (open_.map (·.filter fun (i, _) => ((s.cutsOf b gone false).lookup i).isSome)) = true := by
  have some_ : gone.isEmpty = false := by simpa using some_
  unfold fromFaces at h
  dsimp only at h
  obtain ⟨⟨made, c', open_, mark⟩, -, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · cases h
  next k =>
    obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
    cases h
    refine ⟨c', open_, rfl, by simp [some_], by simpa [some_] using k⟩

/-- **Described by all its faces, a flat solid is itself**, with the volume that it has. -/
theorem fromFaces_regular {s t : Solid} (hs : s.Planar) (no : s.no = none) {b c : Brep} {all : Bool}
    {left : List (List (Surf × Bool))} (h : s.fromFaces b [] all = .ok (t, c, left)) :
    t.regular = s.regular ∧ volume t.points = volume s.points := by
  obtain rfl := fromFaces_nil h
  obtain ⟨made, mark, rfl, k⟩ := fromFaces_alike hs h
  rw [regular, points_withMark']
  exact alike_regular hs.straight no k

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

/-- Each shell of the boundary `c` is one shell of `b` with every face, edge and corner of it moved, and each shell of `b` is taken once. -/
def _root_.LeanKernel.Brep.KeepsShells (b c : Brep) (move : Surf × Bool → Option (Surf × Bool)) : Prop := ∃ old new l,
  shellsOf b = .ok old ∧ shellsOf c = .ok new ∧ (new.map c.shell).Perm l ∧ List.Forall₂ (fun p q => p.moves q move = true) (old.map b.shell) l

theorem paired_spec {move : Surf × Bool → Option (Surf × Bool)} : ∀ {old l : List Brep}, edited.paired move old l = true →
    ∃ l', l.Perm l' ∧ List.Forall₂ (fun p q => p.moves q move = true) old l'
  | [], l, h => ⟨[], by simpa [edited.paired] using h, .nil⟩
  | p :: old, l, h => by
    unfold edited.paired at h
    split at h
    next i k =>
      obtain ⟨hi, k, -⟩ := List.findIdx?_eq_some_iff_getElem.1 k
      obtain ⟨l', h1, h2⟩ := paired_spec h
      exact ⟨l[i] :: l', (List.getElem_cons_eraseIdx_perm hi).symm.trans (h1.cons _), .cons k h2⟩
    · cases h

/-- The solid `t` has the points of the recipe `u` with the surfaces `moves` replaced, and its boundary is found to be `b` with
its faces moved, each face, edge and corner of it (`Brep.moves`), shell by shell (`Brep.KeepsShells`). These are told by the surfaces that
they lie on, and not by their places. Two curved surfaces can meet at several places, and this does not say at which of them, on one shell,
a moved face is. -/
def KeepsShape (u t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop := ∃ (r : Solid) (c : Brep),
  replacing moves u = .ok r ∧ Brep.makeUnbounded r = .ok c ∧ b.moves c (some <| edited.movedTo moves ·) = true ∧
    b.KeepsShells c (some <| edited.movedTo moves ·) ∧ t.points = r.points

theorem kept_spec {u t : Solid} {b : Brep} {moves : List (Surf × Surf)} (h : edited.kept u b moves = .ok t) :
    u.KeepsShape t b moves := by
  unfold edited.kept at h
  obtain ⟨⟨t', c⟩, hc, h⟩ := bind_eq_ok.1 h
  unfold edited.still at h
  split at h
  · cases h
  next k =>
    obtain ⟨old, h1, h⟩ := bind_eq_ok.1 h
    obtain ⟨new, h2, h⟩ := bind_eq_ok.1 h
    dsimp only at h
    split at h
    · cases h
    next k' =>
      cases h
      obtain ⟨r, hr, hc, e⟩ := swapped_spec hc
      obtain ⟨l, p, q⟩ := paired_spec (by simpa using k')
      exact ⟨r, c, hr, hc, by simpa using k, ⟨old, new, l, h1, h2, p, q⟩, e⟩

/-- What is seen of the faces of the boundary `b` beside their edges. -/
def seen (b : Brep) : List Sight := (b.sights b.surfs).1.flatMap (·.2) ++ (b.sights b.surfs).2

/-- **What a moved face passes over**, about the point `x` that is seen of the face. The part `q` lies between the surface of the face and
the surface that `moves` gives for it: on the solid's side of the face where `taken` holds, and else on the other. It is
confined by every surface next to the face, and where one of these only touches it, by one across the face there. Of each of them
it lies on the side on which `x` is. -/
def PassedOver (s : Solid) (b : Brep) (moves : List (Surf × Surf)) (taken : Bool) (x : Sight) (q : Solid) : Prop :=
  ∃ (f own to_ : Surf) (turned : Bool) (l : List (Surf × Bool)),
    b.surfs[x.face.1]? = some f ∧ x.face ∈ b.faceSides ∧ (f, to_) ∈ moves ∧ own ∈ s.surfsOf ∧ f.same own = some turned ∧
    (∀ g ∈ l, x.side g.1 = some (!g.2) ∧ (g.1 ∈ s.surfsOf ∨ ∃ e ∈ b.edges, swept.across f e = some g.1)) ∧
    (∀ e ∈ b.edges, (∃ u ∈ e.uses, (u.surf, u.out) = x.face) → ∀ v ∈ e.uses, v.surf ≠ x.face.1 →
      ∃ h, b.surfs[v.surf]? = some h ∧ ∃ g ∈ l, (h.same g.1).isSome = true) ∧
    q = prim ((own, turned == (x.face.2 == taken)) :: (to_, x.face.2 == taken) :: l) none

/-- The parts `l` are those that the faces of `b` pass over as `moves` moves them, each about a point seen of a face that moves, and about each
such point there is one. -/
def AllPassedOver (s : Solid) (b : Brep) (moves : List (Surf × Surf)) (taken : Bool) (l : List Solid) : Prop :=
  (∀ q ∈ l, ∃ x ∈ seen b, s.PassedOver b moves taken x q) ∧
    ∀ x ∈ seen b, x.face ∈ b.faceSides → (∃ f to_, b.surfs[x.face.1]? = some f ∧ (f, to_) ∈ moves) →
      ∃ q ∈ l, s.PassedOver b moves taken x q

/-- **What it means that faces have moved past others.** With `less` all parts that the faces passed over as they moved into the solid, and
`more` all that they passed over as they moved out of it, the solid `t` is `s` without the parts `less` and with the parts `more`,
whichever is done first. -/
def Sweeps (s t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop := ∃ less more : List Solid,
  s.AllPassedOver b moves true less ∧ s.AllPassedOver b moves false more ∧
    let first := s.points \ (⋃ q ∈ less, q.points) ∪ ⋃ q ∈ more, q.points
    let last := (s.points ∪ ⋃ q ∈ more, q.points) \ ⋃ q ∈ less, q.points
    t.regular = closure (interior first) ∧ t.regular = closure (interior last) ∧ volume t.points = volume first ∧
      volume t.points = volume last

theorem points_taken (l : List Solid) (s : Solid) : (l.foldl diff s).points = s.points \ ⋃ q ∈ l, q.points := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, ih]
    change (s.points \ q.points) \ _ = _
    ext z; simp [and_assoc]

theorem points_joined (l : List Solid) (s : Solid) : (l.foldl union s).points = s.points ∪ ⋃ q ∈ l, q.points := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, ih]
    change (s.points ∪ q.points) ∪ _ = _
    ext z; simp [or_assoc]

theorem surfsOf_taken (l : List Solid) (s : Solid) : (l.foldl diff s).surfsOf = s.surfsOf ++ l.flatMap surfsOf := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih => rw [List.foldl_cons, ih]; simp [surfsOf]

theorem surfsOf_withMark (s : Solid) (m : Exactness) : (s.withMark m).surfsOf = s.surfsOf := by
  unfold withMark; split <;> rfl

theorem surfsOf_joined (l : List Solid) (s : Solid) : (l.foldl union s).surfsOf = s.surfsOf ++ l.flatMap surfsOf := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih => rw [List.foldl_cons, ih]; simp [surfsOf]

private theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h => by cases h; simp
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨w, hw, e⟩ := mapM_some hys z hz
      exact ⟨w, by simp [hw], e⟩

private theorem some_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], r, h => by simp
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨w, hw, e⟩ := some_mapM hys z hz
      exact ⟨w, by simp [hw], e⟩

private theorem went_spec {b : Brep} {moves : List (Surf × Surf)} {i : ℕ} {f to_ : Surf} (h : swept.went b moves i = some (f, to_)) :
    b.surfs[i]? = some f ∧ (f, to_) ∈ moves := by
  unfold swept.went at h
  obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨u, to'⟩, hm, k⟩ := Option.map_eq_some_iff.1 h
  cases k
  obtain rfl : u = f := by simpa using List.find?_some hm
  exact ⟨hf, List.mem_of_find?_eq_some hm⟩

/-- No face next to a moved one only touches it: at each edge of a moved face, the surface of the other face there crosses the moved
one's. So it is where a flat face ends at walls and holes that stand square to it, or lean, and not where it goes over into a round. -/
def _root_.LeanKernel.Brep.Crossing (b : Brep) (moves : List (Surf × Surf)) : Prop := ∀ m ∈ moves, ∀ i, b.surfs[i]? = some m.1 →
  ∀ e ∈ b.edges, (∃ u ∈ e.uses, u.surf = i) → ∀ u ∈ e.uses, u.surf ≠ i → ∀ g, b.surfs[u.surf]? = some g →
    ((m.1.grad e.mark).cross (g.grad e.mark)).isZero = false

/-- What one face passes over, about every point seen of it. -/
theorem sweptOver_spec {s : Solid} {b : Brep} {moves : List (Surf × Surf)} {face : ℕ × Bool} (hi : face ∈ b.faceSides)
    {y : List Solid × List Solid} (h : swept.over s b moves face = some y) (taken : Bool) :
    (∀ q ∈ (if taken then y.1 else y.2), ∃ x ∈ seen b, s.PassedOver b moves taken x q) ∧
    (∀ x ∈ seen b, x.face = face → ∃ q ∈ (if taken then y.1 else y.2), s.PassedOver b moves taken x q) ∧
    ((s.surfsOf.all fun f => f matches .plane ..) = true ∨ b.Crossing moves → ∀ q ∈ (if taken then y.1 else y.2), ∀ f ∈ q.surfsOf,
      f ∈ s.surfsOf ∨ ∃ m ∈ moves, m.2 = f) := by
  obtain ⟨i, out⟩ := face
  unfold swept.over at h
  dsimp only at h
  obtain ⟨⟨f, to_⟩, hw, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hf, hm⟩ := went_spec hw
  dsimp only at e
  split at e
  · cases e
  obtain ⟨beside, hb, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨ends, he, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨spots, hs, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨own, ho, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨turned, ht, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · cases e
  have mem : ∀ q, q ∈ (if taken then y.1 else y.2) ↔
      ∃ l ∈ spots, prim ((own, turned == (out == taken)) :: (to_, out == taken) :: l) none = q := by
    cases e
    intro q
    have key : ∀ w, q ∈ ((@List.eraseDups _ instBEqOfDecidableEq spots).map fun l => prim ((own, turned == w) :: (to_, w) :: l) none) ↔
        ∃ l ∈ spots, prim ((own, turned == w) :: (to_, w) :: l) none = q := fun w => by simp only [List.mem_map, List.mem_eraseDups]
    cases taken <;> cases out <;> first | exact key true | exact key false
  have near : ∀ g ∈ beside, g ∈ s.surfsOf := fun g hg => by
    obtain ⟨j, -, e⟩ := mapM_some hb g hg
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact List.mem_of_find?_eq_some e
  have far : ∀ g ∈ ends, ¬ ((s.surfsOf.all fun f => f matches .plane ..) = true ∨ b.Crossing moves) ∧ ∃ e ∈ b.edges, swept.across f e = some g := by
    intro g hg
    unfold swept.brims at he
    dsimp only at he
    split at he
    · cases he; cases hg
    next k =>
      obtain ⟨e, h1, h2⟩ := mapM_some he g hg
      obtain ⟨h1, k1⟩ := List.mem_filter.1 h1
      obtain ⟨h1, k2⟩ := List.mem_filter.1 h1
      refine ⟨fun c => c.elim k fun c => ?_, e, h1, h2⟩
      obtain ⟨u, hu, k1⟩ := List.any_eq_true.1 k1
      rw [Bool.and_eq_true, decide_eq_true_eq] at k1
      obtain ⟨g', hg', k3⟩ := (Option.any_eq_true ..).1 k1.2
      obtain ⟨v, hv, k2⟩ := List.any_eq_true.1 k2
      exact Bool.eq_false_iff.1 (c _ hm i hf e h1 ⟨v, hv, congrArg Prod.fst (of_decide_eq_true k2)⟩ u hu k1.1 g' hg') k3
  have sides : ∀ {x : Sight} {l : List (Surf × Bool)}, (beside ++ ends).mapM (fun g => (x.side g).map (g, !·)) = some l →
      ∀ g ∈ l, x.side g.1 = some (!g.2) ∧ g.1 ∈ beside ++ ends := fun e g hg => by
    obtain ⟨t, ht, e⟩ := mapM_some e g hg
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨by simpa using hw, ht⟩
  have one : ∀ {x : Sight} {l : List (Surf × Bool)}, x.face = (i, out) →
      (beside ++ ends).mapM (fun g => (x.side g).map (g, !·)) = some l →
      s.PassedOver b moves taken x (prim ((own, turned == (out == taken)) :: (to_, out == taken) :: l) none) := by
    intro x l hx e
    refine ⟨f, own, to_, turned, l, by rw [hx]; exact hf, by rw [hx]; exact hi, hm, List.mem_of_find?_eq_some ho, ht, fun g hg => ?_,
      fun d hd hu v hv ne => ?_, by rw [hx]⟩
    · refine ⟨(sides e g hg).1, ?_⟩
      rcases List.mem_append.1 (sides e g hg).2 with k | k
      · exact .inl (near _ k)
      · exact .inr (far _ k).2
    · rw [hx] at hu ne
      have : v.surf ∈ (((b.edges.filter (·.uses.any fun u => (u.surf, u.out) = (i, out))).flatMap
          (·.uses.map (·.surf))).filter (· ≠ i)).eraseDups := by
        rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
        refine ⟨⟨d, List.mem_filter.2 ⟨hd, ?_⟩, List.mem_map_of_mem hv⟩, by simpa using ne⟩
        obtain ⟨u, hu, k⟩ := hu
        exact List.any_eq_true.2 ⟨u, hu, decide_eq_true k⟩
      obtain ⟨g, hg, k⟩ := some_mapM hb _ this
      obtain ⟨h, hh, k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨p, hp, k'⟩ := some_mapM e g (List.mem_append_left _ hg)
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 k'
      exact ⟨h, hh, _, hp, by simpa using List.find?_some k⟩
  refine ⟨fun q hq => ?_, fun x hx hx' => ?_, fun flat q hq g hg => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (mem q).1 hq
    obtain ⟨x, hx, e⟩ := mapM_some hs l hl
    obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
    exact ⟨x, hx, one (of_decide_eq_true hx') e⟩
  · obtain ⟨l, hl, e⟩ := some_mapM hs x (List.mem_filter.2 ⟨hx, decide_eq_true hx'⟩)
    exact ⟨_, (mem _).2 ⟨l, hl, rfl⟩, one hx' e⟩
  · obtain ⟨l, hl, rfl⟩ := (mem q).1 hq
    obtain ⟨x, -, e⟩ := mapM_some hs l hl
    simp only [surfsOf, List.map_cons, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨g, hg, rfl⟩
    · exact .inl (List.mem_of_find?_eq_some ho)
    · exact .inr ⟨_, hm, rfl⟩
    · rcases List.mem_append.1 (sides e g hg).2 with k | k
      · exact .inl (near _ k)
      · exact absurd flat (far _ k).1

/-- The recipes that `swept` gives take away what the faces pass over going in, and add what they pass over going out. -/
theorem swept_spec {s : Solid} {b : Brep} {moves : List (Surf × Surf)} {l : List Solid} (h : s.swept b moves = some l) :
    ∃ less more : List Solid, l = [more.foldl union (less.foldl diff s.bare), less.foldl diff (more.foldl union s.bare)].map
        (·.withMark (s.exactness.min b.exactness)) ∧
      s.AllPassedOver b moves true less ∧ s.AllPassedOver b moves false more ∧
      ((s.surfsOf.all fun f => f matches .plane ..) = true ∨ b.Crossing moves → ∀ q ∈ less ++ more, ∀ f ∈ q.surfsOf,
        f ∈ s.surfsOf ∨ ∃ m ∈ moves, m.2 = f) := by
  unfold swept at h
  dsimp only at h
  obtain ⟨passed, hp, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have from_ : ∀ y ∈ passed, ∃ face ∈ b.faceSides, swept.over s b moves face = some y := fun y hy => by
    obtain ⟨face, hi, e⟩ := mapM_some hp y hy
    exact ⟨face, List.mem_of_mem_filter hi, e⟩
  have all : ∀ taken, s.AllPassedOver b moves taken (passed.flatMap fun y => if taken then y.1 else y.2) := fun taken => by
    refine ⟨fun q hq => ?_, fun x hx hi ⟨f, to_, hf, hm⟩ => ?_⟩
    · obtain ⟨y, hy, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨face, hi, e⟩ := from_ y hy
      exact (sweptOver_spec hi e taken).1 q hq
    · have : (swept.went b moves x.face.1).isSome = true := by
        have : (moves.find? fun (u, _) => u = f).isSome = true := List.find?_isSome.2 ⟨_, hm, by simp⟩
        obtain ⟨m, k⟩ := Option.isSome_iff_exists.1 this
        simp [swept.went, hf, k]
      obtain ⟨y, hy, e⟩ := some_mapM hp x.face (List.mem_filter.2 ⟨hi, this⟩)
      obtain ⟨q, hq, k⟩ := (sweptOver_spec hi e taken).2.1 x hx rfl
      exact ⟨q, List.mem_flatMap.2 ⟨y, hy, hq⟩, k⟩
  refine ⟨_, _, rfl, by simpa using all true, by simpa using all false, fun flat q hq => ?_⟩
  rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨y, hy, hq⟩ := List.mem_flatMap.1 hq <;> obtain ⟨face, hi, e⟩ := from_ y hy
  · exact (sweptOver_spec hi e true).2.2 flat q hq
  · exact (sweptOver_spec hi e false).2.2 flat q hq

/-- What `edited.agrees` accepts for flat recipes is alike with each of them. -/
theorem agrees_alike {l : List Solid} {t : Solid} {m : Exactness} (h : edited.agrees l t = .ok m)
    (flat : ∀ u ∈ l, (u.surfsOf.all fun f => f matches .plane ..) = true) : ∀ u ∈ l, u.no = none ∧ u.alike t = true := by
  unfold edited.agrees at h
  split at h
  next k =>
    intro u hu
    have := List.all_eq_true.1 k u hu
    rwa [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  · split at h
    · cases h
    next k => exact absurd (List.all_eq_true.2 flat) k

/-- **What an edit that moves faces means.** The points of `t` are those of the recipe `s` with the surfaces `moves` replaced, or of what the
faces of the boundary `b` of `s` describe with these replaced, and every face, edge and corner of `b` is kept. Or else faces passed
others, and `t` is `s` without what they passed over going in and with what they passed over going out. -/
def Follows (s t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop :=
  s.KeepsShape t b moves ∨ (∃ u c all left, s.fromFaces b [] all = .ok (u, c, left) ∧ u.KeepsShape t b moves) ∨ s.Sweeps t b moves

/-- What `edited.replaced` gives keeps the shape, or is found to agree with the recipes that `swept` gives. -/
theorem replaced_cases {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (h : edited.replaced s b moves = .ok t) :
    s.KeepsShape t b moves ∨ (∃ u c all left, s.fromFaces b [] all = .ok (u, c, left) ∧ u.KeepsShape t b moves) ∨
      ∃ l u m m', s.swept b moves = some l ∧ edited.agrees l u = .ok m ∧ t = u.withMark m' := by
  have faces : ∀ {all t}, edited.described s b moves all = .ok t →
      ∃ u c all left, s.fromFaces b [] all = .ok (u, c, left) ∧ u.KeepsShape t b moves := fun {all t} h => by
    unfold edited.described at h
    obtain ⟨⟨u, c, l⟩, hu, h⟩ := bind_eq_ok.1 h
    exact ⟨u, c, all, l, hu, kept_spec h⟩
  have past : ∀ {direct t}, edited.passed s b moves direct = .ok t →
      ∃ l u m m', s.swept b moves = some l ∧ edited.agrees l u = .ok m ∧ t = u.withMark m' := fun {direct t} h => by
    unfold edited.passed at h
    split at h
    next u l hl =>
      split at h
      next t' m k =>
        cases h
        obtain ⟨t'', -, k⟩ := Option.bind_eq_some_iff.1 k
        obtain ⟨m', k, e⟩ := Option.map_eq_some_iff.1 k
        cases e
        exact ⟨_, _, m, _, hl, ok_of_toOption k, rfl⟩
      · obtain ⟨c, -, h⟩ := bind_eq_ok.1 h
        dsimp only at h
        split at h
        · cases h
        obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
        cases h
        exact ⟨_, _, m, _, hl, hm, rfl⟩
    · cases h
  unfold edited.replaced at h
  dsimp only at h
  split at h
  next h1 => cases h; exact .inl (kept_spec h1)
  · split at h
    next h1 => cases h; exact .inr (.inr (past h1))
    · split at h
      next h1 => cases h; exact .inr (.inl (faces h1))
      · split at h
        next h1 => cases h; exact .inr (.inl (faces h1))
        · cases h

/-- **Faces that pass others**: where planes and cylinders cross, a solid that is alike with what `swept` gives is the solid with what its faces
passed over taken away or added. -/
theorem sweeps_of_alike {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (hs : s.Straight) (hm : ∀ m ∈ moves, m.2.Straight)
    (hc : (s.surfsOf.all fun f => f matches .plane ..) = true ∨ b.Crossing moves) {l : List Solid}
    (hl : s.swept b moves = some l) (same : ∀ u ∈ l, u.no = none ∧ u.alike t = true) : s.Sweeps t b moves := by
  obtain ⟨less, more, rfl, h1, h2, h3⟩ := swept_spec hl
  have all : ∀ f, (f ∈ s.surfsOf ∨ f ∈ (less ++ more).flatMap surfsOf) → f.Straight := by
    rintro f (hf | hf)
    · exact hs f hf
    · obtain ⟨q, hq, hf⟩ := List.mem_flatMap.1 hf
      rcases h3 hc q hq f hf with k | ⟨m, k, rfl⟩
      · exact hs f k
      · exact hm m k
  have plan : ∀ u ∈ [more.foldl union (less.foldl diff s.bare), less.foldl diff (more.foldl union s.bare)].map
      (·.withMark (s.exactness.min b.exactness)), u.Straight := by
    intro u hu f hf
    refine all f ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      simp only [surfsOf_withMark, surfsOf_joined, surfsOf_taken, surfsOf_bare, List.mem_append, List.flatMap_append] at hf ⊢ <;> tauto
  rw [List.map_cons, List.map_cons, List.map_nil] at plan same
  obtain ⟨e1, v1⟩ := alike_regular (plan _ List.mem_cons_self) (same _ List.mem_cons_self).1 (same _ List.mem_cons_self).2
  have last := List.mem_cons_of_mem ((more.foldl union (less.foldl diff s.bare)).withMark (s.exactness.min b.exactness))
    (List.mem_singleton_self ((less.foldl diff (more.foldl union s.bare)).withMark (s.exactness.min b.exactness)))
  obtain ⟨e2, v2⟩ := alike_regular (plan _ last) (same _ last).1 (same _ last).2
  refine ⟨less, more, h1, h2, ?_⟩
  simp only [regular, points_withMark', points_joined, points_taken, points_bare] at e1 v1 e2 v2 ⊢
  exact ⟨e1, e2, v1, v2⟩

/-- Where all is flat, what `edited.agrees` accepts is such a solid. -/
theorem sweeps_of_agrees {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (hs : s.Planar)
    (hm : ∀ m ∈ moves, ∃ n d, m.2 = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false) {l : List Solid} {m : Exactness}
    (hl : s.swept b moves = some l) (h : edited.agrees l t = .ok m) : s.Sweeps t b moves := by
  have flat : (s.surfsOf.all fun f => f matches .plane ..) = true := List.all_eq_true.2 fun f hf => by
    obtain ⟨n, d, rfl, -⟩ := hs f hf; rfl
  refine sweeps_of_alike hs.straight (fun m k => .inl (hm m k)) (.inl flat) hl (agrees_alike h ?_)
  obtain ⟨less, more, rfl, -, -, h3⟩ := swept_spec hl
  refine fun u hu => List.all_eq_true.2 fun f hf => ?_
  have : f ∈ s.surfsOf ∨ f ∈ (less ++ more).flatMap surfsOf := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      simp only [surfsOf_withMark, surfsOf_joined, surfsOf_taken, surfsOf_bare, List.mem_append, List.flatMap_append] at hf ⊢ <;> tauto
  rcases this with k | k
  · exact List.all_eq_true.1 flat f k
  · obtain ⟨q, hq, k⟩ := List.mem_flatMap.1 k
    rcases h3 (.inl flat) q hq f k with k | ⟨m, mem, rfl⟩
    · exact List.all_eq_true.1 flat f k
    · obtain ⟨n, d, e, -⟩ := hm m mem; rw [e]

/-- The solid `t` was compared with what `swept` gives by boundaries alone: those of what one recipe has and the other has not were
found empty (`matched`). That this shows them to be the same rests on `Brep.make`, and is not proved. -/
def ByBoundaries (s t : Solid) (b : Brep) (moves : List (Surf × Surf)) : Prop := ∃ l r, s.swept b moves = some l ∧ t.points = r.points ∧
  ∀ u ∈ l, ∃ m, u.matched r [] [] = .ok m

theorem agrees_cases {l : List Solid} {t : Solid} : ∀ {m : Exactness}, edited.agrees l t = .ok m →
    (∀ u ∈ l, u.no = none ∧ u.alike t = true) ∨ ∀ u ∈ l, ∃ m, u.matched t [] [] = .ok m := by
  intro m h
  unfold edited.agrees at h
  split at h
  next k =>
    refine .inl fun u hu => ?_
    have := List.all_eq_true.1 k u hu
    rwa [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  · split at h
    · cases h
    · refine .inr ?_
      clear * - h
      generalize Exactness.exact = x at h
      induction l generalizing x with
      | nil => simp
      | cons u l ih =>
        rw [List.foldlM_cons] at h
        obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
        obtain ⟨z, hz, -⟩ := bind_eq_ok.1 hy
        exact List.forall_mem_cons.2 ⟨⟨z, hz⟩, ih _ h⟩

theorem replaced_straight {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (hs : s.Straight) (hm : ∀ m ∈ moves, m.2.Straight)
    (hc : b.Crossing moves) (h : edited.replaced s b moves = .ok t) : s.Follows t b moves ∨ s.ByBoundaries t b moves := by
  rcases replaced_cases h with k | k | ⟨l, u, m, m', hl, k, rfl⟩
  · exact .inl (.inl k)
  · exact .inl (.inr (.inl k))
  · rcases agrees_cases k with k | k
    · obtain ⟨less, more, h1, h2, k'⟩ := sweeps_of_alike hs hm (.inr hc) hl k
      exact .inl (.inr (.inr ⟨less, more, h1, h2, by simpa only [regular, points_withMark'] using k'⟩))
    · exact .inr ⟨l, u, hl, points_withMark' _ _, k⟩

theorem replaced_spec {s t : Solid} {b : Brep} {moves : List (Surf × Surf)} (hs : s.Planar)
    (hm : ∀ m ∈ moves, ∃ n d, m.2 = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false) (h : edited.replaced s b moves = .ok t) :
    s.Follows t b moves := by
  rcases replaced_cases h with k | k | ⟨l, u, m, m', hl, k, rfl⟩
  · exact .inl k
  · exact .inr (.inl k)
  · obtain ⟨less, more, h1, h2, k'⟩ := sweeps_of_agrees hs hm hl k
    exact .inr (.inr ⟨less, more, h1, h2, by simpa only [regular, points_withMark'] using k'⟩)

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

/-- **An edit that moves faces of a flat solid.** Where an edit deletes no face, every face, edge and corner is kept on the surfaces that
it moves to, or the result is the solid without what the faces passed over going in and with what they passed over going out. How the
recipe of the solid is written does not matter for that. -/
theorem edited_moved {s t : Solid} {change : Surf → Res (Option Surf)} {b : Brep} {changed : List (Option Surf)} (hs : s.Planar)
    (hm : ∀ m ∈ edited.movesOf b changed, ∃ n d, m.2 = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false)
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
  · obtain ⟨made, k, h⟩ := bind_eq_ok.1 h
    cases h
    have e : ((made.renamed s fun _ => goneTo changed (b.faceSides.map (·.1)) (b.tagsOn s.surfTags)).withMark b.exactness).points =
        made.points := by rw [points_withMark', points_renamed]
    simpa only [Follows, KeepsShape, Sweeps, regular, e] using replaced_spec hs hm k

/-- **An edit that moves faces of a plate with holes.** Where the surfaces of the solid are planes and circular cylinders, no face next to a
moved one only touches it, and the edit deletes no face, the result is what `edited_moved` says, or it was compared with that by
boundaries alone (`ByBoundaries`). -/
theorem edited_moved_straight {s t : Solid} {change : Surf → Res (Option Surf)} {b : Brep} {changed : List (Option Surf)}
    (hs : s.Straight) (hm : ∀ m ∈ edited.movesOf b changed, m.2.Straight) (hc : b.Crossing (edited.movesOf b changed))
    (hb : Brep.make s = .ok b) (hl : changedOn b change = .ok changed) (gone : edited.goneOf b changed = [])
    (moves : edited.movesOf b changed ≠ []) (h : s.edited change = .ok t) :
    s.Follows t b (edited.movesOf b changed) ∨ s.ByBoundaries t b (edited.movesOf b changed) := by
  rw [edited, Res.asked_eq_ok, hb] at h
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases e
  obtain ⟨_, e, h⟩ := bind_eq_ok.1 h
  cases hl.symm.trans e
  dsimp only at h
  rw [gone] at h
  split at h
  next c => exact absurd (by simpa using c) moves
  · obtain ⟨made, k, h⟩ := bind_eq_ok.1 h
    cases h
    have e : ((made.renamed s fun _ => goneTo changed (b.faceSides.map (·.1)) (b.tagsOn s.surfTags)).withMark b.exactness).points =
        made.points := by rw [points_withMark', points_renamed]
    simpa only [Follows, KeepsShape, Sweeps, ByBoundaries, regular, e] using replaced_straight hs hm hc k

/-- The edit that moves the side of a solid at `x = 10` out to `11`. -/
def widened (t : Surf) : Res (Option Surf) := .ok <| some <| match t.same (.plane (vec 1 0 0) 10) with
  | some turned => (Surf.plane (vec 1 0 0) 11).facingOut (!turned)
  | none => t

/-- What an edit deletes and moves, where the solid has a boundary. -/
def asked (s : Solid) (change : Surf → Res (Option Surf)) : Res (Brep × List (Option Surf)) := do
  let b ← Brep.make s
  return (b, ← changedOn b change)

theorem asked_eq {s : Solid} {change : Surf → Res (Option Surf)} {test : Brep → List (Option Surf) → Bool}
    (h : (match s.asked change with | .ok (b, changed) => test b changed | .error _ => false) = true) :
    ∃ b changed, Brep.make s = .ok b ∧ changedOn b change = .ok changed ∧ test b changed = true := by
  split at h
  next b changed e =>
    obtain ⟨b', hb, e⟩ := bind_eq_ok.1 e
    obtain ⟨l, hl, e⟩ := bind_eq_ok.1 e
    cases e
    exact ⟨_, _, hb, hl, h⟩
  · cases h

private theorem stepped_made : ((stepped true).edited widened).isOk = true := by decide +kernel

/-- `edited_moved` is about something: the block with two steps, flat and written with rational numbers, is edited with its side moved. -/
example : (stepped true).Flat ∧ ((stepped true).edited widened).isOk = true ∧ ∃ b changed, Brep.make (stepped true) = .ok b ∧
    changedOn b widened = .ok changed ∧ edited.goneOf b changed = [] ∧ edited.movesOf b changed ≠ [] := by
  refine ⟨fun f hf => ?_, stepped_made, ?_⟩
  · have : ((stepped true).surfsOf.all fun f => f matches .plane ..) = true := by decide +kernel
    have := List.all_eq_true.1 this f hf
    cases f <;> simp at this ⊢
  · obtain ⟨b, changed, hb, hl, h⟩ := asked_eq (s := stepped true) (change := widened)
      (test := fun b changed => (edited.goneOf b changed).isEmpty && !(edited.movesOf b changed).isEmpty) (by decide +kernel)
    exact ⟨b, changed, hb, hl, by simpa using h⟩

/-- A plate with a round hole through it. -/
def holed : Solid := .diff (.block (vec 0 0 0) (vec 10 6 4)) (cylinder (vec 5 3 (-1)) (vec 5 3 5) 1)

/-- `edited_moved_straight` is about something: all that it asks for holds of the plate with a hole whose side is moved, and the edit is
made. -/
example : holed.Straight ∧ (holed.edited widened).isOk = true ∧ ∃ b changed, Brep.make holed = .ok b ∧
    changedOn b widened = .ok changed ∧ edited.goneOf b changed = [] ∧ edited.movesOf b changed ≠ [] ∧
    (∀ m ∈ edited.movesOf b changed, m.2.Straight) ∧ b.Crossing (edited.movesOf b changed) := by
  refine ⟨fun f hf => ?_, by decide +kernel, ?_⟩
  · have fit : f.Fit := Solid.fit_of_mem (s := holed) ⟨by fit, by fit⟩ hf
    have : (holed.surfsOf.all fun f => match f with
      | .plane n _ => !n.isZero | .cyl _ a r => !a.isZero && !r.isZero | _ => false) = true := by decide +kernel
    have := List.all_eq_true.1 this f hf
    cases f <;> simp only [Bool.false_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    · exact .inl ⟨_, _, rfl, fit.1, fit.2, this⟩
    · exact .inr ⟨_, _, _, rfl, fit, this.1, fun z => Bool.eq_false_iff.1 this.2 ((Surd.isZero_spec fit.2.2).2 z)⟩
  · obtain ⟨b, changed, hb, hl, key⟩ := asked_eq (s := holed) (change := widened) (test := fun b changed =>
      (edited.goneOf b changed).isEmpty && !(edited.movesOf b changed).isEmpty && (edited.movesOf b changed).all fun m =>
        decide (m.2 = .plane (vec 1 0 0) 11) && (List.range b.surfs.length).all fun i => decide (b.surfs[i]? ≠ some m.1) ||
          b.edges.all fun e => !(e.uses.any fun u => decide (u.surf = i)) || e.uses.all fun u => decide (u.surf = i) ||
            (b.surfs[u.surf]?).all fun g => !((m.1.grad e.mark).cross (g.grad e.mark)).isZero) (by decide +kernel)
    simp only [Bool.and_eq_true, List.all_eq_true (p := fun m : Surf × Surf => _)] at key
    obtain ⟨⟨gone, moves⟩, key⟩ := key
    refine ⟨b, changed, hb, hl, by simpa using gone, by simpa using moves, fun m hm => ?_, fun m hm i hi e he ⟨u, hu, hu'⟩ v hv ne g hg => ?_⟩
    · exact .inl ⟨_, _, of_decide_eq_true (key m hm).1, by fit, by fit, by decide +kernel⟩
    · have := List.all_eq_true.1 (key m hm).2 i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
      rw [Bool.or_eq_true, decide_eq_true_eq] at this
      have := List.all_eq_true.1 (this.resolve_left fun k => k hi) e he
      rw [Bool.or_eq_true, Bool.not_eq_true'] at this
      have := List.all_eq_true.1 (this.resolve_left fun k =>
        Bool.eq_false_iff.1 k (List.any_eq_true.2 ⟨u, hu, decide_eq_true hu'⟩)) v hv
      rw [Bool.or_eq_true, decide_eq_true_eq] at this
      have := this.resolve_left ne
      rw [hg] at this
      simpa using this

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

/-- An edit that moves faces of a solid of any kind and deletes none, where the result is not marked approximate, keeps the shape or takes
away and adds what the faces pass over. -/
def editedCurved : Prop := ∀ (s t : Solid) (change : Surf → Res (Option Surf)) (b : Brep) (changed : List (Option Surf)),
  s.Fit → s.Proper → Brep.make s = .ok b → Solid.changedOn b change = .ok changed → Solid.edited.goneOf b changed = [] →
    Solid.edited.movesOf b changed ≠ [] → s.edited change = .ok t → t.exactness ≠ .approximate →
      s.Follows t b (Solid.edited.movesOf b changed)

/-- Two flat solids whose boundaries are both found to be `b` with its faces moved in the same way are one solid. So the moved
boundary says which solid it is, in whatever recipe that is written. -/
def movesAlone : Prop := ∀ (r r' : Solid) (b c c' : Brep) (move : Surf × Bool → Option (Surf × Bool)),
  r.Fit → r.Flat → r'.Fit → r'.Flat → Brep.make r = .ok c → Brep.make r' = .ok c' →
    b.moves c move = true → b.moves c' move = true → r.regular = r'.regular

end Spec
end LeanKernel
