import LeanKernel
import Proofs.Note
import Proofs.Refusals

/-!
# Marks that operations pass on

An operation that reads the boundary of a solid goes by that boundary as found, and one that takes an angle goes by the
angle as given. Each marks what it makes no more exact than what it read (`Solid.withMark`). In this file we state that
the helper changes no point and can only lower a mark, that an `Angle` from degrees is marked as `degreesExactness`
says and that the operations that take one pass its mark on, and, for each operation that reads a boundary, that what it
makes is no more exact than that boundary.

## Main statements

* `LeanKernel.Spec.markPoints`: `Solid.withMark` changes no point.
* `LeanKernel.Spec.markLowers`: it can only lower the least mark of a recipe, and it drops no note.
* `LeanKernel.Spec.markReport`: a report of a recipe marked so is no more exact than the mark.
* `LeanKernel.Spec.angleOfDegrees`: an `Angle` from degrees is `rounded` exactly where `degreesExactness` says so.
* `LeanKernel.Spec.angleMarks`, `LeanKernel.Spec.bevelAngleMark`, `LeanKernel.Spec.bevelledEachAngleMark`,
  `LeanKernel.Spec.bevelledToAngleMark`, `LeanKernel.Spec.bevelledToEndsMark`, `LeanKernel.Spec.blendedAngleMark`: what
  an operation makes from an `Angle` is no more exact than the angle, nor, where a bevel grows, than that at either end.
* `LeanKernel.Spec.bevelledEachMark` and the statements after it: what an operation makes from the boundary of a solid
  is no more exact than that boundary, one statement for each operation.

Each statement whose last step is the helper is proved here, as `Spec.markPoints_holds` and so on. Two are stated
without a proof, with the reason in the docstring of the first: `Spec.openedMark` and `Spec.filledMark`.

## Tags

exactness, mark, boundary, angle, degrees
-/

namespace LeanKernel

namespace Spec

/-- `Solid.withMark` changes no point: the recipe with the mark has the point set, the point set in coordinates and the
points of the recipe without it, and the same recipe without its notes. -/
def markPoints : Prop := ∀ (s : Solid) (m : Exactness),
  (s.withMark m).points = s.points ∧ (s.withMark m).body = s.body ∧ (∀ p, (s.withMark m).holds p = s.holds p) ∧
    (s.withMark m).bare = s.bare

/-- `Solid.withMark` can only lower the least mark of a recipe: that of `s.withMark m` is the lesser of the least mark
of `s` and `m`. Where `s` is no more exact than `m` already, as where `m` is `exact`, it gives `s` itself. Every
note of `s` is still there. -/
def markLowers : Prop := ∀ (s : Solid) (m : Exactness),
  (s.withMark m).exactness = s.exactness.min m ∧ (s.exactness ≤ m → s.withMark m = s) ∧
    (∀ n ∈ s.notes, n ∈ (s.withMark m).notes)

/-- A report of a recipe marked with `m` is no more exact than `m`, nor than the least mark of the recipe. -/
def markReport : Prop := ∀ (s : Solid) (m : Exactness) (r : Report),
  (s.withMark m).report = .ok r → r.exactness ≤ m ∧ r.exactness ≤ s.exactness

/-- The angle `a`, in degrees, as an `Angle` has the cosine and sine that `degrees a` gives, and it is `rounded` where
`degreesExactness a` is, and `exact` where that is. -/
def angleOfDegrees : Prop := ∀ a : Rat,
  ((Angle.ofDegrees a).cos, (Angle.ofDegrees a).sin) = degrees a ∧
    ((Angle.ofDegrees a).mark = .rounded ↔ degreesExactness a = .rounded) ∧
    ((Angle.ofDegrees a).mark = .exact ↔ degreesExactness a = .exact)

/-- What a turn, a sector, a turn between two angles and a draft make from an `Angle` is no more exact than the angle,
and than both angles for a turn between two. -/
def angleMarks : Prop := ∀ (s t : Solid) (a a' : Angle),
  (s.turnedBy a = .ok t → t.exactness ≤ a.mark) ∧ (s.sectorBy a).exactness ≤ a.mark ∧
    (∀ c ax, s.turnBy c ax a a' = .ok t → t.exactness ≤ a.mark ∧ t.exactness ≤ a'.mark) ∧
    (∀ pick pull level, s.draftedBy pick pull level a = .ok t → t.exactness ≤ a.mark)

/-- A chamfer by a bevel at an `Angle` that chamfers an edge is no more exact than the angle. -/
def bevelAngleMark : Prop := ∀ (s t : Solid) (b : Brep) pick first (d : Surd) (a : Angle) (c : Solid.Corner) l,
  Brep.make s = .ok b → Solid.corners' b pick first = .ok (c :: l) → s.bevelled pick first (.angled d a) = .ok t →
    t.exactness ≤ a.mark

/-- Chamfers, each by its own bevel, are no more exact than the angle of any of those bevels given by an `Angle` that
chamfers an edge. -/
def bevelledEachAngleMark : Prop := ∀ (s t : Solid) (b : Brep) bevels pick first (d : Surd) (a : Angle)
    (c : Solid.Corner) l,
  Brep.make s = .ok b → (.angled d a, pick) ∈ bevels → Solid.corners' b pick first = .ok (c :: l) →
    s.bevelledEach bevels first = .ok t → t.exactness ≤ a.mark

/-- A chamfer that grows along its edges, by a bevel at an `Angle` at each end, is no more exact than the angle where
it chamfers an edge. -/
def bevelledToAngleMark : Prop := ∀ (s t : Solid) (b : Brep) pick first (d : Surd) (a : Angle) (c : Solid.Corner) l,
  Brep.make s = .ok b → Solid.corners' b pick first = .ok (c :: l) →
    s.bevelledTo pick first (fun _ => .angled d a) = .ok t → t.exactness ≤ a.mark

/-- A chamfer that grows along its edges is no more exact than the bevel at either end of any edge it chamfers, whatever
bevel each place has. -/
def bevelledToEndsMark : Prop := ∀ (s t : Solid) (b : Brep) pick first (bevel : P3 → Solid.Bevel)
    (l : List Solid.Corner), Brep.make s = .ok b → Solid.corners' b pick first = .ok l →
    s.bevelledTo pick first bevel = .ok t → ∀ c ∈ l, ∀ x y, c.ends = some (x, y) →
      t.exactness ≤ (bevel x.at_).mark ∧ t.exactness ≤ (bevel y.at_).mark

/-- A blend by a bevel at an `Angle` that shapes an edge is no more exact than the angle. -/
def blendedAngleMark : Prop := ∀ (s t : Solid) (b : Brep) pick first (d : Surd) (a : Angle) w2 (c : Solid.Corner) l,
  Brep.make s = .ok b → Solid.corners' b pick first = .ok (c :: l) → s.blended pick first (.angled d a) w2 = .ok t →
    t.exactness ≤ a.mark

/-- Chamfers of edges of a given boundary, each by its own bevel, are no more exact than it. -/
def bevelledEdgesMark : Prop := ∀ (s t : Solid) (b : Brep) bevels first,
  s.bevelledEdges b bevels first = .ok t → t.exactness ≤ b.exactness

/-- Chamfers of edges of a given boundary are no more exact than the angle of any of their bevels given by an `Angle` that
chamfers an edge. -/
def bevelledEdgesAngleMark : Prop := ∀ (s t : Solid) (b : Brep) bevels pick first (d : Surd) (a : Angle)
    (c : Solid.Corner) l,
  (.angled d a, pick) ∈ bevels → Solid.cornersOn b pick first = .ok (c :: l) →
    s.bevelledEdges b bevels first = .ok t → t.exactness ≤ a.mark

/-- Chamfers of edges that are picked by the names of their faces are no more exact than the boundary they are found on. -/
def chamferedOnMark : Prop := ∀ (s t : Solid) (b : Brep) edges bevel first,
  Brep.make s = .ok b → s.chamferedOn edges bevel first = .ok t → t.exactness ≤ b.exactness

/-- Chamfers, each by its own bevel, are no more exact than the boundary they are found on. -/
def bevelledEachMark : Prop := ∀ (s t : Solid) (b : Brep) bevels first,
  Brep.make s = .ok b → s.bevelledEach bevels first = .ok t → t.exactness ≤ b.exactness

/-- Chamfers by one bevel are no more exact than the boundary they are found on. -/
def bevelledMark : Prop := ∀ (s t : Solid) (b : Brep) pick first bevel,
  Brep.make s = .ok b → s.bevelled pick first bevel = .ok t → t.exactness ≤ b.exactness

/-- Chamfers that grow along their edges are no more exact than the boundary they are found on. -/
def bevelledToMark : Prop := ∀ (s t : Solid) (b : Brep) pick first bevel,
  Brep.make s = .ok b → s.bevelledTo pick first bevel = .ok t → t.exactness ≤ b.exactness

/-- Blends are no more exact than the boundary they are found on. -/
def blendedMark : Prop := ∀ (s t : Solid) (b : Brep) pick first bevel w2,
  Brep.make s = .ok b → s.blended pick first bevel w2 = .ok t → t.exactness ≤ b.exactness

/-- Fillets of edges of a given boundary are no more exact than it. -/
def filletedEdgesOnceMark : Prop := ∀ (s t : Solid) (b : Brep) pick r,
  s.filletedEdgesOnce b pick r = .ok t → t.exactness ≤ b.exactness

/-- Fillets of edges of a given boundary, and of those that run on from them, are no more exact than it. -/
def filletedEdgesMark : Prop := ∀ (s t : Solid) (b : Brep) pick r chain,
  s.filletedEdges b pick r chain = .ok t → t.exactness ≤ b.exactness

/-- Fillets of edges that are picked by the names of their faces are no more exact than the boundary they are found on. -/
def filletedOnMark : Prop := ∀ (s t : Solid) (b : Brep) edges r,
  Brep.make s = .ok b → s.filletedOn edges r = .ok t → t.exactness ≤ b.exactness

/-- A shell open at faces that are picked by name is no more exact than the boundary they are found on. -/
def shelledOnMark : Prop := ∀ (s t : Solid) (b : Brep) faces d outward,
  Brep.make s = .ok b → s.shelledOn faces d outward = .ok t → t.exactness ≤ b.exactness

/-- Fillets of several radii of edges that are picked by name are no more exact than the boundary they are found on. -/
def filletedOnEachMark : Prop := ∀ (s t : Solid) (b : Brep) rounds,
  Brep.make s = .ok b → s.filletedOnEach rounds = .ok t → t.exactness ≤ b.exactness

/-- A draft of faces that are picked by name is no more exact than the boundary they are found on. -/
def draftedOnMark : Prop := ∀ (s t : Solid) (b : Brep) faces pull level a,
  Brep.make s = .ok b → s.draftedOn faces pull level a = .ok t → t.exactness ≤ b.exactness

/-- Fillets on a given boundary are no more exact than it. -/
def filletedOnceMark : Prop := ∀ (s t : Solid) (b : Brep) pick r,
  s.filletedOnce b pick r = .ok t → t.exactness ≤ b.exactness

/-- Fillets are no more exact than the boundary of the solid they are found on, nor than the second boundary they read
where concave and convex edges are both picked. -/
def filletedMark : Prop := ∀ (s t : Solid) (b : Brep) pick r chain,
  Brep.make s = .ok b → s.filleted pick r chain = .ok t → t.exactness ≤ b.exactness

/-- Fillets of varying radius on a given boundary are no more exact than it. -/
def easedEdgesMark : Prop := ∀ (s t : Solid) (b : Brep) pick r, s.easedEdges b pick r = .ok t → t.exactness ≤ b.exactness

/-- Fillets that grow from the tip of a cone, of edges picked by name, are no more exact than the boundary they are found on. -/
def easedOnMark : Prop := ∀ (s t : Solid) (b : Brep) edges r,
  Brep.make s = .ok b → s.easedOn edges r = .ok t → t.exactness ≤ b.exactness

/-- Fillets of varying radius are no more exact than the boundary they are found on. -/
def easedMark : Prop := ∀ (s t : Solid) (b : Brep) pick r,
  Brep.make s = .ok b → s.eased pick r = .ok t → t.exactness ≤ b.exactness

/-- An edit of faces is no more exact than the boundary of the solid it edits. -/
def editedMark : Prop := ∀ (s t : Solid) (b : Brep) change,
  Brep.make s = .ok b → s.edited change = .ok t → t.exactness ≤ b.exactness

/-- A solid described by its faces is no more exact than its recipe, nor than the boundary that they are read from, whatever boundary is
given. -/
def fromFacesMark : Prop := ∀ (s t : Solid) (b c : Brep) gone all left,
  s.fromFaces b gone all = .ok (t, c, left) → t.exactness ≤ s.exactness ∧ t.exactness ≤ b.exactness

/-- The recipes for a solid whose faces have passed others are no more exact than its own recipe, nor than the boundary that is given. -/
def sweptMark : Prop := ∀ (s : Solid) (b : Brep) moves l,
  s.swept b moves = some l → ∀ t ∈ l, t.exactness ≤ s.exactness ∧ t.exactness ≤ b.exactness

/-- A draft is no more exact than the boundary of the solid it drafts. -/
def draftedMark : Prop := ∀ (s t : Solid) (b : Brep) pick pull level cos sin,
  Brep.make s = .ok b → s.drafted pick pull level cos sin = .ok t → t.exactness ≤ b.exactness

/-- A draft by an `Angle` is no more exact than the boundary of the solid it drafts. -/
def draftedByMark : Prop := ∀ (s t : Solid) (b : Brep) pick pull level a,
  Brep.make s = .ok b → s.draftedBy pick pull level a = .ok t → t.exactness ≤ b.exactness

/-- Rounds of edges and vertices are no more exact than the boundary they are found on. -/
def roundedMark : Prop := ∀ (s t : Solid) (b : Brep) radius,
  Brep.make s = .ok b → s.rounded radius = .ok t → t.exactness ≤ b.exactness

/-- Each piece near a given boundary is no more exact than it. -/
def nearMark : Prop := ∀ (b : Brep) t inward kept sharp (l : List Solid),
  Solid.near b t inward kept sharp = .ok l → ∀ x ∈ l, x.exactness ≤ b.exactness

/-- Each piece that moving faces pass over is no more exact than the boundary they are read from. -/
def passedOverMark : Prop := ∀ (s : Solid) (b : Brep) t still (l : List Solid),
  s.passedOver b t still = .ok l → ∀ x ∈ l, x.exactness ≤ b.exactness

/-- A grown rod is no more exact than the boundary of the rod without a box. -/
def grownRodMark : Prop := ∀ (sides : List (Surf × Bool)) t (b : Brep) (u : Solid),
  Brep.makeUnbounded (.prim sides none) = .ok b → Solid.grownRod sides t = .ok (some u) → u.exactness ≤ b.exactness

/-- A grown solid that is not grown as a rod is no more exact than its boundary. -/
def grownMark : Prop := ∀ (s u : Solid) (b : Brep) t,
  (∀ notes sides box x, s.peeled = (notes, .prim sides box) → Solid.grownRod sides t ≠ .ok (some x)) →
    Brep.make s = .ok b → s.grown t = .ok u → u.exactness ≤ b.exactness

/-- A shrunk solid that is not shrunk one half-space at a time is no more exact than its boundary. -/
def shrunkMark : Prop := ∀ (s u : Solid) (b : Brep) t,
  Solid.shrunk.each t s = .ok none → Brep.make s = .ok b → s.shrunk t = .ok u → u.exactness ≤ b.exactness

/-- A hollowed solid is no more exact than its boundary. -/
def hollowedMark : Prop := ∀ (s u : Solid) (b : Brep) t opening,
  Brep.make s = .ok b → s.hollowed t opening = .ok u → u.exactness ≤ b.exactness

/-- What wraps a solid is no more exact than its boundary. -/
def wrappedMark : Prop := ∀ (s u : Solid) (b : Brep) t opening,
  Brep.make s = .ok b → s.wrapped t opening = .ok u → u.exactness ≤ b.exactness

/-- A thickened sheet is no more exact than the boundary it is part of. -/
def thickenedMark : Prop := ∀ (sh : Solid.Sheet) (u : Solid) (b : Brep) out in_ sharp,
  Brep.make (sh.of ∩ sh.within) = .ok b → sh.thickened out in_ sharp = .ok u → u.exactness ≤ b.exactness

/-- An opened solid is no more exact than its boundary.

It is stated without a proof. Both steps of `opened` can take a path that reads no boundary of the solid: `shrunk`
offsets each half-space of an intersection, and `grown` grows a rod from the boundary of the rod without its box. What
it makes is then no more exact than the boundaries it reads, which need not be that of the solid. -/
def openedMark : Prop := ∀ (s u : Solid) (b : Brep) r,
  Brep.make s = .ok b → s.opened r = .ok u → u.exactness ≤ b.exactness

/-- A filled solid is no more exact than its boundary.

It is stated without a proof, for the reason `Spec.openedMark` gives. -/
def filledMark : Prop := ∀ (s u : Solid) (b : Brep) r,
  Brep.make s = .ok b → s.filled r = .ok u → u.exactness ≤ b.exactness

/-- Where the test of an end fails, `Solid.boxed` gives the part without a box. Otherwise its result is no more
exact than each boundary it builds, of the planar sides alone and, unless those alone give a box, of all the sides
within the box of the first. -/
def boxedMark : Prop := ∀ (sides : List (Surf × Bool)) (t : Solid), Solid.boxed sides = .ok t →
  if !Solid.boundedBy sides then t = .prim sides none else
    let flat := Brep.makeUnbounded (.prim (Solid.planarSides sides) none)
    let outer := flat.toOption.bind (Solid.surely (Solid.planarSides sides))
    (∀ b, flat = .ok b → t.exactness ≤ b.exactness) ∧
      (∀ b, ¬((Solid.planarSides sides).length = sides.length ∧ outer.isSome) →
        Brep.makeUnbounded (.prim sides outer) = .ok b → t.exactness ≤ b.exactness)

/-- A part offset with sharp edges is no more exact than its boundary. -/
def sharplyMark : Prop := ∀ (sides : List (Surf × Bool)) box (b : Brep) (u : Solid) t still,
  Brep.makeUnbounded (.prim sides box) = .ok b → (Solid.prim sides box).sharply t still = .ok u → u.exactness ≤ b.exactness

/-- A shell of a part is no more exact than the part's boundary. -/
def shellMark : Prop := ∀ (sides : List (Surf × Bool)) box (b : Brep) (u : Solid) t opening,
  Brep.makeUnbounded (.prim sides box) = .ok b → (Solid.prim sides box).shell t opening = .ok u → u.exactness ≤ b.exactness

/-- Each solid that `Solid.unite` gives, keeping solids apart, is no more exact than the boundary of any pair of the
solids it was given, one before the other. -/
def uniteMark : Prop := ∀ (l r : List Solid) (a b : Solid) (c : Brep),
  Solid.unite l false = .ok r → (a, b) ∈ Brep.pairs l → Brep.make (a ∩ b) = .ok c → ∀ x ∈ r, x.exactness ≤ c.exactness

end Spec

/-! ### The helper -/

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    (m >>= f) = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

@[simp] private theorem ok_bind {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl

/-- Peels the steps of a `do` block that gave `.ok`, down to the last one. -/
local macro "peel " h:ident : tactic => `(tactic| repeat' obtain ⟨_, _, $h⟩ := bind_eq_ok.1 $h)

namespace Solid

theorem exactness_withMark (s : Solid) (m : Exactness) : (s.withMark m).exactness = s.exactness.min m := by
  unfold withMark
  split_ifs with h
  · exact (Exactness.le_def.1 h).symm
  · exact Exactness.min_comm _ _

theorem bare_withMark (s : Solid) (m : Exactness) : (s.withMark m).bare = s.bare := by
  unfold withMark; split <;> rfl

theorem withMark_le (s : Solid) (m : Exactness) : (s.withMark m).exactness ≤ m := by
  rw [exactness_withMark]
  exact Exactness.min_le_right _ _

theorem withMark_le_self (s : Solid) (m : Exactness) : (s.withMark m).exactness ≤ s.exactness := by
  rw [exactness_withMark]
  exact Exactness.min_le_left _ _

end Solid

private theorem ok_withMark {s t : Solid} {m : Exactness} (h : (pure (s.withMark m) : Res Solid) = .ok t) :
    t.exactness ≤ m := by
  cases h
  exact Solid.withMark_le s m

private theorem foldl_le {α : Type} (f : Exactness → α → Exactness) (hf : ∀ m x, f m x ≤ m) :
    ∀ (l : List α) (a : Exactness), l.foldl f a ≤ a
  | [], a => Exactness.le_refl a
  | x :: l, a => Exactness.le_trans (foldl_le f hf l (f a x)) (hf a x)

private theorem foldl_le_of_mem {α : Type} (f : Exactness → α → Exactness) (hf : ∀ m x, f m x ≤ m) {y : α}
    {k : Exactness} (hy : ∀ m, f m y ≤ k) : ∀ (l : List α) (a : Exactness), y ∈ l → l.foldl f a ≤ k
  | [], _, h => by cases h
  | x :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Exactness.le_trans (foldl_le f hf l _) (hy a)
    · exact foldl_le_of_mem f hf hy l _ h

private theorem mapM_cons_ok {ε α β : Type} {f : α → Except ε β} {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = .ok ys) : ∃ y ys', ys = y :: ys' := by
  simp only [List.mapM_cons] at h
  obtain ⟨y, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨ys', -, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨y, ys', rfl⟩

private theorem mapM_ok_mem {ε α β : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | x :: xs, ys, h, z, hz => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys', hys, h⟩ := bind_eq_ok.1 h
    cases h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨y', hy', e⟩ := mapM_ok_mem hys z hz
      exact ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- A boundary is no more exact than the least mark of its recipe. -/
theorem Brep.exactness_le_of_make {s : Solid} {b : Brep} (h : Brep.make s = .ok b) : b.exactness ≤ s.exactness := by
  rw [Brep.make_eq] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  cases hb : Brep.makeScaled s.bare with
  | error e => rw [hb] at h; cases h
  | ok c =>
    rw [hb] at h
    cases h
    exact Exactness.min_le_right _ _

theorem Spec.markPoints_holds : Spec.markPoints := fun s m => by
  unfold Solid.withMark
  split_ifs
  · exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  · exact ⟨rfl, rfl, fun _ => rfl, rfl⟩

theorem Spec.markLowers_holds : Spec.markLowers := fun s m => by
  refine ⟨Solid.exactness_withMark s m, fun h => by simp only [Solid.withMark, h, ↓reduceIte], fun n hn => ?_⟩
  unfold Solid.withMark
  split_ifs
  · exact hn
  · exact List.mem_cons_of_mem _ hn

theorem Spec.markReport_holds : Spec.markReport := fun s m _ h =>
  have hr := Solid.exactness_le_of_report h
  ⟨Exactness.le_trans hr (Solid.withMark_le s m), Exactness.le_trans hr (Solid.withMark_le_self s m)⟩

/-! ### Angles -/

theorem Angle.ofDegrees_mark (a : Rat) : (Angle.ofDegrees a).mark = degreesExactness a := rfl

theorem Spec.angleOfDegrees_holds : Spec.angleOfDegrees := fun a => by
  refine ⟨?_, by rw [Angle.ofDegrees_mark], by rw [Angle.ofDegrees_mark]⟩
  unfold Angle.ofDegrees
  cases degrees a
  rfl

theorem Spec.angleMarks_holds : Spec.angleMarks := fun s t a a' => by
  refine ⟨fun h => ?_, Solid.withMark_le _ _, fun c ax h => ?_, fun pick pull level h => ?_⟩
  · simp only [Solid.turnedBy] at h
    peel h
    exact ok_withMark h
  · simp only [Solid.turnBy] at h
    peel h
    exact Exactness.le_min_iff.1 (ok_withMark h)
  · simp only [Solid.draftedBy] at h
    peel h
    exact ok_withMark h

/-! ### Operations that read a boundary -/

theorem Spec.bevelledEdgesMark_holds : Spec.bevelledEdgesMark := fun s t b bevels first h => by
  simp only [Solid.bevelledEdges] at h
  peel h
  refine Exactness.le_trans (ok_withMark h) (foldl_le _ (fun m x => ?_) _ _)
  split
  · exact Exactness.le_refl _
  · exact Exactness.min_le_left _ _

theorem Spec.bevelledEachMark_holds : Spec.bevelledEachMark := fun s t b _ first h1 h => by
  simp only [Solid.bevelledEach, h1, ok_bind, Res.asked_eq_ok] at h
  exact Spec.bevelledEdgesMark_holds s t b _ first h

theorem Spec.bevelledEdgesAngleMark_holds : Spec.bevelledEdgesAngleMark :=
    fun s t b bevels pick first d a c l hm h2 h => by
  simp only [Solid.bevelledEdges] at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok.1 h
  peel h
  refine Exactness.le_trans (ok_withMark h) ?_
  obtain ⟨y, hy, hfy⟩ := mapM_ok_mem hf _ hm
  simp only [h2, ok_bind] at hfy
  obtain ⟨r, hr, hfy⟩ := bind_eq_ok.1 hfy
  cases hfy
  obtain ⟨z, zs, rfl⟩ := mapM_cons_ok hr
  refine foldl_le_of_mem _ (fun m x => ?_) (fun m => ?_) _ _ hy
  · split
    · exact Exactness.le_refl _
    · exact Exactness.min_le_left _ _
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact Exactness.min_le_right _ _

theorem Spec.bevelledEachAngleMark_holds : Spec.bevelledEachAngleMark :=
    fun s t b bevels pick first d a c l h1 hm h2 h => by
  simp only [Solid.bevelledEach, h1, ok_bind, Res.asked_eq_ok] at h
  exact Spec.bevelledEdgesAngleMark_holds s t b _ (pick ·.mark) first d a c l
    (List.mem_map.2 ⟨_, hm, rfl⟩) h2 h

theorem Spec.bevelledMark_holds : Spec.bevelledMark := fun s t b _ first _ h1 h =>
  Spec.bevelledEachMark_holds s t b _ first h1 (Res.calledAs_eq_ok.1 h)

theorem Spec.bevelAngleMark_holds : Spec.bevelAngleMark := fun s t b pick first d a c l h1 h2 h =>
  Spec.bevelledEachAngleMark_holds s t b _ pick first d a c l h1 (List.mem_singleton.2 rfl) h2
    (Res.calledAs_eq_ok.1 h)

theorem Spec.bevelledToMark_holds : Spec.bevelledToMark := fun s t b pick first bevel h1 h => by
  simp only [Solid.bevelledTo, h1, ok_bind, Res.asked_eq_ok] at h
  peel h
  refine Exactness.le_trans (ok_withMark h) (foldl_le _ (fun m x => ?_) _ _)
  rcases x with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩
  exact Exactness.le_trans (Exactness.min_le_left _ _) (Exactness.min_le_left _ _)

theorem Spec.bevelledToAngleMark_holds : Spec.bevelledToAngleMark := fun s t b pick first d a c l h1 h2 h => by
  simp only [Solid.bevelledTo, h1, h2, ok_bind, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  peel h
  refine Exactness.le_trans (ok_withMark h) ?_
  obtain ⟨z, zs, rfl⟩ := mapM_cons_ok hr
  exact foldl_le_of_mem _ (fun _ _ => Exactness.le_trans (Exactness.min_le_left _ _) (Exactness.min_le_left _ _))
    (fun _ => Exactness.min_le_right _ _) _ _ (List.mem_cons_self ..)

theorem Spec.bevelledToEndsMark_holds : Spec.bevelledToEndsMark :=
    fun s t b pick first bevel l h1 h2 h c hc x y hxy => by
  simp only [Solid.bevelledTo, h1, h2, ok_bind, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  peel h
  obtain ⟨z, hz, e⟩ := mapM_ok_mem hr c hc
  -- What the step keeps of a corner is its two ends, each beside where its bevel ends.
  have ends : z.2.1.1 = x.at_ ∧ z.2.2.1 = y.at_ := by
    split at e
    · rename_i hm
      obtain ⟨hm, -⟩ := Prod.mk.injEq .. ▸ hm
      cases hxy.symm.trans hm
      split at e
      · cases e
      · simp only [bind_eq_ok] at e
        obtain ⟨_, ⟨_, -, e1⟩, _, ⟨_, -, e2⟩, e⟩ := e
        cases e1; cases e2; cases e
        exact ⟨rfl, rfl⟩
    · cases e
  rw [← ends.1, ← ends.2]
  obtain ⟨c', ⟨p, a, a'⟩, ⟨q, d, d'⟩⟩ := z
  have step : ∀ m x, (fun (m : Exactness) (x : Solid.Corner × (P3 × Solid.P2 × Solid.P2) × P3 × Solid.P2 × Solid.P2) =>
      (m.min (bevel x.2.1.1).mark).min (bevel x.2.2.1).mark) m x ≤ m := fun _ _ =>
    Exactness.le_trans (Exactness.min_le_left _ _) (Exactness.min_le_left _ _)
  exact ⟨Exactness.le_trans (ok_withMark h) (foldl_le_of_mem _ step
      (fun _ => Exactness.le_trans (Exactness.min_le_left _ _) (Exactness.min_le_right _ _)) _ _ hz),
    Exactness.le_trans (ok_withMark h) (foldl_le_of_mem _ step (fun _ => Exactness.min_le_right _ _) _ _ hz)⟩

theorem Spec.blendedAngleMark_holds : Spec.blendedAngleMark := fun s t b pick first d a w2 c l h1 h2 h => by
  simp only [Solid.blended, h1, h2, ok_bind, Res.asked_eq_ok] at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  peel h
  refine Exactness.le_trans (ok_withMark h) ?_
  obtain ⟨z, zs, rfl⟩ := mapM_cons_ok hr
  exact Exactness.min_le_right _ _

theorem Spec.blendedMark_holds : Spec.blendedMark := fun s t b pick first bevel w2 h1 h => by
  simp only [Solid.blended, h1, ok_bind, Res.asked_eq_ok] at h
  split at h
  · cases h
  peel h
  refine Exactness.le_trans (ok_withMark h) ?_
  split
  · exact Exactness.le_refl _
  · exact Exactness.min_le_left _ _

theorem Spec.filletedEdgesOnceMark_holds : Spec.filletedEdgesOnceMark := fun s t b pick r h => by
  simp only [Solid.filletedEdgesOnce] at h
  peel h
  repeat' split at h
  all_goals
    peel h
    exact ok_withMark h

theorem Spec.filletedOnceMark_holds : Spec.filletedOnceMark := fun s t b _ r h =>
  Spec.filletedEdgesOnceMark_holds s t b _ r h

theorem Spec.filletedEdgesMark_holds : Spec.filletedEdgesMark := fun s t b pick r chain h => by
  simp only [Solid.filletedEdges] at h
  peel h
  split at h
  · first
      | exact Spec.filletedEdgesOnceMark_holds _ _ _ _ _ h
      | obtain ⟨_, hx, h⟩ := bind_eq_ok.1 h
        cases h
        exact Spec.filletedEdgesOnceMark_holds _ _ _ _ _ hx
  · obtain ⟨filled, hf, h⟩ := bind_eq_ok.1 h
    obtain ⟨b', hb, h⟩ := bind_eq_ok.1 h
    have hm : b'.exactness ≤ filled.exactness := by
      rw [Brep.makeUnbounded_eq] at hb
      cases he : Brep.makeScaled filled.bare <;> rw [he] at hb <;> cases hb
      exact Exactness.min_le_right _ _
    exact Exactness.le_trans (Spec.filletedEdgesOnceMark_holds _ _ _ _ _ h)
      (Exactness.le_trans hm (Spec.filletedEdgesOnceMark_holds _ _ _ _ _ hf))

theorem Spec.filletedMark_holds : Spec.filletedMark := fun s t b pick r chain h1 h => by
  simp only [Solid.filleted, h1, ok_bind, Res.asked_eq_ok] at h
  split at h
  · cases h
  exact Spec.filletedEdgesMark_holds s t b _ r chain h

private theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok y => cases h; rfl

theorem Spec.filletedOnMark_holds : Spec.filletedOnMark := fun s t b edges r h1 h => by
  simp only [Solid.filletedOn, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.filletedEdgesMark_holds s t b _ r _ (mapError_eq_ok h)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.chamferedOnMark_holds : Spec.chamferedOnMark := fun s t b edges bevel first h1 h => by
  simp only [Solid.chamferedOn, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.bevelledEdgesMark_holds s t b _ _ (mapError_eq_ok h)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.shelledOnMark_holds : Spec.shelledOnMark := fun s t b faces d outward h1 h => by
  simp only [Solid.shelledOn, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_left _ _)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.draftedOnMark_holds : Spec.draftedOnMark := fun s t b faces pull level a h1 h => by
  simp only [Solid.draftedOn, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_left _ _)
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.easedEdgesMark_holds : Spec.easedEdgesMark := fun s t b pick r h => by
  simp only [Solid.easedEdges] at h
  repeat' (first | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h | split at h)
  all_goals first
    | exact ok_withMark h
    | exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_left _ _)

theorem Spec.easedMark_holds : Spec.easedMark := fun s t b pick r h1 h => by
  simp only [Solid.eased, h1, ok_bind, Res.asked_eq_ok] at h
  exact Spec.easedEdgesMark_holds s t b _ r h

theorem Spec.easedOnMark_holds : Spec.easedOnMark := fun s t b edges r h1 h => by
  simp only [Solid.easedOn, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.easedEdgesMark_holds s t b _ _ h
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.editedMark_holds : Spec.editedMark := fun s t b change h1 h => by
  simp only [Solid.edited, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' (first | exact ok_withMark h | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h | split at h)

theorem Spec.fromFacesMark_holds : Spec.fromFacesMark := fun s t b c gone all left h => by
  simp only [Solid.fromFaces] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  cases h
  exact Exactness.le_min_iff.1 (Exactness.le_trans (Solid.withMark_le _ _) (Exactness.min_le_left _ _))

theorem Spec.sweptMark_holds : Spec.sweptMark := fun s b moves l h t ht => by
  unfold Solid.swept at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
  exact Exactness.le_min_iff.1 (Solid.withMark_le _ _)

theorem Spec.draftedMark_holds : Spec.draftedMark := fun s t b pick pull level cos sin h1 h => by
  simp only [Solid.drafted, h1, ok_bind, Res.asked_eq_ok] at h
  split at h
  · cases h
  peel h
  exact ok_withMark h

theorem Spec.draftedByMark_holds : Spec.draftedByMark := fun s t b pick pull level a h1 h => by
  simp only [Solid.draftedBy] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
  replace hu := Res.calledAs_eq_ok.1 hu
  cases h
  rw [Solid.exactness_withMark]
  exact Exactness.le_trans (Exactness.min_le_left _ _) (Spec.draftedMark_holds s u b pick pull level a.cos a.sin h1 hu)

theorem Spec.roundedMark_holds : Spec.roundedMark := fun s t b radius h1 h => by
  simp only [Solid.rounded, h1, ok_bind, Res.asked_eq_ok] at h
  peel h
  exact ok_withMark h

theorem Spec.filletedOnEachMark_holds : Spec.filletedOnEachMark := fun s t b rounds h1 h => by
  simp only [Solid.filletedOnEach, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.filletedEdgesMark_holds s t b _ _ _ h
    | exact Spec.roundedMark_holds s t b _ h1 h
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h
    | cases h

theorem Spec.nearMark_holds : Spec.nearMark := fun b t inward kept sharp l h => by
  unfold Solid.near at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
    exact fun _ hx => nomatch hx
  simp only at h
  peel h
  cases h
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Solid.withMark_le _ _

theorem Spec.passedOverMark_holds : Spec.passedOverMark := fun s b t still l h => by
  simp only [Solid.passedOver] at h
  obtain ⟨l', hl, h⟩ := bind_eq_ok.1 h
  replace hl := Spec.nearMark_holds b _ _ _ _ _ hl
  -- What the boundary of the result is does not matter here.
  generalize Brep.make _ = r at h
  cases r with
  | error e => cases h
  | ok after =>
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_eq_ok.1 h
      cases h
    · cases h
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact Exactness.le_trans (Solid.withMark_le_self _ _) (hl y hy)

theorem Spec.grownRodMark_holds : Spec.grownRodMark := fun sides t b u h1 h => by
  simp only [Solid.grownRod, h1, ok_bind] at h
  repeat' (first | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h | split at h)
  all_goals try (cases h; done)
  all_goals (cases h; exact Solid.withMark_le _ _)

theorem Spec.grownMark_holds : Spec.grownMark := fun s u b t hr h1 h => by
  simp only [Solid.grown, h1, ok_bind, Res.asked_eq_ok] at h
  repeat' (first | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h | split at h)
  all_goals first
    | exact ok_withMark h
    | exact (hr _ _ _ _ ‹_› ‹_›).elim

theorem Spec.shrunkMark_holds : Spec.shrunkMark := fun s u b t he h1 h => by
  simp only [Solid.shrunk, he, h1, ok_bind, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  peel h
  exact ok_withMark h

theorem Spec.hollowedMark_holds : Spec.hollowedMark := fun s u b t opening h1 h => by
  simp only [Solid.hollowed, h1, ok_bind, Res.asked_eq_ok] at h
  peel h
  exact ok_withMark h

theorem Spec.wrappedMark_holds : Spec.wrappedMark := fun s u b t opening h1 h => by
  simp only [Solid.wrapped, h1, ok_bind, Res.asked_eq_ok] at h
  peel h
  exact ok_withMark h

theorem Spec.thickenedMark_holds : Spec.thickenedMark := fun sh u b out in_ sharp h1 h => by
  simp only [Solid.Sheet.thickened, h1, ok_bind, Res.asked_eq_ok] at h
  peel h
  exact ok_withMark h

theorem Spec.boxedMark_holds : Spec.boxedMark := fun sides t h => by
  cases hn : (Solid.prim sides none).no
  case some => simp [Solid.boxed, hn, bind, Except.bind, throwThe, MonadExceptOf.throw] at h
  split
  · rename_i he
    simp only [Solid.boxed, hn, he, ↓reduceIte, Res.during_eq_ok] at h
    cases h
    rfl
  rename_i he
  simp only [Solid.boxed, hn, he, Bool.false_eq_true, ↓reduceIte, Res.during_eq_ok] at h
  refine ⟨fun b hb => ?_, fun b hn hb => ?_⟩
  · simp only [hb, Except.toOption, Option.map_some, Option.getD_some] at h
    split at h
    · exact ok_withMark h
    · split at h
      · exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_left _ _)
      · exact ok_withMark h
  · split at h
    · rename_i hc
      exact absurd ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 hc).1, (Bool.and_eq_true_iff.1 hc).2⟩ hn
    · rw [hb] at h
      exact Exactness.le_trans (ok_withMark h) (Exactness.min_le_right _ _)

/-- What an `if` gives is what one of its two sides does. -/
private theorem of_ite_eq {α : Type} {c : Prop} [Decidable c] {a b d : α} (h : (if c then a else b) = d) : a = d ∨ b = d := by
  split at h
  · exact .inl h
  · exact .inr h

private theorem sharplyByParts_le {sides : List (Surf × Bool)} {box} {b : Brep} {u : Solid} {t : Surd} {still}
    (h1 : Brep.makeUnbounded (.prim sides box) = .ok b) (h : (Solid.prim sides box).sharplyByParts t still = .ok u) :
    u.exactness ≤ b.exactness := by
  simp only [Solid.sharplyByParts, Solid.trimmed, Solid.peeled] at h
  obtain ⟨⟨asked, m⟩, -, hm⟩ := bind_eq_ok.1 h
  dsimp only at hm
  split at hm
  · obtain ⟨v, hv, e⟩ := bind_eq_ok.1 hm
    cases e
    refine Exactness.le_trans (Solid.withMark_le_self v m) ?_
    clear h hm
    simp only [Solid.sharplyByParts.go, h1, Except.toOption, Option.map, Option.getD] at hv
    split at hv
    · cases hv
    repeat' (first | obtain ⟨_, _, hv⟩ := bind_eq_ok.1 hv | split at hv)
    all_goals exact ok_withMark hv
  · obtain ⟨b', hb', hm⟩ := bind_eq_ok.1 hm
    have hb : b' = b := by
      obtain ⟨-, -, hb'⟩ := bind_eq_ok.1 hb'
      exact Except.ok.inj (hb'.symm.trans h1)
    subst hb
    obtain ⟨v, -, hm⟩ := bind_eq_ok.1 hm
    obtain hm | hm := of_ite_eq hm
    · exact Exactness.le_trans (ok_withMark hm) (Exactness.min_le_right _ _)
    obtain ⟨after, -, hm⟩ := bind_eq_ok.1 hm
    split at hm
    · cases hm
    · exact Exactness.le_trans (ok_withMark hm) (Exactness.le_trans (Exactness.min_le_left _ _) (Exactness.min_le_right _ _))

theorem Spec.sharplyMark_holds : Spec.sharplyMark := fun sides box b u t still h1 h => by
  simp only [Solid.sharply] at h
  split at h
  · cases h
    exact sharplyByParts_le h1 ‹_›
  · simp only [Solid.peeled, Bool.or_true, ↓reduceIte] at h
    cases h

theorem Spec.shellMark_holds : Spec.shellMark := fun sides box b u t opening h1 h => by
  simp only [Solid.shell, Solid.renoted, Res.asked_eq_ok] at h
  peel h
  cases h
  exact Exactness.le_trans (Solid.withMark_le_self _ _)
    (Exactness.le_trans (Exactness.min_le_right _ _) (Spec.sharplyMark_holds sides box b _ _ _ h1 ‹_›))

private theorem pairs_map {α β : Type} (g : α → β) :
    ∀ l : List α, Brep.pairs (l.map g) = (Brep.pairs l).map fun p => (g p.1, g p.2)
  | [] => rfl
  | x :: l => by simp [Brep.pairs, pairs_map g l, Function.comp_def]

private theorem foldl_min_le {α : Type} (g : α → Exactness) :
    ∀ (l : List α) (e : Exactness) (y : α), y ∈ l → l.foldl (fun m x => m.min (g x)) e ≤ g y
  | [], _, _, hy => by cases hy
  | x :: l, e, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Exactness.le_trans (foldl_le _ (fun m x => Exactness.min_le_left _ _) l _) (Exactness.min_le_right _ _)
    · exact foldl_min_le g l _ y hy

theorem Spec.uniteMark_holds : Spec.uniteMark := fun l r a b c h hab hc x hx => by
  simp only [Solid.unite, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨read, hread, h⟩ := bind_eq_ok.1 h
  cases h
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  refine Exactness.le_trans (Solid.withMark_le _ _) ?_
  have hl : l = l.zipIdx.map Prod.fst := by simp
  rw [hl, pairs_map] at hab
  obtain ⟨p, hp, e⟩ := List.mem_map.1 hab
  obtain ⟨z, hz, hfz⟩ := mapM_ok_mem hread p hp
  obtain ⟨⟨a', i⟩, ⟨b', j⟩⟩ := p
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [hc, ok_bind] at hfz
  cases hfz
  exact foldl_min_le _ _ _ _ hz

end LeanKernel
