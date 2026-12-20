import LeanKernel
import Proofs.Note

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
* `LeanKernel.Spec.angleMarks`, `LeanKernel.Spec.bevelAngleMark`: what an operation makes from an `Angle` is no more
  exact than the angle.
* `LeanKernel.Spec.bevelledEachMark` and the statements after it: what an operation makes from the boundary of a solid
  is no more exact than that boundary, one statement for each operation.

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

/-- Fillets on a given boundary are no more exact than it. -/
def filletedOnceMark : Prop := ∀ (s t : Solid) (b : Brep) pick r,
  s.filletedOnce b pick r = .ok t → t.exactness ≤ b.exactness

/-- Fillets are no more exact than the boundary of the solid they are found on, nor than the second boundary they read
where concave and convex edges are both picked. -/
def filletedMark : Prop := ∀ (s t : Solid) (b : Brep) pick r chain,
  Brep.make s = .ok b → s.filleted pick r chain = .ok t → t.exactness ≤ b.exactness

/-- Fillets of varying radius are no more exact than the boundary they are found on. -/
def easedMark : Prop := ∀ (s t : Solid) (b : Brep) pick r,
  Brep.make s = .ok b → s.eased pick r = .ok t → t.exactness ≤ b.exactness

/-- An edit of faces is no more exact than the boundary of the solid it edits. -/
def editedMark : Prop := ∀ (s t : Solid) (b : Brep) change,
  Brep.make s = .ok b → s.edited change = .ok t → t.exactness ≤ b.exactness

/-- A draft is no more exact than the boundary of the solid it drafts. -/
def draftedMark : Prop := ∀ (s t : Solid) (b : Brep) pick pull level cos sin,
  Brep.make s = .ok b → s.drafted pick pull level cos sin = .ok t → t.exactness ≤ b.exactness

/-- Rounds of edges and vertices are no more exact than the boundary they are found on. -/
def roundedMark : Prop := ∀ (s t : Solid) (b : Brep) radius,
  Brep.make s = .ok b → s.rounded radius = .ok t → t.exactness ≤ b.exactness

/-- Each piece near a given boundary is no more exact than it. -/
def nearMark : Prop := ∀ (b : Brep) t inward kept sharp named (l : List Solid),
  Solid.near b t inward kept sharp named = .ok l → ∀ x ∈ l, x.exactness ≤ b.exactness

/-- A grown rod is no more exact than the boundary of the rod without a box. -/
def grownRodMark : Prop := ∀ (sides : List (Surf × Bool)) t (b : Brep) (u : Solid),
  Brep.make (.prim sides none) = .ok b → Solid.grownRod sides t = .ok (some u) → u.exactness ≤ b.exactness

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

/-- A part with a box from its own boundary is no more exact than a boundary it builds of some of its sides. -/
def boxedMark : Prop := ∀ (sides : List (Surf × Bool)) (t : Solid),
  Solid.boxed sides = .ok t → ∃ l box b, l ⊆ sides ∧ Brep.make (.prim l box) = .ok b ∧ t.exactness ≤ b.exactness

/-- A part offset with sharp edges is no more exact than its boundary. -/
def sharplyMark : Prop := ∀ (sides : List (Surf × Bool)) box (b : Brep) (u : Solid) t still,
  Brep.make (.prim sides box) = .ok b → (Solid.prim sides box).sharply t still = .ok u → u.exactness ≤ b.exactness

/-- A shell of a part is no more exact than the part's boundary. -/
def shellMark : Prop := ∀ (sides : List (Surf × Bool)) box (b : Brep) (u : Solid) t opening,
  Brep.make (.prim sides box) = .ok b → (Solid.prim sides box).shell t opening = .ok u → u.exactness ≤ b.exactness

/-- Each solid that `Solid.unite` gives, keeping solids apart, is no more exact than the boundary of any pair of the
solids it was given, one before the other. -/
def uniteMark : Prop := ∀ (l r : List Solid) (a b : Solid) (c : Brep),
  Solid.unite l false = .ok r → (a, b) ∈ Brep.pairs l → Brep.make (a ∩ b) = .ok c → ∀ x ∈ r, x.exactness ≤ c.exactness

end Spec

end LeanKernel
