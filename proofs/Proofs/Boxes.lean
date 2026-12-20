import Proofs.Specs

/-!
# The boxes of the constructors

A recipe is inside its boxes (`Solid.Boxed`) when each of its parts that is assigned a box lies in it. The volume
bounds (`Solid.volumeBetween_spec`) and the statements about reports ask for this. In this file we state it for
constructors of the kernel that assign a box.

## Main statements

* `LeanKernel.Spec.frustumBoxed`, `LeanKernel.Spec.ellipticCylinderBoxed`, `LeanKernel.Spec.placedBoxed`,
  `LeanKernel.Spec.quadricBoxed`, `LeanKernel.Spec.extrudeBoxed`, `LeanKernel.Spec.revolveBoxed`,
  `LeanKernel.Spec.hullBoxed`, `LeanKernel.Spec.slidHullBoxed`, `LeanKernel.Spec.boxedBoxed`.

## Tags

bounding box, recipe, frustum, elliptic cylinder, placement
-/

namespace LeanKernel

/-! ### The statements -/

namespace Spec

/-- The closed outline through the points `l`, as the outline of straight legs from its first point round to it
again, is simple (`Simple`): two of its sides meet at most where one ends and the other starts. -/
def SimpleOutline : List Solid.P2 → Prop
  | [] => False
  | p :: rest => Simple p (rest.map Solid.Leg.to ++ [Solid.Leg.to p])

/-- A truncated cone is inside its box. -/
def frustumBoxed : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit → (Solid.frustum p q r s).Boxed

/-- An elliptic cylinder is inside its box. -/
def ellipticCylinderBoxed : Prop := ∀ a b lo hi : Surd, a.Fit → b.Fit → lo.Fit → hi.Fit →
  (Solid.ellipticCylinder a b lo hi).Boxed

/-- Placing keeps a recipe inside its boxes. Let the recipe `s` be fit and inside its boxes, and let `s.placed o i j k`
give `s'`. Then `s'` is inside its boxes. So do `moved`, `scaled`, `upright` and `turned`, which are placements. -/
def placedBoxed : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' → s.Boxed → s'.Boxed

/-- A quadric of revolution between two heights is inside its box. This is a goal: it is not proved. -/
def quadricBoxed : Prop := ∀ p q s lo hi : Surd, p.Fit → q.Fit → s.Fit → lo.Fit → hi.Fit →
  (Solid.quadric p q s lo hi).Boxed

/-- An extruded outline is inside its boxes, when the outline is simple. This is a goal: it is not proved. It is false
without the condition: the outline `(2, 0), (0, 2), (1, 0), (0, 1), (0, 0)` touches itself at `(1, 0)`, the kernel
accepts its extrusion, and one part of that is a sheet without end in a box that ends. -/
def extrudeBoxed : Prop := ∀ (outline : List Solid.P2) (lo hi : Surd), (∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) → lo.Fit →
  hi.Fit → SimpleOutline outline → (Solid.extrude outline lo hi).Boxed

/-- A revolved outline is inside its boxes, when the outline is simple and no point of it is behind the axis. This is
a goal: it is not proved. -/
def revolveBoxed : Prop := ∀ outline : List Solid.P2, (∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) →
  (∀ p ∈ outline, 0 ≤ p.1.val) → SimpleOutline outline → (Solid.revolve outline).Boxed

/-- The convex hull of points that are not all in one plane (`Solid.solidly`) is inside its box. This is a goal: it
is not proved. Without the condition the kernel's hull is a part without end in a box that ends. -/
def hullBoxed : Prop := ∀ points : List P3, (∀ p ∈ points, p.Fit) → Solid.solidly points = true →
  (Solid.hull points).Boxed

/-- The hull of points and of their copies moved by `d`, when these are not all in one plane, is inside its box. It
follows from `hullBoxed` (`slidHullBoxed_of_hullBoxed`), which is not proved. -/
def slidHullBoxed : Prop := ∀ (points : List P3) (d : P3), (∀ p ∈ points, p.Fit) → d.Fit →
  Solid.solidly (points ++ points.map (· + d)) = true → (Solid.slidHull points d).Boxed

/-- The part that `Solid.boxed` makes is inside the box it computes, when the part is bounded and every boundary the
kernel builds for its surfaces is exact. This is a goal: it is not proved. Without the first condition it is false
(`Refuted.not_boxed_outside`): the box is that of the part's boundary, and a part without end can have a boundary
with a small box. The second condition is there because the box of a boundary traced in floating point is not known
to hold that boundary. -/
def boxedBoxed : Prop := ∀ (sides : List (Surf × Bool)) (s : Solid), (∀ x ∈ sides, x.1.Fit) →
  Solid.boxed sides = .ok s → Bornology.IsBounded s.points →
  (∀ (box : Option Box) (b : Brep), Brep.make (.prim sides box) = .ok b → b.exactness = .exact) → s.Boxed

end Spec

end LeanKernel
