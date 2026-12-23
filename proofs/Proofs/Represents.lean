import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Thickening
import Proofs.Hull
import Proofs.Space

/-!
# A set of Euclidean space and the recipe that is it

A set written in Mathlib's words, such as `Metric.closedBall 0 1`, and a recipe of the kernel say
the same thing when the regularized point set of the recipe (`Solid.regular`) is the set. In this
file we define this relation and state, for each family of sets, which recipe it holds for. What
is proved about the regularized point set of the recipe, such as its volume, is then a fact about
the set.

The sets are closed balls, boxes of coordinates, convex hulls of finitely many points, cylinders,
truncated cones, cones and tori, and the unions, regularized intersections and regularized
differences of sets that have a recipe. A cylinder, a cone and a torus have no name in Mathlib. They
are defined here with its inner product, its distance from a set and its closed thickening, for any
real inner product space, and without the kernel's polynomials.

## What a recipe cannot be

A represented set is the closure of its interior, because the meaning of a recipe is regularized. So
a point, a disc, a segment and a sphere have no recipe, and the statements exclude the numbers for
which a member of a family is one of these: a ball of radius zero, a box with a side of no length,
points in one plane, a cylinder between two equal ends, a torus whose tube has no radius. The
kernel's numbers (`Surd`) are made of rational numbers by arithmetic and square roots, so the
statements reach no ball of radius `π`. Nor do they reach a set whose boundary is not on surfaces
of the kernel.

## Main definitions

* `LeanKernel.Solid.Represents`: the solid of a recipe is a set, and the recipe meets the conditions
  of the statements about recipes.
* `LeanKernel.Representable`: a set with a recipe that represents it.
* `LeanKernel.solidCylinder`, `LeanKernel.solidFrustum`, `LeanKernel.solidCone`,
  `LeanKernel.solidTorus`: the sets that have no name in Mathlib.

## Main statements

Each is a `Prop`, proved in `Proofs/RepresentsHolds.lean` by the theorem of the same name with
`_holds`.

* `LeanKernel.Spec.ballRepresents`, `LeanKernel.Spec.boxRepresents`,
  `LeanKernel.Spec.cylinderRepresents`, `LeanKernel.Spec.hullRepresents`,
  `LeanKernel.Spec.frustumRepresents`, `LeanKernel.Spec.coneRepresents`,
  `LeanKernel.Spec.torusRepresents`: the families.
* `LeanKernel.Spec.unionRepresents`, `LeanKernel.Spec.interRepresents`,
  `LeanKernel.Spec.diffRepresents`: the Boolean operations.

## Tags

regularized set, recipe, closed ball, box, convex hull, cylinder, cone, torus
-/

open Metric Set

namespace LeanKernel

/-! ### The relation -/

/-- The solid of the recipe `s` is the set `A`, and `s` meets the conditions that the statements
about recipes ask for.

The recipe has an end (`Solid.bounded`), so a half-space, for which the kernel reports nothing,
meets all the conditions but that one. The conditions do not say that the kernel reports a volume for `s`:
it can still refuse to measure how the surfaces of `s` meet. -/
structure Solid.Represents (s : Solid) (A : Set Space) : Prop where
  /-- The numbers of the recipe are well formed. -/
  fit : s.Fit
  /-- The surfaces of the recipe are surfaces of their kinds. -/
  proper : s.Proper
  /-- Each part of the recipe lies in the box that it is assigned. -/
  boxed : s.Boxed
  /-- The kernel refuses no part of the recipe. -/
  accepted : s.no = none
  /-- The recipe passes the kernel's test of an end. -/
  bounded : s.bounded = true
  /-- The regularized point set of the recipe is the set. -/
  regular_eq : s.regular = A

/-- The set `A` is the solid of a recipe. The recipe is data, and a set has many: two instances for
one set need not hold the same recipe. -/
class Representable (A : Set Space) where
  /-- The recipe. -/
  recipe : Solid
  /-- The solid of the recipe is the set. -/
  represents : recipe.Represents A

/-! ### Cylinders, cones and tori -/

section Sets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The solid cylinder of radius `r` between `p` and `q`: the points between the two planes through
`p` and `q` square to the axis that are at most `r` from the axis, the line through `p` and `q`.
Where `p = q` there is no axis, and this is a closed ball. -/
def solidCylinder (p q : E) (r : ℝ) : Set E :=
  {x | inner ℝ (x - p) (q - p) ∈ Icc 0 (‖q - p‖ ^ 2) ∧ infDist x line[ℝ, p, q] ≤ r}

/-- The solid truncated cone between `p`, with radius `r`, and `q`, with radius `s`: the points
between the two planes through `p` and `q` square to the axis whose distance from the axis is at
most the radius at their height, which goes from `r` to `s` in proportion. -/
def solidFrustum (p q : E) (r s : ℝ) : Set E :=
  {x | inner ℝ (x - p) (q - p) ∈ Icc 0 (‖q - p‖ ^ 2) ∧
    infDist x line[ℝ, p, q] ≤
      AffineMap.lineMap r s (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2)}

/-- The solid cone with its apex at `q`, over the disc of radius `r` about `p` square to the
axis. -/
def solidCone (p q : E) (r : ℝ) : Set E := solidFrustum p q r 0

/-- The solid torus: the points at most `r` from the circle of radius `R` about `c` in the plane
square to `a`. Where `r` is at least `R` the tube meets itself and the torus has no hole. -/
def solidTorus (c a : E) (R r : ℝ) : Set E :=
  cthickening r (sphere c R ∩ {x | inner ℝ (x - c) a = 0})

end Sets

namespace Spec

/-! ### The families -/

/-- A closed ball. A ball of radius zero is a point, which has no recipe, and one of negative radius
is empty, while the kernel keeps only the square of a radius. -/
def ballRepresents : Prop := ∀ (c : P3) (r : Surd), c.Fit → r.Fit → 0 < r.val →
  (Solid.ball c r).Represents (closedBall c.toSpace r.val)

/-- A box: the points each of whose coordinates lies between those of two corners. With two equal
coordinates it is flat, or less, and has no recipe. -/
def boxRepresents : Prop := ∀ lo hi : P3, lo.Fit → hi.Fit →
  (∀ i, lo.toSpace i < hi.toSpace i) →
  (Solid.block lo hi).Represents (WithLp.ofLp ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp)

/-- A cylinder. Of radius zero it is a segment, and between equal ends the set is a ball, for which
the kernel's cylinder is not the recipe. -/
def cylinderRepresents : Prop := ∀ (p q : P3) (r : Surd), p.Fit → q.Fit → r.Fit →
  p.toSpace ≠ q.toSpace → 0 < r.val →
  (Solid.cylinder p q r).Represents (solidCylinder p.toSpace q.toSpace r.val)

/-- The convex hull of finitely many points that do not lie in one plane, which is what the kernel's
test `Solid.solidly` decides. -/
def hullRepresents : Prop := ∀ l : List P3, (∀ p ∈ l, p.Fit) → Solid.solidly l = true →
  (Solid.hull l).Represents (convexHull ℝ (V3.toSpace '' {p | p ∈ l}))

/-- A truncated cone. One of the radii can be zero, and the two can be equal. Both zero, it is a
segment, and with a negative radius the set is a cone that ends before the end given, which the
kernel refuses to take for a truncated cone. -/
def frustumRepresents : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit →
  p.toSpace ≠ q.toSpace → 0 ≤ r.val → 0 ≤ s.val → 0 < r.val + s.val →
  (Solid.frustum p q r s).Represents (solidFrustum p.toSpace q.toSpace r.val s.val)

/-- A cone with its apex. -/
def coneRepresents : Prop := ∀ (p q : P3) (r : Surd), p.Fit → q.Fit → r.Fit →
  p.toSpace ≠ q.toSpace → 0 < r.val →
  (Solid.frustum p q r 0).Represents (solidCone p.toSpace q.toSpace r.val)

/-- A torus. The tube can be wider than the circle: the statement asks nothing of `r` and `R`
together. With `R` zero the set is a ball, and with `a` zero it is a thick sphere, for which the
kernel's ring is not the recipe. -/
def torusRepresents : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit →
  a.toSpace ≠ 0 → 0 < R.val → 0 < r.val →
  (Solid.ring c a R r).Represents (solidTorus c.toSpace a.toSpace R.val r.val)

/-! ### Boolean operations

Nothing is asked beyond a recipe for each of the two sets: the kernel refuses a part of a union, an
intersection or a difference only where it refuses a part of one of the two, and each of the three
has an end where both parts have one. -/

/-- The union of two represented sets. -/
def unionRepresents : Prop := ∀ (s t : Solid) (A B : Set Space),
  s.Represents A → t.Represents B → (s ∪ t).Represents (A ∪ B)

/-- The regularized intersection of two represented sets. The intersection itself can have a part
with no volume beside it, such as the face that two boxes share. -/
def interRepresents : Prop := ∀ (s t : Solid) (A B : Set Space),
  s.Represents A → t.Represents B → (s ∩ t).Represents (closure (interior (A ∩ B)))

/-- The regularized difference of two represented sets. The difference itself is not closed where
the second set cuts into the first. -/
def diffRepresents : Prop := ∀ (s t : Solid) (A B : Set Space),
  s.Represents A → t.Represents B → (s \ t).Represents (closure (interior (A \ B)))

end Spec

end LeanKernel
