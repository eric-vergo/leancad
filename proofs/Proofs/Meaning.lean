import Mathlib.Geometry.Euclidean.Volume.Measure
import Proofs.Specs

/-!
# What a recipe means

In this file we state what it means that the kernel computes with solids of Euclidean space. No
single statement says so. A recipe has a meaning, a set of points of Mathlib's
`EuclideanSpace ℝ (Fin 3)` (`Proofs/Space.lean`), and the statements below say that the kernel's
points, operations and reports are those of that meaning.

Each statement is a `Prop`, as in `Proofs/Specs.lean`. One is proved by a theorem of that type,
named after it with `_holds`; a statement with no such theorem is a goal. The proofs are in
`Proofs/Points.lean`, `Proofs/Regular.lean`, `Proofs/Kinds.lean`, `Proofs/Anchors.lean`,
`Proofs/RegularLayer.lean`, `Proofs/RegularPrimitives.lean`, `Proofs/Similar.lean` and
`Proofs/BlockArea.lean`, and what is proved of the statements about faces is in
`Proofs/Boundary.lean`.

The empty meaning would satisfy most of these statements, so the list is read together with the
statements of the primitives (`Spec.block` and the others in `Proofs/Specs.lean`) and with
`Spec.notDegenerate`, which pin the meaning down. `Proofs/Anchors.lean` proves, for each statement
with conditions, that a block and a block with a ball removed meet them.

The statements use these words of the kernel and of its proofs.

* A number of the kernel (`Surd`) is *fit* (`Surd.Fit`) when its square roots are ordered, each is
  of a positive number, and no integer under a square root is zero. A point, a surface or a recipe
  is fit when its numbers are. The exact arithmetic of the kernel is proved for fit numbers.
* A recipe (`Solid`) is a tree of unions, intersections and differences of parts. A part is a
  list of surfaces, each with a mark for the side taken, and an optional box that should hold the
  part; a recipe is *inside its boxes* (`Solid.Boxed`) when each part with a box lies in it.
* A *refused part* (`Solid.refused`) stands where an operation of the kernel could not make a
  solid. `Solid.no` is the kernel's reason why a recipe is not a solid; it gives one for every
  recipe with a refused part.
* The *report* of a recipe (`Solid.report`) is the kernel's computation of its boundary and of its
  measures. It gives a `Report`, with a volume and, where the kernel can compute it, an area, or
  it refuses with a message.

## Points

* `Spec.exactPoints`: the kernel's exact test of equality is equality of the points denoted.
* `Spec.densePoints`: the points that the kernel can name are dense in space.

## Point sets

* `Spec.oneSpace`: the point set in Euclidean space is the point set in coordinates.
* `Spec.booleans`: union, intersection and difference are those of point sets.
* `Spec.measurable`: every point set is a Borel set.
* `Spec.pointTest`: the kernel's test of a point agrees with the point set, except on a surface
  of which the recipe takes the outside.

## Regularized point sets

* `Spec.tame`: a proper surface is tame.
* `Spec.nullFrontier`: the boundary of a tame recipe's point set is nowhere dense and has volume
  zero.
* `Spec.regularVolume`: regularizing does not change the volume of a tame recipe.
* `Spec.regularBooleans`: for tame recipes, regularizing once at the end is regularizing after
  every operation.

## Placement

* `Spec.placedSimilar`: a placement is a similarity of space.

## Reports

`Spec.volume` and `Spec.area` are in `Proofs/Specs.lean`.

* `Spec.sameMeaning`: the volume and the area of reports not marked approximate depend only on the
  regularized point set.
* `Spec.notDegenerate`: a recipe exists that meets every condition, with a report and the volume
  reported.

## The regularized layer

* `Spec.regularClosed`, `Spec.regularFrontier`, `Spec.regularCompact`, `Spec.regularAgrees`: the
  regularized point set is the closure of its interior, its boundary lies on that of the point
  set, it is compact for a bounded recipe, and it agrees with the point set off the surfaces of a
  tame recipe.
* `Spec.regularPointTest`: the kernel's test of a point agrees with the regularized point set, off
  the surfaces of the recipe.
* `Spec.regularBlock`, `Spec.regularBall`, `Spec.regularCylinder`, `Spec.regularFrustum`,
  `Spec.regularRing`, `Spec.regularLemon`: the regularized point sets of the primitives, as sets
  of Euclidean space.
* `Spec.placedRegular`: a placement carries the regularized point set along, with its volume and
  the area of its boundary.
* `Spec.blockArea`, `Spec.areaNotDegenerate`: the area of a block, and a recipe for which the area
  reported is the area of the boundary.

## The boundary that the kernel builds

* `Spec.boundaryFaces`: the faces of `Brep.make` name the surfaces, with their sides, that make up
  the boundary of the regularized point set.
* `Spec.flatFaces`: for a recipe of planes, the loops of a face bound its part of the boundary.

Both are goals: of what they say, only the case of the unit block is proved
(`Anchor.unitBlock_boundaryFaces` and `Anchor.unitBlock_flatFaces` in `Proofs/Boundary.lean`).

What a loop encloses has no simple meaning on a curved surface, so a face is not given a point set
of its own from its loops. Instead `Face.patch` reads off the regularized point set the part of the
boundary that belongs to a face's surface and side. `Spec.boundaryFaces` says that these parts are
not empty and make up the whole boundary; it says nothing about edges. It speaks of the twelve kinds
of surface for which `Surf.Proper` gives a condition: planes, spheres, cylinders, cones, tori,
quadrics of revolution, cylinders over an ellipse, a parabola or a cubic, cones over an ellipse,
ellipsoids and saddles. It says nothing about the other six: offset ellipsoids, plates, eaves,
beads, turned conics and turned cubics. `Spec.flatFaces` adds the edges where every surface is a
plane: the edges of a face lie on its part, separate it from the rest of the plane, and have it on
their left. The same statement for curved edges is not made.

## Tags

specification, Euclidean space, denotation, regularized set, similarity, CSG
-/

open MeasureTheory Set Topology

namespace LeanKernel

namespace Spec

/-! ### Points -/

/-- Exact points. For two points of the kernel whose numbers are fit, the kernel's exact test that
their difference is zero (`V3.isZero`) holds just when they denote the same point of space.
Equality of the kernel's points is not claimed: two different points of the kernel can denote one
point of space (`toSpace_not_injective`). -/
def exactPoints : Prop :=
  ∀ p q : P3, p.Fit → q.Fit → ((p - q).isZero = true ↔ p.toSpace = q.toSpace)

/-- Dense points. The points of space that the kernel's points with fit numbers denote are dense in
space. It is not claimed that every point of space is denoted: the kernel's numbers are
countable. -/
def densePoints : Prop := Dense (V3.toSpace '' {p : P3 | p.Fit})

/-! ### Point sets -/

/-- One space. The point set of a recipe in Euclidean space is its point set in coordinates,
`Solid.body`, a set in `Fin 3 → ℝ`, read through the coordinates `WithLp.ofLp` of Euclidean
space. -/
def oneSpace : Prop := ∀ s : Solid, s.points = (WithLp.ofLp : Space → R3) ⁻¹' s.body

/-- Booleans. The point set of a union, an intersection or a difference of two recipes is the
union, the intersection or the difference of their point sets. This is the plain reading;
`Spec.regularBooleans` is the statement for regularized point sets. It holds by the definition of
`Solid.points` and says nothing about what the kernel computes; it is stated so that the list is
complete. -/
def booleans : Prop := ∀ a b : Solid, (a ∪ b).points = a.points ∪ b.points ∧
  (a ∩ b).points = a.points ∩ b.points ∧ (a \ b).points = a.points \ b.points

/-- Measurable. The point set of every recipe is a Borel set of space. -/
def measurable : Prop := ∀ s : Solid, MeasurableSet s.points

/-- The kernel's test of a point. Let the recipe `s` and the point `p` of the kernel be fit, and
let `p` lie on none of the surfaces of which `s` takes the outside (`Solid.flipped`; the kernel's
exact side `Surf.side` is zero on the surface). Then the kernel's test `s.holds p` holds just when
the point of space that `p` denotes is in the point set of `s`.

On a surface of which the recipe takes the outside the two can differ: the test keeps the point
and the point set leaves it out (`Solid.exists_holds_notMem_points`). Nothing is claimed about the
regularized point set. -/
def pointTest : Prop := ∀ (s : Solid) (p : P3), s.Fit → p.Fit → (∀ f ∈ s.flipped, f.side p ≠ 0) →
  (s.holds p = true ↔ p.toSpace ∈ s.points)

/-! ### Regularized point sets -/

/-- Proper surfaces are tame. For a proper surface whose numbers are fit, the points strictly
inside it and the points strictly outside it are open sets, and the points on it have volume zero.
The statement covers the kinds of surface that can be proper: planes, spheres, circular cylinders,
cones, tori, quadrics of revolution, elliptic, parabolic and cubic cylinders, oblique cones,
ellipsoids and saddles. -/
def tame : Prop := ∀ f : Surf, f.Fit → f.Proper → f.Tame

/-- Null boundary. The boundary (`frontier`) of the point set of a tame recipe is nowhere dense
and has volume zero. -/
def nullFrontier : Prop := ∀ s : Solid, s.Tame →
  IsNowhereDense (frontier s.points) ∧ MeasureTheory.volume (frontier s.points) = 0

/-- Regularizing keeps the volume. The regularized point set of a tame recipe has the volume of
its point set, so a volume proved for the point set is the volume of the regularized point set. -/
def regularVolume : Prop :=
  ∀ s : Solid, s.Tame → MeasureTheory.volume s.regular = MeasureTheory.volume s.points

/-- Regularized Booleans. For two tame recipes, the regularized point set of their union is the
union of their regularized point sets, and the regularized point set of their intersection or
difference is the closure of the interior of the intersection or difference of their regularized
point sets. So regularizing once, at the end, gives what regularizing after every operation
gives. -/
def regularBooleans : Prop := ∀ a b : Solid, a.Tame → b.Tame →
  (a ∪ b).regular = a.regular ∪ b.regular ∧
  (a ∩ b).regular = closure (interior (a.regular ∩ b.regular)) ∧
  (a \ b).regular = closure (interior (a.regular \ b.regular))

/-! ### Placement -/

/-- Placements are similarities. Let the recipe `s` and the points `o`, `i`, `j` and `k` of the
kernel be fit, and let the kernel place `s` by the frame `i`, `j`, `k` at `o` and give `s'` (it
refuses a frame that is not square). Then the map `x ↦ o + x₀ i + x₁ j + x₂ k` is an affine
bijection of space that multiplies every distance by the length of `i`, which is positive, and the
point set of `s'` is the image of the point set of `s`. -/
def placedSimilar : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' →
  ∃ f : Space ≃ᵃ[ℝ] Space,
    (∀ x, f x = o.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) ∧
    0 < ‖i.toSpace‖ ∧ (∀ x y, dist (f x) (f y) = ‖i.toSpace‖ * dist x y) ∧
    s'.points = f '' s.points

/-! ### Reports -/

/-- The reports depend on the meaning only. Let two recipes each be fit, proper, inside its boxes
and bounded, let the kernel give a report for each that is not marked `approximate`, and let their
regularized point sets be equal. Then the two volumes reported denote the same real number, and so do
the two areas where both reports hold one. Of reports marked `approximate` nothing is claimed.

This follows from `Spec.volume` and `Spec.area` (`sameMeaning_of_volume_of_area`), which are goals, so
it is a goal too, and not a description of the kernel: it is not proved. The two ways to write a rod
that the docstring of `Spec.volume` names contradict it where the kernel does not take a circle for one
curve however a surface gives it. -/
def sameMeaning : Prop := ∀ (s t : Solid) (r r' : Report),
  s.Fit → s.Proper → s.Boxed → Bornology.IsBounded s.points →
  t.Fit → t.Proper → t.Boxed → Bornology.IsBounded t.points →
  s.report = .ok r → t.report = .ok r' → r.exactness ≠ .approximate →
  r'.exactness ≠ .approximate → s.regular = t.regular →
  r.volume.val = r'.volume.val ∧ ∀ a a' : Val, r.area = some a → r'.area = some a' → a.val = a'.val

/-- Not degenerate. There is a recipe that is fit, proper, inside its boxes and bounded, for which
the kernel gives a report marked exact, and whose regularized point set has the volume reported, a
positive real number. So the conditions of `Spec.volume` can be met, the kernel does not always refuse, and the
meaning of a recipe is not always empty. -/
def notDegenerate : Prop := ∃ (s : Solid) (r : Report),
  s.Fit ∧ s.Proper ∧ s.Boxed ∧ Bornology.IsBounded s.points ∧ s.report = .ok r ∧
  r.exactness = .exact ∧ 0 < r.volume.val ∧ MeasureTheory.volume s.regular = ENNReal.ofReal r.volume.val

/-! ### The regularized layer -/

/-- Regular closed. The regularized point set of every recipe is the closure of its own interior:
regularizing it again changes nothing. -/
def regularClosed : Prop := ∀ s : Solid, closure (interior s.regular) = s.regular

/-- The boundary of the regularized point set of every recipe lies on the boundary of its point
set. The two can differ: the face that two blocks share is on the boundary of the intersection of
their point sets, whose regularized point set is empty. -/
def regularFrontier : Prop := ∀ s : Solid, frontier s.regular ⊆ frontier s.points

/-- Compact. The regularized point set of a recipe whose point set is bounded is compact. The
regularized point set of a half-space is not, so the condition is needed. -/
def regularCompact : Prop := ∀ s : Solid, Bornology.IsBounded s.points → IsCompact s.regular

/-- Off the surfaces, the two meanings agree. A point of space on none of the surfaces of a tame
recipe is in the regularized point set just when it is in the point set. -/
def regularAgrees : Prop := ∀ (s : Solid) (x : Space), s.Tame →
  (∀ f ∈ s.surfsOf, f.sideAt (coords x) ≠ 0) → (x ∈ s.regular ↔ x ∈ s.points)

/-- The kernel's test of a point, on the regularized point set. Let the recipe `s` be fit and tame,
and let the point `p` of the kernel be fit and lie on none of the surfaces of `s` (the kernel's
exact side `Surf.side` is not zero). Then the kernel's test `s.holds p` holds just when the point of
space that `p` denotes is in the regularized point set of `s`.

For a point on a surface nothing is claimed: the test keeps a point of the face that two blocks
share when they are intersected, and the regularized point set does not. -/
def regularPointTest : Prop := ∀ (s : Solid) (p : P3), s.Fit → s.Tame → p.Fit →
  (∀ f ∈ s.surfsOf, f.side p ≠ 0) → (s.holds p = true ↔ p.toSpace ∈ s.regular)

/-- The regularized point set of a block that the kernel does not refuse is the points between its
two corners, its faces included. The statement asks nothing of the order of the corners. If a
coordinate of `lo` is above that of `hi` and the kernel does not refuse the block, it says that the
regularized point set is empty, since no point is between the corners. Without the refusal of a side
of no length the statement would be false: a rectangle has an empty interior. -/
def regularBlock : Prop := ∀ lo hi : P3, lo.Fit → hi.Fit → (Solid.block lo hi).no = none →
  (Solid.block lo hi).regular = (WithLp.ofLp : Space → R3) ⁻¹' Icc (pt lo) (pt hi)

/-- The regularized point set of a ball that the kernel does not refuse is the closed ball of
Euclidean space. The statement rests on the refusal of a radius that is not positive: the kernel
keeps the square of the radius, so a radius of `-1` would give the ball of radius `1`. -/
def regularBall : Prop := ∀ (c : P3) (r : Surd), c.Fit → r.Fit → (Solid.ball c r).no = none →
  (Solid.ball c r).regular = Metric.closedBall c.toSpace r.val

/-- The regularized point set of a cylinder that the kernel does not refuse is the points whose
foot on the line from `p` to `q` lies between them and that are at most `r` from that foot. It
rests on the refusal of a radius that is not positive and of two ends that are one point. -/
def regularCylinder : Prop := ∀ (p q : P3) (r : Surd), p.Fit → q.Fit → r.Fit →
  (Solid.cylinder p q r).no = none →
  (Solid.cylinder p q r).regular = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    inner ℝ (x - (p.toSpace + t • (q.toSpace - p.toSpace))) (q.toSpace - p.toSpace) = 0 ∧
    dist x (p.toSpace + t • (q.toSpace - p.toSpace)) ≤ r.val}

/-- The regularized point set of a truncated cone that the kernel does not refuse is the points
whose foot on the line from `p` to `q` lies between them, at a fraction `t` of the way, and that are
at most `r + t (s - r)` from that foot. The kernel refuses a radius below zero, two radii of zero
and two ends that are one point, so no condition on the radii is stated. -/
def regularFrustum : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit →
  (Solid.frustum p q r s).no = none →
  (Solid.frustum p q r s).regular = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    inner ℝ (x - (p.toSpace + t • (q.toSpace - p.toSpace))) (q.toSpace - p.toSpace) = 0 ∧
    dist x (p.toSpace + t • (q.toSpace - p.toSpace)) ≤ r.val + t * (s.val - r.val)}

/-- The regularized point set of a ring that the kernel does not refuse, with a positive radius `R`
of its centre circle, is the points at most `r` from that circle: the circle of radius `R` about
`c`, square to the axis `a`. It rests on the refusal of a tube radius `r` that is not positive and
of an axis of no length. -/
def regularRing : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit → 0 < R.val →
  (Solid.ring c a R r).no = none →
  (Solid.ring c a R r).regular = {x | ∃ u : Space, inner ℝ u a.toSpace = 0 ∧ ‖u‖ = 1 ∧
    dist x (c.toSpace + R.val • u) ≤ r.val}

/-- The regularized point set of a ring with a negative radius `R`, a lemon, that the kernel does
not refuse is the points at most `r` from every point of the centre circle: the points common to
all the balls of radius `r` about it. The kernel refuses a lemon with nothing in it, whose centre
circle is at least as large as its tube. -/
def regularLemon : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit → R.val < 0 →
  (Solid.ring c a R r).no = none →
  (Solid.ring c a R r).regular = {x | ∀ u : Space, inner ℝ u a.toSpace = 0 → ‖u‖ = 1 →
    dist x (c.toSpace + R.val • u) ≤ r.val}

/-- A placement carries the regularized point set along. Let the recipe `s` and the points `o`, `i`,
`j` and `k` be fit, and let the kernel place `s` by the frame `i`, `j`, `k` at `o` and give `s'`.
Then the regularized point set of `s'` and its boundary are the images of those of `s` by the affine
bijection `x ↦ o + x₀ i + x₁ j + x₂ k`, the volume is multiplied by the cube of the length of `i`,
and the area of the boundary, in the two-dimensional Hausdorff measure `μHE[2]`, by its square. The
frame may be left-handed: then the placed solid is a mirror image. -/
def placedRegular : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' →
  ∃ f : Space ≃ᵃ[ℝ] Space,
    (∀ x, f x = o.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) ∧
    s'.regular = f '' s.regular ∧ frontier s'.regular = f '' frontier s.regular ∧
    MeasureTheory.volume s'.regular =
      ENNReal.ofReal (‖i.toSpace‖ ^ 3) * MeasureTheory.volume s.regular ∧
    μHE[2] (frontier s'.regular) = ENNReal.ofReal (‖i.toSpace‖ ^ 2) * μHE[2] (frontier s.regular)

/-- The area of a block. The boundary of the regularized point set of a block with `lo` below `hi`,
which the kernel does not refuse, has twice the sum of the products of its sides for its measure in
the two-dimensional Hausdorff measure `μHE[2]`. This says what the area is, and nothing about what
the kernel reports. -/
def blockArea : Prop := ∀ lo hi : P3, lo.Fit → hi.Fit → (Solid.block lo hi).no = none →
  lo.x.val ≤ hi.x.val → lo.y.val ≤ hi.y.val → lo.z.val ≤ hi.z.val →
  μHE[2] (frontier (Solid.block lo hi).regular) = ENNReal.ofReal
    (2 * ((hi.x.val - lo.x.val) * (hi.y.val - lo.y.val) +
      (hi.y.val - lo.y.val) * (hi.z.val - lo.z.val) +
      (hi.z.val - lo.z.val) * (hi.x.val - lo.x.val)))

/-- The area is not degenerate. There is a recipe that is fit, proper, inside its boxes and bounded,
for which the kernel reports an area, a positive real number that is the measure of the boundary
of its regularized point set in `μHE[2]`. So the conditions of `Spec.area` can be met and its
conclusion is true of a recipe, with that scale of the measure. -/
def areaNotDegenerate : Prop := ∃ (s : Solid) (r : Report) (a : Val),
  s.Fit ∧ s.Proper ∧ s.Boxed ∧ Bornology.IsBounded s.points ∧ s.report = .ok r ∧
  r.area = some a ∧ 0 < a.val ∧ μHE[2] (frontier s.regular) = ENNReal.ofReal a.val

end Spec

/-! ### The boundary that the kernel builds -/

/-- The points of a face's surface near which the solid `A` is one side of that surface: the inside
of it, with the surface, where the face points out of the surface (`Face.out`), and otherwise the
outside of it, with the surface. -/
def Face.clear (F : Face) (A : Set Space) : Set Space :=
  {x | F.surf.sideAt (coords x) = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ A ↔
    if F.out then F.surf.sideAt (coords y) ≤ 0 else 0 ≤ F.surf.sideAt (coords y)}

/-- The part of the boundary of the solid `A` that belongs to a face's surface, on the side to which
the face points: the closure of the points of the surface near which `A` is that side of it. It is
read off the solid `A`; of the face it takes the surface and the side, and not the loops. -/
def Face.patch (F : Face) (A : Set Space) : Set Space := closure (F.clear A)

/-- The two ends of a straight edge, as points of space. -/
noncomputable def Edge.straight? (e : Edge) : Option (Space × Space) :=
  match e.curve, e.ends with
  | .line p v, some (.t a, .t b) =>
    some (p.toSpace + a.val • v.toSpace, p.toSpace + b.val • v.toSpace)
  | _, _ => none

/-- The faces `faces` make up the boundary of the solid `A`, by surface and side:

* every face stands for a part of the boundary: some point of its surface has the solid, nearby, on
  the side that the face says and on no other;
* the parts of the boundary that belong to the faces (`Face.patch`) make up the whole boundary.

Nothing is said about the loops and edges of a face. -/
def Face.MakeUpFrontier (faces : List Face) (A : Set Space) : Prop :=
  (∀ F ∈ faces, (F.clear A).Nonempty) ∧ frontier A = ⋃ F ∈ faces, F.patch A

/-- The loops of the face `F` bound its part of the boundary of the solid `A`, which is `F.patch A`.
The face lies in a plane `n · x = d`, and each edge of its loops, run forward or backward as the
loop says (`Coedge.fwd`), is a segment such that

* the segment lies on the part;
* at all but finitely many of its points, the points a little to its left are on the part, where the
  left is taken in the plane, seen from outside the solid.

Last, every point of the part that is a limit of points of the plane off the part lies on an edge of
`F`. So each of the pieces into which the edges of `F` cut the plane is wholly in the part or, but
for its edges, wholly off it, and a piece to the left of an edge is in the part. The part can be on
the right of an edge too: where four faces meet in an edge, two of them can lie in one plane and
face the same way. Nothing is said about the order of the edges in a loop. -/
def Face.LoopsBound (F : Face) (A : Set Space) : Prop :=
  ∃ (n : P3) (d : Surd), F.surf = .plane n d ∧
    (∀ c ∈ F.loops.flatten, ∃ (P Q : Space), c.edge.straight? = some (P, Q) ∧ P ≠ Q ∧
      segment ℝ P Q ⊆ F.patch A ∧
      ∀ l : Space, (∀ x, inner ℝ l x = (if F.out = c.fwd then 1 else -1) *
          Matrix.det ![WithLp.ofLp n.toSpace, WithLp.ofLp (Q - P), WithLp.ofLp x]) →
        {m ∈ openSegment ℝ P Q | ¬ ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • l ∈ F.patch A}.Finite) ∧
    ∀ x ∈ F.patch A, x ∈ closure ({y | F.surf.sideAt (coords y) = 0} \ F.patch A) →
      ∃ c ∈ F.loops.flatten, ∃ P Q, c.edge.straight? = some (P, Q) ∧ x ∈ segment ℝ P Q

namespace Spec

/-- A goal, proved for the unit block only (`Anchor.unitBlock_boundaryFaces`): the faces are the
boundary, by surface and side. Let the recipe `s` be fit, proper, inside its boxes and bounded, let
the kernel build the boundary `b` of `s` and not mark it `approximate`, and let `faces` be the faces
of `b`. The statement is that `faces` make up the boundary of the regularized point set of `s`
(`Face.MakeUpFrontier`): no face is missing, none is there without a cause and none points the wrong
way.

The statement says nothing about the loops and edges of a face, and nothing where the kernel
refuses. It says nothing where the boundary is marked `approximate`, which is so where floating
point decided a part of it or where a note in the recipe has that mark (`Brep.exactness`). It says
nothing about a recipe with an offset ellipsoid, a plate, an eave, a bead, a turned conic or a
turned cubic: no surface of these kinds is proper. -/
def boundaryFaces : Prop := ∀ (s : Solid) (b : Brep) (faces : List Face), s.Fit → s.Proper →
  s.Boxed → Bornology.IsBounded s.points → Brep.make s = .ok b → b.exactness ≠ .approximate →
  b.faces = .ok faces → Face.MakeUpFrontier faces s.regular

/-- A goal, proved for the unit block only (`Anchor.unitBlock_flatFaces`): the loops of a flat face
bound its part of the boundary. Let the recipe `s` meet the conditions of `Spec.boundaryFaces`, and
let each of its surfaces be a plane. The statement is that the loops of each face of the boundary
that the kernel builds bound the part of the boundary of the regularized point set that belongs to
the face (`Face.LoopsBound`). -/
def flatFaces : Prop := ∀ (s : Solid) (b : Brep) (faces : List Face), s.Fit → s.Proper →
  s.Boxed → Bornology.IsBounded s.points → (∀ f ∈ s.surfsOf, ∃ n d, f = .plane n d) →
  Brep.make s = .ok b → b.exactness ≠ .approximate → b.faces = .ok faces →
  ∀ F ∈ faces, F.LoopsBound s.regular

end LeanKernel.Spec
