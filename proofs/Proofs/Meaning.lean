import Proofs.Specs

/-!
# What a recipe means

In this file we state what it means that the kernel computes with solids of Euclidean space. No
single statement says so. A recipe has a meaning, a set of points of Mathlib's
`EuclideanSpace ℝ (Fin 3)` (`Proofs/Space.lean`), and the statements below say that the kernel's
points, operations and reports are those of that meaning.

Each statement is a `Prop`, as in `Proofs/Specs.lean`. One is proved by a theorem of that type,
named after it with `_holds`; a statement with no such theorem is a goal. The proofs are in
`Proofs/Points.lean`, `Proofs/Regular.lean`, `Proofs/Tame.lean` and `Proofs/Anchors.lean`.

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

## Tags

specification, Euclidean space, denotation, regularized set, similarity, CSG
-/

open MeasureTheory Set

namespace LeanKernel.Spec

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

end LeanKernel.Spec
