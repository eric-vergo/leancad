import Proofs.Bounds

/-!
# Solids as sets of Euclidean space

In this file we give a recipe its meaning as a set of points of Euclidean space, which is Mathlib's
`EuclideanSpace ℝ (Fin 3)`. Statements about space are made there, so that distances, balls and
areas are the Euclidean ones.

A recipe has two meanings. Its *point set* (`Solid.points`) reads a surface as the points inside
it or on it, and union, intersection and difference as those of sets. Its *regularized point set*
(`Solid.regular`) is the closure of the interior of the point set: the point set without the
faces, edges and points that have no volume beside them, and with its boundary. The volume and the
area of a report marked exact are meant to be those of the regularized point set: `Spec.volume` and
`Spec.area` in `Proofs/Specs.lean` state this, and they are goals. How the boundary which the
kernel builds is meant to be that of the regularized point set is stated by `Spec.boundaryFaces`
and `Spec.flatFaces` in `Proofs/Meaning.lean`, which are goals too. The point set is what the proofs
compute with.

`Solid.body` is the point set in coordinates, a set in `Fin 3 → ℝ`, where the distance of
Mathlib is the largest difference of two coordinates and not the Euclidean distance. A statement
about distance, a ball, the area of a boundary or a rigid motion is made about `Solid.points` or
`Solid.regular`. `Solid.body` serves the computations with coordinates, and with volume, which
the two spaces share.

A recipe can hold a surface that is not what its kind says, such as a plane whose normal is zero:
every point of space is on it, or inside it, or outside it. Such a surface bounds no solid, and the
statements are not made for it: the statements about what the kernel reports ask for a condition
on the surfaces of a recipe, and the statements about regularized point sets for another.

* `Surf.Proper` is a condition on the numbers that define a surface. It is stated for planes,
  spheres, circular cylinders, cones, tori, quadrics of revolution, elliptic, parabolic and cubic
  cylinders, oblique cones, ellipsoids and saddles. No surface of another kind is proper, so a
  statement that asks for it says nothing about a recipe with such a surface.
* `Surf.Tame` is the condition on point sets that the topology of regularized sets needs: the two
  strict sides of the surface are open, and the surface itself has volume zero.

## Main definitions

* `LeanKernel.Space`: Euclidean space.
* `LeanKernel.V3.toSpace`: the point of space that a point of the kernel denotes.
* `LeanKernel.Surf.points`: the points inside a surface or on it.
* `LeanKernel.Solid.points`: the point set of a recipe.
* `LeanKernel.Solid.regular`: the regularized point set of a recipe.
* `LeanKernel.Solid.flipped`: the surfaces of which a recipe takes the outside.
* `LeanKernel.Surf.Proper`, `LeanKernel.Solid.Proper`: the numbers that define a surface give a
  surface of its kind; a recipe whose surfaces are all proper.
* `LeanKernel.Surf.Tame`, `LeanKernel.Solid.Tame`: a surface with an open inside, an open
  outside and no volume of its own; a recipe whose surfaces are all tame.

## Main statements

* `LeanKernel.Solid.points_eq_preimage_body`: the point set is the point set in coordinates.
* `LeanKernel.Solid.measurableSet_points`: the point set is a Borel set.
* `LeanKernel.Solid.volume_points`: the point set and the point set in coordinates have the same
  volume.

## Tags

Euclidean space, point set, regularized set, regular closed set, CSG, recipe
-/

open MeasureTheory

namespace LeanKernel

/-- Euclidean space of three dimensions, in which a recipe has its meaning. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The three coordinates of a point of space. -/
def coords (p : Space) : V3 ℝ := ⟨p 0, p 1, p 2⟩

/-- The point of space that a point of the kernel denotes: each coordinate is the real number that
the kernel's number denotes (`Surd.val`). -/
noncomputable def V3.toSpace (p : P3) : Space := WithLp.toLp 2 ![p.x.val, p.y.val, p.z.val]

/-- The points inside a surface, its boundary included. The side is the one that the kernel is
proved to compute (`side_spec`). -/
def Surf.points (s : Surf) : Set Space := {p | s.sideAt (coords p) ≤ 0}

/-- The point set of a recipe. A surface gives the points inside it or on it, or, where it is
marked `true`, the points strictly outside it. Union, intersection and difference are those of
sets. A refused part has no points. A note changes no point. -/
def Solid.points : Solid → Set Space
  | .prim sides _ => {p | ∀ s ∈ sides, if s.2 then p ∉ s.1.points else p ∈ s.1.points}
  | .union a b => a.points ∪ b.points
  | .inter a b => a.points ∩ b.points
  | .diff a b => a.points \ b.points
  | .refused _ => ∅
  | .note _ s => s.points

/-- The regularized point set of a recipe: the closure of the interior of its point set. It is a
closed set, and it leaves out every part of the point set that has no volume beside it, such as the
face that two blocks share when they are intersected. -/
def Solid.regular (s : Solid) : Set Space := closure (interior s.points)

/-- The surfaces of a recipe that are marked `true`: those of which the recipe takes the
outside. -/
def Solid.flipped : Solid → List Surf
  | .prim sides _ => (sides.filter (·.2)).map (·.1)
  | .union a b | .inter a b | .diff a b => a.flipped ++ b.flipped
  | .refused _ => []
  | .note _ s => s.flipped

/-- A surface is proper when the numbers that define it give a surface of its kind:

* a plane has a nonzero normal;
* a sphere has a positive squared radius;
* a circular cylinder has a nonzero axis and a positive squared radius;
* a cone has a nonzero axis and a positive squared slope;
* a torus has a nonzero axis and a positive tube radius, and its centre circle has either a
  positive radius or a negative one that the tube radius exceeds (a lemon);
* a quadric of revolution has a nonzero axis, and its squared radius `p + q h + s h²` is positive
  at some height `h`;
* an elliptic cylinder (`tube`), a parabolic cylinder (`trough`) and a cubic cylinder (`wall`)
  have two vectors that are linearly independent;
* an oblique cone (`horn`) and a saddle have three vectors that are linearly independent;
* an ellipsoid (`egg`) has three vectors that are not zero and are mutually perpendicular, its
  semi-axes. The kernel's own test (`Surf.proper`) asks that they are linearly independent and
  mutually perpendicular, and the kernel measures an ellipsoid as one with perpendicular semi-axes.

The condition is stated for these twelve kinds only: no surface of another kind is proper. The
side of a point from an offset ellipsoid (`husk`), a plate, an eave or a bead is read from the
roots of a cubic, and that from a turned conic (`spun`) or a turned cubic (`lathe`) from a curve
beside the axis; the conditions under which the zero set of one of these is a surface of its kind
are not stated here. The kernel's own test (`Surf.proper`) passes surfaces of these six kinds, one
of them a `husk` that is not tame: see `Proofs/Kinds.lean`.

A number is read as the real number it denotes (`Surd.val`), which is the number meant when the
number is fit (`Surd.Fit`). -/
def Surf.Proper : Surf → Prop
  | .plane n _ => n.toSpace ≠ 0
  | .sphere _ r2 => 0 < r2.val
  | .cyl _ a r2 => a.toSpace ≠ 0 ∧ 0 < r2.val
  | .cone _ a k2 => a.toSpace ≠ 0 ∧ 0 < k2.val
  | .torus _ a R r => a.toSpace ≠ 0 ∧ 0 < r.val ∧ (0 < R.val ∨ R.val < 0 ∧ -R.val < r.val)
  | .quad _ a p q s => a.toSpace ≠ 0 ∧ ∃ h : ℝ, 0 < p.val + q.val * h + s.val * h ^ 2
  | .tube _ u w | .trough _ u w | .wall _ u w _ => LinearIndependent ℝ ![u.toSpace, w.toSpace]
  | .horn _ u w m | .saddle _ u w m => LinearIndependent ℝ ![u.toSpace, w.toSpace, m.toSpace]
  | .egg _ u v w => u.toSpace ≠ 0 ∧ v.toSpace ≠ 0 ∧ w.toSpace ≠ 0 ∧
    inner ℝ u.toSpace v.toSpace = 0 ∧ inner ℝ u.toSpace w.toSpace = 0 ∧
    inner ℝ v.toSpace w.toSpace = 0
  | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. => False

/-- A recipe is proper when each of its surfaces is proper. A refused part has no surface, so it
is proper. -/
def Solid.Proper (s : Solid) : Prop := ∀ f ∈ s.surfsOf, f.Proper

/-- A surface is tame when the points strictly inside it and the points strictly outside it are
open sets, and the points on it have volume zero. A plane whose normal is zero and whose offset is
zero is not tame: every point of space is on it. -/
structure Surf.Tame (f : Surf) : Prop where
  /-- The points strictly inside the surface are an open set. -/
  isOpen_inside : IsOpen {x : Space | f.sideAt (coords x) < 0}
  /-- The points strictly outside the surface are an open set. -/
  isOpen_outside : IsOpen {x : Space | 0 < f.sideAt (coords x)}
  /-- The points on the surface have volume zero. -/
  volume_on : volume {x : Space | f.sideAt (coords x) = 0} = 0

/-- A recipe is tame when each of its surfaces is tame. A refused part has no surface, so it is
tame. -/
def Solid.Tame (s : Solid) : Prop := ∀ f ∈ s.surfsOf, f.Tame

/-! ### The point set in coordinates -/

/-- The coordinates of the point of space that a point of the kernel denotes are the real numbers
that its numbers denote. -/
theorem coords_toSpace (p : P3) : coords p.toSpace = p.real := rfl

/-- Two points of the kernel denote the same point of space just when their numbers denote the
same real numbers. -/
theorem V3.toSpace_eq_iff (p q : P3) :
    p.toSpace = q.toSpace ↔ p.x.val = q.x.val ∧ p.y.val = q.y.val ∧ p.z.val = q.z.val := by
  constructor
  · intro h
    exact ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩
  · rintro ⟨hx, hy, hz⟩
    simp only [V3.toSpace, hx, hy, hz]

/-- The point set of a recipe is its point set in coordinates, read through the coordinates of
Euclidean space. -/
theorem Solid.points_eq_preimage_body (s : Solid) :
    s.points = (WithLp.ofLp : Space → R3) ⁻¹' s.body := by
  induction s with
  | prim sides box => rfl
  | union a b iha ihb => simp only [Solid.points, Solid.body, iha, ihb, Set.preimage_union]
  | inter a b iha ihb => simp only [Solid.points, Solid.body, iha, ihb, Set.preimage_inter]
  | diff a b iha ihb => simp only [Solid.points, Solid.body, iha, ihb, Set.preimage_sdiff]
  | refused why => rfl
  | note n s ih => exact ih

/-- The point set of a recipe is a Borel set. -/
theorem Solid.measurableSet_points (s : Solid) : MeasurableSet s.points := by
  rw [Solid.points_eq_preimage_body]
  exact (Solid.body_measurable s).preimage (WithLp.measurable_ofLp 2 _)

/-- The point set of a recipe and its point set in coordinates have the same volume. -/
theorem Solid.volume_points (s : Solid) : volume s.points = volume s.body := by
  rw [Solid.points_eq_preimage_body]
  exact (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (Solid.body_measurable s).nullMeasurableSet

/-- The regularized point set of a recipe is a closed set. -/
theorem Solid.isClosed_regular (s : Solid) : IsClosed s.regular := isClosed_closure

end LeanKernel
