import Proofs.ArcSpecs
import Proofs.Shapes.Torus

/-!
# The shape of a revolved circle: the statements

In this file we state which shape the kernel's solid has where a whole circle is revolved: its
regularized point set (`Solid.regular`, the closed solid of the recipe) is homeomorphic to a closed
disc times a circle, and its boundary to a circle times a circle, just when the radius of the circle
is less than the distance of its centre from the axis. The spaces are Mathlib's: `Space` is
`EuclideanSpace ℝ (Fin 3)`, `frontier` is the topological boundary, a set has the subspace topology,
and `≃ₜ` is a homeomorphism.

An outline is drawn in points `(ρ, z)`, a distance from the z axis and a height, and the kernel
turns it about the z axis. `Spec.revolvedCirclePlaced` carries the statement to any place and any
axis for which the kernel accepts a frame: the frame `i`, `j`, `k` at `o` takes the z axis to the
line through `o` along `k`.

The kernel accepts a circle that touches the axis, and the statements say what is not true of it.
It refuses a circle that crosses the axis, so nothing is stated of one.

As in `Proofs/Specs.lean`, each statement is a `Prop`, proved by the theorem of the same name with
`_holds`.

## Main definitions

* `LeanKernel.Spec.radius`: the distance of two points of the kernel's plane.
* `LeanKernel.Spec.revolvedCircle`: a whole circle, drawn as one arc back to its start.
* `LeanKernel.Spec.revolvedCircleArcs`: a circle drawn as any outline of segments and arcs.
* `LeanKernel.Spec.placedShape`: a placement keeps the shape of any solid.
* `LeanKernel.Spec.revolvedCirclePlaced`: a whole circle, revolved and then placed by a frame.
* `LeanKernel.Spec.ringShape`: the kernel's ring, about any axis.

## Tags

specification, solid of revolution, torus, solid torus, homeomorphism, placement
-/

open Metric Shapes

namespace LeanKernel.Spec

/-- The Euclidean distance of two points of the kernel's plane: the radius of the circle about `c`
through `a`. -/
noncomputable def radius (c a : Solid.P2) : ℝ :=
  √(((pt2 a).1 - (pt2 c).1) ^ 2 + ((pt2 a).2 - (pt2 c).2) ^ 2)

/-- **A circle, revolved.** Let the kernel accept the whole circle about `c` that is drawn from `a`
back to `a`, and give the solid `s`. Then the circle has a positive radius, not above the distance
of `c` from the axis; `s` is the closed disc, revolved; and `s` is a solid torus, and its boundary a
closed torus, just when the radius is less than that distance. -/
def revolvedCircle : Prop := ∀ (a c : Solid.P2) (ccw : Bool) (s : Solid),
  a.1.Fit → a.2.Fit → c.1.Fit → c.2.Fit → Solid.revolvePath a [.arc c ccw a] = .ok s →
  0 < radius c a ∧ radius c a ≤ c.1.val ∧
  s.regular = revolved (disc (pt2 c) (radius c a)) ∧
  (Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ radius c a < c.1.val) ∧
  (Nonempty (frontier s.regular ≃ₜ Circle × Circle) ↔ radius c a < c.1.val)

/-- The same for any outline of segments and circular arcs whose points are those of a circle, such
as a circle drawn as two arcs. The outline is joined to its start by a straight leg, which is one
point where the last leg stops at the start. -/
def revolvedCircleArcs : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid)
  (c : ℝ × ℝ) (r : ℝ), start.1.Fit → start.2.Fit → (∀ l ∈ legs, legFit l) →
  (∀ l ∈ legs, IsArc l) → 0 < r → ⋃ P ∈ pieces start (legs ++ [.to start]), P = rim c r →
  Solid.revolvePath start legs = .ok s →
  r ≤ c.1 ∧ s.regular = revolved (disc c r) ∧
  (Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ r < c.1) ∧
  (Nonempty (frontier s.regular ≃ₜ Circle × Circle) ↔ r < c.1)

/-- A placement keeps the shape: the placed solid is homeomorphic to the solid, and its boundary to
the boundary of the solid. -/
def placedShape : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' →
  Nonempty (s.regular ≃ₜ s'.regular) ∧ Nonempty (frontier s.regular ≃ₜ frontier s'.regular)

/-- **A circle, revolved about another axis.** Let the kernel accept a whole circle as in
`revolvedCircle`, and place the solid by the frame `i`, `j`, `k` at `o` to give `s'`. Then `s'` is
the image of the closed disc, revolved, by the map `x ↦ o + x₀ i + x₁ j + x₂ k`, which takes the z
axis to the line through `o` along `k`; and `s'` is a solid torus, and its boundary a closed torus,
just when the radius is less than the distance of `c` from the axis. The kernel accepts only a frame
of three axes at right angles and of one length. Such a frame may scale or mirror the solid. The
radius and the distance are those of the drawn circle, not of the placed solid. -/
def revolvedCirclePlaced : Prop := ∀ (a c : Solid.P2) (ccw : Bool) (s s' : Solid) (o i j k : P3),
  a.1.Fit → a.2.Fit → c.1.Fit → c.2.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  Solid.revolvePath a [.arc c ccw a] = .ok s → s.placed o i j k = .ok s' →
  s'.regular = (fun x : Space => o.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) ''
    revolved (disc (pt2 c) (radius c a)) ∧
  (Nonempty (s'.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ radius c a < c.1.val) ∧
  (Nonempty (frontier s'.regular ≃ₜ Circle × Circle) ↔ radius c a < c.1.val)

/-- **The kernel's ring.** The ring about `c` with the axis `a`, whose centre circle has the radius
`R > 0` and whose tube has the radius `r > 0`, is a solid torus, and its boundary a closed torus,
just when `r < R`. -/
def ringShape : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit →
  a.toSpace ≠ 0 → 0 < R.val → 0 < r.val →
  (Nonempty ((Solid.ring c a R r).regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ r.val < R.val) ∧
  (Nonempty (frontier (Solid.ring c a R r).regular ≃ₜ Circle × Circle) ↔ r.val < R.val)

end LeanKernel.Spec
