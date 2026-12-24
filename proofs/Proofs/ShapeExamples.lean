import Proofs.ConvexTest
import Proofs.TorusExamples
import Proofs.TurnedOutline

/-!
# Parts that are balls, hollow balls and rings

Parts as they are written in a file, one definition each, with a theorem on the shape of each: a
crate, a pin, a hopper with a pointed end, a lens, a wedge, a corner piece, a hollow ball, a box
with a closed cavity, and a washer. `Proofs/TorusExamples.lean` has the rings that are made of a
circle.

A theorem about a part says that the kernel accepts the part (`part = .ok s`, and `s.no = none`:
there is no reason against the recipe) and what its solid then is. *Ball*, *sphere*, *solid torus*
and *torus* mean homeomorphic to these, and say nothing of size or roundness.

## Main statements

* `Examples.Shapes.crate_ball`, `Examples.Shapes.pin_ball`, `Examples.Shapes.point_ball`,
  `Examples.Shapes.lens_ball`, `Examples.Shapes.wedge_ball`, `Examples.Shapes.corner_ball`: these
  convex parts are balls, and their boundaries spheres.
* `Examples.Shapes.float_spheres`: the boundary of a hollow ball is two spheres that do not touch.
* `Examples.Shapes.casket_spheres`: so is that of a box with a closed cavity.
* `Examples.Shapes.washer_torus`: a washer is a solid torus, and its boundary a torus.
* `Examples.Shapes.oring_not_crate`: the O-ring is not homeomorphic to the crate, and neither are
  their boundaries.

## Tags

example, convex body, void, washer, sphere, torus
-/

open LeanKernel Solid Metric Set

namespace Examples.Shapes

/-- A crate: a block 4 by 2 by 1. -/
def crate : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))

/-- The crate is a ball, and its surface a sphere, up to homeomorphism. -/
theorem crate_ball : ∃ s, crate = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A pin: a cylinder of radius 1 and length 3, along a slanting axis. -/
def pin : Res Solid := .ok (cylinder (vec 0 0 0) (vec 1 2 2) 1)

/-- The pin is a ball, and its surface a sphere, up to homeomorphism. -/
theorem pin_ball : ∃ s, pin = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A cone 3 high on a disc of radius 1. -/
def point : Res Solid := .ok (frustum (vec 0 0 0) (vec 0 0 3) 1 0)

/-- The cone is a ball, and its surface a sphere, up to homeomorphism. -/
theorem point_ball : ∃ s, point = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A lens: what two balls of radius 5, whose centres are 8 apart, have in common. -/
def lens : Res Solid := .ok (ball (vec 0 0 0) 5 ∩ ball (vec 0 0 8) 5)

/-- The lens is a ball, and its surface a sphere, up to homeomorphism. -/
theorem lens_ball : ∃ s, lens = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A wedge: a right-angled triangle with two sides of length 2, extruded to the height 1. -/
def wedge : Res Solid := .ok (extrude [(0, 0), (2, 0), (0, 2)] 0 1)

/-- The wedge is a ball, and its surface a sphere, up to homeomorphism. -/
theorem wedge_ball : ∃ s, wedge = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A corner piece: the tetrahedron with the origin and the three unit points as its corners. -/
def corner : Res Solid := .ok (hull [vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1])

/-- The corner piece is a ball, and its surface a sphere, up to homeomorphism. -/
theorem corner_ball : ∃ s, corner = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- A float: a ball of radius 5 with a void of radius 4 in the middle. -/
def float : Res Solid := .ok (ball (vec 1 2 3) 5 \ ball (vec 1 2 3) 4)

/-- The surface of the float is two spheres that do not touch: it is not connected. -/
theorem float_spheres : ∃ s, float = .ok s ∧ s.no = none ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  spheres_of_isHollowBall (by decide +kernel)

/-- A box with a closed cavity: a block 4 by 4 by 3, with walls 1 thick. -/
def casket : Res Solid := .ok (block (vec 0 0 0) (vec 4 4 3) \ block (vec 1 1 1) (vec 3 3 2))

/-- The surface of the box with a cavity is two spheres that do not touch, up to homeomorphism. -/
theorem casket_spheres : ∃ s, casket = .ok s ∧ s.no = none ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  spheres_of_isInnerBlock (by decide +kernel)

/-- A washer: the rectangle from 3 to 5 out from the axis and from 0 to 1 up, revolved. -/
def washer : Res Solid := .ok (revolve [(3, 0), (5, 0), (5, 1), (3, 1)])

/-- The washer is a solid torus, and its surface is a torus. -/
theorem washer_torus : ∃ s, washer = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_convex_outline (by decide +kernel)

/-- The kernel accepts the O-ring and the crate; there is no homeomorphism between the two solids,
and none between their surfaces. -/
theorem oring_not_crate : ∃ s t, Torus.oring = .ok s ∧ crate = .ok t ∧ s.no = none ∧ t.no = none ∧
    IsEmpty (s.regular ≃ₜ t.regular) ∧ IsEmpty (frontier s.regular ≃ₜ frontier t.regular) :=
  no_homeomorph_of_isTorus (by decide +kernel) (by decide +kernel)

/-- The tests fail for parts of another shape: an O-ring and a hollow ball are not found convex, a
ball that reaches out of the other leaves no hollow ball, and a rectangle with a side on the axis
gives no ring. A failed test proves nothing: the last two parts are convex, but a needle that lies
aslant has none of the points tried inside, and a block of two halves is written as a union. -/
example : Torus.oring.toOption.any isConvex = false ∧ float.toOption.any isConvex = false ∧
    (ball (vec 0 0 0) 4 \ ball (vec 0 0 0) 5).isHollowBall = false ∧
    convexMissesAxis [(0, 0), (5, 0), (5, 1), (0, 1)] = false ∧
    (hull [vec 0 0 0, vec 10 10 10, vec 10 9 10, vec 10 10 9]).isConvex = false ∧
    (block (vec 0 0 0) (vec 1 1 1) ∪ block (vec 1 0 0) (vec 2 1 1)).isConvex = false := by
  decide +kernel

end Examples.Shapes
