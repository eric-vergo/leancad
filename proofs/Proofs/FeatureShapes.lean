import LeanKernel.Feature
import Proofs.ShapeExamples

/-!
# The shape of a part that is written in features

A part that is written with the word `feature` has the recipe of its step but for the notes, which say no more than names. In
this file we prove that a fact about the step is one about the feature, and apply the theorems on shapes to parts that are
written so.

The tests that read a recipe (`Solid.isTorus`, `Solid.isConvex`, `Solid.isHollowBall`) read it without its notes, so they serve
a feature as it is. A theorem about the text of a step, such as `Solid.torus_of_two_arcs`, is carried over by
`LeanKernel.feature_carries_regular`.

## Main statements

* `LeanKernel.feature_carries`: what holds for the step of a feature, and does not depend on notes, holds for the feature.
* `LeanKernel.feature_carries_regular`: the same for what is said of the points of the closed solid of a part that the kernel accepts.
* `Examples.Features.oring_torus`, `Examples.Features.drawn_torus`, `Examples.Features.crate_ball`,
  `Examples.Features.float_spheres`, `Examples.Features.casket_spheres`: a torus of one arc and of two, a convex part and two hollow
  ones, each written in features.

## Tags

feature, name, homeomorphism, torus, ball, void
-/

open LeanKernel Solid Metric

namespace LeanKernel

/-- What holds for the solid of a step, and holds for every solid of the same recipe but for its notes, holds for the feature
that has this step. The step must hold no refusal. -/
theorem feature_carries {P : Solid → Prop} (hP : ∀ s t : Solid, s.bare = t.bare → P s → P t) {x : Res Solid} (f : String)
    (h : ∃ s, x = .ok s ∧ s.refusal? = none ∧ P s) : ∃ t, feature x f = .ok t ∧ P t := by
  obtain ⟨s, e, r, p⟩ := h
  obtain ⟨t, e', b⟩ := feature_ok e r f
  exact ⟨t, e', hP s t b.symm p⟩

/-- Where the kernel accepts a step, it accepts the feature, and what holds for the closed solid of the step holds for that of the
feature. That the step gives a solid without a refusal is decided by computing it. -/
theorem feature_carries_regular {P : Set Space → Prop} {x : Res Solid} (f : String)
    (r : x.toOption.any (·.refusal?.isNone) = true) (h : ∃ s, x = .ok s ∧ s.no = none ∧ P s.regular) :
    ∃ t, feature x f = .ok t ∧ t.no = none ∧ P t.regular := by
  refine feature_carries (P := fun s => s.no = none ∧ P s.regular) (fun s t e p => ?_) f ?_
  · rwa [← t.regular_bare, ← t.no_bare, ← e, s.regular_bare, s.no_bare]
  · obtain ⟨s, rfl, n, p⟩ := h
    exact ⟨s, rfl, Option.isNone_iff_eq_none.1 r, n, p⟩

end LeanKernel

namespace Examples.Features

/-- An O-ring: the circle about `(3, 0)` through `(4, 0)`, revolved about the z axis. -/
def oring : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

/-- The O-ring is a solid torus, and its surface is a torus. -/
theorem oring_torus : ∃ s, oring = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

/-- The circle of the O-ring, drawn as two half circles. -/
def drawn : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (2, 0), .arc (3, 0) true (4, 0)]

/-- Drawn so, it is a solid torus, and its surface is a torus. -/
theorem drawn_torus : ∃ s, drawn = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  feature_carries_regular
    (P := fun A => Nonempty (A ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧ Nonempty (frontier A ≃ₜ Circle × Circle)) "drawn"
    (by decide +kernel) (torus_of_two_arcs (by decide +kernel))

/-- A crate: a block 4 by 2 by 1. -/
def crate : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

/-- The crate is a ball, and its surface a sphere, up to homeomorphism. -/
theorem crate_ball : ∃ s, crate = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

/-- The outside of a float: a ball of radius 5. -/
def shell : Res Solid := feature do return ball (vec 1 2 3) 5

/-- A float: the ball with a void of radius 4 in the middle, a second feature on the first. -/
def float : Res Solid := feature do return (← shell) \ ball (vec 1 2 3) 4

/-- The surface of the float is two spheres that do not touch: it is not connected. -/
theorem float_spheres : ∃ s, float = .ok s ∧ s.no = none ∧ Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  spheres_of_isHollowBall (by decide +kernel)

/-- A box with a closed cavity: a block 4 by 4 by 3, with walls 1 thick. -/
def casket : Res Solid := feature do return block (vec 0 0 0) (vec 4 4 3) \ block (vec 1 1 1) (vec 3 3 2)

/-- The surface of the box with a cavity is two spheres that do not touch, up to homeomorphism. -/
theorem casket_spheres : ∃ s, casket = .ok s ∧ s.no = none ∧ Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  feature_carries_regular
    (P := fun A => Nonempty (frontier A ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧ ¬ IsPreconnected (frontier A)) "casket"
    (by decide +kernel) (spheres_of_isInnerBlock (by decide +kernel))

end Examples.Features
