import Proofs.TorusTest

/-!
# Parts that are tori

Parts as they are written in a file, one definition each, with a theorem on the shape of each: a
circle revolved about a line outside it, the same about another axis, a circle drawn as two arcs,
and the kernel's ring. The last part is a circle that touches its axis: the kernel makes a solid of
it, which is no torus.

A theorem about a part says that the kernel accepts the part (`part = .ok s`, and `s.no = none`:
there is no reason against the recipe) and what its solid then is. So a part that is refused makes
no theorem true.

*Solid torus* means here homeomorphic to a closed disc times a circle, and *torus* homeomorphic to
a circle times a circle. Neither says how the solid lies in space or that it is round. That a part
that passes the test is the round solid torus is `Solid.solidTorus_of_isTorus`.

## Main statements

* `Examples.Torus.oring_torus`: the circle of radius 1 about a point at the distance 3 from the
  axis, revolved, is a solid torus, and its boundary a closed torus.
* `Examples.Torus.tilted_torus`, `Examples.Torus.drawn_torus`, `Examples.Torus.hoop_torus`: the same
  of the other parts.
* `Examples.Torus.horn_not_torus`: the kernel accepts the last part; its solid is no solid torus,
  and its boundary no torus.

## Tags

example, torus, solid of revolution, horn torus
-/

open LeanKernel Solid Metric

namespace Examples.Torus

/-- An O-ring: the circle about `(3, 0)` through `(4, 0)`, revolved about the z axis. -/
def oring : Res Solid := revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

/-- The O-ring is a solid torus, and its surface is a torus. -/
theorem oring_torus : ∃ s, oring = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

/-- The same circle, revolved about the line through `(1, 2, 3)` along `(1, 2, 2)`. -/
def tilted : Res Solid := do
  (← oring).placed (vec 1 2 3) (vec (2 / 3) (-2 / 3) (1 / 3)) (vec (2 / 3) (1 / 3) (-2 / 3))
    (vec (1 / 3) (2 / 3) (2 / 3))

/-- About the other axis too it is a solid torus, and its surface is a torus. -/
theorem tilted_torus : ∃ s, tilted = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

/-- The circle of the O-ring, drawn as two half circles. -/
def drawn : Res Solid := revolvePath (4, 0) [.arc (3, 0) true (2, 0), .arc (3, 0) true (4, 0)]

/-- Drawn so, it is a solid torus, and its surface is a torus. -/
theorem drawn_torus : ∃ s, drawn = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_two_arcs (by decide +kernel)

/-- The kernel's ring about the x axis, with a tube of radius 1 about a circle of radius 5. -/
def hoop : Res Solid := .ok (ring (vec 0 0 0) (vec 1 0 0) 5 1)

/-- The hoop is a solid torus, and its surface is a torus. -/
theorem hoop_torus : ∃ s, hoop = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

/-- The circle about `(1, 0)` through `(2, 0)`, revolved about the z axis, which it touches. -/
def horn : Res Solid := revolvePath (2, 0) [.arc (1, 0) true (2, 0)]

/-- The kernel accepts the circle that touches the axis, and its solid is no solid torus and has a
surface that is no torus. -/
theorem horn_not_torus : ∃ s, horn = .ok s ∧ s.no = none ∧
    IsEmpty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    IsEmpty (frontier s.regular ≃ₜ Circle × Circle) := by
  have ok : horn.isOk = true := by decide +kernel
  cases e : horn with
  | error => rw [e] at ok; cases ok
  | ok s =>
    have one : (1 : Surd).val = 1 := Val.val_one
    have two : (2 : Surd).val = 2 := (Surd.val_ofRat 2).trans (by norm_num)
    have r : Spec.radius (1, 0) (2, 0) = 1 := by
      simp only [Spec.radius, Spec.pt2, one, two, sub_self]
      norm_num
    obtain ⟨-, -, -, t, u⟩ := Spec.revolvedCircle_holds (2, 0) (1, 0) true s (Surd.fit_ofRat _)
      (Surd.fit_ofRat _) (Surd.fit_ofRat _) (Surd.fit_ofRat _) e
    rw [r, one] at t u
    exact ⟨s, rfl, (Planar.revolvePath_eq e).2.2.1, not_nonempty_iff.1 fun n => lt_irrefl _ (t.1 n),
      not_nonempty_iff.1 fun n => lt_irrefl _ (u.1 n)⟩

/-- The test fails for the circle that touches the axis, and for one that crosses it, which the
kernel refuses. -/
example : horn.toOption.any isTorus = false ∧
    (revolvePath (3, 0) [.arc (1, 0) true (3, 0)]).toOption.any isTorus = false := by
  decide +kernel

end Examples.Torus
