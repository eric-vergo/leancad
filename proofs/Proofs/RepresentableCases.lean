import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Proofs.Representable

/-!
# Sets with a recipe, and sets without one

In this file we check that instance search finds a recipe for a member of each family of
`Proofs/Representable.lean`, written in Mathlib's notation, and that it finds none where a condition
of the family fails. So the conditions can be met, and they are not idle.

For the unit ball we go on to the volume: the kernel reports `4 π / 3` for the recipe that is found,
and this is Mathlib's volume of the ball.

## Main statements

* `LeanKernel.Representable.volume_unitBall`: the kernel's volume of the recipe of the unit ball is
  Mathlib's volume of the ball.
* `LeanKernel.Representable.volume_drilled`: a cube with a ball taken out of it, as a set, has the
  volume that the kernel reports for its recipe.

## Tags

example, instance search, volume, unit ball
-/

open Metric Set MeasureTheory

namespace LeanKernel.Representable

noncomputable section

/-! ### Found by instance search -/

/-- The recipe of the unit ball is the kernel's ball. -/
example : recipe (closedBall (0 : Space) 1) = .ball (vec 0 0 0) 1 := rfl

example : Representable (closedBall (!₂[0, 0, 0] : Space) 1) := inferInstance

example : Representable (closedBall (!₂[1 / 2, -√2, 0.25] : Space) (1 + √(2 + √3))) :=
  inferInstance

example : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 1) := inferInstance

example : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![-1, 0, 2] ![√2, 3, 12]) :=
  inferInstance

example : Representable (solidCylinder (0 : Space) !₂[0, 0, 2] √2) := inferInstance

example : Representable (solidFrustum (!₂[0, 0, 1] : Space) !₂[0, 0, 2] 2 1) := inferInstance

example : Representable (solidCone (0 : Space) !₂[1, 1, √2] 1) := inferInstance

example : Representable (solidTorus (0 : Space) (EuclideanSpace.single 2 1) 3 1) := inferInstance

/-- A torus whose tube is wider than its circle. -/
example : Representable (solidTorus (0 : Space) !₂[0, 0, 1] 1 2) := inferInstance

example : Representable (closedBall (0 : Space) 1 ∪ solidCylinder (0 : Space) !₂[0, 0, 2] √2) :=
  inferInstance

example : Representable (closure (interior
    (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![2, 2, 2]) \ closedBall !₂[1, 1, 1] (1 / 2)))) :=
  inferInstance

/-- The two unit cubes share a face, and the closure of the interior of their intersection is
empty: the empty set is represented. -/
example : Representable (closure (interior
    (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 1) ∩
      (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![1, 0, 0] ![2, 1, 1]))) := inferInstance

/-! ### Found by computation -/

/-- A tetrahedron. That its corners do not lie in one plane is computed. -/
example : Representable
    (convexHull ℝ {(0 : Space), !₂[√2, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]}) := by represent

/-- The condition of a hull can be given as a `Fact`. -/
example [Fact (Solid.solidly (ToPoints.points
    {(0 : Space), !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]}) = true)] :
    Representable (convexHull ℝ {(0 : Space), !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]}) :=
  inferInstance

example : Representable (closedBall (0 : Space) (√2 - 1)) := by represent

example : Representable
    ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![1 / 2, √2, 0] ![3 / 4, √3, 1]) := by represent

example : Representable (solidFrustum (0 : Space) !₂[0, 0, √3 - √2] 0 1) := by represent

example : Representable (closedBall (0 : Space) (√2 - 1) ∪
    convexHull ℝ {(0 : Space), !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]}) := by represent

/-! ### Evaluated -/

/-- info: true -/
#guard_msgs in
#eval (recipe% (closedBall (!₂[√2, 0, 0] : Space) (√2 - 1) ∪
  convexHull ℝ {(0 : Space), !₂[√2, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]})).no.isNone

example : recipe% (solidCylinder (0 : Space) !₂[0, 0, 2] √2) =
    recipe (solidCylinder (0 : Space) !₂[0, 0, 2] √2) := rfl

/-! ### Not found -/

example : True := by
  -- A ball of radius zero, of negative radius, and of a radius that is no number of the kernel.
  fail_if_success have : Representable (closedBall (0 : Space) 0) := by represent
  fail_if_success have : Representable (closedBall (0 : Space) (-1)) := by represent
  fail_if_success have : Representable (closedBall (0 : Space) Real.pi) := by represent
  -- A box with a side of no length, and one with its corners in the other order.
  fail_if_success
    have : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![1, 1, 0]) := by represent
  fail_if_success
    have : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![2, 0, 0] ![1, 1, 1]) := by
      represent
  -- A cylinder and a cone with no axis or no radius.
  fail_if_success have : Representable (solidCylinder (0 : Space) 0 1) := by represent
  fail_if_success have : Representable (solidCylinder (0 : Space) !₂[0, 0, 1] 0) := by represent
  fail_if_success have : Representable (solidFrustum (0 : Space) !₂[0, 0, 1] 0 0) := by represent
  fail_if_success
    have : Representable (solidFrustum (0 : Space) !₂[0, 0, 1] 2 (-1)) := by represent
  fail_if_success have : Representable (solidCone (0 : Space) 0 1) := by represent
  -- Points in one plane.
  fail_if_success
    have : Representable (convexHull ℝ {(0 : Space), !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0]}) := by
      represent
  -- A torus with no axis, no circle or no tube.
  fail_if_success have : Representable (solidTorus (0 : Space) 0 3 1) := by represent
  fail_if_success have : Representable (solidTorus (0 : Space) !₂[0, 0, 1] 0 1) := by represent
  fail_if_success have : Representable (solidTorus (0 : Space) !₂[0, 0, 1] 3 0) := by represent
  -- A difference and an intersection as they stand, and a sphere.
  fail_if_success
    have : Representable (closedBall (0 : Space) 2 \ closedBall (0 : Space) 1) := by represent
  fail_if_success
    have : Representable (closedBall (0 : Space) 2 ∩ closedBall (0 : Space) 1) := by represent
  fail_if_success have : Representable (sphere (0 : Space) 1) := by represent
  trivial

/-! ### Volumes -/

/-- The kernel reports a volume for the recipe of the unit ball, marked exact, and it is Mathlib's
volume of the ball. -/
theorem volume_unitBall : ∃ r, (recipe (closedBall (0 : Space) 1)).report = .ok r ∧
    r.exactness = .exact ∧ volume (closedBall (0 : Space) 1) = ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hm, hv, -⟩ := Solid.exists_marked (show
    (Solid.ball (vec 0 0 0) 1).marked? = some (.exact, ⟨[(⟨1, [], []⟩, Surd.ofRat (4 / 3))]⟩,
      some ⟨[(⟨1, [], []⟩, Surd.ofRat 4)]⟩) by decide +kernel)
  refine ⟨r, hr, hm, ?_⟩
  rw [hv, EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  simp only [Val.val, Val.total, Val.Mono.val, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_nil, Surd.val_ofRat]
  push_cast
  ring

/-- A cube with a ball taken out of it, as a set of Mathlib. The volume that the kernel reports for
its recipe, marked exact, is the volume of the set. -/
theorem volume_drilled : ∃ r, Anchor.drilled.report = .ok r ∧ r.exactness = .exact ∧
    volume (closure (interior (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![2, 2, 2]) \
      closedBall !₂[1, 1, 1] (1 / 2)))) = ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hm, -⟩ := Solid.exists_marked Anchor.drilled_marked
  refine ⟨r, hr, hm, ?_⟩
  have h : Anchor.drilled.Represents (closure (interior
      (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![2, 2, 2]) \
        closedBall !₂[1, 1, 1] (1 / 2)))) := by
    have half : ToSurd.surd (1 / 2) = Surd.ofRat (1 / 2) := by decide +kernel
    have two : ToCoords.point ![2, 2, 2] = vec 2 2 2 := by decide +kernel
    have one : ToPoint.point (!₂[1, 1, 1] : Space) = vec 1 1 1 := by decide +kernel
    have e : recipe (closure (interior (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![2, 2, 2]) \
        closedBall !₂[1, 1, 1] (1 / 2)))) = Anchor.drilled := by
      change Solid.block (ToCoords.point 0) (ToCoords.point ![2, 2, 2]) \
        Solid.ball (ToPoint.point !₂[1, 1, 1]) (ToSurd.surd (1 / 2)) = _
      rw [half, two, one]
      rfl
    exact e ▸ represents
  rw [← h.regular_eq]
  exact (Anchor.drilled_volume r hr).2

end

end LeanKernel.Representable
