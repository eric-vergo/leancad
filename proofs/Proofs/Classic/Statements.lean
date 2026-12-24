import Proofs.ArcSpecs
import Proofs.Profiles
import Proofs.Represents

/-!
# Classical volumes of solids of the kernel: the statements

In this file we state four classical facts about volumes for the solids that the kernel's recipes mean. Each is about the
regularized point set of a recipe (`Solid.regular`) in Mathlib's `EuclideanSpace ℝ (Fin 3)`, and about Mathlib's `volume`,
and not about a number that the kernel reports.

Each statement is a `Prop`, proved by the theorem of the same name with `_holds`.

## Main definitions

* `LeanKernel.heightAlong`: how high a set is in a direction.
* `LeanKernel.centroid`: the centroid of a set of the plane.

## Main statements

* `LeanKernel.Classic.napkinRing`: what a drill through the centre leaves of a ball has a volume that its height gives.
* `LeanKernel.Classic.archimedes`: a cone, a ball and a cylinder of one width and height are as 1 to 2 to 3.
* `LeanKernel.Classic.pappus`: the volume of an outline of segments and circular arcs, revolved, is the area that it encloses
  times the way of the centroid.
* `LeanKernel.Classic.crossedCylinders`: the common part of two cylinders of one radius that cross at a right angle.

## Tags

volume, napkin ring, Archimedes, Pappus, centroid, Steinmetz solid
-/

open MeasureTheory Set

namespace LeanKernel

/-- How high a set is in the direction of the vector `a`: the least upper bound of the distances between the feet of two of its
points on a line in that direction, which for a compact set is the greatest of them. (For a set with no bound in that direction, and for
`a = 0`, this is zero, as `Metric.diam` is.) -/
noncomputable def heightAlong (a : Space) (A : Set Space) : ℝ := Metric.diam ((fun x => inner ℝ (‖a‖⁻¹ • a) x) '' A)

/-- The centroid of a set of the plane: the mean of its points. (It is `0` where the set has no area, infinite area, or no mean.) -/
noncomputable def centroid (P : Set (ℝ × ℝ)) : ℝ × ℝ := ⨍ p in P, p

namespace Classic

open Spec (legFit IsArc region)

/-- **The napkin ring.** A ball of radius `R` about `c` is drilled through its centre, with a radius `r` less than `R`, from
`p` to `q`, neither of which is inside the ball. What is left is `2 √(R² - r²)` high along the drill, and its volume is
`π / 6` times the cube of that height: neither radius is needed besides. -/
def napkinRing : Prop := ∀ (c p q : P3) (R r : Surd), c.Fit → p.Fit → q.Fit → R.Fit → r.Fit → 0 < r.val → r.val < R.val →
  c.toSpace ∈ segment ℝ p.toSpace q.toSpace → R.val ≤ dist p.toSpace c.toSpace → R.val ≤ dist q.toSpace c.toSpace →
  let s := (Solid.ball c R \ Solid.cylinder p q r).regular
  let h := heightAlong (q.toSpace - p.toSpace) s
  h = 2 * √(R.val ^ 2 - r.val ^ 2) ∧ volume s = ENNReal.ofReal (Real.pi / 6 * h ^ 3)

/-- **Archimedes.** Let a cylinder of radius `r` from `p` to `q` be as high as it is wide. The ball of radius `r` about its
middle and the cone from its end at `p` with the apex `q` lie in it, and the volumes of the cone, the ball and the cylinder
are one, two and three times `2 / 3 * π * r ^ 3`. -/
def archimedes : Prop := ∀ (c p q : P3) (r : Surd), c.Fit → p.Fit → q.Fit → r.Fit → 0 < r.val →
  c.toSpace = midpoint ℝ p.toSpace q.toSpace → dist p.toSpace q.toSpace = 2 * r.val →
  let cone := (Solid.frustum p q r 0).regular
  let ball := (Solid.ball c r).regular
  let cylinder := (Solid.cylinder p q r).regular
  let one := ENNReal.ofReal (2 / 3 * Real.pi * r.val ^ 3)
  cone ⊆ cylinder ∧ ball ⊆ cylinder ∧ volume cone = one ∧ volume ball = 2 * one ∧ volume cylinder = 3 * one

/-- **Pappus.** Let `revolvePath` accept an outline of segments and circular arcs, drawn in (distance from the z axis,
height). The region `P` that it encloses has an area that is neither zero nor infinite, its centroid is off the axis, and the
volume of the solid is the area of `P` times the length of the circle that the centroid goes round. -/
def pappus : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid), start.1.Fit → start.2.Fit →
  (∀ l ∈ legs, legFit l) → (∀ l ∈ legs, IsArc l) → Solid.revolvePath start legs = .ok s →
  let P := region start (legs ++ [.to start])
  s.regular = Solid.axial ⁻¹' P ∧ 0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
    volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1)

/-- **Two crossing cylinders.** Two cylinders of one radius `r` whose axes cross at a right angle in `c`, and that go on for
at least `r` on each side of `c`, have a common part of the volume `16 / 3 * r ^ 3`. -/
def crossedCylinders : Prop := ∀ (c p q p' q' : P3) (r : Surd), c.Fit → p.Fit → q.Fit → p'.Fit → q'.Fit → r.Fit →
  0 < r.val → c.toSpace ∈ segment ℝ p.toSpace q.toSpace → c.toSpace ∈ segment ℝ p'.toSpace q'.toSpace →
  inner ℝ (q.toSpace - p.toSpace) (q'.toSpace - p'.toSpace) = 0 →
  (∀ e ∈ [p, q, p', q'], r.val ≤ dist e.toSpace c.toSpace) →
  volume (Solid.cylinder p q r ∩ Solid.cylinder p' q' r).regular = ENNReal.ofReal (16 / 3 * r.val ^ 3)

end Classic

end LeanKernel
