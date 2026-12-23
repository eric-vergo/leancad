import Proofs.Space
import Proofs.Specs

/-!
# Outlines of segments and circular arcs: the statements

In this file we state what `Solid.extrudePath` and `Solid.revolvePath` give for an outline whose legs are segments and
circular arcs, as a sketch has them. These are the cases of `Spec.extrudePathRegular`, `Spec.revolvePathRegular`,
`Spec.extrudePathSimple` and `Spec.revolvePathSimple` (`Proofs/Specs.lean`) in which no leg is a conic arc.

As there, each statement is a `Prop`. One is proved by the theorem named after it with `_holds`, and one without such a
theorem is a goal.

## Main definitions

* `LeanKernel.Spec.extrudeArcs`, `LeanKernel.Spec.revolveArcs`: the regularized point set of such an outline, extruded or
  turned about the z axis.
* `LeanKernel.Spec.extrudeArcsSimple`, `LeanKernel.Spec.revolveArcsSimple`: such an outline that the kernel accepts is a
  simple closed curve.

## Tags

specification, extrusion, solid of revolution, circular arc
-/

namespace LeanKernel.Spec

/-- The leg is a segment or a circular arc, and not a conic arc. -/
def IsArc : Solid.Leg → Prop
  | .bend .. => False
  | _ => True

/-- `extrudePath start legs lo hi`, for legs that are segments and circular arcs: the regularized point set is the points
over the region that the outline encloses, between the two heights. The outline is joined to its start by a straight
leg, which is one point where the last leg stops at the start. -/
def extrudeArcs : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), start.1.Fit → start.2.Fit →
  (∀ l ∈ legs, legFit l) → (∀ l ∈ legs, IsArc l) → lo.Fit → hi.Fit → (Solid.extrudePath start legs lo hi).no = none →
  (Solid.extrudePath start legs lo hi).regular =
    {x : Space | (x 0, x 1) ∈ region start (legs ++ [.to start]) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val}

/-- `revolvePath start legs`, for legs that are segments and circular arcs: the regularized point set is the points whose
distance from the z axis, with their height, is in the region that the outline encloses. -/
def revolveArcs : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid), start.1.Fit → start.2.Fit →
  (∀ l ∈ legs, legFit l) → (∀ l ∈ legs, IsArc l) → Solid.revolvePath start legs = .ok s →
  s.regular = {x : Space | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region start (legs ++ [.to start])}

/-- An outline of segments and circular arcs that `extrudePath` accepts is a simple closed curve, read as the kernel
reads it (`Solid.Leg.pieces`). -/
def extrudeArcsSimple : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), start.1.Fit →
  start.2.Fit → (∀ l ∈ legs, legFit l) → (∀ l ∈ legs, IsArc l) → (Solid.extrudePath start legs lo hi).no = none →
  SimplyClosed start ((Solid.Leg.pieces start legs).map Prod.snd)

/-- An outline of segments and circular arcs that `revolvePath` accepts is a simple closed curve, read as the kernel
reads it (`Solid.Leg.pieces`). -/
def revolveArcsSimple : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid), start.1.Fit → start.2.Fit →
  (∀ l ∈ legs, legFit l) → (∀ l ∈ legs, IsArc l) → Solid.revolvePath start legs = .ok s →
  SimplyClosed start ((Solid.Leg.pieces start legs).map Prod.snd)

end LeanKernel.Spec
