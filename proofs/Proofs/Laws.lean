import Proofs.Bounds
import Proofs.Placed

/-!
# The laws of a surface

This file states, in one structure, the laws that tie the side of a point that the kernel computes
in exact arithmetic to the side of the point over the reals: the condition on the surface's numbers
under which the two agree, the law that they agree, and the law that the points inside the surface
or on it are a Borel set of `EuclideanSpace ℝ (Fin 3)`. Every surface of the kernel has these laws
(`Surf.laws`), from `side_spec` and `Solid.cutOff_measurable`.

No proof takes a `Surf.Laws` yet. The structure states what a surface given outside the inductive
type `Surf` would have to provide for these two laws, and no more: the bounds on volume in
`Proofs/Bounds.lean` also use the polynomial of a surface (`Surf.poly`, `plain_spec`), which the
structure does not include. A value whose numbers are never fit (`Fit` is `False`) meets the law
of agreement vacuously, so for such a value the structure says only that its inside is a Borel set.

## Main definitions

* `LeanKernel.Surf.Laws`: a surface given by its exact side and its side over the reals, with the
  laws that tie them.
* `LeanKernel.Surf.laws`: the laws of a surface of the kernel.

## Tags

implicit surface, side, laws, interface, measurable set
-/

open MeasureTheory

namespace LeanKernel

/-- A surface given by the side of a point that the kernel computes in exact arithmetic and the side
of a point over the reals, with the laws that tie them. -/
structure Surf.Laws where
  /-- The side of a point in exact arithmetic: `-1` strictly inside, `0` on the surface, `1`
  strictly outside. -/
  side : P3 → ℤ
  /-- The side of a point over the reals. -/
  sideAt : V3 ℝ → SignType
  /-- The numbers that define the surface are fit. -/
  Fit : Prop
  /-- For a surface whose numbers are fit, the side in exact arithmetic of a point whose numbers are
  fit is the side over the reals of the point they denote. -/
  side_spec : Fit → ∀ {p : P3}, p.Fit → side p = (sideAt p.real : ℤ)
  /-- The points of space inside the surface or on it are a Borel set. -/
  measurableSet_inside : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | sideAt ⟨x 0, x 1, x 2⟩ ≤ 0}

/-- The laws of a surface of the kernel. Its sides are `Surf.side` and `Surf.sideAt`, and its
numbers are fit when `Surf.Fit` holds. -/
noncomputable def Surf.laws (s : Surf) : Surf.Laws where
  side := s.side
  sideAt := s.sideAt
  Fit := s.Fit
  side_spec := side_spec
  measurableSet_inside := (Solid.cutOff_measurable s false).preimage (WithLp.measurable_ofLp 2 _)

end LeanKernel
