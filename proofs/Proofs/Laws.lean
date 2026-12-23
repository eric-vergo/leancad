import Proofs.Placed
import Proofs.SurfKinds

/-!
# The laws of a surface

This file states, in one structure, the laws of a surface that is given by two sides of a point: the
side that the kernel computes in exact arithmetic, and the side over the reals. One law ties the
two: under a condition on the surface's numbers, they agree. The other is about the side over the
reals alone: the points inside the surface or on it are a Borel set of `EuclideanSpace ℝ (Fin 3)`.
Every surface of the kernel has these laws (`Surf.laws`), from `side_spec` and
`Solid.cutOff_measurable`.

The bounds on volume (`Proofs/Bounds.lean`) and the proof that a placed solid is the image of the
solid (`Proofs/Placing.lean`) take what they need of a surface from here, and never ask of what kind
it is. A new kind of surface is proved in `Proofs/Side.lean`, `Proofs/SurfKinds.lean` and
`Proofs/Placed.lean`, and those files stay as they are. `Proofs/LawsCases.lean` has a surface that is
not of the type `Surf`, given by its laws alone. A value whose numbers are never fit (`Fit` is `False`) meets the law
of agreement vacuously, so for such a value the structure says only that its inside is a Borel set.

Laws that are not needed for every proof are structures over a `Surf.Laws`: a proof that uses one
takes it as a hypothesis, and a surface that has it gives one. A property that fails for some
surfaces, such as the points on it having volume zero (the plane whose normal and offset are zero
has every point of space on it), is a condition on a surface, stated on its side over the reals, and
not a law here.

## Main definitions

* `LeanKernel.Surf.Laws`: a surface given by its exact side and its side over the reals, with the
  law that ties them and the law of the side over the reals.
* `LeanKernel.Surf.laws`: the laws of a surface of the kernel.
* `LeanKernel.Surf.Laws.Interval`: a test of a whole box of intervals, and that what it decides
  holds at each point of the box.
* `LeanKernel.Surf.Laws.Slopes`: a polynomial that decides the side in the boxes that a test
  accepts, and its linear form with a remainder.
* `LeanKernel.Surf.Laws.Placement`: the surface placed by a square frame, and that it puts each
  placed point on the side the point was on.
* `LeanKernel.Surf.Laws.cut`: the points of space inside a surface, or outside it.
* `LeanKernel.Surf.interval`, `LeanKernel.Surf.slopes`, `LeanKernel.Surf.placement`: every surface of
  the kernel has an interval test (`sideIv_spec`), a polynomial with its linear form (`plain_spec`,
  `Linear.near_alike`) and placements that keep its sides (`placed_spec`).

## Main statements

* `LeanKernel.Surf.Laws.measurableSet_cut`: the points inside a surface, or outside it, are a Borel
  set.

## Tags

implicit surface, side, laws, interface, measurable set
-/

open MeasureTheory

namespace LeanKernel

/-- A surface given by the side of a point that the kernel computes in exact arithmetic and the side
of a point over the reals, with the law that ties the two (`side_spec`) and the law of the side over
the reals alone (`measurableSet_inside`). -/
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

namespace Surf.Laws

/-- The points of space inside a surface or on it, or the points outside it if `flip`. -/
def cut (L : Surf.Laws) (flip : Bool) : Set R3 :=
  {p | if flip then ¬ L.sideAt (V3.at_ p) ≤ 0 else L.sideAt (V3.at_ p) ≤ 0}

/-- The points inside a surface, or outside it, are a Borel set. -/
theorem measurableSet_cut (L : Surf.Laws) (flip : Bool) : MeasurableSet (L.cut flip) := by
  have m : MeasurableSet (L.cut false) :=
    L.measurableSet_inside.preimage (WithLp.measurable_toLp 2 _)
  cases flip with
  | false => exact m
  | true => exact m.compl

/-- A test of a whole box of intervals: where it returns `some w`, every point of the box is
strictly inside the surface if `w` and strictly outside it otherwise. -/
structure Interval (L : Surf.Laws) where
  /-- The side of a whole box: `some true` strictly inside, `some false` strictly outside,
  `none` if not decided. -/
  sideIv : V3 Iv → Option Bool
  /-- For a surface whose numbers are fit, what the test decides for a box holds at each point of
  it. -/
  sideIv_spec : L.Fit → ∀ {b : V3 Iv} {p : V3 ℝ}, b.Rel Iv.Holds p → ∀ {w : Bool},
    sideIv b = some w → L.sideAt p = if w then -1 else 1

/-- A polynomial that decides the side in the boxes that a test accepts, and its linear form over a
box. The bounds on volume need both. -/
structure Slopes (L : Surf.Laws) where
  /-- The test of a box: in a box that it accepts, the polynomial decides the side. -/
  plain : V3 Iv → Bool
  /-- The polynomial over the reals. -/
  polyAt : V3 ℝ → ℝ
  /-- The polynomial computed on linear forms with a remainder. -/
  linear : V3 Linear → Linear
  /-- For a surface whose numbers are fit, a point of an accepted box is inside the surface or on it
  just when the polynomial is not positive there. -/
  plain_spec : L.Fit → ∀ {b : V3 Iv} {p : V3 ℝ}, b.Rel Iv.Holds p → plain b = true →
    (L.sideAt p ≤ 0 ↔ polyAt p ≤ 0)
  /-- For a surface whose numbers are fit, the polynomial of three linear forms holds the
  polynomial of the three numbers that they hold. -/
  linear_spec : L.Fit → ∀ {d : V3 ℝ}, Linear.Within d → ∀ {b : V3 Linear} {p : V3 ℝ},
    b.Rel (Linear.Near d) p → Linear.Near d (linear b) (polyAt p)

/-- The surface placed by a square frame. The frame `i`, `j`, `k` at `o` maps the point `p` to
`o + p.x i + p.y j + p.z k`; `l2` is the frame's squared length and `l` its length. -/
structure Placement (L : Surf.Laws) where
  /-- The surface placed by the frame `i`, `j`, `k` at `o`, of squared length `l2` and length
  `l`. -/
  placed : P3 → P3 → P3 → P3 → Surd → Surd → Surf.Laws
  /-- For a surface whose numbers are fit and a square frame of positive length whose numbers are
  fit, the placed surface puts each placed point on the side the point was on. -/
  placed_spec : L.Fit → ∀ {o i j k : P3} {l2 l : Surd}, o.Fit → i.Fit → j.Fit → k.Fit → l2.Fit →
    l.Fit → Frame i.real j.real k.real l2.val → l.val = √l2.val → 0 < l2.val → ∀ p : V3 ℝ,
    (placed o i j k l2 l).sideAt (o.real + V3.way i.real j.real k.real p) = L.sideAt p

end Surf.Laws

/-- Every surface of the kernel has an interval test, `Surf.sideIv`. -/
def Surf.interval (s : Surf) : s.laws.Interval where
  sideIv := s.sideIv
  sideIv_spec hs _ _ k _ h := sideIv_spec hs k h

/-- Every surface of the kernel has a polynomial, `Surf.poly`, that decides its side where
`Surf.plain` holds. -/
noncomputable def Surf.slopes (s : Surf) : s.laws.Slopes where
  plain := s.plain
  polyAt p := s.poly p
  linear b := s.poly b
  plain_spec hs _ _ k h := plain_spec hs k h
  linear_spec hs _ w _ _ k := (Linear.near_alike w).poly hs k

/-- Every surface of the kernel can be placed by a square frame, `Surf.placed`. -/
noncomputable def Surf.placement (s : Surf) : s.laws.Placement where
  placed o i j k l2 l := (s.placed o i j k l2 l).laws
  placed_spec hs _ _ _ _ _ _ ho hi hj hk h2 hl f ll pos p :=
    placed_spec hs ho hi hj hk h2 hl f ll pos p

end LeanKernel
