import Proofs.Sandwich

/-!
# The points of a box where a function is not positive

Let `f` be a real function on space, and `F` a function that encloses it: from intervals for the
three coordinates, `F` computes an interval that holds the value of `f` at every point there. We cut
a box into `n ^ 3` cells and ask `F` for the values on each of them. The cells on which `f` is
surely not positive make up an inner solid for the set of points of the box with `f p ≤ 0`, and the
cells on which `f` is not surely positive make up an outer one.

The function `F` is an argument, with the specification `Encloses F f`. Any `f` with an enclosure
fits: a polynomial, for which the kernel's interval arithmetic gives one, or one with `sin` or
`exp`, for which the user gives it.

The method is general and coarse. The gap between the two solids is at least the volume of the cells
that the surface `f p = 0` passes through, about the area of the surface times the side of a cell,
so halving the gap takes about eight times as many cells. Each solid is a union of as many blocks as
it has cells, which is more than the kernel can report on for all but the fewest cells. The volumes
need no report: they are the numbers of cells times the volume of a cell (`Spec.coverCount`).

## Main definitions

* `LeanKernel.Box.points`: the points of a box.
* `LeanKernel.Box.Strict`: a box with a length along each axis.
* `LeanKernel.Encloses`: an interval function encloses a real function.
* `LeanKernel.Tight`: the enclosures become as narrow as asked on small enough parts of a box.
* `LeanKernel.levelSet`: the points of a box where a function is not positive.
* `LeanKernel.Box.cells`: the cells of a box.
* `LeanKernel.innerCells`, `LeanKernel.outerCells`: the cells of the two solids.
* `LeanKernel.innerCover`, `LeanKernel.outerCover`: the two recipes.

## Main statements

Each is a `Prop`, proved by the theorem of the same name with `_holds`.

* `LeanKernel.Spec.coverSandwiches`: the level set lies between the two solids.
* `LeanKernel.Spec.coverCount`: the volume of the level set lies between two rational numbers,
  counted from the cells.
* `LeanKernel.Spec.coverGap`: with a tight enclosure, and where the surface `f p = 0` has no volume,
  the gap is below any `ε > 0` for some number of cells.

## Tags

interval arithmetic, level set, inner approximation, outer approximation, volume, box
-/

open MeasureTheory Set

namespace LeanKernel

/-- The points of a box, its faces included. -/
def Box.points (b : Box) : Set Space := {x | b.ivs.Rel Iv.Holds (coords x)}

/-- A box has a length along each axis. -/
def Box.Strict (b : Box) : Prop := b.lo.1 < b.hi.1 ∧ b.lo.2.1 < b.hi.2.1 ∧ b.lo.2.2 < b.hi.2.2

instance (b : Box) : Decidable b.Strict := inferInstanceAs (Decidable (_ ∧ _))

/-- From intervals that hold the coordinates of a point, `F` computes one that holds the value of
`f` there. -/
def Encloses (F : V3 Iv → Iv) (f : Space → ℝ) : Prop :=
  ∀ (v : V3 Iv) (x : Space), v.Rel Iv.Holds (coords x) → (F v).Holds (f x)

/-- For each `δ > 0` there is `η > 0` such that on every box in `b` with sides at most `η` the
enclosure `F` is at most `δ` wide. -/
def Tight (F : V3 Iv → Iv) (b : Box) : Prop := ∀ δ : ℚ, 0 < δ → ∃ η : ℚ, 0 < η ∧
  ∀ c : Box, c.Right → c.points ⊆ b.points → c.hi.1 - c.lo.1 ≤ η → c.hi.2.1 - c.lo.2.1 ≤ η →
    c.hi.2.2 - c.lo.2.2 ≤ η → (F c.ivs).hi - (F c.ivs).lo ≤ δ

/-- The points of the box `b` where `f` is not positive. -/
def levelSet (b : Box) (f : Space → ℝ) : Set Space := {x ∈ b.points | f x ≤ 0}

/-- One of `n` equal parts of the way from `lo` to `hi`: the end of the part before the `k`-th. -/
def tick (lo hi : ℚ) (n k : ℕ) : ℚ := lo + k * ((hi - lo) / n)

/-- The cell of the box `b`, cut into `n` parts along each axis, at the given place. -/
def Box.cell (b : Box) (n : ℕ) (k : ℕ × ℕ × ℕ) : Box :=
  ⟨(tick b.lo.1 b.hi.1 n k.1, tick b.lo.2.1 b.hi.2.1 n k.2.1, tick b.lo.2.2 b.hi.2.2 n k.2.2),
    (tick b.lo.1 b.hi.1 n (k.1 + 1), tick b.lo.2.1 b.hi.2.1 n (k.2.1 + 1),
      tick b.lo.2.2 b.hi.2.2 n (k.2.2 + 1))⟩

/-- The places of the `n ^ 3` cells of a box. -/
def cellPlaces (n : ℕ) : List (ℕ × ℕ × ℕ) := List.range n ×ˢ List.range n ×ˢ List.range n

/-- The places of the cells on which the enclosure shows that the function is not positive. -/
def innerCells (F : V3 Iv → Iv) (b : Box) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (cellPlaces n).filter fun k => (F (b.cell n k).ivs).hi ≤ 0

/-- The places of the cells on which the enclosure does not show that the function is positive. -/
def outerCells (F : V3 Iv → Iv) (b : Box) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (cellPlaces n).filter fun k => (F (b.cell n k).ivs).lo ≤ 0

/-- The recipe of a box. -/
def Box.solid (b : Box) : Solid := .block (vec (.ofRat b.lo.1) (.ofRat b.lo.2.1) (.ofRat b.lo.2.2))
  (vec (.ofRat b.hi.1) (.ofRat b.hi.2.1) (.ofRat b.hi.2.2))

/-- The recipe of the union of the cells of a box at the given places. With no place it is
`Solid.unions []`, which has no point and which the kernel accepts. -/
def Box.cover (b : Box) (n : ℕ) (l : List (ℕ × ℕ × ℕ)) : Solid :=
  .unions (l.map fun k => (b.cell n k).solid)

/-- The recipe of the inner solid: the cells on which the function is surely not positive. -/
def innerCover (F : V3 Iv → Iv) (b : Box) (n : ℕ) : Solid := b.cover n (innerCells F b n)

/-- The recipe of the outer solid: the cells on which the function is not surely positive. -/
def outerCover (F : V3 Iv → Iv) (b : Box) (n : ℕ) : Solid := b.cover n (outerCells F b n)

namespace Spec

/-- The points of a box where a function with an enclosure is not positive lie between the solids of
the two covers. A box cut into no parts has no cells, and a box with no length along an axis has
cells that the kernel refuses, so the two are excluded. -/
def coverSandwiches : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box) (n : ℕ),
  Encloses F f → b.Strict → 0 < n →
    (innerCover F b n).Sandwiches (outerCover F b n) (levelSet b f)

/-- The volume of the points of a box where a function with an enclosure is not positive lies
between the volume of the inner cells and that of the outer cells. The two numbers are computed from
the cells, without a report of the kernel. -/
def coverCount : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box) (n : ℕ),
  Encloses F f → b.Strict → 0 < n →
    MeasureTheory.volume.real (levelSet b f) ∈
      Icc (((innerCells F b n).length * (b.volume / n ^ 3) : ℚ) : ℝ)
        ((outerCells F b n).length * (b.volume / n ^ 3) : ℚ)

/-- With a tight enclosure, and where the points of the box with `f p = 0` have no volume, enough
cells bring the volume of the outer cells below that of the inner ones and `ε`. Where the points
with `f p = 0` have a volume, as with `f = 0` on a part of the box, an enclosure need never decide
them. -/
def coverGap : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box),
  Encloses F f → Tight F b → b.Strict → MeasureTheory.volume {x ∈ b.points | f x = 0} = 0 →
    ∀ ε : ℚ, 0 < ε → ∃ n, 0 < n ∧
      (((outerCells F b n).length : ℚ) - (innerCells F b n).length) * (b.volume / n ^ 3) < ε

end Spec

end LeanKernel
