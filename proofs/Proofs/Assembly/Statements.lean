import Mathlib.LinearAlgebra.CrossProduct
import Proofs.Represents

/-!
# Parts that fit and move: the statements

In this file we state four facts about how solids of the kernel fit into one another and move past one another. Each is about
the regularized point set of a recipe (`Solid.regular`), which is a closed set, in Mathlib's `EuclideanSpace ℝ (Fin 3)`.

Two solids *overlap* where they have an inner point in common, and *touch* where they have any point in common. Two parts
that rest against each other touch and do not overlap. So `Disjoint A B` says that two solids do not even touch, and
`Disjoint (interior A) (interior B)` that they do not overlap.

A rigid motion is a term of `Space ≃ᵃⁱ[ℝ] Space`: a map of space that keeps all distances. Mirror images are among them, which
makes the statements that no position will do stronger.

Each statement is a `Prop`, proved by the theorem of the same name with `_holds`.

## Main definitions

* `LeanKernel.Assembly.turn`: the turn about an axis by an angle.
* `LeanKernel.Assembly.swept`: what a set sweeps in a whole turn.
* `LeanKernel.Assembly.boredPlate`, `LeanKernel.Assembly.windowPlate`: a square plate with a round or a square hole.
* `LeanKernel.Assembly.StandsThrough`: a position in which a peg stands lengthwise through the hole of a plate, one end on each side.
* `LeanKernel.Assembly.SlidesThrough`: a position from which a peg is pushed straight through the hole, without turning on the way.
* `LeanKernel.Assembly.MovesThrough`: a motion takes a peg through the hole, and the peg may turn, tilt and move sideways on the way.
* `LeanKernel.Assembly.Separated`: two sets with a plane between them.
* `LeanKernel.Assembly.Hooked`: how two circles lie that are linked.

## Main statements

* `LeanKernel.Assembly.turningClear`: a part touches its housing at no angle just when what it sweeps does not touch it.
* `LeanKernel.Assembly.barInWindow`: which bar turns freely in a square window.
* `LeanKernel.Assembly.squarePegRoundHole`, `LeanKernel.Assembly.roundPegSquareHole`: the largest peg that stands lengthwise through a hole.
* `LeanKernel.Assembly.squarePegStraight`, `LeanKernel.Assembly.roundPegStraight`: which pegs can be pushed straight through a hole, in
  whatever position they are held.
* `LeanKernel.Assembly.squarePegMotion`, `LeanKernel.Assembly.roundPegMotion`: no motion takes a peg that is at least as long as it is wide
  through a hole that is too small.
* `LeanKernel.Assembly.chainLink`, `LeanKernel.Assembly.hookedRings`: linked rings do not come apart.
* `LeanKernel.Assembly.fitWithinTolerance`: a shaft and a hole of any sizes within their tolerances keep a gap.

## Tags

assembly, clearance, rotation, peg, hole, chain link, linking, tolerance, fit
-/

open Metric Set
open scoped RealInnerProductSpace

namespace LeanKernel

namespace Assembly

/-! ### A part that turns -/

/-- The turn by the angle `θ` about the line through `c` along `a`, counterclockwise as seen from the tip of `a` (Rodrigues'
formula). -/
noncomputable def turn (c a : Space) (θ : ℝ) (x : Space) : Space :=
  let u := ‖a‖⁻¹ • a
  c + Real.cos θ • (x - c) + Real.sin θ • WithLp.toLp 2 (crossProduct u.ofLp (x - c).ofLp) + ((1 - Real.cos θ) * ⟪u, x - c⟫) • u

/-- What the set `A` sweeps when it turns about the line through `c` along `a`: the points that are as high along that line as
some point of `A`, and as far from `c`, and so as far from the line. -/
def swept (c a : Space) (A : Set Space) : Set Space := {y | ∃ x ∈ A, ⟪a, y - c⟫ = ⟪a, x - c⟫ ∧ dist y c = dist x c}

/-- **Clear at every angle.** Let `s` be a part that turns about the line through `c` along `a`, and `t` its housing. The part
touches the housing at no angle just when the housing does not touch what the part sweeps, which stands still. -/
def turningClear : Prop := ∀ (s t : Solid) (c a : Space), a ≠ 0 →
  ((∀ θ, Disjoint (turn c a θ '' s.regular) t.regular) ↔ Disjoint (swept c a s.regular) t.regular)

/-- A square plate, `2 * W` wide and `T` thick, from the height 0 up, with a round hole of radius `r` drilled through its middle.
The drill begins below the plate and ends above it. -/
def boredPlate (W T r : Surd) : Solid :=
  Solid.block (vec (-W) (-W) 0) (vec W W T) \ Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r

/-- The same plate with a square hole, `2 * b` wide, cut through its middle. -/
def windowPlate (W T b : Surd) : Solid :=
  Solid.block (vec (-W) (-W) 0) (vec W W T) \ Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))

/-- **A bar in a square window.** A bar with the sides `2 * a` and `2 * b` stands in the middle of a square window that is
`2 * w` wide, and at some height of the window. As it is drawn it clears the window just when both sides are less than that of
the window. It touches the window at no angle just when its diagonal is less than the side of the window. (At some angles a bar with a
longer diagonal clears it too.) -/
def barInWindow : Prop := ∀ (a b l h W T w : Surd), a.Fit → b.Fit → l.Fit → h.Fit → W.Fit → T.Fit → w.Fit →
  0 < a.val → 0 < b.val → l.val < h.val → l.val ≤ T.val → 0 ≤ h.val → 0 < T.val → 0 < w.val → w.val < W.val →
  let bar := (Solid.block (vec (-a) (-b) l) (vec a b h)).regular
  let window := (windowPlate W T w).regular
  (Disjoint bar window ↔ a.val < w.val ∧ b.val < w.val) ∧
    ((∀ θ, Disjoint (turn 0 (vec 0 0 1).toSpace θ '' bar) window) ↔ a.val ^ 2 + b.val ^ 2 < w.val ^ 2)

/-! ### Pegs and holes -/

/-- The peg `P`, drawn from the height 0 to the height `L`, *stands lengthwise through* a hole of the plate `Q`, which lies from the
height 0 to the height `T`, when the rigid motion `g` has moved it:

* the two do not overlap (they may touch);
* one end of the peg is on or below the lower side of the plate, and the other on or above its upper side;
* between these two sides some point of the peg is in `H`, which is what was cut out of the plate, so that the peg does not
  pass beside the plate.

Nothing is asked of the angle at which the peg stands. This is about one position, with one end of the peg on each side: a peg that passes
the hole with another side first never comes to stand so. -/
structure StandsThrough (g : Space ≃ᵃⁱ[ℝ] Space) (L T : ℝ) (P Q H : Set Space) : Prop where
  /-- The peg and the plate have no inner point in common. -/
  clear : Disjoint (interior (g '' P)) (interior Q)
  /-- One end is not above the lower side of the plate. -/
  below : ∀ x ∈ P, x 2 = 0 → g x 2 ≤ 0
  /-- The other end is not below the upper side of the plate. -/
  above : ∀ x ∈ P, x 2 = L → T ≤ g x 2
  /-- The peg is in the hole. -/
  within : ∃ x ∈ P, g x 2 ∈ Ioo 0 T ∧ g x ∈ H

/-- The peg `P`, moved by the rigid motion `g` and then held so, *slides straight through* a hole of the plate `Q`, which lies from the height 0
to the height `T`. It is pushed along the z axis, the axis of the hole, from a place where all of it is on or above the upper side of the
plate to one where all of it is on or below the lower side. On the way

* the two overlap nowhere (they may touch);
* at some moment a point of the peg is in `H`, which is what was cut out of the plate, between the two sides, so that the peg does not
  pass beside the plate.

The peg may be held in any position, also laid on its side, but on the way it does not turn, tilt or move sideways. -/
def SlidesThrough (g : Space ≃ᵃⁱ[ℝ] Space) (T : ℝ) (P Q H : Set Space) : Prop :=
  ∃ low high : ℝ, (∀ x ∈ P, T ≤ g x 2 + high) ∧ (∀ x ∈ P, g x 2 + low ≤ 0) ∧
    (∀ z ∈ Icc low high, Disjoint (interior ((fun x => g x + EuclideanSpace.single 2 z) '' P)) (interior Q)) ∧
    ∃ z ∈ Icc low high, ∃ x ∈ P, g x 2 + z ∈ Ioo 0 T ∧ g x + EuclideanSpace.single 2 z ∈ H

/-- **A square peg in a round hole.** A peg with a square section of side `a`, at least as long as the plate is thick, and a hole
of radius `r`. If `a² ≤ 2 r²`, that is, if the diagonal of the section is at most the diameter of the hole, the peg can stand
lengthwise through the hole, and can be pushed along the axis without ever overlapping the plate. If the peg is larger, it stands
lengthwise through the hole in no position, at no angle. (A short one may still pass on its side: `squarePegStraight`.) -/
def squarePegRoundHole : Prop := ∀ (a L W T r : Surd), a.Fit → L.Fit → W.Fit → T.Fit → r.Fit →
  0 < a.val → 0 < T.val → T.val ≤ L.val → 0 < r.val → r.val < W.val →
  let peg := (Solid.block (vec 0 0 0) (vec a a L)).regular
  let plate := (boredPlate W T r).regular
  let hole := (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular
  (a.val ^ 2 ≤ 2 * r.val ^ 2 → ∃ g, StandsThrough g L.val T.val peg plate hole ∧
    ∀ z : ℝ, Disjoint (interior ((fun x => g x + EuclideanSpace.single 2 z) '' peg)) (interior plate)) ∧
  ((∃ g, StandsThrough g L.val T.val peg plate hole) → a.val ^ 2 ≤ 2 * r.val ^ 2)

/-- **A round peg in a square hole.** A round peg of radius `r`, at least as long as the plate is thick, and a square hole that
is `2 * b` wide. If `r ≤ b`, the peg can stand lengthwise through the hole, and can be pushed along the axis without ever overlapping
the plate. If the peg is larger, it stands lengthwise through the hole in no position, at no angle. (A short one may still pass on
its side: `roundPegStraight`.) -/
def roundPegSquareHole : Prop := ∀ (r L W T b : Surd), r.Fit → L.Fit → W.Fit → T.Fit → b.Fit →
  0 < r.val → 0 < T.val → T.val ≤ L.val → 0 < b.val → b.val < W.val →
  let peg := (Solid.cylinder (vec 0 0 0) (vec 0 0 L) r).regular
  let plate := (windowPlate W T b).regular
  let hole := (Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular
  (r.val ≤ b.val → ∃ g, StandsThrough g L.val T.val peg plate hole ∧
    ∀ z : ℝ, Disjoint (interior ((fun x => g x + EuclideanSpace.single 2 z) '' peg)) (interior plate)) ∧
  ((∃ g, StandsThrough g L.val T.val peg plate hole) → r.val ≤ b.val)

/-- **Which square pegs slide straight through a round hole.** A peg with a square section of side `a`, of any length `L`, and a hole of
radius `r`. There is a position from which the peg slides straight through just when the diagonal of its square end or that of
one of its long sides is at most the diameter of the hole: it slides through upright or laid on its side, or from no position. -/
def squarePegStraight : Prop := ∀ (a L W T r : Surd), a.Fit → L.Fit → W.Fit → T.Fit → r.Fit →
  0 < a.val → 0 < L.val → 0 < T.val → 0 < r.val → r.val < W.val →
  let peg := (Solid.block (vec 0 0 0) (vec a a L)).regular
  let plate := (boredPlate W T r).regular
  let hole := (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular
  (∃ g, SlidesThrough g T.val peg plate hole) ↔ a.val ^ 2 ≤ 2 * r.val ^ 2 ∨ a.val ^ 2 + L.val ^ 2 ≤ (2 * r.val) ^ 2

/-- **Which round pegs slide straight through a square hole.** A round peg of radius `r`, of any length `L`, and a square hole that is
`2 * b` wide. There is a position from which the peg slides straight through just when `r ≤ b` or `2 r + L ≤ 2 √2 b`. The first is the
peg upright. The second is the peg laid on its side along a diagonal of the hole: `2 √2 b` is that diagonal, and a rectangle with the
sides `2 r` and `L` that lies along it needs a diagonal of `2 r + L`. -/
def roundPegStraight : Prop := ∀ (r L W T b : Surd), r.Fit → L.Fit → W.Fit → T.Fit → b.Fit →
  0 < r.val → 0 < L.val → 0 < T.val → 0 < b.val → b.val < W.val →
  let peg := (Solid.cylinder (vec 0 0 0) (vec 0 0 L) r).regular
  let plate := (windowPlate W T b).regular
  let hole := (Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular
  (∃ g, SlidesThrough g T.val peg plate hole) ↔ r.val ≤ b.val ∨ 2 * r.val + L.val ≤ 2 * √2 * b.val

/-- The peg `P` *goes through* a hole of the plate `Q`, which lies from the height 0 to the height `T`, *by a motion*: there is a rigid motion
`g t` for each time `t` from 0 to 1, continuous in the time and the place together, such that

* at the time 0 all of the peg is on or above the upper side of the plate, and at the time 1 all of it is on or below the lower side;
* at no time do the peg and the plate overlap (they may touch);
* whenever some of the peg is between the two sides, some point of it there is in `H`, which is what was cut out of the plate, so that the
  peg does not pass beside the plate.

The peg may turn, tilt and move sideways on the way, and go back and forth. -/
def MovesThrough (T : ℝ) (P Q H : Set Space) : Prop :=
  ∃ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space), Continuous (fun q : unitInterval × Space => g q.1 q.2) ∧
    (∀ x ∈ P, T ≤ g 0 x 2) ∧ (∀ x ∈ P, g 1 x 2 ≤ 0) ∧ (∀ t, Disjoint (interior (g t '' P)) (interior Q)) ∧
    ∀ t, (∃ x ∈ P, g t x 2 ∈ Ioo 0 T) → ∃ x ∈ P, g t x 2 ∈ Ioo 0 T ∧ g t x ∈ H

/-- **No motion takes a square peg that is too large through a round hole.** A peg with a square section of side `a` and the length `L`, and a
hole of radius `r`. If the diagonal of the square end or that of a long side is at most the diameter of the hole, some motion takes the peg
through, whatever its length. If the peg is at least as long as it is wide, a motion takes it through only if the diagonal of the square
end is at most the diameter of the hole. -/
def squarePegMotion : Prop := ∀ (a L W T r : Surd), a.Fit → L.Fit → W.Fit → T.Fit → r.Fit →
  0 < a.val → 0 < L.val → 0 < T.val → 0 < r.val → r.val < W.val →
  let peg := (Solid.block (vec 0 0 0) (vec a a L)).regular
  let plate := (boredPlate W T r).regular
  let hole := (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular
  (a.val ^ 2 ≤ 2 * r.val ^ 2 ∨ a.val ^ 2 + L.val ^ 2 ≤ (2 * r.val) ^ 2 → MovesThrough T.val peg plate hole) ∧
    (a.val ≤ L.val → (MovesThrough T.val peg plate hole ↔ a.val ^ 2 ≤ 2 * r.val ^ 2))

/-- **No motion takes a round peg that is too large through a square hole.** A round peg of radius `r` and length `L`, and a square hole that is
`2 * b` wide. If `r ≤ b` or `2 r + L ≤ 2 √2 b`, some motion takes the peg through, whatever its length. If the peg is at least as long as
it is wide, a motion takes it through only if its diameter is at most the side of the hole. -/
def roundPegMotion : Prop := ∀ (r L W T b : Surd), r.Fit → L.Fit → W.Fit → T.Fit → b.Fit →
  0 < r.val → 0 < L.val → 0 < T.val → 0 < b.val → b.val < W.val →
  let peg := (Solid.cylinder (vec 0 0 0) (vec 0 0 L) r).regular
  let plate := (windowPlate W T b).regular
  let hole := (Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular
  (r.val ≤ b.val ∨ 2 * r.val + L.val ≤ 2 * √2 * b.val → MovesThrough T.val peg plate hole) ∧
    (2 * r.val ≤ L.val → (MovesThrough T.val peg plate hole ↔ r.val ≤ b.val))

/-! ### Linked rings -/

/-- There is a plane with the set `A` on one side and the set `B` on the other. Both may touch the plane. -/
def Separated (A B : Set Space) : Prop := ∃ (n : Space) (d : ℝ), n ≠ 0 ∧ (∀ x ∈ A, ⟪n, x⟫ ≤ d) ∧ ∀ x ∈ B, d ≤ ⟪n, x⟫

/-- **A chain link cannot be taken off.** Two equal round rings, each a tube of radius `r` about a circle of radius `R`, with
`2 * r ≤ R`. The first lies in the plane of x and y about the origin. The second begins in the plane of x and z, with its centre
at `(R, 0, 0)`, so that each ring goes through the hole of the other; there the two do not overlap. The first is held still.
The second is moved by any rigid motion `g t` that depends continuously on the time `t` from 0 to 1, and at no time overlaps the
first (they may touch). Then at no time is there a plane between the two rings. -/
def chainLink : Prop := ∀ (R r : Surd), R.Fit → r.Fit → 0 < r.val → 2 * r.val ≤ R.val →
  let first := (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular
  let second := (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular
  Disjoint (interior first) (interior second) ∧
    ∀ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space), Continuous (fun q : unitInterval × Space => g q.1 q.2) →
      (∀ x, g 0 x = x) → (∀ t, Disjoint (interior first) (interior (g t '' second))) →
      ∀ t, ¬ Separated first (g t '' second)

/-- The circle of radius `R'` about `c'` square to `a'` crosses the plane of the circle of radius `R` about `c` square to `a` in a
point inside that circle and in a point outside it. -/
def Hooked (c a : Space) (R : ℝ) (c' a' : Space) (R' : ℝ) : Prop :=
  ∃ x ∈ sphere c' R' ∩ {x | ⟪x - c', a'⟫ = 0}, ∃ y ∈ sphere c' R' ∩ {x | ⟪x - c', a'⟫ = 0},
    ⟪x - c, a⟫ = 0 ∧ ⟪y - c, a⟫ = 0 ∧ dist x c < R ∧ R < dist y c

/-- **Two linked rings of any sizes, in any linked position.** The centre circle of the second ring crosses the plane of the first
one inside that of the first and outside it. The first is held still. The second is moved and may be bent, stretched or
squeezed: `f t` is any map that depends continuously on the place and the time and is the identity at the time 0. At no time does it
touch the first ring. Then at no time is there a plane between the two. -/
def hookedRings : Prop := ∀ (c a c' a' : P3) (R r R' r' : Surd), c.Fit → a.Fit → c'.Fit → a'.Fit →
  R.Fit → r.Fit → R'.Fit → r'.Fit → a.toSpace ≠ 0 → a'.toSpace ≠ 0 → 0 < R.val → 0 < r.val → 0 < R'.val → 0 < r'.val →
  Hooked c.toSpace a.toSpace R.val c'.toSpace a'.toSpace R'.val →
  let first := (Solid.ring c a R r).regular
  let second := (Solid.ring c' a' R' r').regular
  ∀ f : unitInterval → Space → Space, Continuous (fun q : unitInterval × Space => f q.1 q.2) → (∀ x, f 0 x = x) →
    (∀ t, Disjoint first (f t '' second)) → ∀ t, ¬ Separated first (f t '' second)

/-! ### Sizes within a tolerance -/

/-- A round shaft of diameter `d` and length `L` about the z axis, whose lower end is at the height `z`. The numbers are any real
numbers. -/
def shaft (d L z : ℝ) : Set Space := {x | x 0 ^ 2 + x 1 ^ 2 ≤ (d / 2) ^ 2 ∧ x 2 ∈ Icc z (z + L)}

/-- A square plate, `2 * W` wide and `T` thick, from the height 0 up, with a round hole of diameter `d` through its middle. The
numbers are any real numbers. -/
def holed (W T d : ℝ) : Set Space :=
  {x | |x 0| ≤ W ∧ |x 1| ≤ W ∧ x 2 ∈ Icc 0 T ∧ (d / 2) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2}

/-- The sets `shaft` and `holed` are the solids that the kernel makes for these sizes. -/
def sizedParts : Prop :=
  (∀ (d L z : Surd), d.Fit → L.Fit → z.Fit → 0 < d.val → 0 < L.val →
    (Solid.cylinder (vec 0 0 z) (vec 0 0 (z + L)) (d * .ofRat (1 / 2))).regular = shaft d.val L.val z.val) ∧
  ∀ (W T d : Surd), W.Fit → T.Fit → d.Fit → 0 < T.val → 0 < d.val → d.val / 2 < W.val →
    (boredPlate W T (d * .ofRat (1 / 2))).regular = holed W.val T.val d.val

/-- **A fit for every size within the tolerances.** The diameter of the shaft is any real number from `s₀` to `s₁`, that of the
hole any real number from `b₀` to `b₁`. The largest shaft is by `2 * g` or more thinner than the smallest hole just when, for
all these sizes and however far the shaft is pushed in, shaft and plate do not overlap and every point of the shaft is
at least `g` from every point of the plate. (The shaft is on the axis of the hole. Only sizes vary: both parts are round and
straight.) -/
def fitWithinTolerance : Prop := ∀ s₀ s₁ b₀ b₁ g L W T : ℝ, 0 < s₀ → s₀ ≤ s₁ → 0 < b₀ → b₀ ≤ b₁ → 0 ≤ g → 0 < L → 0 < T →
  b₁ / 2 < W →
  (s₁ + 2 * g ≤ b₀ ↔ ∀ s ∈ Icc s₀ s₁, ∀ b ∈ Icc b₀ b₁, ∀ z : ℝ,
    Disjoint (interior (shaft s L z)) (interior (holed W T b)) ∧ ∀ x ∈ shaft s L z, ∀ y ∈ holed W T b, g ≤ dist x y)

end Assembly

end LeanKernel
