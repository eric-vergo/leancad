import Mathlib.Geometry.Euclidean.Volume.Measure
import LeanKernel
import Proofs.Bounds
import Proofs.Closed
import Proofs.Fillet
import Proofs.Space

/-!
# What each operation must do

In this file we state, for each operation of the kernel, what its result must be, in terms of point sets in space and
nothing of how the kernel computes it. Together these statements are the definition of a correct kernel: an
optimization that changes what an operation gives breaks the proof of its statement, and does not build.

Each statement is a `Prop`, not yet a theorem. One is proved by a theorem of that type, named after it with `_holds`,
such as `theorem Spec.block_holds : Spec.block`. A statement with no such theorem is a goal, so that the axiom check
still means that everything stated as a theorem is proved.

The kernel's operations are partial: where one refuses, nothing is claimed. So each statement reads "if the operation
gives a solid, it is this one". Inputs are taken where their numbers are fit (`Solid.Fit`, `V3.Fit`): no square root of
a negative number.

The operations follow a small vocabulary of commands, as in modelling languages made for agents: primitives, profiles,
Booleans, placement, offsets, edge and face features, and queries.

## Primitives

* `Spec.block`, `Spec.ball`, `Spec.cylinder`, `Spec.frustum`, `Spec.ring`.

## Profiles

These are about the regularized point set (`Solid.regular`), the closure of the interior of the point set. A cap that
an arc cuts out of a part takes its curved side with it, so the point set itself can lack points of the outline.

* `Spec.extrude`: a closed outline of points, extruded.
* `Spec.revolve`: such an outline in `(ρ, z)`, turned a full turn about the z axis.
* `Spec.extrudePathRegular`: an outline of lines, arcs and conics, extruded.
* `Spec.revolvePathRegular`: such an outline in `(ρ, z)`, turned a full turn about the z axis.
* `Spec.extrudePath`, `Spec.revolvePath`: the last two about the point set itself. They are false
  (`Proofs/ProfilesRefuted.lean`).
* `Spec.extrudeSimple`, `Spec.revolveSimple`, `Spec.extrudePathSimple`, `Spec.revolvePathSimple`: an outline these
  accept, read as the kernel reads it, is a simple closed curve (`Spec.SimplyClosed`).

## Booleans

A recipe's point set is the union, intersection or difference of its parts' (`Solid.body`), by definition. So
union, cut and intersect have no statement of their own: what they must do is what the queries below must do on any
recipe, and so on every Boolean.

## Placement

* `Spec.placed`: moved, turned, mirrored and scaled solids are the images of the solid.

## Offsets

* `Spec.grown`: the points within `t` of the solid.
* `Spec.hollowed`: shell; the points of the solid within `t` of its boundary.
* `Spec.wrapped`: the points outside the solid within `t` of its boundary.

The last two are about a shell with no face left open. One with open faces is stated for a block only, in
`Proofs/Features.lean`, and is open for other solids.

## Features

These are first stated where the answer has one meaning that everyone agrees on: a straight edge between two flat
faces, and a convex solid of flat faces. How a round or a bevel ends where it meets other faces is not stated yet.

* `Spec.filleted`: along a straight edge between two flat faces, what a rolling ball leaves.
* `Spec.bevelled`: along a straight edge between two flat faces, the cut through the two lines at the distances given.
* `Spec.chamferAll`: a convex solid with every edge cut back by the same distance along both faces, the corners left
  as the cuts meet (issue #1's mitred chamfer).
* `Spec.drafted`: the chosen faces of a convex solid of flat faces, tilted about where they cross a plane.

## Angles

* `Spec.rooted`: the exact cosine and sine that `rooted` gives an angle in degrees are its cosine and sine.

## Queries

* `Spec.volume`: the volume of a report that is not marked approximate is the volume of the solid's regularized point
  set.
* `Spec.volumeChecked`: for a recipe whose boxes hold its parts, a volume within the bounds of `Solid.volumeBetween`,
  whatever the mark, is wrong by no more than the bounds are apart.
* `Spec.area`: the area of a report that is not marked approximate is the area of the boundary of the solid's
  regularized point set.
* `Spec.boundedPoints` (`Proofs/BoundedPoints.lean`): a fit recipe of proper surfaces that lies in its boxes and passes the
  kernel's test of an end (`Solid.bounded`) is bounded.
* `Spec.boxedBounded`, `Spec.boxedExtentBounded`: a part that `Solid.boxed` gives a box passes the test of an end of its
  sides.

The first three are stated in Euclidean space (`Proofs/Space.lean`), for recipes that are fit, proper and inside their
boxes, and the first and the third for bounded ones. `Proofs/Bare.lean` proves that these two say no more than their
cases for the mark `exact`. The kernel builds a boundary only with boxes that it shows to hold the parts (`Solid.owned`), and cutting the parts to those changes
no point of a proper recipe (`Solid.cut_owned` in `Proofs/Own.lean`). `Proofs/Refuted.lean` has recipes that do not meet the conditions, and what the kernel does with them. The kernel refuses a recipe that does not pass its test of an end, such as a half-space (`Refuted.half_refused`), and every recipe it reports on
passes it (`Solid.bounded_of_report`). `Spec.boundedPoints` is proved (`Spec.boundedPoints_holds` in `Proofs/Infinity.lean`), so the condition that the
recipe is bounded follows from the others, among them that it lies in its boxes, for every recipe the kernel reports on.

`Spec.volumeChecked` is proved, in `Proofs/Falsify.lean`. `Spec.volume` and `Spec.area` are goals: nothing here shows
that the kernel meets them for every recipe. What is missing is a proof about the code that builds and measures a
boundary (`Brep.make`, `Brep.measure`). `Proofs/Falsify.lean` gives programs that look for a report that contradicts
`Spec.volume`, with proofs that such a report refutes it. For Boolean combinations of blocks with rational corners,
`Proofs/Blocks.lean` has as a goal that the kernel always reports the volume (`Spec.blocksReport`), and proves a check
that shows it for one recipe at a time.

## Not stated yet

* What the loops of a face of `Brep.make` enclose on a curved surface. Two statements about the faces are made in
  `Proofs/Meaning.lean`: that they are the boundary of the regularized point set by surface and side
  (`Spec.boundaryFaces`), and that the loops of flat faces bound them (`Spec.flatFaces`). Both are goals, proved for
  the unit block only.
* Rounds and bevels on curved faces, where they end, and where they meet at a corner.
* Lofts, sweeps and threads.
* A STEP file written and read back is the same solid.

## Tags

specification, correctness, CSG, B-rep
-/

open MeasureTheory Set

namespace LeanKernel.Spec

/-! ### Points, in space and in the plane -/

/-- A point of the kernel as a point of space. -/
noncomputable def pt (p : P3) : R3 := ![p.x.val, p.y.val, p.z.val]

/-- A point of the kernel's plane. -/
noncomputable def pt2 (p : Solid.P2) : ℝ × ℝ := (p.1.val, p.2.val)

def dot (x y : R3) : ℝ := ∑ i, x i * y i

def cross (x y : R3) : R3 := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The square of the distance between two points. -/
def dist2 (x y : R3) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Space with the distance of the Euclidean norm, in which rounds and areas are measured. -/
noncomputable def euclid (x : R3) : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm x

/-- The points of space within `t` of a set. -/
def near (t : ℝ) (K : Set R3) : Set R3 := {x | ∃ y ∈ K, dist2 x y ≤ t ^ 2}

/-! ### Primitives -/

/-- `block lo hi` is the points between the two corners, its faces included. -/
def block : Prop := ∀ lo hi : P3, lo.Fit → hi.Fit → lo.x.val ≤ hi.x.val → lo.y.val ≤ hi.y.val → lo.z.val ≤ hi.z.val →
  (Solid.block lo hi).no = none → (Solid.block lo hi).body = {x | ∀ i, pt lo i ≤ x i ∧ x i ≤ pt hi i}

/-- `ball c r` is the points at most `r` from `c`. -/
def ball : Prop := ∀ (c : P3) (r : Surd), c.Fit → r.Fit → (Solid.ball c r).no = none →
  (Solid.ball c r).body = {x | dist2 x (pt c) ≤ r.val ^ 2}

/-- `frustum p q r s` is the points whose foot on the line from `p` to `q` lies between them, at a fraction `t` of the
way, and that are at most `r + t (s - r)` from that foot. -/
def frustum : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit → 0 ≤ r.val → 0 ≤ s.val →
  (Solid.frustum p q r s).no = none →
  (Solid.frustum p q r s).body = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    dot (x - pt p - t • (pt q - pt p)) (pt q - pt p) = 0 ∧
    dist2 x (pt p + t • (pt q - pt p)) ≤ (r.val + t * (s.val - r.val)) ^ 2}

/-- `cylinder p q r` is the frustum of one radius. -/
def cylinder : Prop := ∀ (p q : P3) (r : Surd), p.Fit → q.Fit → r.Fit → (Solid.cylinder p q r).no = none →
  (Solid.cylinder p q r).body = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    dot (x - pt p - t • (pt q - pt p)) (pt q - pt p) = 0 ∧ dist2 x (pt p + t • (pt q - pt p)) ≤ r.val ^ 2}

/-- `ring c a R r` is the points at most `r` from the circle of radius `R` about the axis `a` through `c`. -/
def ring : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit → 0 < R.val →
  (Solid.ring c a R r).no = none →
  (Solid.ring c a R r).body = {x | ∃ u : R3, dot u (pt a) = 0 ∧ dot u u = 1 ∧ dist2 x (pt c + R.val • u) ≤ r.val ^ 2}

/-! ### Outlines -/

/-- The turn of the plane by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- The points of a leg from `a`: a segment; an arc about a centre, counter-clockwise or not, turning less than a whole
turn or a whole turn back to `a`; or a rational quadratic arc through a pole with the weight whose square is `w2`. -/
noncomputable def legPoints (a : ℝ × ℝ) : Solid.Leg → Set (ℝ × ℝ)
  | .to b => segment ℝ a (pt2 b)
  | .arc c ccw b => let c := pt2 c; let s : ℝ := if ccw then 1 else -1
    {x | ∃ Θ ∈ Ioc (0 : ℝ) (2 * Real.pi), c + rot (s * Θ) (a - c) = pt2 b ∧
      ∃ θ ∈ Icc (0 : ℝ) Θ, x = c + rot (s * θ) (a - c)}
  | .bend pole w2 b => let w := Real.sqrt w2.val
    {x | ∃ t ∈ Icc (0 : ℝ) 1, x = (((1 - t) ^ 2 + 2 * t * (1 - t) * w + t ^ 2)⁻¹) •
      ((1 - t) ^ 2 • a + (2 * t * (1 - t) * w) • pt2 pole + t ^ 2 • pt2 b)}

/-- The pieces of a closed outline: each leg from where the one before stops, the first from `start`. -/
noncomputable def pieces (start : Solid.P2) (legs : List Solid.Leg) : List (Set (ℝ × ℝ)) :=
  ((start :: legs.map Solid.Leg.stop).zip legs).map fun (a, l) => legPoints (pt2 a) l

/-- An outline is simple in the weak sense of `Spec.extrudePath` and `Spec.revolvePath`: its last leg stops at its
start, written with the same numbers, and each point that two of its pieces share is an end of both.

That is all it says. It admits a leg of no length, whose piece is one point, so an outline that gives a corner twice;
and it admits two pieces that do not follow each other and meet at an end of both, so an outline that touches itself at
a corner. It does not admit an outline that comes back to its start in other numbers of the same value.
`Spec.SimplyClosed` is the usual notion. -/
def Simple (start : Solid.P2) (legs : List Solid.Leg) : Prop :=
  let ends := ((start :: legs.map Solid.Leg.stop).zip (legs.map Solid.Leg.stop)).map fun (a, b) => ({pt2 a, pt2 b} : Set (ℝ × ℝ))
  legs.getLast?.map Solid.Leg.stop = some start ∧
  ∀ i j : ℕ, i < j → ∀ P ∈ (pieces start legs)[i]?, ∀ Q ∈ (pieces start legs)[j]?, ∀ e ∈ ends[i]?, ∀ f ∈ ends[j]?,
    P ∩ Q ⊆ e ∩ f

/-- An outline is a simple closed curve: its last leg stops at the point where the first starts, two legs that follow
each other share only the corner between them, and two others share no point. Points are compared, and not the numbers
they are written with.

What one leg does alone is not asked: an outline of one point satisfies this, and so do two whole circles that touch at
the start. The kernel refuses both, any leg that is not a curve of its kind (`Solid.Leg.unfit`), and an arc that ends
where it starts among other legs (`Solid.Leg.notSimple`). It leaves out a straight leg of no length
(`Solid.Leg.pieces`). -/
def SimplyClosed (start : Solid.P2) (legs : List Solid.Leg) : Prop :=
  legs.getLast?.map (fun l => pt2 l.stop) = some (pt2 start) ∧
  ∀ i j : ℕ, i < j → ∀ P ∈ (pieces start legs)[i]?, ∀ Q ∈ (pieces start legs)[j]?, ∀ z ∈ P ∩ Q,
    j = i + 1 ∧ (legs[i]?.map fun l => pt2 l.stop) = some z ∨ i = 0 ∧ j + 1 = legs.length ∧ z = pt2 start

/-- The region an outline encloses: with its edge, the points off the outline that it cuts off from far away. -/
def region (start : Solid.P2) (legs : List Solid.Leg) : Set (ℝ × ℝ) :=
  let curve := ⋃ P ∈ pieces start legs, P
  closure {x | x ∉ curve ∧ Bornology.IsBounded (connectedComponentIn curveᶜ x)}

/-- The numbers of a leg are fit: its point, and its centre, or its pole and weight. -/
def legFit : Solid.Leg → Prop
  | .to b => b.1.Fit ∧ b.2.Fit
  | .arc c _ b => c.1.Fit ∧ c.2.Fit ∧ b.1.Fit ∧ b.2.Fit
  | .bend p w2 b => p.1.Fit ∧ p.2.Fit ∧ w2.Fit ∧ b.1.Fit ∧ b.2.Fit

/-- An outline that `extrudePath` accepts is a simple closed curve, read as the kernel reads it (`Solid.Leg.pieces`):
with each straight leg of no length left out, and a straight leg back to its start added where it stops elsewhere. This
is a goal: it is not proved. -/
def extrudePathSimple : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), start.1.Fit →
  start.2.Fit → (∀ l ∈ legs, legFit l) → (Solid.extrudePath start legs lo hi).no = none →
  SimplyClosed start ((Solid.Leg.pieces start legs).map Prod.snd)

/-- An outline that `revolvePath` accepts is a simple closed curve, read as the kernel reads it (`Solid.Leg.pieces`).
This is a goal: it is not proved. -/
def revolvePathSimple : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid), start.1.Fit →
  start.2.Fit → (∀ l ∈ legs, legFit l) → Solid.revolvePath start legs = .ok s → s.no = none →
  SimplyClosed start ((Solid.Leg.pieces start legs).map Prod.snd)

/-- An outline of points that `extrude` accepts is a simple closed curve, read as the kernel reads it (`Solid.tidied`):
with each point that repeats the one before it left out, and its last point joined to its first. -/
def extrudeSimple : Prop := ∀ (outline : List Solid.P2) (lo hi : Surd) (p : Solid.P2) (rest : List Solid.P2),
  (∀ q ∈ outline, q.1.Fit ∧ q.2.Fit) → (Solid.extrude outline lo hi).no = none → Solid.tidied outline = p :: rest →
  SimplyClosed p (rest.map .to ++ [.to p])

/-- An outline of points that `revolve` accepts is a simple closed curve, read as the kernel reads it
(`Solid.tidied`). -/
def revolveSimple : Prop := ∀ (outline : List Solid.P2) (p : Solid.P2) (rest : List Solid.P2),
  (∀ q ∈ outline, q.1.Fit ∧ q.2.Fit) → (Solid.revolve outline).no = none → Solid.tidied outline = p :: rest →
  SimplyClosed p (rest.map .to ++ [.to p])

/-! ### Profiles -/

/-- `extrude outline lo hi`, for the outline through the points `p :: rest` with its last point joined to its first: the
regularized point set is the points over the region that the outline encloses, between the two heights. Where the
kernel refuses, as it does an outline that is not simple, nothing is claimed. A point may repeat the one before it,
and the outline may go round either way. -/
def extrude : Prop := ∀ (p : Solid.P2) (rest : List Solid.P2) (lo hi : Surd), (∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) →
  lo.Fit → hi.Fit → (Solid.extrude (p :: rest) lo hi).no = none →
  (Solid.extrude (p :: rest) lo hi).regular =
    {x : Space | (x 0, x 1) ∈ region p (rest.map .to ++ [.to p]) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val}

/-- `revolve outline`, for the outline through the points `p :: rest`, each a distance `ρ` from the z axis and a height,
with its last point joined to its first: the regularized point set is the points whose distance from the axis, with
their height, is in the region that the outline encloses. Where the kernel refuses, as it does an outline that is not
simple or that reaches past the axis, nothing is claimed. -/
def revolve : Prop := ∀ (p : Solid.P2) (rest : List Solid.P2), (∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) →
  (Solid.revolve (p :: rest)).no = none →
  (Solid.revolve (p :: rest)).regular =
    {x : Space | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region p (rest.map .to ++ [.to p])}

/-- `extrudePath start legs lo hi`: the regularized point set is the points over the region that the outline encloses,
between the two heights. The kernel joins the last leg to the start by a straight leg where it stops elsewhere. The
statement adds that leg always: where the last leg stops at the start it is one point of the outline.

This is a goal: it is not proved. It needs of the kernel that the convex parts it takes for the outline make up the
polygon of the outline's corners (`Solid.cutWhole`). That polygon can touch itself where the outline does not, as where
a corner lies on the chord of an arc, and where a part is left out a piece of the solid is missing. -/
def extrudePathRegular : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), start.1.Fit →
  start.2.Fit → (∀ l ∈ legs, legFit l) → lo.Fit → hi.Fit → (Solid.extrudePath start legs lo hi).no = none →
  (Solid.extrudePath start legs lo hi).regular =
    {x : Space | (x 0, x 1) ∈ region start (legs ++ [.to start]) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val}

/-- `revolvePath start legs`: the regularized point set is the points whose distance from the z axis, with their
height, is in the region that the outline encloses, joined to its start by a straight leg.

This is a goal: it is not proved. It needs of the kernel what `Spec.extrudePathRegular` needs, and that the solid of a
side that is a hyperbola holds no point inside the hyperbola's other sheet. -/
def revolvePathRegular : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid), start.1.Fit →
  start.2.Fit → (∀ l ∈ legs, legFit l) → Solid.revolvePath start legs = .ok s →
  s.regular = {x : Space | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region start (legs ++ [.to start])}

/-- `extrudePath start legs lo hi` is the points over the region of a simple outline, between the two heights.

This is false (`Refuted.not_extrudePath` in `Proofs/ProfilesRefuted.lean`): it is about the point set and not the
regularized one. Where an arc bulges into the outline the kernel takes a cap away, and with a cap goes its boundary, so
the points of the arc are in the region and not in the point set. `Spec.extrudePathRegular` is about the
regularized one. -/
def extrudePath : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), lo.Fit → hi.Fit →
  Simple start legs → lo.val < hi.val → (Solid.extrudePath start legs lo hi).no = none →
  (Solid.extrudePath start legs lo hi).body = {x | (x 0, x 1) ∈ region start legs ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val}

/-- `revolvePath start legs` is the points whose distance from the z axis, with their height, is in the region of a
simple outline where `ρ ≥ 0`.

This is false (`Refuted.not_revolvePath` in `Proofs/ProfilesRefuted.lean`), as `Spec.extrudePath` is and for the same
reason. `Spec.revolvePathRegular` is about the regularized point set. -/
def revolvePath : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid),
  Simple start legs → Solid.revolvePath start legs = .ok s →
  s.body = {x | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region start legs}

/-! ### Placement -/

/-- `s.placed o i j k`, with `i`, `j` and `k` of one length and square to each other, is the image of `s` by
`x ↦ o + x₀ i + x₁ j + x₂ k`. -/
def placed : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' → s'.body = (fun x => pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k) '' s.body

/-! ### Offsets -/

/-- A set less its sheets, lines and points that stand alone: the closure of its interior. -/
def solidPart (A : Set R3) : Set R3 := closure (interior A)

/-- `s.grown t` is the points within `t` of `s`. A recipe can have a sheet of points, as two blocks that only touch have
in common, and the kernel's boundary has no face there. So this is about what `s` has besides sheets, and the points of
`s.grown t` can have such a sheet where `s` has it (`Refuted.not_grownPoints`). -/
def grown : Prop := ∀ (s s' : Solid) (t : Surd), s.Fit → t.Fit → 0 < t.val →
  s.grown t = .ok s' → solidPart s'.body = near t.val (solidPart s.body)

/-- `s.hollowed t` with no face left open is the points of `s` within `t` of its boundary.

With a face left open this is stated for a block only (`Spec.hollowedBlock`), and what it is for other solids is open.
It is not the points within `t` of the other faces (`Refuted.not_hollowedOpen`). -/
def hollowed : Prop := ∀ (s s' : Solid) (t : Surd), s.Fit → t.Fit → 0 < t.val →
  s.hollowed t (fun _ => false) = .ok s' →
  solidPart s'.body = solidPart (s.body ∩ near t.val (frontier (solidPart s.body)))

/-- `s.wrapped t` with no face left open is the points outside `s` within `t` of its boundary.

With a face left open this is stated for a block only (`Spec.wrappedBlock`), and what it is for other solids is open.
It is not the points within `t` of the other faces (`Refuted.not_wrappedOpen`). -/
def wrapped : Prop := ∀ (s s' : Solid) (t : Surd), s.Fit → t.Fit → 0 < t.val →
  s.wrapped t (fun _ => false) = .ok s' →
  solidPart s'.body = solidPart (near t.val (frontier (solidPart s.body)) \ s.body)

/-! ### Features along a straight edge between two flat faces -/

/-- The solid between the two planes `n₁ · x = d₁` and `n₂ · x = d₂` near the segment from `p` to `q`, where they
cross: their intersection where the edge is convex, their union where it is concave. -/
def wedge (n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) : Set R3 :=
  if convex then {x | dot n₁ x ≤ d₁ ∧ dot n₂ x ≤ d₂} else {x | dot n₁ x ≤ d₁ ∨ dot n₂ x ≤ d₂}

/-- The points between the planes square to the segment from `p` to `q` through its two ends. -/
def slab (p q : R3) : Set R3 := {x | 0 ≤ dot (x - p) (q - p) ∧ dot (x - p) (q - p) ≤ dot (q - p) (q - p)}

/-- The segment from `p` to `q` is an edge of `s` between the two planes: near every point of it between its ends, `s`
is the wedge. -/
def Edge (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) : Prop :=
  p ≠ q ∧ cross n₁ n₂ ≠ 0 ∧ dot n₁ p = d₁ ∧ dot n₂ p = d₂ ∧ dot n₁ q = d₁ ∧ dot n₂ q = d₂ ∧
  ∀ m ∈ openSegment ℝ p q, ∃ ε > 0, ∀ x, dist2 x m < ε ^ 2 → (x ∈ s.body ↔ x ∈ wedge n₁ n₂ d₁ d₂ convex)

/-- `KeepsTo s p q n₁ n₂ d₁ d₂ convex C` holds when the change `C` along the edge from `p` to `q` keeps to the edge's own
two faces, between the planes square to the edge at its ends. Where `C` meets the planes of the faces, `s` has its
surface there if the edge is concave: the faces are as wide as the change, and end no sooner than the edge does. If it is
convex, `s` can have ended there, but it does not go on above the face, as it does beyond a step or below the foot of a
post that stands on a slope. -/
def KeepsTo (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) (C : Set R3) : Prop :=
  ∀ x ∈ slab p q ∩ closure C, dot n₁ x = d₁ ∨ dot n₂ x = d₂ →
    if convex then x ∉ interior s.body else x ∈ frontier s.body

/-- `EndsPlain s e o W convex` holds when, near the end `e` of an edge between the faces of the wedge `W`, `s` does not
change along the edge past that end, which is in the direction `o`: a face square to the edge ends it there, or level
ground does. At a convex edge it is enough that all that `s` has there lies in the wedge, as under a slope, a ridge or a
ball. Otherwise the change can end before the edge does, or go on past it, at faces aslant to the edge: a post on a slope
keeps the ground at its foot whole, and a fill between slanting ends goes no further than they do. -/
def EndsPlain (s : Solid) (e o : R3) (W : Set R3) (convex : Bool) : Prop :=
  ∃ ε > 0, let past := {x | dist2 x e < ε ^ 2 ∧ 0 < dot (x - e) o}
    (∀ x ∈ past, ∀ y ∈ past, cross (y - x) o = 0 → (x ∈ s.body ↔ y ∈ s.body)) ∨
      (convex = true ∧ s.body ∩ past ⊆ W)

/-- `s.filleted pick r 2`, which follows no edge onward, where `pick` takes the middle of one straight edge between
two flat faces and nothing else, the edge ends plainly (`EndsPlain`) and the round keeps to those faces (`KeepsTo`),
is, between the planes square to the edge at its ends, `s` less what no ball of radius `r` in the wedge reaches, and
with what every ball of radius `r` outside it leaves: the round a rolling ball makes. Nothing is stated of a round
that rolls on past the edge's faces. -/
def filleted : Prop := ∀ (s s' : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ)
  (convex : Bool), s.Fit → r.Fit → Edge s p q n₁ n₂ d₁ d₂ convex → pt m = midpoint ℝ p q →
  (∀ x, pick x = true ↔ x = m) → s.filleted pick r 2 = .ok s' →
  let W := wedge n₁ n₂ d₁ d₂ convex
  let E := euclid ⁻¹' Fillet.rounded r.val (euclid '' W)
  let F := euclid ⁻¹' Fillet.filled r.val (euclid '' W)
  EndsPlain s p (p - q) W convex → EndsPlain s q (q - p) W convex →
  KeepsTo s p q n₁ n₂ d₁ d₂ convex ((W \ E) ∪ (F \ W)) →
  s'.body ∩ slab p q = ((s.body \ (W \ E)) ∪ (F \ W)) ∩ slab p q

/-- The unit vector in the first face, square to the edge and away from it, into the wedge. -/
noncomputable def into (n₁ n₂ : R3) : R3 :=
  let u := cross n₁ (cross n₁ n₂)
  let u := if dot n₂ u ≤ 0 then u else -u
  (Real.sqrt (dot u u))⁻¹ • u

/-- `s.bevelled pick first (.two d e)`, where `pick` takes the middle of one convex straight edge between two flat
faces and `first` the first face, the edge ends plainly (`EndsPlain`) and the chamfer keeps to those faces
(`KeepsTo`), is, between the planes square to the edge at its ends, `s` less the points of the wedge strictly on the
edge's side of the plane along the edge through the line `d` into the first face and the line `e` into the second. -/
def bevelled : Prop := ∀ (s s' : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3)
  (p q n₁ n₂ : R3) (d₁ d₂ : ℝ), s.Fit → d.Fit → e.Fit → 0 < d.val → 0 < e.val → Edge s p q n₁ n₂ d₁ d₂ true →
  pt m = midpoint ℝ p q → (∀ x, pick x = true ↔ x = m) →
  (∀ f ∈ Solid.surfsOf s, f.sideAt (V3.at_ p) = 0 → (first f = true ↔ ∀ x, f.sideAt (V3.at_ x) = 0 → dot n₁ x = d₁)) →
  s.bevelled pick first (.two d e) = .ok s' →
  let a := p + d.val • into n₁ n₂
  let b := p + e.val • into n₂ n₁
  let N := cross (b - a) (cross n₁ n₂)
  let W := wedge n₁ n₂ d₁ d₂ true
  let C := {x ∈ W | 0 < dot N (x - a) * dot N (p - a)}
  EndsPlain s p (p - q) W true → EndsPlain s q (q - p) W true →
  KeepsTo s p q n₁ n₂ d₁ d₂ true C → s'.body ∩ slab p q = (s.body \ C) ∩ slab p q

/-- What a mitred chamfer of the convex edge between `n₁ · x ≤ d₁` and `n₂ · x ≤ d₂` keeps: the side of the plane
through the lines at distance `e` into both faces, which in the faces' unit normals `uₖ = nₖ / |nₖ|` and offsets
`hₖ = dₖ / |nₖ|` is `(u₁ + u₂) · x ≤ h₁ + h₂ - e √(1 - (u₁ · u₂)²)`. -/
noncomputable def mitre (n₁ n₂ : R3) (d₁ d₂ e : ℝ) : Set R3 :=
  let a₁ := Real.sqrt (dot n₁ n₁)
  let a₂ := Real.sqrt (dot n₂ n₂)
  {x | dot (a₁⁻¹ • n₁ + a₂⁻¹ • n₂) x ≤ d₁ / a₁ + d₂ / a₂ - e * Real.sqrt (1 - (dot n₁ n₂ / (a₁ * a₂)) ^ 2)}

/-- `chamferAll s d false` is `s` cut back by `d` along both faces of every convex straight edge between two flat
faces, the cuts meeting as they fall at the corners. The kernel takes only convex solids, where these are all the
edges. -/
def chamferAll : Prop := ∀ (s t : Solid) (d : Surd), s.Fit → d.Fit → 0 < d.val →
  Solid.chamferAll s d false = .ok t →
  t.body = s.body ∩ {x | ∀ p q n₁ n₂ d₁ d₂, Edge s p q n₁ n₂ d₁ d₂ true → x ∈ mitre n₁ n₂ d₁ d₂ d.val}

/-! ### Faces drafted -/

/-- `s.drafted pick pull level cos sin`, for `s` the points within some planes `nᵢ · x ≤ dᵢ` square to `pull`, a unit
vector, is the same with each plane `pick` takes turned by the angle about its line on `pull · x = level`, so that it
leans inward as it rises along `pull`. -/
def drafted : Prop := ∀ (s s' : Solid) (pick : Surf → Bool) (pull : P3) (level cos sin : Surd)
  (planes : List (P3 × Surd)), s.Fit → pull.Fit → level.Fit → cos.Fit → sin.Fit →
  dot (pt pull) (pt pull) = 1 → cos.val ^ 2 + sin.val ^ 2 = 1 → 0 < cos.val →
  (∀ n ∈ planes, dot (pt n.1) (pt pull) = 0) →
  s.body = {x | ∀ n ∈ planes, dot (pt n.1) x ≤ n.2.val} →
  s.drafted pick pull level cos sin = .ok s' →
  s'.body = {x | ∀ n ∈ planes,
    let u := (Real.sqrt (dot (pt n.1) (pt n.1)))⁻¹ • pt n.1
    let d := n.2.val / Real.sqrt (dot (pt n.1) (pt n.1))
    if pick (.plane n.1 n.2) then dot (cos.val • u + sin.val • pt pull) x ≤ cos.val * d + sin.val * level.val
    else dot u x ≤ d}

/-! ### Angles -/

/-- `rooted a`, where it gives a pair `(c, s)`, gives the cosine and the sine of the angle of `a` degrees: `c` and `s`
take no square root of a negative number, and they denote the cosine and the sine of `a π / 180`. -/
def rooted : Prop := ∀ (a : ℚ) (c s : Surd), LeanKernel.rooted a = some (c, s) →
  c.Real ∧ s.Real ∧ c.val = Real.cos (a * Real.pi / 180) ∧ s.val = Real.sin (a * Real.pi / 180)

/-! ### Queries -/

/-- The volume of a report that is not marked approximate is the volume of the solid. Let the recipe `s` be fit, proper
(`Solid.Proper`), inside its boxes (`Solid.Boxed`) and bounded, and let the kernel's computation of its boundary and
measures, `s.report`, give the report `r` with the mark `exact` or `rounded`. Then the real number that the reported
volume denotes, `r.volume.val`, is not negative, and it is the Lebesgue measure of the regularized point set
`s.regular`, the closure of the interior of the point set.

The measure is an extended nonnegative real, so that an infinite volume is not read as zero. Where the kernel
refuses, as it does for a recipe with a refused part (`Solid.no_eq_none_of_report`), nothing is claimed. The
statement says nothing about a recipe with an offset ellipsoid, a plate, an eave, a bead, a turned conic or a turned
cubic: no surface of these kinds is proper. A surface of another kind is proper under the condition on its numbers
that `Surf.Proper` gives for its kind.

A report is marked `rounded` only for a note in the recipe, and its numbers are those of the recipe without its notes,
which is marked `exact` (`Solid.report_bare`). So the statement for the mark `exact` alone says as much
(`volume_iff_exact`). Of a report marked `approximate` nothing is claimed: floating point can have had a part in it, and
no bound on its error is known. `volumeChecked` says what comparing it with bounds shows.

This is a goal and not a description of the kernel: it is not proved, and `Proofs/Falsify.lean` has programs that look
for a recipe that contradicts it. It asks of the kernel that it takes a circle for one curve however a surface gives it.
A kernel that keeps a circle and an ellipse with two equal axes apart does not meet it. It counts the faces at such a
rim twice, and reports twice the volume, marked exact, for the round rod `rod := .ellipticCylinder 3 3 (-4) 4` written
as `rod ∩ (rod ∪ .ball (vec 0 0 0) 5)`. -/
def volume : Prop := ∀ (s : Solid) (r : Report), s.Fit → s.Proper → s.Boxed → Bornology.IsBounded s.points →
  s.report = .ok r → r.exactness ≠ .approximate →
    0 ≤ r.volume.val ∧ MeasureTheory.volume s.regular = ENNReal.ofReal r.volume.val

/-- A volume within the bounds of a recipe whose boxes hold its parts is wrong by no more than they are apart, whatever
the mark of the report. Let the recipe `s` be fit, proper (`Solid.Proper`) and inside its boxes (`Solid.Boxed`), let the
kernel give the report `r`, and let `s.volumeBetween n` give the bounds `lo` and `hi`. Where the real number that the
reported volume denotes lies between them, it differs from the volume of the regularized point set by at most `hi - lo`.

That it lies between them is a condition, and no statement here says that it is met. A report marked `approximate` can
rest on curves traced in floating point, no theorem says how far those are from the right ones, and Lean's proof checker
does not compute with floating point. So such a report can lie outside the bounds, and then it is wrong. One within the
bounds can still be wrong by as much as they are apart. Where a box does not hold its part, the bounds need not hold the
volume of the solid, and the comparison shows nothing. -/
def volumeChecked : Prop := ∀ (s : Solid) (r : Report) (n : ℕ) (lo hi : ℚ), s.Fit → s.Proper → s.Boxed →
  s.report = .ok r → s.volumeBetween n = some (lo, hi) → r.volume.val ∈ Set.Icc (lo : ℝ) hi →
    |r.volume.val - MeasureTheory.volume.real s.regular| ≤ hi - lo

/-- The area of a report that is not marked approximate is the area of the solid's boundary. Let the recipe `s` be fit,
proper (`Solid.Proper`), inside its boxes (`Solid.Boxed`) and bounded, and let the kernel's report `r` be marked `exact`
or `rounded` and hold an area `a`. Then the real number that `a` denotes is not negative, and it is the measure of the
boundary (`frontier`) of the regularized point set `s.regular` in the two-dimensional Hausdorff measure `μHE[2]`, which
Mathlib scales so that it is the area on a plane of Euclidean space.

The measure is an extended nonnegative real. Nothing is claimed where the kernel refuses or reports no area, about
a report marked `approximate`, for which no bound on the error is known, or about a recipe with a surface that is not
proper: an offset ellipsoid, a plate, an eave, a bead, a turned conic or a turned cubic, or a surface of another kind
whose numbers do not meet the condition of `Surf.Proper`. The statement for the mark `exact` alone says as much
(`area_iff_exact`).

This is a goal and not a description of the kernel: it is not proved. It asks of the kernel what `volume` asks of it
about circles, and the rod named there contradicts this statement too where the kernel does not do that. -/
def area : Prop := ∀ (s : Solid) (r : Report) (a : Val), s.Fit → s.Proper → s.Boxed → Bornology.IsBounded s.points →
  s.report = .ok r → r.exactness ≠ .approximate → r.area = some a →
    0 ≤ a.val ∧ μHE[2] (frontier s.regular) = ENNReal.ofReal a.val

/-- Where `Solid.boxed` gives a part a box, the sides it was given pass the kernel's test of an end
(`Solid.boundedBy`). -/
def boxedBounded : Prop := ∀ (sides l : List (Surf × Bool)) (b : Box),
  Solid.boxed sides = .ok (.prim l (some b)) → Solid.boundedBy sides = true

/-- Whatever `Solid.boxed` makes that has a box around it, with a mark on it or none, the sides it was given pass the
kernel's test of an end (`Solid.boundedBy`). It does not say that the box holds the part (`Solid.Boxed`). -/
def boxedExtentBounded : Prop := ∀ (sides : List (Surf × Bool)) (s : Solid),
  Solid.boxed sides = .ok s → s.extent.isSome → Solid.boundedBy sides = true

end LeanKernel.Spec
