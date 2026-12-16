# leancad

[![CI](https://github.com/netrondev/leancad/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/netrondev/leancad/actions/workflows/ci.yml?query=branch%3Amain)
[![brep-bench](https://netrondev.github.io/leancad/badges/leancad.svg)](https://netrondev.github.io/leancad/kernel.html?k=leancad)

leancad is an experimental boundary representation (B-rep) CAD kernel written in [Lean 4](https://lean-lang.org/).
It consists of a small exact kernel and a larger floating-point engine for what the exact kernel cannot represent.

Whenever a result can be expressed with square roots, the kernel computes it exactly. Its tests therefore need no
tolerance, and volumes and areas are given in closed form, such as `250·√2 + 8000/3·π - 6750·acos(1/3)`. Where this is
not possible, for example for the intersection curve of two skew cylinders, the curve is stored by its defining
equations and traced numerically (see [Where it is not exact](#where-it-is-not-exact)). When the kernel cannot carry out
an operation, it refuses and gives the reason. We consider a wrong number for a solid the worst kind of bug, and every
one we have found has a regression test in `Tests.lean`.

## Building

* To build the kernel, which needs only Lean, run `lake build`.
* To run every example case, run `.lake/build/bin/kernel`. Pass a word, as in `kernel sphere`, to run only the cases
  whose names contain it, and `kernel step DIR` to also write each case to `DIR` as STEP.
* To run the tests, run `lake exe tests DIR [N]`. This runs `N` of the 1000 random pairs (CI uses 100) and writes the
  STEP files to `DIR`.
* To check the proofs, which need Mathlib, run `lake build` in `proofs/`.

## Using leancad as a dependency

Add one of the following to your `lakefile.toml`, on the Lean version given in `lean-toolchain`:

```toml
# The kernel alone, which needs nothing but Lean.
[[require]]
name = "leancad"
git = "https://github.com/netrondev/leancad"
rev = "main"

# The kernel with its proofs, which brings in Mathlib.
[[require]]
name = "leancad_proofs"
git = "https://github.com/netrondev/leancad"
rev = "main"
subDir = "proofs"
```

Then `import LeanKernel`, or `import Proofs.Recipe` for `volume_mem`, `fit` and `boxed`.

## Example: a fractal in a ball

<img src="Examples/sponge.png" width="420" align="right" alt="The Menger sponge after three steps, cut by a ball: its flat faces blue, the ball's gold">

The [Menger sponge](https://en.wikipedia.org/wiki/Menger_sponge) is obtained by dividing a cube into 27 smaller cubes,
removing the central one and the six that share a face with it, and repeating this on each of the 20 that remain. To
the kernel it is a cube with square bars subtracted from it, and one more Boolean operation keeps the part inside a
ball:

```lean
import LeanKernel
open LeanKernel Solid

-- `cube` and `bars n` (the bars removed at step `n`) are defined in Examples/Sponge.lean.
def sponge : Nat → Solid
  | 0 => cube
  | n + 1 => cuts (sponge n) (bars (n + 1))

def spongeInBall (n : Nat) : Solid := sponge n ∩ ball (vec 0 0 0) 2

#eval (spongeInBall 1).report.toOption.map fun r => toString r.volume   -- "-7 + 95/12·π"
```

| Steps | Sponge | Inside the ball |
|---|---|---|
| 0 | `27` | `95/12·π` |
| 1 | `20` | `-7 + 95/12·π` |
| 2 | `400/27` | a closed form in roots and arc cosines, approximately 12.960659 |

The picture shows step 3 in orthographic projection, viewed from a corner. It is drawn by `Solid.picture`
(`Draw.lean`), in Lean alone: along each line of sight we find every surface crossing, and the recipe determines which
of them is visible. The sponge's own flat faces are blue, and the faces cut by the ball are gold. To print the table and
draw the picture, run `lake exe sponge out.png`; the code is in `Examples/Sponge.lean`.

## Proofs

Every solid also defines a set of points, `s.body : Set (Fin 3 → ℝ)`, so Mathlib's sets and measures apply to it. The
package in `proofs/` connects the two. For the sponge above, in [`proofs/Proofs/Sponge.lean`](proofs/Proofs/Sponge.lean):

```lean
import Proofs.Recipe
import Examples.Sponge
open LeanKernel Solid MeasureTheory Examples

theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h
```

Here `volume` is Mathlib's Lebesgue measure. `volumeBetween` bisects space to find a lower and an upper bound for the
volume, `decide +kernel` has Lean's kernel evaluate it, and `volume_mem` proves that the bounds are correct. The tactics
`fit` and `boxed` discharge the side conditions for recipes built from blocks, balls, cylinders and tori (`ring`). The
proof uses only Lean's three standard axioms. The closed forms in the table above are computed by the kernel; their
correctness is so far proved only for [a few solids](#what-is-proved), and this is not one of them.

## Overview

| File | Contents |
|---|---|
| `Surd.lean` | Exact numbers: finite sums $\sum q_i \sqrt{n_i}$, and nested $a + b\sqrt{r}$ to any depth, with exact signs, division and square roots |
| `Interval.lean`, `Integral.lean`, `Val.lean` | Interval enclosures; elliptic integrals, enclosed by power series to any precision; closed-form measures in $\pi$, roots, arc cosines and these integrals |
| `Alg.lean` | Real roots of polynomials of any degree, each stored as its polynomial and an isolating interval with rational endpoints. Root counts, their order, and the sign of another polynomial at a root are exact |
| `Surf.lean`, `Curve.lean` | Surfaces: planes, spheres, cylinders, cones, tori, quadrics of revolution, elliptic and parabolic cylinders, walls along plane cubics, oblique cones, ellipsoids, offsets of spheroids and ellipses, chamfers and fillets along an ellipse, conics revolved about an axis, and saddles. Curves: the lines, circles, ellipses, parabolas, hyperbolas and cubics in which they intersect |
| `Trace.lean` | Intersection curves of other kinds, found from the roots of one surface's polynomial along the other's lines or circles |
| `Solid.lean` | A solid as a CSG recipe: the region bounded by some surfaces, combined by union, intersection and difference |
| `Bounds.lean` | Lower and upper bounds for the volume of any recipe |
| `Brep.lean` | The boundary. Every intersection curve is split where a third surface crosses it, and each piece is classified by the signs of exact jets on either side |
| `Crossing.lean` | Exact results for closed intersection curves of a circular cylinder and a quadric |
| `Measure.lean` | Volume and area from the edges, by the theorems of **Green**, **Gauss** and **Bonnet** |
| `Skin.lean` | Offsets: growing, shrinking, shelling and thickening solids |
| `Edit.lean` | Chamfers, fillets, drafts, and deleting and moving faces |
| `Ops.lean`, `Step.lean` | Blocks, balls, extrusion, revolution and rigid motions; STEP export |
| `Draw.lean` | Rendering a solid by ray casting, in floating point |
| `Carried.lean` | The volume swept by a revolved tool moving along lines and arcs perpendicular to its axis |
| `Net.lean`, `Sweep.lean`, `Carry.lean`, `Roll.lean`, `Follow.lean`, `Knit.lean`, `Loft.lean` and the files built on them | Sweeps, helical sweeps, lofts, splines, threads and fillets along chains of edges: solids bounded by freeform surfaces, computed in floating point with tolerances. This is most of the code, and none of it is exact or proved |
| `BrepBench/` | Cases from [brep-bench](https://github.com/bmander/brep-bench), [one file per case](#brep-bench-cases) |

Trimming follows `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): we split along every intersection curve and
then decide once for each piece whether to keep it. `proofs/Proofs/BRep` contains the files copied from there
(`Family`, `Boolean`, `Search`). They state the theory that the kernel follows, but nothing connects them to the
kernel's code yet.

## Options

Where an operation has more than one correct result, an option selects which one is returned. All options are listed
here.

### Union: merging parts that touch

`Solid.unite parts merge` combines solids. The flag `merge`, which defaults to `true`, determines what happens to parts
that touch without overlapping.

| The parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area (a face, or part of one) | one body | separate bodies |
| only an edge, a line or a point | separate bodies | separate bodies |
| nothing | separate bodies | separate bodies |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- stands on the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two bodies
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

* Merge parts that are one piece of material, such as a boss on a plate. Keep apart parts that are not, such as a plug
  in its hole or the parts of an assembly.
* Overlap is transitive: if `A` and `B` both overlap `C`, all three form one body, even if `A` and `B` only touch.
* Separate bodies share no face, edge or vertex in the STEP file. Each is closed on its own, with its own face where they
  touch.
* With `true` the result is a single recipe `A ∪ B ∪ …`, even when it has several bodies. Its report covers all of
  them, and its STEP file contains one solid per body. With `false` the result is one recipe per body.
* `A ∪ B` is the same as `merge := true`.
* A single body may still touch itself along an edge or at a point. It remains one body, with an edge and a vertex there
  for each side.

## What is proved

The following are proved in `proofs/`, using only Lean's three standard axioms.

* `Surd.val_add`, `val_sub`, `val_mul`: exact numbers add and multiply as the real numbers they represent, nested roots
  included, provided no root is taken of a negative number.
* `Surd.sign_spec`, `lt_spec`, `le_spec`, `beq_spec`: the kernel's signs and comparisons are correct, both from the fast
  check at fixed precision and from the full recursion.
* `Surd.inv_spec`, `div_spec`, `sqrt_spec`, `root_spec`: division is correct, and a root that is found is a root. These
  and the results on signs assume the number is `Fit`; integers and rationals are, and every one of these operations
  preserves it.
* `Iv.ofSurd_spec`, `piTo_spec`, `atan_spec`, `acos_spec`, `acosh_spec` and related lemmas: each enclosure contains its
  number, at any requested precision.
* `Val.add_spec`, `sub_spec`, `mul_spec`, `encloseTo_spec`: closed-form measures in $\pi$, arc cosines and logarithms
  add and multiply as the real numbers they represent, and lie in their enclosures.
* `Swing.enclose_spec`: the same holds for the elliptic integrals $\int \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$ in them,
  and for their weighted forms. On each span the integral is that of its power series up to the next even term
  (`span_integral`, by **Taylor's theorem**), and the kernel's series are those of the function (`Series.mul_spec`,
  `div_spec`, `sqrt_spec`). This needs enough precision to distinguish a weight's `k` from 1.
* `rootSum_spec`: the closed form for the area of a spheroid, paraboloid or hyperboloid equals the integral
  $\int \sqrt{a h^2 + b h + c}\,dh$. `ringTo_spec` proves the same for the area of a torus and part of its volume.
  That these areas are given by those integrals is not proved.
* `side_spec`, `sideIv_spec`: the side of a surface on which the kernel places a point is correct, for every kind of
  surface, and a result for a whole box holds at every point of it.
* `placed_spec`: after a surface is translated, rotated or scaled, each transformed point lies on the same side as
  before.
* `Brep.tell_spec`, `settle_spec`, `idle_spec`, `faceAt_none`, `faceAt_some`: what the kernel decides about a recipe
  from the known sides holds whatever the unknown sides are, and agrees with the boundary of the solid's point set. The
  last two assume that the given sides hold in a neighbourhood of the point; that the kernel's own steps off an edge
  (`sideJet`) provide this is not proved.
* `Poly.roots_spec`: the roots returned for a polynomial of any degree are exactly its real roots, each once and in
  increasing order. `Alg.sign_spec`, `cmpAt_spec`, `cmp_spec`: the sign of another polynomial at such a root, and
  comparisons with a number or between two roots, are correct. This uses Tarski's generalization of
  **Sturm's theorem**, proved in `Proofs/Sturm.lean`.
* `meetsLine_spec`, `meetsRound_spec`, `meetsBow_spec`: every intersection point of a line, circle, ellipse, parabola or
  branch of a hyperbola with a surface of any kind is found exactly once, and no other point is returned.
* `wall_spec`, `onCube_spec`: a point lies on a wall along a cubic exactly where the cubic passes, and not wherever the
  cubic's polynomial vanishes. The polynomial whose roots give the intersections of a cubic with a surface is the
  surface's polynomial restricted to the cubic.
* `planeTrough_spec`, `planeTube_spec`: a plane meets a parabolic or elliptic cylinder in exactly the parabola or ellipse
  that the kernel returns. `planePlane_spec`, `planeSphere_spec`: likewise for two planes and their line, and for a plane
  and a sphere and their circle. This is not yet proved for other pairs of surfaces.
* `conic_spec`: a piece of a rational spline that the kernel reads as a circular arc lies on that circle, on the side it
  states, and a piece read as a line segment is straight. Any other piece lies on the conic defined by its control
  points (`blend_spec`).
* `spun_spec`: a point is inside a conic revolved about an axis, according to the kernel, exactly when its distance
  from the axis lies inside the conic.
* `Num.cmp_spec`: for two points on a line, circle or ellipse, however each was computed, their order is correct, and
  they are identified as one vertex exactly when they are equal. No distance threshold is involved.
* `bounds_spec`: for every recipe, the volume of its part inside a box lies between the two numbers returned by
  `Solid.bounds`. These are computed from the recipe alone, without the boundary. A box that surfaces pass through is
  cut by half-spaces, whose shares of it are exact (`volume_half`) and are combined as the recipe combines them
  (`shares_spec`); boxes that leave too much undecided are halved. `Tests.lean` checks every measured volume against
  these bounds.
* `alone_spec`: if two vertices come from different roots, and the kernel finds that the surfaces meeting at both have
  only one common point near them, the two vertices are equal. When surfaces are tangent at a vertex this is never
  established, and the two vertices are still identified by proximity, which is not proved.
* `volumeBetween_spec`: the same bounds hold for the whole solid when its recipe provides a bounding box. That box
  contains the solid if the boxes of its parts contain them (`extent_spec`), which is proved for blocks, balls, cylinders
  and tori. When `kernel` refuses to measure a solid, it prints these bounds as `volume_between` along with the reason.
* `box_right`, `boxesCommon_right`, `sphere_right`, `cylinder_right`: for these four cases, the volume computed by the
  kernel, evaluated inside the proof checker, equals the Lebesgue measure of the recipe's point set.

The following are not proved: that the kernel never uses a rounded root (some roots are stored as nearby rationals);
where surfaces intersect and what meets them; trimming and measurement in general; any area; and the STEP writer, which
writes non-conic intersection curves and offsets of ellipses as splines within about 10⁻¹¹ of the model size. These are
tested instead, by brep-bench and by `Tests.lean`. The latter checks touching parts against their exact volumes and
random pairs of solids against the laws of volume, and validates its STEP files with Open CASCADE. CI runs `Tests.lean`
on every pull request and brep-bench on every merge to main. The current results for main are on the
[results page](https://netrondev.github.io/leancad/kernel.html?k=leancad), alongside
[those of other kernels](https://netrondev.github.io/leancad/).

### brep-bench cases

`BrepBench/boolean/boxes_cut.lean` is the brep-bench case `boolean/boxes-cut`. It gives the solid, and the volume and
area it must have according to the formulas in the bench. `lake exe tests` checks the kernel against them exactly,
without tolerance: the difference between the kernel's result and the formula must be zero (`Val.isZero`).

```lean
namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10
```

To add a case, add a file, then import it and list it in `BrepBench.lean`. Only cases whose measures the bench gives
as formulas, and which the kernel computes exactly, belong here; the full bench covers the rest.

## Where it is not exact

* Two quadrics that intersect in plane curves are handled exactly, using the two planes found in the pencil $s - λ t$.
* An intersection curve that is not a line, circle, ellipse, parabola or hyperbola, or a hyperbola whose asymptotes
  require a nested root, is traced in floating point to about 10⁻⁹, as are the vertices where something crosses such a
  curve. When a line, circle or ellipse is crossed at a point that cannot be expressed with square roots, the number of
  vertices is still exact, and each is represented by a nearby rational. Vertices on the same curve of this kind are
  distinguished exactly. Vertices on two different curves, or on a traced curve, are identified within 10⁻⁶ of the
  model size if either is approximate. Which pieces become edges is still decided by the sides of the surfaces, but
  with a tolerance.
* A solid with a traced edge is measured exactly when the edge lies on the intersection of a circular cylinder and a
  quadric, either as a full loop or between two vertices expressible with square roots. If a vertex is only
  approximate, if neither surface is a circular cylinder, or on a torus face, there is no exact volume. The branch of
  the curve that an edge lies on, and its direction, are read from the traced points.
* Everything bounded by freeform surfaces: sweeps, helical sweeps, lofts, splines, threads and fillets along chains of
  edges.
* None of this is proved, except that the integrals for such intersections lie in their enclosures.

One input is rounded: an angle in degrees that cannot be expressed with square roots. Multiples of 3°, and their
halves, quarters and so on, are exact. Any other angle, such as 20° or 50°, is replaced by the simplest rotation within
10⁻¹⁶ whose cosine and sine are both rational (`degrees`). Everything after that is exact for the rounded angle, and the
formulas in `BrepBench/` use the same rounding.

### Roots that are not expressible with square roots

`Alg.lean` represents such a number exactly, as the unique root of a polynomial between two rationals. This is how the
kernel represents the points where a line meets a surface of any degree, including a torus:

```lean
def ring : Surf := .torus (vec 0 0 0) (vec 0 0 1) 2 1
#eval (ring.meetsLine (vec (1/2) (-4) (1/3)) (vec (1/5) 1 (-(1/10)))).map (·.map fun x => ((x.within 40).decimal? 10).getD "not told")
-- some ["1.1140788286", "6.3619924879"]: two exact intersection points; the decimals are only for display
#eval (ring.meetsLine (vec 3 0 0) (vec 0 1 0)).map (·.map (·.cmpRat 0))
-- some [0]: a tangent line meets the torus once, at exactly 0
```

When a line, circle or ellipse meets a surface at points not expressible with square roots, the boundary uses this to
determine how many intersection points there are and which ones: a tangent curve meets the surface once, and a curve
that misses it is not counted. Each point is still passed on as a nearby rational, however, so a vertex there is only
approximate ([#10](https://github.com/netrondev/leancad/issues/10), item 2).

## What it refuses

* A number whose enclosure is not tight enough for the digits it is written with: 17 places in a STEP file and 20 in a
  report. Reports are recomputed at higher precision first.
* The square root of a negative number.
* Some tangent contacts so close that the kernel cannot determine on which side of each surface a point lies, such as a
  cylinder whose flat end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
* Offsetting an elliptic cylinder that has been cut obliquely, and cutting anything defined by an offset of an ellipse
  (a grown or shrunk spheroid or elliptic cylinder, an obliquely cut cylinder that has been grown, or a chamfer or fillet
  along an elliptic rim) other than along or beyond it.
* Offsetting a revolved conic, cutting one with anything not revolved about the same axis, and any cut that would need
  a polynomial of degree three or more. An outline segment that is a hyperbola.
* A fillet on an elliptic rim wider than its smallest radius of curvature, and a chamfer that reaches past the point
  where the ellipse's normals meet.
* A fillet or chamfer wider than the adjacent faces, an empty outline, a ball or cone of zero size, and any solid whose
  computed boundary does not close.

## License

leancad is available under the MIT or Apache-2.0 license, at your option.
