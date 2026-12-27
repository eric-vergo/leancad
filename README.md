# leancad

[![CI](https://github.com/netrondev/leancad/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/netrondev/leancad/actions/workflows/ci.yml?query=branch%3Amain)
[![brep-bench](https://netrondev.github.io/leancad/badges/leancad.svg)](https://netrondev.github.io/leancad/kernel.html?k=leancad)

leancad is an experimental boundary representation (B-rep) CAD kernel written in [Lean 4](https://lean-lang.org/).
Whenever a result can be expressed with square roots, the kernel computes it exactly, so volumes and areas come out in
closed form, such as `250·√2 + 8000/3·π - 6750·acos(1/3)`. What it cannot represent exactly is traced in floating
point, and what it cannot do at all it refuses, with the reason. Each report says whether it is `exact`, `rounded` or
`approximate`. For most solids there is also a lower and an upper bound on the volume, which are proved to hold.

The [documentation](https://netrondev.github.io/leancad/docs/) covers building, using leancad as a dependency, what is
proved, and where the kernel is not exact.

## Example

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

## Structure

The kernel is in `LeanKernel/`, the proofs are a separate package in `proofs/`, and the brep-bench cases are in
`BrepBench/`.

| File | Contents |
|---|---|
| `Quick.lean` | Comparisons, sums and products of integers and rationals that Lean's kernel computes in few steps, each proved equal to Lean's own |
| `Surd.lean` | Exact numbers: finite sums $\sum q_i \sqrt{n_i}$, and nested $a + b\sqrt{r}$ to any depth, with exact signs, division and square roots |
| `Interval.lean`, `Integral.lean`, `Val.lean` | Interval enclosures; elliptic integrals, enclosed by power series to any precision; closed-form measures in $\pi$, roots, arc cosines and these integrals |
| `Alg.lean` | Real roots of polynomials of any degree, each stored as its polynomial and an isolating interval with rational endpoints. Root counts, their order, and the sign of another polynomial at a root are exact |
| `Surf.lean`, `Curve.lean` | Surfaces: planes, spheres, cylinders, cones, tori, quadrics of revolution, elliptic and parabolic cylinders, walls along plane cubics, oblique cones, ellipsoids, offsets of spheroids and ellipses, chamfers and fillets along an ellipse, conics and plane cubics revolved about an axis, and saddles. Curves: the lines, circles, ellipses, parabolas, hyperbolas and cubics in which they intersect |
| `Along.lean` | The intersection curve of a circular cylinder and a quadric, or of a cone and a sphere: its points, tangent directions and vertices, and where a further surface meets it, all exact |
| `Tubed.lean` | The intersection curve of a ring torus and a plane, or a cylinder, a cone or a sphere about an axis parallel to the torus's, or a torus that is its mirror image, all exact |
| `Trace.lean` | Intersection curves of other kinds, found from the roots of one surface's polynomial along the other's lines or circles |
| `Solid.lean` | A solid as a CSG recipe: the region bounded by some surfaces, combined by union, intersection and difference. A part can carry a note with a mark and tags. Whether a recipe is shown to have an end |
| `Refusal.lean` | The reason for a refusal: its sentence, its kind, what it is about, and the operation that refused |
| `Tags.lean` | Names of faces and edges, from the tags in the recipe |
| `Own.lean` | Whether the boxes in a recipe hold its parts, and boxes that do |
| `Bounds.lean`, `Checked.lean` | Lower and upper bounds for the volume of any recipe, and reports compared with them |
| `Account.lean` | What is known of a solid also where a face has no exact measure: its counts, and the bounds on its volume |
| `Tight.lean`, `TightGraph.lean`, `TightOpen.lean`, `TightPoly.lean`, `TightRound.lean`, `TightSeek.lean` | Bounds for the volume of a recipe to a width that is asked for, or the reason why there are none. That the bounds hold is proved |
| `Held.lean` | Whether a recipe is shown to lie in a box, which is proved |
| `LoftOutline.lean`, `LoftBody.lean`, `Patch.lean` | Smooth lofts through outlines of lines and arcs: matching, a skin that is shown not to meet itself, bounds on the volume. The volume is proved for untilted outlines, for a straight skin and for a smooth one that is free or upright at each end; the rest is tested, not proved |
| `LoftStated.lean` | Whether the volume of a loft is guaranteed, decided from its outlines. Proved |
| `LoftDraw.lean` | Triangles, pictures and STEP files of smooth lofts, in floating point |
| `LoftBuilt.lean`, `LoftShown.lean` | Lofts joined to solids, cut by them and intersected with them: whether a point is inside, and triangles, pictures and STEP files in floating point |
| `LoftPair.lean` | Whether two lofts are apart or one is inside the other, and hollow lofts. Tested, not proved |
| `LoftCells.lean`, `PatchCell.lean` | Bounds on the volume of such a recipe. Tested, not proved |
| `NetMesh.lean` | Triangles of solids bounded by freeform surfaces, in floating point |
| `TightWords.lean` | What the bounds on a volume rest on, in words |
| `Brep.lean` | The boundary. Every intersection curve is split where a third surface crosses it, and each piece is classified by the signs of exact jets on either side |
| `Crossing.lean` | Exact results for closed intersection curves of a circular cylinder and a quadric |
| `Measure.lean` | Volume and area from the edges, by the theorems of **Green**, **Gauss** and **Bonnet** |
| `Skin.lean` | Offsets: growing, shrinking, shelling and thickening solids |
| `Alike.lean` | Whether two recipes have the same points, proved for flat faces |
| `Edit.lean` | Chamfers, fillets, drafts, and deleting and moving faces |
| `Round.lean` | Rounds along several edges at once, whose balls roll on over narrow faces |
| `Upon.lean` | Whether a curve is near a surface that is given by control points, from end to end. Tested, not proved |
| `LoftUpon.lean` | Whether the curves and surfaces that are written of a loft are on its skin, from end to end, and cover it once. Tested, not proved |
| `Contours.lean` | Grouping polygonal contours into outer rims and holes by signed winding |
| `Stroke.lean`, `Lettering.lean` | Raising or cutting text on a planar face from a supplied table of contours, with a minimum feature size |
| `Ops.lean`, `Step.lean` | Blocks, balls, extrusion, revolution and rigid motions; STEP export |
| `Reread.lean`, `Bezier.lean`, `Extent.lean`, `Region.lean` | Reading a STEP file back and comparing it with the solid it was written for. Some steps are proved, the rest is tested |
| `Draw.lean` | Rendering a solid by ray casting, in floating point |
| `Carried.lean` | The volume swept by a revolved tool moving along lines and arcs perpendicular to its axis |
| `Spin.lean` | The volume swept by a solid made of convex parts with planar faces as it rotates about a line, through a full revolution or part of one |
| `Slide.lean` | The volume swept by a solid made of convex parts with planar faces, ellipsoids and spheres as it translates along a line |
| `Net.lean`, `Sweep.lean`, `Carry.lean`, `Roll.lean`, `Follow.lean`, `Knit.lean`, `Loft.lean` and the files built on them | Sweeps, helical sweeps, lofts, splines, threads and fillets along chains of edges: solids bounded by freeform surfaces, computed in floating point with tolerances. None of it is exact or proved. The smooth lofts above are apart from these |
| `Approx.lean`, `ApproxPath.lean`, `ApproxRoom.lean`, `ApproxShape.lean`, `ApproxFeature.lean` | Threads, pipes along a path and solids of a smooth outline, as features of a part. In floating point, and marked approximate |
| `GearRecord.lean`, `GearSpec.lean`, `GearVolume.lean`, `GearPatch.lean`, `Gears.lean` | Gears with involute teeth: their numbers and what is refused, their volume, their surfaces in floating point, and the functions that make them. Marked approximate |
| `LoftFeature.lean` | A loft on a plane, as a feature of a part |
| `BrepBench/` | Cases from [brep-bench](https://github.com/bmander/brep-bench), [one file per case](https://netrondev.github.io/leancad/docs/#brep-bench-cases) |

## License

leancad is available under the MIT or Apache-2.0 license, at your option.
`Examples/DialNumerals.lean` is font data under the SIL Open Font License 1.1 alone, whose text is in
`Examples/DialNumerals-OFL.txt`.

The proofs in `proofs/` use [Mathlib](https://github.com/leanprover-community/mathlib4) and
[LeanCert](https://github.com/alerad/leancert), by Alejandro Radisic and the LeanCert contributors, both under the Apache-2.0
license. Lake downloads them; no part of either is in this repository, and the kernel uses neither.
