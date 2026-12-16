# leancad

[![CI](https://github.com/netrondev/leancad/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/netrondev/leancad/actions/workflows/ci.yml?query=branch%3Amain)
[![brep-bench](https://netrondev.github.io/leancad/badges/leancad.svg)](https://netrondev.github.io/leancad/kernel.html?k=leancad)

A B-rep kernel written in Lean 4: a small exact core, plus a larger floating-point engine for the things the core can't express.

This is an experiment. Wherever a result can be written with square roots, the kernel computes it exactly, so none of
those tests need a tolerance and volumes and areas come out in closed form, like `250·√2 + 8000/3·π - 6750·acos(1/3)`.
Where that isn't possible (for example, the intersection curve of two skew cylinders) the curve is stored by its
defining equations and traced numerically; see [Where it is not exact](#where-it-is-not-exact). When the kernel can't
do something, it refuses and says why. Returning a wrong number for a solid is the worst kind of bug here, and every
one we've found has a regression test in `Tests.lean`.

```
lake build                        # the kernel (plain Lean, no Mathlib)
.lake/build/bin/kernel            # run every case; `kernel sphere` runs the ones with "sphere" in the name
.lake/build/bin/kernel step DIR   # also write each case as STEP
lake exe tests DIR [N]            # the test suite, with N of the 1000 random pairs (CI uses 100); STEP files go to DIR
cd proofs && lake build           # the proofs (needs Mathlib)
```

## Example: a fractal in a ball

<img src="Examples/sponge.png" width="420" align="right" alt="The Menger sponge after three steps, cut by a ball: its flat faces blue, the ball's gold">

The [Menger sponge](https://en.wikipedia.org/wiki/Menger_sponge): split a cube into 27, remove the center cube and the
six that share a face with it, then repeat on each of the 20 that remain. For the kernel that's just a cube with square
bars subtracted from it, and one more Boolean keeps the part inside a ball:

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
| 2 | `400/27` | also closed form (roots and arc cosines), about 12.960659 |

The picture shows step 3, viewed from a corner in orthographic projection. It's drawn by `Solid.picture` (`Draw.lean`),
entirely in Lean: for each line of sight it finds every surface crossing and uses the recipe to work out which one is
visible. Blue is the sponge's own flat faces; gold is where the ball cut it.

```
lake exe sponge out.png           # prints the table and draws the picture; see Examples/Sponge.lean
```

## With Mathlib

Every solid also has a point set, `s.body : Set (Fin 3 → ℝ)`, so you can use Mathlib's sets and measures on it. The
`proofs/` package connects the two. For the same sponge, in [`proofs/Proofs/Sponge.lean`](proofs/Proofs/Sponge.lean):

```lean
import Proofs.Recipe
import Examples.Sponge
open LeanKernel Solid MeasureTheory Examples

theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h
```

`volume` here is Mathlib's. `volumeBetween` bisects space to find lower and upper bounds on the volume; `decide +kernel`
has Lean's kernel evaluate it, and `volume_mem` proves the bounds are correct. `fit` and `boxed` are tactics that
discharge the side conditions for recipes built from blocks, balls, cylinders and tori (`ring`). Everything rests only on
Lean's three standard axioms. The closed forms in the table above come from the kernel, though; their correctness is
only proved for [a few solids](#what-is-proved-and-what-is-not) so far, and this isn't one of them.

To use leancad in your own project (on the same Lean version, see `lean-toolchain`):

```toml
# lakefile.toml: just the kernel, which needs nothing beyond Lean
[[require]]
name = "leancad"
git = "https://github.com/netrondev/leancad"
rev = "main"

# or the kernel plus its proofs, which pulls in Mathlib
[[require]]
name = "leancad_proofs"
git = "https://github.com/netrondev/leancad"
rev = "main"
subDir = "proofs"
```

Then `import LeanKernel`, or `import Proofs.Recipe` for `volume_mem`, `fit` and `boxed`.

## How it works

| File | Contents |
|---|---|
| `Surd.lean` | Exact numbers: sums of `q √n`, and nested `a + b√r` to any depth, with exact signs, division and square roots |
| `Interval.lean`, `Integral.lean`, `Val.lean` | Interval enclosures; elliptic integrals, enclosed by power series to any requested precision; closed-form measures in `π`, roots, arc cosines and those integrals |
| `Alg.lean` | Real roots of polynomials of any degree, each stored as its polynomial plus an isolating interval with rational ends. Root counts, ordering, and the sign of another polynomial at a root are all exact |
| `Surf.lean`, `Curve.lean` | Surfaces: planes, spheres, cylinders, cones, tori, quadrics of revolution, elliptic and parabolic cylinders, walls along plane cubics, oblique cones, ellipsoids, offsets of spheroids and ellipses, chamfers and fillets along an ellipse, any conic revolved about an axis, saddles. Curves: the lines, circles, ellipses, parabolas, hyperbolas and cubics they intersect in |
| `Trace.lean` | Intersection curves that aren't any of the above, found from the roots of one surface's polynomial along the other's lines or circles |
| `Solid.lean` | A solid as a CSG recipe: the region bounded by some surfaces, combined by union, intersection and difference |
| `Bounds.lean` | Lower and upper bounds on the volume of any recipe |
| `Brep.lean` | The boundary: every intersection curve is split wherever a third surface crosses it, and each piece is classified by the signs of exact jets just to either side |
| `Crossing.lean` | Exact results for closed curves where a circular cylinder meets a quadric |
| `Measure.lean` | Volume and area from the edges (Green, Gauss and Bonnet) |
| `Skin.lean` | Offsetting: growing, shrinking, shelling and thickening solids |
| `Edit.lean` | Chamfers, fillets, drafts, deleting and moving faces |
| `Ops.lean`, `Step.lean` | Blocks, balls, extrusion, revolution, transforms; STEP export |
| `Draw.lean` | Rendering a solid by ray casting, in floating point |
| `Carried.lean` | The volume swept by a turned tool moving along lines and arcs perpendicular to its axis |
| `Net.lean`, `Sweep.lean`, `Carry.lean`, `Roll.lean`, `Follow.lean`, `Knit.lean`, `Loft.lean` and what builds on them | Sweeps, helical sweeps, lofts, splines, threads, and fillets along chains of edges: solids bounded by freeform sheets, all in floating point with tolerances. This is most of the code, and none of it is exact or proved |
| `BrepBench/` | Cases from [brep-bench](https://github.com/bmander/brep-bench), [one file per case](#brep-bench-cases) |

Trimming follows the approach of `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): split along every
intersection curve, then make one keep-or-discard decision per piece. `proofs/Proofs/BRep` has the files copied from
there (`Family`, `Boolean`, `Search`). They state the theory the kernel follows, but nothing connects them to the
kernel's code yet.

## Options

Where an operation has more than one correct answer, an option picks which one you get. They're all listed here.

### Union: merging parts that touch

`Solid.unite parts merge` combines solids. `merge` controls what happens to parts that touch without overlapping. It
defaults to `true`.

| Parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area (a face, or part of one) | one body | separate bodies |
| only an edge, line or point | separate bodies | separate bodies |
| nothing | separate bodies | separate bodies |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- sits on top of the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two bodies
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

- Merge when the parts are one piece of material, like a boss on a plate. Keep them separate when they aren't, like a
  plug in a hole or the parts of an assembly.
- Overlap is transitive: if `A` and `B` both overlap `C`, all three become one body even if `A` and `B` only touch.
- Separate bodies share no faces, edges or vertices in the STEP file. Each one is closed on its own, with its own face
  where they touch.
- With `true` you get back one recipe, `A ∪ B ∪ …`, even if it has several bodies: its report covers all of them, and
  its STEP file has one solid per body. With `false` you get one recipe per body.
- `A ∪ B` is the same as `merge := true`.
- A single body can still touch itself along an edge or at a point. It stays one body, with an edge and vertex there
  for each side.

## What is proved and what is not

Proved, using only Lean's three standard axioms (`proofs/`):

- `Surd.val_add`, `val_sub`, `val_mul`: exact numbers add and multiply like the reals they represent, including nested
  roots, as long as no root is of a negative number.
- `Surd.sign_spec`, `lt_spec`, `le_spec`, `beq_spec`: the kernel's signs and comparisons are correct, both from the fast
  check at a fixed precision and from the full recursion.
- `Surd.inv_spec`, `div_spec`, `sqrt_spec`, `root_spec`: division is correct, and any root found is a true root. These
  and the sign results require the number to be `Fit`, which integers and rationals are and every one of these
  operations preserves.
- `Iv.ofSurd_spec`, `piTo_spec`, `atan_spec`, `acos_spec`, `acosh_spec` and the rest: each enclosure contains its
  number, at any requested precision.
- `Val.add_spec`, `sub_spec`, `mul_spec`, `encloseTo_spec`: closed-form measures (in `π`, arc cosines and logarithms) add
  and multiply like the reals they represent, and lie inside their enclosures.
- `Swing.enclose_spec`: the same for the elliptic integrals in them, `∫ √(p cos² θ + q cos θ + r) dθ` and their weighted
  forms. Over each span, the integral equals its power series plus the next even term (`span_integral`, via Taylor's
  theorem), and the kernel's series are the function's series (`Series.mul_spec`, `div_spec`, `sqrt_spec`). It needs
  enough precision to tell a weight's `k` apart from 1.
- `rootSum_spec`: the closed form used for the area of a spheroid, paraboloid or hyperboloid equals the integral
  `∫ √(a h² + b h + c) dh`. `ringTo_spec`: the same for a torus's area and part of its volume. (That these areas *are*
  those integrals is not proved.)
- `side_spec`, `sideIv_spec`: the side of a surface the kernel puts a point on is the side it's actually on, for every
  kind of surface, and a verdict for a whole box holds at every point in it.
- `placed_spec`: after a surface is translated, rotated or scaled, each transformed point is on the same side as before.
- `Brep.tell_spec`, `settle_spec`, `idle_spec`, `faceAt_none`, `faceAt_some`: what the kernel decides about a recipe
  from the known sides holds whatever the unknown sides turn out to be, and matches where the solid's point set has its
  boundary. The last two assume the given sides hold in a whole neighborhood of the point; that the kernel's own steps
  off an edge (`sideJet`) provide this is not proved.
- `Poly.roots_spec`: the roots returned for a polynomial of any degree are exactly its real roots, each once and in
  order. `Alg.sign_spec`, `cmpAt_spec`, `cmp_spec`: the sign of another polynomial at such a root, and comparisons
  between a root and a number or between two roots, are correct. (This uses Tarski's generalization of Sturm's
  theorem, proved in `Proofs/Sturm.lean`.)
- `meetsLine_spec`, `meetsRound_spec`, `meetsBow_spec`: every intersection of a line, circle, ellipse, parabola or
  hyperbola branch with a surface of any kind is found exactly once, and nothing else is reported.
- `wall_spec`, `onCube_spec`: a point is on a wall along a cubic exactly where the cubic passes, not wherever the
  cubic's polynomial happens to vanish. And the polynomial whose roots give where a cubic meets a surface is that
  surface's polynomial restricted to the cubic.
- `planeTrough_spec`, `planeTube_spec`: a plane cutting a parabolic or elliptic cylinder meets it in exactly the parabola
  or ellipse the kernel returns. `planePlane_spec`, `planeSphere_spec`: likewise two planes meet in their line, and a
  plane and a sphere in their circle. (This isn't proved yet for the other surface pairs.)
- `conic_spec`: a piece of a rational spline that the kernel reads as a circular arc really lies on that circle, on the
  side it says, and one read as a line segment really is straight. Any other piece lies on the conic defined by its
  control points (`blend_spec`).
- `spun_spec`: what the kernel says is inside a conic revolved about an axis is exactly what the conic contains, in
  terms of distance from the axis.
- `Num.cmp_spec`: for two points on a line, circle or ellipse, however each was computed, their order is reported
  correctly, and they're treated as the same vertex exactly when they are. No distance threshold is involved.
- `bounds_spec`: for every recipe, whatever its surfaces and however it's combined, the volume inside a box lies between
  the two numbers `Solid.bounds` returns. They come from the recipe alone, without computing the boundary. A box that
  surfaces pass through is cut by half-spaces whose share of it is exact (`volume_half`), combined the way the recipe
  combines them (`shares_spec`), and boxes that leave too much undecided are halved. `Tests.lean` checks every measured
  volume against these bounds.
- `alone_spec`: when two vertices come from different roots, and the kernel says the surfaces meeting at both have only
  one common point near them, the two are the same vertex. When surfaces are tangent at a vertex it never says this, and
  the two are still merged by proximity, which is not proved.
- `volumeBetween_spec`: the same bounds for the whole solid, when its recipe gives a bounding box. That box contains
  the solid if its parts' boxes contain them (`extent_spec`), which is proved for blocks, balls, cylinders and tori.
  When `kernel` refuses to measure a solid, it prints these two bounds as `volume_between` along with the reason.
- `box_right`, `boxesCommon_right`, `sphere_right`, `cylinder_right`: for these four cases, the volume the kernel
  returns (evaluated inside the proof checker) is the Mathlib volume of the recipe's point set.

Not proved: that the kernel never uses a rounded root (it stores some roots as nearby rationals); where surfaces
intersect and what meets them; trimming and measuring in general; any area; the STEP writer (which writes non-conic
intersection curves, and offsets of ellipses, as splines within about 10⁻¹¹ of the model size). These are tested rather
than proved: by brep-bench, and by `Tests.lean`, which checks touching parts against their exact volumes and random pairs
of solids against the laws of volume, and validates its STEP files with Open CASCADE. CI runs `Tests.lean` on every
pull request, and brep-bench on every merge to main.
See [what main passes now](https://netrondev.github.io/leancad/kernel.html?k=leancad), and
[how that compares with other kernels](https://netrondev.github.io/leancad/).

### brep-bench cases

`BrepBench/boolean/boxes_cut.lean` is brep-bench's `boolean/boxes-cut` case: the solid, plus the volume and area it must
have, from the formulas the bench gives. `lake exe tests` checks the kernel against them exactly, with no tolerance:
the kernel's result minus the formula has to be exactly zero (`Val.isZero`).

```lean
namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10
```

Adding a case means adding a file, then importing and listing it in `BrepBench.lean`. Only cases belong here where the
bench gives the measures as formulas and the kernel computes them exactly; the full bench covers the rest.

## Where it is not exact

- (Two quadrics that intersect in plane curves are handled exactly, using the two planes found among all `s - λ t`.)
- An intersection curve that isn't a line, circle, ellipse, parabola or hyperbola, or a hyperbola whose asymptotes need
  a nested root, is traced in floating point to about 10⁻⁹, and so are the vertices where something crosses such a curve.
  When a line, circle or ellipse is crossed at a point that square roots can't express, the number of vertices is still
  exact, and each one is a nearby rational. Vertices on the same such curve are told apart exactly. Vertices on two
  different curves, or on a traced curve, are merged within 10⁻⁶ of the model size if either one is only approximate.
  Which pieces become edges is still decided by the surfaces' sides, but there with a tolerance.
- A solid with a traced edge is measured exactly when the edge is where a circular cylinder meets a quadric, either the
  full loop or between two vertices that square roots can express. Where a vertex is only approximate, where neither
  surface is a circular cylinder, and on a torus face, there's no exact volume. (Which of the curve's two branches an
  edge lies on, and its direction, are read from the traced points.)
- Everything bounded by freeform sheets: sweeps, helical sweeps, lofts, splines, threads, and fillets along chains of
  edges.
- None of this is proved, except that the integrals for such intersections lie inside their enclosures.

One input is rounded: an angle in degrees that square roots can't express. Multiples of 3°, and halves, quarters and
so on of those, are exact. Any other angle, like 20° or 50°, is replaced by the simplest rotation within 10⁻¹⁶ whose
cosine and sine are both rational (`degrees`). Everything after that is exact for the rounded angle, and the formulas
in `BrepBench/` use the same rounding.

### Roots that square roots can't express

`Alg.lean` stores such a number exactly, as the unique root of a polynomial between two rationals. That's how the
kernel represents where a line meets a surface of any degree, including a torus:

```lean
def ring : Surf := .torus (vec 0 0 0) (vec 0 0 1) 2 1
#eval (ring.meetsLine (vec (1/2) (-4) (1/3)) (vec (1/5) 1 (-(1/10)))).map (·.map fun x => ((x.within 40).decimal? 10).getD "not told")
-- some ["1.1140788286", "6.3619924879"]: two exact intersections; the decimals are only for display
#eval (ring.meetsLine (vec 3 0 0) (vec 0 1 0)).map (·.map (·.cmpRat 0))
-- some [0]: a tangent line meets the torus once, at exactly 0
```

When a line, circle or ellipse meets a surface at points that square roots can't express, the boundary now uses this
to get the number of intersections and which ones they are: a tangent curve meets the surface once, and a curve that
misses it isn't counted. Each point is still passed on as a nearby rational, though, so a vertex there is only
approximate ([#10](https://github.com/netrondev/leancad/issues/10), item 2).

## What it refuses

- A number whose enclosure isn't tight enough for the digits it will be written with: 17 places in a STEP file, 20 in a
  report. Reports are recomputed at higher precision first.
- The square root of a negative number.
- Some tangent contacts so close that the kernel can't tell which side of each surface a point is on. One example is a
  cylinder whose flat end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
- Offsetting an elliptic cylinder that's been cut at an angle, and cutting anything defined by an offset of an ellipse
  (a grown or shrunk spheroid or elliptic cylinder, an obliquely cut cylinder that's been grown, a chamfer or fillet
  along an elliptic rim) anywhere except along or beyond it.
- Offsetting a revolved conic, cutting one with anything not revolved about the same axis, or anywhere a polynomial of
  degree three or more would be needed. An outline segment that's a hyperbola.
- A fillet on an elliptic rim wider than its tightest curvature, or a chamfer that reaches past where the ellipse's
  normals meet.
- A fillet or chamfer wider than the adjacent faces, an empty outline, a zero-size ball or cone, and any solid whose
  computed boundary doesn't close.

## License

MIT or Apache-2.0, at your option.
