# leancad

[![CI](https://github.com/netrondev/leancad/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/netrondev/leancad/actions/workflows/ci.yml?query=branch%3Amain)
[![brep-bench](https://netrondev.github.io/leancad/badges/leancad.svg)](https://netrondev.github.io/leancad/kernel.html?k=leancad)

A B-rep kernel in Lean: a small exact one, and beside it a larger engine in floating point for what that cannot say.

An experiment: a CAD kernel written in Lean 4 that works in exact numbers wherever square
roots can say a thing. There no test has a tolerance, and a solid's volume and area come out in
closed form, such as `250·√2 + 8000/3·π - 6750·acos(1/3)`. Where they cannot, as on the curve two
askew cylinders share, the curve is kept as what defines it and followed in floating point (see
[Where it is not exact](#where-it-is-not-exact)). What it cannot do it is to refuse, saying why; a number given for a solid it
got wrong is the worst of its bugs, and `Tests.lean` holds each one found.

```
lake build                        # the kernel: core Lean, no Mathlib
.lake/build/bin/kernel            # every case; `kernel sphere` those with that word in their name
.lake/build/bin/kernel step DIR   # and each as STEP
lake exe tests DIR [N]            # its own tests, with N of the 1000 random pairs (CI: 100); the STEP files go into DIR
cd proofs && lake build           # what is proved of it, with Mathlib
```

## An example: a fractal in a ball

<img src="Examples/sponge.png" width="420" align="right" alt="The Menger sponge after three steps, cut by a ball: its flat faces blue, the ball's gold">

The [Menger sponge](https://en.wikipedia.org/wiki/Menger_sponge): cut a cube in 27, take away the middle one and the six that share a face
with it, and do the same with each of the 20 that are left, and so on. To the kernel it is a cube and square bars to cut from it, and one
Boolean more keeps what is in a ball:

```lean
import LeanKernel
open LeanKernel Solid

-- `cube` and `bars n`, the bars that step `n` takes away, are in Examples/Sponge.lean.
def sponge : Nat → Solid
  | 0 => cube
  | n + 1 => cuts (sponge n) (bars (n + 1))

def spongeInBall (n : Nat) : Solid := sponge n ∩ ball (vec 0 0 0) 2

#eval (spongeInBall 1).report.toOption.map fun r => toString r.volume   -- "-7 + 95/12·π"
```

| Steps | The sponge | In the ball |
|---|---|---|
| 0 | `27` | `95/12·π` |
| 1 | `20` | `-7 + 95/12·π` |
| 2 | `400/27` | roots and arc cosines, in closed form too: about 12.960659 |

The picture is of three steps, seen from a corner with no perspective. `Solid.picture` (`Draw.lean`) draws it, in Lean alone: along each line of
sight it finds where every surface is crossed, and the recipe says which of those is seen first. Blue is the sponge's own flat faces, gold what the
ball has cut.

```
lake exe sponge out.png           # the table and the picture; all of it is in Examples/Sponge.lean
```

## With Mathlib

A solid is a set of points as well, `s.body : Set (Fin 3 → ℝ)`, so what Mathlib has for sets and measures can be said of it. The package in
`proofs/` ties the two together. Of the same sponge, in [`proofs/Proofs/Sponge.lean`](proofs/Proofs/Sponge.lean):

```lean
import Proofs.Recipe
import Examples.Sponge
open LeanKernel Solid MeasureTheory Examples

theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h
```

`volume` is Mathlib's. `volumeBetween` halves space and finds two numbers that the volume lies between; `decide +kernel` has Lean's proof checker
run it, and `volume_mem` says that what it finds is so. `fit` and `boxed` are tactics for what is asked of a recipe made of blocks, balls, cylinders
and rings. It rests on Lean's three standard axioms alone. The closed forms of the table are the kernel's word: that they are right is
proved only for [some solids](#what-is-proved-and-what-is-not) yet, and not for this one.

To use it in a project of your own, on the same Lean (`lean-toolchain`):

```toml
# lakefile.toml: the kernel alone, which needs nothing but Lean
[[require]]
name = "leancad"
git = "https://github.com/netrondev/leancad"
rev = "main"

# or with what is proved of it, which brings Mathlib
[[require]]
name = "leancad_proofs"
git = "https://github.com/netrondev/leancad"
rev = "main"
subDir = "proofs"
```

then `import LeanKernel`, or `import Proofs.Recipe` for `volume_mem`, `fit` and `boxed`.

## How it works

| File | What |
|---|---|
| `Surd.lean` | Numbers: sums of `q √n`, and `a + b√r` of such as deep as they come, with exact signs, quotients and roots |
| `Interval.lean`, `Integral.lean`, `Val.lean` | Enclosures; elliptic integrals, enclosed by power series to as many bits as are asked for; measures in `π`, roots, arc cosines and such integrals |
| `Alg.lean` | Roots of polynomials of any degree, each kept as its polynomial and two rationals about it: how many, their order, and the sign of another polynomial at one, all exact |
| `Surf.lean`, `Curve.lean` | Planes, balls, cylinders, cones, tori, quadrics of revolution, elliptic and parabolic cylinders, walls along plane cubics, leaning cones, ellipsoids, what is within a distance of a spheroid or an ellipse, bevels and rounds along an ellipse, any conic or plane cubic turned about an axis, saddles; the lines, circles, ellipses, parabolas, hyperbolas and cubics they cross in |
| `Along.lean` | The crossing of a round cylinder with a surface of the second degree, or a cone with a ball: its points, ways and corners, and where a further surface meets it, exactly |
| `Trace.lean` | Crossings that are none of these, from the roots one surface's polynomial has on the other's lines or circles |
| `Solid.lean` | A solid as a recipe: within these surfaces, united, met, cut |
| `Bounds.lean` | Two numbers a solid's volume lies between, for any recipe |
| `Brep.lean` | The boundary: each crossing curve cut where a third surface meets it, and each piece told by the signs of exact jets a step to either side |
| `Crossing.lean` | What a closed curve that a round cylinder and a surface of the second degree cross in comes to, exactly |
| `Measure.lean` | Volume and area from the edges (Green, Gauss and Bonnet) |
| `Skin.lean` | Solids grown, shrunk, hollowed and wrapped by a distance |
| `Edit.lean` | Edges bevelled and rounded, sides drafted, faces deleted and moved |
| `Ops.lean`, `Step.lean` | Blocks, balls, extrusion, revolution, placing; STEP |
| `Draw.lean` | A solid as a picture, by lines of sight, in floating point |
| `Carried.lean` | What a turned tool passes through, carried along lines and arcs square to its axis |
| `Spin.lean` | What a solid of convex parts with flat sides passes through as it turns about a line, a whole turn or part of one |
| `Slide.lean` | What a solid of convex parts of flat sides, ellipsoids and balls passes through as it slides along a line |
| `Net.lean`, `Sweep.lean`, `Carry.lean`, `Roll.lean`, `Follow.lean`, `Knit.lean`, `Loft.lean` and what is built on them | Sweeps, screws, lofts, splines, threads and rounds of any run of edges: solids bounded by sheets, all in floating point, with tolerances. It is most of the code, and nothing of it is exact or proved |
| `BrepBench/` | Cases of [brep-bench](https://github.com/bmander/brep-bench), [a file to each](#cases-of-brep-bench) |

The trim is the rule of `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): cut along every crossing, then one decision a piece.
`proofs/Proofs/BRep` holds the files copied from there (`Family`, `Boolean`, `Search`). They
state the theory the kernel follows; nothing yet ties them to its code.

## Options

Where an operation has more than one right answer, which one is wanted is an option. Each is listed here.

### Union: merge parts that touch

`Solid.unite parts merge` brings solids together. `merge` says what becomes of parts that touch
without overlapping. It is `true` if not given.

| The parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area: a face, or part of one | one body | a body each |
| only an edge, a line or a point | a body each | a body each |
| nothing | a body each | a body each |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- stands on the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

- Merge where the parts are one piece of material, as a boss on a plate. Keep them apart where they are
  not, as a plug in its hole or the parts of an assembly.
- Overlap carries over: if `A` and `B` each overlap `C`, all three are one body, though `A` and `B` only touch.
- Bodies kept apart share no face, edge or vertex in the STEP file: each is whole, with its own face
  where they touch.
- With `true` what is returned is one recipe, `A ∪ B ∪ …`, even if it is of several bodies: its report is
  of them all, and its STEP file has a solid for each. With `false` there is a recipe to each body.
- `A ∪ B` is the same as `merge := true`.
- One body may still meet itself along an edge or at a point. It stays one, with an edge and a vertex there
  for each side.

## What is proved, and what is not

Proved, on Lean's three standard axioms (`proofs/`):

- `Surd.val_add`, `val_sub`, `val_mul`: the exact numbers add and multiply as the reals they are, roots of roots
  too, where no root in them is of a number below zero.
- `Surd.sign_spec`, `lt_spec`, `le_spec`, `beq_spec`: what the kernel tells of their signs and order is so, by the quick look
  at so many bits and by the recursion alike.
- `Surd.inv_spec`, `div_spec`, `sqrt_spec`, `root_spec`: quotients are right, and a root that is found is the root.
  These and the signs ask that a number be `Fit`, which the whole numbers and quotients are, and which every one of
  these operations keeps.
- `Iv.ofSurd_spec`, `piTo_spec`, `atan_spec`, `acos_spec`, `acosh_spec` and the rest: an enclosure holds the number it is of, to
  however many bits it is asked for.
- `Val.add_spec`, `sub_spec`, `mul_spec`, `encloseTo_spec`: measures in closed form, of `π`, arc cosines and logarithms, add and
  multiply as the reals they are, and lie in their enclosures.
- `hull_holds`, `slidHull_holds`: what `hull` makes holds the convex hull of its points, and what `slidHull` makes holds every
  place a corner passes as it slides (that neither is any larger is not proved yet).
- `same_plane`, `same_sphere`, `same_cyl`, `same_cone`, `same_torus`: when `Surf.same` finds two such surfaces one, every
  point is on the same side of both (or, for planes it says face apart, on the other side).
- `flatSides_spec`, `cornersOf_spec`, `span_spec`: every point of a solid is within the flat sides read off it; every
  corner found is within all the sides and on three that meet there alone (Cramer's rule); and the heights found for a
  piece of a turn have each side's inequality.
- `relation_spec`, `circled_spec`: the relation Gauss's elimination finds among a spline sheet's rows is one of them all, and
  not nothing; and the circle found through three places has its middle as far from each, in their plane.
- `surf_plane`: every place of a spline sheet that `Spline.surf` finds flat, where its weight is not nothing, is on the
  plane it gives: de Boor's mixing keeps what is square to all the weighted poles (`flat0_mixed`).
- `touching_flat_spec`: between two flat faces, the round a fillet is cut by touches each face's line through the edge, and
  its centre is the radius out from there, square to the face.
- `ends_flat`, `on_line`: between two flat faces, a bevel by two lengths ends that far along each face, and one by a length
  and an angle ends on the second face's line through the edge.
- `solidly_spec`: when `solidly` says so, four of the points are not in one plane.
- `quad_poly`, `cyl_poly`, `cone_poly`: the surfaces a whole turn of a flat-sided solid is bounded by are, about the line,
  `ρ² = p + q h + s h²` exactly: the quadric, the cylinder where it stays, and the cone where it is a square.
- `quadricOf_spec`: the ball, cylinder, cone or turned quadric `quadricOf` makes of ten numbers has their quadric for its
  polynomial, times a number not nothing.
- `way_line`, `way_parabola`, `way_hyperbola`, `way_cube`, `way_ellipse`: the way `Curve.way` gives at a place is the derivative
  there of the curve's point, as a function of the place.
- `bend_parabola`, `bend_hyperbola`, `bend_cube`, `bend_ellipse`: the bend `Curve.bend` gives is the rate of the way over the
  way's length squared.
- `turnAt_spec`, `lineAt_spec`: where on a circle, an ellipse or a line `at?` says a point is puts the curve at the point, and
  every point of one is found, its half axes leaning to each other or not.
- `squared_spec`: the half axes `squared` gives of an ellipse are its own: the given two turned together (so the same ellipse),
  square to each other, the longer first.
- `turns_spec`: the places `Curve.turns` gives on the circle where `a cos + b sin + c = 0` are on both, and every such place
  is among them unless `a` and `b` are both nothing.
- `meet_spec`: where two conics meet out of the axis, `Conic.meet` gives the height and the square of `ρ`, and every such
  place unless at its height neither is a square or a line in `ρ`.
- `swept_spec`: what `swept` gives is the integral of `w(cos θ) √(p cos² θ + q cos θ + r)`, or of that with the sine,
  over the angles from one turn on to another counter-clockwise, a whole turn where they are one.
- `heightAlong_arc`, `heightAlong_whole`: what `Face.heightAlong` gives on an edge on an elliptic cylinder is the integral
  of the height of the edge's plane above the cylinder's section (`lift_on`: so far up, the section is on the plane), over
  the section's length between the edge's ends, or once round.
- `heightOver_bow`, `heightCubed_cube`: on an edge on a parabolic or a cubic cylinder, `Face.heightOver` and
  `Face.heightCubed` give the integral of the height of the edge's plane, or above the axis, over the section's length and
  over `t² dt`, or over `t` and what the section sweeps; and the cubic's length exactly, where the kernel finds how fast the
  section goes a square.
- `footFrame_spec`, `sliceFrom_ellipse`: on a leaning cone of a round foot, the foot's half axes are turned together so
  that the second is square to the tip's offset, and `Face.sliceFrom` along an ellipse of an edge is `t² / 2` of
  `∫ |g × g'| dθ` along the foot `g`, once round or between the edge's ends.
- `ellipsoid_spec`: `Val.ellipsoid` is Legendre's area of the ellipsoid with the half axes it is given, exactly, its elliptic
  integrals of both kinds being `firstKind_spec` and `secondKind_spec`.
- `sideArea_spec`, `edgeArea_deriv`: what the kernel gives for each side of a saddle's face (`sideArea`, which `ruled` adds up)
  is a closed form whose slope along the side is what is over it there, `off (far³ - high³) / (off² + t²)`: the turn about the
  middle a step along the side makes, times the area within that far of the middle; so the difference at its two ends is the
  integral along it.
- `crossed_cyl`: the crossing `Surf.crossed` gives of a round cylinder and another surface is on both: at every turn, at
  either root, its point is on the cylinder and on the other surface. On the way, `second_quad` (each surface `Surf.second`
  takes is of the second degree about any frame), `ten_places` and `tenAt_spec` (ten places tell such a polynomial),
  `cylFrame_spec` (the frame about the axis), `alikeWay_spec` and `crossedIn_spec` (the height solved for). Proving it found
  that a cubic surface (`wall`) was read as a quadric from its ten values, giving a curve off it; such surfaces now go to the
  tracer.
- `mayBeSquare_of_sq`, `ratio_complete`: the test by what a product leaves over (`mayBeSquare`) never turns a square away, so
  past `told` `ratio?` finds the ratio of two roots whenever there is one; it only saves time.
- `turnOf_spec`: the rational turn `turnOf` picks between corners is on the circle, the turn of its tangent.
- `wayOn_spec`: where a crossing's two roots are one, `Along.wayOn` is σ times each coordinate's slope from the side it
  leaves on (`sqrt_under_sides`: `√D` has slope `g` going on from a double root and `-g` coming to it, `g² = D''/2`).
- `planeSaddle_spec`: every point of the lines, hyperbola branches and parabola `planeSaddle` gives for a plane and a saddle
  is on both (`saddle_both`: a point `c + X u + Y v + X Y w` on the plane is on the saddle too).
- `crossed_cone`: the same of a cone and a ball (`crossedCone`): its point is on the cone and on the ball, at every turn and
  either root, so long as the cone's axis and slope are not nothing.
- `way_coord`, `way_spec`: round a cylinder, the way `Along.way` gives at a turn is the slope of the crossing's point there:
  each coordinate of the point on the root `σ √D` changes with the angle as `σ` times the way over `2 √D`, counter-clockwise
  along the higher root and back along the lower.
- `way_cone`, `way_spec_cone`: the same on a cone, its points `c + z (e cos + f sin + h k)`: the slope is
  `(L (2 √D m' + σ D') + turn 2 √D z) / (2 √D)` and `Along.way` gives `σ` times its numerator.
- `backs_sound`, `backs_complete`: the turns `Along.backs` gives, where a crossing turns back from one root to the other or the
  two cross, are each on the circle at a cosine where what is under the root is nothing; and within a half turn none where it
  goes on is left out: at a root of it once, or twice where it grows on both sides, both turns at that cosine are given.
- `firstBy_spec`, `next_spec`: of the corners on a crossing, `Along.next` gives one on the root it goes along, with none on it
  before it in `Turn.ahead`'s order, the turn it sets out from last of all; `Turn.first` is the same fold (`firstBy`).
- `walk_chain`, `walk_next`, `first_spec`, `ahead_before`: the legs `Along.walk` measures a crossing's run by are one chain from where it
  sets out to its end, the root and the way about turning at each; each goes to what comes first on from where it is, so that
  no angle where the roots are one is passed over, and none where they cross comes before. Which comes first is told by the angle on to
  it, the way it goes about: `Turn.ahead`'s order, of cosines alone, is that of the angles.
- `onTurn_spec`, `meets_spec`, `at_spec`: along a crossing (`Curve.crossed`), what a surface comes to at the tangent `t` of half
  the angle is `A + B w`, `w` from the crossing's mean and `w² = D`, of the polynomials `Along.onTurn` and `Wed.split` give; so
  the crossing has a point in the surface just where `A² - B² D`, whose roots `Along.meets` isolates, is nothing and `D` is not
  below nothing; and the point `Along.at` gives is the one `w = ±√D` from the mean, on the higher root or the lower.
- `moment_round`, `moment_whole`, `moment_line`, `moment_bow`, `moment_cube`: what `Coedge.moment` gives on an arc or the
  whole of a circle or an ellipse, and on a piece of a line, a parabola, a hyperbola or a cubic, is half the integral of
  `x × dx` along it, forwards or back. `heightTurn_round`, `heightTurn_whole`, `turnAbout_round`, `turnAbout_whole`: `Face.heightTurn` is
  the integral of the height along an axis over the turn about it, and `Face.turnAbout` that turn. `log_eq`: `Val.log` is the logarithm. `over_spec`: `Poly.over` is the integral of
  the polynomial. `angle_spec`: `Coedge.angle` from one turn to another is
  above nothing and at most a whole turn, with the cosine and sine of the turn between them.
- `swing_spec`: what `Val.swing` answers is `∫ w(cos θ) √(p cos² θ + q cos θ + r) dθ` between the angles of two cosines,
  for each weight, wherever the square is not below nothing between them: as an elliptic integral with the scale taken
  out and from either side (`swingAtom_eq`), or in closed form where the root is nothing at a cosine of ±1
  (`swingHalf_eq`, by the cosine of half the angle) or the square is a number.
- `firstKind_spec`, `secondKind_spec`: `Val.firstKind` and `Val.secondKind` are Legendre's `F(φ, m)` and `E(φ, m)`,
  `∫ dt / √(1 - m sin² t)` and `∫ √(1 - m sin² t) dt` from 0 to `φ`, for `m` from 0 to 1.
- `rootFirst_spec`: what `Face.rootFirst` adds up between two heights is `∫ h √(a h² + b h + c) dh`. `rootSum_ends`:
  `Face.rootSum` gives `∫ √(a h² + b h + c) dh` also up to where the root is nothing, `slant` having no break there.
- `section_meet_sound`: each place `Section.meet` gives, as the height and the square of `ρ`, is on both sections of a
  turned face, whichever two of level, square, round, conic or cubic they are. `slant_spec`, `rounds_spec`,
  `across_spec` and `height_spec`: on a line or a level and a circle or a conic, every such place out of the axis is found.
- `solved_spec`: the roots `solved` gives of a polynomial not nothing, its fuel no less than its degree, are roots of it, and
  every real root is among them.
- `curve_roots_spec`: the roots `Curve.roots` gives of `a x² + b x + c` are roots, and every real root is among them
  unless `a` and `b` are both nothing.
- `Val.isZero_spec`: a measure that the kernel says is nothing is nothing, so that a test holding a volume or an area to its
  formula holds it exactly. `noTurn_spec`: a sum of whole multiples of arc and area cosines is nothing where their turns come
  round to one and it lies within less than a turn of nothing; `related_spec`, `inSpan_spec`: one of rational multiples is,
  where it is made of such whole relations, which lattice reduction finds and `noTurn` proves (how they are found is no part of it).
- `Swing.enclose_spec`: so do the elliptic integrals in them, `∫ √(p cos² θ + q cos θ + r) dθ` and those with a weight: a span's
  integral is that of its power series and the next even number of it (`span_integral`, by Taylor's theorem), and the kernel's
  series are the function's (`Series.mul_spec`, `div_spec`, `sqrt_spec`). It asks for bits enough to tell a weight's `k` from 1.
- `rootSum_spec`: the closed form by which the area of a spheroid, paraboloid or hyperboloid is worked out is the integral
  `∫ √(a h² + b h + c) dh`. `ringTo_spec`: the same of a ring's area and part of the volume. (That the areas
  are those integrals is not proved.)
- `side_spec`, `sideIv_spec`: the side of a surface the kernel tells a point is on is the side it is on, of every kind of
  surface, and what is told of a whole box is so at each point of it.
- `placed_spec`: a surface moved, turned or scaled has each carried point on the side that the point was on.
- `Brep.tell_spec`, `settle_spec`, `idle_spec`, `faceAt_none`, `faceAt_some`: what is decided of a recipe from the sides that
  are known holds whichever way the others are, and is where the solid, as a set of points, has its boundary. The last two ask
  that the sides given hold all about the point; that the kernel's own steps off an edge (`sideJet`) give such is not proved.
- `Poly.roots_spec`: the roots given of a polynomial of any degree are all its real roots, once each and in order; `Alg.sign_spec`,
  `cmpAt_spec`, `cmp_spec`: the sign of another polynomial at one, and which of it and a number, or of two, is the larger, are told right. (By Sturm's theorem as
  Tarski widened it, which `Proofs/Sturm.lean` proves.)
- `meetsLine_spec`, `meetsRound_spec`, `meetsBow_spec`: every place where a line, a circle, an ellipse, a parabola or a
  hyperbola's branch meets a surface of any kind is found, once, and no other.
- `wall_spec`, `onCube_spec`: a place is on a wall along a cubic where the cubic passes and nowhere else, not where the cubic's polynomial is
  zero apart from it; and the polynomial whose roots are where a cubic meets a surface is the surface's along it.
- `planeTrough_spec`, `planeTube_spec`: a plane across a parabolic or an elliptic cylinder meets it in the one parabola or ellipse the
  kernel gives, and in no other point. `planePlane_spec`, `planeSphere_spec`: so do two planes in their line, and a plane and a ball in
  their circle. (Of the other surfaces' crossings this is not proved yet.)
- `conic_spec`: a piece of a rational spline that the kernel reads as an arc of a circle is on that circle all along, on the side it
  says, and one it reads as straight is; any other has its places on the conic made of its poles (`blend_spec`).
- `spun_spec`: what the kernel says is in a conic turned about an axis is what the conic holds, of the distance from the axis itself.
- `lathe_spec`: what it says is in a plane cubic turned about an axis is what the cubic holds there too, and not what is behind the place
  where the cubic crosses itself.
- `Num.cmp_spec`: of two places on a line, circle or ellipse, however each was found, which comes first is told right, and that
  they are one corner just where they are: no distance within which two are taken for one.
- `bounds_spec`: for every recipe, whatever its surfaces are and however it is put together, the volume of what it has in a
  box lies between the two numbers `Solid.bounds` gives. They come of the recipe alone, with no boundary found. A box that
  surfaces cross is cut by half spaces, whose shares of it are exact (`volume_half`), put together as the recipe puts them
  (`shares_spec`), and what leaves too much open is halved. `Tests.lean` holds each volume that is measured to them.
- `alone_spec`: where two corners came out of different roots, and the kernel says that the surfaces that meet at both have
  but one point in common about them, they are one. Where surfaces touch at a corner it never says so, and the two are
  still told to be one by how near they are, which is not proved.
- `volumeBetween_spec`: so does the whole solid's, where its recipe tells a box, which holds all of it if its parts' own
  do (`extent_spec`), as those of a block, a ball, a cylinder and a ring are proved to. `kernel` writes the two numbers,
  as `volume_between`, beside its reason where it refuses to measure a solid.
- `box_right`, `boxesCommon_right`, `sphere_right`, `cylinder_right`: for these four cases the volume the kernel
  gives, run inside the proof checker, is the volume of the recipe's set of points as Mathlib
  defines volume.

Not proved: that the kernel uses no root rounded (it keeps some as rationals near them); where surfaces cross and what meets them; the trim and the measures in general;
any area; the STEP writer (which writes a crossing that is no conic, and what an ellipse's parallel bounds, by splines
within about 10⁻¹¹ of the size of it). These are tested, not proved: by brep-bench, and by `Tests.lean`, which
holds parts that touch to their exact volumes and random pairs of solids to laws of volume, and whose
STEP files are checked by Open CASCADE. CI runs `Tests.lean` on every pull request, and brep-bench on what is merged to main.
[What main passes now](https://netrondev.github.io/leancad/kernel.html?k=leancad), and
[beside the other kernels](https://netrondev.github.io/leancad/).

### Cases of brep-bench

`BrepBench/boolean/boxes_cut.lean` is brep-bench's case `boolean/boxes-cut`: the solid, and the volume and area it has
to have, after the formulas the bench gives. `lake exe tests` holds the kernel to them exactly, with no tolerance: what it
gives less what the formula gives is to be nothing (`Val.isZero`).

```lean
namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10
```

A new case is a new file, imported and named in `BrepBench.lean`. Only those belong here whose measures the bench gives as a
formula and the kernel tells exactly; the whole bench has the rest.

## Where it is not exact

- (Two surfaces of the second degree that cross in plane curves are found to, by the two planes there are among all `s - λ t`.)
- The crossing of a round cylinder with a surface of the second degree, alike on two sides, or of a cone with a ball, is a
  curve of its own (`Along.lean`), with no floating point: a place on it is a turn about the axis and a root, its point exact;
  where a further surface meets it is the roots of one polynomial in the tangent of half the angle, by `Alg`, every place once and
  in order; its corners where the roots are one are told from a quadratic in the cosine; its pieces go from corner to corner
  along a root, in the order of the angles (`ahead_before`), and which are edges is told by the sides of the surfaces at a
  place within each, exactly. Where a further surface meets it at a place no square roots say, how many corners there are is
  exact, and each is at a rational turn near it, on the crossing itself.
- Any other crossing that is no line, circle, ellipse, parabola or hyperbola, or a hyperbola whose asymptotes take a root
  within a root, is followed in floating point, good to about 10⁻⁹, and so are the corners where such a curve is met. Where a
  line, circle or ellipse is met at a place that no square roots say, how many corners there are is exact, and each is a
  rational near where it is. Corners on one such curve are told apart by what they are. Those on two curves, or on one that is
  followed, are taken as one within `Tol.corner` of the solid's size, if either is known only nearly. Which pieces are edges is
  still told by the sides of the surfaces, but there with a tolerance. Of brep-bench's cases none keeps such an edge: those
  that follow one (crossings with a torus) find none of it in their faces.
- A solid with a crossing for an edge is measured exactly all round or from one corner that square roots tell to another.
  Where a corner is known only nearly, where neither surface is a round cylinder, and on the face of a torus, it has no exact
  volume.
- All that is bounded by sheets: sweeps, screws, lofts, splines, threads, and rounds that run along a chain of edges.
- Nothing of this is proved, but that the integrals such a crossing comes to lie in their enclosures.

One input is rounded: an angle in degrees that is no number of square roots. A multiple of 3°, and a half, a quarter
and so on of one, is exact; any other, such as 20° or 50°, is the simplest turn within 10⁻¹⁶ whose cosine and sine
are both rational (`degrees`). All that follows is exact for the angle so taken, and the formulas of `BrepBench/`
take it so too.

### Roots that no square root can say

`Alg.lean` keeps such a number exactly, as the one root a polynomial has between two rationals. Where a line
meets a surface is told so whatever the surface's degree, a torus included:

```lean
def ring : Surf := .torus (vec 0 0 0) (vec 0 0 1) 2 1
#eval (ring.meetsLine (vec (1/2) (-4) (1/3)) (vec (1/5) 1 (-(1/10)))).map (·.map fun x => ((x.within 40).decimal? 10).getD "not told")
-- some ["1.1140788286", "6.3619924879"]: two places, each exact; the decimals are only how it is shown
#eval (ring.meetsLine (vec 3 0 0) (vec 0 1 0)).map (·.map (·.cmpRat 0))
-- some [0]: a line that touches is met once, at 0 exactly
```

Where a line, circle or ellipse meets a surface and no square root says where, the boundary now takes how
many places there are, and which, from these: a curve that touches is met once, and one that passes by is not
met. Each place is still handed on as a rational near it, so a corner there is known only nearly
([#10](https://github.com/netrondev/leancad/issues/10), item 2).

## What it refuses

- A number whose enclosure does not tell the digits it would be written to: 17 places in a STEP file, 20 in a
  report. The report's are worked out again to more bits first.
- The root of a number that is below zero.
- Some places where surfaces touch so closely that their sides are not told. One is a cylinder whose flat
  end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
- Growing an elliptic cylinder that is cut aslant, and cutting what is told by an ellipse's parallel (a spheroid or an elliptic
  cylinder grown or shrunk, a cylinder cut aslant and grown, a bevel or a round along an elliptic rim) anywhere but along it or past it.
- Growing a conic or a plane cubic turned about an axis, and cutting one but by what is turned about the same axis, or where a polynomial of more than
  the second degree is left to say where. A piece of an outline that is a hyperbola.
- Rounding an elliptic rim wider than where it bends the most, and bevelling one further in than where the ellipse's normals meet.
- An edge rounded or bevelled wider than its faces, an outline, a ball or a cone of no size, and any solid whose boundary, as
  found, does not close.

## Licence

MIT or Apache-2.0, as you choose.
