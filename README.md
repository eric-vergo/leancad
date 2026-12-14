# leancad

A small B-rep kernel in Lean.

An experiment: a CAD kernel written in Lean 4 that works in exact numbers wherever sums of square
roots can say a thing. There no test has a tolerance, and a solid's volume and area come out in
closed form, such as `250·√2 + 8000/3·π - 6750·acos(1/3)`. Where they cannot, as on the curve two
askew cylinders share, the curve is kept as what defines it and followed in floating point (see
[Where it is not exact](#where-it-is-not-exact)). What it cannot do it refuses, saying why.

```
lake build                        # the kernel: core Lean, no Mathlib
.lake/build/bin/kernel            # every case; `kernel sphere` those with that word in their name
.lake/build/bin/kernel step DIR   # and each as STEP
cd proofs && lake build           # what is proved of it, with Mathlib
```

## How it works

| File | What |
|---|---|
| `Surd.lean` | Numbers: sums of `q √n`, with exact signs, quotients and some roots |
| `Interval.lean`, `Val.lean` | Enclosures; measures in `π`, roots and arc cosines |
| `Surf.lean`, `Curve.lean` | Planes, balls, cylinders, cones, tori, quadrics of revolution, elliptic cylinders; the lines, circles and ellipses they cross in |
| `Trace.lean` | Crossings that are none of these, from the roots one surface's polynomial has on the other's lines or circles |
| `Solid.lean` | A solid as a recipe: within these surfaces, united, met, cut |
| `Brep.lean` | The boundary: each crossing curve cut where a third surface meets it, and each piece told by the signs of exact jets a step to either side |
| `Measure.lean` | Volume and area from the edges (Green, Gauss and Bonnet) |
| `Skin.lean` | Solids grown, shrunk, hollowed and wrapped by a distance |
| `Edit.lean` | Edges bevelled and rounded, sides drafted, faces deleted and moved |
| `Ops.lean`, `Step.lean`, `Cases.lean` | Blocks, balls, extrusion, revolution, placing; STEP; cases of [brep-bench](https://github.com/bmander/brep-bench) |

The trim is the rule of `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): cut along every crossing, then one decision a piece.
`proofs/Proofs/BRep` holds the files copied from there (`Family`, `Boolean`, `Search`). They
state the theory the kernel follows; nothing yet ties them to its code.

## What is proved, and what is not

Proved, on Lean's three standard axioms (`proofs/`):

- `Surd.val_add`, `val_sub`, `val_mul`: the exact numbers add and multiply as the reals they are.
- `box_right`, `boxesCommon_right`, `sphere_right`: for these three cases the volume the kernel
  gives, run inside the proof checker, is the volume of the recipe's set of points as Mathlib
  defines volume.

Not proved: signs, quotients and roots; the enclosures; the trim and the measures in general;
any area; the STEP writer. The other cases are tested, by brep-bench, not proved.
[What main passes now](https://netrondev.github.io/leancad/kernel.html?k=leancad), and
[beside the other kernels](https://netrondev.github.io/leancad/).

## Where it is not exact

- A crossing that is no line, circle or ellipse is followed in floating point, good to about 10⁻⁹,
  and so are the corners where such a curve, or a root within a root, is met. Two corners within
  10⁻⁶ of each other are then taken as one, if either is known only nearly. Which pieces are edges
  is still told by the sides of the surfaces, but there with a tolerance.
- A solid with such an edge has no volume in closed form.
- Nothing of this is proved.

Inputs are rounded in two places:

- An angle in degrees other than a multiple of 30 or 45 is taken to 10⁻¹³, as a turn whose cosine
  and sine are both rational (`degrees`).
- A bevel's end that would need a root within a root is moved along its face by at most 10⁻¹⁵
  (`Side.near`).

Apart from the above, all that follows is exact for the input so rounded.

## What it refuses

- Some places where surfaces touch so closely that their sides are not told.
- Rounds that run along a chain of edges as one, or meet at a corner, but as balls rolled all
  through a solid (`opened`, `filled`).
- Growing a spheroid or an elliptic cylinder.

There are no splines, helices or sweeps.

## Licence

MIT or Apache-2.0, as you choose.
