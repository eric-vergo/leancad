# leancad

A small B-rep kernel in Lean.

An experiment: a CAD kernel written in Lean 4 that works in exact numbers only. No test has a
tolerance, and a solid's volume and area come out in closed form, such as
`250·√2 + 8000/3·π - 6750·acos(1/3)`. What it cannot do exactly it refuses, saying why.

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
| `Solid.lean` | A solid as a recipe: within these surfaces, united, met, cut |
| `Brep.lean` | The boundary: each crossing curve cut where a third surface meets it, and each piece told by the signs of exact jets a step to either side |
| `Measure.lean` | Volume and area from the edges (Green, Gauss and Bonnet) |
| `Ops.lean`, `Step.lean`, `Cases.lean` | Blocks, balls, extrusion, revolution, chamfers; STEP; cases of [brep-bench](https://github.com/bmander/brep-bench) |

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

## What it refuses

Crossings that are no line, circle or ellipse (two cylinders askew), roots within roots, most
tori against other surfaces. There are no splines, fillets, sweeps or general chamfers.

## Licence

MIT or Apache-2.0, as you choose.
