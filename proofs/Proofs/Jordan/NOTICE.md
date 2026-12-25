# The Jordan curve theorem

The four files here are from [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick), commit 7905cd4, under the
Apache License 2.0 in `LICENSE`:

- `JordanCurve.lean`: a continuous injection of the circle into the plane leaves exactly two connected components
  (`JordanCurve.jordan_curve`), by Maehara's proof from Brouwer's fixed point theorem.
- `JordanCurve/Brouwer.lean`: Brouwer's fixed point theorem in the plane.
- `JordanCurve/Arcs.lean`, `JordanCurve/Counting.lean`: what those use.

Changed: only the imports. The paths go from `JordanPick.JordanCurve` to `Proofs.Jordan.JordanCurve`, and the modules of
Mathlib that a file uses stand in the place of `import Mathlib`.

The specs use it for outlines: the region of a simple closed outline is the bounded one of the two parts.
