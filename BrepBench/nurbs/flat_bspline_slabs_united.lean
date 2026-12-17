import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.nurbs.flat_bspline_slabs_united

/-- The unweighted Bézier patch of degree `d` in both directions, with its poles at height `z` over the grid of `xs`
and `ys`. -/
def patch (d : Nat) (xs ys : List Surd) (z : Surd) : Spline :=
  let ks := (List.replicate (d + 1) (0 : Rat) ++ List.replicate (d + 1) 1).toArray
  ⟨d, d, ks, ks, xs.toArray.map fun x => ys.toArray.map fun y => (vec x y z, 1)⟩

/-- Two slabs, one on the other, overlapping over 5 by 7. Each is closed where they touch by a flat spline patch. -/
def solid (_ : Unit) : Res Solid := do
  -- Each slab is the box of its planar faces, cut to the side of its patch that contains it.
  let top ← (patch 3 [0, 2, 7, 10] [0, 4, 5, 10] 4).side (vec 5 5 0)
  let bottom ← (patch 2 [5, 12, 15] [3, 4, 13] 4).side (vec 10 8 7)
  return (block o (vec 10 10 7) ∩ top) ∪ (block (vec 5 3 0) (vec 15 13 7) ∩ bottom)

def volume (_ : Unit) : Val := 10 * 10 * 4 + 10 * 10 * 3

def area (_ : Unit) : Val := 360 + 320 - 2 * (5 * 7)

end BrepBench.nurbs.flat_bspline_slabs_united
