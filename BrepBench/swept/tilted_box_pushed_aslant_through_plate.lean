import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.tilted_box_pushed_aslant_through_plate

/-- A box tilted to every axis, pushed obliquely right through a plate. -/
def solid (_ : Unit) : Res Solid :=
  let e := fun (x y z a : Surd) => (vec x y z).smul (a / 3)
    let box := [-1, 1].flatMap fun a => [-1, 1].flatMap fun b => [-1, 1].map fun c =>
      vec (-2) (-1) (-8) + e 2 1 2 (2 * a) + e (-2) 2 1 (3 / 2 * b) + e 1 2 (-2) c
    .ok (block (vec (-15) (-15) 0) (vec 15 15 4) \ slidHull box (vec 4 2 18))

def volume (_ : Unit) : Val :=
  -- The edge vectors, each projected along the push, and the parallelogram area spanned by each pair.
  let flat := fun (x y z : Surd) (a : Surd) => ((x - z * (4 / 18)) * (a / 3), (y - z * (2 / 18)) * (a / 3))
  let l : List (Surd × Surd) := [flat 2 1 2 4, flat (-2) 2 1 3, flat 1 2 (-2) 2]
  let H := ((Brep.pairs l).map fun (p, q) => (p.1 * q.2 - p.2 * q.1).abs).foldl (· + ·) (0 : Surd)
  3600 - 4 * H

def area (_ : Unit) : Val :=
  -- The edge vectors, each projected along the push, and the parallelogram area spanned by each pair.
  let flat := fun (x y z : Surd) (a : Surd) => ((x - z * (4 / 18)) * (a / 3), (y - z * (2 / 18)) * (a / 3))
  let l : List (Surd × Surd) := [flat 2 1 2 4, flat (-2) 2 1 3, flat 1 2 (-2) 2]
  let H := ((Brep.pairs l).map fun (p, q) => (p.1 * q.2 - p.2 * q.1).abs).foldl (· + ·) (0 : Surd)
  -- Each wall is a parallelogram spanned by an edge of the hexagon and the push through the plate.
  let wall := fun (p : Surd × Surd) =>
    let (x, y, z) : Surd × Surd × Surd := (16 / 18, 8 / 18, 4)
    √((p.2 * z) ^ 2 + (p.1 * z) ^ 2 + (p.1 * y - p.2 * x) ^ 2 : Surd)
  2280 - 2 * H + 2 * (l.map wall).foldl (· + ·) (0 : Surd)

end BrepBench.swept.tilted_box_pushed_aslant_through_plate
