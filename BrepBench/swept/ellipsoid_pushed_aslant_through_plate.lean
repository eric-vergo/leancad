import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.ellipsoid_pushed_aslant_through_plate

/-- A plate with an ellipsoid pushed obliquely through it. The swept volume is the cylinder enclosing the ellipsoid
along the path. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec (-15) (-15) 0) (vec 15 15 4) \ (← (prim [(.egg (vec (-2) (-1.5) (-4)) (vec 3 0 0) (vec 0 2 0) (vec 0 0 1.5), false)] none).slid (vec 4 3 12))

def volume (_ : Unit) : Val := 3600 - 4 * π * √(9 * 16 + 20.25 * 9 + 36 * 144) / 12

def area (_ : Unit) : Val :=
  -- The semi-axes of the cylinder's section: their squares sum to `sum` and multiply to `product`.
  let sum : Surd := (9 * (9 + 144) + 4 * (16 + 144) + 2.25 * (16 + 9)) / 169
  let product : Surd := (9 * 16 + 20.25 * 9 + 36 * 144) / 169
  let apart := √(sum * sum - 4 * product)
  2280 - 2 * π * √(169 * product) / 12 + 4 * (13 / 12) * ellipseLength ((sum + apart) / 2) ((sum - apart) / 2)

end BrepBench.swept.ellipsoid_pushed_aslant_through_plate
