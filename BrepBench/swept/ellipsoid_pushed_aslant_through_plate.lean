import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.ellipsoid_pushed_aslant_through_plate

/-- A plate with an ellipsoid pushed obliquely through it. The swept volume is the cylinder enclosing the ellipsoid
along the path. -/
def solid (_ : Unit) : Res Solid :=
  -- With the ellipsoid as a stretched unit ball, the direction is `(4 / 3, 3 / 2, 8)`. The cylinder passes through
  -- the circle perpendicular to it.
  let (x, y) := ((vec (-3 / 2) (4 / 3) 0).smul (6 / √145), (vec (-32 / 3) (-12) (145 / 36)).smul (36 / √145 / √2449))
  let way : P3 := vec 4 3 12
  let stretched := fun (v : P3) => let p : P3 := vec (3 * v.x) (2 * v.y) (1.5 * v.z); p - way.smul (p.dot way / 169)
  .ok (block (vec (-15) (-15) 0) (vec 15 15 4) \ prim [(.tube (vec (-2) (-1.5) (-4)) (stretched x) (stretched y), false)] none)

def volume (_ : Unit) : Val := 3600 - 4 * π * √(9 * 16 + 20.25 * 9 + 36 * 144) / 12

def area (_ : Unit) : Val :=
  -- The semi-axes of the cylinder's section: their squares sum to `sum` and multiply to `product`.
  let sum : Surd := (9 * (9 + 144) + 4 * (16 + 144) + 2.25 * (16 + 9)) / 169
  let product : Surd := (9 * 16 + 20.25 * 9 + 36 * 144) / 169
  let apart := √(sum * sum - 4 * product)
  2280 - 2 * π * √(169 * product) / 12 + 4 * (13 / 12) * ellipseLength ((sum + apart) / 2) ((sum - apart) / 2)

end BrepBench.swept.ellipsoid_pushed_aslant_through_plate
