import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.loft.square_to_octagon

/-- A square-to-octagon transition, with the square's vertices lofted to the octagon's sides. -/
def solid (_ : Unit) : Res Solid :=
  let square := [vec (-20) (-20) 0, vec 20 (-20) 0, vec 20 20 0, vec (-20) 20 0]
  let octagon : List P2 := [(6, -14), (14, -6), (14, 6), (6, 14), (-6, 14), (-14, 6), (-14, -6), (-6, -14)]
  Solid.loft square (octagon.map fun (x, y) => vec x y 30)

def volume (_ : Unit) : Val := 30 * (1600 + 1120 + 656) / 3

def area (_ : Unit) : Val := 1600 + 656 + 4 * (1 / 2) * (40 + 12) * √(6 ^ 2 + 30 ^ 2) + 4 * (1 / 2) * 8 * √2 * √1100

end BrepBench.loft.square_to_octagon
