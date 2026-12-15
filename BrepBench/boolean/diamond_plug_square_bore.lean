import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.diamond_plug_square_bore

/-- A diamond plug in a square through-bore. -/
def solid (_ : Unit) : Res Solid := .ok <|
  (block (vec (-2) (-2) 0) (vec 2 2 1) \ block (vec (-1) (-1) 0) (vec 1 1 1)) ∪
    extrude [(ratio 3 2, 0), (0, ratio 3 2), (ratio (-3) 2, 0), (0, ratio (-3) 2)] 0 1

def volume (_ : Unit) : Val := 16 - 4 * (1 / 8)

def area (_ : Unit) : Val := 31 + 16 + 4 * (1 + √2 / 2)

end BrepBench.boolean.diamond_plug_square_bore
