import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.elliptic_hole

/-- A block with an elliptic hole, 6 and 3 wide either way. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-12) (-8) 0) (vec 12 8 8) \ ellipticCylinder 6 3 (-1) 9)

def volume (_ : Unit) : Val := 3072 - 144 * π

def area (_ : Unit) : Val := 2 * (24 * 16 - 18 * π) + 2 * 8 * (24 + 16) + 8 * ellipseLength 36 9

end BrepBench.geometry.elliptic_hole
