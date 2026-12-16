import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.box_with_a_spheroidal_cavity_shrunk

/-- A cube with an oblate spheroidal cavity, offset inward by 1. -/
def solid (_ : Unit) : Res Solid := (block (vec (-10) (-10) (-10)) (vec 10 10 10) \ spheroid 6 3).shrunk 1

def volume (_ : Unit) : Val := 5832 - (144 * π + flatArea + flatBend + 4 * π / 3)

def area (_ : Unit) : Val := 1944 + (flatArea + 2 * flatBend + 4 * π)

end BrepBench.offset.box_with_a_spheroidal_cavity_shrunk
