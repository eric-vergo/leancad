import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.oblate_spheroid_grown

/-- An oblate spheroid offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (spheroid 6 3).grown 1

def volume (_ : Unit) : Val := 144 * π + flatArea + flatBend + 4 * π / 3

def area (_ : Unit) : Val := flatArea + 2 * flatBend + 4 * π

end BrepBench.offset.oblate_spheroid_grown
