import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.elliptic_cylinder_shrunk

/-- An elliptic cylinder offset inward by 1. -/
def solid (_ : Unit) : Res Solid := (ovalDrum 5 3).shrunk 1

def volume (_ : Unit) : Val := 8 * (16 * π - oval 5 3)

def area (_ : Unit) : Val := 2 * (16 * π - oval 5 3) + 8 * (oval 5 3 - 2 * π)

end BrepBench.offset.elliptic_cylinder_shrunk
