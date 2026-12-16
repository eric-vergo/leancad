import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.elliptic_cylinder_grown

/-- An elliptic cylinder offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (ovalDrum 5 3).grown 1

def volume (_ : Unit) : Val := steiner (150 * π) (30 * π + 10 * oval 5 3) (10 * π + 1 / 2 * π * oval 5 3) 1

def area (_ : Unit) : Val := steinerArea (30 * π + 10 * oval 5 3) (10 * π + 1 / 2 * π * oval 5 3) 1

end BrepBench.offset.elliptic_cylinder_grown
