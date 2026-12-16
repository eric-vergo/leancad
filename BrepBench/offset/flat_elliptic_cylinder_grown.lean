import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.flat_elliptic_cylinder_grown

/-- A flat elliptic cylinder offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (ovalDrum 10 2).grown 1

def volume (_ : Unit) : Val := steiner (200 * π) (40 * π + 10 * oval 10 2) (10 * π + 1 / 2 * π * oval 10 2) 1

def area (_ : Unit) : Val := steinerArea (40 * π + 10 * oval 10 2) (10 * π + 1 / 2 * π * oval 10 2) 1

end BrepBench.offset.flat_elliptic_cylinder_grown
