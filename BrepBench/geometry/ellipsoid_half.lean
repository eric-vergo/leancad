import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.ellipsoid_half

/-- The ellipsoid's upper half. -/
def solid (_ : Unit) : Res Solid := .ok (egg ∩ halfSpace (-zAxis) 0)

def volume (_ : Unit) : Val := 48 * π

def area (_ : Unit) : Val := 1 / 2 * eggArea + 24 * π

end BrepBench.geometry.ellipsoid_half
