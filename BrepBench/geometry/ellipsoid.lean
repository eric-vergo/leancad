import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.ellipsoid

/-- An ellipsoid with semi-axes 6, 4 and 3. -/
def solid (_ : Unit) : Res Solid := .ok egg

def volume (_ : Unit) : Val := 96 * π

def area (_ : Unit) : Val := eggArea

end BrepBench.geometry.ellipsoid
