import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.elliptic_cylinder

/-- An elliptic cylinder, 5 and 3 wide either way. -/
def solid (_ : Unit) : Res Solid := .ok (ellipticCylinder 5 3 0 10)

def volume (_ : Unit) : Val := 150 * π

def area (_ : Unit) : Val := 30 * π + 10 * ellipseLength 25 9

end BrepBench.geometry.elliptic_cylinder
