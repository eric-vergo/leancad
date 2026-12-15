import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.sphere_skin

/-- A closed spherical sheet thickened into a hollow ball. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened { of := ball o 5 } 1 0

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  4 * π * ((R + t) ^ 3 - R ^ 3) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  4 * π * ((R + t) ^ 2 + R ^ 2)

end BrepBench.thicken.sphere_skin
