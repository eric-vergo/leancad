import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.tetrahedron_grown

/-- A regular tetrahedron offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (hull [vec 3 3 3, vec 3 (-3) (-3), vec (-3) 3 (-3), vec (-3) (-3) 3]).grown 1

def volume (_ : Unit) : Val :=
  let V : Surd := 72
  let S : Surd := 72 * √3
  let d : Surd := 1
  let e : Surd := 6 * √2
  V + S * d + 3 * e * (π - acos (1 / 3)) * d ^ 2 + 4 * π * d ^ 3 / 3

def area (_ : Unit) : Val :=
  let S : Surd := 72 * √3
  let e : Surd := 6 * √2
  let d : Surd := 1
  S + 6 * e * (π - acos (1 / 3)) * d + 4 * π * d ^ 2

end BrepBench.offset.tetrahedron_grown
