import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.half_cylinder_every_edge_rounded

/-- Half a cylinder with every edge filleted. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10 ∩ halfSpace (vec 0 (-1) 0) 0).opened 1

def volume (_ : Unit) : Val :=
  let r : Surd := 1
  let R : Surd := 4
  let h : Surd := 8
  let s := √(R ^ 2 - r ^ 2)
  let A := R ^ 2 * acos (r / R) - r * s
  let P := 2 * R * acos (r / R) + 2 * s
  h * (A + P * r + π * r ^ 2) + 2 * (A * r + π * P * r ^ 2 / 4 + 2 * π * r ^ 3 / 3)

def area (_ : Unit) : Val :=
  let r : Surd := 1
  let R : Surd := 4
  let h : Surd := 8
  let s := √(R ^ 2 - r ^ 2)
  let A := R ^ 2 * acos (r / R) - r * s
  let P := 2 * R * acos (r / R) + 2 * s
  h * (P + 2 * π * r) + 2 * (A + π * P * r / 2 + 2 * π * r ^ 2)

end BrepBench.fillet.half_cylinder_every_edge_rounded
