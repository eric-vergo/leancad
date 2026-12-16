import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.reuleaux_tetrahedron

/-- A Reuleaux tetrahedron, the intersection of four balls. -/
def solid (_ : Unit) : Res Solid := .ok <|
  ball o 10 ∩ ball (vec 10 0 0) 10 ∩ ball (vec 5 (5 * root 3) 0) 10 ∩
    ball (vec 5 (ratio 5 3 * root 3) (ratio 10 3 * root 6)) 10

def volume (_ : Unit) : Val :=
  let s : Surd := 10
  s ^ 3 * (3 * √2 + 32 * π - 81 * acos (1 / 3)) / 12

def area (_ : Unit) : Val :=
  let s : Surd := 10
  s ^ 2 * (8 * π - 18 * acos (1 / 3))

end BrepBench.boolean.reuleaux_tetrahedron
