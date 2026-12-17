import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.midsphere_common

/-- A cube trimmed by the sphere tangent to its edges. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-5) (-5) (-5)) (vec 5 5 5) ∩ ball o (5 * root 2))

def volume (_ : Unit) : Val :=
  let R : Surd := 5 * √2
  let h : Surd := R - 5
  4 * π * R ^ 3 / 3 - 6 * π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5 * √2
  let h : Surd := R - 5
  4 * π * R ^ 2 - 6 * 2 * π * (R * h) + 6 * π * 5 ^ 2

end BrepBench.tangent.midsphere_common
