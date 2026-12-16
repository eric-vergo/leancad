import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.cylinder_rim

/-- A cylinder with its top rim filleted. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).filleted (atHeight 10) 1

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 10
  let r : Surd := 1
  π * R ^ 2 * h - 2 * π * r ^ 2 * ((1 - π / 4) * R - r * (10 - 3 * π) / 12)

def area (_ : Unit) : Val := 150 * π - 9 * π - 10 * π + 2 * π * (4 * π / 2 + 1)

end BrepBench.fillet.cylinder_rim
