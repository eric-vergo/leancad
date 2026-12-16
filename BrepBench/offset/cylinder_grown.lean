import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.cylinder_grown

/-- A cylinder offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).grown 1

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 10
  let d : Surd := 1
  π * R ^ 2 * h + (2 * π * (R * h) + 2 * π * R ^ 2) * d + (π * h + π ^ 2 * R) * d ^ 2 + 4 * π * d ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 10
  let d : Surd := 1
  2 * π * (R * h) + 2 * π * R ^ 2 + 2 * (π * h + π ^ 2 * R) * d + 4 * π * d ^ 2

end BrepBench.offset.cylinder_grown
