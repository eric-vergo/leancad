import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.box_grown

/-- A box offset outward by 1. -/
def solid (_ : Unit) : Res Solid := bench10.grown 1

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let d : Surd := 1
  a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let d : Surd := 1
  2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2

end BrepBench.offset.box_grown
