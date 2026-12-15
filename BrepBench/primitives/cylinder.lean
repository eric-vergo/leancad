import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.cylinder

/-- A cylinder. -/
def shape : Solid := Solid.cylinder o (vec 0 0 10) 5
def solid (_ : Unit) : Res Solid := .ok shape

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  π * r ^ 2 * h

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  2 * π * (r * h) + 2 * π * r ^ 2

end BrepBench.primitives.cylinder
