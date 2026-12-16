import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.sphere

/-- A sphere. -/
def shape : Solid := ball o 5
def solid (_ : Unit) : Res Solid := .ok shape

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 2

end BrepBench.primitives.sphere
