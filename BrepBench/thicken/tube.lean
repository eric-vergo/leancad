import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.tube

/-- A cylindrical sheet thickened into a tube. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨drill 0 0 5 (-1) 11, slice 0 10⟩ 1 0

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 1
  π * h * ((R + t) ^ 2 - R ^ 2)

def area (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 1
  2 * π * h * (2 * R + t) + 2 * π * ((R + t) ^ 2 - R ^ 2)

end BrepBench.thicken.tube
