import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.rectangle

/-- A rectangular sheet thickened by 2. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨halfSpace zAxis 0, block (vec 0 0 (-1)) (vec 10 8 1)⟩ 2 0

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let t : Surd := 2
  a * b * t

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let t : Surd := 2
  2 * (a * b) + 2 * (a + b) * t

end BrepBench.thicken.rectangle
