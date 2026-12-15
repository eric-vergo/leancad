import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.plate_with_holes

/-- A square sheet with two holes, thickened to both sides. -/
def solid (_ : Unit) : Res Solid :=
  let outline := cuts (block (vec (-10) (-10) (-1)) (vec 10 10 1)) [drill (-5) 0 3 (-1) 1, drill 5 0 3 (-1) 1]
  Sheet.thickened ⟨halfSpace zAxis 0, outline⟩ 1 1

def volume (_ : Unit) : Val :=
  let t : Surd := 1
  let s : Surd := 20
  let r : Surd := 3
  2 * t * (s ^ 2 - 2 * π * r ^ 2)

def area (_ : Unit) : Val :=
  let s : Surd := 20
  let r : Surd := 3
  let t : Surd := 1
  2 * (s ^ 2 - 2 * π * r ^ 2) + 4 * s * 2 * t + 2 * 2 * π * r * 2 * t

end BrepBench.thicken.plate_with_holes
