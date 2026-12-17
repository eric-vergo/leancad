import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.hopper_open_at_both_ends

/-- A hopper lofted between two rectangles, shelled open at both ends. -/
def solid (_ : Unit) : Res Solid := do
  let square := [vec (-20) (-20) 0, vec 20 (-20) 0, vec 20 20 0, vec (-20) 20 0]
  let top30 := [vec (-15) (-5) 30, vec 15 (-5) 30, vec 15 5 30, vec (-15) 5 30]
  let hopper ← Solid.loft square top30
  hopper.shell 2 fun s => top s || facing (-zAxis) 0 s

def volume (_ : Unit) : Val :=
  (
  let i := fun (a b : Surd) => 4 * (30 * a * b - 225 * a - 75 * b + 750)
  let (a, b) : Surd × Surd := (20 - √37 / 3, 20 - √5)
  i 20 20 - i a b
  : Surd)

def area (_ : Unit) : Val :=
  (
  let w := fun (a b : Surd) => 2 * √37 / 3 * (30 * b - 225) + 2 * √5 * (30 * a - 75)
  let (a, b) : Surd × Surd := (20 - √37 / 3, 20 - √5)
  w 20 20 + w a b + 4 * (400 - a * b) + 4 * (75 - (a - 5) * (b - 15))
  : Surd)

end BrepBench.shell.hopper_open_at_both_ends
