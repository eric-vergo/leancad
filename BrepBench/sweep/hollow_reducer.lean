import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.hollow_reducer

/-- A hollow square reducer. -/
def solid (_ : Unit) : Res Solid := do
  let square := fun (h y : Surd) => [vec (-h) y (-h), vec h y (-h), vec h y h, vec (-h) y h]
  return (← Solid.loft (square 12 0) (square 6 40)) \ (← Solid.loft (square 10 0) (square 4 40))

def volume (_ : Unit) : Val := 40 / 3 * (24 ^ 2 + 12 ^ 2 + 24 * 12) - 40 / 3 * (20 ^ 2 + 8 ^ 2 + 20 * 8)

def area (_ : Unit) : Val := 24 ^ 2 - 20 ^ 2 + (12 ^ 2 - 8 ^ 2) + 4 * ((24 + 12) / 2 + (20 + 8) / 2) * √(40 ^ 2 + 6 ^ 2)

end BrepBench.sweep.hollow_reducer
