import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.grazing_cylinders

/-- The cushion-shaped overlap of two crossed cylinders, a hundredth deep. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-15) 0 0) (vec 15 0 0) 5 ∩ Solid.cylinder (vec 0 (-15) 9.99) (vec 0 15 9.99) 5)

def volume (_ : Unit) : Val := (crossedBars 5 5 9.99 1).1

def area (_ : Unit) : Val :=
  let (_, a, b) := crossedBars 5 5 9.99 1
  a + b

end BrepBench.tangent.grazing_cylinders
