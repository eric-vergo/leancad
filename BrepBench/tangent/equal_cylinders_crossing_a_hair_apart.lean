import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.equal_cylinders_crossing_a_hair_apart

/-- The intersection of two equal crossed cylinders, their axes two ten-thousandths apart. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-7) 0 0) (vec 7 0 0) 3.5 ∩ Solid.cylinder (vec 0 (-7) 0.0002) (vec 0 7 0.0002) 3.5)

def volume (_ : Unit) : Val := (crossedBars 3.5 3.5 0.0002 1).1

def area (_ : Unit) : Val :=
  let (_, a, b) := crossedBars 3.5 3.5 0.0002 1
  a + b

end BrepBench.tangent.equal_cylinders_crossing_a_hair_apart
