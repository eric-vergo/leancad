import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.micro_cylinder_rim_rounded_unequally

/-- A rod a tenth of a millimetre long, its top rim worked to a quarter of an ellipse. -/
def solid (_ : Unit) : Res Solid := pin (1 / 20) (1 / 10) (1 / 100) (3 / 100)

def volume (_ : Unit) : Val :=
  let (r, h, a, b) := ((1 / 20 : Surd), (1 / 10 : Surd), (1 / 100 : Surd), (3 / 100 : Surd))
  (r * r * h) * π - 2 * π * (r * a * b * (1 - π / 4) - a * a * b * (5 / 6 - π / 4))

def area (_ : Unit) : Val := 0.0111 * π + 2 * π * pinArc (4 / 100) (1 / 100) (3 / 100)

end BrepBench.scale.micro_cylinder_rim_rounded_unequally
