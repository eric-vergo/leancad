import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.elliptic_section_cylinder_rim

/-- A rod whose top rim is worked to a quarter of an ellipse, 1 across the top and 3 down the side. -/
def solid (_ : Unit) : Res Solid := pin 5 10 1 3

def volume (_ : Unit) : Val :=
  let (a, b) := ((1 : Surd), (3 : Surd))
  250 * π - 2 * π * (5 * a * b * (1 - π / 4) - a * a * b * (5 / 6 - π / 4))

def area (_ : Unit) : Val := 111 * π + 2 * π * pinArc 4 1 3

end BrepBench.fillet.elliptic_section_cylinder_rim
