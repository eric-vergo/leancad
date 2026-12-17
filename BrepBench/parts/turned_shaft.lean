import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.turned_shaft

/-- A turned shaft with a filleted shoulder. -/
def solid (_ : Unit) : Res Solid :=
  revolvePath (0, 0) [.to (20, 0), .to (20, 60), .to (16, 60), .arc (16, 64) false (12, 64), .to (12, 160), .to (0, 160)]

def volume (_ : Unit) : Val := 116672 * π / 3 - 128 * π ^ 2

def area (_ : Unit) : Val := 5360 * π + 64 * π ^ 2

end BrepBench.parts.turned_shaft
