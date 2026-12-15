import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.spindle_torus

/-- A spindle torus. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 3 5)

def volume (_ : Unit) : Val :=
  let R : Surd := 3
  let r : Surd := 5
  let θ : Val := acos (R / r)
  2 * π * (75 * (π - θ) + 236 / 3)

def area (_ : Unit) : Val :=
  let θ : Val := acos (3 / 5)
  20 * π * (3 * (π - θ) + 4)

end BrepBench.geometry.spindle_torus
