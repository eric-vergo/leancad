import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.lemon

/-- A lemon, a circular segment revolved about its chord. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis (-3) 5)

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let r : Surd := 5
  let θ : Val := acos (d / r)
  2 * π * (236 / 3 - 75 * θ)

def area (_ : Unit) : Val :=
  let θ : Val := acos (3 / 5)
  20 * π * (4 - 3 * θ)

end BrepBench.geometry.lemon
