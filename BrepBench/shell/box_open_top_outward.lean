import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_open_top_outward

/-- A box shelled outward with its top open, its edges filleted. -/
def solid (_ : Unit) : Res Solid := do return (← bench10.wrapped 1 top) ∩ halfSpace zAxis 6

def volume (_ : Unit) : Val :=
  let t : Surd := 1
  let c : Surd := 6
  let a : Surd := 10
  let b : Surd := 8
  2 * (t * c) * (a + b) + π * t ^ 2 * c + a * b * t + π * t ^ 2 * (a + b) / 2 + 2 * π * t ^ 3 / 3

def area (_ : Unit) : Val := 628 + 33 * π

end BrepBench.shell.box_open_top_outward
