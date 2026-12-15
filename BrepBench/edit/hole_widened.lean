import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hole_widened

/-- A plate's hole widened. -/
def solid (_ : Unit) : Res Solid := (block o (vec 40 30 8) \ drill 20 15 5 (-1) 9).edited (widening 2)

def volume (_ : Unit) : Val := (40 * 30 - π * 7 ^ 2) * 8

def area (_ : Unit) : Val := 2 * (40 * 30 - π * 7 ^ 2) + 2 * (40 + 30) * 8 + 2 * π * 7 * 8

end BrepBench.edit.hole_widened
