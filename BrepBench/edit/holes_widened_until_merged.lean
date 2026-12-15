import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.holes_widened_until_merged

/-- Two holes widened until they merge. -/
def solid (_ : Unit) : Res Solid :=
  (cuts (block o (vec 40 30 8)) [drill 15 15 3 (-1) 9, drill 25 15 3 (-1) 9]).edited (widening 3)

def volume (_ : Unit) : Val :=
  let α : Val := acos (5 / 6)
  let U : Val := 72 * (π - α) + 10 * √11
  8 * (1200 - U)

def area (_ : Unit) : Val :=
  let α : Val := acos (5 / 6)
  let U : Val := 72 * (π - α) + 10 * √11
  2 * (1200 - U) + 140 * 8 + 24 * (π - α) * 8

end BrepBench.edit.holes_widened_until_merged
