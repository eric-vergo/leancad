import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.rounded_hemisphere_shrunk_past_its_round

/-- A hemisphere with its rim filleted, offset inward past the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do (← roundedHemisphere).shrunk 1.5

def volume (_ : Unit) : Val :=
  let d : Surd := 3 / 2
  let r : Surd := 5 - d
  let h : Surd := r - d
  π * h ^ 2 * (3 * r - h) / 3

def area (_ : Unit) : Val :=
  let d : Surd := 3 / 2
  let r : Surd := 5 - d
  let h : Surd := r - d
  2 * π * (r * h) + π * (r ^ 2 - d ^ 2)

end BrepBench.offset.rounded_hemisphere_shrunk_past_its_round
