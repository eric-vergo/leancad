import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hemisphere_rim_round_deleted

/-- A hemisphere's rim fillet deleted, so that the flat face and the sphere meet again. -/
def solid (_ : Unit) : Res Solid := do (← roundedHemisphere).edited (without tori)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 2 + π * R ^ 2

end BrepBench.edit.hemisphere_rim_round_deleted
