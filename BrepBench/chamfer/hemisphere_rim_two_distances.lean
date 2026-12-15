import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.hemisphere_rim_two_distances

/-- A hemisphere whose rim is chamfered with two distances. -/
def solid (_ : Unit) : Res Solid := hemisphere.bevelled (atHeight 0) planes (.two 2 1)

def volume (_ : Unit) : Val :=
  let h : Surd := 3 * √11 / 10
  250 * π / 3 - π * (25 * h - h ^ 3 / 3) + π * h * (3 ^ 2 + 3 * (49 / 10) + (49 / 10) ^ 2) / 3

def area (_ : Unit) : Val :=
  let h : Surd := 3 * √11 / 10
  π * 3 ^ 2 + 2 * π * 5 * (5 - h) + π * (3 + 49 / 10) * √((19 / 10) ^ 2 + h ^ 2)

end BrepBench.chamfer.hemisphere_rim_two_distances
