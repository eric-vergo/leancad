import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.hemisphere_rim_chamfered_to_its_center

/-- A hemisphere whose rim is chamfered until its flat face is gone. -/
def solid (_ : Unit) : Res Solid := hemisphere.bevelled (atHeight 0) planes (.two 5 1)

def volume (_ : Unit) : Val := 250 * π * (1 - 3 * √11 / 50) / 3

def area (_ : Unit) : Val := 50 * π * (1 - 3 * √11 / 50) + 49 * π / 2

end BrepBench.chamfer.hemisphere_rim_chamfered_to_its_center
