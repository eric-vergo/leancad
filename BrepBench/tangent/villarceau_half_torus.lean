import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.villarceau_half_torus

/-- The half of a torus below the plane that touches its tube from above on one side and from below on the other, and so cuts it in two circles (Villarceau's). -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 5 3 ∩ halfSpace (vec (-3) 0 4) 0)

def volume (_ : Unit) : Val := 45 * π * π

def area (_ : Unit) : Val := 30 * π * π + 50 * π + 48 - 100 * Val.acos (Surd.ofRat (3 / 5))

end BrepBench.tangent.villarceau_half_torus
