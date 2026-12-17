import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.villarceau_half_torus_ten_thousand_times_larger

/-- The half torus cut in two Villarceau circles, ten thousand times as large. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 50000 30000 ∩ halfSpace (vec (-3) 0 4) 0)

def volume (_ : Unit) : Val := 45000000000000 * π * π

def area (_ : Unit) : Val := 100000000 * (30 * π * π + 50 * π + 48 - 100 * Val.acos (Surd.ofRat (3 / 5)))

end BrepBench.scale.villarceau_half_torus_ten_thousand_times_larger
