import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.torus_inner_half

/-- The inner half of a torus thickened toward its axis into a saddle. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨ring o zAxis 6 2, drill 0 0 6 (-3) 3⟩ 1 0

def volume (_ : Unit) : Val := 30 * π ^ 2 - 76 * π / 3

def area (_ : Unit) : Val := 60 * π ^ 2 - 28 * π

end BrepBench.thicken.torus_inner_half
