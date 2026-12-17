import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.cube_corner_rounds_deleted

/-- Three fillets meeting at a cube's vertex deleted, along with the spherical corner patch between them. -/
def solid (_ : Unit) : Res Solid := do (cube 10 ∩ (← (block (vec (-9) (-9) (-9)) (vec 8 8 8)).grown 2)).edited (without rounds)

def volume (_ : Unit) : Val := 10 ^ 3

def area (_ : Unit) : Val := 6 * 10 ^ 2

end BrepBench.edit.cube_corner_rounds_deleted
