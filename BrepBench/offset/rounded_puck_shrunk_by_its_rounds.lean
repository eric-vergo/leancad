import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.rounded_puck_shrunk_by_its_rounds

/-- A filleted puck offset inward by exactly its fillets' radius. -/
def solid (_ : Unit) : Res Solid := do (← puck 2 2).shrunk 2

def volume (_ : Unit) : Val := π * 4 ^ 2 * 6

def area (_ : Unit) : Val := 2 * π * 4 ^ 2 + 2 * π * 4 * 6

end BrepBench.offset.rounded_puck_shrunk_by_its_rounds
