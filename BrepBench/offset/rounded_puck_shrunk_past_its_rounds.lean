import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.rounded_puck_shrunk_past_its_rounds

/-- A filleted puck offset inward past its fillets' radius. -/
def solid (_ : Unit) : Res Solid := do (← puck 2 2).shrunk 3

def volume (_ : Unit) : Val := π * 3 ^ 2 * 4

def area (_ : Unit) : Val := 2 * π * 3 ^ 2 + 2 * π * 3 * 4

end BrepBench.offset.rounded_puck_shrunk_past_its_rounds
