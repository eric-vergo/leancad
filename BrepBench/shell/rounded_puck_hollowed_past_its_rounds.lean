import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.rounded_puck_hollowed_past_its_rounds

/-- A filleted puck shelled closed, with walls thicker than its fillets. -/
def solid (_ : Unit) : Res Solid := do (← puck 2 2).hollowed 3 fun _ => false

def volume (_ : Unit) : Val := 360 * π - 2 * 2 * π * (24 * (1 - π / 4) - 2 * (10 - 3 * π) / 3) - π * 3 ^ 2 * 4

def area (_ : Unit) : Val := 2 * π * 6 * 6 + 2 * π * 4 ^ 2 + 2 * 2 * π * 2 * (4 * π / 2 + 2) + 2 * π * 3 ^ 2 + 2 * π * 3 * 4

end BrepBench.shell.rounded_puck_hollowed_past_its_rounds
