import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.puck_bottom_rounded_shelled_open_past_its_round

/-- A puck with its bottom rim filleted, shelled open at its top past the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do (← puck 2 0).hollowed 3 top

def volume (_ : Unit) : Val := 360 * π - 2 * π * (24 * (1 - π / 4) - 2 * (10 - 3 * π) / 3) - π * 3 ^ 2 * 7

def area (_ : Unit) : Val := 2 * π * 6 * 8 + π * 4 ^ 2 + 2 * π * 2 * (4 * π / 2 + 2) + π * 6 ^ 2 + 2 * π * 3 * 7

end BrepBench.shell.puck_bottom_rounded_shelled_open_past_its_round
