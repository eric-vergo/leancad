import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.rounded_hemisphere_hollowed_past_its_round

/-- A hemisphere with its rim filleted, shelled closed with walls thicker than the fillet. -/
def solid (_ : Unit) : Res Solid := do (← roundedHemisphere).hollowed 2 fun _ => false

def volume (_ : Unit) : Val := π * (16 * 5 / 4 - (1 / 4 ^ 3 + 1) / 3 + √15 * (√15 / 16 + acos (-(1 / 4)))) + π * (25 * 15 / 4 - (5 ^ 3 - (5 / 4) ^ 3) / 3) - π * 1 ^ 2 * (3 * 3 - 1) / 3

def area (_ : Unit) : Val := π * 15 + 2 * π * 5 * (5 - 5 / 4) + 2 * π * (√15 * acos (-(1 / 4)) + 1 + 1 / 4) + 2 * π * 3 * 1 + π * (3 ^ 2 - 2 ^ 2)

end BrepBench.shell.rounded_hemisphere_hollowed_past_its_round
