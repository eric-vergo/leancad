import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.boss_root_round_deleted

/-- A boss's root fillet deleted, so that the boss meets the plate at a sharp edge. -/
def solid (_ : Unit) : Res Solid := do
(← turnedRound [((0, -4), 0), ((8, -4), 0), ((8, 0), 0), ((3, 0), 1), ((3, 8), 0), ((0, 8), 0)]).edited (without tori)

def volume (_ : Unit) : Val := π * 8 ^ 2 * 4 + π * 3 ^ 2 * 8

def area (_ : Unit) : Val := 2 * π * 8 ^ 2 + 2 * π * 8 * 4 + 2 * π * 3 * 8

end BrepBench.edit.boss_root_round_deleted
