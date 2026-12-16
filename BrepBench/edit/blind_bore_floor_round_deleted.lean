import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.blind_bore_floor_round_deleted

/-- A blind bore's floor fillet deleted, so that the floor and the wall meet again. -/
def solid (_ : Unit) : Res Solid := do
(block (vec (-10) (-10) 0) (vec 10 10 10) \ (← turnedRound [((0, 4), 0), ((4, 4), 1), ((4, 11), 0), ((0, 11), 0)])).edited (without tori)

def volume (_ : Unit) : Val := 20 * 20 * 10 - π * 4 ^ 2 * 6

def area (_ : Unit) : Val := 2 * (20 * 20 + 20 * 10 + 20 * 10) - π * 4 ^ 2 + 2 * π * 4 * 6 + π * 4 ^ 2

end BrepBench.edit.blind_bore_floor_round_deleted
