import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.loft.square_to_round_three_times_larger

/-- A square of side 120 blended into a disc of radius 45 that is 90 above it. -/
def solid (_ : Unit) : Res Solid := .ok (squareToRound 3)

def volume (_ : Unit) : Val := 756000 + 60750 * π

def area (_ : Unit) : Val := 9 * squareToRoundArea

end BrepBench.loft.square_to_round_three_times_larger
