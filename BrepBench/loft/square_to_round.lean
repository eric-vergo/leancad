import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.loft.square_to_round

/-- A square of side 40 blended into a disc of radius 15 that is 30 above it. -/
def solid (_ : Unit) : Res Solid := .ok (squareToRound 1)

def volume (_ : Unit) : Val := 28000 + 2250 * π

def area (_ : Unit) : Val := squareToRoundArea

end BrepBench.loft.square_to_round
