import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.half_round_groove_knife_edges

/-- A block grooved down to two knife edges, both filleted. -/
def solid (_ : Unit) : Res Solid := knifeGroove.filleted (atHeight 30) 3

def volume (_ : Unit) : Val := 3000 - 160 * √15 + 160 * acos (1 / 4) - 35 * π

def area (_ : Unit) : Val := 1300 - 72 * √15 - 128 * acos (1 / 4) + 103 * π

end BrepBench.fillet.half_round_groove_knife_edges
