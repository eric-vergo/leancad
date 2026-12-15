import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.half_round_groove_knife_edges

/-- A block grooved to two knife edges, both chamfered. -/
def solid (_ : Unit) : Res Solid := knifeGroove.bevelled (atHeight 30) planes (.two 3 3)

def volume (_ : Unit) : Val := 2973 - 15 * √91 + 500 * acos √(1 - (3 / 10) ^ 2) - 125 * π

def area (_ : Unit) : Val := 6173 / 5 - 3 * √91 - 100 * acos √(1 - (3 / 10) ^ 2) + 25 * π + 20 * √(18 - 9 / 5 * √91)

end BrepBench.chamfer.half_round_groove_knife_edges
