import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.edge_round_across_a_square_hole

/-- A block's edge rounded across the mouth of a square hole that comes nearer the front than the round reaches. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 40 30 20) \ block (vec 16 2 (-1)) (vec 24 10 21)).filleted (fun p => p.y = 0 && p.z = 20) 6

def volume (_ : Unit) : Val := let q := 4 * √5 + 18 * asin (2 / 3); 40 * 30 * 20 - (1 - π / 4) * 36 * 40 - 8 * (56 + q + 80)

def area (_ : Unit) : Val := let q := 4 * √5 + 18 * asin (2 / 3); 2 * (600 - 36 * (1 - π / 4)) + 40 * 14 + 40 * 20 + (40 * 30 - 64) + (40 * 24 - 32) + (120 * π - 48 * asin (2 / 3)) + 2 * (136 + q) + 8 * (14 + 2 * √5) + 160

end BrepBench.fillet.edge_round_across_a_square_hole
