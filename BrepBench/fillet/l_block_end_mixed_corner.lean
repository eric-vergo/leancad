import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.l_block_end_mixed_corner

/-- A concave edge filleted, then the chain of three edges it ends in at one end. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- We draw the profile in the xz plane, and it extends along y from 0 to 10.
    let l ← (extrudePath (0, 0) [.to (20, 0), .to (20, 6), .to (8, 6), .arc (8, 8) false (6, 8), .to (6, 20), .to (0, 20)] (-10) 0).upright
    l.filleted (fun p => p.y = 0 && (p.z = 6 || p.x = 6 || (p.x - 8) ^ 2 + (p.z - 8) ^ 2 = 4)) 2

def volume (_ : Unit) : Val := 1984 + 14 * π - π / 2 * (2 * (4 - π) + 2 * (10 - 3 * π) / 3)

def area (_ : Unit) : Val := 1072 + 27 * π + 2 * π ^ 2

end BrepBench.fillet.l_block_end_mixed_corner
