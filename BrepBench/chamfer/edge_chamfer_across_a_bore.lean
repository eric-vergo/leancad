import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.edge_chamfer_across_a_bore

/-- A block's edge chamfered across the mouth of a bore that comes nearer the front than the chamfer reaches. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 40 30 20) \ drill 20 6 4 (-1) 21).bevelled (fun p => p.y = 0 && p.z = 20) planes (.two 5 5)

def volume (_ : Unit) : Val := let α := acos (1 / 4); let g := 16 * α - √15; 40 * 30 * 20 - 25 / 2 * 40 - (320 * π - (10 * √15 - g))

def area (_ : Unit) : Val := let α := acos (1 / 4); let g := 16 * α - √15; 2 * (600 - 25 / 2) + 600 + 800 + (1200 - 16 * π) + (1000 - 16 * π + g) + √2 * (200 - g) + 160 * π - 8 * (√15 - α)

end BrepBench.chamfer.edge_chamfer_across_a_bore
