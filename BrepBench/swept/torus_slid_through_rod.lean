import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.torus_slid_through_rod

/-- A torus standing on edge, slid up along a rod that its rim cuts into. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- We build it with its axis vertical, then stand it on edge. At each height it is a disc with a hole, which it
    -- sweeps over as it moves.
    let groove ← carried (0, -2) [.to (6, -2), .arc (6, 0) true (6, 2), .to (0, 2)] (vec 11.5 (-9) 0) [.to (vec 11.5 29 0)]
    return drill 0 0 5 0 20 \ (← groove.upright)

def volume (_ : Unit) : Val :=
  let α := acos (41 / 44)
  let β := acos (37 / 88)
  let lens := 25 * α + 4 * β - 5.5 * 5 * √(1 - (41 / 44) ^ 2)
  π * 5 ^ 2 * 20 - 20 * lens

def area (_ : Unit) : Val :=
  let α := acos (41 / 44)
  let β := acos (37 / 88)
  let lens := 25 * α + 4 * β - 5.5 * 5 * √(1 - (41 / 44) ^ 2)
  2 * (π * 5 ^ 2 - lens) + 20 * (2 * π * 5 - 2 * 5 * α) + 20 * (2 * 2 * β)

end BrepBench.swept.torus_slid_through_rod
