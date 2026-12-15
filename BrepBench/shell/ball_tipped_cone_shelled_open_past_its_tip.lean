import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.ball_tipped_cone_shelled_open_past_its_tip

/-- A ball-tipped cone shelled open at its base, the wall thicker than its tip's radius. -/
def solid (_ : Unit) : Res Solid := do (← ballTipped).hollowed 1.5 (facing (-zAxis) 0)

def volume (_ : Unit) : Val :=
  let V₀ : Val := π / 3 * (12 - 4 / √5) * (36 + 12 / √5 + 4 / 5) + π / 3 * (1 - 1 / √5) ^ 2 * (2 + 1 / √5)
  let H : Surd := 12 - 3 / 2 * √5
  V₀ - π * H ^ 3 / 12

def area (_ : Unit) : Val :=
  let A₀ : Val := 36 * π + π * (6 + 2 / √5) * √((6 - 2 / √5) ^ 2 + (12 - 4 / √5) ^ 2) + 2 * π * (1 - 1 / √5)
  let H : Surd := 12 - 3 / 2 * √5
  A₀ - π * H ^ 2 / 4 + π * H ^ 2 * √5 / 4

end BrepBench.shell.ball_tipped_cone_shelled_open_past_its_tip
