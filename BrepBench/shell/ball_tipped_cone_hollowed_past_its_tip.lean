import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.ball_tipped_cone_hollowed_past_its_tip

/-- A ball-tipped cone shelled closed, with a wall thicker than its tip's radius. -/
def solid (_ : Unit) : Res Solid := do (← ballTipped).hollowed 1.5 fun _ => false

def volume (_ : Unit) : Val :=
  let V₀ : Val := π / 3 * (12 - 4 / √5) * (36 + 12 / √5 + 4 / 5) + π / 3 * (1 - 1 / √5) ^ 2 * (2 + 1 / √5)
  let h : Surd := 21 / 2 - 3 / 2 * √5
  V₀ - π * h ^ 3 / 12

def area (_ : Unit) : Val :=
  let A₀ : Val := 36 * π + π * (6 + 2 / √5) * √((6 - 2 / √5) ^ 2 + (12 - 4 / √5) ^ 2) + 2 * π * (1 - 1 / √5)
  let h : Surd := 21 / 2 - 3 / 2 * √5
  A₀ + π * h ^ 2 * (1 + √5) / 4

end BrepBench.shell.ball_tipped_cone_hollowed_past_its_tip
