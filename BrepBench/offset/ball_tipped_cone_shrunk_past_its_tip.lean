import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.ball_tipped_cone_shrunk_past_its_tip

/-- A ball-tipped cone offset inward by more than its tip's radius. -/
def solid (_ : Unit) : Res Solid := do (← ballTipped).shrunk 1.5

def volume (_ : Unit) : Val :=
  let h : Surd := 21 / 2 - 3 / 2 * √5
  π * h ^ 3 / 12

def area (_ : Unit) : Val :=
  let h : Surd := 21 / 2 - 3 / 2 * √5
  π * h ^ 2 * (1 + √5) / 4

end BrepBench.offset.ball_tipped_cone_shrunk_past_its_tip
