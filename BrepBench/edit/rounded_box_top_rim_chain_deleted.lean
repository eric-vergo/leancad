import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.rounded_box_top_rim_chain_deleted

/-- A rounded box's top rim fillets deleted, so that the top and the walls meet again all the way round. -/
def solid (_ : Unit) : Res Solid := do
  -- The solid with the filleted rim is every point within 1 of a solid 1 smaller, cut off at its base.
  let core := ← drawnRound [((1, 1), 2), ((19, 1), 2), ((19, 11), 2), ((1, 11), 2)] (-5) 7
  let level := fun s => match s with | .cyl _ a _ => a.z.isZero | .torus .. => true | _ => false
  ((← core.grown 1) ∩ halfSpace (-zAxis) 0).edited (without level)

def volume (_ : Unit) : Val := 8 * (20 * 12 - (4 - π) * 3 ^ 2)

def area (_ : Unit) : Val := 2 * (204 + 9 * π) + 8 * (2 * (14 + 6) + 2 * π * 3)

end BrepBench.edit.rounded_box_top_rim_chain_deleted
