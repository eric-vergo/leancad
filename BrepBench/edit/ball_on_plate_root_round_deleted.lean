import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.ball_on_plate_root_round_deleted

/-- A ball standing in a plate, its rounded root deleted: the plate and the ball meet again. -/
def solid (_ : Unit) : Res Solid := do (← ballOnPlate 1).edited (without tori)

def volume (_ : Unit) : Val :=
  let h : Surd := 4
  let R : Surd := 3
  π * 8 ^ 2 * 2 + π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 3
  let h : Surd := 4
  π * 8 ^ 2 + 2 * π * 8 * 2 + (π * 8 ^ 2 - π * 8) + 2 * π * (R * h)

end BrepBench.edit.ball_on_plate_root_round_deleted
