import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.filleted_blind_bore_grown_past_its_fillet

/-- A block with a blind bore filleted at its floor, offset outward past the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do
(← revolvePath (0, 0) [.to (10, 0), .to (10, 8), .to (5, 8), .to (5, 4), .arc (3, 4) false (3, 2), .to (0, 2)]).grown 3

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let B : Val := 800 * π + 360 * π * d + (8 * π + 10 * π ^ 2) * d ^ 2 + 4 * π * d ^ 3 / 3
  B - π * (5 - d) ^ 2 * (6 - d) - π * (25 * d - 5 * π * d ^ 2 / 2 + 2 * d ^ 3 / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 3
  360 * π + 2 * (8 * π + 10 * π ^ 2) * d + 4 * π * d ^ 2 - 25 * π + 2 * π * (5 - d) * (6 - d) + π * (5 - d) ^ 2 + 2 * π * d * (5 * π / 2 - d)

end BrepBench.offset.filleted_blind_bore_grown_past_its_fillet
