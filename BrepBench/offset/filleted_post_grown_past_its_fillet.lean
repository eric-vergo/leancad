import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.filleted_post_grown_past_its_fillet

/-- A post on a plate, filleted at its base, offset outward past the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do
(← revolvePath (0, -4) [.to (8, -4), .to (8, 0), .to (5, 0), .arc (5, 2) false (3, 2), .to (3, 8), .to (0, 8)]).grown 3

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let P : Val := 256 * π + 192 * π * d + (4 * π + 8 * π ^ 2) * d ^ 2 + 4 * π * d ^ 3 / 3
  P + π * (3 + d) ^ 2 * (8 - d) + 9 * π * d + 3 * π ^ 2 * d ^ 2 / 2 + 2 * π * d ^ 3 / 3

def area (_ : Unit) : Val :=
  let d : Surd := 3
  192 * π + 2 * (4 * π + 8 * π ^ 2) * d + 4 * π * d ^ 2 - π * (3 + d) ^ 2 + 2 * π * (3 + d) * (8 - d) + 9 * π + 3 * π ^ 2 * d + 2 * π * d ^ 2

end BrepBench.offset.filleted_post_grown_past_its_fillet
