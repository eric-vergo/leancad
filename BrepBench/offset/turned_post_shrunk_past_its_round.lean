import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.turned_post_shrunk_past_its_round

/-- A turned post with a filleted shoulder, offset inward by 1.5, past the fillet. -/
def solid (_ : Unit) : Res Solid := do (← turnedPost 1).shrunk 1.5

def volume (_ : Unit) : Val :=
  let d : Surd := 3 / 2
  let R : Surd := 5 - d
  let z : Surd := (38 - 5 * d - 4 * R) / 3
  let r : Surd := (38 - 5 * d - 3 * (10 - d)) / 4
  π * R ^ 2 * (z - d) + π * (10 - d - z) * (R ^ 2 + R * r + r ^ 2) / 3

def area (_ : Unit) : Val :=
  let d : Surd := 3 / 2
  let R : Surd := 5 - d
  let z : Surd := (38 - 5 * d - 4 * R) / 3
  let r : Surd := (38 - 5 * d - 3 * (10 - d)) / 4
  π * R ^ 2 + 2 * π * R * (z - d) + π * (R + r) * √((R - r) ^ 2 + (10 - d - z) ^ 2) + π * r ^ 2

end BrepBench.offset.turned_post_shrunk_past_its_round
