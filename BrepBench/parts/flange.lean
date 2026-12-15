import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.flange

/-- A bored mounting flange with six bolt holes. -/
def solid (_ : Unit) : Res Solid :=
  let hole := fun (a : Rat) => let (c, s) := degrees a; drill (24 * c) (24 * s) 3 (-1) 7
  .ok (cuts (drill 0 0 32 0 6 ∪ drill 0 0 15 6 16) (drill 0 0 8 (-1) 17 :: [0, 60, 120, 180, 240, 300].map hole))

def volume (_ : Unit) : Val := π * (32 ^ 2 - 8 ^ 2) * 6 + π * (15 ^ 2 - 8 ^ 2) * 10 - 6 * π * 3 ^ 2 * 6

def area (_ : Unit) : Val := π * (32 ^ 2 - 8 ^ 2) + π * (32 ^ 2 - 15 ^ 2) + π * (15 ^ 2 - 8 ^ 2) + 2 * π * 32 * 6 + 2 * π * 15 * 10 + 2 * π * 8 * 16 - 12 * π * 3 ^ 2 + 6 * 2 * π * 3 * 6

end BrepBench.parts.flange
