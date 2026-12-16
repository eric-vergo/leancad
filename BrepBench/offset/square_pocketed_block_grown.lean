import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.square_pocketed_block_grown

/-- A block with a square pocket, offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 20 6) \ block (vec 6 6 3) (vec 14 14 7)).grown 1

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 6
  let d : Surd := 1
  let V₀ : Val := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  let w : Surd := 8
  let D : Surd := 3
  V₀ - ((w - 2 * d) ^ 2 * (D - d) + 64 * d - 8 * π * d ^ 2 + 8 * d ^ 3 / 3)

def area (_ : Unit) : Val := 1292 + 112 * π

end BrepBench.offset.square_pocketed_block_grown
