import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.l_block_grown

/-- An L-shaped plate offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (lBlock 8).grown 1

def volume (_ : Unit) : Val :=
  let t : Surd := 8
  let A : Surd := 150
  let P : Surd := 70
  let d : Surd := 1
  let k : Val := 5 * π / 4 - 1
  t * (A + P * d + k * d ^ 2) + 2 * (A * d + π * (P * d ^ 2) / 4 + 2 * (k * d ^ 3) / 3)

def area (_ : Unit) : Val :=
  let t : Surd := 8
  let P : Surd := 70
  let k : Val := 5 * π / 4 - 1
  let d : Surd := 1
  let A : Surd := 150
  t * (P + 2 * (k * d)) + 2 * (A + π * (P * d) / 2 + 2 * (k * d ^ 2))

end BrepBench.offset.l_block_grown
