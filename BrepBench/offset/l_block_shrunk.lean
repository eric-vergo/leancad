import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.l_block_shrunk

/-- An L-shaped plate offset inward by 1. -/
def solid (_ : Unit) : Res Solid := (lBlock 8).shrunk 1

def volume (_ : Unit) : Val :=
  let t : Surd := 8
  let d : Surd := 1
  let A : Surd := 150
  let P : Surd := 70
  let k : Val := 5 - π / 4
  (t - 2 * d) * (A - P * d + k * d ^ 2)

def area (_ : Unit) : Val :=
  let A : Surd := 150
  let P : Surd := 70
  let d : Surd := 1
  let k : Val := 5 - π / 4
  let t : Surd := 8
  2 * (A - P * d + k * d ^ 2) + (t - 2 * d) * (P - 2 * (k * d))

end BrepBench.offset.l_block_shrunk
