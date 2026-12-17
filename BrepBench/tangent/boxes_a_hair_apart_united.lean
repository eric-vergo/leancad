import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.boxes_a_hair_apart_united

/-- The union of a block and a copy whose faces stand a hair off its own. -/
def solid (_ : Unit) : Res Solid :=
  .ok (block o (vec 10 6 4) ∪ block (vec (-1e-7) 2e-7 (-1e-5)) (vec 10.000001 5.99999999 4.00000005))

def volume (_ : Unit) : Val := 240 + (10 + 11 / 10 * (1 / 1000000)) * (6 - 21 / 10 * (1 / 10000000)) * (4 + 201 / 200 * (1 / 100000)) - 10 * (6 - 21 / 10 * (1 / 10000000)) * 4

def area (_ : Unit) : Val :=
  let p : Surd := 10 + 11 / 10 * (1 / 1000000)
  let q : Surd := 6 - 21 / 10 * (1 / 10000000)
  let s : Surd := 4 + 201 / 200 * (1 / 100000)
  248 + 2 * (p * q + q * s + s * p) - 2 * 10 * q - 2 * 4 * q - 2 * 10 * 4

end BrepBench.tangent.boxes_a_hair_apart_united
