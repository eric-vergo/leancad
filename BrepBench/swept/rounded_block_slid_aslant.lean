import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.rounded_block_slid_aslant

/-- A block with every edge filleted, slid obliquely. -/
def solid (_ : Unit) : Res Solid :=
  -- (The fillets wrap around the region swept by the block inside them.)
    let corners := [1, 9].flatMap fun x => [1, 5].flatMap fun y => [1, 3].map fun z => (vec x y z : P3)
    (slidHull corners (vec 8 5 3)).grown 1

def volume (_ : Unit) : Val :=
  let (a, b, c) : Surd × Surd × Surd := (8, 4, 2)
  let (x, y, z) : Surd × Surd × Surd := (8, 5, 3)
  let d := √(x ^ 2 + y ^ 2 + z ^ 2)
  a * b * c + x * b * c + y * c * a + z * a * b + (2 * (a * b + b * c + c * a) + 2 * (a * √(y ^ 2 + z ^ 2) + b * √(x ^ 2 + z ^ 2) + c * √(x ^ 2 + y ^ 2))) + π * (a + b + c + d) + 4 * π / 3

def area (_ : Unit) : Val :=
  let (a, b, c) : Surd × Surd × Surd := (8, 4, 2)
  let (x, y, z) : Surd × Surd × Surd := (8, 5, 3)
  let d := √(x ^ 2 + y ^ 2 + z ^ 2)
  2 * (a * b + b * c + c * a) + 2 * (a * √(y ^ 2 + z ^ 2) + b * √(x ^ 2 + z ^ 2) + c * √(x ^ 2 + y ^ 2)) + 2 * π * (a + b + c + d) + 4 * π

end BrepBench.swept.rounded_block_slid_aslant
