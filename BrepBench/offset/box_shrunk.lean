import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.box_shrunk

/-- A box offset inward by 1. -/
def solid (_ : Unit) : Res Solid := bench10.sharply (-1) fun _ => false

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let d : Surd := 1
  let b : Surd := 8
  let c : Surd := 6
  (a - 2 * d) * (b - 2 * d) * (c - 2 * d)

def area (_ : Unit) : Val := 2 * (8 * 6 + 6 * 4 + 4 * 8)

end BrepBench.offset.box_shrunk
