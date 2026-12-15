import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.indexed_pattern

/-- A disk with six holes indexed around it. -/
def solid (_ : Unit) : Res Solid := .ok <|
  let h : Surd := ratio 1 2
  let s : Surd := root 3 * h
  cuts (drill 0 0 20 (-5) 0) ([(1, 0), (h, s), (-h, s), (-1, 0), (-h, -s), (h, -s)].map fun ((c, s) : P2) =>
    drill (12 * c) (12 * s) 2 (-6) 1)

def volume (_ : Unit) : Val := π * 20 ^ 2 * 5 - 6 * π * 2 ^ 2 * 5

def area (_ : Unit) : Val := 2 * (π * 20 ^ 2 - 6 * π * 2 ^ 2) + 2 * π * 20 * 5 + 6 * 2 * π * 2 * 5

end BrepBench.boolean.indexed_pattern
