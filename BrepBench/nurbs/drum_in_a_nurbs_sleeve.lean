import BrepBench.util
import LeanKernel.Plainer
open LeanKernel Solid BrepBench

namespace BrepBench.nurbs.drum_in_a_nurbs_sleeve

-- The sleeve's bore is the given spline itself.
/-- The union of a drum and a sleeve whose bore is a NURBS cylinder. -/
def solid (_ : Unit) : Res Solid := do
  let h := root 2 / 2
  let round : Array (P2 × Surd) := #[((0, 5), 1), ((-5, 5), h), ((-5, 0), 1), ((-5, -5), h), ((0, -5), 1),
    ((5, -5), h), ((5, 0), 1), ((5, 5), h), ((0, 5), 1)]
  let bore : Spline := ⟨2, 1, #[0, 0, 0, 1/4, 1/4, 1/2, 1/2, 3/4, 3/4, 1, 1, 1], #[0, 0, 1, 1],
    round.map fun ((x, y), w) => #[(vec x y 2, w), (vec x y 8, w)]⟩
  let sleeve := drill 0 0 7 2 8 ∩ (← bore.side (vec 6 0 5))
  return drill 0 0 5 0 10 ∪ sleeve

def volume (_ : Unit) : Val := π * 5 ^ 2 * 10 + π * (7 ^ 2 - 5 ^ 2) * 6

def area (_ : Unit) : Val := 150 * π + 192 * π - 2 * (2 * π * 5 * 6)

end BrepBench.nurbs.drum_in_a_nurbs_sleeve
