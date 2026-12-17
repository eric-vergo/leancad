import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.lever_bored_again_flush

/-- A lever whose bore is cut again, flush with what is left of the first bore's wall. -/
def solid (_ : Unit) : Res Solid :=
  .ok ((drill 0 0 12 0 20 \ drill 0 0 8 (-1) 21 ∪ block (vec 0 (-5) 5) (vec 40 5 15)) \ drill 0 0 8 (-1) 21)

def volume (_ : Unit) : Val := π * (12 ^ 2 - 8 ^ 2) * 20 + 10 * (400 - 5 * √119 - 144 * asin (5 / 12))

def area (_ : Unit) : Val := 160 * π + 320 * π + 480 * π - 240 * asin (5 / 12) + 2 * (400 - 5 * √119 - 144 * asin (5 / 12)) + 20 * (40 - √119) + 100

end BrepBench.boolean.lever_bored_again_flush
