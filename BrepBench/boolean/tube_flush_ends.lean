import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.tube_flush_ends

/-- A tube whose bore is cut flush with its ends. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 \ drill 0 0 3 0 10)

def volume (_ : Unit) : Val := π * (5 ^ 2 - 3 ^ 2) * 10

def area (_ : Unit) : Val := 2 * π * (5 + 3) * 10 + 2 * π * (5 ^ 2 - 3 ^ 2)

end BrepBench.boolean.tube_flush_ends
