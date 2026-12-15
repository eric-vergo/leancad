import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.box_minus_through_cylinder

/-- A cube drilled through. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ drill 5 5 3 (-1) 11)

def volume (_ : Unit) : Val := 10 ^ 3 - π * 3 ^ 2 * 10

def area (_ : Unit) : Val := 600 - 2 * 9 * π + 2 * π * 3 * 10

end BrepBench.boolean.box_minus_through_cylinder
