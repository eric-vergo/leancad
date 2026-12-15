import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.stepped_shaft

/-- A stepped shaft. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 ∪ drill 0 0 3 10 20)

def volume (_ : Unit) : Val := π * 25 * 10 + π * 9 * 10

def area (_ : Unit) : Val := 25 * π + 16 * π + 9 * π + 2 * π * 5 * 10 + 2 * π * 3 * 10

end BrepBench.boolean.stepped_shaft
