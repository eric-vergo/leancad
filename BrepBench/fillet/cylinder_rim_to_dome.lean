import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.cylinder_rim_to_dome

/-- A cylinder whose rim is filleted into a dome. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).filleted (atHeight 10) 5

def volume (_ : Unit) : Val := π * 5 ^ 2 * 5 + 2 / 3 * π * 5 ^ 3

def area (_ : Unit) : Val := π * 5 ^ 2 + 2 * π * 5 * 5 + 2 * π * 5 ^ 2

end BrepBench.fillet.cylinder_rim_to_dome
