import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.prolate_spheroid_hollowed

/-- A prolate spheroid shelled closed, with walls 1 thick. -/
def solid (_ : Unit) : Res Solid := do return spheroid 3 6 \ (← (spheroid 3 6).shrunk 1)

def volume (_ : Unit) : Val := longArea - longBend + 4 * π / 3

def area (_ : Unit) : Val := 2 * longArea - 2 * longBend + 4 * π

end BrepBench.shell.prolate_spheroid_hollowed
