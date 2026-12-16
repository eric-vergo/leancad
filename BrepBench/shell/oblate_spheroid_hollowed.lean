import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.oblate_spheroid_hollowed

/-- An oblate spheroid shelled closed, with walls 1 thick. -/
def solid (_ : Unit) : Res Solid := do return spheroid 6 3 \ (← (spheroid 6 3).shrunk 1)

def volume (_ : Unit) : Val := flatArea - flatBend + 4 * π / 3

def area (_ : Unit) : Val := 2 * flatArea - 2 * flatBend + 4 * π

end BrepBench.shell.oblate_spheroid_hollowed
