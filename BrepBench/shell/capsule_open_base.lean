import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.capsule_open_base

/-- A capsule's end shelled open at its base, its walls meeting tangentially. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10 ∪ ball (vec 0 0 10) 5).hollowed 1 (facing (-zAxis) 0)

def volume (_ : Unit) : Val := 250 * π + 250 * π / 3 - (160 * π + 128 * π / 3)

def area (_ : Unit) : Val := 271 * π

end BrepBench.shell.capsule_open_base
