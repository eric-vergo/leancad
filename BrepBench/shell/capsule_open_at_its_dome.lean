import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.capsule_open_at_its_dome

/-- A capsule's end shelled open at its dome. The walls extend past their own faces to meet it. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10 ∪ ball (vec 0 0 10) 5).hollowed 1 fun s => s.kind = "sphere"

def volume (_ : Unit) : Val := 1000 * π / 3 - (16 * π * 12 + π * 2 ^ 2 * (3 * 5 - 2) / 3)

def area (_ : Unit) : Val := 267 * π

end BrepBench.shell.capsule_open_at_its_dome
