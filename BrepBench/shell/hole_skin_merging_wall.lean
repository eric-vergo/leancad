import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.hole_skin_merging_wall

/-- A drilled block shelled with its top open, the bore's tube running into a wall. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 20 10) \ drill 15.5 10 3 (-1) 11).shell 1 (facing zAxis 10)

def volume (_ : Unit) : Val := 1084 + 54 * π - 144 * acos (7 / 8) + 63 * √15 / 4

def area (_ : Unit) : Val := 2248 + 114 * π - 9 * √15 - 72 * acos (7 / 8)

end BrepBench.shell.hole_skin_merging_wall
