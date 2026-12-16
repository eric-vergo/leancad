import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.half_torus_open_ends

/-- A half torus shelled open at both ends into a curved pipe. -/
def solid (_ : Unit) : Res Solid := (ring o zAxis 6 2 ∩ halfSpace (vec 0 (-1) 0) 0).shell 0.5 fun s => s.kind = "plane"

def volume (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  let t : Surd := 1 / 2
  π ^ 2 * R * (r ^ 2 - (r - t) ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  let t : Surd := 1 / 2
  2 * π ^ 2 * R * (r + (r - t)) + 2 * π * (r ^ 2 - (r - t) ^ 2)

end BrepBench.shell.half_torus_open_ends
