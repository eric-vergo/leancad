import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.torus_grown_to_its_hole

/-- A torus offset outward just to its hole. -/
def solid (_ : Unit) : Res Solid := (ring o zAxis 4 2).sharply 2 fun _ => false

def volume (_ : Unit) : Val :=
  let R : Surd := 4
  2 * π ^ 2 * R ^ 3

def area (_ : Unit) : Val :=
  let R : Surd := 4
  4 * π ^ 2 * R ^ 2

end BrepBench.offset.torus_grown_to_its_hole
