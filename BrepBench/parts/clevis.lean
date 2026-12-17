import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.clevis

/-- A clevis: a base with two ears, and a pin's hole through both. -/
def solid (_ : Unit) : Res Solid :=
  let ear := fun (a b : Surd) => block (vec a (-12) 8) (vec b 12 30) ∪ Solid.cylinder (vec a 0 30) (vec b 0 30) 12
  .ok ((block (vec (-20) (-12) 0) (vec 20 12 8) ∪ ear (-12) (-6) ∪ ear 6 12) \ Solid.cylinder (vec (-13) 0 30) (vec 13 0 30) 5)

def volume (_ : Unit) : Val := 14016 + 564 * π

def area (_ : Unit) : Val := 5296 + 452 * π

end BrepBench.parts.clevis
