import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.tangent_tee_common

/-- The intersection of two crossing cylinders, the thinner one's wall touching the other's from inside. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-15) 0 0) (vec 15 0 0) 5 ∩ Solid.cylinder (vec 0 (-15) 2) (vec 0 15 2) 3)

def volume (_ : Unit) : Val :=
  -- `acosh (√10 / 2)` equals `asinh (√6 / 2)`.
  96 * √15 - 128 * Val.acosh (√10 / 2)

def area (_ : Unit) : Val :=
  -- `acosh (√10 / 2)` equals `asinh (√6 / 2)`.
  64 * √15 - 32 * Val.acosh (√10 / 2)

end BrepBench.tangent.tangent_tee_common
