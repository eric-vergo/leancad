import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.shaft_flat_deleted

/-- A flat milled along a shaft deleted, so that the shaft is whole again. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 20 ∩ halfSpace (vec 0 (-1) 0) 4).edited (without (lying (vec 0 (-1) 0) 4))

def volume (_ : Unit) : Val := π * 5 ^ 2 * 20

def area (_ : Unit) : Val := 2 * π * 5 ^ 2 + 2 * π * 5 * 20

end BrepBench.edit.shaft_flat_deleted
