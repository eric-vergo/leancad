import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.cone_cut_aslant_through_its_apex

/-- A cone cut obliquely through its apex. -/
def solid (_ : Unit) : Res Solid := .ok (frustum o (vec 0 0 10) 5 0 ∩ halfSpace (vec 4 0 1) 10)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let s : Val := r ^ 2 * (2 * π / 3 - √3 / 2) / 2
  let h : Surd := 10
  (π * r ^ 2 - s) * h / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let s : Val := r ^ 2 * (2 * π / 3 - √3 / 2) / 2
  let h : Surd := 10
  π * r ^ 2 - s + 2 / 3 * π * r * √(r ^ 2 + h ^ 2) + 1 / 2 * r * √3 * √(h ^ 2 + r ^ 2 / 4)

end BrepBench.singular.cone_cut_aslant_through_its_apex
