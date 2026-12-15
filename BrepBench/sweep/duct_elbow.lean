import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.duct_elbow

/-- A hollow square duct elbow. -/
def solid (_ : Unit) : Res Solid :=
  let square := fun (h : Surd) => revolve [(30 - h, -h), (30 + h, -h), (30 + h, h), (30 - h, h)]
  .ok ((square 9 \ square 7).sector 0 1)

def volume (_ : Unit) : Val := (18 ^ 2 - 14 ^ 2) * 30 * π / 2

def area (_ : Unit) : Val := 2 * 128 + 2 * (π / 4) * (39 ^ 2 - 21 ^ 2) + π / 2 * 18 * (39 + 21) + 2 * (π / 4) * (37 ^ 2 - 23 ^ 2) + π / 2 * 14 * (37 + 23)

end BrepBench.sweep.duct_elbow
