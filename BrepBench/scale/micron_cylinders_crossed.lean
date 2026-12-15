import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.micron_cylinders_crossed

/-- Two cylinders a few microns across, crossed. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-0.01) 0 0) (vec 0.01 0 0) 0.003 ∩ Solid.cylinder (vec 0 (-0.01) 0) (vec 0 0.01 0) 0.003)

def volume (_ : Unit) : Val :=
  let r : Surd := 3 / 1000
  16 * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 1000
  16 * r ^ 2

end BrepBench.scale.micron_cylinders_crossed
