import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.l_prism_convex_edges

/-- An L prism with its convex edges filleted. Its arms are boxes that overlap in a square column. -/
def solid (_ : Unit) : Res Solid := (extrude [(0, 0), (9, 0), (9, 3), (3, 3), (3, 7), (0, 7)] 0 5).opened 1

def volume (_ : Unit) : Val :=
  let r : Surd := 1
  let h : Surd := 5
  -- The volume of the x by y by z box offset outward by `r`, from **Steiner's formula**.
  let V := fun (x y z : Surd) => x * y * z + 2 * (x * y + y * z + z * x) * r + π * (x + y + z) * r ^ 2 + 4 * π * r ^ 3 / 3
  V 7 1 3 + V 1 5 3 - V 1 1 3 - (1 - π / 4) * ((h - 2 * r) * r ^ 2 + 4 * r ^ 3 / 3) +
    2 * (1 - π / 4) * (5 / 3 - π / 2) * r ^ 3

def area (_ : Unit) : Val :=
  let r : Surd := 1
  let h : Surd := 5
  let S := fun (x y z : Surd) => 2 * (x * y + y * z + z * x) + 2 * π * (x + y + z) * r + 4 * π * r ^ 2
  S 7 1 3 + S 1 5 3 - S 1 1 3 - (1 - π / 4) * (2 * (h - 2 * r) * r + 4 * r ^ 2) -
    2 * ((2 - π / 2) * (π / 2 - 1) - (1 - π / 4)) * r ^ 2

end BrepBench.fillet.l_prism_convex_edges
