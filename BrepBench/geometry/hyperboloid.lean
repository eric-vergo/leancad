import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.hyperboloid

/-- A hyperboloid of one sheet, between two planes. -/
def solid (_ : Unit) : Res Solid := .ok (quadric 16 0 (ratio 4 9) (-6) 6)

def volume (_ : Unit) : Val :=
  let a : Surd := 4
  let c : Surd := 6
  let h : Surd := 6
  2 * π * a ^ 2 * h * (1 + h ^ 2 / (3 * c ^ 2))

def area (_ : Unit) : Val :=
  let a : Surd := 4
  let c : Surd := 6
  let h : Surd := 6
  let k := √(a ^ 2 + c ^ 2) / c ^ 2
  2 * π * a * (h * √(1 + k ^ 2 * h ^ 2) + arsinh (k * h) / k) + 2 * π * a ^ 2 * (1 + h ^ 2 / c ^ 2)

end BrepBench.geometry.hyperboloid
