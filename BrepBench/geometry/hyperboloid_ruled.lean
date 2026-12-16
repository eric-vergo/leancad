import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.hyperboloid_ruled

/-- A hyperboloid of one sheet given by its rulings, which lean at 45° around a waist of radius 5/√2. -/
def solid (_ : Unit) : Res Solid := .ok (quadric (ratio 25 2) 0 (ratio 1 2) (-5) 5)

def volume (_ : Unit) : Val :=
  let a : Surd := 5 / √2
  let c : Surd := 5
  let h : Surd := 5
  2 * π * a ^ 2 * h * (1 + h ^ 2 / (3 * c ^ 2))

def area (_ : Unit) : Val :=
  let a : Surd := 5 / √2
  let c : Surd := 5
  let h : Surd := 5
  let k := √(a ^ 2 + c ^ 2) / c ^ 2
  2 * π * a * (h * √(1 + k ^ 2 * h ^ 2) + arsinh (k * h) / k) + 50 * π

end BrepBench.geometry.hyperboloid_ruled
