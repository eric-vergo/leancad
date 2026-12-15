import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.knife_edge_dish

/-- A cylinder with a knife-edged dish. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 \ ball (vec 0 0 10) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  π * r ^ 2 * h - 2 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  2 * π * (r * h) + π * r ^ 2 + 2 * π * r ^ 2

end BrepBench.tangent.knife_edge_dish
