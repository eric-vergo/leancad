import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.cylinder_parted_both_ways

/-- A cylinder drafted both ways from a parting line. -/
def solid (_ : Unit) : Res Solid := do
  let (c, s) := degrees 3
  return (← (drill 0 0 10 10 20).drafted cylinders zAxis 10 c s) ∪ (← (drill 0 0 10 0 10).drafted cylinders (-zAxis) (-10) c s)

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let r₀ : Surd := 10
  let r₁ : Surd := r₀ - h * tand 3
  2 * π * h * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) / 3

def area (_ : Unit) : Val :=
  let r₀ : Surd := 10
  let h : Surd := 10
  let r₁ : Surd := r₀ - h * tand 3
  2 * π * r₁ ^ 2 + 2 * π * (r₀ + r₁) * h / cosd 3

end BrepBench.draft.cylinder_parted_both_ways
