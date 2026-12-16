import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.parabolic_cylinder_rim

/-- A rod whose top rim is shaped to a parabola, 2 across the top and 2 down the side. -/
def solid (_ : Unit) : Res Solid := (Solid.cylinder o (vec 0 0 10) 5).blended (atHeight 10) (fun _ => false) (.two 2 2) 1

def volume (_ : Unit) : Val := 250 * π - 92 / 15 * π

def area (_ : Unit) : Val :=
  -- The blend face's area integrates `ρ = 5 - 2 (1 - t)²` times `4 √(1 - 2 t + 2 t²) dt`.
  114 * π + 2 * π * (33 / 4 + 37 / 8 * √2 * ln (1 + √2))

end BrepBench.fillet.parabolic_cylinder_rim
