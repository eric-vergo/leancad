import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.feature.pad_down_to_cylinder

-- The pad is extended down to the axis, inside the cylinder.
/-- A square pad extruded down to a cylinder. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-20) 0 0) (vec 20 0 0) 10 ∪ block (vec (-3) (-3) 0) (vec 3 3 15))

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let L : Surd := 40
  let a : Surd := 3
  let h : Surd := 15
  let S : Val := a * √(R ^ 2 - a ^ 2) + R ^ 2 * acos √(1 - (a / R) ^ 2)
  π * R ^ 2 * L + 2 * a * (2 * (a * h) - S)

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let L : Surd := 40
  let a : Surd := 3
  let h : Surd := 15
  let S : Val := a * √(R ^ 2 - a ^ 2) + R ^ 2 * acos √(1 - (a / R) ^ 2)
  2 * π * R ^ 2 + 2 * π * (R * L) - 4 * (a * R) * acos √(1 - (a / R) ^ 2) + 4 * a ^ 2 + 2 * (2 * (a * h) - S) + 4 * a * (h - √(R ^ 2 - a ^ 2))

end BrepBench.feature.pad_down_to_cylinder
