import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.end_mill_turned_about_a_line_through_its_end

/-- A mill rotated a third of a turn about a line through its own flat end. -/
def solid (_ : Unit) : Res Solid :=
  do
    let mill := drill (3 / 2) 0 3 (-2) 4
    -- Between where it starts and where it stops, the mill sweeps everything as far from the axis as it reaches.
    let passed := (drill 0 0 (9 / 2) (-2) 4).sector (cosd 120) (sind 120)
    return (block (vec (-10) (-10) (-5)) (vec 10 10 0)).cuts [mill, passed, ← mill.turned (cosd 120) (sind 120)]

def volume (_ : Unit) : Val :=
  let (r, d, b) : Surd × Surd × Surd := (3, 3 / 2, (√(117 / 4 : Surd) - 3 / 2) / 2)
  let θ := 2 * π / 3
  let α := acos ((d ^ 2 + r ^ 2 - b ^ 2) / (2 * d * r))
  let β := acos ((d ^ 2 + b ^ 2 - r ^ 2) / (2 * d * b))
  let lens := r ^ 2 * α + b ^ 2 * β - d * b * √(1 - ((d ^ 2 + b ^ 2 - r ^ 2) / (2 * d * b)) ^ 2 : Surd)
  let S := π * r ^ 2 + 2 * θ * r * d - ((θ - 2 * π) * (b ^ 2 - (r - d) ^ 2) / 2 + lens - π * (r - d) ^ 2)
  2000 - 2 * S

def area (_ : Unit) : Val :=
  let (r, d, b) : Surd × Surd × Surd := (3, 3 / 2, (√(117 / 4 : Surd) - 3 / 2) / 2)
  1200 + 2 * ((r + d) * (2 * π / 3) + 2 * r * acos ((b ^ 2 - d ^ 2 - r ^ 2) / (2 * d * r)))

end BrepBench.swept.end_mill_turned_about_a_line_through_its_end
