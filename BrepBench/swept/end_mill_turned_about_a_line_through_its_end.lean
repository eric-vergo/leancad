import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.end_mill_turned_about_a_line_through_its_end

/-- A mill turned a third of a turn about a line that passes through its own flat end. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec (-10) (-10) (-5)) (vec 10 10 0) \
    (← carried (0, 0) (drum 3 6) (vec (3 / 2) 0 (-2)) [.round (0, 0) true (3 / 2 * cosd 120, 3 / 2 * sind 120)])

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
