import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.core_drill_pushed_aslant_through_plate

/-- A plate that a ring, 1.5 to 2.5 about a line 30° from upright, is pushed through along that line: it leaves the core. -/
def solid (_ : Unit) : Res Solid :=
  -- (A tube slid along its own axis passes through the tube run on from where it starts to where it stops, which is
  -- through the plate: the core within it stays.)
  let on := vec (sind 30) 0 (cosd 30)
  let bar := Solid.cylinder (vec 0 0 2 - on.smul 18) (vec 0 0 2 + on.smul 18)
  .ok (block (vec (-10) (-10) 0) (vec 10 10 4) \ (bar 2.5 \ bar 1.5))

def volume (_ : Unit) : Val := 1600 - 4 * π * (2.5 ^ 2 - 1.5 ^ 2) / cosd 30

def area (_ : Unit) : Val := 1120 - 2 * π * (2.5 ^ 2 - 1.5 ^ 2) / cosd 30 + 2 * π * (2.5 + 1.5) * 4 / cosd 30

end BrepBench.swept.core_drill_pushed_aslant_through_plate
