import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.plate_cross_drilled_through_its_holes

/-- A plate with two holes, then drilled lengthwise through both of them. -/
def solid (_ : Unit) : Res Solid :=
  .ok <|
    cuts (block o (vec 14 8 4)) [drill 3.5 4 1.25 (-1) 5, drill 10.5 4 1.25 (-1) 5, Solid.cylinder (vec (-1) 4.5 2) (vec 15 4.5 2) 1.4]

def volume (_ : Unit) : Val := 14 * 8 * 4 - 2 * π * 1.25 ^ 2 * 4 - π * 1.4 ^ 2 * 14 + 2 * (crossedBars 1.25 1.4 0.5 1).1

def area (_ : Unit) : Val :=
  let (_, hole, bore) := crossedBars 1.25 1.4 0.5 1
  2 * (14 * 8 - 2 * π * 1.25 ^ 2) + 2 * (8 * 4 - π * 1.4 ^ 2) + 2 * 14 * 4 + 2 * (2 * π * 1.25 * 4 - hole) + (2 * π * 1.4 * 14 - 2 * bore)

end BrepBench.boolean.plate_cross_drilled_through_its_holes
