import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.skew_cylinders_united

/-- Two equal cylinders crossing skew, their axes `18 / √45` apart and the sine of the angle between them `√(45 / 46)`. -/
def solid (_ : Unit) : Res Solid :=
  .ok <|
    Solid.cylinder (vec 0 0 (-15)) (vec 0 0 15) 7.5 ∪
      Solid.cylinder (vec (-10) (-8) 5) (vec (-10) (-8) 5 + (vec 6 3 (-1)).smul (30 / √46)) 7.5

def volume (_ : Unit) : Val := 2 * π * 7.5 ^ 2 * 30 - (crossedBars 7.5 7.5 (18 / √45) √(45 / 46)).1

def area (_ : Unit) : Val :=
  let (_, a, b) := crossedBars 7.5 7.5 (18 / √45) √(45 / 46)
  2 * (2 * π * 7.5 * 30 + 2 * π * 7.5 ^ 2) - a - b

end BrepBench.boolean.skew_cylinders_united
