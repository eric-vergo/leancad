import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.cross_drilled_cube

/-- A cube drilled through on a grid along all three axes. -/
def solid (_ : Unit) : Res Solid := .ok <|
  let a : List Surd := [ratio 15 2, 15, ratio 45 2]
  let r : Surd := ratio 5 2
  cuts (cube 30) (a.map (fun y => Solid.cylinder (vec (-1) y 15) (vec 31 y 15) r) ++
    a.map (fun x => Solid.cylinder (vec x (-1) 15) (vec x 31 15) r) ++
    a.flatMap fun x => a.map fun y => drill x y r (-1) 31)

def volume (_ : Unit) : Val :=
  let L : Surd := 30
  let r : Surd := 5 / 2
  L ^ 3 - 15 * π * r ^ 2 * L + 27 * 16 * r ^ 3 / 3 - 9 * 8 * (2 - √2) * r ^ 3

def area (_ : Unit) : Val :=
  let L : Surd := 30
  let r : Surd := 5 / 2
  6 * L ^ 2 - 30 * π * r ^ 2 + 15 * 2 * π * (r * L) - 9 * (48 - 24 * (2 - √2)) * r ^ 2

end BrepBench.boolean.cross_drilled_cube
