import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.rectangular_pyramid_all_edges

/-- A pyramid on a rectangle with every edge rounded, its apex split. -/
def solid (_ : Unit) : Res Solid :=
  (hull [vec (-10) (-6) 0, vec 10 (-6) 0, vec 10 6 0, vec (-10) 6 0, vec 0 0 12]).opened 1.5

def volume (_ : Unit) : Val :=
  let H : Surd := (21 - 3 * √5) / 2
  let b' : Surd := (21 - 3 * √5) / 4
  let a' : Surd := (35 - √61) / 4
  let x' : Surd := (5 * √5 - √61) / 4
  let V' : Surd := 2 / 3 * H * b' * (2 * a' + x')
  let S' : Surd := 4 * a' * b' + 2 * b' * √((a' - x') ^ 2 + H ^ 2) + 2 * (a' + x') * √(b' ^ 2 + H ^ 2)
  let r : Surd := 3 / 2
  let h : Surd := √((a' - x') ^ 2 + b' ^ 2 + H ^ 2)
  let M' : Val := 2 * a' * acos (-(1 / √5)) + 2 * b' * acos (-(5 / √61)) + 2 * h * acos (5 / √305) + x' * acos (-(3 / 5))
  V' + S' * r + M' * r ^ 2 + 4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let a' : Surd := (35 - √61) / 4
  let b' : Surd := (21 - 3 * √5) / 4
  let x' : Surd := (5 * √5 - √61) / 4
  let H : Surd := (21 - 3 * √5) / 2
  let S' : Surd := 4 * a' * b' + 2 * b' * √((a' - x') ^ 2 + H ^ 2) + 2 * (a' + x') * √(b' ^ 2 + H ^ 2)
  let h : Surd := √((a' - x') ^ 2 + b' ^ 2 + H ^ 2)
  let M' : Val := 2 * a' * acos (-(1 / √5)) + 2 * b' * acos (-(5 / √61)) + 2 * h * acos (5 / √305) + x' * acos (-(3 / 5))
  let r : Surd := 3 / 2
  S' + 2 * M' * r + 4 * π * r ^ 2

end BrepBench.fillet.rectangular_pyramid_all_edges
