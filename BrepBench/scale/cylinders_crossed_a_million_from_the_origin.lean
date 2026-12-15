import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.cylinders_crossed_a_million_from_the_origin

/-- Two cylinders crossed a million from the origin. -/
def solid (_ : Unit) : Res Solid :=
  let c := vec 600000 (-800000) 0
  let bar := fun (a : P3) => Solid.cylinder (c - a.smul (ratio 10 7)) (c + a.smul (ratio 10 7)) 3
  .ok (bar (vec 2 3 6) ∩ bar (vec 3 (-6) 2))

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  16 * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 3
  16 * r ^ 2

end BrepBench.scale.cylinders_crossed_a_million_from_the_origin
