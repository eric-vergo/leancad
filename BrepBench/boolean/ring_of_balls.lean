import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.ring_of_balls

/-- Twelve spheres in a circle, each overlapping the next. -/
def solid (_ : Unit) : Res Solid :=
  .ok <|
  let h : Surd := ratio 1 2
  let s : Surd := root 3 * h
  let quarter : List P2 := [(1, 0), (s, h), (h, s)]
  let all := quarter ++ quarter.map (fun (x, y) => (-y, x)) ++ quarter.map (fun (x, y) => (-x, -y)) ++
    quarter.map fun (x, y) => (y, -x)
  unions (all.map fun (x, y) => ball (vec (10 * x) (10 * y) 0) 3)

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  -- The centre-to-centre distance is `2 R sin 15°`.
  let d := 5 * (√6 - √2)
  12 * (4 * π * r ^ 3 / 3) - 12 * (π * (4 * r + d) * (2 * r - d) ^ 2 / 12)

def area (_ : Unit) : Val :=
  let r : Surd := 3
  -- The centre-to-centre distance is `2 R sin 15°`.
  let d := 5 * (√6 - √2)
  12 * (4 * π * r ^ 2) - 2 * 12 * (2 * π * r * (r - d / 2))

end BrepBench.boolean.ring_of_balls
