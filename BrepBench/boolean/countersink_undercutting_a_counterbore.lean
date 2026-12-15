import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.countersink_undercutting_a_counterbore

/-- A countersunk hole undercutting a counterbore's wall. -/
def solid (_ : Unit) : Res Solid := .ok <|
  let x : Surd := ratio 599 10
  cuts (drill 0 0 100 (-20) 20) [drill 0 0 60 0 20, drill x 0 (ratio 7 2) (-15) 0,
    frustum (vec x 0 0) (vec x 0 (-4)) 4 0]

def volume (_ : Unit) : Val :=
  let R : Surd := 100
  let Z : Surd := 20
  let B : Surd := 60
  let r : Surd := 7 / 2
  let D : Surd := 15
  let s : Surd := 4
  let k : Surd := s - r
  π * R ^ 2 * 2 * Z - π * B ^ 2 * Z - π * r ^ 2 * (D - k) - π * k * (s ^ 2 + s * r + r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 100
  let Z : Surd := 20
  let B : Surd := 60
  let s : Surd := 4
  let e : Surd := 599 / 10
  let lens : Val := s ^ 2 * acos ((e ^ 2 + s ^ 2 - B ^ 2) / (2 * (e * s))) + B ^ 2 * acos ((e ^ 2 + B ^ 2 - s ^ 2) / (2 * (e * B))) - 1 / 2 * √((B + s - e) * (e + s - B) * (e - s + B) * (e + s + B))
  let r : Surd := 7 / 2
  let D : Surd := 15
  let k : Surd := s - r
  2 * π * R ^ 2 + 4 * π * (R * Z) + 2 * π * (B * Z) + π * s ^ 2 - 2 * lens + 2 * π * r * (D - k) + π * r ^ 2 + π * (s + r) * k * √2

end BrepBench.boolean.countersink_undercutting_a_counterbore
