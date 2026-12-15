import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.hole_through_post_at_plate_edge

/-- A hole through a post standing across a plate's edge, both rims chamfered. -/
def solid (_ : Unit) : Res Solid :=
  let post := block (vec (-50) (-50) 0) (vec 50 50 20) ∪ drill 45 0 15 0 40
  (post \ drill 45 0 6 (-1) 41).bevelled (fun p => (p.z = 0 || p.z = 40) && (p.x - 45) * (p.x - 45) + p.y * p.y = 36) planes (.two 1.5 1.5)

def volume (_ : Unit) : Val :=
  let L : Surd := 100
  let T : Surd := 20
  let R : Surd := 15
  let H : Surd := 40
  let e : Surd := 5
  let S : Val := R ^ 2 * acos (e / R) - e * √(R ^ 2 - e ^ 2)
  let r : Surd := 6
  let c : Surd := 3 / 2
  L ^ 2 * T + π * R ^ 2 * (H - T) + S * T - π * r ^ 2 * H - 2 * π * (r + c / 3) * c ^ 2

def area (_ : Unit) : Val :=
  let L : Surd := 100
  let R : Surd := 15
  let e : Surd := 5
  let S : Val := R ^ 2 * acos (e / R) - e * √(R ^ 2 - e ^ 2)
  let T : Surd := 20
  let H : Surd := 40
  let r : Surd := 6
  let c : Surd := 3 / 2
  2 * L ^ 2 + 2 * S + 4 * (L * T) - 2 * T * √(R ^ 2 - e ^ 2) + 2 * π * R * (H - T) + 2 * (R * T) * acos (e / R) - 2 * π * (r + c) ^ 2 + 2 * π * r * (H - 2 * c) + 2 * 2 * π * (r + c / 2) * c * √2

end BrepBench.chamfer.hole_through_post_at_plate_edge
