import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.golf_ball

/-- A sphere with 62 dimples, placed toward an icosahedron's vertices and the midpoints of its edges and faces. -/
def solid (_ : Unit) : Res Solid :=
  let g := (1 + root 5) / 2
    let corners : List P3 := [-1, 1].flatMap fun a => [-g, g].flatMap fun b => [vec 0 a b, vec a b 0, vec b 0 a]
    let near := fun (p q : P3) => (p - q).dot (p - q) = 4
    -- We take each edge and each face once, with its vertices in list order.
    let edges := (Brep.pairs corners).filter fun (p, q) => near p q
    let faces := edges.flatMap fun (p, q) => ((corners.dropWhile (· != q)).drop 1).filterMap fun r =>
      if near p r && near q r then some (p + q + r) else none
    .ok ((ball o 10).cuts ((corners ++ edges.map (fun (e : P3 × P3) => e.1 + e.2) ++ faces).map fun (d : P3) => ball (d.smul (10.6 / √(d.dot d))) 1.2))

def volume (_ : Unit) : Val :=
  let (R, ρ, D) : Surd × Surd × Surd := (10, 1.2, 10.6)
  let x := (D ^ 2 + R ^ 2 - ρ ^ 2) / (2 * D)
  let (h, k) : Surd × Surd := (R - x, ρ - (D - x))
  4 * π * R ^ 3 / 3 - 62 * (π * h ^ 2 * (3 * R - h) / 3 + π * k ^ 2 * (3 * ρ - k) / 3)

def area (_ : Unit) : Val :=
  let (R, ρ, D) : Surd × Surd × Surd := (10, 1.2, 10.6)
  let x := (D ^ 2 + R ^ 2 - ρ ^ 2) / (2 * D)
  let (h, k) : Surd × Surd := (R - x, ρ - (D - x))
  4 * π * R ^ 2 - 62 * (2 * π * R * h) + 62 * (2 * π * ρ * k)

end BrepBench.boolean.golf_ball
