import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.cnc.pocket_with_an_island

/-- A plate machined with three tools: a pocket around an island, a bore in the island, and four drilled holes. -/
def solid (_ : Unit) : Res Solid :=
  do
    let mill := fun (r : Surd) => drum r 30
    -- We move to above a point, plunge to a depth, follow the path, and retract where it ends.
    let cut := fun (z : Surd) (a : P2) (l : List Go) (b : P2) => .to (vec a.1 a.2 5) :: .to (vec a.1 a.2 z) :: l ++ [Go.to (vec b.1 b.2 5)]
    -- One raster pass, from the wall's toolpath across, or to the island's toolpath and on past it.
    let pass := fun (z : Surd) (y : Nat) =>
      let off : Int := max 0 (max (32 - y) (y - 78))
      let x : Surd := 32 - root (49 - off * off).toNat
      let w : Int := 400 - ((y : Int) - 55) * (y - 55)
      let spans : List (Surd × Surd) := if w > 0 then [(x, 60 - root w.toNat), (60 + root w.toNat, 160 - x)] else [(x, 160 - x)]
      let y := Surd.ofRat y
      spans.flatMap fun (a, b) => cut z (a, y) [.to (vec b y z)] (b, y)
    let pocket := [-4, -8, -12].flatMap fun z =>
      (List.range 15).flatMap (fun k => pass z (26 + 4 * k)) ++
      cut z (80, 25) [.to (vec 128 25 z), .round (128, 32) true (135, 32), .to (vec 135 78 z), .round (128, 78) true (128, 85),
        .to (vec 32 85 z), .round (32, 78) true (25, 78), .to (vec 25 32 z), .round (32, 32) true (32, 25), .to (vec 80 25 z)] (80, 25) ++
      cut z (80, 55) [.round (60, 55) false (80, 55)] (80, 55)
    let bore := [-3, -6].flatMap fun z =>
      [.to (vec 60 55 z), .to (vec 66 55 z), .round (60, 55) true (66, 55), Go.to (vec 60 55 z)]
    let holes := [((8, 8) : P2), (152, 8), (152, 102), (8, 102)].flatMap fun (x, y) =>
      [5, -5, 2, -10, 2, -14, 5].map fun z => Go.to (vec x y z)
    let cuts ← [carried (0, 0) (mill 5) (vec (32 - root 13) 26 5) pocket,
      carried (0, 0) (mill 3) (vec 60 55 5) (bore ++ [.to (vec 60 55 5)]),
      carried (0, 0) [.to (4, 4), .to (4, 30), .to (0, 30)] (vec 8 8 5) holes].mapM id
    return (block (vec 0 0 (-20)) (vec 160 110 0)).cuts cuts

def volume (_ : Unit) : Val :=
  160 * 110 * 20 - 12 * (8400 - (4 - π) * 12 ^ 2 - π * 15 ^ 2) - π * 9 ^ 2 * 6 - 4 * (π * 4 ^ 2 * 10 + π * 4 ^ 2 * 4 / 3)

def area (_ : Unit) : Val :=
  2 * (160 * 110 + 160 * 20 + 110 * 20) + 12 * (284 + 24 * π) + 12 * (30 * π) + 2 * π * 9 * 6 + 4 * (2 * π * 4 * 10 - π * 4 ^ 2 + π * 4 * (4 * √2))

end BrepBench.cnc.pocket_with_an_island
