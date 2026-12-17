import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.l_tray_with_a_rounded_floor

/-- An L-shaped block with rounded vertical edges and a rounded floor edge, hollowed to a wall 2 thick open at its
top. -/
def solid (_ : Unit) : Res Solid := do
  let block ← drawnRound [((0, 0), 5), ((60, 0), 5), ((60, 20), 5), ((20, 20), 5), ((20, 40), 5), ((0, 40), 5)] 0 20
  let rounded ← block.filleted (atHeight 0) 4
  rounded.hollowed 2 top

/-- `V A L H r` is the volume of a prism of height `H` over an outline of area `A` and length `L`, its floor edge
rounded to radius `r`; `S` is its area without its top. -/
def V (A L H r : Val) : Val := A * H - (1 - π / 4) * r * r * L + π * (5 / 3 - π / 2) * r * r * r
def S (A L H r : Val) : Val := A - r * L + π * r * r + π / 2 * r * L - π * (π - 2) * r * r + L * (H - r)

def volume (_ : Unit) : Val :=
  let (A, L) : Val × Val := (1500 + 25 * π, 140 + 15 * π)
  V A L 20 4 - V (A - 2 * L + 4 * π) (L - 4 * π) 18 2

def area (_ : Unit) : Val :=
  let (A, L) : Val × Val := (1500 + 25 * π, 140 + 15 * π)
  S A L 20 4 + S (A - 2 * L + 4 * π) (L - 4 * π) 18 2 + 2 * L - 4 * π

end BrepBench.shell.l_tray_with_a_rounded_floor
