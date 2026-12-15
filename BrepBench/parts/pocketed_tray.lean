import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.pocketed_tray

/-- A pocketed tray with four blind-bored standoffs. -/
def solid (_ : Unit) : Res Solid :=
  let tray := block (vec (-36) 0 (-24)) (vec 36 16 24) \ block (vec (-33) (-1) (-21)) (vec 33 13 21)
  let at_ := [(26, 14), (-26, 14), (-26, -14), (26, -14)]
  let rod := fun (r : Surd) ((x, z) : P2) => Solid.cylinder (vec x 5 z) (vec x 13 z) r
  .ok (cuts (unions (tray :: at_.map (rod 5))) (at_.map (rod 2)))

def volume (_ : Unit) : Val := 72 * 48 * 16 - 66 * 42 * 13 + 4 * π * (5 ^ 2 - 2 ^ 2) * 8

def area (_ : Unit) : Val := 2 * 72 * 48 + 2 * (72 + 48) * 16 + 2 * (66 + 42) * 13 + 4 * (2 * π * 5 * 8 + 2 * π * 2 * 8)

end BrepBench.parts.pocketed_tray
