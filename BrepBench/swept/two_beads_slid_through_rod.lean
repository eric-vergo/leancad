import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.two_beads_slid_through_rod

/-- Two overlapping rings side by side, standing on edge, slid up along a rod that both cut into. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- We build them with their axis vertical, then stand them on edge. At each height each is a disc with a hole,
    -- which it sweeps over as it moves.
    let bead := fun (r y : Surd) => carried (0, -r) [.to (6, -r), .arc (6, 0) true (6, r), .to (0, r)] (vec 11.5 (-9) (-y)) [.to (vec 11.5 31 (-y))]
    let groove ← ((← bead 2 0) ∪ (← bead (3 / 2) (3 / 2))).placed o (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)
    return drill 0 0 5 0 20 \ groove

def volume (_ : Unit) : Val :=
  -- In the rod's section, each bead cuts a disc out of it, and the two discs overlap inside it.
  let (a, b) : P2 × P2 := ((11 / 2, 0), (11 / 2, 3 / 2))
  let start : P2 := (5 * (41 / 44), -(5 * √(1 - (41 / 44) ^ 2 : Surd)))
  let meet : P2 := (11 / 2 - 2 * √5 / 3, 4 / 3)
  let (k, h) : Surd × Surd := (221 / 4 / 65, √(25 / (65 / 2) - (221 / 4 / 65) ^ 2 : Surd))
  let stop : P2 := (11 / 2 * k - 3 / 2 * h, 3 / 2 * k + 11 / 2 * h)
  let (A, _) := outlined start [.arc a false meet, .arc b false stop, .arc (0, 0) true start]
  20 * A

def area (_ : Unit) : Val :=
  -- In the rod's section, each bead cuts a disc out of it, and the two discs overlap inside it.
  let (a, b) : P2 × P2 := ((11 / 2, 0), (11 / 2, 3 / 2))
  let start : P2 := (5 * (41 / 44), -(5 * √(1 - (41 / 44) ^ 2 : Surd)))
  let meet : P2 := (11 / 2 - 2 * √5 / 3, 4 / 3)
  let (k, h) : Surd × Surd := (221 / 4 / 65, √(25 / (65 / 2) - (221 / 4 / 65) ^ 2 : Surd))
  let stop : P2 := (11 / 2 * k - 3 / 2 * h, 3 / 2 * k + 11 / 2 * h)
  let (A, L) := outlined start [.arc a false meet, .arc b false stop, .arc (0, 0) true start]
  2 * A + 20 * L

end BrepBench.swept.two_beads_slid_through_rod
