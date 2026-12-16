import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.cnc.bull_nose_profile

/-- A bull-nose end mill run around a flower of twelve arcs in three passes, each deeper. -/
def solid (_ : Unit) : Res Solid :=
  do
    let at_ := fun (r : Surd) (a : Nat) => ((60 + r * cosd a, 60 + r * sind a) : P2)
    let d := √(2500 - 1200 * √3)
    -- The path goes around the lobes in one direction and the valleys in the other, between the tangent points of
    -- neighbouring arcs.
    let touch := fun (a b : P2) => ((a.1 + (b.1 - a.1) * 12 / d, a.2 + (b.2 - a.2) * 12 / d) : P2)
    let lap := (List.range 6).flatMap fun k =>
      let lobe := at_ 30 (60 * k); let valley := at_ 40 (60 * k + 30); let next := at_ 30 (60 * (k + 1))
      [Go.round lobe true (touch lobe valley), .round valley false (touch next valley)]
    let here := vec 102 60
    return block (vec 0 0 (-16)) (vec 120 120 0) \
      (← carried (0, 0) [.to (2.5, 0), .arc (2.5, 1.5) true (4, 1.5), .to (4, 25), .to (0, 25)] (here 5)
        ([-4, -8, -10].flatMap (fun z => .to (here z) :: lap ++ [.round (at_ 30 0) true (102, 60)]) ++ [.to (here 5)]))

def volume (_ : Unit) : Val :=
  let d := √(2500 - 1200 * √3)
  let α := acos ((30 ^ 2 + d ^ 2 - 40 ^ 2) / (60 * d))
  let β := acos ((40 ^ 2 + d ^ 2 - 30 ^ 2) / (80 * d))
  let L := 6 * (12 * (2 * π - 2 * α) + 2 * (d - 12) * β)
  120 * 120 * 16 - (2 * 4 * 10 - (4 - π) * 1.5 ^ 2 / 2) * L

def area (_ : Unit) : Val :=
  let d := √(2500 - 1200 * √3)
  let α := acos ((30 ^ 2 + d ^ 2 - 40 ^ 2) / (60 * d))
  let β := acos ((40 ^ 2 + d ^ 2 - 30 ^ 2) / (80 * d))
  let L := 6 * (12 * (2 * π - 2 * α) + 2 * (d - 12) * β)
  2 * (120 * 120 + 2 * 120 * 16) + L * (2 * (10 - 1.5) + π * 1.5 + 2 * (4 - 1.5) - 2 * 4)

end BrepBench.cnc.bull_nose_profile
