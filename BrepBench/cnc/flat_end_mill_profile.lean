import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.cnc.flat_end_mill_profile

/-- A flat end mill run around a cross with rounded corners in three passes, each deeper. -/
def solid (_ : Unit) : Res Solid :=
  do
    let cross : List P2 := [(45, 10), (75, 10), (75, 30), (100, 30), (100, 60), (75, 60), (75, 80), (45, 80), (45, 60), (20, 60),
      (20, 30), (45, 30)]
    let (start, corners) ← rounding ((cross.drop 1 ++ cross.take 1).map (·, 6))
    let lap := fun (z : Surd) => ((.to start :: corners).map fun l => match l with
      | .arc c ccw p => Go.round c ccw p
      | l => .to (vec l.stop.1 l.stop.2 z))
    let here := vec 60 10
    return block (vec 0 0 (-15)) (vec 120 90 0) \ (← carried (0, 0) (drum 3 20) (here 5)
      ([-3, -6, -9].flatMap (fun z => .to (here z) :: lap z ++ [.to (here z)]) ++ [.to (here 5)]))

def volume (_ : Unit) : Val := 120 * 90 * 15 - 2 * 3 * 9 * (156 + 36 * π)

def area (_ : Unit) : Val := 2 * (120 * 90 + 120 * 15 + 90 * 15) + 2 * 9 * (156 + 36 * π)

end BrepBench.cnc.flat_end_mill_profile
