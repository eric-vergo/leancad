import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.slotted_panel

/-- A panel with 108 slots, each a straight slot with round ends, cut one after another. -/
def solid (_ : Unit) : Res Solid :=
  let n := fun (k : Nat) => Surd.ofRat k
  let slot := fun (i j : Nat) =>
    let (x, y) := (n (12 + 16 * i), n (12 + 12 * j))
    block (vec (x - 4) (y - 2) (-1)) (vec (x + 4) (y + 2) 4) ∪ drill (x - 4) y 2 (-1) 4 ∪ drill (x + 4) y 2 (-1) 4
  .ok (cuts (block o (vec 200 120 3)) ((List.range 12).flatMap fun i => (List.range 9).map fun j => slot i j))

def volume (_ : Unit) : Val := 3 * (24000 - 108 * (32 + 4 * π))

def area (_ : Unit) : Val := 2 * (24000 - 108 * (32 + 4 * π)) + 3 * 640 + 3 * 108 * (16 + 4 * π)

end BrepBench.boolean.slotted_panel
