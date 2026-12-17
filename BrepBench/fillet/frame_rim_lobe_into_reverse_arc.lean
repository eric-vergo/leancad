import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.frame_rim_lobe_into_reverse_arc

/-- A rim filleted where a lobe continues into an arc curving the other way. -/
def solid (_ : Unit) : Res Solid :=
  (extrudePath (5, 0) [.to (30, 0), .arc (30, -5) false (35, -5), .arc (45, -5) true (55, -5), .to (55, 0),
    .arc (60, 0) false (60, 5), .to (75, 5), .arc (75, 10) true (80, 10), .to (80, 35), .arc (75, 35) true (75, 40),
    .to (5, 40), .arc (5, 35) true (0, 35), .to (0, 5), .arc (5, 5) true (5, 0)] 0 10).filleted (atHeight 10) 2

def volume (_ : Unit) : Val := 30570 + 2125 * π / 3 + 21 * π ^ 2

def area (_ : Unit) : Val := 7270 + 457 * π + 21 * π ^ 2

end BrepBench.fillet.frame_rim_lobe_into_reverse_arc
