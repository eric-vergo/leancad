import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.block_end_moved_into_its_hole

/-- A drilled block whose end face is moved back across its hole, which becomes a notch. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 40 30 10) \ drill 30 15 5 (-1) 11).edited (moving (vec 1 0 0) 40 (-12))

def volume (_ : Unit) : Val := let α := acos (2 / 5); 10 * (840 - (25 * α - 2 * √21))

def area (_ : Unit) : Val := let α := acos (2 / 5); 2 * (840 - (25 * α - 2 * √21)) + 10 * (116 - 2 * √21) + 100 * α

end BrepBench.edit.block_end_moved_into_its_hole
