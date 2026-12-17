import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.open_slot_deleted

/-- An open slot in a block's side deleted, so that the side closes over it. -/
def solid (_ : Unit) : Res Solid :=
  (cuts (block o (vec 20 10 10)) [block (vec 8 (-1) (-1)) (vec 12 5 11), drill 10 5 2 (-1) 11]).edited (without (cylinders +++ lying (vec 1 0 0) 8 +++ lying (vec (-1) 0 0) (-12) +++ lying (vec 1 0 0) 12 +++ lying (vec (-1) 0 0) (-8)))

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.open_slot_deleted
