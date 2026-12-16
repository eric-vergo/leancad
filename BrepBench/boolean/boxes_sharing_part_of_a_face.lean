import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boxes_sharing_part_of_a_face

/-- A cube on top of a cube, overhanging it. -/
def solid (_ : Unit) : Res Solid := .ok (blockA ∪ block (vec 5 0 10) (vec 15 10 20))

def volume (_ : Unit) : Val := 1000 + 1000

def area (_ : Unit) : Val := 600 + 600 - 2 * 5 * 10

end BrepBench.boolean.boxes_sharing_part_of_a_face
