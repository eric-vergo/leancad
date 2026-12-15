import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boxes_sharing_a_face

/-- Two cubes joined face to face. -/
def solid (_ : Unit) : Res Solid := .ok (blockA ∪ block (vec 10 0 0) (vec 20 10 10))

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.boolean.boxes_sharing_a_face
