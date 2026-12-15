import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.box_top_asymmetric

/-- A box with its top edges chamfered unequally. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 10 6)).bevelled (atHeight 6) (facing zAxis 6) (.two 1 2)

def volume (_ : Unit) : Val := 800 + 1028 / 3

def area (_ : Unit) : Val := 200 + 2 * (20 + 10) * 4 + 18 * 8 + 2 * 19 * √5 + 2 * 9 * √5

end BrepBench.chamfer.box_top_asymmetric
