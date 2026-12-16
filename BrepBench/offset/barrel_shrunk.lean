import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.barrel_shrunk

/-- A sphere cut by two planes, offset inward by 1. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 3 ∩ halfSpace (-zAxis) 3).sharply (-1) fun _ => false

def volume (_ : Unit) : Val := 176 * π / 3

def area (_ : Unit) : Val := 56 * π

end BrepBench.offset.barrel_shrunk
