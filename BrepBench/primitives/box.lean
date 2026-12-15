import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.box

/-- A box. -/
def shape : Solid := block o (vec 10 20 30)
def solid (_ : Unit) : Res Solid := .ok shape

def volume (_ : Unit) : Val := 10 * 20 * 30

def area (_ : Unit) : Val := 2 * (10 * 20 + 20 * 30 + 10 * 30)

end BrepBench.primitives.box
