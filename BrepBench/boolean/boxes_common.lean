import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boxes_common

/-- Two overlapping blocks, their common part. -/
def shape : Solid := blockA ∩ blockB
def solid (_ : Unit) : Res Solid := .ok shape

def volume (_ : Unit) : Val := 5 * 5 * 10

def area (_ : Unit) : Val := 2 * 25 + 20 * 10

end BrepBench.boolean.boxes_common
