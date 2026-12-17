import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.block_two_rounds_deleted

/-- A block's two top-edge fillets deleted, so that the top and both sides meet again. -/
def solid (_ : Unit) : Res Solid := do
(← (block o (vec 20 10 10)).filleted (fun p => p.z = 10 && (p.y = 0 || p.y = 10)) 2).edited (without cylinders)

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.block_two_rounds_deleted
