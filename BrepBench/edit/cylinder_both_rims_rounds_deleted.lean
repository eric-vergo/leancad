import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.cylinder_both_rims_rounds_deleted

/-- A cylinder's rim fillets deleted, top and bottom, so that the ends and the side meet again. -/
def solid (_ : Unit) : Res Solid := do (← puck 2 2).edited (without tori)

def volume (_ : Unit) : Val := π * 6 ^ 2 * 10

def area (_ : Unit) : Val := 2 * π * 6 ^ 2 + 2 * π * 6 * 10

end BrepBench.edit.cylinder_both_rims_rounds_deleted
