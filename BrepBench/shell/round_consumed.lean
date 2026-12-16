import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.round_consumed

/-- A plate with filleted corners, shelled thicker than its fillet radius, so that the inside fillets are consumed. -/
def solid (_ : Unit) : Res Solid := do (← tray).hollowed 3 top

def volume (_ : Unit) : Val := 10 * (264 + 4 * π) - 7 * 14 * 8

def area (_ : Unit) : Val := 2 * (264 + 4 * π) + 10 * (52 + 4 * π) + 7 * 44

end BrepBench.shell.round_consumed
