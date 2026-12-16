import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.round_shrunk_to_an_edge

/-- A plate with filleted corners, shelled as thick as its fillet radius, so that the inside fillets shrink to edges. -/
def solid (_ : Unit) : Res Solid := do (← tray).hollowed 2 top

def volume (_ : Unit) : Val := 10 * (264 + 4 * π) - 8 * 16 * 10

def area (_ : Unit) : Val := 2 * (264 + 4 * π) + 10 * (52 + 4 * π) + 8 * 52

end BrepBench.shell.round_shrunk_to_an_edge
