import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.rounded_tray

/-- A plate with filleted corners, shelled thinner than its fillets. -/
def solid (_ : Unit) : Res Solid := do (← tray).hollowed 1 top

def volume (_ : Unit) : Val := 10 * (264 + 4 * π) - 9 * (212 + π)

def area (_ : Unit) : Val := 2 * (264 + 4 * π) + 10 * (52 + 4 * π) + 9 * (52 + 2 * π)

end BrepBench.shell.rounded_tray
