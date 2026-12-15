import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.half_pipe_inward

/-- A half-pipe sheet thickened toward its axis. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened halfPipe 0 2

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 2
  π * h * (R ^ 2 - (R - t) ^ 2) / 2

def area (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 2
  π * (h * R) + π * h * (R - t) + π * (R ^ 2 - (R - t) ^ 2) + 2 * (t * h)

end BrepBench.thicken.half_pipe_inward
