import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.half_pipe_outward

/-- A half-pipe sheet thickened away from its axis. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened halfPipe 1 0

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 1
  π * h * ((R + t) ^ 2 - R ^ 2) / 2

def area (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let t : Surd := 1
  π * (h * R) + π * h * (R + t) + π * ((R + t) ^ 2 - R ^ 2) + 2 * (t * h)

end BrepBench.thicken.half_pipe_outward
