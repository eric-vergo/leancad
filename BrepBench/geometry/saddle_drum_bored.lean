import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.saddle_drum_bored

/-- A cylindrical drum with a saddle-shaped top, bored through. -/
def solid (_ : Unit) : Res Solid := .ok (saddleDrum \ drill 0 0 3 (-1) 15)

def volume (_ : Unit) : Val := 550 * π

def area (_ : Unit) : Val := 275 * π + 128 * π / 3 * (2 * √2 - 73 * √73 / 512)

end BrepBench.geometry.saddle_drum_bored
