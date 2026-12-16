import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.saddle_drum

/-- A cylindrical drum with a saddle-shaped top. -/
def solid (_ : Unit) : Res Solid := .ok saddleDrum

def volume (_ : Unit) : Val := 640 * π

def area (_ : Unit) : Val := 224 * π + 128 * π / 3 * (2 * √2 - 1)

end BrepBench.geometry.saddle_drum
