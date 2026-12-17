import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.saddle_drum_cut_level_through_its_saddle

/-- A cylindrical drum with a saddle-shaped top, cut horizontally through the saddle's centre. -/
def solid (_ : Unit) : Res Solid := .ok (saddleDrum ∩ halfSpace zAxis 10)

def volume (_ : Unit) : Val := 640 * π - 128

def area (_ : Unit) : Val := 64 * π + (160 * π - 64) + 32 * π + 64 * π / 3 * (2 * √2 - 1)

end BrepBench.singular.saddle_drum_cut_level_through_its_saddle
