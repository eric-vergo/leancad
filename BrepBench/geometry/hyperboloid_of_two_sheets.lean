import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.hyperboloid_of_two_sheets

/-- A cap of a hyperboloid of two sheets, from its vertex upward. -/
def solid (_ : Unit) : Res Solid := .ok (quadric (-16) 0 (ratio 16 9) 3 6)

def volume (_ : Unit) : Val :=
  let a : Surd := 4
  let c : Surd := 3
  let h : Surd := 6
  π * a ^ 2 * ((h ^ 3 - c ^ 3) / (3 * c ^ 2) - (h - c))

def area (_ : Unit) : Val := 8 * π * (√91 - 2 - 9 / 10 * ln ((10 + √91) / 9)) + 48 * π

end BrepBench.geometry.hyperboloid_of_two_sheets
