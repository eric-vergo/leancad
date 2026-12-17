import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.ball_cut_aslant_through_a_pole

/-- A sphere cut obliquely through its pole. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ halfSpace (vec 1 0 1) 5)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := R * (1 - 1 / √2)
  4 * π * R ^ 3 / 3 - π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := R * (1 - 1 / √2)
  4 * π * R ^ 2 - 2 * π * (R * h) + π * R ^ 2 / 2

end BrepBench.singular.ball_cut_aslant_through_a_pole
