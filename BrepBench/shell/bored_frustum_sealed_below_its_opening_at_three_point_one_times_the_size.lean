import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.bored_frustum_sealed_below_its_opening_at_three_point_one_times_the_size

/-- A bored cone frustum 3.1 times the size, shelled open at its top, its annular cavity sealed off below the opening. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 12.4) 18.6 9.3 \ drill 0 0 3.1 (-1) 13).shell 3.1 top

def volume (_ : Unit) : Val :=
  let s : Surd := 31 / 10
  592 * π * s ^ 3 / 9

def area (_ : Unit) : Val :=
  let R : Surd := 93 / 5
  let r : Surd := 93 / 10
  let ℓ : Surd := 31 / 2
  let b : Surd := 31 / 10
  let H : Surd := 62 / 5
  let s : Surd := 31 / 10
  π * (R + r) * ℓ + π * (R ^ 2 - b ^ 2) + π * (r ^ 2 - b ^ 2) + 2 * π * (b * H) + π * ((4 * s) ^ 2 - (2 * s) ^ 2) + 2 * π * 2 * s * 8 * s / 3 + π * (4 * s + 2 * s) * 10 * s / 3

end BrepBench.shell.bored_frustum_sealed_below_its_opening_at_three_point_one_times_the_size
