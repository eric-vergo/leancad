import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.blind_bored_block_grown

/-- A block with a blind bore, offset outward by more than the bore's radius, so that the bore closes over. -/
def solid (_ : Unit) : Res Solid := (block (vec (-10) (-10) 0) (vec 10 10 10) \ drill 0 0 3 2 11).grown 4

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  let g : Surd := 4
  let q := √(g ^ 2 - r ^ 2)
  let φ := asin (r / g)
  let V0 := 4000 + 2 * 800 * g + π * 50 * g ^ 2 + 4 * π * g ^ 3 / 3
  V0 - 2 * π * (g * r ^ 2 / 2 - r * (r * q + g ^ 2 * φ) / 2 - (q ^ 3 - g ^ 3) / 3)

def area (_ : Unit) : Val :=
  let r : Surd := 3
  let g : Surd := 4
  let q := √(g ^ 2 - r ^ 2)
  let φ := asin (r / g)
  let A0 := 2 * 800 + 2 * π * 50 * g + 4 * π * g ^ 2
  A0 - π * r ^ 2 + 2 * π * g * (r * φ - g * (1 - q / g))

end BrepBench.offset.blind_bored_block_grown
