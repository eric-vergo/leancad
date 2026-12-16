import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.l_block_rounded_inside_grown_past_its_round

/-- An L-block with a filleted inside corner, offset outward by more than the fillet's radius. -/
def solid (_ : Unit) : Res Solid :=
  (extrudePath (0, 0) [.to (20, 0), .to (20, 5), .to (9, 5), .arc (9, 9) false (5, 9), .to (5, 15), .to (0, 15)] 0 8).grown 5

def volume (_ : Unit) : Val :=
  let A : Surd := 150
  let P : Surd := 70
  let t : Surd := 8
  let k := 5 * π / 4 - 1
  let r : Surd := 4
  let d : Surd := 5
  let q := √(d ^ 2 - r ^ 2)
  -- What a corner fillet of radius `r` takes in as it is offset outward by `d`.
  let J := r ^ 2 * (d - q) - 2 * r * (π * d ^ 2 / 4 - q * r / 2 - d ^ 2 / 2 * asin (q / d)) + d ^ 2 * (d - q) - (d ^ 3 - q ^ 3) / 3
  t * (A + P * d + k * d ^ 2) + 2 * (A * d + π * P * d ^ 2 / 4 + 2 * k * d ^ 3 / 3) + 2 * (1 - π / 4) * J

def area (_ : Unit) : Val :=
  let A : Surd := 150
  let P : Surd := 70
  let t : Surd := 8
  let k := 5 * π / 4 - 1
  let r : Surd := 4
  let d : Surd := 5
  let q := √(d ^ 2 - r ^ 2)
  t * (P + 2 * k * d) + 2 * (A + π * P * d / 2 + 2 * k * d ^ 2) +
    2 * (1 - π / 4) * (r ^ 2 - 2 * d * r * asin (r / d) + 2 * d * (d - q))

end BrepBench.offset.l_block_rounded_inside_grown_past_its_round
