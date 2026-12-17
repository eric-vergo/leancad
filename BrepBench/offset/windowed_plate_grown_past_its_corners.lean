import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.windowed_plate_grown_past_its_corners

/-- A plate with a window, offset outward by more than its corner radius. -/
def solid (_ : Unit) : Res Solid := do (block (vec (-20) (-15) 0) (vec 20 15 4) \ (← window (-1) 5)).grown 3

def volume (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 4
  let w : Surd := 20
  let h : Surd := 14
  let r : Surd := 2
  let d : Surd := 3
  let q := √(d ^ 2 - r ^ 2)
  -- What a corner fillet of radius `r` takes in as it is offset outward by `d`.
  let J := r ^ 2 * (d - q) - 2 * r * (π * d ^ 2 / 4 - q * r / 2 - d ^ 2 / 2 * asin (q / d)) + d ^ 2 * (d - q) - (d ^ 3 - q ^ 3) / 3
  let V0 := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  V0 - (c * (w - 2 * d) * (h - 2 * d) + 2 * (w * h * d - π * (w + h) * d ^ 2 / 2 + 8 * d ^ 3 / 3 - (4 - π) * J))

def area (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 4
  let w : Surd := 20
  let h : Surd := 14
  let r : Surd := 2
  let d : Surd := 3
  let q := √(d ^ 2 - r ^ 2)
  let A0 := 2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2
  A0 - 2 * (w * h - (4 - π) * r ^ 2) + c * (2 * (w + h) - 8 * d) +
    2 * (π * (w + h) * d - 8 * d ^ 2 + (2 * π - 8) * d * (r * asin (r / d) - (d - q)))

end BrepBench.offset.windowed_plate_grown_past_its_corners
