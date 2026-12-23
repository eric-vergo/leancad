import LeanKernel

/-!
# SquareToRound

A duct piece from a square of 100 mm to a circle of 80 mm, 90 mm high: a loft, and hollow.
-/

open LeanKernel Loft

namespace Examples.Parts.SquareToRound

/-- The part. -/
def part : Built := (Loft.through [.square 100 0, .circle 40 90] (skin := .straight)).built

/-- Hollow, with a wall of 2 mm. -/
def hollow : Built := .diff part (Loft.through [.square 96 0, .circle 38 90] (skin := .straight)).built

/-- With rounded corners at the square end. -/
def roundedEnd : Built := (Loft.through [.rounded 100 100 12 0, .circle 40 90]).built

end Examples.Parts.SquareToRound
