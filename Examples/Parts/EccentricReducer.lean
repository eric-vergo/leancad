import LeanKernel

/-!
# EccentricReducer

An eccentric pipe reducer from 88.9 to 60.3 mm, flat along its bottom: a loft between two circles.
-/

open LeanKernel Loft

namespace Examples.Parts.EccentricReducer

/-- The loft from a circle of radius `r` to one of radius `s` that is `off` aside. -/
def body (r s off : Surd) (lo hi : Rat) : Built :=
  (Loft.through [.circle r lo, (Outline.circle s hi).moved off 0] (skin := .straight)).built

/-- The hollow reducer. -/
def part : Built := .diff (body 44.45 30.15 14.3 0 90) (body 40.9 26.25 14.3 (-0) 90)

/-- With a smooth skin that leaves both ends square. -/
def smooth : Built :=
  let body := fun (r s : Surd) => (Loft.through [.circle r 0, (Outline.circle s 90).moved 14.3 0] (below :=
      .square) (above := .square)).built
  .diff (body 44.45 30.15) (body 40.9 26.25)

end Examples.Parts.EccentricReducer
