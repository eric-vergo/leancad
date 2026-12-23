import LeanKernel

/-!
# Handwheel

A handwheel of 160 mm: a round rim, a hub with a bore, and spokes.
-/

open LeanKernel Solid

namespace Examples.Parts.Handwheel

/-- The wheel with `n` round spokes. -/
def wheel (n : Nat) : Solid :=
  let spoke := fun (i : Nat) =>
    let (c, s) := degrees (360 * i / n)
    cylinder (vec (10 * c) (10 * s) 0) (vec (70 * c) (70 * s) 0) 5
  cuts (unions (ring (vec 0 0 0) (vec 0 0 1) 70 10 :: cylinder (vec 0 0 (-12)) (vec 0 0 18) 18 ::
    (List.range n).map spoke))
    [cylinder (vec 0 0 (-13)) (vec 0 0 19) 7]

/-- The part. -/
def part : Res Solid := .ok (wheel 3)

/-- The part with five spokes. -/
def fiveSpokes : Res Solid := .ok (wheel 5)

/-- With a boss for a crank handle on the rim. -/
def handled : Res Solid := do
  return (← part) ∪ cylinder (vec 0 (-70) 0) (vec 0 (-70) 16) 8

end Examples.Parts.Handwheel
