import LeanKernel

/-!
# HeatSink

A heat sink of 100 by 80 mm with twelve fins and four screw holes.
-/

open LeanKernel Solid

namespace Examples.Parts.HeatSink

/-- The heat sink with fins `t` thick, before it is drilled. -/
def fins (t : Surd) : Solid :=
  let fin := fun (i : Nat) => let x := Surd.ofRat (8 * i) + 1; block (vec x 0 5) (vec (x + t) 80 30)
  unions (block (vec 0 0 0) (vec 100 80 6) :: (List.range 12).map fin)

def drilled (s : Solid) : Solid := cuts s <|
  [(6, 10), (6, 70), (94, 10), (94, 70)].map fun ((x, y) : P2) => cylinder (vec x y (-1)) (vec x y 7) 1.6

/-- The part. -/
def part : Res Solid := .ok (drilled (fins 2))

/-- The part with fins of 1.2 mm. -/
def thinnerFins : Res Solid := .ok (drilled (fins 1.2))

/-- With the feet of the fins rounded by 0.8 mm. -/
def feetRounded : Res Solid := do
  return drilled (← (fins 2).filleted (fun p => p.z == 6 && p.y == 40 && p.x != 0 && p.x != 100) 0.8)

end Examples.Parts.HeatSink
