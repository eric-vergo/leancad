import LeanKernel

/-!
# MotorPlate

A mounting plate for a NEMA 17 motor, with a pilot hole and chamfered corners.
-/

open LeanKernel Solid

namespace Examples.Parts.MotorPlate

/-- The part. -/
def part : Res Solid :=
  let holes := [(15.5, 15.5), (-15.5, 15.5), (-15.5, -15.5), (15.5, -15.5)].map fun ((x, y) : P2) =>
      cylinder (vec x y (-1)) (vec x y 6) 1.6
  let square := extrude [(-16.15, -21.15), (16.15, -21.15), (21.15, -16.15), (21.15, 16.15), (16.15, 21.15),
      (-16.15, 21.15), (-21.15, 16.15), (-21.15, -16.15)] 0 5
  .ok (cuts square (cylinder (vec 0 0 (-1)) (vec 0 0 6) 11.05 :: holes))

/-- With slots in place of the holes, to set a belt's tension. -/
def slotted : Res Solid :=
  let slot := fun ((x, y) : P2) => unions [block (vec (x - 2) (y - 1.6) (-1)) (vec (x + 2) (y + 1.6) 6),
    cylinder (vec (x - 2) y (-1)) (vec (x - 2) y 6) 1.6, cylinder (vec (x + 2) y (-1)) (vec (x + 2) y 6) 1.6]
  let plate := block (vec (-25) (-21.15) 0) (vec 25 21.15 5) \ (block (vec (-2) (-11.05) (-1)) (vec 2 11.05 6) ∪
    cylinder (vec (-2) 0 (-1)) (vec (-2) 0 6) 11.05 ∪ cylinder (vec 2 0 (-1)) (vec 2 0 6) 11.05)
  .ok (cuts plate ([(15.5, 15.5), (-15.5, 15.5), (-15.5, -15.5), (15.5, -15.5)].map slot))

end Examples.Parts.MotorPlate
