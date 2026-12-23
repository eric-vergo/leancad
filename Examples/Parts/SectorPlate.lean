import LeanKernel

/-!
# SectorPlate

A sector plate with a curved slot, to set an angle, and a pivot hole.
-/

open LeanKernel Solid

namespace Examples.Parts.SectorPlate

/-- The part. -/
def part : Res Solid :=
  let c := root 2 / 2
  let plate := (cylinder (vec 0 0 0) (vec 0 0 6) 90).sector 0 1 ∪ cylinder (vec 0 0 0) (vec 0 0 6) 14
  let slot := (cylinder (vec 0 0 (-1)) (vec 0 0 7) 75 \ cylinder (vec 0 0 (-1)) (vec 0 0 7) 66)
    ∩ prim [(.plane (vec c (-3 * c) 0) 0, false), (.plane (vec (-3 * c) c 0) 0, false)] none
  let e := 70.5 / root 10
  .ok (cuts plate [slot, cylinder (vec (3 * e) e (-1)) (vec (3 * e) e 7) 4.5,
      cylinder (vec e (3 * e) (-1)) (vec e (3 * e) 7) 4.5, cylinder (vec 0 0 (-1)) (vec 0 0 7) 6])

end Examples.Parts.SectorPlate
