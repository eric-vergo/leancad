import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.lobed_plate_rims

/-- Both rims of a six-lobed plate filleted, along lobes and hollows alike. -/
def solid (_ : Unit) : Res Solid :=
  -- The outline is the star polygon through the lobe and hollow centres alternately, plus the lobes, minus the hollows.
  let d := 20 * root 3 + 6 * root 29
  let at_ := fun (k : Nat) => let (c, s) := degrees ((30 * k : Nat) : Rat); let r : Surd := if k % 2 = 0 then 40 else d; ((r * c, r * s) : P2)
  let pins := fun (ks : List Nat) (r lo hi : Surd) => ks.map fun k => let (x, y) := at_ k; drill x y r lo hi
  let star := extrude ((List.range 12).map at_) 0 12
  let plate := unions (cuts star (pins [1, 3, 5, 7, 9, 11] 30 (-1) 13) :: pins [0, 2, 4, 6, 8, 10] 8 0 12)
  plate.filleted (fun p => p.z = 0 || p.z = 12) 1

def volume (_ : Unit) : Val :=
  let α := acos ((3 * √87 - 10) / 38)
  let D := 20 * √3 + 6 * √29
  let A := 120 * D - 5016 * α + 900 * π
  let P := 456 * α - 60 * π
  -- We use **Pappus's theorem** about the centroid of the section that the fillet removes from a corner.
  12 * A - 2 * (1 - π / 4) * P + 4 * π * ((10 - 3 * π) / 12)

def area (_ : Unit) : Val :=
  let α := acos ((3 * √87 - 10) / 38)
  let D := 20 * √3 + 6 * √29
  let A := 120 * D - 5016 * α + 900 * π
  let P := 456 * α - 60 * π
  2 * (A - P + π) + 10 * P + π * (P - 2 * π + 4)

end BrepBench.fillet.lobed_plate_rims
