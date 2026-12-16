import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.v_bracket_sharp

/-- A sheet creased to 60°, thickened on the outside of its crease, the corner kept sharp. -/
def solid (_ : Unit) : Res Solid := do
  -- The sheet extends over the floor and under the wall, each as far as 10 from the crease.
  let up := vec (-root 3) 0 1
  let ends := halfSpace (vec 1 0 0) 10 ∩ halfSpace (vec 1 0 (root 3)) 20 ∩ halfSpace (vec 0 (-1) 0) 0 ∩ halfSpace (vec 0 1 0) 8
  Sheet.thickened ⟨halfSpace (-zAxis) 0 ∩ halfSpace up 0, ends⟩ 1 0 (sharp := true)

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 1
  w * (2 * (l * t) + t ^ 2 * cotd 30)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 1
  let w : Surd := 8
  2 * (2 * (l * t) + t ^ 2 * cotd 30) + w * (4 * l + 2 * t + 2 * t * cotd 30)

end BrepBench.thicken.v_bracket_sharp
