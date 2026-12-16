import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.elliptic_cylinder_rim

/-- An elliptic cylinder with its top rim chamfered by 2. -/
def solid (_ : Unit) : Res Solid :=
  ((prim [(.tube o (vec 10 0 0) (vec 0 6 0), false), (.plane zAxis 8, false), (.plane (-zAxis) 0, false)] (some ⟨(-10, -6, 0), (10, 6, 8)⟩)).bevelled
    (atHeight 8) (fun _ => false) (.two 2 2))

def volume (_ : Unit) : Val :=
  -- Around the rim, each section's area `d² / 2` is taken along the ellipse's length, less what it lies within.
  let d : Surd := 2
  480 * π - (d * d / 2) * oval 10 6 + (2 * d * d * d / 6) * π

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let l := oval 10 6
  120 * π + 8 * l - (2 * d) * l + (d * d) * π + (√2 * d) * (l - d * π)

end BrepBench.chamfer.elliptic_cylinder_rim
