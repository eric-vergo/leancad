import BrepBench.util
open LeanKernel Solid

namespace BrepBench.spline.revolved_cubic_dome

def solid (_ : Unit) : Res Solid := do
  -- The region inside the cubic revolved about the z axis, and above its base.
  let dome ← turnedCubic (9, 0) (12, 4) (9, 10) (0, 10) (vec 0 0 0) (vec 0 0 1) (vec 0 0 5)
  boxed [dome, (.plane (vec 0 0 (-1)) 0, false)]

/-- The volume `π ∫ x(t)² z′(t) dt` along the cubic, whose integrand is a polynomial in `t`. -/
def volume (_ : Unit) : Val := Val.pi * Val.ofSurd (Surd.ofRat (27459 / 35))

/-- The base, `81 π`, plus `2 π ∫ x(t) |c′(t)| dt`, where the cubic's speed is `3 (5 - 4 t + 8 t²)`. -/
def area (_ : Unit) : Val := Val.pi * Val.ofSurd (Surd.ofRat (1566 / 5))

end BrepBench.spline.revolved_cubic_dome
