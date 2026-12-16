import BrepBench.util
open LeanKernel Solid

namespace BrepBench.spline.revolved_cubic_dome

def solid (_ : Unit) : Res Solid := do
  -- What is within the cubic turned about the z axis, and above its foot.
  let dome ← turnedCubic (9, 0) (12, 4) (9, 10) (0, 10) (vec 0 0 0) (vec 0 0 1) (vec 0 0 5)
  boxed [dome, (.plane (vec 0 0 (-1)) 0, false)]

/-- `π ∫ x(t)² z′(t) dt` along the cubic: a polynomial in `t`. -/
def volume (_ : Unit) : Val := Val.pi * Val.ofSurd (Surd.ofRat (27459 / 35))

/-- The foot, `81 π`, and `2 π ∫ x(t) |c′(t)| dt`: the cubic goes as fast as `3 (5 - 4 t + 8 t²)`. -/
def area (_ : Unit) : Val := Val.pi * Val.ofSurd (Surd.ofRat (1566 / 5))

end BrepBench.spline.revolved_cubic_dome
