import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.mitered_picture_frame

/-- A picture frame, made of a rabbeted molding mitered around a rectangle. -/
def solid (_ : Unit) : Res Solid := do
  -- The side along y = -20, with its section's (s, z) at (x, -20 - s, z), cut by the corner planes.
  let side := fun (o i j : P3) (half : Surd) => do
    let bar ← (extrude [(0, 2), (3, 2), (3, 0), (8, 0), (8, 6), (0, 6)] (-60) 60).placed o j zAxis (j.cross zAxis)
    return bar ∩ halfSpace (i - j) half ∩ halfSpace (-i - j) half
  let x := vec 1 0 0
  let y := vec 0 1 0
  let long := fun (j : P3) => side (j.smul 20) x j 10
  let short := fun (j : P3) => side (j.smul 30) y j (-10)
  return (← long y) ∪ (← long (-y)) ∪ (← short x) ∪ (← short (-x))

def volume (_ : Unit) : Val :=
  let A : Surd := 8 * 6 - 3 * 2
  let P : Surd := 2 * (60 + 40)
  let s_ : Surd := 183 / 42
  A * (P + 8 * s_)

def area (_ : Unit) : Val := 3 * 212 + 2 * 224 + 5 * 244 + 6 * 264 + 8 * 232 + 4 * 200

end BrepBench.sweep.mitered_picture_frame
