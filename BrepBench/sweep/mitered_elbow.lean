import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.mitered_elbow

/-- A square bar mitered around a sharp corner. -/
def solid (_ : Unit) : Res Solid := do
  -- Each leg extends past the corner and is cut by the miter plane x + √3 y = 40.
  let u := vec (-(ratio 1 2)) (root 3 / 2) 0
  let bar := prim [(.plane (vec 0 1 0) 5, false), (.plane (vec 0 (-1) 0) 5, false), (.plane zAxis 5, false),
    (.plane (-zAxis) 5, false), (.plane (vec (-1) 0 0) 0, false)] none
  let m := vec 1 (root 3) 0
  -- The second leg is a copy of the first, placed with its start at the path's end and running back along -u.
  let second ← bar.placed (vec 20 (20 * root 3) 0) (-u) (zAxis.cross (-u)) zAxis
  return (bar ∩ halfSpace m 40) ∪ (second ∩ halfSpace (-m) (-40))

def volume (_ : Unit) : Val := 10 ^ 2 * 80

def area (_ : Unit) : Val := 3200 + 200

end BrepBench.sweep.mitered_elbow
