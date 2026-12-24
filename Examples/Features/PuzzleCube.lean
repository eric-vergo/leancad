import LeanKernel

/-!
# PuzzleCube

A cube of side 54 split six times into the 27 pieces of a puzzle, each a body with a name. Every cut is the surface that one
outline sweeps about an axis of the cube: a dome round the axis and a flat round the dome.
-/

open LeanKernel Solid

namespace Examples.Features.PuzzleCube

/-- The cube. -/
def cube : Res Solid := feature do return block (vec (-27) (-27) (-27)) (vec 27 27 27)

/-- What lies above the cut, turned about z. The outline starts on the axis, at the top of the dome, and ends on it far above the
cube. The dome is part of a ball round the cube's centre. -/
def knife : Res Solid := feature do
  revolvedPath (0, 15) [.arc (0, 0) false (12, 9), .to (80, 9), .to (80, 60), .to (0, 60)] ["dome", "flat", "far", "over"]

/-- The knife with its axis along `k`, where `i`, `j` and `k` are unit vectors at right angles. -/
def towards (i j k : P3) : Res Solid := do (← knife).placed (vec 0 0 0) i j k

def top : Res Bodies := feature do (← cube).split (← knife)
def bottom : Res Bodies := feature do (← top).split (← towards (vec 1 0 0) (vec 0 (-1) 0) (vec 0 0 (-1)))
def right : Res Bodies := feature do (← bottom).split (← towards (vec 0 1 0) (vec 0 0 1) (vec 1 0 0))
def left : Res Bodies := feature do (← right).split (← towards (vec 0 (-1) 0) (vec 0 0 1) (vec (-1) 0 0))
def back : Res Bodies := feature do (← left).split (← towards (vec 0 0 1) (vec 1 0 0) (vec 0 1 0))

/-- The 27 pieces. The corner at the top, on the right and at the back is `top.inside.right.inside.back.inside`. -/
def front : Res Bodies := feature do (← back).split (← towards (vec 0 0 1) (vec (-1) 0 0) (vec 0 (-1) 0))

end Examples.Features.PuzzleCube
