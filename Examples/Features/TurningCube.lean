import LeanKernel

/-!
# TurningCube

The 27 pieces of a cube that turns about three axes. One profile, turned about each axis on both sides, splits the cube six times. The
profile is an open line: it starts on the axis, and is carried on straight past the corners of the cube.

The pieces are eight corners, twelve edges, six centres and the core. Their volumes make up that of the cube.
-/

open LeanKernel Solid

namespace Examples.Features.TurningCube

/-- The side of the cube. -/
def side : Surd := 54

/-- How far the cuts are from the middle at their outer end. -/
def inner : Surd := 8

/-- The profile of the cuts, from the point on the axis at the height `inner + 2`: flat, down a slope, and flat again. Its points are the distance from the
axis and the height along it. -/
def profile : List Leg := [.to (8, inner + 2), .to (12, inner), .to (30, inner)]

def cube : Res Solid := feature do return block (vec (-side / 2) (-side / 2) (-side / 2)) (vec (side / 2) (side / 2) (side / 2))

def right : Res Bodies := feature do (← cube).split (.revolved (0, inner + 2) profile (a := vec 1 0 0))

def left : Res Bodies := feature do (← right).split (.revolved (0, inner + 2) profile (a := vec (-1) 0 0))

def back : Res Bodies := feature do (← left).split (.revolved (0, inner + 2) profile (a := vec 0 1 0))

def front : Res Bodies := feature do (← back).split (.revolved (0, inner + 2) profile (a := vec 0 (-1) 0))

def top : Res Bodies := feature do (← front).split (.revolved (0, inner + 2) profile (a := vec 0 0 1))

/-- All 27 pieces. The corner at the right, the back and the top is `right.inside.back.inside.top.inside`, or `right.back.top` for short. -/
def bottom : Res Bodies := feature do (← top).split (.revolved (0, inner + 2) profile (a := vec 0 0 (-1)))

end Examples.Features.TurningCube
