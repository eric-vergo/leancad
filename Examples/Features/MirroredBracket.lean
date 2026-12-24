import LeanKernel

/-!
# MirroredBracket

Half a bracket with a row of holes, mirrored at the face that it is cut off at, and a flange with a bolt circle.
-/

open LeanKernel Solid

namespace Examples.Features.MirroredBracket

/-- How many holes each half has. -/
def count : Nat := 3

/-- Half of the foot of the bracket. -/
def foot : Res Solid := feature do return block (vec 0 0 0) (vec 16 6 1)

/-- The foot with a wall at its end. -/
def half : Res Solid := feature do return (← foot) ∪ block (vec 15 0 0) (vec 16 6 8)

/-- What each hole is cut with. -/
def drill : Res Solid := feature do return cylinder (vec 3 3 (-1)) (vec 3 3 2) 1

/-- The holes. Their walls are `holes.1.wall` to `holes.3.wall`. -/
def holes : Res Solid := feature do (← half).cutAlong (← drill) (vec 1 0 0) 4 count

/-- The whole bracket. The wall of the second hole of the mirror image is `whole.2.holes.2.wall`. -/
def whole : Res Solid := feature do (← holes).mirrored (← (← half).faceFrame (.face "foot.left"))

/-- A flange. -/
def disc : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 1) 10 \ cylinder (vec 0 0 (-1)) (vec 0 0 2) 4

/-- What each bolt goes through. -/
def bolt : Res Solid := feature do return cylinder (vec 7 0 (-1)) (vec 7 0 2) 1

/-- The flange with its bolt circle, without the fifth hole. -/
def flange : Res Solid := feature do (← disc).cutAround (← bolt) .z 8 (without := ["5"])

end Examples.Features.MirroredBracket
