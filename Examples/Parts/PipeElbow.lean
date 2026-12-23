import LeanKernel

/-!
# PipeElbow

A pipe elbow of 90° for a pipe of 60.3 mm with a wall of 3.9 mm, with a straight end on each side.
-/

open LeanKernel Solid

namespace Examples.Parts.PipeElbow

/-- The round bar of radius `r` that the pipe follows, longer by `more` at its ends. -/
def bar (r more : Surd) : Solid :=
  (ring (vec 0 0 0) (vec 0 0 1) 76 r).sector 0 1 ∪ cylinder (vec 76 0 0) (vec 76 (-20 - more) 0) r
      ∪ cylinder (vec 0 76 0) (vec (-20 - more) 76 0) r

/-- The part. -/
def part : Res Solid := .ok (bar 30.15 0 \ bar 26.25 1)

/-- With a flange of 100 mm on one end. -/
def flanged : Res Solid :=
  .ok ((bar 30.15 0 ∪ cylinder (vec 76 (-20) 0) (vec 76 (-8) 0) 50) \ bar 26.25 1)

/-- With a branch of 20 mm on the outside of the bend, bored through. -/
def drained : Res Solid := do
  let c := root 2 / 2
  let along := fun (d : Surd) => vec (d * c) (d * c) 0
  return (bar 30.15 0 ∪ cylinder (along 90) (along 125) 10) \ (bar 26.25 1 ∪ cylinder (along 90) (along 126) 7)

end Examples.Parts.PipeElbow
