import LeanKernel

/-!
# PipeTee

A pipe tee: two pipes of 48.3 mm with walls of 3.2 mm that meet at a right angle.
-/

open LeanKernel Solid

namespace Examples.Parts.PipeTee

/-- The tee with a branch of radius `r`, bored to `r - 3.2`. -/
def tee (r : Surd) : Solid :=
  (cylinder (vec (-60) 0 0) (vec 60 0 0) 24.15 ∪ cylinder (vec 0 0 0) (vec 0 0 57) r) \
    (cylinder (vec (-61) 0 0) (vec 61 0 0) 20.95 ∪ cylinder (vec 0 0 0) (vec 0 0 58) (r - 3.2))

/-- The part. -/
def part : Res Solid := .ok (tee 24.15)

/-- The part with a branch of 33.7 mm. -/
def smallerBranch : Res Solid := .ok (tee 16.85)

/-- With a round of 4 mm where the smaller branch meets the pipe. -/
def rounded : Res Solid := do
  (← smallerBranch).filleted (fun p => p.x * p.x + p.y * p.y == 16.85 * 16.85 && p.z != 57) 4

end Examples.Parts.PipeTee
