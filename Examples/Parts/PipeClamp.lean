import LeanKernel

/-!
# PipeClamp

A saddle clamp for a pipe of 34 mm: a half ring of 3 mm strip with two feet.
-/

open LeanKernel Solid

namespace Examples.Parts.PipeClamp

/-- The part. -/
def part : Res Solid :=
  let arch := (cylinder (vec 0 0 0) (vec 0 20 0) 20 \ cylinder (vec 0 (-1) 0) (vec 0 21 0) 17)
    ∩ halfSpace (vec 0 0 (-1)) 0
  let foot := fun (a b : Surd) => block (vec a 0 0) (vec b 20 3)
  .ok (cuts (unions [arch, foot 18 40, foot (-40) (-18)]) [cylinder (vec 31 10 (-1)) (vec 31 10 4) 3.3,
      cylinder (vec (-31) 10 (-1)) (vec (-31) 10 4) 3.3,
    cylinder (vec 0 (-1) 0) (vec 0 21 0) 17])

/-- With a round of 4 mm between each foot and the arch. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z == 3 && p.y == 10 && Surd.lt (p.x * p.x) 400) 4

end Examples.Parts.PipeClamp
