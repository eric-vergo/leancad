import LeanKernel

/-!
# Knob

A knob of 40 mm with sides drafted by 3°, a round top edge, six finger grooves and a blind bore.
-/

open LeanKernel Solid

namespace Examples.Parts.Knob

/-- The drafted body, with grooves. -/
def body : Res Solid := do
  let groove := fun (i : Nat) =>
    let (c, s) := degrees (60 * i)
    cylinder (vec (23 * c) (23 * s) (-1)) (vec (23 * c) (23 * s) 21) 6
  let plain := cylinder (vec 0 0 0) (vec 0 0 20) 20
  let drafted ← plain.draftedBy (fun s => s.kind = "cylinder") (vec 0 0 1) 0 (Angle.ofDegrees 3)
  return cuts drafted ((List.range 6).map groove)

/-- The part. -/
def part : Res Solid := do return (← body) \ cylinder (vec 0 0 (-1)) (vec 0 0 12) 4

/-- With grooves that are drafted too. -/
def groovesDrafted : Res Solid := do
  let groove := fun (i : Nat) =>
    let (c, s) := degrees (60 * i)
    cylinder (vec (23 * c) (23 * s) (-1)) (vec (23 * c) (23 * s) 21) 6
  let grooved := cuts (cylinder (vec 0 0 0) (vec 0 0 20) 20) ((List.range 6).map groove)
  return (← grooved.draftedBy (fun s => s.kind = "cylinder") (vec 0 0 1) 0 (Angle.ofDegrees 3))
      \ cylinder (vec 0 0 (-1)) (vec 0 0 12) 4

/-- Without grooves, and with its top edge rounded by 3 mm. -/
def plainRounded : Res Solid := do
  let drafted ← (cylinder (vec 0 0 0) (vec 0 0 20) 20).draftedBy (fun s =>
      s.kind = "cylinder") (vec 0 0 1) 0 (Angle.ofDegrees 3)
  return (← drafted.filleted (fun p => p.z == 20) 3) \ cylinder (vec 0 0 (-1)) (vec 0 0 12) 4

/-- With grooves, and the edge around its top rounded by 1 mm. -/
def topRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 20) 1

end Examples.Parts.Knob
