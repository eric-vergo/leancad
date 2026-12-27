import LeanKernel.LoftDraw
import Tests.Loft
import LoftShownTests
import Tests.LoftBuilt
import Tests.LoftKinds
import FittedTests
import ApproxTests
import GearTests

/-!
# Tests of smooth lofts as they are drawn and written

`lake exe lofttests` runs these and those of `Tests/Loft.lean`, `Tests/LoftKinds.lean`, `Tests/LoftBuilt.lean`,
`LoftShownTests.lean`, `FittedTests.lean`, `ApproxTests.lean` and `GearTests.lean`. The volume of the triangles of `Loft.mesh` is compared with that of the loft, and lofts are written as STEP files. This is all in floating point, so it is no part of `lake exe tests`.

## Tags

loft, test, mesh, STEP
-/

open LeanKernel LeanKernel.Loft LoftTests

/-- The volume of the triangles of a mesh, and whether each side of one is a side of just one other, the other way
round. -/
def meshed (t : Loft) (n : Nat) : Float × Bool := Id.run do
  let m := t.mesh n
  let mut v := 0.0
  let mut sides : Std.HashMap (Nat × Nat) Int := {}
  -- Points in one place are one point.
  let mut first : Std.HashMap (Int × Int × Int) Nat := {}
  let mut name : Array Nat := #[]
  let whole := fun (x : Float) => (x * 1048576).round.toInt64.toInt
  for i in [0:m.points.size] do
    let p := m.points[i]!
    let k := (whole p.x, whole p.y, whole p.z)
    let j := first.getD k i
    first := first.insert k j
    name := name.push j
  for (a, b, c) in m.triangles do
    v := v + m.points[a]!.dot (m.points[b]!.cross m.points[c]!) / 6
    for (a, b) in [(a, b), (b, c), (c, a)] do
      let (a, b) := (name[a]!, name[b]!)
      if a < b then sides := sides.insert (a, b) (sides.getD (a, b) 0 + 1) else sides := sides.insert (b, a) (sides.getD (b, a) 0 - 1)
  return (v, sides.fold (fun ok _ n => ok && n == 0) true)

def agrees (t : Res Loft) : Bool := match t with
  | .ok t =>
    let v := Rat.float ((t.volume.lo + t.volume.hi) / 2)
    let (x, shut) := meshed t 48
    shut && (x - v).abs < 0.002 * v
  | .error _ => false

/-- Whether the loft is written as a STEP file. -/
def written (t : Res Loft) : Bool := match t with
  | .ok t => (match t.step "loft" with | .ok s => s.length > 1000 | .error _ => false)
  | .error _ => false

def drawn : List (String × (Unit → Bool)) := [
  ("the triangles of an adapter", fun _ => agrees adapter),
  ("the triangles of a neck", fun _ => agrees neck),
  ("the triangles of an outline that turns in", fun _ => agrees (through [ell 30 10 0, ell 20 10 20])),
  ("the triangles of a duct", fun _ => agrees (through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] (below := .square) (above := .square))),
  ("a STEP file", fun _ => written adapter),
  ("a STEP file of a neck", fun _ => written neck),
  ("a STEP file of a vase", fun _ => written (through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]))]

def main : IO UInt32 := do
  let mut failed := (← LoftTests.run IO.println) + (← LoftKindTests.run IO.println) + (← LoftBuiltTests.run IO.println) +
    (← LoftShownTests.run IO.println) + (← FittedTests.run IO.println) + (← ApproxTests.run IO.println) + (← GearTests.run IO.println)
  for (name, ok) in drawn do
    if !ok () then
      failed := failed + 1
      IO.println s!"FAILED {name}"
  IO.println s!"{drawn.length} checks of lofts as they are drawn and written"
  return if failed = 0 then 0 else 1
