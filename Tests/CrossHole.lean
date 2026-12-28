import LeanKernel.Account
import LeanKernel.Ops

/-! # Edges of a drilled disc

A missing outer rim can leave a closed boundary with the volume of the uncut disc.
Compare edges on each crossing, then measure the solid and compare with independent
volumes and bounds from the recipe.
-/

open LeanKernel Solid

namespace CrossHoleTests

private def disc : Solid :=
  (cylinder (vec 0 0 0) (vec 0 0 10) 10 \
    cylinder (vec 0 0 (-1)) (vec 0 0 11) 4) \
    cylinder (vec (-7) 0 (-1)) (vec (-7) 0 11) 1

private def tool (x y stop : Surd) : Solid := cylinder (vec x y 5) (vec x stop 5) 1

/-- On each crossing the parts must keep the edges found without them, with both ends
and all oriented uses. Require a nonempty filter and at least one such edge. -/
private def keepsEdges (s : Solid) : Res Bool := do
  let (tab, rule, asked, _) := Brep.tabled s
  let rooms := tab.map (·.2.map Brep.Room.of)
  let surfs := tab.map (·.1)
  let met ← asked.mapM fun (a, b) => Brep.curvesOf surfs rule a b
  let (curves, parts) := Brep.narrowed tab rule asked (met.map (·.1))
  if parts.isEmpty then return false
  let mut found := false
  for (g, more, reach) in curves do
    unless g.pair?.isSome do continue
    let full := (← Brep.edgesOf tab rooms rule g more reach []).1
    let kept := (← Brep.edgesOf tab rooms rule g more reach parts).1
    let key := fun (e : Edge) => (e.curve, e.ends, e.uses, e.tips)
    if full.map key != kept.map key then return false
    found := found || !full.isEmpty
  return found

/-- Volumes in millionths of a cubic unit, from integrating the lengths of chords
parallel to the tool. The last case adds the part of the tool outside the disc. -/
private def cases : List (String × Solid × Nat) :=
  [("two outer rims", disc \ tool 7 (-11) 11, 2562869810),
   ("outer and inner rims", disc \ tool 1 (-11) 11, 2569200717),
   ("blind from the side", disc \ tool 5 4 11, 2592942015),
   ("boss", disc ∪ tool 7 0 13, 2626036561)]

private def agrees (s : Solid) (want : Nat) : Res Bool := do
  let r ← s.report
  let w ← s.volumeWithin { share := 1 / 1000 }
  let v := r.volume.enclose
  let target := mkRat want 1000000
  return r.exactness == .exact && v.lo ≥ target - 1/1000000 && v.hi ≤ target + 1/1000000 &&
    w.lo ≤ v.lo && v.hi ≤ w.hi

/-- Count the failures of the edge and volume comparisons independently. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, s, want) in cases do
    for (check, result) in [("edges", keepsEdges s), ("volume", agrees s want)] do
      unless result.toOption == some true do
        let why := match result with | .error e => e.why | .ok _ => "mismatch"
        say s!"FAILED cross hole {name}, {check}: {why}"
        failed := failed + 1
  say s!"{2 * cases.length} checks of cross holes and a boss, {failed} failed"
  return failed

end CrossHoleTests
