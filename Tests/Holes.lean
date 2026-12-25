import LeanKernel.Bounds
import LeanKernel.Cutting
import LeanKernel.Holes
import LeanKernel.Joining
import LeanKernel.Parting

/-!
# Tests of holes and of solids added to a part of several bodies

In this file we test holes on faces, straight, blind and with widened mouths, and new solids that are cut from bodies, joined to one,
or stand beside them; and of several cuts in one feature and bodies left out: their volumes against closed forms worked out by hand from the sizes, the names of their faces and
bodies, and what is refused.

## Tags

hole, counterbore, countersink, bodies, test
-/

open LeanKernel Solid

namespace HoleTests

private def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

/-- `a + b π`. -/
private def withPi (a : Surd) (b : Surd := 0) : Val := Val.ofSurd a + Val.ofSurd b * Val.pi

/-! ### Holes -/

def plate : Res Solid := feature do return block (vec 0 0 0) (vec 20 10 4)
def drilled : Res Solid := feature do (← plate).drilledOn (.face "plate.top") [(4, 5), (16, 5)] (.through 2)
def blind : Res Solid := feature do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.blind 2 3)
def bored : Res Solid := feature do
  (← plate).drilledOn (.face "plate.top") [(4, 5), (16, 5)] (.through 2 (head := .counterbore 4 1))
def sunk : Res Solid := feature do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.through 2 (head := .countersink 4))
def sunkBlind : Res Solid := feature do
  (← plate).drilledOn (.face "plate.top") [(4, 5)] (.blind 2 3 (head := .countersink 4 60))
def side : Res Solid := feature do (← drilled).drilledOn (.face "plate.right") [(5, 2)] (.blind 1 2)
/-- A hole from below, along the normal of the plane z = 0. -/
def below : Res Solid := feature do (← plate).drilled .xy [(4, 5)] (.blind 2 3) (flip := true)
/-- A chamfer on the mouth of the second hole. -/
def eased : Res Solid := feature do
  (← drilled).chamferedOn [.edge "drilled.2.wall" "plate.top"] (.two (q 1 2) (q 1 2))

/-! ### Bodies -/

def halves : Res Bodies := feature do (← plate).split (.plane (vec 10 0 0) (vec 1 0 0))
def slot : Res Solid := feature do return block (vec (-1) 4 2) (vec 21 6 5)
def slotted : Res Bodies := feature do (← halves).cutBy (← slot)
def oneSlot : Res Bodies := feature do (← halves).cutBy (← slot) (only := ["halves.inside"])
def corner : Res Bodies := feature do (← halves).cutBy (block (vec 0 0 0) (vec 1 1 1))
def core : Res Bodies := feature do (← halves).keptIn (block (vec 5 2 0) (vec 15 8 4))
def pinned : Res Bodies := feature do (← halves).joinTo "halves.outside" (block (vec 1 1 4) (vec 3 3 6))
/-- Two cuts in one feature: x > 5 and y > 5. -/
def ways : List (String × Cutter) := [("right", .plane (vec 5 0 0) (vec 1 0 0)), ("back", .plane (vec 0 5 0) (vec 0 1 0))]
def quarters : Res Bodies := feature do (← plate).splitEach ways
/-- The second cut goes through one body only, and the other body keeps its name. -/
def thirds : Res Bodies := feature do (← halves).splitEach [("back", .plane (vec 0 5 0) (vec 0 1 0))] (only := ["halves.inside"])
/-- Holes in a part of two bodies: one hole in each, on the cut and in one of the two alone. -/
def bothDrilled : Res Bodies := feature do (← halves).drilledOn (.face "plate.top") [(4, 5), (16, 5)] (.through 2)
def cutDrilled : Res Bodies := feature do (← halves).drilled ⟨vec 0 0 4, vec 1 0 0, vec 0 1 0, vec 0 0 1⟩ [(10, 5)] (.blind 2 3)
def oneDrilled : Res Bodies := feature do (← halves).drilledOn (.face "plate.top") [(10, 5)] (.through 2) (only := ["halves.inside"])
def chosen : Res Bodies := feature do (← quarters).keep ["quarters.core", "quarters.right.back"]
def fewer : Res Bodies := feature do (← quarters).without ["quarters.core", "quarters.right.back"]
def lidded : Res Bodies := feature do (← halves).withBody (block (vec 0 0 4) (vec 20 10 5))
/-- A plate without its corner, and a small block far above it. -/
def angled : Res Bodies := feature do
  ((block (vec 0 0 0) (vec 20 10 4)) \ block (vec 10 5 (-1)) (vec 21 11 5)).bodies "angled" |>.withBody (block (vec 0 0 9) (vec 1 1 10)) "far"
/-- `s` with the mark of an angle that is rounded. -/
def rounded (s : Solid) : Solid := s.withMark (Angle.ofDegrees 40).mark
/-- The corner touches the plate, and has nothing in common with it. -/
def beside : Res Bodies := feature do (← angled).cutBy (rounded (block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 9) (vec 1 1 (q 19 2))))
def besideExact : Res Bodies := feature do (← angled).cutBy (block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 9) (vec 1 1 (q 19 2)))
def above : Res Bodies := feature do (← angled).cutBy (rounded (block (vec 0 0 9) (vec 1 1 (q 19 2))))
def inside : Res Bodies := feature do (← angled).keptIn (rounded (block (vec 0 0 0) (vec 20 10 4))) (only := ["angled"])
def corner40 : Solid := rounded (block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 9) (vec 1 1 (q 19 2)))
def touched : Res Bodies := feature do (← angled).split corner40
def touchedExact : Res Bodies := feature do (← angled).split (block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 9) (vec 1 1 (q 19 2)) : Solid)
def untouched : Res Bodies := feature do (← angled).split (rounded (block (vec 0 0 9) (vec 1 1 (q 19 2))))
def touchedEach : Res Bodies := feature do (← angled).splitEach [("up", corner40)]
/-- Two blocks with one face in common, whose boxes touch and do not overlap. -/
def leant : Res Bodies := feature do (← plate).withBody (rounded (block (vec 20 0 0) (vec 22 10 4)))
def leantExact : Res Bodies := feature do (← plate).withBody (block (vec 20 0 0) (vec 22 10 4))
def away : Res Bodies := feature do (← plate).withBody (rounded (block (vec 21 0 0) (vec 22 10 4)))
def two : Res Bodies := feature do (← plate).withBody (block (vec 0 0 4) (vec 20 10 5))

private def volume (s : Res Solid) : Res Val := do return (← report (← s)).volume

private def solids : List (String × Res Solid × Val) := [
  ("through holes", drilled, withPi 800 (-8)),
  ("a blind hole", blind, withPi 800 (-3)),
  ("counterbores", bored, withPi 800 (-14)),
  -- a cone of height 1 between the radii 2 and 1 holds 7/3 π
  ("a countersink of 90°", sunk, withPi 800 (q (-16) 3)),
  -- of height √3: 7/3 √3 π, and the shaft below it is 3 - √3 long
  ("a blind countersink of 60°", sunkBlind, withPi 800 (-(3 + q 4 3 * Surd.sqrtRat 3))),
  ("a hole from below", below, withPi 800 (-3)),
  ("a hole in the side", side, withPi 800 (q (-17) 2))]

private def bodies : List (String × Res Bodies × List (String × Val)) := [
  ("a slot through both", slotted, [("halves.inside", withPi 360), ("halves.outside", withPi 360)]),
  ("a slot through one", oneSlot, [("halves.inside", withPi 360), ("halves.outside", withPi 400)]),
  ("a hole in each of two bodies", bothDrilled, [("halves.inside", withPi 400 (-4)), ("halves.outside", withPi 400 (-4))]),
  ("a hole on the cut", cutDrilled, [("halves.inside", withPi 400 (q (-3) 2)), ("halves.outside", withPi 400 (q (-3) 2))]),
  ("a hole in one of two bodies", oneDrilled, [("halves.inside", withPi 400 (-2)), ("halves.outside", withPi 400)]),
  ("a corner of one", corner, [("halves.inside", withPi 400), ("halves.outside", withPi 399)]),
  ("what is common", core, [("halves.inside", withPi 120), ("halves.outside", withPi 120)]),
  ("a pin on one", pinned, [("halves.inside", withPi 400), ("halves.outside", withPi 408)]),
  ("a lid", lidded, [("halves.inside", withPi 400), ("halves.outside", withPi 400), ("lidded", withPi 200)]),
  ("two cuts in one feature", quarters, [("quarters.right.back", withPi 300), ("quarters.right", withPi 300),
    ("quarters.back", withPi 100), ("quarters.core", withPi 100)]),
  ("a cut through one of two", thirds, [("halves.inside.thirds.back", withPi 200), ("halves.inside.thirds.core", withPi 200),
    ("halves.outside", withPi 400)]),
  ("bodies kept", chosen, [("quarters.right.back", withPi 300), ("quarters.core", withPi 100)]),
  ("bodies left out", fewer, [("quarters.right", withPi 300), ("quarters.back", withPi 100)]),
  ("two bodies", two, [("two.base", withPi 800), ("two", withPi 200)])]

/-- How exact the bodies of a part are. -/
private def marks : List (String × Res Bodies × List Exactness) := [
  ("a split by a rounded tool that touches a body", touched, [.rounded, .rounded, .rounded]),
  ("a split by an exact tool that touches a body", touchedExact, [.exact, .exact, .exact]),
  ("a split by a rounded tool far from a body", untouched, [.exact, .rounded, .rounded]),
  ("several splits, one by a rounded tool that touches a body", touchedEach, [.rounded, .rounded, .rounded]),
  ("a rounded body against an exact one", leant, [.exact, .rounded]),
  ("an exact body against another", leantExact, [.exact, .exact]),
  ("a rounded body far from an exact one", away, [.exact, .rounded]),
  ("a rounded tool that touches a body", beside, [.rounded, .rounded]),
  ("an exact tool that touches a body", besideExact, [.exact, .exact]),
  ("a rounded tool far from a body", above, [.exact, .rounded]),
  ("a body within a rounded tool", inside, [.rounded, .exact])]

private def asSolid (b : Res Bodies) : Res Solid := do unions <$> pure ((← b).list.map (·.solid))

private def refusals : List (String × Res Solid × String) := [
  ("no diameter", do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.through 0), "has to be above 0"),
  ("no place", do (← plate).drilledOn (.face "plate.top") [] (.through 1), "no place"),
  ("one place twice", do (← plate).drilledOn (.face "plate.top") [(4, 5), (4, 5)] (.through 1), "given twice"),
  ("beside the part", do (← plate).drilledOn (.face "plate.top") [(40, 5)] (.through 1), "nothing of the part"),
  ("away from the part", do (← plate).drilled .xy [(4, 5)] (.through 1), "nothing of the part"),
  ("a narrow head", do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.through 2 (head := .counterbore 1 1)), "wider"),
  ("a head below the bottom", do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.blind 2 1 (head := .counterbore 4 1)), "above the bottom"),
  ("a flat countersink", do (← plate).drilledOn (.face "plate.top") [(4, 5)] (.through 2 (head := .countersink 4 180)), "below 180"),
  ("a hole wider than the part", do (← plate).drilledOn (.face "plate.top") [(10, 5)] (.through 60), "nothing would be left"),
  ("holes that together are wider", do (← plate).drilledOn (.face "plate.top") [(5, 5), (15, 5)] (.through 15), "the holes together"),
  ("a hole in a wall", do (← drilled).drilledOn (.face "drilled.1.wall") [(0, 0)] (.through 1), "not flat"),
  ("a hole beside all bodies", asSolid do (← halves).drilledOn (.face "plate.top") [(4, 5), (40, 5)] (.through 1), "meets no body"),
  ("a face of no body", asSolid do (← halves).drilledOn (.face "plate.lid") [(4, 5)] (.through 1), "plate.lid"),
  ("a tool beside all bodies", asSolid do (← halves).cutBy (block (vec 0 0 9) (vec 1 1 10)), "meets no body"),
  ("a whole body cut away", asSolid do (← halves).cutBy (block (vec (-1) (-1) (-1)) (vec 10 11 5)), "nothing would be left"),
  ("a body outside", asSolid do (← halves).keptIn (block (vec 1 1 1) (vec 2 2 2)), "name the bodies"),
  ("a way beside the part", asSolid do (← plate).splitEach [("up", .plane (vec 0 0 9) (vec 0 0 1))], "up: "),
  ("one way twice", asSolid do (← plate).splitEach (ways ++ ways), "a name of its own"),
  ("a full stop in a way", asSolid do
    (← plate).splitEach [("a.b", .plane (vec 5 0 0) (vec 1 0 0)), ("a", .plane (vec 0 5 0) (vec 0 1 0))], "full stop"),
  ("two new bodies of one name", asSolid do
    (← (← halves).withBody (block (vec 0 0 4) (vec 1 1 5)) "new").withBody (block (vec 5 5 4) (vec 6 6 5)) "new", "a name of its own"),
  ("all bodies left out", asSolid do (← halves).without ["halves.inside", "halves.outside"], "nothing would be left"),
  ("no body kept", asSolid do (← halves).keep [], "no body to keep"),
  ("an unknown body", asSolid do (← halves).joinTo "halves.top" (block (vec 1 1 4) (vec 3 3 6)), "there is no body")]

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, s, v) in solids do
    match volume s with
    | .ok w => unless (w - v).sign? == some 0 do failed := failed + 1; say s!"FAIL {what}: {w}, not {v}"
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  for (what, b, l) in bodies do
    match b with
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
    | .ok b =>
      let got := b.list.map fun x => (x.name, (x.measures.get.map (·.volume)).toOption)
      unless b.names == l.map (·.1) && (got.zip l).all fun ((_, w), _, v) => w.any fun w => (w - v).sign? == some 0 do
        failed := failed + 1; say s!"FAIL {what}: {b.names}, {got.map fun (_, v) => v.map toString}"
  for (what, s, word) in refusals do
    match s with
    | .ok _ => failed := failed + 1; say s!"FAIL {what}: not refused"
    | .error e => unless (e.why.splitOn word).length > 1 do failed := failed + 1; say s!"FAIL {what}: {e.why}"
  for (what, b, l) in marks do
    let got := (b.map (·.list.map (·.solid.exactness))).toOption
    unless got == some l do failed := failed + 1; say s!"FAIL {what}: {got}"
  match eased with
  | .ok _ => pure ()
  | .error e => failed := failed + 1; say s!"FAIL the mouth of the second hole: {e.why}"
  say s!"holes and joined bodies: {failed} failed"
  return failed

end HoleTests
