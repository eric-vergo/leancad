import LeanKernel.Moving
import LeanKernel.Select

/-!
# Tests of parts and bodies that are moved, turned and copied

In this file we move, turn and copy an L-shaped part with a hole and compare its place, its volume, the names of its faces and its mark
with what follows from the sizes by hand.

## Tags

move, turn, rotate, copy, body, name, test
-/

open LeanKernel Solid

namespace MovingTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

/-- A foot of 6 × 4 × 1 with a wall of 1 × 4 × 4 at its end, 24 and 16, less a hole of radius 1 through the foot. -/
def arm : Res Solid := feature do return block (vec 0 0 0) (vec 6 4 1) ∪ block (vec 5 0 1) (vec 6 4 5)
def part : Res Solid := feature do return (← arm) \ cylinder (vec 2 2 (-1)) (vec 2 2 2) 1

def up : Res Solid := feature do (← part).translated (.along (vec 0 0 2) 7)
def off : Res Solid := feature do (← part).translated (.vector (vec 10 (-3) (q 1 2)))
def steps : Res Solid := feature do (← part).translated (.vector (vec 0 4 0)) (keep := true)
def lying : Res Solid := feature do (← part).rotated .y 90
def corner : Res Solid := feature do (← part).rotated ⟨vec 6 0 0, vec 0 0 (-3)⟩ 90 (keep := true)
def skew : Res Solid := feature do (← part).rotated ⟨vec 0 0 0, vec 1 1 0⟩ 45
def seven : Res Solid := feature do (← part).rotated .z 7
def moves : Res Solid := feature do (← seven).translated (.along (vec 0 0 1) 1)

def twins : Res Bodies := feature do (← part).translatedApart (.along (vec 1 0 0) 6)
def turned : Res Bodies := feature do (← part).rotatedApart .z 180
def two : Res Bodies := feature do (← part).duplicated (.vector (vec 0 0 9))
def three : Res Bodies := feature do (← two).duplicated (.along (vec 0 1 0) (-5)) ["two.2"]
def round : Res Bodies := feature do (← two).duplicatedAround ⟨vec 0 0 0, vec 0 0 1⟩ 180
def lifted : Res Bodies := feature do (← two).translated (.vector (vec 0 0 1)) ["two.2"]
def spread : Res Bodies := feature do (← two).rotated .z 180 [] (keep := true)
def faced : Res Bodies := feature do (← two).rotated .x 180 ["two.1"]

/-- Two bodies, of which the second has the name that a copy of the first by the feature `f` would get. -/
def taken : Res Bodies := feature do return ⟨[.of "a" (← part), .of "a.f.2" (← off)]⟩
def besideTaken : Res Bodies := feature do (← taken).translated (.vector (vec 0 20 0)) ["a"] (keep := true) (name := "f")
def turnedTaken : Res Bodies := feature do (← taken).rotated .z 180 ["a"] (keep := true) (name := "f")
/-- Two copies of each body by features of one name. -/
def twice : Res Bodies := feature do
  (← (← two).duplicated (.vector (vec 0 20 0)) (name := "f")).duplicated (.vector (vec 0 40 0)) (name := "f")

/-- The volume, the mark and the box of a part. -/
def told (s : Res Solid) : Except String (String × Exactness × String) := do
  let t ← s.mapError toString
  let r ← t.report.mapError toString
  let box := (t.extent.map fun b => s!"{b.lo} {b.hi}").getD "none"
  return (toString r.volume, r.exactness, box)

/-- The boxes that the parts have, by hand. -/
def places : List (String × Res Solid × String × Exactness × (Rat × Rat × Rat) × (Rat × Rat × Rat)) := [
  ("up by 7", up, "40 - π", .exact, (0, 0, 7), (6, 4, 12)),
  ("by a vector", off, "40 - π", .exact, (10, -3, 1/2), (16, 1, 11/2)),
  ("the original kept", steps, "80 - 2·π", .exact, (0, 0, 0), (6, 8, 5)),
  -- The turn about y by 90 degrees takes (x, y, z) to (z, y, -x).
  ("a quarter turn about y", lying, "40 - π", .exact, (0, 0, -6), (5, 4, 0)),
  -- About the axis down through (6, 0), it takes (x, y) to (6 + y, 6 - x). The two touch.
  ("a quarter turn about an axis that points down", corner, "80 - 2·π", .exact, (0, 0, 0), (10, 6, 5))]

/-- The names of the faces of `s`, each once. -/
def names (s : Res Solid) : List String :=
  ((do let s ← s; return ((← Brep.make s).faceNames s).flatten.eraseDups) : Res (List String)).toOption.getD []

/-- The names, volumes and marks of the bodies of `b`. -/
def bodies (b : Res Bodies) : Option (List (String × String × Exactness)) := do
  (← b.toOption).list.mapM fun x => do
    let r ← x.measures.get.toOption
    return (x.name, toString r.volume, r.exactness)

/-- Whether `b` has bodies of these names, each exact and of the volume of the part. -/
def has (b : Res Bodies) (l : List String) : Bool := bodies b == some (l.map (·, "40 - π", .exact))

/-- Whether `s` is refused, by the feature `f`, for a reason with `why` in it. -/
def refusedBy {α : Type} (s : Res α) (f why : String) : Bool := match s with
  | .ok _ => false
  | .error e => e.kind == .invalid && e.feature == some f && (toString e |>.splitOn why).length > 1

/-- The lowest corner of the box of the body `n`. -/
def lowest (b : Res Bodies) (n : String) : Option (Rat × Rat × Rat) := do
  (← (← b.toOption).list.find? (·.name == n)).solid.extent.map (·.lo)

def checks : List (String × (Unit → Bool)) := [
  ("what is moved keeps the names of its faces", fun _ =>
    let l := names part
    l.contains "arm.top" && l.contains "part.wall" && [up, off, lying, skew].all fun s =>
      (names s).length == l.length && (names s).all l.contains),
  ("a copy joined to the original has the name of the feature and its number before the names", fun _ =>
    let l := names corner
    ["part.wall", "corner.2.part.wall", "arm.front", "corner.2.arm.front"].all l.contains),
  ("a pick follows the move", fun _ =>
    (up.bind (·.faceFrame (.face "arm.piece2.top"))).toOption.any (fun f => f.o.z == 12 && f.k == vec 0 0 1)),
  ("a half of a right angle is exact, and 7 degrees are not", fun _ =>
    (told skew).toOption.any (·.2.1 == .exact) && (told seven).toOption.any (·.2.1 == .rounded) &&
      (told moves).toOption.any (·.2.1 == .rounded)),
  ("copies as bodies are named as those of a pattern", fun _ =>
    has twins ["twins.1", "twins.2"] && has turned ["turned.1", "turned.2"] && has two ["two.1", "two.2"] &&
      has three ["two.1", "two.2", "two.2.three.2"] &&
      has round ["two.1", "two.1.round.2", "two.2", "two.2.round.2"] &&
      has spread ["two.1", "two.1.spread.2", "two.2", "two.2.spread.2"]),
  ("a copy whose name is taken gets another, and the body that had it keeps it", fun _ =>
    has besideTaken ["a", "a.f.2_", "a.f.2"] && lowest besideTaken "a.f.2_" == some (0, 20, 0) &&
      lowest besideTaken "a.f.2" == some (10, -3, 1/2) &&
      has turnedTaken ["a", "a.f.2_", "a.f.2"] && lowest turnedTaken "a.f.2_" == some (-6, -4, 0) &&
      lowest turnedTaken "a.f.2" == some (10, -3, 1/2)),
  ("copies made twice by features of one name are told apart", fun _ =>
    has twice ["two.1", "two.1.f.2_", "two.1.f.2", "two.1.f.2.f.2", "two.2", "two.2.f.2_", "two.2.f.2", "two.2.f.2.f.2"] &&
      lowest twice "two.1.f.2" == some (0, 20, 0) && lowest twice "two.1.f.2_" == some (0, 40, 0)),
  ("bodies that are moved keep their names, and the others their place", fun _ =>
    has lifted ["two.1", "two.2"] && lowest lifted "two.1" == some (0, 0, 0) && lowest lifted "two.2" == some (0, 0, 10) &&
      has faced ["two.1", "two.2"] && lowest faced "two.1" == some (0, -4, -5)),
  ("a move by nothing is one, and a copy there is refused", fun _ =>
    (told (feature (name := "x") do (← part).translated (.along (vec 1 0 0) 0) (name := "x"))).toOption.any (·.1 == "40 - π") &&
      refusedBy (feature (name := "x") do (← part).translated (.along (vec 1 0 0) 0) (keep := true) (name := "x")) "x" "where the original is" &&
      refusedBy (feature (name := "x") do (← part).rotated .z 360 (keep := true) (name := "x")) "x" "where the original is" &&
      refusedBy (feature (name := "x") do (← part).duplicated (.vector (vec 0 0 0)) (name := "x")) "x" "where the original is"),
  ("no direction, no such body and an overlap are refused", fun _ =>
    refusedBy (feature (name := "x") do (← part).translated (.along (vec 0 0 0) 1) (name := "x")) "x" "no direction" &&
      refusedBy (feature (name := "x") do (← part).rotated ⟨vec 0 0 0, vec 0 0 0⟩ 90 (name := "x")) "x" "no direction" &&
      refusedBy (feature (name := "x") do (← two).translated (.vector (vec 1 0 0)) ["three"] (name := "x")) "x" "no body three" &&
      refusedBy (feature (name := "x") do (← part).duplicated (.vector (vec 1 0 0)) (name := "x")) "x"
        "the bodies x.1 and x.2 overlap")]

def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let placed := places.map fun (n, s, v, m, lo, hi) => Task.spawn fun _ => match told s with
    | .error e => [s!"{n}: {e}"]
    | .ok (v', m', box) =>
      if v == v' && m == m' && box == s!"{lo} {hi}" then [] else [s!"{n}: volume {v'}, {m'}, box {box}"]
  for t in (checks.map fun (n, ok) => Task.spawn fun _ => if ok () then [] else [n]) ++ placed do
    for fault in t.get do
      failed := failed + 1
      say s!"FAILED {fault}"
  say s!"{checks.length} checks of moved parts, and {places.length} places"
  return failed

end MovingTests
