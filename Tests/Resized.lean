import LeanKernel.Resized
import Tests.Moving

/-!
# Tests of parts and bodies that are scaled, and made thicker or thinner

In this file we scale and offset an L-shaped part with a hole, a stepped shaft and blocks, and compare the volume and the place with
those worked out by hand from the sizes.

## Tags

scale, offset, thicken, body, name, test
-/

open LeanKernel Solid

namespace ResizedTests

open MovingTests (q part told names bodies refusedBy two)

def box : Res Solid := feature do return block (vec 0 0 0) (vec 2 2 2)
def shaft : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 4) 3 ∪ cylinder (vec 0 0 4) (vec 0 0 10) 1
def round : Res Solid := feature do (← box).filletedOn [.edge "box.top" "box.right"] 1

def twice : Res Solid := feature do (← part).scaledAbout 2
def half : Res Solid := feature do (← part).scaledAbout (1 / 2) (vec 6 4 5)
def thick : Res Solid := feature do (← part).offsetBy (1 / 2)
def thin : Res Solid := feature do (← part).offsetBy (-1 / 4)
def back : Res Solid := feature do (← thick).offsetBy (-1 / 2)
def shaftThick : Res Solid := feature do (← shaft).offsetBy (1 / 2)
def roundThick : Res Solid := feature do (← round).offsetBy 1
def soft : Res Solid := feature do (← box).offsetBy 1 (rounded := true)
def hard : Res Solid := feature do (← box).offsetBy (-1 / 2) (rounded := true)

/-- Parts with their volumes, by hand. -/
def volumes : List (String × Res Solid × String) := [
  ("the part twice as big", twice, "320 - 8·π"),
  ("half as big", half, "5 - 1/8·π"),
  -- The outline is 7 × 2 and 2 × 4 above that, 5 wide, and the hole has the radius 1/2 and is 2 deep.
  ("thicker", thick, "110 - 1/2·π"),
  -- 5 1/2 × 1/2 and 1/2 × 4, 3 1/2 wide, with a hole of radius 5/4 that is 1/2 deep.
  ("thinner", thin, "133/8 - 25/32·π"),
  ("thicker and thinner again", back, "40 - π"),
  -- Radius 7/2 and 5 high, radius 3/2 and 6 above that.
  ("a stepped shaft", shaftThick, "299/4·π"),
  -- 4 × 4 × 4 with an edge rounded by 2 in the place of the edge rounded by 1.
  ("a round gets the larger radius", roundThick, "48 + 4·π"),
  -- The block, 6 plates of 4, 12 quarter rods of length 2 and a ball.
  ("rounded outer edges", soft, "32 + 22/3·π"),
  ("thinner, with rounded", hard, "1")]

def checks : List (String × (Unit → Bool)) := [
  ("the centre of a scale stays", fun _ => (told half).toOption.any (·.2.2 == s!"{((3 : Rat), (2 : Rat), (5 / 2 : Rat))} {((6 : Rat), (4 : Rat), (5 : Rat))}")),
  ("a scale and an offset are exact and keep the names of the faces", fun _ =>
    let l := names part
    [twice, half, thick, thin].all fun s =>
      (told s).toOption.any (·.2.1 == .exact) && (names s).length == l.length && (names s).all l.contains),
  ("bodies are scaled about one point, and made thinner, by name", fun _ =>
    bodies (feature (name := "x") do (← two).scaledAbout 2 (vec 0 0 0) ["two.2"]) ==
        some [("two.1", "40 - π", .exact), ("two.2", "320 - 8·π", .exact)] &&
      bodies (feature (name := "x") do (← two).offsetBy (-1 / 4)) ==
        some [("two.1", "133/8 - 25/32·π", .exact), ("two.2", "133/8 - 25/32·π", .exact)]),
  ("a factor of 0 or less, and a distance of 0, are refused", fun _ =>
    refusedBy (feature (name := "x") do (← part).scaledAbout 0) "x" "has to be above 0" &&
      refusedBy (feature (name := "x") do (← part).scaledAbout (-1)) "x" "has to be above 0" &&
      refusedBy (feature (name := "x") do (← part).offsetBy 0) "x" "its distance is 0"),
  ("a part that would lose a face or vanish is refused, with a distance that fits", fun _ =>
    let words := fun (s : Res Solid) => match s with | .error e => toString e | .ok _ => ""
    let says := fun (s : Res Solid) (t : String) => ((words s).splitOn t).length > 1
    says (feature (name := "x") do (← part).offsetBy (-1)) "; -8/25 fits" &&
      says (feature (name := "x") do (← box).offsetBy (-1)) "nothing would be left of the face box.right; -99/100 fits" &&
      says (feature (name := "x") do (← box).offsetBy (-3) (rounded := true)) "nothing would be left" &&
      refusedBy (feature (name := "x") do (← two).offsetBy 1 ["three"]) "x" "no body three")]

def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let sized := volumes.map fun (n, s, v) => Task.spawn fun _ => match told s with
    | .error e => [s!"{n}: {e}"]
    | .ok (v', _, _) => if v == v' then [] else [s!"{n}: volume {v'}"]
  for t in (checks.map fun (n, ok) => Task.spawn fun _ => if ok () then [] else [n]) ++ sized do
    for fault in t.get do
      failed := failed + 1
      say s!"FAILED {fault}"
  say s!"{checks.length} checks of scaled parts and offsets, and {volumes.length} volumes"
  return failed

end ResizedTests
