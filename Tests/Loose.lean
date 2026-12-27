import LeanKernel.Edit
import LeanKernel.Select

/-!
# Tests of a change along an edge with other parts of the solid beside it

A round or a chamfer takes from the edge's own part alone (`Solid.Corner.ownOnly`). In this file other parts lie where it cuts:
an arm that stands free over a slanted end, a body across a slot, however thin, and a block that lies loose in a hollow. Each of these is
made with the volume worked out by hand, or refused, and never made with another volume.

## Tags

round, chamfer, edge, body, slot, hollow, test
-/

open LeanKernel Solid

namespace LooseTests

private def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
private def cube (n : String) (a b c d e f : Surd) : Solid := (block (vec a b c) (vec d e f)).called n
private def box : Solid := cube "p" 0 0 0 10 10 10
/-- What lies between the planes `m · x = lo` and `m · x = hi`. -/
private def layer (m : P3) (lo hi : Surd) : Solid :=
  ((block (vec (-9) (-9) (-9)) (vec 19 19 19) ∩ halfSpace m hi) ∩ halfSpace (-m) (-lo)).called "k"

/-- A change by the size `r` of the edge with its middle at `m`, round or not. -/
private def change (round : Bool) (m : P3) (r : Surd) (s : Solid) : Res Solid :=
  if round then s.filleted (· == m) r else s.bevelled (· == m) (fun _ => false) (.two r r)

/-- What the change takes at a right angle, where the edge's length is `l + a u + b v` at the distances `u` and `v` from its two faces, with
`k = a + b`: the area of the cross-section times `l`, and `k` times its moment about a face. -/
private def takes (round : Bool) (r l k : Surd) : Val :=
  let (r2, r3) := (r * r, r * r * r)
  if round then Val.ofSurd (r2 * l + r3 * k * q 5 6) - Val.ofSurd ((r2 * l + r3 * k) * q 1 4) * Val.pi
  else Val.ofSurd (r2 * l * q 1 2 + r3 * k * q 1 6)

/-- The box with an end that leans back from its edge at x = y = 10. -/
private def leant : Solid := box ∩ (cube "a" (-1) (-1) (-1) 11 11 11 ∩ halfSpace (vec (-2) 0 1) (-12))
/-- An arm over that end that touches nothing, or, from z = 34/5, touches the end along a line. -/
private def arm (z : Surd) : Solid := cube "arm" (q 46 5) (q 46 5) z (q 47 5) 12 (q 38 5)
private def slotted (g : Surd) : Solid := box \ layer (vec (q (-3) 4) 2 1) (q 63 4) (q 63 4 + g)
private def drilled : Solid :=
  (box \ layer (vec (q (-1) 4) (q (-3) 2) 1) (q (-41) 4) (q (-39) 4)) \ (cylinder (vec 7 7 (-1)) (vec 7 7 11) (q 1 2)).called "h"
private def hollow (a b : Surd) : Solid := box \ cube "h" a a 4 b b 5
private def bracket : Solid := cube "p" 0 0 0 10 2 10 ∪ cube "w" 0 0 0 2 10 10
private def gap (g : Surd) : Solid := bracket \ layer (vec (q (-1) 2) (q 1 4) 1) 5 (5 + g)

/-- A solid, the middle of one of its edges, the size of the change, the edge's length and how it grows (`takes`), and whether the change
has to be given. What fills an edge is below 0. -/
private def cases : List (String × Solid × P3 × Surd × Surd × Surd × Bool) := [
  ("an end that leans", leant, vec 10 10 4, 3, 8, -2, true),
  ("an arm beside it", leant ∪ arm (q 36 5), vec 10 10 4, 3, 8, -2, false),
  ("an arm that touches it along a line", leant ∪ arm (q 34 5), vec 10 10 4, 3, 8, -2, false),
  ("a hollow clear of the change", hollow (q 17 2) (q 19 2), vec 10 10 5, q 1 4, 10, 0, true),
  ("a loose block in a hollow", hollow (q 17 2) (q 39 4) ∪ cube "l" (q 69 8) (q 69 8) (q 33 8) (q 77 8) (q 77 8) (q 39 8),
    vec 10 10 5, 2, 10, 0, false),
  ("a bore beside a slot", drilled, vec 10 10 (q 29 8), q 1 2, q 29 4, q (-7) 4, false),
  ("a hollow edge", bracket, vec 2 2 5, 1, -10, 0, true),
  ("a hollow edge up to a gap", gap (q 1 8), vec 2 2 (q 11 4), 1, q (-11) 2, q (-1) 4, true),
  ("a hollow edge with a bar beside it", bracket ∪ cube "b" (q 5 2) (q 5 2) 4 3 3 6, vec 2 2 5, 1, -10, 0, true),
  ("a hollow edge with a pocket beside it", bracket \ cube "b" 1 5 4 3 6 6, vec 2 2 5, 1, -10, 0, true)] ++
  [q 1 8, q 1 1000, q 1 1000000].flatMap fun g => [
    (s!"a slot of {g}, the one side", slotted g, vec 10 (q 133 16 + g * q 1 4) 10, 1, q 27 8 - g * q 1 2, q (-1) 8, false),
    (s!"a slot of {g}, the other side", slotted g, vec 10 (q 53 16) 10, 1, q 53 8, q 1 8, false)]

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, s, m, r, l, k, needed) in cases do
    for round in [true, false] do
      let volume := fun (s : Res Solid) => show Res Val from do return (← (← Brep.make (← s)).measure).volume
      let named := s!"{what}, {if round then "round" else "chamfer"}"
      match volume (.ok s), volume (change round m r s) with
      | .ok before, .ok after =>
        unless (before - after - takes round r l k).isZero do failed := failed + 1; say s!"FAILED {named}: another volume, {after}"
      | _, .error e => if needed || (e.why.splitOn "no edge is picked").length > 1 then failed := failed + 1; say s!"FAILED {named}: {e.why}"
      | .error e, _ => failed := failed + 1; say s!"FAILED {named}: {e.why}"
  -- A hollow that lies all within what is taken goes with it.
  for round in [true, false] do
    let volume := fun (s : Solid) => show Res Val from do return (← (← Brep.make (← change round (vec 10 10 5) 2 s)).measure).volume
    match volume box, volume (hollow (q 97 10) (q 39 4)) with
    | .ok a, .ok b => unless (a - b).isZero do failed := failed + 1; say s!"FAILED a hollow within what is taken: {b}, not {a}"
    | .error e, _ | _, .error e => failed := failed + 1; say s!"FAILED a hollow within what is taken: {e.why}"
  -- What is refused names the place and the way out.
  let why := match change true (vec 10 10 4) 3 (leant ∪ arm (q 36 5)) with | .ok _ => "made" | .error e => e.why
  let told := "a round of radius 3 cannot be made: it would take a piece of another part of the solid, at (93/10, 10, 36/5), that does not " ++
    "hang together with the edge there; make it before that part is joined"
  if why != told then failed := failed + 1; say s!"FAILED the words for an arm beside an edge: {why}"
  say s!"{2 * cases.length} changes of edges with other parts beside them: {failed} failed"
  return failed

end LooseTests
