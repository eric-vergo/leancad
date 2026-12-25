import LeanKernel.Holes
import LeanKernel.Overlap
import LeanKernel.Parting
import LeanKernel.Setback

/-!
# Tests of what is told of bodies that overlap

In this file we make bodies that are apart, and others that overlap after some step, and test which pairs are told. The volumes of the
bodies of a part are added up only where no pair is, so no step that can make two bodies meet may go untold: a new body, a join, a set-back
that adds material, a fill, a shell to the outside, copies that are moved, and bodies that are put together by hand.

## Tags

bodies, overlap, volume, test
-/

open LeanKernel Solid

namespace OverlapTests

private def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

private def cube : Res Solid := feature do return block (vec (-20) (-20) (-20)) (vec 20 20 20)
/-- What lies above a cone, and outside of a ball: the piece in the middle of a face, with a foot that reaches towards the centre. -/
private def way : Res Solid := feature do
  return ((Solid.prim [(.plane (vec 0 0 (-1)) (-16), false)] none) ∪ cylinder (vec 0 0 12) (vec 0 0 30) 6 : Solid)
private def parted : Res Bodies := feature do (← cube).splitEach [("up", ← way)]
private def kept : Res Bodies := feature do (← parted).keep ["parted.up"]
/-- A ball in the place of the core. The foot of the piece above reaches into it. -/
private def core : Res Bodies := feature do (← kept).withBody (ball (vec 0 0 0) 15)
private def flatAt (z : Surd) : Solid := .prim [(.plane (vec 0 0 1) z, false)] none
/-- The flat takes from the ball what was in the foot. -/
private def flatted : Res Bodies := feature do (← core).keptIn (flatAt 12) (only := ["core"])
private def lower : Res Bodies := feature do (← core).keptIn (flatAt 11) (only := ["core"])
/-- The ball is cut from the piece. -/
private def seated : Res Bodies := feature do (← core).cutBy (ball (vec 0 0 0) 15) (only := ["parted.up"])

private def slab : Res Solid := feature do return block (vec 0 0 0) (vec 10 10 2)
private def pair : Res Bodies := feature do (← slab).withBody (block (vec 0 0 3) (vec 10 10 5))
private def halves : Res Bodies := feature do (← slab).split (halfSpace (vec 1 0 0) 5)
/-- The faces of the cut move out by 1/10, each into the other body. -/
private def grown : Res Bodies := feature do (← halves).setback ["halves"] (-q 1 10)
private def shrunk : Res Bodies := feature do (← halves).setback ["halves"] (q 1 10)
private def pinned : Res Bodies := feature do (← pair).joinTo "pair" (block (vec 1 1 2) (vec 2 2 3))
/-- An angle with a tooth of the other body near its inner edge, which a fill takes. -/
private def toothed : Res Bodies := feature do
  ((block (vec 0 0 0) (vec 10 4 1)) ∪ block (vec 0 0 0) (vec 1 4 10) : Solid).withBody (block (vec 1 1 1) (vec (q 5 4) 2 (q 5 4)))
private def filledIn : Res Bodies := feature do
  (← toothed).on "toothed.base" fun s => s.filleted (fun p => (p.x - 1).isZero && (p.z - 1).isZero) 3
private def shelled : Res Bodies := feature do
  (← pair).on "pair.base" fun s => s.shelledOn [.face "slab.bottom"] 2 (outward := true)
private def moved : Res Bodies := feature do (← pair).on "pair" fun s => s.moved (vec 0 0 (-2))
private def byHand : Bodies := ⟨[.of "a" (block (vec 0 0 0) (vec 2 2 2)), .of "b" (block (vec 1 1 1) (vec 3 3 3))]⟩
private def besides : Res Bodies := feature do (← slab).bodies "slab" |>.beside "ball" (.solid (ball (vec 5 5 2) 1))
private def about : Bodies := ⟨[.of "a" ((ball (vec 0 0 0) 2).withMark .approximate), .of "b" (ball (vec (q 12 5) (q 16 5) 0) 2)]⟩

/-- A part, and the pairs that are to be told of it, each with whether the two are shown to overlap. -/
private def rows : List (String × Res Bodies × List Overlap) := [
  ("the bodies of a split", parted, []),
  ("a new body in a foot", core, [⟨"parted.up", "core", true, .exact⟩]),
  ("a flat that touches the foot", flatted, []),
  ("a flat below the foot", lower, []),
  ("the new body cut from the other", seated, []),
  ("two bodies with a gap", pair, []),
  ("a cut whose faces move out", grown, [⟨"halves.inside", "halves.outside", true, .exact⟩]),
  ("a cut whose faces move in", shrunk, []),
  ("a pin that touches the other body", pinned, []),
  ("a body near an inner edge", toothed, []),
  ("a round that fills the edge", filledIn, [⟨"toothed.base", "toothed", true, .exact⟩]),
  ("a shell to the outside", shelled, [⟨"pair.base", "pair", true, .exact⟩]),
  ("a body that is moved into the other", moved, [⟨"pair.base", "pair", true, .exact⟩]),
  ("bodies put together by hand", .ok byHand, [⟨"a", "b", true, .exact⟩]),
  ("a body beside another, in it", besides, [⟨"slab", "ball", true, .exact⟩]),
  ("approximate bodies that touch", .ok about, [⟨"a", "b", false, .exact⟩])]

private def one : Solid := block (vec 0 0 0) (vec 2 2 2)

/-- Bodies of other marks than exact, the pairs that are told of them, and how exact it is that the others are apart. -/
private def marked : List (String × List (String × Solid) × List Overlap × Exactness) :=
  let far := block (vec 5 5 5) (vec 6 6 6)
  let into := block (vec 1 1 1) (vec 3 3 3)
  let half := halfSpace (vec 1 0 0) 1
  [("exact bodies with a gap", [("a", one), ("b", far)], [], .exact),
   ("an exact body and a rounded one with a gap", [("a", one), ("b", far.withMark .rounded)], [], .rounded),
   ("an exact body and an approximate one with a gap", [("a", one), ("b", far.withMark .approximate)], [], .approximate),
   ("an approximate body in an exact one", [("a", one), ("b", into.withMark .approximate)], [⟨"a", "b", true, .approximate⟩], .exact),
   ("a rounded body in an exact one", [("a", one), ("b", into.withMark .rounded)], [⟨"a", "b", true, .rounded⟩], .exact),
   ("two halves of an approximate solid", [("a", one.withMark .approximate ∩ half), ("b", one.withMark .approximate \ half)], [], .exact)]

/-- What is refused still: a piece that is joined where another body is. -/
private def refused : List (String × Res Bodies × String) := [
  ("a piece joined in another body", do (← pair).joinTo "pair" (block (vec 1 1 1) (vec 2 2 3)), "overlap"),
  ("a copy in another body", do (← pair).copied (.along (vec 0 0 1) 1 2) (only := ["pair.base"]), "overlap")]

/-- Runs the tests, says with `say` which failed, and returns how many. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, b, wanted) in rows do
    match b with
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
    | .ok b => unless b.overlaps == wanted do failed := failed + 1; say s!"FAIL {what}: {repr b.overlaps}"
  for (what, b, word) in refused do
    match b with
    | .ok _ => failed := failed + 1; say s!"FAIL {what}: not refused"
    | .error e => unless (e.why.splitOn word).length > 1 do failed := failed + 1; say s!"FAIL {what}: {e.why}"
  -- A join to a body that another one overlaps already asks about the piece alone.
  match do (← core).joinTo "core" (block (vec (-2) (-2) (-16)) (vec 2 2 (-14))) with
  | .ok _ => pure ()
  | .error e => failed := failed + 1; say s!"FAIL a join to a body that overlaps another: {e.why}"
  for (what, l, wanted) in marked do
    let got := (Bodies.mk (l.map fun (n, s) => .of n s)).meetings
    unless got == wanted do failed := failed + 1; say s!"FAIL {what}: {repr got}"
  say s!"{rows.length + refused.length + marked.length + 1} parts whose bodies overlap or do not: {failed} failed"
  return failed

end OverlapTests
