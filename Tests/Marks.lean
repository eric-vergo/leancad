import LeanKernel.Holes
import LeanKernel.Joining
import LeanKernel.Parting

/-!
# Tests of how exact a body is that stands beside another solid

In this file we place a body and a solid in 26 ways, touching, with a gap or one inside the other, and mark the solid as exact, rounded or
approximate. We test how exact the body is after `cutBy`, `keptIn`, `split`, `splitEach` and `joinTo`: as the solid, unless a clear gap is
between their boxes, and never more exact than its own recipe. `withBody` leaves each body as exact as its recipe is.

## Tags

bodies, exactness, test
-/

open LeanKernel Solid

namespace MarkTests

private def box (a b c d e f : Surd) : Solid := block (vec a b c) (vec d e f)

/-- `10⁻ⁿ`. -/
private def tiny (n : Nat) : Surd := .ofRat (mkRat 1 (10 ^ n))

private def half (n : Int) : Surd := .ofRat (mkRat n 2)

/-- How a body and a solid lie to each other. -/
private inductive Lie where
  /-- They touch, or are too near to each other for numbers that are not exact. -/
  | near
  /-- Their boxes have a gap that is clear for rounded numbers, and not for approximate ones. -/
  | narrow
  /-- Their boxes have a clear gap. -/
  | clear
  /-- They overlap by very little. -/
  | sliver
  /-- One is inside a hollow of the other, or the solid takes all of the second body. -/
  | nested
deriving BEq

/-- The mark that a body has beside a solid of the mark `m`. -/
private def Lie.told (l : Lie) (m : Exactness) : Exactness := match l, m with
  | .clear, _ | .narrow, .rounded => .exact
  | _, m => m

private def cube : Solid := box 0 0 0 10 10 10
private def hollow : Solid := cube \ box 2 2 2 8 8 8
/-- A body that the solids go through, far above the cube. -/
private def above : Solid := box 0 0 20 20 20 30
private def core : Solid := box 4 4 4 5 5 (half 9)
/-- The half-space above the height `z`. -/
private def over (z : Surd) : Solid := .prim [(.plane (vec 0 0 (-1)) (-z), false)] none

/-- A body, a solid beside it, and another body, which the solid goes through or takes. -/
private def places : List (String × Lie × Solid × Solid × Solid) := [
  ("a face", .near, cube, box 0 0 10 10 10 25, above),
  ("a face, a gap of 1", .clear, cube, box 0 0 11 10 10 25, above),
  ("a face, a gap of 1/1000", .narrow, cube, box 0 0 (10 + tiny 3) 10 10 25, above),
  ("a face, a gap of 10⁻⁷", .near, cube, box 0 0 (10 + tiny 7) 10 10 25, above),
  ("a face, a gap of 10⁻³⁰", .near, cube, box 0 0 (10 + tiny 30) 10 10 25, above),
  ("a face, an overlap of 10⁻³⁰", .sliver, cube, box 0 0 (10 - tiny 30) 10 10 25, above),
  ("an edge", .near, cube, box 10 0 10 20 10 25, above),
  ("an edge, a gap of 10⁻³⁰", .near, cube, box (10 + tiny 30) 0 (10 + tiny 30) 20 10 25, above),
  ("a corner", .near, cube, box 10 10 10 20 20 25, above),
  ("a cylinder on a face", .near, cube, cylinder (vec 0 5 18) (vec 10 5 18) 8, above),
  ("a cylinder over a face", .clear, cube, cylinder (vec 0 5 19) (vec 10 5 19) 8, above),
  ("a ball on a face", .near, cube, ball (vec 5 5 18) 8, above),
  ("a ball on an edge", .near, cube, ball (vec 13 5 14) 5 ∪ box 13 4 14 14 6 25, above),
  ("a block in a hollow", .nested, hollow, box 2 2 2 8 8 8, core),
  ("a block in a hollow, a gap of 1", .nested, hollow, box 3 3 3 7 7 7, core),
  ("a ball in a hollow", .nested, hollow, ball (vec 5 5 5) 3, core),
  ("a half-space", .nested, cube, over 10, above),
  ("a half-space, a gap of 5", .near, cube, over 15 ∩ box (-50) (-50) (-50) 50 50 25, above)]

/-- Solids around the cube, where the flag says so, and in the hollow of the other body. -/
private def around : List (String × Bool × Solid) := [
  ("the same faces", true, cube), ("one face", true, box (-1) (-1) 0 11 11 11), ("a gap of 1", true, box (-1) (-1) (-1) 11 11 11),
  ("a ball through the corners", true, ball (vec 5 5 5) (Surd.sqrtRat 75)),
  ("a cylinder through four edges", true, cylinder (vec 5 5 (-1)) (vec 5 5 11) (Surd.sqrtRat 50)),
  ("in a hollow", false, box 2 2 2 8 8 8), ("in a hollow, a gap of 1", false, box 3 3 3 7 7 7),
  ("a ball in a hollow", false, ball (vec 5 5 5) 3)]

private def two (s c : Solid) : Bodies := ⟨[.of "s" (s.called "s"), .of "c" (c.called "c")]⟩

private def marks (b : Res Bodies) : Option (List Exactness) := (b.map (·.list.map (·.solid.exactness))).toOption

/-- What is tested, what it gives and what it is to give: the marks of the bodies, or `none` where it is refused. -/
private abbrev Row := String × Option (List Exactness) × Option (List Exactness)

private def besides (m : Exactness) : List Row := places.flatMap fun (what, lie, s, t, c) =>
  let t := t.withMark m; let b := two s c; let w := lie.told m
  let cut := if lie == .nested then none else some (if lie == .sliver then [m, m, m, m] else [w, m, m])
  let joined := if lie == .sliver then none else some [w, m]
  [(s!"cutBy, {what}", marks (b.cutBy t [] "f"), if lie == .nested then none else some [w, m]),
   (s!"split, {what}", marks (b.split t [] "f"), cut), (s!"splitEach, {what}", marks (b.splitEach [("w", t)] [] "f"), cut),
   (s!"withBody, {what}", marks ((Bodies.mk [.of "s" (s.called "s")]).withBody t "f"), some [.exact, m]),
   (s!"joinTo, {what}", marks (b.joinTo "c" t "f"), joined)]

/-- The solid also goes through a block far away, so that `split` splits something. -/
private def arounds (m : Exactness) : List Row := around.flatMap fun (what, holds, t) =>
  let far := box 40 40 40 41 41 41
  let more := (t ∪ box 40 40 40 41 41 (half 81) : Solid).withMark m
  let b := two (if holds then cube else hollow) far
  (if holds then [(s!"keptIn, {what}", marks (b.keptIn (t.withMark m) ["s"] "f"), some [m, .exact])]
    else [(s!"cutBy, {what}", marks (b.cutBy more [] "f"), some [m, m])]) ++
  [(s!"split, {what}", marks (b.split more [] "f"), some [m, m, m]),
   (s!"splitEach, {what}", marks (b.splitEach [("w", more)] [] "f"), some [m, m, m])]

/-- Bodies that have a mark of their own: one more far away changes none, and is itself as exact as its recipe. -/
private def own : List Row :=
  let one := fun (s : Solid) (m : Exactness) => Bodies.mk [.of "s" (s.withMark m)]
  let new := box 0 0 1010 10 10 1011
  let part := fun (m : Exactness) => Bodies.mk [.of "a" ((box 0 0 0 1 1 1).withMark m), .of "b" ((box 1 0 0 2 1 1).withMark m)]
  [.rounded, .approximate].flatMap fun m =>
    [(s!"a new body far from one that is {m}", marks ((one cube m).withBody new "f"), some [m, .exact]),
     (s!"a new body that is {m}, far from an exact one", marks ((one cube .exact).withBody (new.withMark m) "f"), some [.exact, m]),
     (s!"a new body far from two that are {m}", marks ((part m).withBody (box 9 9 9 10 10 10) "f"), some [m, m, .exact]),
     (s!"a new body on one of two that are {m}", marks ((part m).withBody (box 0 1 0 1 2 1) "f"), some [m, m, .exact])]

/-- Runs the tests, says with `say` which failed, and returns how many. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let marked := [Exactness.exact, .rounded, .approximate].flatMap fun m => (besides m ++ arounds m).map fun (what, r) => (s!"{m}, {what}", r)
  let rows := marked ++ own
  for (what, got, wanted) in rows do
    unless got == wanted do failed := failed + 1; say s!"FAIL {what}: {got}, not {wanted}"
  say s!"{rows.length} marks of bodies beside a solid: {failed} failed"
  return failed

end MarkTests
