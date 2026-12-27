import LeanKernel.Ops
import LeanKernel.Edit

/-!
# Tests of edited solids

A solid with several parts on one face has regions that no single place on an edge shows. In this file we test that such a solid,
described by its faces, moved or with a part deleted, has the volume that the sum of its blocks gives. That sum is worked
out here with rational numbers alone.

## Tags

edit, face, region, test
-/

open LeanKernel Solid

namespace EditedTests

/-- A block by two opposite corners. -/
abbrev Box := (Rat × Rat × Rat) × (Rat × Rat × Rat)

/-- Blocks joined, less other blocks. -/
structure Boxes where
  add : List Box
  cut : List Box := []

def Boxes.solid (s : Boxes) : Solid :=
  let at_ := fun (p : Rat × Rat × Rat) => vec (.ofRat p.1) (.ofRat p.2.1) (.ofRat p.2.2)
  let one := fun (b : Box) => block (at_ b.1) (at_ b.2)
  s.cut.foldl (fun s b => s \ one b) (unions (s.add.map one))

/-- The volume, as the sum over the cells into which all corners divide space. -/
def Boxes.volume (s : Boxes) : Rat :=
  let spans := fun (f : Rat × Rat × Rat → Rat) =>
    let l := (((s.add ++ s.cut).flatMap fun (a, b) => [f a, f b]).mergeSort (· ≤ ·)).eraseDups
    l.zip (l.drop 1)
  let within := fun (x y z : Rat) (b : Box) =>
    b.1.1 < x && x < b.2.1 && b.1.2.1 < y && y < b.2.2.1 && b.1.2.2 < z && z < b.2.2.2
  (spans (·.1)).foldl (init := 0) fun v (x, x') => (spans (·.2.1)).foldl (init := v) fun v (y, y') =>
    (spans (·.2.2)).foldl (init := v) fun v (z, z') =>
      let here := within ((x + x') / 2) ((y + y') / 2) ((z + z') / 2)
      if s.add.any here && !s.cut.any here then v + (x' - x) * (y' - y) * (z' - z) else v

/-- A block of `length` by 4 by 4 with a step 2 high and 2 wide over each of the `spans` of its length. -/
def steps (length : Rat) (spans : List (Rat × Rat)) : Boxes :=
  { add := ((0, 0, 0), (length, 4, 4)) :: spans.map fun (a, b) => ((a, 1, 4), (b, 3, 6)) }

/-- Blocks whose volumes are known by hand. -/
def table : List (Boxes × Rat) := [
  (steps 10 [(1, 3), (5, 7)], 176),
  (steps 10 [(3 / 2, 3), (5, 7)], 174),
  (steps 8 [(4 / 5, 3), (4, 6)], 724 / 5),
  (steps 10 [(6 / 5, 2), (3, 4)], 836 / 5),
  (steps 10 [(11 / 10, 2), (5 / 2, 3)], 828 / 5),
  (steps 20 [(1, 2), (4, 6), (7, 10), (12, 13), (15, 17)], 356),
  ({ add := [((0, 0, 0), (10, 4, 4))], cut := [((1, 1, 2), (3, 3, 5)), ((5, 1, 2), (7, 3, 5))] }, 144),
  ({ add := [((0, 0, 0), (10, 4, 4)), ((1, 1, 4), (3, 3, 6))], cut := [((5, 1, 1), (7, 3, 5))] }, 156),
  ({ add := [((0, 0, 0), (10, 10, 4)), ((1, 1, 4), (3, 3, 6)), ((7, 1, 4), (9, 3, 6)), ((1, 7, 4), (3, 9, 6)),
      ((7, 7, 4), (9, 9, 6))] }, 432)]

/-- One of `n` numbers, from the state of a generator. -/
def pick (n : Nat) : StateM Nat Nat := do
  let s := ((← get) * 1103515245 + 12345) % 2147483648
  set s
  return (s / 65536) % n

/-- A block 10 by 8 by 5 with `k` steps or pockets of any place and size, no two faces of theirs in one
plane but the top of the block. -/
def random (k : Nat) : StateM Nat Boxes := do
  let mut s : Boxes := { add := [((0, 0, 0), (10, 8, 5))] }
  for i in List.range k do
    let quarters := fun (n : Nat) => do return mkRat (2 + (← pick n)) 4
    let e := mkRat i 16
    let (x, y, w, d, h) := (← quarters 26, ← quarters 18, ← quarters 10, ← quarters 10, ← quarters 14)
    let (x', y') := (min (x + w) (19 / 2) + e / 2, min (y + d) (15 / 2) + e / 2)
    if (← pick 2) == 1 then s := { s with cut := s.cut ++ [((x + e, y + e, max (1 / 2) (5 - h) + e), (x', y', 8 + e))] }
    else s := { s with add := s.add ++ [((x + e, y + e, 5), (x', y', 5 + h + e))] }
  return s

/-- The volume of a solid that is marked exact. -/
def exact? (s : Res Solid) : Option Val := match s.bind (·.report) with
  | .ok r => if r.exactness == .exact then some r.volume else none
  | .error _ => none

def has (v : Val) (s : Res Solid) : Bool := (exact? s).any fun w => (w - v).isZero

def rat (v : Rat) : Val := .ofSurd (.ofRat v)

/-- The solid described by its faces. -/
def described (s : Solid) : Res Solid := do return (← s.fromFaces (← Brep.make s)).1

def same (s : Solid) : Res Solid := s.edited fun t => pure (some t)

/-- The solid turned about the z axis, tilted about the x axis, and moved. -/
def leant (s : Solid) : Res Solid := do
  (← s.turned (.ofRat (3 / 5)) (.ofRat (4 / 5))).placed (vec 1 2 3) (vec 1 0 0) (vec 0 (.ofRat (12 / 13)) (.ofRat (5 / 13)))
    (vec 0 (.ofRat (-5 / 13)) (.ofRat (12 / 13)))

/-- The plane `z = h` moved to `z = h'`. -/
def lift (h h' : Rat) (t : Surf) : Res (Option Surf) :=
  pure <| some <| match t.same (.plane (vec 0 0 1) (.ofRat h)) with
    | some false => .plane (vec 0 0 1) (.ofRat h')
    | some true => .plane (vec 0 0 (-1)) (.ofRat (-h'))
    | none => t

/-- The edit that deletes the faces of a step or a pocket, but its face in the top of the block. -/
def without (b : Box) (step : Bool) (t : Surf) : Res (Option Surf) :=
  let faces := [Surf.plane (vec 1 0 0) (.ofRat b.1.1), .plane (vec 1 0 0) (.ofRat b.2.1), .plane (vec 0 1 0) (.ofRat b.1.2.1),
    .plane (vec 0 1 0) (.ofRat b.2.2.1), .plane (vec 0 0 1) (.ofRat (if step then b.2.2.2 else b.1.2.2))]
  pure (if faces.any fun f => (f.same t).isSome then none else some t)

/-- The volume of the shape with the top of its first block at `h`. -/
def raised (s : Boxes) (h : Rat) : Rat := match s.add with
  | (a, b) :: more => Boxes.volume { s with add := (a, (b.1, b.2.1, h)) :: more }
  | [] => 0

def tableChecks : List (String × Bool) := table.zipIdx.flatMap fun ((s, v), i) => [
  (s!"shape {i} has the volume worked out by hand", s.volume == v && has (rat v) (pure s.solid)),
  (s!"shape {i} edited without a change", has (rat v) (same s.solid)),
  (s!"shape {i} described by its faces", has (rat v) (described s.solid)),
  (s!"shape {i} with its top moved up", has (rat (raised s (9 / 2))) (s.solid.edited (lift 4 (9 / 2)))),
  (s!"shape {i} turned and tilted, edited without a change", has (rat v) (do same (← leant s.solid))),
  (s!"shape {i} turned and tilted, described by its faces", has (rat v) (do described (← leant s.solid)))]

/-- Shapes with round faces: each is described by its faces with the volume that it has. -/
def round : List (String × Solid) :=
  let base := block (vec 0 0 0) (vec 12 6 4)
  let post := fun (x : Surd) => cylinder (vec x 3 4) (vec x 3 7) 1
  let hole := fun (x : Surd) => cylinder (vec x 3 1) (vec x 3 5) 1
  [("a block with two round posts", base ∪ post 3 ∪ post 7),
   ("a block with a round post and a round pocket", (base ∪ post 3) \ hole 7),
   ("a block with a step and a round pocket", (base ∪ block (vec 1 1 4) (vec 3 3 6)) \ hole 7),
   ("a block with two bowls", (base \ ball (vec 3 3 4) 2) \ ball (vec 9 3 4) 2)]

def roundChecks : List (String × Bool) :=
  let base := block (vec 0 0 0) (vec 12 6 4)
  let post := fun (x : Surd) => cylinder (vec x 3 4) (vec x 3 7) 1
  let of := fun (t : Surf) => t matches .cyl .. || (t.same (.plane (vec 0 0 1) 7)).isSome
  round.map (fun (name, s) => (s!"{name}, described by its faces",
    (exact? (pure s)).any fun v => has v (described s) && has v (same s))) ++
  [("two round posts deleted", has (rat 288) ((base ∪ post 3 ∪ post 7).edited fun t =>
      pure (if of t then none else some t)))]

/-- Random shapes, each with how its edits come out: whether one is wrong, and whether the deletion of its first step or pocket is
refused. -/
def randomChecks (seed count : Nat) : List (String × Task (Option Bool)) :=
  let (shapes, _) := ((List.range count).mapM fun i => random (2 + i % 3)).run seed
  shapes.zipIdx.map fun (s, i) => (s!"random shape {i}", Task.spawn fun _ =>
    let v := rat s.volume
    let (b, step, left) := match s.add, s.cut with
      | a :: b :: more, _ => (b, true, { s with add := a :: more })
      | _, b :: more => (b, false, { s with cut := more })
      | _, _ => (((0, 0, 0), (0, 0, 0)), true, s)
    let gone := s.solid.edited (without b step)
    let right := has v (same s.solid) && has v (described s.solid) &&
      has (rat (raised s (21 / 4))) (s.solid.edited (lift 5 (21 / 4))) && (!gone.isOk || has (rat left.volume) gone)
    if right then some gone.isOk else none)

/-- Run the tests, print each that fails and a line that counts them, and return how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let checks := tableChecks ++ roundChecks
  for (name, ok) in checks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  let random := randomChecks 5 40
  for (name, t) in random do
    if t.get.isNone then
      failed := failed + 1
      say s!"FAILED {name}: an edit has a wrong volume"
  let made := random.countP (·.2.get == some true)
  -- A deletion may be refused, where the faces left do not tell what becomes of a region. Most are not.
  if made < 34 then
    failed := failed + 1
    say s!"FAILED only {made} of {random.length} deletions from random shapes are made"
  say s!"{checks.length} checks of edited solids, {random.length} random shapes edited, {made} with a part deleted"
  return failed

end EditedTests
