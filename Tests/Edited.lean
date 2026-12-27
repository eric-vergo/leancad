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

/-- The same blocks in other recipes: as they are, from the last to the first, and with each cut before they are joined. -/
def Boxes.orders (s : Boxes) : List Solid :=
  [s.solid, ({ add := s.add.reverse, cut := s.cut.reverse } : Boxes).solid, unions (s.add.map fun b => { s with add := [b] }.solid)]

/-- The coordinates of the corners along each axis, in order. -/
def Boxes.ticks (s : Boxes) : Array (Array Rat) := #[(·.1), (·.2.1), (·.2.2)].map fun (f : Rat × Rat × Rat → Rat) =>
  (((s.add ++ s.cut).flatMap fun (a, b) => [f a, f b]).mergeSort (· ≤ ·)).eraseDups.toArray

def Boxes.has (s : Boxes) (p : Rat × Rat × Rat) : Bool :=
  let within := fun (b : Box) => b.1.1 < p.1 && p.1 < b.2.1 && b.1.2.1 < p.2.1 && p.2.1 < b.2.2.1 && b.1.2.2 < p.2.2 && p.2.2 < b.2.2.2
  s.add.any within && !s.cut.any within

/-- The middle and the volume of each cell into which all corners divide space. -/
def Boxes.cells (s : Boxes) : List ((Rat × Rat × Rat) × Rat) :=
  let spans := s.ticks.map fun l => l.toList.zip (l.toList.drop 1)
  (spans[0]!).flatMap fun (x, x') => (spans[1]!).flatMap fun (y, y') => (spans[2]!).map fun (z, z') =>
    (((x + x') / 2, (y + y') / 2, (z + z') / 2), (x' - x) * (y' - y) * (z' - z))

/-- The volume, as the sum over the cells. -/
def Boxes.volume (s : Boxes) : Rat := s.cells.foldl (fun v (p, w) => if s.has p then v + w else v) 0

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

/-- A hole upright at `x`, through one wall of a pipe that has another hole there, in several recipes. -/
def holed (r x : Rat) : List Solid :=
  let pipe := cylinder (vec 0 0 0) (vec 20 0 0) 5
  let bore := cylinder (vec (-1) 0 0) (vec 21 0 0) 4
  let hole := fun (r x : Rat) => cylinder (vec (.ofRat x) 0 0) (vec (.ofRat x) 0 6) (.ofRat r)
  [((pipe \ bore) \ hole r x) \ hole 1 11, ((pipe \ hole 1 11) \ hole r x) \ bore, pipe \ unions [hole r x, bore, hole 1 11]]

/-- A hole upright at `x` through a plate that has another above it, joined to it at an end, in several recipes. -/
def plates (r x : Rat) : List Solid :=
  let low := block (vec 0 0 0) (vec 20 10 2)
  let more := [block (vec 4 0 4) (vec 20 10 6), block (vec 16 0 2) (vec 20 10 4)]
  let hole := cylinder (vec (.ofRat x) 5 (-1)) (vec (.ofRat x) 5 3) (.ofRat r)
  [unions ((low \ hole) :: more), unions (low :: more) \ hole, unions (more ++ [low \ hole])]

/-- The edit that takes an upright hole, given by its place in `y`, its radius and its place in `x`, to another. -/
def drill (from_ to_ : Rat × Rat × Rat) (t : Surf) : Res (Option Surf) :=
  let wall := fun ((y, r, x) : Rat × Rat × Rat) => Surf.cyl (vec (.ofRat x) (.ofRat y) 0) (vec 0 0 1) (.ofRat (r * r))
  pure <| some <| match t.same (wall from_) with
    | some turned => (wall to_).facingOut (!turned)
    | none => t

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
  -- A hole made wider, or moved, goes through the same wall of a pipe, and the same plate of two, in each order of the cuts.
  (holed 1 8).zipIdx.flatMap (fun (s, i) => [((3 / 2 : Rat), (8 : Rat)), (1, 6)].map fun (r, x) => (s!"a hole in a pipe, recipe {i}, radius {r} at {x}",
    (exact? (.ok ((holed r x)[i]!))).any (has · (s.edited (drill (0, 1, 8) (0, r, x)))))) ++
  (plates 1 4).zipIdx.flatMap (fun (s, i) => [((3 : Rat), (4 : Rat)), (1, 8), (1, 14)].map fun (r, x) =>
    (s!"a hole in the lower of two plates, recipe {i}, radius {r} at {x}",
      (exact? (.ok ((plates r x)[i]!))).any (has · (s.edited (drill (5, 1, 4) (5, r, x)))))) ++
  [("two round posts deleted", has (rat 288) ((base ∪ post 3 ∪ post 7).edited fun t =>
      pure (if of t then none else some t)))]

/-- Random shapes, each with how its edits come out: whether one is wrong, and whether the deletion of its first step or pocket is
refused. -/
def randomChecks (seed count : Nat) : List (String × (Unit → Option Bool)) :=
  let (shapes, _) := ((List.range count).mapM fun i => random (2 + i % 3)).run seed
  shapes.zipIdx.map fun (s, i) => (s!"random shape {i}", fun _ =>
    let v := rat s.volume
    let (b, step, left) := match s.add, s.cut with
      | a :: b :: more, _ => (b, true, { s with add := a :: more })
      | _, b :: more => (b, false, { s with cut := more })
      | _, _ => (((0, 0, 0), (0, 0, 0)), true, s)
    let made := s.orders[i % 3]!
    let gone := made.edited (without b step)
    let right := has v (same made) && has v (described made) &&
      has (rat (raised s (21 / 4))) (made.edited (lift 5 (21 / 4))) && (!gone.isOk || has (rat left.volume) gone)
    if right then some gone.isOk else none)

/-! ### Faces moved past others -/

/-- A plane across an axis: the number of the axis, and where. -/
abbrev Cross := Nat × Rat

/-- `p` with its coordinate along the axis `i` put at `x`. -/
def put (i : Nat) (x : Rat) (p : Rat × Rat × Rat) : Rat × Rat × Rat :=
  if i == 0 then (x, p.2) else if i == 1 then (p.1, x, p.2.2) else (p.1, p.2.1, x)

def along (i : Nat) (p : Rat × Rat × Rat) : Rat := if i == 0 then p.1 else if i == 1 then p.2.1 else p.2.2

/-- Whether the blocks have the point `p` after their faces in the plane `c` have moved to `x`: where a face passes over `p`, that is told by
what the face leaves behind it, and else by the blocks. Nothing but the faces counts, not which block has them. -/
def Boxes.after (s : Boxes) (c : Cross) (x : Rat) (p : Rat × Rat × Rat) : Bool :=
  let (lo, hi) := (min c.2 x, max c.2 x)
  -- Two planes on either side of `c`, as near as no other corner is.
  let near := ((s.ticks[c.1]!).toList.filter (· != c.2)).foldl (fun d y => min d ((if y < c.2 then c.2 - y else y - c.2) / 2)) 1
  let (before, behind) := (s.has (put c.1 (c.2 - near) p), s.has (put c.1 (c.2 + near) p))
  if lo < along c.1 p && along c.1 p < hi && before != behind then (if x > c.2 then before else behind) else s.has p

/-- The edit that moves the plane `c` to `x`. -/
def shift (c : Cross) (x : Rat) (t : Surf) : Res (Option Surf) :=
  let plane := fun (x : Rat) => Surf.plane (vec (.ofRat (along 0 (put c.1 1 (0, 0, 0)))) (.ofRat (along 1 (put c.1 1 (0, 0, 0))))
    (.ofRat (along 2 (put c.1 1 (0, 0, 0))))) (.ofRat x)
  pure <| some <| match t.same (plane c.2) with
    | some turned => (plane x).facingOut (!turned)
    | none => t

/-- What comes of an edit. -/
inductive Move where
  | right | refused | wrong
  deriving BEq, Repr

/-- Move the plane `c` of the solid `made` to `x`, and compare with the blocks `s`, which it is of, point by point. -/
def judge (s : Boxes) (c : Cross) (x : Rat) (made : Res Solid) : Move :=
  match do (← made).edited (shift c x) with
  | .error _ => .refused
  | .ok t =>
    -- The cells between all corners, and those that `x` divides.
    let cells := ({ s with cut := s.cut ++ [(put c.1 x (0, 0, 0), put c.1 x (0, 0, 0))] } : Boxes).cells
    let told := cells.map fun (p, w) => (p, if s.after c x p then w else 0)
    if has (rat (told.map (·.2)).sum) (pure t) && told.all fun (p, w) =>
      t.holds (vec (.ofRat p.1) (.ofRat p.2.1) (.ofRat p.2.2)) == (w != 0) then .right else .wrong

/-- A block with `k` pockets, pins, steps and through holes, which may overlap and share planes, and a move of one of the planes. -/
def crossing (k : Nat) : StateM Nat (Boxes × Cross × Rat) := do
  let mut s : Boxes := { add := [((0, 0, 0), (10, 8, 5))] }
  for _ in List.range k do
    let halves := fun (low n : Nat) => do return mkRat (low + (← pick n)) 2
    let (x, y, w, d) := (← halves 1 14, ← halves 1 10, ← halves 1 8, ← halves 1 7)
    let (z, h) := (← halves 1 9, ← halves 1 6)
    let foot := fun (low high : Rat) => ((x, y, low), (x + w, y + d, high))
    match ← pick 5 with
    | 0 => s := { s with cut := s.cut ++ [foot (-1) 9] }
    | 1 | 2 => s := { s with cut := s.cut ++ [foot z 9] }
    | 3 => s := { s with add := s.add ++ [foot 5 (5 + h)] }
    | _ => s := { s with add := s.add ++ [foot z (5 + h)] }
  let (a, b) := (s.add ++ s.cut)[← pick (k + 1)]!
  let i ← pick 3
  let x := along i (if (← pick 2) == 0 then a else b)
  return (s, (i, x), x + mkRat ((1 + (← pick 10)) * (if (← pick 2) == 0 then 1 else -1)) 4)

def moveChecks (seed count : Nat) : List (Boxes × Cross × Rat) :=
  (((List.range count).mapM fun i => crossing (2 + i % 3)).run seed).1

/-- Faces that pass others: pockets, pins and windows that grow into each other, and faces that pass a hidden end of a part. -/
def crossed : List (String × Boxes × Cross × Rat × Move) :=
  let base : Box := ((0, 0, 0), (10, 6, 4))
  let two : Boxes := { add := [base], cut := [((1, 1, 2), (3, 3, 8)), ((5, 2, 1), (7, 4, 8))] }
  let pins : Boxes := { add := [base, ((1, 1, 4), (3, 3, 8)), ((5, 2, 4), (7, 4, 6))] }
  -- A hidden end of a tool, or a side of a block, in the plane of a face of another part.
  let far : Box := ((8, 0, 5), (10, 4, 8))
  let pocket : Boxes := { add := [((0, 0, 0), (6, 4, 4)), far], cut := [((1, 1, -1), (3, 3, 5))] }
  let joined : Boxes := { pocket with add := [((0, 0, 0), (6, 4, 4)), ((5, 0, 3), (6, 4, 8)), ((5, 0, 5), (8, 4, 8))] }
  let windows : Boxes := { add := [((0, 0, 0), (10, 8, 1))], cut := [((2, 2, -1), (4, 6, 2)), ((7, 4, -1), (10, 8, 2))] }
  [("a face passes the hidden end of a pocket", pocket, (2, 4), 6, .right), ("and in one part", joined, (2, 4), 6, .right),
   ("a window grows into another", windows, (0, 4), 8, .right),
   ("a pocket grows into another", two, (0, 3), 6, .right), ("a pocket's wall stops before the other", two, (0, 3), 4, .right),
   ("a pocket's wall stops at the other", two, (0, 3), 5, .right), ("a pocket grows over the other", two, (0, 3), 8, .right),
   ("the other pocket grows back", two, (0, 5), 2, .right), ("a pin grows into another", pins, (0, 3), 6, .right),
   ("a block's end passes the end of a part inside it", { add := [base, ((2, 1, 1), (5, 3, 3))] }, (0, 10), 4, .right)]

/-- Two half pipes, one from `z = 0` to `10` and one from `14` to `24`, with a bore of radius 1 through the wall of the lower one at `z = 5`.
Where `one` holds, a whole pipe from `10` to `14` joins them. The walls of both lie on the same cylinders. -/
def halves (one long : Bool) : Solid :=
  let pipe := cylinder (vec 0 0 0) (vec 0 0 24) 6 \ cylinder (vec 0 0 (-1)) (vec 0 0 25) 4
  let both := block (vec 0 (-8) (-1)) (vec 8 8 10) ∪ block (vec (-8) (-8) 14) (vec 0 8 25)
  (pipe ∩ if one then both ∪ block (vec (-8) (-8) 10) (vec 8 8 14) else both) \
    cylinder (vec (if long then -8 else 0) 0 5) (vec 8 0 5) 1

/-- What becomes of the bore of `halves` where its wall is moved up by `h`, more than its width: refused, right, where the solid has nothing on the
side of the lower half there, has something where the bore was, and the upper half has no hole, or wrong. -/
def bored (one long : Bool) (h : Rat) : Move :=
  match (halves one long).edited fun t => pure (some (if (t.same (.cyl (vec 0 0 5) (vec 1 0 0) 1)).isSome then
      .cyl (vec 0 0 (.ofRat (5 + h))) (vec 1 0 0) 1 else t)) with
  | .error _ => .refused
  | .ok t => if !t.holds (vec 5 0 (.ofRat (5 + h))) && t.holds (vec 5 0 5) && t.holds (vec (-5) 0 19) then .right else .wrong

/-- Two towers side by side with their fronts in one plane and their backs in another, and a tunnel through one of them. -/
def towers : Boxes := { add := [((0, 0, 0), (4, 4, 6)), ((6, 0, 0), (10, 4, 5))], cut := [((1, -1, 1), (2, 5, 2))] }

/-- Holes that go to another part of the solid, on the same surfaces. The last is known to be wrong: the halves are one shell, and nothing asks
where on it the bore goes. -/
def switched : List (String × Move × Move) := [
  ("a bore moves in a half pipe", bored false false 2, .right), ("and a long one", bored false true 2, .right),
  ("a bore moves to the other half pipe", bored false false 14, .refused), ("and a long one", bored false true 14, .refused),
  ("a tunnel moves in its tower", jumped 1, .right), ("a tunnel moves to the other tower", jumped 6, .refused),
  ("a bore moves in one of two joined halves", bored true false 2, .right),
  ("known to be wrong: a bore moves to the other of two joined halves", bored true false 14, .wrong)]
where
  /-- The tunnel of `towers`, moved along by `x`. -/
  jumped (x : Rat) : Move :=
    match towers.solid.edited fun t => do
        let t' ← shift (0, 1) (1 + x) t
        if t' == some t then shift (0, 2) (2 + x) t else return t' with
    | .error _ => .refused
    | .ok t => if has (rat ({ towers with cut := [((1 + x, -1, 1), (2 + x, 5, 2))] }).volume) (.ok t) &&
        t.holds (vec 9 2 (.ofRat (3 / 2))) then .right else .wrong

/-- Run the tests, print each that fails and a line that counts them, and return how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let checks := tableChecks ++ roundChecks
  for (name, ok) in checks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  -- The random shapes go one after the other, as each is measured on several tasks of its own.
  let random := randomChecks 5 24
  let mut made := 0
  for (name, t) in random do
    let right := t ()
    if right == some true then made := made + 1
    if right.isNone then
      failed := failed + 1
      say s!"FAILED {name}: an edit has a wrong volume"
  for (name, s, c, x, want) in crossed do
    for (block, i) in s.orders.zipIdx do
      let got := judge s c x (.ok block)
      if got != want then
        failed := failed + 1
        say s!"FAILED {name}, recipe {i}: {repr got}"
      if judge s c x (described block) == .wrong then
        failed := failed + 1
        say s!"FAILED {name}, recipe {i} described by its faces: wrong"
  for (name, got, want) in switched do
    if got != want then
      failed := failed + 1
      say s!"FAILED {name}: {repr got}"
  let moves := moveChecks 7 40
  let mut got : List Move := []
  for ((s, c, x), i) in moves.zipIdx do
    let block := s.orders[i % 3]!
    let m := judge s c x (.ok block)
    got := m :: got
    if m == .wrong || judge s c x (described block) == .wrong then
      failed := failed + 1
      say s!"FAILED {s.add} less {s.cut}: {c} moved to {x} gives a wrong solid"
  say s!"{switched.length} holes moved, one of them known to be wrong"
  say s!"{crossed.length} faces moved past others, {moves.length} random moves, {got.count .refused} of them refused"
  -- A deletion may be refused, where the faces left do not tell what becomes of a region. Most are not.
  if made * 4 < random.length * 3 then
    failed := failed + 1
    say s!"FAILED only {made} of {random.length} deletions from random shapes are made"
  say s!"{checks.length} checks of edited solids, {random.length} random shapes edited, {made} with a part deleted"
  return failed

end EditedTests
