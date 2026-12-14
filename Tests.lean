/-
leancad's own tests: `tests DIR` runs them all and writes the STEP files made into a directory, for
`.github/step.py` to read. Nothing is held to a tolerance: a volume is the closed form it has to be.
-/
import LeanKernel.Cases
open LeanKernel Solid

/-! ### parts that touch, united both ways -/

def at_ (x y z : Int) : P3 := vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
def b (x y z x' y' z' : Int) : Solid := block (at_ x y z) (at_ x' y' z')
def c (x y z x' y' z' r : Int) : Solid := Solid.cylinder (at_ x y z) (at_ x' y' z') (Surd.ofRat r)

structure Contact where
  name : String
  parts : List Solid
  volume : String
  /-- How many bodies there are if those that touch are merged, and if not. -/
  merged : Nat
  kept : Nat

def contacts : List Contact := [
  ⟨"volume", [b 0 0 0 2 2 2, b 1 1 1 3 3 3], "15", 1, 1⟩,
  ⟨"face", [b 0 0 0 1 1 1, b 1 0 0 2 1 1], "2", 1, 2⟩,
  ⟨"part of a face", [b 0 0 0 2 2 2, b 2 1 1 4 3 3], "16", 1, 2⟩,
  ⟨"edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1], "2", 2, 2⟩,
  ⟨"part of an edge", [b 0 0 0 1 1 2, b 1 1 1 2 2 3], "4", 2, 2⟩,
  ⟨"point", [b 0 0 0 1 1 1, b 1 1 1 2 2 2], "2", 2, 2⟩,
  ⟨"apart", [b 0 0 0 1 1 1, b 3 0 0 4 1 1], "2", 2, 2⟩,
  ⟨"one within the other", [b 0 0 0 3 3 3, b 1 1 1 2 2 2], "27", 1, 1⟩,
  ⟨"the same twice", [b 0 0 0 1 1 1, b 0 0 0 1 1 1], "1", 1, 1⟩,
  ⟨"a ring of four by faces and volume", [b 0 0 0 3 1 1, b 2 0 0 3 3 1, b 0 2 0 2 3 1, b 0 1 0 1 2 1], "8", 1, 3⟩,
  ⟨"itself along an edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 0 0 (-1) 2 2 0], "6", 1, 3⟩,
  ⟨"four of eight cubes", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 1 0 1 2 1 2, b 0 1 1 1 2 2], "4", 4, 4⟩,
  ⟨"three wedges about an edge", [extrude [(0, 0), (2, 0), (2, 1)] 0 1, extrude [(0, 0), (0, 2), (-1, 2)] 0 1,
    extrude [(0, 0), (-2, -1), (-1, -2)] 0 1], "7/2", 3, 3⟩,
  ⟨"a wedge on its edge on a plate", [b (-2) (-1) 0 2 0 1, extrude [(0, 0), (1, 1), (-1, 1)] 0 1], "5", 2, 2⟩,
  ⟨"a plug in its hole", [b (-2) (-2) 0 2 2 1 \ c 0 0 (-1) 0 0 2 1, c 0 0 0 0 0 1 1], "16", 1, 2⟩,
  ⟨"a ball in its socket", [b (-2) (-2) (-2) 2 2 0 \ ball (at_ 0 0 0) 1, ball (at_ 0 0 0) 1], "32 + 2/3·π", 1, 2⟩,
  ⟨"balls at a point", [ball (at_ 0 0 0) 1, ball (at_ 2 0 0) 1], "8/3·π", 2, 2⟩,
  ⟨"a post on a plate", [b (-2) (-2) 0 2 2 1, c 0 0 1 0 0 3 1], "16 + 2·π", 1, 2⟩,
  ⟨"a cylinder lying on a plate", [b (-2) (-2) 0 2 2 1, c 0 (-1) 2 0 1 2 1], "16 + 2·π", 2, 2⟩,
  ⟨"a bore that just touches a side", [b (-2) (-2) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "12 - π", 1, 1⟩,
  ⟨"a bore that cuts a bar in two", [b (-2) (-1) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "8 - π", 2, 2⟩,
  ⟨"a pocket that touches a wall from within", [b (-1) (-3) (-3) 2 3 3 \ c 0 (-1) 0 0 1 0 2], "108 - 2·√3 - 16/3·π", 1, 1⟩,
  ⟨"a groove whose edge just comes to a wall", [b 0 (-2) (-2) 2 2 2 \ extrude [(0, 0), (1, -1), (1, 1)] (-1) 1], "30", 1, 1⟩]

/-- What is wrong of a contact, if anything is. -/
def Contact.wrong (t : Contact) (dir : String) (merge : Bool) : IO (Option String) := do
  let made : Res (String × String) := do
    let bodies ← unite t.parts merge
    return (toString (Val.sum ((← bodies.mapM report).map (·.volume))), ← steps bodies t.name)
  match made with
  | .error why => return some s!"refused: {why}"
  | .ok (volume, text) =>
    IO.FS.writeFile s!"{dir}/{t.name.replace " " "-"}-{if merge then "merged" else "kept"}.step" text
    let solids := (text.splitOn "=MANIFOLD_SOLID_BREP(").length + (text.splitOn "=BREP_WITH_VOIDS(").length - 2
    let want := if merge then t.merged else t.kept
    return if volume != t.volume then some s!"volume {volume}, not {t.volume}"
      else if solids != want then some s!"{solids} bodies, not {want}" else none

/-! ### laws of volume, on pairs drawn by chance: `V(A) + V(B) = V(A ∪ B) + V(A ∩ B)`, `V(A) = V(A \ B) + V(A ∩ B)` -/

/-- A number below `n`, and the next state (xorshift: the same pairs each time). -/
def draw (n : Nat) : StateM UInt64 Nat := modifyGet fun (s : UInt64) =>
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); let s := s ^^^ (s <<< 17)
  ((s >>> 11).toNat % n, s)

/-- A block, a cylinder along an axis or a ball, its numbers small and whole, so that they often just touch. -/
def shape : StateM UInt64 (String × Solid) := do
  let place := return ((← draw 5 : Int) - 2)
  let size := return ((← draw 5 : Int) + 1)
  let (x, y, z) := (← place, ← place, ← place)
  let r := (← draw 3 : Int) + 1
  match ← draw 3 with
  | 0 => let (u, v, w) := (← size, ← size, ← size); return (s!"block {(x, y, z)} + {(u, v, w)}", b x y z (x + u) (y + v) (z + w))
  | 1 =>
    let h ← size
    let (u, v, w) : Int × Int × Int := match ← draw 3 with | 0 => (h, 0, 0) | 1 => (0, h, 0) | _ => (0, 0, h)
    return (s!"cylinder {(x, y, z)} + {(u, v, w)} r {r}", c x y z (x + u) (y + v) (z + w) r)
  | _ => return (s!"ball {(x, y, z)} r {r}", ball (at_ x y z) (Surd.ofRat r))

/-- What the kernel says it does not do yet: no failure, but counted. -/
def known : List String := [
  "a face with a traced edge is not measured",
  "a loop is open"]  -- https://github.com/netrondev/leancad/issues/2

def isZero (x : Iv) : Bool := x.hasZero && x.hi - x.lo < mkRat 1 (10 ^ 15)

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let mut failed := 0
  for t in contacts do
    for merge in [true, false] do
      if let some why ← t.wrong dir merge then
        failed := failed + 1
        IO.println s!"FAILED {t.name}, merge {merge}: {why}"
  IO.println s!"{2 * contacts.length} unions of parts that touch"
  let mut state : UInt64 := 88172645463325252
  let mut held := 0
  let mut refused := 0
  for _ in [0:1000] do
    let (((m, p), (n, q)), next) := (do return (← shape, ← shape) : StateM UInt64 _).run state
    state := next
    let sums : Res Bool := do
      let v := fun (s : Solid) => return (← s.report).volume.enclose
      let both ← v (p ∩ q)
      return isZero ((← v p) + (← v q) - (← v (p ∪ q)) - both) && isZero ((← v (p \ q)) + both - (← v p))
    match sums with
    | .ok true => held := held + 1
    | .ok false => failed := failed + 1; IO.println s!"FAILED volumes do not add up: {m}, {n}"
    | .error why =>
      if known.any fun k => (why.splitOn k).length > 1 then refused := refused + 1
      else failed := failed + 1; IO.println s!"FAILED {m}, {n}: {why}"
  IO.println s!"1000 pairs: volumes add up for {held}, {refused} refused as known"
  IO.println s!"{failed} failed"
  return if failed = 0 then 0 else 1
