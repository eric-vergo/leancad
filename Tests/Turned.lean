import LeanKernel.Ops
import LeanKernel.Round
import LeanKernel.Slide

/-!
# Tests of faces that are picked where two parts share a plane

A boundary lists a plane that several parts share once, turned as the first of them has it. In this file we test that an
operation told by `Solid.facing` which face it is about finds that face in whatever order the parts stand, also where
another part lies on the same plane from the other side.

## Tags

face, plane, orientation, chamfer, shell, test
-/

open LeanKernel Solid

namespace TurnedTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
def z : P3 := vec 0 0 1

/-- A block of 4 by 2 by 3, whose top is in the plane `z = 3`. -/
def low : Solid := block (vec 0 0 0) (vec 4 2 3)
/-- A cube beside it that stands on that plane. -/
def apart : Solid := block (vec 10 0 3) (vec 11 1 4)
/-- A cube that stands on the block. -/
def boss : Solid := block (vec 1 0 3) (vec 2 1 4)
def top : Surf → Bool := facing z 3

/-- Whether `ok` holds for what `change` makes of the block and `other`, whichever stands first. -/
def either (other : Solid) (change : Solid → Res Solid) (ok : Res Solid → Bool) : Bool :=
  ok (change (low ∪ other)) && ok (change (other ∪ low))

/-- Whether the volume of `s` is `v`. -/
def has (v : Val) (s : Res Solid) : Bool :=
  match s.bind (·.report) with
  | .ok r => (r.volume - v).isZero
  | .error _ => false

/-- Whether every face of `s` is on the surface of a face of `t`. -/
def within (s t : Res Solid) : Bool :=
  match s.bind Brep.make, t.bind Brep.make with
  | .ok a, .ok b => !a.shown.isEmpty && a.shown.all (·.among b.shown)
  | _, _ => false

def refused (s : Res Solid) : Bool := match s with | .ok _ => false | .error w => w.kind == .invalid

/-- The top of the block raised by one half. -/
def raised (t : Surf) : Res (Option Surf) := pure (some (if top t then .plane z (q 7 2) else t))

/-- A plate of 9 by 9 by 3 with a square hole through it, 3 wide. -/
def pierced : Solid := block (vec 0 0 0) (vec 9 9 3) \ block (vec 3 3 (-3)) (vec 6 6 6)
/-- The hole's wall at `x = 3`: the way it faces, into the hole, and the other way. -/
def wall : Surf → Bool := facing (vec 1 0 0) 3
def wallBack : Surf → Bool := facing (vec (-1) 0 0) (-3)

/-- Whether the operation is refused, and says that a face would be picked the other way round. -/
def saysTurned (s : Res Solid) : Bool := match s.bind Brep.make with
  | .ok _ => false
  | .error w => w.kind == .invalid && (w.why.splitOn "the other way round").length == 2 &&
    w.surfs.any fun t => (t.same (.plane (vec 1 0 0) 3)).isSome

/-- Every operation that is told of a face, with the volume it leaves of `pierced` where that is the hole's wall at
`x = 3`. -/
def asked : List (String × ((Surf → Bool) → Res Solid) × Val) := [
  ("a shell", (pierced.shell (q 1 2) ·), .ofSurd (216 - 2 * (8 * 8 - 4 * (q 7 2)))),
  ("a shell with its corners kept, outward", (pierced.sharply 1 ·), .ofSurd (5 * (121 - 2 * 1))),
  ("a shell from the boundary", (pierced.hollowed (q 1 2) ·), .ofSurd 115 + Val.pi * .ofSurd (q 1 4)),
  ("a draft", (pierced.drafted · z 0 (q 4 5) (q 3 5)), .ofSurd (216 - 3 * (q 27 8))),
  ("a name", fun f => pure (pierced.taggedOn f "wall"), .ofSurd 216),
  ("a chamfer", (pierced.bevelled (· == vec 3 (q 9 2) 3) · (.two 1 (q 1 2))), .ofSurd (216 - q 3 4))]

/-- A block of 10 by 10 by 6 with a pocket 3 deep cut flush with its top, so that the cutting tool's own top lies in
the plane of the block's top, turned the other way. -/
def pocket : Solid := block (vec 0 0 0) (vec 10 10 6) \ block (vec 2 2 3) (vec 8 8 6)

/-- The mouth of `pocket`, by the way the face round it looks and by the other way. -/
def mouth : Surf → Bool := facing z 6
def mouthBack : Surf → Bool := facing (-z) (-6)

/-- Whether the operation is refused because a face would be picked the other way round. -/
def refusedTurned (s : Res Solid) : Bool := match s.bind Brep.make with
  | .ok _ => false
  | .error w => (w.why.splitOn "the other way round").length == 2

def flush : List (String × Bool) := [
  ("a shell open at the mouth of a flush pocket", has (.ofSurd (600 - 108 - 64)) (pocket.shell 1 mouth)),
  ("and offset outward with sharp edges, open there, puts no lid on the pocket",
    has (.ofSurd (1008 - 32)) (pocket.sharply 1 mouth)),
  ("a shell of it told of the mouth the other way round is refused", refusedTurned (pocket.shell 1 mouthBack)),
  ("and so is an offset of it", refusedTurned (pocket.sharply 1 mouthBack))]

def checks : List (String × Bool) :=
  flush ++ asked.flatMap (fun (name, f, v) => [
    (s!"{name} told of a hole's wall by the way it faces", has v (f wall)),
    (s!"{name} told of it the other way round is refused, with that reason", saysTurned (f wallBack))]) ++
  [("a wall round a solid told of a hole's wall the wrong way is refused, with that reason", saysTurned (pierced.wrapped (q 1 2) wallBack)),
   ("a name is put on the hole's wall and on no other face", match Brep.make (pierced.taggedOn wall "wall") with
      | .ok b => (b.faceTags (pierced.taggedOn wall "wall")).all fun f =>
          (f.tags == ["wall"]) == (b.surfs[f.surf]?).any fun t => (t.same (.plane (vec 1 0 0) 3)).isSome
      | .error _ => false),
   ("a draft and a name of no face are refused", refused (pierced.drafted (facing z 8) z 0 (q 4 5) (q 3 5)) &&
      refused (do let s := pierced.taggedOn (facing z 8) "none"; discard <| Brep.make s; return s)),
   ("a shell with no face open is made", has (.ofSurd (216 - 2 * (64 - 16))) (pierced.shell (q 1 2) fun _ => false)),
   ("a side is drafted and its name found beside a part on the other side of its plane",
      either apart (·.drafted (facing (vec 1 0 0) 4) z 0 (q 4 5) (q 3 5)) (has (.ofSurd (25 - 2 * (q 27 8)))) &&
      either apart (fun s => pure (s.taggedOn top "top")) (has (.ofSurd 25)))] ++
  let edge := fun (p : P3) => p == vec 2 0 3
  let uneven : Bevel := .two 1 (q 1 2)
  let edits : List (String × (Solid → Res Solid)) := [
    ("a chamfer of two distances", (·.bevelled edge top uneven)),
    ("a chamfer that grows along its edge", (·.bevelledTo edge top fun _ => uneven)),
    ("a blend of two distances", (·.blended edge top uneven (q 1 2)))]
  edits.map (fun (name, f) =>
    (s!"{name} is measured from the face named, beside a part on the other side of its plane", either apart f (within (f low)))) ++
  [("the chamfer goes 1 along the top and 1/2 down the front",
      either apart (·.bevelled edge top uneven) fun s => match s.bind Brep.make with
        | .ok b => (Surf.plane (vec 0 (-1) 2) 5).among b.shown
        | .error _ => false),
   ("the wall of a hole is turned out of the solid, into the hole",
      match (block (vec 0 0 0) (vec 9 9 3) \ block (vec 3 3 (-1)) (vec 6 6 4)).bevelled (· == vec 3 (q 9 2) 3)
          (facing (vec 1 0 0) 3) uneven |>.bind Brep.make with
        | .ok b => (Surf.plane (vec 2 0 1) 8).among b.shown
        | .error _ => false),
   ("the top of a block is raised round a cube that stands on it", either boss (·.edited raised) (has (Val.ofSurd (q 57 2)))),
   ("a face is not raised with one on the other side of its plane", either apart (·.edited raised) refused),
   ("both are, where both are asked for",
      either apart (·.edited fun t => pure (some (if ((Surf.plane z 3).same t).isSome then
        .plane (if top t then z else -z) (if top t then q 7 2 else q (-7) 2) else t))) (has (Val.ofSurd (q 57 2)))),
   ("a block is hollowed open at its top, and the cube beside it closed",
      either apart (·.hollowed (q 1 4) top) (has (Val.ofSurd (q 167 16)))),
   ("and walled round so", either apart (·.wrapped (q 1 4) top) (has (Val.ofSurd (q 25 2) + Val.pi * Val.ofSurd (q 19 32))))]

/-- Run the tests, print each that fails and a line that counts them, and return how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, ok) in checks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{checks.length} checks of faces picked where parts share a plane"
  return failed

end TurnedTests
