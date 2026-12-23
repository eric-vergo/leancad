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

def checks : List (String × Bool) :=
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
