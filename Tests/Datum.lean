import LeanKernel.Cutting
import LeanKernel.Datum
import Tests.Moving

/-!
# Tests of planes as features

In this file we make planes from faces, edges, other planes and points, and compare them with those worked out by hand. Parts are
mirrored at them and split by them, and a size of the part they are found on is changed.

## Tags

plane, datum, frame, test
-/

open LeanKernel Solid

namespace DatumTests

open MovingTests (q told bodies refusedBy)

/-- A block `w` long. -/
def base (w : Surd) : Res Solid := feature (name := "base") do return block (vec 0 0 0) (vec w 4 2)

def lid (w : Surd) : Res FaceFrame := feature (name := "lid") do (← (← base w).faceFrame (.face "base.top")).beside 5
def middle (w : Surd) : Res FaceFrame := feature (name := "middle") do
  (← (← base w).faceFrame (.face "base.left")).midway (← (← base w).faceFrame (.face "base.right"))
def ramp (w : Surd) (a : Rat) : Res FaceFrame := feature (name := "ramp") do
  (← (← base w).faceFrame (.face "base.top")).leaning (← (← base w).edgeAxis (.edge "base.top" "base.right")) a
def cut : Res FaceFrame := feature do FaceFrame.through (vec 1 1 1) (vec 4 1 5) (vec 1 3 1)

/-- Whether the plane of `f` goes through the point `p` and has the normal `n`, or the opposite one. -/
def isPlane (f : Res FaceFrame) (p n : P3) : Bool := match f with
  | .ok f => (f.k.cross n).isZero && ((f.o - p).dot f.k).isZero && (f.check matches .ok _)
  | .error _ => false

def checks : List (String × (Unit → Bool)) := [
  ("a plane above a face, and with another size of the part", fun _ =>
    isPlane (lid 6) (vec 0 0 7) (vec 0 0 1) && isPlane (lid 9) (vec 0 0 7) (vec 0 0 1) && isPlane (FaceFrame.xz.beside (-3)) (vec 0 3 0) (vec 0 1 0)),
  ("a plane midway between two faces moves with them", fun _ =>
    isPlane (middle 6) (vec 3 0 0) (vec 1 0 0) && isPlane (middle 9) (vec (q 9 2) 0 0) (vec 1 0 0) &&
      isPlane (FaceFrame.xy.midway (FaceFrame.xy.offset 5).over) (vec 0 0 (q 5 2)) (vec 0 0 1)),
  -- The edge of the top and the right side runs along y at x = 6, z = 2.
  ("a plane through an edge at an angle to a face", fun _ =>
    isPlane (ramp 6 90) (vec 6 0 2) (vec 1 0 0) && isPlane (ramp 6 0) (vec 6 0 2) (vec 0 0 1) &&
      (isPlane (ramp 6 45) (vec 6 0 2) (vec 1 0 1) || isPlane (ramp 6 45) (vec 6 0 2) (vec 1 0 (-1))) &&
      isPlane (ramp 9 90) (vec 9 0 2) (vec 1 0 0)),
  ("a line beside the plane takes the plane to it", fun _ =>
    isPlane (FaceFrame.xy.leaning ⟨vec 0 0 3, vec 2 0 0⟩ 0) (vec 0 0 3) (vec 0 0 1) &&
      isPlane (FaceFrame.xy.leaning ⟨vec 0 0 3, vec 2 0 0⟩ 90) (vec 0 0 0) (vec 0 1 0)),
  ("a plane through three points", fun _ =>
    isPlane cut (vec 1 1 1) (vec (-4) 0 3) && (cut.toOption.any fun f => f.o == vec 1 1 1 && f.i == vec (q 3 5) 0 (q 4 5)) &&
      isPlane cut (vec 4 1 5) (vec (-4) 0 3) && isPlane cut (vec 1 3 1) (vec (-4) 0 3)),
  ("a part mirrored and split at such planes", fun _ =>
    (match told (do (← base 6).mirrored (← lid 6) (name := "twin")) with
      | .ok (v, _, b) => v == "96" && b == s!"{((0 : Rat), (0 : Rat), (0 : Rat))} {((6 : Rat), (4 : Rat), (14 : Rat))}"
      | .error _ => false) &&
    (bodies (do let f ← middle 6; (← base 6).split (Cutter.plane f.o f.k) "half")).map (·.map fun x => x.2.1) == some ["24", "24"]),
  ("what is no plane is refused", fun _ =>
    refusedBy (feature (name := "x") do FaceFrame.xy.midway .xz) "x" "not parallel" &&
      refusedBy (feature (name := "x") do FaceFrame.through (vec 0 0 0) (vec 1 1 1) (vec 3 3 3)) "x" "lie on one line" &&
      refusedBy (feature (name := "x") do FaceFrame.xy.leaning .z 30) "x" "not parallel to the plane" &&
      refusedBy (feature (name := "x") do FaceFrame.xy.leaning ⟨vec 0 0 0, vec 0 0 0⟩ 30) "x" "no direction")]

def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (n, ok) in checks do
    unless ok () do
      failed := failed + 1
      say s!"FAILED {n}"
  say s!"{checks.length} checks of planes as features"
  return failed

end DatumTests
