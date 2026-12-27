import LeanKernel.ApproxShape
import LeanKernel.Several

/-!
# Threads, pipes, smooth outlines and gears as features

In this file we define what a part is written with where a feature of it is a thread, a pipe or a smooth outline (for gears see `LeanKernel/Gears.lean`):

    def bolt : Res Loft.Built := feature do Approx.thread 10 (3 / 2) 20
    def tapped : Res Loft.Built := feature do
      return (← plate) \ (← Approx.thread 10 (3 / 2) 12 (side := .inside))

Such a feature is a recipe (`Loft.Built`) and no `Solid`, and it is approximate. Solids and lofts can be joined to it, cut from it
and met with it, and the result is approximate too. The plane that it is made on is the frame of a flat face
(`Solid.faceFrame`) or any other frame.

The faces have the names `Approx.faceNames` after that of the feature: `bolt.crest`. They tell the faces apart in a picture. No
face or edge of such a part can be picked for a round, a chamfer, a shell or a draft, and it cannot be split: that is
refused (`Loft.Built.filletedOn` and the others).

## Main definitions

* `LeanKernel.Approx.made`: a recipe on a plane, after its shape was tried.
* `LeanKernel.Approx.thread`, `LeanKernel.Approx.pipe`, `LeanKernel.Approx.extruded`, `LeanKernel.Approx.revolved`: the shapes.
* The instance of `LeanKernel.Named` for `LeanKernel.Loft.Built`.

## Tags

thread, pipe, spline, feature, name, refusal
-/

namespace LeanKernel

open Solid (P2)

namespace Approx

/-- The frame of the plane `z = 0`. -/
def flat : FaceFrame := ⟨vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1⟩

/-- `a.made plane` is the recipe of `a` on `plane`: the plane of its outline, or the one that a thread begins on, runs along `plane.i`
and `plane.j`. It is refused where no such shape can be made, as where it would cross itself. -/
def made (a : Approx) (plane : FaceFrame) : Res Loft.Built := do
  let f := plane
  if ![f.i.dot f.i, f.j.dot f.j].all (· == 1) || !(f.i.dot f.j).isZero || !(f.i.cross f.j - f.k).isZero then
    refuse .invalid s!"{a.told} on a plane whose directions are not of length 1 and at right angles, right-handed"
  let seat : Loft.Seat := { o := f.o, i := f.i, j := f.j, k := f.k }
  let _ ← a.sheets {}
  return .approx a seat

/-- A thread of the outer diameter `diameter`, which stands on `plane` about its normal, or the body to cut from a nut (`side := .inside`). A
nut's thread should begin and end a little outside of the nut. With a `clearance` on one of the two a bolt turns in the nut.

    Approx.thread 10 (3 / 2) 20
    Approx.thread 10 (3 / 2) 12 (hand := .left) (side := .inside) (clearance := 1 / 10) -/
def thread (diameter pitch length : Surd) (hand : Hand := .right) (side : Side := .outside) (clearance : Surd := 0)
    (depth : Surd := 0) (plane : FaceFrame := flat) : Res Loft.Built := Res.during "Approx.thread" do
  made (.threadOf diameter pitch length hand side clearance depth) plane

/-- A pipe of the outer radius `radius` about a path in the coordinates of `plane`, full where `wall` is 0.

    Approx.pipe (.legs (vec 0 0 0) [.line (vec 0 0 10), .turn (vec 5 0 15), .line (vec 9 0 15)]) 1
    Approx.pipe (.bent [vec 0 0 0, vec 20 0 0, vec 20 20 0] 5) 2 (wall := 1 / 2)
    Approx.pipe (.through [vec 0 0 0, vec 10 0 5, vec 20 10 0]) 2 -/
def pipe (path : Path) (radius : Surd) (wall : Surd := 0) (plane : FaceFrame := flat) : Res Loft.Built :=
  Res.during "Approx.pipe" do made (.pipeOf path radius wall) plane

/-- The smooth closed outline through `points`, which go round it once in order, drawn in `plane` and extruded along its normal from
`lo` to `hi`. -/
def extruded (points : List P2) (lo hi : Surd) (plane : FaceFrame := flat) : Res Loft.Built :=
  Res.during "Approx.extruded" do made (.extrudedOf points lo hi) plane

/-- The smooth closed outline through `points` revolved about the second axis of `plane`, by a full turn or by an angle in degrees. All
of it has to be to the right of that axis. -/
def revolved (points : List P2) (degrees : Rat := 360) (plane : FaceFrame := flat) : Res Loft.Built :=
  Res.during "Approx.revolved" do made (.revolvedOf points degrees) plane

end Approx

namespace Loft.Built

/-- `b.nameAll f` is the recipe with the names of the feature `f` for every solid and every shape in floating point that has none. -/
def nameAll (f : String) : Built → Built
  | .solid s => .solid (s.called f)
  | .loft t seat => .loft t seat
  | .approx t seat name => .approx t seat (if name.isEmpty then f else name)
  | .union a b => .union (a.nameAll f) (b.nameAll f)
  | .inter a b => .inter (a.nameAll f) (b.nameAll f)
  | .diff a b => .diff (a.nameAll f) (b.nameAll f)
  | .refused why => .refused why

instance : Named Built where
  called f b := match b.no with
    | some why => .error why
    | none => .ok (b.nameAll f)

/-- `change` made to a recipe that is a solid alone. Of any other it is refused under the name `operation`. -/
def ifSolid {α : Type} (b : Built) (operation told : String) (change : Solid → Res α) : Res α :=
  match b with
  | .solid s => change s
  | .refused why => .error why
  | _ => Res.asked operation told do refuse .unsupported s!"{b.kindTold}: it has no exact faces or edges to work on. {b.notChanged}"

/-- A round of edges, which only an exact solid can have. -/
def filletedOn (b : Built) (edges : List EdgePick) (r : Surd) : Res Built :=
  b.ifSolid "filletedOn" s!"a round of radius {r}" fun s => return .solid (← s.filletedOn edges r)

/-- A round of edges that grows from the tip of a cone, which only an exact solid can have. -/
def easedOn (b : Built) (edges : List EdgePick) (r : Surd) : Res Built :=
  b.ifSolid "easedOn" s!"a round that grows from the tip of a cone to the radius {r}" fun s => return .solid (← s.easedOn edges r)

/-- A chamfer of edges, which only an exact solid can have. -/
def chamferedOn (b : Built) (edges : List EdgePick) (bevel : Solid.Bevel) (first : List FacePick := []) : Res Built :=
  b.ifSolid "chamferedOn" (bevel.told "a chamfer") fun s => return .solid (← s.chamferedOn edges bevel first)

/-- A shell, which only an exact solid can have. -/
def shelledOn (b : Built) (faces : List FacePick) (t : Surd) : Res Built :=
  b.ifSolid "shelledOn" s!"a shell of thickness {t}" fun s => return .solid (← s.shelledOn faces t)

/-- A draft, which only an exact solid can have. -/
def draftedOn (b : Built) (faces : List FacePick) (pull : P3) (level : Surd) (a : Angle) : Res Built :=
  b.ifSolid "draftedOn" "a draft" fun s => return .solid (← s.draftedOn faces pull level a)

/-- The frame of a flat face, which only an exact solid can give. -/
def faceFrame (b : Built) (pick : FacePick) : Res FaceFrame :=
  b.ifSolid "faceFrame" "a frame on a face" (·.faceFrame pick)

/-- A split, which only an exact solid can have. -/
def split (b : Built) (tool : Cutter) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.ifSolid "split" "a split" (·.split tool name)

end Loft.Built

end LeanKernel
