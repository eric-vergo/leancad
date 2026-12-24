import LeanKernel.Select

/-!
# Planes that outlines are drawn in

In this file we place what is drawn in a plane. A plane has an origin and two unit directions at right angles in it, `i`
and `j`, and its normal `k = i × j`: it is the frame that `Solid.faceFrame` gives for a flat face. The point `(x, y)` of a
drawing is at `o + x i + y j`, and a drawing is extruded along `k`.

    FaceFrame.xy                                 -- x to the right, y up, the normal along z
    FaceFrame.xz                                 -- x to the right, z up, the normal against y
    FaceFrame.yz                                 -- y to the right, z up, the normal along x
    FaceFrame.xy.offset 5                        -- the plane z = 5
    (← base).faceFrame (.face "base.top")        -- the plane of a face

A drawing that divides or bounds a solid is a `Profile`, a chain of segments, arcs and conics, open or closed.

## Main definitions

* `LeanKernel.FaceFrame.xy`, `LeanKernel.FaceFrame.xz`, `LeanKernel.FaceFrame.yz`: the planes of two coordinate axes.
* `LeanKernel.FaceFrame.offset`: a plane beside another.
* `LeanKernel.FaceFrame.axis`: the frame of a line in a plane, for a revolution about it.
* `LeanKernel.Solid.onFrame`: a solid made in coordinates, placed by a frame.
* `LeanKernel.Profile`: an open or closed chain of legs, with the names of its legs.

## Tags

plane, frame, origin, normal, axis, outline, profile
-/

namespace LeanKernel

open Solid (P2 Leg)

namespace FaceFrame

/-- The plane `z = 0`, with x to the right and y up. Its normal is along z. -/
def xy : FaceFrame := ⟨vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1⟩

/-- The plane `y = 0`, with x to the right and z up. Its normal is against y. -/
def xz : FaceFrame := ⟨vec 0 0 0, vec 1 0 0, vec 0 0 1, vec 0 (-1) 0⟩

/-- The plane `x = 0`, with y to the right and z up. Its normal is along x. -/
def yz : FaceFrame := ⟨vec 0 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

/-- `f.offset d` is the plane at the distance `d` from the plane `f`, on the side that its normal points to, or on the
other where `d` is below zero. The point that was at the origin is moved straight across. -/
def offset (f : FaceFrame) (d : Surd) : FaceFrame := { f with o := f.o + f.k.smul d }

/-- `f.point p` is the point `p` of a drawing in the plane `f`, in space. -/
def point (f : FaceFrame) (p : P2) : P3 := f.o + f.i.smul p.1 + f.j.smul p.2

/-- `f.along u` is the direction `u` of a drawing in the plane `f`, in space. -/
def along (f : FaceFrame) (u : P2) : P3 := f.i.smul u.1 + f.j.smul u.2

/-- `f.axis p u` is the frame for a revolution about the line through the point `p` of the plane `f` along the unit vector
`u` of it: its `k` is along the line, its `i` in the plane, to the right of the line as `f` is seen from the side that its
normal points to, and its `j` is `k × i`, against the normal of `f`. So a point of the drawing at the distance `ρ` to the
right of the line and `z` along it is at `o + ρ i + z k`. -/
def axis (f : FaceFrame) (p u : P2) : FaceFrame := ⟨f.point p, f.along (u.2, -u.1), -f.k, f.along u⟩

/-- `f.check` refuses a frame whose directions are not of length one, or not at right angles, or left-handed. -/
def check (f : FaceFrame) : Res Unit := do
  let one := fun (v : P3) => (v.dot v - 1).isZero
  let square := fun (v w : P3) => (v.dot w).isZero
  let turn := f.i.cross f.j - f.k
  unless one f.i && one f.j && one f.k && square f.i f.j && square f.j f.k && square f.k f.i &&
      (turn.dot turn).isZero do
    refuse .invalid s!"a plane whose directions {f.i}, {f.j} and normal {f.k} are not a right-handed frame of unit vectors"
      [.point f.i, .point f.j, .point f.k]

end FaceFrame

/-- `s.onFrame f` is the solid `s` with `(x, y, z)` moved to `o + x i + y j + z k`, for the frame `f` of `o`, `i`, `j` and
`k`. -/
def Solid.onFrame (s : Solid) (f : FaceFrame) : Res Solid := do
  f.check
  s.placed f.o f.i f.j f.k

/-- A chain of legs in a plane: an outline where it is `closed`, so that its last leg ends at `start`, and else a line from
`start` to the end of the last leg, which can divide a solid. `names` has a name for each leg, in order. -/
structure Profile where
  /-- The point the first leg starts from. -/
  start : P2
  /-- The legs, each from the end of the one before. -/
  legs : List Leg
  /-- Whether the last leg ends at `start`. -/
  closed : Bool
  /-- The name of each leg, in order. -/
  names : List String := []
deriving Inhabited

end LeanKernel
