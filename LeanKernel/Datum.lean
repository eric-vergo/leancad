import LeanKernel.Moving
import LeanKernel.Planes

/-!
# Planes as features

In this file we make planes that belong to no face, as steps of a part: outlines are drawn in them, and parts are mirrored at them and
split by them. A plane is a `FaceFrame`, as `Solid.faceFrame` gives it for a flat face.

    def lid : Res FaceFrame := feature do (← (← base).faceFrame (.face "base.top")).beside 5
    def slope : Res FaceFrame := feature do FaceFrame.leaning .xy (← (← base).edgeAxis (.edge "base.top" "base.left")) 30
    def middle : Res FaceFrame := feature do
      (← (← base).faceFrame (.face "base.left")).midway (← (← base).faceFrame (.face "base.right"))
    def cut : Res FaceFrame := feature do FaceFrame.through (vec 0 0 0) (vec 4 0 0) (vec 0 3 1)

Each is found from the part when it is asked for, so it moves with the faces and edges that it is found from. A frame has no mark that
says how exact its numbers are, and neither has a plane made of one.

## Main definitions

* `LeanKernel.FaceFrame.beside`: the plane at a distance from another.
* `LeanKernel.FaceFrame.leaning`: the plane through a line, at an angle to another.
* `LeanKernel.FaceFrame.midway`: the plane midway between two that are parallel.
* `LeanKernel.FaceFrame.through`: the plane through three points.

## Tags

plane, datum, frame, offset, angle, feature
-/

namespace LeanKernel

/-- A plane has no faces to name. -/
instance : Named FaceFrame := ⟨fun _ => .ok⟩

namespace FaceFrame

/-- `f.beside d` is the plane at the distance `d` from the plane `f`, on the side that its normal points to, or on the other where `d` is
below 0. -/
def beside (f : FaceFrame) (d : Surd) : Res FaceFrame := Res.asked "beside" "a plane at a distance" do
  f.check
  return f.offset d

/-- `f.leaning a angle` is the plane through the line `a` at `angle`, in degrees, to the plane `f`, to which the line has to be parallel.
The normal of `f` is turned with it, right-handed about the direction of `a`. So the angle 0 gives the plane beside `f` on which the
line lies. An angle whose cosine and sine square roots do not give is rounded (`Angle.ofDegrees`). -/
def leaning (f : FaceFrame) (a : Axis) (angle : Rat) : Res FaceFrame := Res.asked "leaning" "a plane at an angle" do
  f.check
  let c ← a.turn angle
  if !(a.dir.dot f.k).isZero then
    refuse .invalid "the line is not parallel to the plane that the angle is measured from: pick an edge of the face, or one along it"
      [.point a.dir, .point f.k]
  let turned := fun (v : P3) => c.i.smul v.x + c.j.smul v.y + c.k.smul v.z
  -- The origin goes straight across to the plane through the line, and is turned with it.
  let o := f.o + f.k.smul ((a.point - f.o).dot f.k)
  return ⟨a.point + turned (o - a.point), turned f.i, turned f.j, turned f.k⟩

/-- `f.midway g` is the plane midway between the plane `f` and the plane `g`, which has to be parallel to it. It faces the way of `f`. -/
def midway (f g : FaceFrame) : Res FaceFrame := Res.asked "midway" "a plane midway between two" do
  f.check
  g.check
  let cross := f.k.cross g.k
  if !cross.isZero then
    refuse .invalid "the two planes are not parallel, so none lies midway between them" [.point f.k, .point g.k]
  return f.offset ((g.o - f.o).dot f.k / 2)

/-- `FaceFrame.through a b c` is the plane through the points `a`, `b` and `c`. Its origin is `a`, its first direction points to `b`, and `c`
is on the side of its second. So the three run against the clock as seen from the side that its normal points to. -/
def through (a b c : P3) : Res FaceFrame := Res.asked "through" "a plane through three points" do
  let (u, n) := (b - a, (b - a).cross (c - a))
  if n.isZero then
    refuse .invalid "the three points lie on one line, so many planes go through them" [.point a, .point b, .point c]
  let i := u.smul (← rootOf "the distance of two points of a plane" (u.dot u)).inv
  let k := n.smul (← rootOf "the normal of a plane" (n.dot n)).inv
  return ⟨a, i, k.cross i, k⟩

end FaceFrame
end LeanKernel
