import LeanKernel.Bounds
import LeanKernel.TightPoly

/-!
# Solids of revolution as plane regions

In this file we find the axis of a recipe whose surfaces are all of revolution about one line. The volume of such a solid is that of
a plane region times a number: with `l` the square of the distance from the axis, in some unit, and `h` the place along it, equal
parts of the plane of `l` and `h` belong to equal volumes. The surfaces' polynomials are polynomials in `l` and `h` too, of a
lower degree, and no surface turns away from both axes of that plane as a torus does in space. So the same cells give much
closer bounds there.

A point of the plane stands for the point `c + √l e + h a` in space, for the axis through `c` along `a` and a vector `e` perpendicular
to it. The polynomials are computed there with numbers `u + v √l`. In what comes out, the multiples of `√l` are zero, since the point on
the other side of the axis has the same values.

## Main definitions

* `LeanKernel.Tight.Axle`: the axis and the part of the plane that is looked at.
* `LeanKernel.Tight.axleOf`: these, for a recipe in a box.

## Tags

solid of revolution, cylindrical coordinates, volume
-/

namespace LeanKernel
namespace Tight

/-- Whether a surface is one of revolution about the line through `c` along `a`. -/
def _root_.LeanKernel.Surf.about (c a : P3) : Surf → Bool
  | .plane n _ => (n.cross a).isZero
  | .sphere c' _ => on c'
  | .cyl c' a' _ | .cone c' a' _ | .torus c' a' _ _ | .quad c' a' _ _ _ | .spun c' a' _ | .lathe c' a' _ _ _ _ => on c' && (a'.cross a).isZero
  | _ => false
where
  /-- Whether the line goes through the point. -/
  on (p : P3) : Bool := ((p - c).cross a).isZero

/-- The only line that some surfaces can all be of revolution about, or one of them. -/
def lineOf (l : List Surf) : Option (P3 × P3) :=
  (l.findSome? Surf.axis?).orElse fun _ => (l.findSome? fun | .sphere c _ => some c | _ => none).map fun c =>
    let other := l.findSome? fun
      | .sphere c' _ => let d := c' - c; if d.isZero then none else some d
      | _ => none
    (c, (other.orElse fun _ => l.findSome? fun | .plane n _ => some n | _ => none).getD ⟨0, 0, 1⟩)

/-- Numbers `u + v √l` over polynomials, for a polynomial `l`. -/
structure Rooted where
  u : Cube Iv
  v : Cube Iv
deriving Inhabited

/-- The arithmetic of these. -/
@[reducible] def rooted (l : Cube Iv) : Arith Rooted where
  add x y := ⟨x.u + y.u, x.v + y.v⟩
  sub x y := ⟨x.u - y.u, x.v - y.v⟩
  mul x y := ⟨x.u * y.u + l * (x.v * y.v), x.u * y.v + x.v * y.u⟩
  of x := ⟨Arith.of x, .build 0 fun _ _ _ => Cube.zero⟩

/-- An axis, and the part of the plane of `l` and `h` that holds what is looked at. -/
structure Axle where
  c : P3
  a : P3
  /-- A vector perpendicular to `a`. -/
  e : P3
  /-- The part of the plane, from 0 along `l`, and from -1 to 1 along an axis that nothing depends on. -/
  room : Box
  /-- The volume that belongs to an area of one. -/
  unit : Iv
deriving Inhabited

/-- A vector perpendicular to `a`. -/
def beside (a : P3) : P3 := if a.x.isZero && a.y.isZero then ⟨1, 0, 0⟩ else ⟨-a.y, a.x, 0⟩

/-- The axis of a recipe over the surfaces `l`, and the part of the plane that the points of the box `b` are in. -/
def axleOf (l : List Surf) (b : Box) : Option Axle :=
  (lineOf l).bind fun (c, a) =>
    if a.isZero || !l.all (Surf.about c a) then none
    else
      let e := beside a
      let q := a.dot a
      let m := e.dot e
      let of : Surd → Iv := Arith.of
      let w : V3 Iv := b.ivs - V3.of c
      let h := of (1 / q) * (V3.of a).dot w
      let x := (V3.of a).cross w
      let r := of (1 / (q * m)) * x.dot x
      let room : Box := ⟨(0, h.lo, -1), (r.hi, h.hi, 1)⟩
      (Iv.sqrt? (of q)).bind fun s => if room.solid then some ⟨c, a, e, room, Iv.pi * of m * s⟩ else none

/-- The point `c + √l e + h a`, over the part of the plane. -/
def Axle.point (x : Axle) : V3 Rooted :=
  let t := across x.room
  letI := rooted t.x
  let zero : Cube Iv := .build 0 fun _ _ _ => Cube.zero
  V3.of x.c + V3.smul (⟨zero, Arith.of 1⟩ : Rooted) (V3.of x.e) + V3.smul (⟨t.y, zero⟩ : Rooted) (V3.of x.a)

/-- The polynomials of a surface over the part of the plane. -/
def Axle.sheet (x : Axle) (s : Surf) : Sheet :=
  letI := rooted (across x.room).x
  let (k, l) := Surf.parts s x.point
  ⟨k, l.map (.ofCube ·.u)⟩

end Tight
end LeanKernel
