import LeanKernel.GearSpec

/-!
# The volume of a gear

In this file we enclose the volume of an external gear with straight, helical or herringbone teeth. Teeth at an angle are the section across the
axis, turned as it goes up, so the volume is the area of that section times the width.

The section is `2 z` times that of half a tooth with half a space, which the rays from the axis cut into four:

* under the tip a sector of the tip circle;
* under the flank, from the pressure angle `α₀` to `α₁`, `r_b² (tan³ α₁ - tan³ α₀) / 6`, since the ray to an involute sweeps `r_b² t² / 2` for each
  unit of `t = tan α`;
* under the curve that the round corner of the rack cuts, an integral in closed form (`Rack.swept`);
* over the flat end of the rack a sector of the root circle.

The angles of the four sum to `π / z`. How far the enclosed sum is from this tells how well the two curves of a side meet, and is allowed for.

That these steps are right is not proved as a theorem.

## Main definitions

* `LeanKernel.Gear.Spec.volume`: the volume of a gear.
* `LeanKernel.Gear.Spec.teethVolume`: that of its teeth beyond a cylinder.
* `LeanKernel.Gear.Spec.drum`: a gear with no spaces, or with no teeth.

## Tags

gear, involute, trochoid, area, volume, enclosure
-/

namespace LeanKernel.Gear
open Iv (quot ofRat)

/-- The area that the ray from the axis sweeps along the curve that the round corner of the rack cuts, from its point `b` to the root circle, and the angle
from the middle of the space to the point `b`, for a module of 1 across the axis.

The centre of the corner is at `(u, h)` from the axis in the rack's frame, with `h` fixed, and the point is `ρ` farther along the normal `(cos b, - sin b)`, which goes
through the pitch point. So `u = -y₀ cot b`, where `y₀` is the height of the centre over the pitch line, and the gear turns by `du / r`. The area is then
the sum of three integrals, with the factors 1, `ρ` and `ρ²`. -/
def Rack.swept (r : Rack) (b : Rat) (n : Nat := Iv.bits) : Iv × Iv :=
  let mul := fun (x y : Iv) => Iv.mul x y n
  let (s, c) := (ofRat b).sinCos n
  let (cx, y₀) := r.corner
  let h := r.pitch + y₀
  let u := mul (ofRat (-y₀)) (quot c s n)
  let sum := mul (mul u u) u * ofRat (1 / 3) + mul (ofRat (h * y₀)) u
  -- The integral of `1 / sin³` from `b` to a quarter turn.
  let cube := (quot c (s * s) n + (quot (ofRat 1) s n).acosh n) * ofRat (1 / 2)
  let quarter := Iv.piTo n * ofRat (1 / 2)
  let area := quot (-sum) (ofRat r.pitch) n + mul (ofRat r.round) (mul u s + mul (ofRat h) c - mul (ofRat (2 * y₀ * y₀ / r.pitch)) cube) -
    mul (ofRat (r.round * r.round)) (quarter - ofRat b + quot u (ofRat r.pitch) n)
  let turned := quot (ofRat cx - u) (ofRat r.pitch) n
  (area * ofRat (1 / 2), turned + (quot (u + mul (ofRat r.round) c) (ofRat h - mul (ofRat r.round) s) n).arctan n)

namespace Spec
variable (g : Spec)

/-- The area of the section of an external gear across its axis, without its bore. The rack's numbers are rounded to about eighteen places, for which
the bounds are set apart by `2 ^ -50` of the square of the tip's radius. -/
def area (n : Nat := Iv.bits) : Option Iv := do
  let .external := g.kind | none
  let s ← g.round n
  let mul := fun (x y : Iv) => Iv.mul x y n
  let x := s.across
  let r := x.rack g.teeth g.play g.shift
  let (y, b) := r.foot
  let square := mul s.tip s.tip
  -- The tangents of the pressure angle where the flank begins and ends.
  let low := x.tan + quot (ofRat y) (mul (ofRat r.pitch) (mul x.sin x.cos)) n
  let high := (quot square (mul s.base s.base) n - ofRat 1).sqrtOfSquare n
  -- Half the angle of the tooth where that tangent is `t`.
  let at_ := fun (t : Iv) => s.half + involuteAngle x.tan n - involuteAngle t n
  let (root, turned) := r.swept b n
  let flank := mul (mul s.base s.base) (mul high (mul high high) - mul low (mul low low)) * ofRat (1 / 6)
  let flat := mul (mul s.root s.root) (ofRat (r.corner.1 / r.pitch)) * ofRat (1 / 2)
  let half := mul square (at_ high) * ofRat (1 / 2) + flank + mul (mul s.module s.module) root + flat
  let gap := at_ low + turned - quot (Iv.piTo n) (ofRat g.teeth) n
  let off := (max gap.hi (-gap.lo) + mkRat 1 (2 ^ 50)) * square.hi
  return ofRat (2 * g.teeth) * half + ⟨-(g.teeth * off), g.teeth * off⟩

/-- The volume of an external gear, and nothing for other types. -/
def volume (n : Nat := Iv.bits) : Option Iv := do
  let area ← g.area n
  let bore := Iv.mul (Iv.piTo n) (Iv.ofSurd (g.bore * g.bore / 4) n) n
  return Iv.mul (area - bore) (Iv.ofSurd g.width n) n

/-- An external gear with no teeth or with no spaces, as a solid without a name: the cylinder inside its root circle or, with `full`, the one about its tip circle,
less the bore. The radius is a number of about six places in modules, on the safe side of the circle. -/
def drum (full : Bool) : Option (Solid × Surd) := do
  let .external := g.kind | none
  let s ← g.round
  let of := fun (x : Iv) => let x := quot x (Iv.ofSurd g.module); g.module * Surd.ofRat (if full then Iv.up x.hi 20 else Iv.down x.lo 20)
  let r := of (if full then s.tip else s.root)
  let body := Solid.cylinder (vec 0 0 0) (vec 0 0 g.width) r
  return (if g.bore.isZero then body else body \ Solid.cylinder (vec 0 0 0) (vec 0 0 g.width) (g.bore / 2), r)

/-- What an external gear has beyond `g.drum false`. -/
def teethVolume (n : Nat := Iv.bits) : Option Iv := do
  let (_, r) ← g.drum false
  let core := Iv.mul (Iv.piTo n) (Iv.ofSurd (r * r) n) n
  return Iv.mul ((← g.area n) - core) (Iv.ofSurd g.width n) n

end Spec
end LeanKernel.Gear
