/-
Points, and the surfaces that bound solids: each the zero set of a polynomial that is negative inside.
-/
import LeanKernel.Val
namespace LeanKernel

/-- The types the surfaces' polynomials are evaluated in: exact numbers, jets and interval enclosures. -/
class Arith (α : Type) extends Add α, Sub α, Mul α where
  of : Surd → α

structure V3 (α : Type) where
  x : α
  y : α
  z : α
deriving BEq, DecidableEq, Repr, Inhabited

namespace V3
variable {α : Type} [Arith α]

instance : Add (V3 α) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub (V3 α) := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
def dot (a b : V3 α) : α := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V3 α) : V3 α :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def smul (k : α) (a : V3 α) : V3 α := ⟨k * a.x, k * a.y, k * a.z⟩
def of (a : V3 Surd) : V3 α := ⟨Arith.of a.x, Arith.of a.y, Arith.of a.z⟩
end V3

instance : Arith Surd := ⟨id⟩
instance : Arith Iv := ⟨fun x => Iv.ofSurd x⟩
instance : Arith Val := ⟨Val.ofSurd⟩

abbrev P3 := V3 Surd
instance : Neg P3 := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩
def V3.isZero (a : P3) : Bool := a.x.isZero && a.y.isZero && a.z.isZero
def V3.parallel (a b : P3) : Bool := (a.cross b).isZero
/-- The first nonzero component: dividing by it makes all vectors along one line equal. -/
def V3.lead (a : P3) : Surd := if !a.x.isZero then a.x else if !a.y.isZero then a.y else a.z
def vec (x y z : Surd) : P3 := ⟨x, y, z⟩
instance : ToString P3 := ⟨fun p => s!"({p.x}, {p.y}, {p.z})"⟩

/-- `c₀ + c₁ ε + c₂ ε²` for an arbitrarily small `ε`: the position of a point just off another. -/
structure Jet where
  c0 : Surd
  c1 : Surd
  c2 : Surd
deriving Repr, Inhabited

instance : Arith Jet where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
  of c := ⟨c, 0, 0⟩

/-- A conic, as the region where `xx x² + xy x y + yy y² + x x + y y + o` is not positive. -/
structure Conic where
  xx : Surd
  xy : Surd
  yy : Surd
  x : Surd
  y : Surd
  o : Surd
deriving BEq, DecidableEq, Repr, Inhabited

namespace Conic
def list (q : Conic) : List Surd := [q.xx, q.xy, q.yy, q.x, q.y, q.o]
def at_ (q : Conic) (x y : Surd) : Surd := q.xx * x * x + q.xy * x * y + q.yy * y * y + q.x * x + q.y * y + q.o
/-- The same conic in another height coordinate: the old height is `k` times the amount the new one exceeds `h`. -/
def along (q : Conic) (k h : Surd) : Conic :=
  ⟨q.xx, q.xy * k, q.yy * k * k, q.x - q.xy * k * h, q.y * k - 2 * q.yy * k * k * h, q.o - q.y * k * h + q.yy * k * k * h * h⟩
/-- Whether two conics are the same curve, and if so whether the inside of one is the outside of the other. -/
def same (p q : Conic) : Option Bool := do
  let l := p.list.zip q.list
  let (a, b) ← l.find? fun (a, b) => !(a.isZero && b.isZero)
  if (a * b).isZero || l.any fun (x, y) => !(x * b - y * a).isZero then none else some (decide ((a * b).sign < 0))
/-- The conic tangent to the lines from `p` to `a` and to `b` at `a` and `b`, lying between them and the line from `a`
to `b`: the rational quadratic with these control points, the middle weight being `√w2`. A half turns a right-angled
corner into a quarter of an ellipse, and 1 gives a parabola. The negative side is the one away from `p`. -/
def blend (a p b : Surd × Surd) (w2 : Surd) : Conic :=
  -- The linear function that is zero on the line through two of them and 1 at the third.
  let d := (p.1 - a.1) * (b.2 - a.2) - (p.2 - a.2) * (b.1 - a.1)
  let line := fun (u v : Surd × Surd) => let x := (u.2 - v.2) / d; let y := (v.1 - u.1) / d; (x, y, -(x * u.1 + y * u.2))
  let (f, g, h) := (line p b, line b a, line a p)
  let part := fun (c : Surd × Surd × Surd → Surd) (e : Surd × Surd × Surd → Surd) => c g * e g - 2 * w2 * (c f * e h + e f * c h)
  ⟨part (·.1) (·.1), 2 * part (·.1) (·.2.1), part (·.2.1) (·.2.1), 2 * part (·.1) (·.2.2), 2 * part (·.2.1) (·.2.2), part (·.2.2) (·.2.2)⟩
end Conic

/-- The sign for every small enough positive `ε`; 0 where its three terms do not determine it. -/
def Jet.sign (a : Jet) : Int :=
  let s := a.c0.sign
  if s ≠ 0 then s else let s := a.c1.sign; if s ≠ 0 then s else a.c2.sign

inductive Surf where
  /-- `n · x ≤ d` -/
  | plane (n : P3) (d : Surd)
  /-- within `√r2` of `c` -/
  | sphere (c : P3) (r2 : Surd)
  /-- within `√r2` of the line through `c` along `a` -/
  | cyl (c a : P3) (r2 : Surd)
  /-- from the apex `c` out along `a`; `k2` is the squared tangent of the half angle -/
  | cone (c a : P3) (k2 : Surd)
  /-- The disc of radius `r` centred `R` out from `c`, revolved about `a`: only the part of it on
  that side of the axis. A ring torus where `r < R`, an apple where `r` is larger; a lemon where `R`
  is negative. -/
  | torus (c a : P3) (R r : Surd)
  /-- no further from the line through `c` along `a` than the square root of `p + q h + s h²`, where
  `h` is the distance along it from `c` in units of `|a|`: spheroids, paraboloids, hyperboloids -/
  | quad (c a : P3) (p q s : Surd)
  /-- within the ellipse `c + cos θ u + sin θ w` extruded along `u × w` -/
  | tube (c u w : P3)
  /-- within the parabola `c + t u + t² w`, extruded along `u × w` -/
  | trough (c u w : P3)
  /-- within the cubic `c + t² v + (t³ + b t) w`, on the side `v` points to, extruded along `v × w`: every polynomial
  cubic in a plane has this form, except those that move at constant speed in some direction, as `t, t³` does -/
  | wall (c v w : P3) (b : Surd)
  /-- within the lines from `c` through the ellipse `c + m + cos θ u + sin θ w`, on both sides of `c`: a possibly
  oblique cone, represented from `c` out to that ellipse -/
  | horn (c u w m : P3)
  /-- within the ellipsoid with mutually perpendicular semi-axes `u`, `v` and `w` -/
  | egg (c u v w : P3)
  /-- Such an ellipsoid offset outward by `s` times its longest semi-axis, or, for negative `s`, inward by that much.
  Its `u` and `v` have equal length, and `w` is longer (`long`) or shorter. It is represented only as far in as its
  normals do not yet meet: `s` from `-k`, where `k` is the shorter semi-axis's square over the longer's. With `v` zero,
  it is the same offset of the cylinder extruded along `u × w` over the ellipse of `u` and `w`, `u` being the longer. -/
  | husk (c u v w : P3) (long : Bool) (s : Surd)
  /-- within `s` times `|u|` of the flat elliptical plate about `c` with semi-axes `u` (the longer) and `w` -/
  | plate (c u w : P3) (s : Surd)
  /-- within the ellipse about `c` with semi-axes `u` (the longer) and `w`, and, as it rises along `a` (perpendicular to
  both), further in all round by the length of `u` per length of `a`; below the ellipse, further out by as much -/
  | eave (c u w a : P3)
  /-- The points beside the ellipse about `c` with semi-axes `u` (the longer) and `w` that are covered by a ball as wide
  as `a` is long, as it rolls round touching the ellipse from inside, or from outside (`outer`), plus whatever lies
  further in that direction at the same heights. `a` is perpendicular to both. The ball fits the ellipse where that
  bends the most: so it is as far again to the ellipse's other side. -/
  | bead (c u w a : P3) (outer : Bool)
  /-- The inside of a conic revolved about `a`: its `x` is the distance from the axis, and its `y` the distance along it
  from `c` in units of `|a|`. -/
  | spun (c a : P3) (q : Conic)
  /-- below the saddle `c + x u + y v + x y w`, with `w` pointing up, for any three non-coplanar vectors; the surface is
  represented where `x` and `y` are from -1 to 1 -/
  | saddle (c u v w : P3)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Surf
variable {α : Type} [Arith α]

/-- The coefficients of `d` in the basis of three non-coplanar vectors. -/
def shares (u v w : P3) (d : V3 α) : α × α × α :=
  let k : α := Arith.of (1 / u.dot (v.cross w))
  (k * (V3.of (v.cross w)).dot d, k * (V3.of (w.cross u)).dot d, k * (V3.of (u.cross v)).dot d)

/-- Where a point lies relative to the parallel (offset curve) of an ellipse at distance `√e`, with the ellipse's longer
semi-axis 1 and its shorter one's square `k`. The point's coordinates, each over the semi-axis along it and squared, are
`a` (along the longer) and `b`. The square of its distance is the maximum of `a t / (1 + t) + k b t / (k + t) - t` over
`t > -k`, where that is concave throughout. So it exceeds `e` if that minus `e`, times `(1 + t) (k + t)`, has two roots
there: a cubic `-x³ + c₂ x² + c₁ x + c₀` in `x = t + k`, whose third root is below. Returned are its discriminant, which
tells whether it has three real roots; whether the point is outside the ellipse; and `c₂`, `c₁` and `c₀`, whose signs
then give the number of positive roots (Descartes). -/
def parallel (a b : α) (k : Surd) (e : α) : α × α × α × α × α :=
  let of : Surd → α := Arith.of
  let kb := of k * b
  let c2 := a + kb + of (2 * k - 1) - e
  let c1 := kb * of (1 - 2 * k) - of k * a + (of k - e) * of (1 - k)
  let c0 := kb * of (k * (k - 1))
  (c2 * c2 * (c1 * c1) + of 4 * (c1 * (c1 * c1)) - of 4 * (c2 * (c2 * c2) * c0) - of 18 * (c2 * c1 * c0) - of 27 * (c0 * c0),
    a + b - of 1, c2, c1, c0)

/-- `parallel` for a point at offset `d` from a husk's centre. -/
def husked (u v w : P3) (long : Bool) (s : Surd) (d : V3 α) : α × α × α × α × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / v.dot v) * (V3.of v).dot d
  let z := Arith.of (1 / w.dot w) * (V3.of w).dot d
  if long then parallel (z * z) (x * x + y * y) (u.dot u / w.dot w) (Arith.of (s * s)) else parallel (x * x + y * y) (z * z) (w.dot w / u.dot u) (Arith.of (s * s))

/-- The coordinates of a point along `v` and along `w`, ignoring its component perpendicular to both. -/
def flat (v w : P3) (d : V3 α) : α × α :=
  let a := v.cross w
  let m := w.cross a
  let n := a.cross v
  (Arith.of (1 / v.dot m) * (V3.of m).dot d, Arith.of (1 / w.dot n) * (V3.of n).dot d)

/-- A conic written as `p ρ + q`, at a point offset `d` from the origin of its heights: `p`, `q` and `ρ²`. -/
def turning (a : P3) (q : Conic) (d : V3 α) : α × α × α :=
  let of : Surd → α := Arith.of
  let h := of (1 / a.dot a) * (V3.of a).dot d
  let r2 := d.dot d - of (a.dot a) * (h * h)
  (of q.xy * h + of q.x, of q.xx * r2 + of q.yy * (h * h) + of q.y * h + of q.o, r2)

/-- Numbers `x + y √m`. -/
structure Twin (α : Type) where
  x : α
  y : α

def Twin.arith (m : α) : Arith (Twin α) where
  add a b := ⟨a.x + b.x, a.y + b.y⟩
  sub a b := ⟨a.x - b.x, a.y - b.y⟩
  mul a b := ⟨a.x * b.x + m * (a.y * b.y), a.x * b.y + a.y * b.x⟩
  of s := ⟨Arith.of s, Arith.of 0⟩

/-- For a point beside an ellipse, with `x` and `y` along its semi-axes and `t` up, and the ball `√s2` wide: `parallel`
to the path of the ball's centre, `s` off; and, since at that height the ball spans offsets from `s - s √m` to
`s + s √m`, with `m = 1 - t²`, the product of the values that decide those two, which contains no square root, and half
their sum; then `m` and `t`. -/
def rolled (x y t : α) (k s2 : Surd) : (α × α × α × α × α) × α × α × α × α :=
  let m := Arith.of 1 - t * t
  let v := (@parallel _ (Twin.arith m) ⟨x * x, Arith.of 0⟩ ⟨y * y, Arith.of 0⟩ k ⟨Arith.of s2 * (Arith.of 1 + m), Arith.of (2 * s2)⟩).1
  (parallel (x * x) (y * y) k (Arith.of s2), v.x * v.x - m * (v.y * v.y), v.x, m, t)

/-- The same for a point at offset `d` from a bead's centre, with its height in units of `|a|`. -/
def beaded (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α × α × α × α :=
  rolled (Arith.of (1 / u.dot u) * (V3.of u).dot d) (Arith.of (1 / w.dot w) * (V3.of w).dot d) (Arith.of (1 / a.dot a) * (V3.of a).dot d)
    (w.dot w / u.dot u) (a.dot a / u.dot u)

/-- `parallel` for a point at offset `d` from an eave's centre, against the eave's outline at the point's height, and
that height in units of `|a|`. -/
def eaved (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := Arith.of (1 / a.dot a) * (V3.of a).dot d
  (parallel (x * x) (y * y) (w.dot w / u.dot u) (z * z), z)

/-- `parallel` for a point at offset `d` from a plate's centre, where the point lies over the plate's plane: a distance
`s` from its rim is, within the plane, a distance of the square root of the last of these, which is positive below that
height. -/
def plated (u w : P3) (s : Surd) (d : V3 α) : (α × α × α × α × α) × α :=
  let n := u.cross w
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := (V3.of n).dot d
  let e := Arith.of (s * s) - Arith.of (1 / (n.dot n * u.dot u)) * (z * z)
  (parallel (x * x) (y * y) (w.dot w / u.dot u) e, e)

/-- The side of a parallel from the signs of those five, `inner` for one inside the ellipse. Where the cubic has a
double root at zero, the parallel's zero set has an isolated point that is not part of it, unless no root is above zero.
-/
def huskSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (inner : Bool) (v out c2 c1 c0 : σ) : σ :=
  let lone := v = 0 ∧ c1 = 0 ∧ c0 = 0
  let far := if c2 = 1 ∨ c1 = 1 then (if lone then 1 else v) else if lone then 0 else -1
  if inner then (if out = 0 ∨ out = 1 then 1 else -far) else if out = 1 then far else -1

/-- The surface's polynomial. (A cone's covers both nappes: `side` distinguishes them.) -/
def poly (s : Surf) (p' : V3 α) : α :=
  let of : Surd → α := Arith.of
  let p := p'
  match s with
  | plane n d => (V3.of n).dot p - of d
  | sphere c r2 => let w := p - V3.of c; w.dot w - of r2
  | cyl c a r2 =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    w.dot w - of (1 / a.dot a) * (h * h) - of r2
  | cone c a k2 =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    w.dot w - of ((1 + k2) / a.dot a) * (h * h)
  | torus c a R r =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    let w2 := w.dot w
    let s := w2 + of (R * R - r * r)
    s * s - of (4 * R * R) * (w2 - of (1 / a.dot a) * (h * h))
  | quad c a p q s =>
    let w := p' - V3.of c
    let h := of (1 / a.dot a) * (V3.of a).dot w
    w.dot w - of (a.dot a + s) * (h * h) - of q * h - of p
  | tube c u w =>
    let v := p' - V3.of c
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    let x := of (1 / u.dot m) * (V3.of m).dot v
    let y := of (1 / w.dot n) * (V3.of n).dot v
    x * x + y * y - of 1
  -- (`x = t²` and `y = t (x + b)`.)
  | wall c v w b =>
    let (x, y) := flat v w (p' - V3.of c)
    y * y - x * ((x + of b) * (x + of b))
  | trough c u w =>
    let v := p' - V3.of c
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    let x := of (1 / u.dot m) * (V3.of m).dot v
    x * x - of (1 / w.dot n) * (V3.of n).dot v
  | horn c u w m =>
    let (x, y, z) := shares u w m (p' - V3.of c)
    x * x + y * y - z * z
  | egg c u v w =>
    let d := p' - V3.of c
    let x := of (1 / u.dot u) * (V3.of u).dot d
    let y := of (1 / v.dot v) * (V3.of v).dot d
    let z := of (1 / w.dot w) * (V3.of w).dot d
    x * x + y * y + z * z - of 1
  | husk c u v w long s => (husked u v w long s (p' - V3.of c)).1
  | eave c u w a => (eaved u w a (p' - V3.of c)).1.1
  | bead c u w a _ => (beaded u w a (p' - V3.of c)).2.1
  | spun c a q => let (p, q, r2) := turning a q (p' - V3.of c); q * q - p * p * r2
  -- (With the two planes of it: nothing all over it, and more than that.)
  | plate c u w s => let t := plated u w s (p' - V3.of c); t.1.1 * t.2
  | saddle c u v w =>
    let (x, y, z) := shares u v w (p' - V3.of c)
    z - x * y

/-- The sign of `p ρ + q` for `ρ ≥ 0`, where `v` is the sign of `q² - p² ρ²`. -/
def spunSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (p q v : σ) : σ :=
  if v = 0 then (if p = q then q else 0) else if v = 1 then q else p

/-- Distinguishes a torus's polynomial from the region its tube covers twice: negative
there. -/
def twice (c : P3) (R r : Surd) (p : V3 α) : α :=
  let w := p - V3.of c
  w.dot w + Arith.of (R * R - r * r)

/-- The side for a plate: over the plate, from the height; elsewhere, from the distance to its rim. -/
def plateSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 e : σ) : σ :=
  if out = 1 then huskSide false v 1 c2 c1 c0 else -e

/-- The side for an eave: from the ellipse itself at its own height, and elsewhere from a parallel of it. -/
def eaveSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 z : σ) : σ :=
  if z = 0 then out else huskSide (z = 1) v out c2 c1 c0

/-- The side for a bead, where `far` is a point's side of the path of the ball's centre, 1 beyond it: nothing beyond its
heights, or across the ellipse, is in it; everything further than the ball's centre is; and of the rest, whatever is
further than the nearer of the ball's two ends there. Nearer than the centre, a point is never beyond the further end:
so it is inside where the two are distinguished, and otherwise as both are. -/
def beadSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (outer : Bool) (out far n x m t : σ) : σ :=
  let off := if outer then out else -out
  if m = -1 then 1
  else if off = 0 ∧ t = 0 then 0
  else if off = 0 ∨ off = -1 then 1
  else if far = 1 then -1
  else if far = 0 then (if m = 0 then 0 else -1)
  else if n = 1 then (if x = 1 then -1 else 1) else n

/-- -1 inside the surface's solid, 1 outside it, 0 on the surface. -/
def side (s : Surf) (p : P3) : Int :=
  let v := (s.poly p).sign
  match s with
  | cone c a _ =>
    let h := (a.dot (p - c)).sign
    if h < 0 then 1 else v
  | torus c _ R r =>
    let k := (twice c R r p).sign
    if R.sign < 0 then (if k < 0 then -v else if k = 0 && v = 0 then 0 else 1) else if k < 0 then -1 else v
  | husk c u v w long s =>
    let (v, o, c2, c1, c0) := husked u v w long s (p - V3.of c)
    huskSide (decide (s.sign < 0)) v.sign o.sign c2.sign c1.sign c0.sign
  | plate c u w s =>
    let ((v, o, c2, c1, c0), e) := plated u w s (p - V3.of c)
    plateSide v.sign o.sign c2.sign c1.sign c0.sign e.sign
  | eave c u w a =>
    let ((v, o, c2, c1, c0), z) := eaved u w a (p - V3.of c)
    eaveSide v.sign o.sign c2.sign c1.sign c0.sign z.sign
  | spun c a q => let (x, y, _) := turning a q (p - V3.of c); spunSide x.sign y.sign v
  -- (No part of the curve is behind `c`, but its polynomial may be zero at one point there.)
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

/-- The same for a point moved by an arbitrarily small amount. -/
def sideJet (s : Surf) (p : V3 Jet) : Int :=
  let v := (s.poly p).sign
  match s with
  | cone c a _ =>
    let h : Int := Jet.sign ((V3.of a).dot (p - V3.of c))
    if h < 0 then 1 else v
  | torus c _ R r =>
    let k := (twice c R r p).sign
    if R.sign < 0 then (if k < 0 then -v else if k = 0 && v = 0 then 0 else 1) else if k < 0 then -1 else v
  | husk c u v w long s =>
    let (v, o, c2, c1, c0) := husked u v w long s (p - V3.of c)
    huskSide (decide (s.sign < 0)) v.sign o.sign c2.sign c1.sign c0.sign
  | plate c u w s =>
    let ((v, o, c2, c1, c0), e) := plated u w s (p - V3.of c)
    plateSide v.sign o.sign c2.sign c1.sign c0.sign e.sign
  | eave c u w a =>
    let ((v, o, c2, c1, c0), z) := eaved u w a (p - V3.of c)
    eaveSide v.sign o.sign c2.sign c1.sign c0.sign z.sign
  | spun c a q => let (x, y, _) := turning a q (p - V3.of c); spunSide x.sign y.sign v
  -- (No part of the curve is behind `c`, but its polynomial may be zero at one point there.)
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

def along (p d e : P3) : V3 Jet := ⟨⟨p.x, d.x, e.x⟩, ⟨p.y, d.y, e.y⟩, ⟨p.z, d.z, e.z⟩⟩

/-- How far a point is outside the ellipse about `c`, squared, in units where the ellipse is at `1` from its centre. -/
def outOf (c u w : P3) (p : V3 α) : α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot (p - V3.of c)
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot (p - V3.of c)
  x * x + y * y - Arith.of 1

/-- The outward normal of the surface at a point on it, of any length. -/
def grad (s : Surf) (p : P3) : P3 :=
  let o := vec 0 0 0
  let of := fun d => (s.poly (along p d o)).c1
  let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
  match s with
  | torus _ _ R _ => if R.sign < 0 then -g else g
  | spun c a q => let p : Surd := (turning a q (V3.of (p - c))).1; if p.sign > 0 then -g else g
  | husk _ _ _ _ _ s => if s.sign < 0 then -g else g
  | bead c u w a outer =>
    let x := outOf c u w (along p o o)
    -- (There it only touches the cylinder over the ellipse, and its polynomial has that one's zero twice over.)
    if (a.dot (p - c)).isZero && x.c0.isZero then
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      if outer then -g else g
    else g
  | eave c u w a =>
    let z : Int := (a.dot (p - c)).sign
    if z = 0 then
      -- (There its two halves cross, so its polynomial has zero gradient: use the ellipse's outward normal, tilted as
      -- steeply as the eave rises.)
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      match (g.dot g * u.dot u).root? with
      | some r => g + a.smul (r / a.dot a)
      | none => o
    else if z > 0 then -g else g
  | plate c u w s => let out : Int := (plated u w s (p - V3.of c)).1.2.1.sign; if out ≤ 0 then -g else g
  | _ => g

/-- A step from `p` on the surface along the tangent `d`, kept on the surface to second order. -/
def step (s : Surf) (p d : P3) : V3 Jet :=
  let g := s.grad p
  let o := vec 0 0 0
  let bend := match s with
    | bead c u w a outer =>
      if (a.dot (p - c)).isZero && (outOf c u w (along p o o)).c0.isZero then
        -- (It curves as the ellipse does along it, and as the ball does up and down.)
        let t := g.cross a
        let k := d.dot t / t.dot t
        let round := (outOf c u w (along p t o)).c2 * (k * k)
        match (g.dot g * a.dot a).root? with
        | some r => (if outer then -round else round) + r * (a.dot d * a.dot d) / (2 * (a.dot a * a.dot a))
        | none => 0
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    | eave c u w a =>
      if (a.dot (p - c)).isZero then
        -- (It curves as the ellipse does, by how far `d` goes along the ellipse.)
        let t := g.cross a
        let k := d.dot t / t.dot t
        (outOf c u w (along p t o)).c2 * (k * k)
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    -- (A polynomial that decreases outward curves the other way.)
    | _ => (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
  along p d (g.smul (-(bend / g.dot g)))

/-- Whether two surfaces are the same, and if so whether one faces the opposite way. -/
def same (s t : Surf) : Option Bool :=
  match s, t with
  | plane n d, plane m e =>
    if n.parallel m && (m.smul d - n.smul e).isZero then some (decide ((n.dot m).sign < 0)) else none
  | sphere c r, sphere c' r' => if c == c' && r == r' then some false else none
  | cyl c a r, cyl c' a' r' =>
    if a.parallel a' && a.parallel (c - c') && r == r' then some false else none
  | cone c a k, cone c' a' k' =>
    if c == c' && a.parallel a' && (a.dot a').sign > 0 && k == k' then some false else none
  | torus c a R r, torus c' a' R' r' =>
    if c == c' && a.parallel a' && R == R' && r == r' then some false else none
  | quad c a p q s, quad c' a' p' q' s' =>
    if c == c' && a == a' && p == p' && q == q' && s == s' then some false else none
  | tube c u w, tube c' u' w' =>
    let one := fun (a b : P3) => a == b || a == -b
    if ((c - c').dot u).isZero && ((c - c').dot w).isZero && (one u u' && one w w' || one u w' && one w u')
    then some false else none
  | spun c a q, spun c' a' q' =>
    if a.parallel a' && a.parallel (c - c') then q.same (q'.along (a.dot a' / a'.dot a') (a.dot (c' - c) / a.dot a)) else none
  | bead c u w a outer, bead c' u' w' a' outer' =>
    if c == c' && u == u' && w == w' && (a == a' || a == -a') && outer == outer' then some false else none
  | egg .., egg .. | saddle .., saddle .. | trough .., trough .. | wall .., wall .. | horn .., horn .. | husk .., husk .. | plate .., plate .. | eave .., eave .. => if s == t then some false else none
  | _, _ => none

def kind : Surf → String
  | plane .. => "plane" | sphere .. => "sphere" | cyl .. => "cylinder"
  | cone .. => "cone" | torus .. => "torus" | quad .. => "quadric" | tube .. => "elliptic cylinder" | trough .. => "parabolic cylinder" | wall .. => "cubic cylinder" | horn .. => "oblique cone"
  | egg .. => "ellipsoid" | saddle .. => "saddle"
  | husk .. => "parallel of an ellipse" | plate .. => "parallel of an elliptic plate" | eave .. => "slope round an ellipse" | bead .. => "round along an ellipse"
  | spun .. => "turned conic"

end Surf

/-- Whether all of an enclosure is inside the surface's solid or all outside it, where that can be
shown. -/
def Surf.sideIv (s : Surf) (p : V3 Iv) : Option Bool :=
  let v := s.poly p
  match s with
  | .cone c a _ =>
    let h := (V3.of a).dot (p - V3.of c)
    if h.hi < 0 || v.lo > 0 then some false else if v.hi < 0 && h.lo > 0 then some true else none
  | .torus c _ R r =>
    let k := Surf.twice c R r p
    if R.sign > 0 then
      if k.hi < 0 || v.hi < 0 then some true else if v.lo > 0 && k.lo > 0 then some false else none
    else if k.lo > 0 || v.hi < 0 then some false else if k.hi < 0 && v.lo > 0 then some true else none
  | .bead c u w a outer =>
    let ((v, o, c2, c1, _), n, x, m, _) := Surf.beaded u w a (p - V3.of c)
    if m.hi < 0 || (if outer then o.hi < 0 else o.lo > 0) then some false
    else if m.lo > 0 && (if outer then o.lo > 0 else o.hi < 0) then
      if v.lo > 0 && (c2.lo > 0 || c1.lo > 0) then some true
      else if v.hi < 0 || (c2.hi < 0 && c1.hi < 0) then
        if n.hi < 0 then some true else if n.lo > 0 then (if x.lo > 0 then some true else if x.hi < 0 then some false else none) else none
      else none
    else none
  | .spun c a q =>
    let (p, q, _) := Surf.turning a q (p - V3.of c)
    if p.hi < 0 && (v.hi < 0 || q.hi < 0) || v.lo > 0 && q.hi < 0 then some true
    else if p.lo > 0 && (v.hi < 0 || q.lo > 0) || v.lo > 0 && q.lo > 0 then some false else none
  | .wall c x y _ => let (h, _) := Surf.flat x y (p - V3.of c); if h.hi < (0 : Rat) || v.lo > 0 then some false else if v.hi < 0 then some true else none
  | .eave c u w a =>
    let ((v, o, c2, c1, _), z) := Surf.eaved u w a (p - V3.of c)
    let far := v.lo > 0 && (c2.lo > 0 || c1.lo > 0)
    let near := v.hi < 0 || (c2.hi < 0 && c1.hi < 0)
    if z.lo > 0 then if o.lo > 0 || near then some false else if o.hi < 0 && far then some true else none
    else if z.hi < 0 then if o.hi < 0 || near then some true else if o.lo > 0 && far then some false else none
    else none
  | .plate c u w s =>
    let ((v, o, c2, c1, _), e) := Surf.plated u w s (p - V3.of c)
    if o.hi < 0 then if e.lo > 0 then some true else if e.hi < 0 then some false else none
    else if o.lo > 0 then
      if v.hi < 0 || (c2.hi < 0 && c1.hi < 0) then some true else if v.lo > 0 && (c2.lo > 0 || c1.lo > 0) then some false else none
    else none
  | .husk c u v w long s =>
    let (v, o, c2, c1, _) := Surf.husked u v w long s (p - V3.of c)
    let far := v.lo > 0 && (c2.lo > 0 || c1.lo > 0)
    let near := v.hi < 0 || (c2.hi < 0 && c1.hi < 0)
    if s.sign < 0 then if o.lo > 0 || near then some false else if o.hi < 0 && far then some true else none
    else if o.hi < 0 || near then some true else if o.lo > 0 && far then some false else none
  | _ => if v.hi < 0 then some true else if v.lo > 0 then some false else none

/-- An axis-aligned box. -/
structure Box where
  lo : Rat × Rat × Rat
  hi : Rat × Rat × Rat
deriving BEq, Repr, Inhabited

namespace Box
def point (p : P3) : Box :=
  let x := Iv.ofSurd p.x; let y := Iv.ofSurd p.y; let z := Iv.ofSurd p.z
  ⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩
def grow (b : Box) (r : Rat) : Box :=
  ⟨(b.lo.1 - r, b.lo.2.1 - r, b.lo.2.2 - r), (b.hi.1 + r, b.hi.2.1 + r, b.hi.2.2 + r)⟩
def join (a b : Box) : Box :=
  ⟨(min a.lo.1 b.lo.1, min a.lo.2.1 b.lo.2.1, min a.lo.2.2 b.lo.2.2),
   (max a.hi.1 b.hi.1, max a.hi.2.1 b.hi.2.1, max a.hi.2.2 b.hi.2.2)⟩
/-- The box common to both, if there is one. -/
def meet (a b : Box) : Option Box :=
  let lo := (max a.lo.1 b.lo.1, max a.lo.2.1 b.lo.2.1, max a.lo.2.2 b.lo.2.2)
  let hi := (min a.hi.1 b.hi.1, min a.hi.2.1 b.hi.2.1, min a.hi.2.2 b.hi.2.2)
  if lo.1 ≤ hi.1 && lo.2.1 ≤ hi.2.1 && lo.2.2 ≤ hi.2.2 then some ⟨lo, hi⟩ else none
def ivs (b : Box) : V3 Iv := ⟨⟨b.lo.1, b.hi.1⟩, ⟨b.lo.2.1, b.hi.2.1⟩, ⟨b.lo.2.2, b.hi.2.2⟩⟩
/-- Splits it in two across its longest side. -/
def halves (b : Box) : List Box :=
  let dx := b.hi.1 - b.lo.1; let dy := b.hi.2.1 - b.lo.2.1; let dz := b.hi.2.2 - b.lo.2.2
  if dy ≤ dx && dz ≤ dx then
    let m := (b.lo.1 + b.hi.1) / 2
    [⟨b.lo, (m, b.hi.2)⟩, ⟨(m, b.lo.2), b.hi⟩]
  else if dz ≤ dy then
    let m := (b.lo.2.1 + b.hi.2.1) / 2
    [⟨b.lo, (b.hi.1, m, b.hi.2.2)⟩, ⟨(b.lo.1, m, b.lo.2.2), b.hi⟩]
  else
    let m := (b.lo.2.2 + b.hi.2.2) / 2
    [⟨b.lo, (b.hi.1, b.hi.2.1, m)⟩, ⟨(b.lo.1, b.lo.2.1, m), b.hi⟩]
end Box

/-- Where a surface's side can matter: in a box, if there is one, and on the kept side of some
planes, each `n · x ≤ d` in the form `Place.half` gives, no two with the same `n`. -/
structure Place where
  box : Option Box
  planes : List (P3 × Surd)
deriving BEq, Repr, Inhabited

/-- `n · x ≤ d` in canonical form: the first nonzero component of `n` is 1 or -1. Half-spaces facing the
same way then share one `n`, and opposite-facing ones have `n` and `-n`. -/
def Place.half (n : P3) (d : Surd) : P3 × Surd := let k := n.lead.abs.inv; (n.smul k, d * k)

/-- A surface with its normal or axis as short as possible, so that what is computed from it grows no larger than
necessary. -/
def Surf.short : Surf → Surf
  | .plane n d => let (n, d) := Place.half n d; .plane n d
  | .cyl c a r2 => .cyl c (a.smul a.lead.abs.inv) r2
  | .cone c a k2 => .cone c (a.smul a.lead.abs.inv) k2
  | .torus c a R r => .torus c (a.smul a.lead.abs.inv) R r
  | s => s

/-- The intersection of two places; none where it is empty. -/
def Place.meet (a b : Place) : Option Place :=
  -- (Of two planes facing the same way, the tighter.)
  let narrow := fun (l : List (P3 × Surd)) (n, d) =>
    if l.any (·.1 == n) then l.map fun (m, e) => (m, if m == n && d != e && (d - e).sign < 0 then d else e) else (n, d) :: l
  let planes := b.planes.foldl narrow a.planes
  match a.box, b.box with
  | some x, some y => (x.meet y).map fun z => ⟨some z, planes⟩
  | x, y => some ⟨x.or y, planes⟩

/-- Whether it has no thickness: a box of zero width, or two opposite-facing planes at the same
position. An intersection curve of two surfaces there lies in that plane, and is found as the plane's
own intersection with either surface; or the two share only isolated points. -/
def Place.flat (a : Place) : Bool :=
  (match a.box with
    | some x => x.lo.1 = x.hi.1 || x.lo.2.1 = x.hi.2.1 || x.lo.2.2 = x.hi.2.2
    | none => false) ||
  a.planes.any fun (n, d) => let back := -n; a.planes.any fun (m, e) => m == back && (d + e).sign ≤ 0

/-- Whether its box is shown to lie entirely beyond one of its planes, so that the place is empty. -/
def Place.bare (a : Place) : Bool :=
  a.box.any fun b => a.planes.any fun (n, d) => decide ((0 : Rat) < ((Surf.plane n d).poly b.ivs).lo)

/-- A surface described in words, for an error message. -/
def Surf.told : Surf → String
  | .plane n d => s!"a plane ({n} · x = {d})"
  | .sphere c r2 => s!"a sphere (about {c}, r² = {r2})"
  | .cyl c a r2 => s!"a cylinder (about {c} along {a}, r² = {r2})"
  | .cone c a k2 => s!"a cone (from {c} along {a}, tan² = {k2})"
  | .torus c a R r => s!"a torus (about {c} along {a}, {R} and {r})"
  | s => s!"a {s.kind}"

/-- Whether some half-planes, each `x a + y b ≤ d`, leave room between them: a point strictly
inside all of them. One of the two coordinates is eliminated pairwise, and then the other. -/
def roomy (l : List (Surd × Surd × Surd)) : Bool :=
  let none_ := l.filter (·.1.isZero)
  let up := l.filter (·.1.sign > 0)
  let down := l.filter (·.1.sign < 0)
  let on := none_.map (·.2) ++ up.flatMap fun (x, y, d) => down.map fun (x', y', d') =>
    (y * x' * (-1) + y' * x, d * x' * (-1) + d' * x)
  let flat := on.filter (·.1.isZero)
  if flat.any fun (_, d) => d.sign ≤ 0 then false else
    let hi := (on.filter (·.1.sign > 0)).map fun (y, d) => d / y
    let lo := (on.filter (·.1.sign < 0)).map fun (y, d) => d / y
    match hi, lo with
    | h :: hs, b :: bs =>
      let h := hs.foldl (fun x y => if (y - x).sign < 0 then y else x) h
      let b := bs.foldl (fun x y => if (y - x).sign > 0 then y else x) b
      (h - b).sign > 0
    | _, _ => true

/-- Whether a place contains an open part of a plane. Where it does not, a curve of the plane there
is part of another of the place's own boundary lines. -/
def Place.opens (a : Place) (n : P3) (d : Surd) : Bool :=
  let x := n.cross (vec 1 0 0)
  let y := n.cross (vec 0 1 0)
  let u := if (x.dot x - y.dot y).sign ≥ 0 then x else y
  let w := n.cross u
  let o := n.smul (d / n.dot n)
  roomy ((a.planes.filter fun (m, _) => !m.parallel n).map fun (m, e) => (m.dot u, m.dot w, e - m.dot o))

end LeanKernel
