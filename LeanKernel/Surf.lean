/-
Points, and the surfaces that bound solids: each the zeros of a polynomial, below zero within.
-/
import LeanKernel.Val
namespace LeanKernel

/-- What the surfaces' polynomials are worked out in: numbers, jets and enclosures. -/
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
/-- On one line, and neither nothing: a way of nothing is parallel to every way. -/
def V3.along (a b : P3) : Bool := (a.dot b).sign != 0 && a.parallel b
/-- The first of its numbers that is not zero: divided by it, all vectors along one line are one. -/
def V3.lead (a : P3) : Surd := if !a.x.isZero then a.x else if !a.y.isZero then a.y else a.z
def vec (x y z : Surd) : P3 := ⟨x, y, z⟩
instance : ToString P3 := ⟨fun p => s!"({p.x}, {p.y}, {p.z})"⟩

/-- `c₀ + c₁ ε + c₂ ε²`, `ε` as small as one likes: where a point just off another lies. -/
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

/-- A conic, as what is not above zero of `xx x² + xy x y + yy y² + x x + y y + o`. -/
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
/-- The same by another measure of height, the old one `k` times as much as the new one is over `h`. -/
def along (q : Conic) (k h : Surd) : Conic :=
  ⟨q.xx, q.xy * k, q.yy * k * k, q.x - q.xy * k * h, q.y * k - 2 * q.yy * k * k * h, q.o - q.y * k * h + q.yy * k * k * h * h⟩
/-- Whether two are one, and then whether what is in the one is out of the other. -/
def same (p q : Conic) : Option Bool := do
  let l := p.list.zip q.list
  let (a, b) ← l.find? fun (a, b) => !(a.isZero && b.isZero)
  if (a * b).isZero || l.any fun (x, y) => !(x * b - y * a).isZero then none else some (decide ((a * b).sign < 0))
/-- What touches the lines from `p` to `a` and to `b` there, and lies between them and the line from `a` to `b`: the rational parabola of
these poles, the middle one's weight the root of `w2`. A half makes of a right corner an ellipse's quarter, and 1 is a parabola. Below
zero is what lies on the far side of it from `p`. -/
def blend (a p b : Surd × Surd) (w2 : Surd) : Conic :=
  -- What is zero on the line through two of them, and 1 at the third.
  let d := (p.1 - a.1) * (b.2 - a.2) - (p.2 - a.2) * (b.1 - a.1)
  let line := fun (u v : Surd × Surd) => let x := (u.2 - v.2) / d; let y := (v.1 - u.1) / d; (x, y, -(x * u.1 + y * u.2))
  let (f, g, h) := (line p b, line b a, line a p)
  let part := fun (c : Surd × Surd × Surd → Surd) (e : Surd × Surd × Surd → Surd) => c g * e g - 2 * w2 * (c f * e h + e f * c h)
  ⟨part (·.1) (·.1), 2 * part (·.1) (·.2.1), part (·.2.1) (·.2.1), 2 * part (·.1) (·.2.2), 2 * part (·.2.1) (·.2.2), part (·.2.2) (·.2.2)⟩
end Conic

/-- The sign for every `ε` above zero and small enough; 0 where its three terms do not tell. -/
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
  /-- from the apex `c` out along `a`, `k2` the square of the half angle's tangent -/
  | cone (c a : P3) (k2 : Surd)
  /-- The turn about `a` of the disc of radius `r`, `R` out from `c`: of what of it lies on that
  side of the axis. A ring where `r < R`, an apple where it is more; a lemon where `R` is below
  zero. -/
  | torus (c a : P3) (R r : Surd)
  /-- no further from the line through `c` along `a` than the root of `p + q h + s h²`, `h` how
  far along it from `c` in lengths of `a`: spheroids, paraboloids, hyperboloids -/
  | quad (c a : P3) (p q s : Surd)
  /-- within the ellipse `c + cos θ u + sin θ w` drawn along `u × w` -/
  | tube (c u w : P3)
  /-- within the parabola `c + t u + t² w`, drawn along `u × w` -/
  | trough (c u w : P3)
  /-- within the cubic `c + t² v + (t³ + b t) w`, on the side `v` goes, drawn along `v × w`: every polynomial cubic in a
  plane is one, but those that go evenly some way, as `t, t³` does -/
  | wall (c v w : P3) (b : Surd)
  /-- within the lines from `c` through the ellipse `c + m + cos θ u + sin θ w`, on both sides of `c`: a cone that may lean,
  written from `c` as far as that ellipse -/
  | horn (c u w m : P3)
  /-- within the ellipsoid of half axes `u`, `v` and `w`, square to one another -/
  | egg (c u v w : P3)
  /-- What is as far out of such an ellipsoid as `s` times its longest half axis, or, `s` below zero, as deep in it. Its `u` and `v`
  are of one length, `w` longer (`long`) or shorter. It is written as deep as its normals do not yet meet: `s` from `-k`, `k` the
  shorter half axis's square to the longer's. With `v` nothing it is as far from the cylinder drawn along `u × w` over the ellipse of
  `u` and `w`, `u` the longer. -/
  | husk (c u v w : P3) (long : Bool) (s : Surd)
  /-- no further from the flat plate within the ellipse of `u`, the longer half axis, and `w` about `c` than `s` times `u` -/
  | plate (c u w : P3) (s : Surd)
  /-- within the ellipse of `u`, the longer half axis, and `w` about `c`, and, as it rises, as much further in all round as `u` is long
  over the way `a`, square to both; below it so much further out -/
  | eave (c u w a : P3)
  /-- What a ball as wide as `a` is long has of the places beside the ellipse of `u`, the longer half axis, and `w` about `c`, as it
  rolls round touching it from within, or from outside (`outer`), and what is further that way at the same heights. `a` is square to
  both. The ball fits the ellipse where that bends the most: so it is as far again to the ellipse's other side. -/
  | bead (c u w a : P3) (outer : Bool)
  /-- The turn about `a` of what is in a conic: its `x` how far out from the axis, and its `y` how far along it from `c` in lengths of `a`. -/
  | spun (c a : P3) (q : Conic)
  /-- The turn about `a` of what is within a plane cubic: of `ρ`, how far out from the axis, and `h`, how far along it from `c` in lengths
  of `a`, the cubic `o + t² v + (t³ + b t) w`, as a cubic cylinder's is drawn. -/
  | lathe (c a : P3) (o v w : Surd × Surd) (b : Surd)
  /-- below the saddle `c + x u + y v + x y w`, `w` the way up, of any three ways not in one plane; the surface is written where
  `x` and `y` are from -1 to 1 -/
  | saddle (c u v w : P3)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Surf
variable {α : Type} [Arith α]

/-- How much of each of three ways, not in one plane, makes `d`. -/
def shares (u v w : P3) (d : V3 α) : α × α × α :=
  let k : α := Arith.of (1 / u.dot (v.cross w))
  (k * (V3.of (v.cross w)).dot d, k * (V3.of (w.cross u)).dot d, k * (V3.of (u.cross v)).dot d)

/-- How a place is to the parallel of an ellipse at the root of `e`, the ellipse's longer half axis 1 and its shorter one's square `k`. The place's
coordinates squared, to the half axis along each, are `a` (along the longer) and `b`.
The square of its distance is the greatest value of `a t / (1 + t) + k b t / (k + t) - t` above `t = -k`, where that bends down all
along. So it is more than `e` if that less `e`, times `(1 + t) (k + t)`, has two roots there: a cubic `-x³ + c₂ x² + c₁ x + c₀` of
`x = t + k`, which has its third below. Given are its discriminant, which tells whether it has three; whether the place is out of the
ellipse; and `c₂`, `c₁` and `c₀`, whose signs then tell how many are above zero (Descartes). -/
def parallel (a b : α) (k : Surd) (e : α) : α × α × α × α × α :=
  let of : Surd → α := Arith.of
  let kb := of k * b
  let c2 := a + kb + of (2 * k - 1) - e
  let c1 := kb * of (1 - 2 * k) - of k * a + (of k - e) * of (1 - k)
  let c0 := kb * of (k * (k - 1))
  (c2 * c2 * (c1 * c1) + of 4 * (c1 * (c1 * c1)) - of 4 * (c2 * (c2 * c2) * c0) - of 18 * (c2 * c1 * c0) - of 27 * (c0 * c0),
    a + b - of 1, c2, c1, c0)

/-- `parallel` of a place `d` from a husk's middle. -/
def husked (u v w : P3) (long : Bool) (s : Surd) (d : V3 α) : α × α × α × α × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / v.dot v) * (V3.of v).dot d
  let z := Arith.of (1 / w.dot w) * (V3.of w).dot d
  if long then parallel (z * z) (x * x + y * y) (u.dot u / w.dot w) (Arith.of (s * s)) else parallel (x * x + y * y) (z * z) (w.dot w / u.dot u) (Arith.of (s * s))

/-- How far along `v` and along `w` a place is, whatever it is square to both. -/
def flat (v w : P3) (d : V3 α) : α × α :=
  let a := v.cross w
  let m := w.cross a
  let n := a.cross v
  (Arith.of (1 / v.dot m) * (V3.of m).dot d, Arith.of (1 / w.dot n) * (V3.of n).dot d)

/-- A conic as `p ρ + q`, at a place `d` from where its heights are told from: `p`, `q` and `ρ²`. -/
def turning (a : P3) (q : Conic) (d : V3 α) : α × α × α :=
  let of : Surd → α := Arith.of
  let h := of (1 / a.dot a) * (V3.of a).dot d
  let r2 := d.dot d - of (a.dot a) * (h * h)
  (of q.xy * h + of q.x, of q.xx * r2 + of q.yy * (h * h) + of q.y * h + of q.o, r2)

/-- A turned cubic as `p ρ + q`, at a place `d` from where its heights are told from: `p`, `q` and `ρ²`; and how far along `v` it is
drawn, as `x ρ + y`: `x` and `y`. Its polynomial, of `X` along `v` and `Y` along `w`, is `Y² - X (X + b)²`. -/
def lathed (a : P3) (o v w : Surd × Surd) (b : Surd) (d : V3 α) : α × α × α × α × α :=
  let of : Surd → α := Arith.of
  let h := of (1 / a.dot a) * (V3.of a).dot d
  let r2 := d.dot d - of (a.dot a) * (h * h)
  let k := 1 / (v.1 * w.2 - v.2 * w.1)
  -- (`X ρ + x0` and `Y ρ + y0`, of `(ρ, h) - o` drawn by `v` and `w`.)
  let (xr, x0) := (of (k * w.2), of (-(k * o.1 * w.2)) - of (k * w.1) * (h - of o.2))
  let (yr, y0) := (of (-(k * v.2)), of (k * v.1) * (h - of o.2) + of (k * v.2 * o.1))
  let q := x0 + of b
  (of 2 * (yr * y0) - xr * xr * xr * r2 - xr * (of 2 * x0 * q + q * q),
    yr * yr * r2 + y0 * y0 - xr * xr * r2 * (x0 + of 2 * q) - x0 * q * q, r2, xr, x0)

/-- Where on a turned cubic's cubic its place `(ρ, h)` is: its `t`, but where the cubic crosses itself. -/
def latheAt (o v w : Surd × Surd) (b rho h : Surd) : Option Surd :=
  let det := v.1 * w.2 - v.2 * w.1
  let q := (rho - o.1, h - o.2)
  let (x, y) := ((q.1 * w.2 - q.2 * w.1) / det, (v.1 * q.2 - v.2 * q.1) / det)
  if (x + b).isZero then none else some (y / (x + b))

/-- Numbers `x + y √m`. -/
structure Twin (α : Type) where
  x : α
  y : α

def Twin.arith (m : α) : Arith (Twin α) where
  add a b := ⟨a.x + b.x, a.y + b.y⟩
  sub a b := ⟨a.x - b.x, a.y - b.y⟩
  mul a b := ⟨a.x * b.x + m * (a.y * b.y), a.x * b.y + a.y * b.x⟩
  of s := ⟨Arith.of s, Arith.of 0⟩

/-- Of a place beside an ellipse, `x` and `y` along its half axes and `t` up, the round `√s2` wide: `parallel` to the way of the ball's middle, `s` off; and, as the ball is at
that height from `s - s √m` off to `s + s √m`, `m = 1 - t²`, the product of what tells the two of them apart, in which is no root, and
half their sum; then `m` and `t`. -/
def rolled (x y t : α) (k s2 : Surd) : (α × α × α × α × α) × α × α × α × α :=
  let m := Arith.of 1 - t * t
  let v := (@parallel _ (Twin.arith m) ⟨x * x, Arith.of 0⟩ ⟨y * y, Arith.of 0⟩ k ⟨Arith.of s2 * (Arith.of 1 + m), Arith.of (2 * s2)⟩).1
  (parallel (x * x) (y * y) k (Arith.of s2), v.x * v.x - m * (v.y * v.y), v.x, m, t)

/-- The same of a place `d` from a bead's middle, its height in lengths of `a`. -/
def beaded (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α × α × α × α :=
  rolled (Arith.of (1 / u.dot u) * (V3.of u).dot d) (Arith.of (1 / w.dot w) * (V3.of w).dot d) (Arith.of (1 / a.dot a) * (V3.of a).dot d)
    (w.dot w / u.dot u) (a.dot a / u.dot u)

/-- `parallel` of a place `d` from an eave's middle, where the eave is at the place's height, and that height in lengths of `a`. -/
def eaved (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := Arith.of (1 / a.dot a) * (V3.of a).dot d
  (parallel (x * x) (y * y) (w.dot w / u.dot u) (z * z), z)

/-- `parallel` of a place `d` from a plate's middle, where that lies over the plane of the plate: as far from its brim as `s` is as far
in the plane as the root of the last of these, which is above zero under that height. -/
def plated (u w : P3) (s : Surd) (d : V3 α) : (α × α × α × α × α) × α :=
  let n := u.cross w
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := (V3.of n).dot d
  let e := Arith.of (s * s) - Arith.of (1 / (n.dot n * u.dot u)) * (z * z)
  (parallel (x * x) (y * y) (w.dot w / u.dot u) e, e)

/-- The side of a parallel by the signs of those five, `inner` one within the ellipse. Where the cubic has a double root at zero,
the parallel has a lone point in its zeros that is not of it, unless there is nothing above. -/
def huskSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (inner : Bool) (v out c2 c1 c0 : σ) : σ :=
  let lone := v = 0 ∧ c1 = 0 ∧ c0 = 0
  let far := if c2 = 1 ∨ c1 = 1 then (if lone then 1 else v) else if lone then 0 else -1
  if inner then (if out = 0 ∨ out = 1 then 1 else -far) else if out = 1 then far else -1

/-- The surface's polynomial. (A cone's is of both its halves: `side` tells them apart.) -/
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
  | lathe c a o v w b => let (p, q, r2, _) := lathed a o v w b (p' - V3.of c); q * q - p * p * r2
  -- (With the two planes of it: nothing all over it, and more than that.)
  | plate c u w s => let t := plated u w s (p' - V3.of c); t.1.1 * t.2
  | saddle c u v w =>
    let (x, y, z) := shares u v w (p' - V3.of c)
    z - x * y

/-- Whether its polynomial is of the second degree at most: a plane, a quadric, or one told by coordinates that go as the place
does (`shares`, or a dot with a fixed way). -/
def second : Surf → Bool
  | plane .. | sphere .. | cyl .. | cone .. | quad .. | tube .. | trough .. | horn .. | egg .. | saddle .. => true
  | _ => false

/-- The side of `p ρ + q`, `ρ` not below zero and `v` that of `q² - p² ρ²`. -/
def spunSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (p q v : σ) : σ :=
  if v = 0 then (if p = q then q else 0) else if v = 1 then q else p

/-- Where a torus's polynomial is told apart from the part its tube covers twice: below zero
there. -/
def twice (c : P3) (R r : Surd) (p : V3 α) : α :=
  let w := p - V3.of c
  w.dot w + Arith.of (R * R - r * r)

/-- The side of a plate's: over the plate by the height, and else by how far its brim is. -/
def plateSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 e : σ) : σ :=
  if out = 1 then huskSide false v 1 c2 c1 c0 else -e

/-- The side of an eave's: by the ellipse itself at its own height, and else by one beside it. -/
def eaveSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 z : σ) : σ :=
  if z = 0 then out else huskSide (z = 1) v out c2 c1 c0

/-- The side of a bead's, `far` a place's side of the way of the ball's middle, 1 past it: none of it is past its heights, or across the ellipse; all is that is further than the ball's middle; and of
the rest what is further than the nearer of the ball's two ends there. Nearer than that middle it is never past the further one: so
it is in where the two are told apart, and else as both are. -/
def beadSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (outer : Bool) (out far n x m t : σ) : σ :=
  let off := if outer then out else -out
  if m = -1 then 1
  else if off = 0 ∧ t = 0 then 0
  else if off = 0 ∨ off = -1 then 1
  else if far = 1 then -1
  else if far = 0 then (if m = 0 then 0 else -1)
  else if n = 1 then (if x = 1 then -1 else 1) else n

/-- -1 within the surface's solid, 1 out of it, 0 on the surface. -/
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
  -- (As a cubic cylinder: nothing of the cubic is where it is drawn behind `o`.)
  | lathe c a o g k b =>
    let (x, y, r2, xr, x0) := lathed a o g k b (p - V3.of c)
    if spunSide xr.sign x0.sign (x0 * x0 - xr * xr * r2).sign < (0 : Int) then 1 else spunSide x.sign y.sign v
  -- (Nothing of the curve is behind `c`, but its polynomial may be zero at one place there.)
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

/-- The same of a point moved by as little as one likes. -/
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
  -- (As a cubic cylinder: nothing of the cubic is where it is drawn behind `o`.)
  | lathe c a o g k b =>
    let (x, y, r2, xr, x0) := lathed a o g k b (p - V3.of c)
    if spunSide xr.sign x0.sign (x0 * x0 - xr * xr * r2).sign < (0 : Int) then 1 else spunSide x.sign y.sign v
  -- (Nothing of the curve is behind `c`, but its polynomial may be zero at one place there.)
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

def along (p d e : P3) : V3 Jet := ⟨⟨p.x, d.x, e.x⟩, ⟨p.y, d.y, e.y⟩, ⟨p.z, d.z, e.z⟩⟩

/-- How far a place is out of the ellipse about `c`, `1` as far as that is from its middle, squared. -/
def outOf (c u w : P3) (p : V3 α) : α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot (p - V3.of c)
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot (p - V3.of c)
  x * x + y * y - Arith.of 1

/-- The way out of the surface at a point of it, of any length. -/
def grad (s : Surf) (p : P3) : P3 :=
  let o := vec 0 0 0
  let of := fun d => (s.poly (along p d o)).c1
  let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
  match s with
  | torus _ _ R _ => if R.sign < 0 then -g else g
  | spun c a q => let p : Surd := (turning a q (V3.of (p - c))).1; if p.sign > 0 then -g else g
  | lathe c a o v w b => let p : Surd := (lathed a o v w b (V3.of (p - c))).1; if p.sign > 0 then -g else g
  | husk _ _ _ _ _ s => if s.sign < 0 then -g else g
  | bead c u w a outer =>
    let x := outOf c u w (along p o o)
    -- (There it only touches the ellipse's wall, and its polynomial is that twice.)
    if (a.dot (p - c)).isZero && x.c0.isZero then
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      if outer then -g else g
    else g
  | eave c u w a =>
    let z : Int := (a.dot (p - c)).sign
    if z = 0 then
      -- (There its two halves cross, so its polynomial has no slope: the ellipse's way out, and as steep as it rises.)
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      match (g.dot g * u.dot u).root? with
      | some r => g + a.smul (r / a.dot a)
      | none => o
    else if z > 0 then -g else g
  | plate c u w s => let out : Int := (plated u w s (p - V3.of c)).1.2.1.sign; if out ≤ 0 then -g else g
  | _ => g

/-- A step from `p`, on the surface, along `d`, tangent to it, kept on it to second order. -/
def step (s : Surf) (p d : P3) : V3 Jet :=
  let g := s.grad p
  let o := vec 0 0 0
  let bend := match s with
    | bead c u w a outer =>
      if (a.dot (p - c)).isZero && (outOf c u w (along p o o)).c0.isZero then
        -- (As the ellipse does along it, and as the ball does up and down.)
        let t := g.cross a
        let k := d.dot t / t.dot t
        let round := (outOf c u w (along p t o)).c2 * (k * k)
        match (g.dot g * a.dot a).root? with
        | some r => (if outer then -round else round) + r * (a.dot d * a.dot d) / (2 * (a.dot a * a.dot a))
        | none => 0
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    | eave c u w a =>
      if (a.dot (p - c)).isZero then
        -- (It bends as the ellipse does, by how far `d` goes along that.)
        let t := g.cross a
        let k := d.dot t / t.dot t
        (outOf c u w (along p t o)).c2 * (k * k)
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    -- (A polynomial that falls on the way out bends the other way.)
    | _ => (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
  along p d (g.smul (-(bend / g.dot g)))

/-- The same surface, and whether it faces the other way. -/
def same (s t : Surf) : Option Bool :=
  match s, t with
  | plane n d, plane m e =>
    if n.along m && (m.smul d - n.smul e).isZero then some (decide ((n.dot m).sign < 0)) else none
  | sphere c r, sphere c' r' => if c == c' && r == r' then some false else none
  | cyl c a r, cyl c' a' r' =>
    if a.along a' && a.parallel (c - c') && r == r' then some false else none
  | cone c a k, cone c' a' k' =>
    if c == c' && a.parallel a' && (a.dot a').sign > 0 && k == k' then some false else none
  | torus c a R r, torus c' a' R' r' =>
    if c == c' && a.along a' && R == R' && r == r' then some false else none
  | quad c a p q s, quad c' a' p' q' s' =>
    if c == c' && a == a' && p == p' && q == q' && s == s' then some false else none
  | tube c u w, tube c' u' w' =>
    let one := fun (a b : P3) => a == b || a == -b
    if ((c - c').dot u).isZero && ((c - c').dot w).isZero && (one u u' && one w w' || one u w' && one w u')
    then some false else none
  | spun c a q, spun c' a' q' =>
    if a.along a' && a.parallel (c - c') then q.same (q'.along (a.dot a' / a'.dot a') (a.dot (c' - c) / a.dot a)) else none
  | bead c u w a outer, bead c' u' w' a' outer' =>
    if c == c' && u == u' && w == w' && (a == a' || a == -a') && outer == outer' then some false else none
  | egg .., egg .. | lathe .., lathe .. | saddle .., saddle .. | trough .., trough .. | wall .., wall .. | horn .., horn .. | husk .., husk .. | plate .., plate .. | eave .., eave .. => if s == t then some false else none
  | _, _ => none

def kind : Surf → String
  | plane .. => "plane" | sphere .. => "sphere" | cyl .. => "cylinder"
  | cone .. => "cone" | torus .. => "torus" | quad .. => "quadric" | tube .. => "elliptic cylinder" | trough .. => "parabolic cylinder" | wall .. => "cubic cylinder" | horn .. => "oblique cone"
  | egg .. => "ellipsoid" | saddle .. => "saddle"
  | husk .. => "parallel of an ellipse" | plate .. => "parallel of an elliptic plate" | eave .. => "slope round an ellipse" | bead .. => "round along an ellipse"
  | spun .. => "turned conic" | lathe .. => "turned cubic"

end Surf

/-- Whether all of some enclosures are within the surface's solid or out of it, where that is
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
  | .lathe c a o g k b =>
    -- (`p ρ + q` surely below zero, or above.)
    let below := fun (p q v : Iv) => p.hi < 0 && (v.hi < 0 || q.hi < 0) || v.lo > 0 && q.hi < 0
    let above := fun (p q v : Iv) => p.lo > 0 && (v.hi < 0 || q.lo > 0) || v.lo > 0 && q.lo > 0
    let (p, q, r2, xr, x0) := Surf.lathed a o g k b (p - V3.of c)
    let x := x0 * x0 - xr * xr * r2
    if below xr x0 x || above p q v then some false else if above xr x0 x && below p q v then some true else none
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

/-- A box with its sides along the axes. -/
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
/-- In two across its longest side. -/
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
planes, `n · x ≤ d` each, as `Place.half` writes them and no two with one `n`. -/
structure Place where
  box : Option Box
  planes : List (P3 × Surd)
deriving BEq, Repr, Inhabited

/-- `n · x ≤ d` in the one way it is written: the first of `n` that is not zero is 1 or -1. Those that face
one way have then one `n`, and those that face each other `n` and `-n`. -/
def Place.half (n : P3) (d : Surd) : P3 × Surd := let k := n.lead.abs.inv; (n.smul k, d * k)

/-- A surface with its normal or its axis as short as may be: what is worked out of it grows no longer than it
must. -/
def Surf.short : Surf → Surf
  | .plane n d => let (n, d) := Place.half n d; .plane n d
  | .cyl c a r2 => .cyl c (a.smul a.lead.abs.inv) r2
  | .cone c a k2 => .cone c (a.smul a.lead.abs.inv) k2
  | .torus c a R r => .torus c (a.smul a.lead.abs.inv) R r
  | s => s

/-- What is in both; none where that is nothing. -/
def Place.meet (a b : Place) : Option Place :=
  -- (Of two that face one way the tighter.)
  let narrow := fun (l : List (P3 × Surd)) (n, d) =>
    if l.any (·.1 == n) then l.map fun (m, e) => (m, if m == n && d != e && (d - e).sign < 0 then d else e) else (n, d) :: l
  let planes := b.planes.foldl narrow a.planes
  match a.box, b.box with
  | some x, some y => (x.meet y).map fun z => ⟨some z, planes⟩
  | x, y => some ⟨x.or y, planes⟩

/-- Whether it has no thickness: nothing in a box, or two planes that face each other at one
place. A curve that two surfaces cross in there lies in that plane, and is found as the plane's
own crossing with either; or they share single points. -/
def Place.flat (a : Place) : Bool :=
  (match a.box with
    | some x => x.lo.1 = x.hi.1 || x.lo.2.1 = x.hi.2.1 || x.lo.2.2 = x.hi.2.2
    | none => false) ||
  a.planes.any fun (n, d) => let back := -n; a.planes.any fun (m, e) => m == back && (d + e).sign ≤ 0

/-- Whether its box is shown to lie past one of its planes altogether: then nothing is in it. -/
def Place.bare (a : Place) : Bool :=
  a.box.any fun b => a.planes.any fun (n, d) => decide ((0 : Rat) < ((Surf.plane n d).poly b.ivs).lo)

/-- A surface in words, for a reason. -/
def Surf.told : Surf → String
  | .plane n d => s!"a plane ({n} · x = {d})"
  | .sphere c r2 => s!"a sphere (about {c}, r² = {r2})"
  | .cyl c a r2 => s!"a cylinder (about {c} along {a}, r² = {r2})"
  | .cone c a k2 => s!"a cone (from {c} along {a}, tan² = {k2})"
  | .torus c a R r => s!"a torus (about {c} along {a}, {R} and {r})"
  | s => s!"a {s.kind}"

/-- Whether some lines of a plane, `x a + y b ≤ d` each, leave room between them: a point strictly
within all. One of the two is eliminated by pairs, and then the other. -/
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

/-- Whether a place holds an open part of a plane. Where it does not, a curve of the plane there
is part of another of the place's own lines. -/
def Place.opens (a : Place) (n : P3) (d : Surd) : Bool :=
  let x := n.cross (vec 1 0 0)
  let y := n.cross (vec 0 1 0)
  let u := if (x.dot x - y.dot y).sign ≥ 0 then x else y
  let w := n.cross u
  let o := n.smul (d / n.dot n)
  roomy ((a.planes.filter fun (m, _) => !m.parallel n).map fun (m, e) => (m.dot u, m.dot w, e - m.dot o))

end LeanKernel
