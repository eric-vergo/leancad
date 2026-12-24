import LeanKernel.Along

/-!
# Intersection curves on a torus

In this file we represent exactly the intersection curve of a ring torus with a plane that is not perpendicular to its
axis, or with a circular cylinder, a cone or a sphere whose axis is parallel to the torus's. Round the tube, at the angle
`θ` from its outside, a point of the torus is at the distance `ρ = R + r cos θ` from the axis and at `r sin θ` along it.
The other surface then fixes how far the point is across the axis, along the plane's normal or toward the other axis:
that is `A`, a polynomial of degree two at most in the cosine and the sine of the angle. The point is at
`w = ±√(ρ² - A²)` along the third direction. The radicand `ρ² - A²` is a product of factors each linear in the cosine and
the sine, so the angles where the two roots coincide are given by square roots. Where the curve meets a further surface
is given by the roots of a polynomial in the tangent of half the angle, found by `Alg`, as for `Along`.

Two tori of the same size that share a circle round their tubes, in the plane of their axes, are mirror images of each other,
and what else they share is what either shares with the plane that mirrors them. For a point at `q` from the circle's centre, let
`D = |q|² - r²`, let `z` be the part of `q` across the plane of the axes, and `x` its part away from one torus's axis in that
plane. The point is on that torus where `D² + 4 D R (R + x) - 4 R² z² = 0`. With `x'` for the other torus, a point on both has
`4 D R (x - x') = 0`. Either `x = x'`, on the plane that mirrors them, or `D = 0`, and then `z = 0` too, on the circle.

## Main definitions

* `LeanKernel.Tubed`: an intersection curve on a torus, parametrized by the angle round its tube.
* `LeanKernel.tubeOf`: the direction across the axis, the level and the radicand of such a curve.
* `LeanKernel.Surf.tubed`: the intersection curve of a ring torus with a plane, or with a cylinder, a cone or a sphere
  about an axis parallel to its own.
* `LeanKernel.Surf.mirrored`: the circle and the plane that two tori of the same size share so.
* `LeanKernel.Surf.ringed`: the intersection curve of a ring torus with any of these surfaces or its mirror image.
* `LeanKernel.Tubed.meets`: the points where such a curve meets a surface, exactly.
* `LeanKernel.Tubed.at`, `LeanKernel.Tubed.way`: the point and the tangent of a curve at an angle, on either root.
* `LeanKernel.Tubed.backs`: the angles where the two roots of a curve coincide.
* `LeanKernel.Tubed.box`, `LeanKernel.Tubed.boxesAt`: boxes containing a curve or a part of it.
* `LeanKernel.Tubed.piece`: a piece of a curve, smoothly parametrized, for drawing it and writing it out.

## Tags

intersection curve, torus, plane, cylinder, cone, sphere, tube angle, exact roots
-/

namespace LeanKernel

/-- A curve on a torus, parametrized by the angle `θ` round its tube. At the angle `(cos θ, sin θ) = (x, y)` it is at
`c + A n + y f ± √D u`, where `n` and `u` are perpendicular unit vectors across the torus's axis, `f` is along the axis
and as long as the radius of the tube, `A` has the coefficients `mean` of 1, the cosine, the sine, their squares and their
product, and `D` is `κ` times the product of the factors `a + b x + c y`, where `root = (κ, factors)`. -/
structure Tubed where
  c : P3
  n : P3
  u : P3
  f : P3
  mean : Surd × Surd × Surd × Surd × Surd × Surd
  root : Surd × List (Surd × Surd × Surd)
deriving BEq, DecidableEq, Repr, Inhabited

/-- `a.level x y` is `A` at the angle `(x, y)`, together with its derivative with respect to the angle. -/
def Tubed.level (a : Tubed) (x y : Surd) : Surd × Surd :=
  let (n, mx, my, xx, yy, xy) := a.mean
  (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y,
    my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y))

/-- The factor `a + b x + c y` at the angle `(x, y)`, with its derivative and half its second derivative with respect to
the angle. -/
def Tubed.factorAt (l : Surd × Surd × Surd) (x y : Surd) : Jet :=
  let (a, b, c) := l
  ⟨a + b * x + c * y, c * x - b * y, -(b * x + c * y) * Surd.ofRat (1 / 2)⟩

/-- `a.underJet x y` is the radicand `D` at the angle `(x, y)`, with its derivative and half its second derivative with
respect to the angle. -/
def Tubed.underJet (a : Tubed) (x y : Surd) : Jet :=
  a.root.2.foldl (fun acc l => acc * Tubed.factorAt l x y) ⟨a.root.1, 0, 0⟩

/-- `a.under x y` is the radicand of the curve at the angle `(x, y)`, together with its derivative with respect to the
angle. -/
def Tubed.under (a : Tubed) (x y : Surd) : Surd × Surd :=
  let j := a.underJet x y
  (j.c0, j.c1)

/-- `a.at x y high` is the point of the curve at the angle `(x, y)`, on the higher root, or on the lower one when `high`
is false. It is `none` where the curve has no point there. -/
def Tubed.at (a : Tubed) (x y : Surd) (high : Bool) : Option P3 := do
  let w ← (a.under x y).1.root?
  some (a.c + a.n.smul (a.level x y).1 + a.f.smul y + a.u.smul (if high then w else -w))

/-- `a.way x y high` is the tangent of the curve at the angle `(x, y)` on the higher or the lower root, scaled by twice
the root, as `Along.way` gives it: it points counter-clockwise along the higher root and back along the lower one. -/
def Tubed.way (a : Tubed) (x y : Surd) (high : Bool) : Option P3 := do
  let (d, d') := a.under x y
  let w ← d.root?
  let v := (a.n.smul (a.level x y).2 + a.f.smul x).smul (2 * w) + a.u.smul (if high then d' else -d')
  some (if high then v else -v)

/-- `a.wayOn x y high side` is the tangent of the curve at the angle `(x, y)` on a root, as in `Tubed.way`. Where the
roots cross there, it is the tangent on one side of the crossing, as `Along.wayOn` gives it. -/
def Tubed.wayOn (a : Tubed) (x y : Surd) (high : Bool) (side : Option Bool) : Option P3 := do
  let j := a.underJet x y
  let some sd := side | a.way x y high
  if !(j.c0.isZero && j.c1.isZero) then return ← a.way x y high
  -- Here `√D` behaves as `g |θ - θ₀|`, where `g²` is half the second derivative of `D`.
  let g ← j.c2.root?
  let w' := if sd == high then g else -g
  let v := a.n.smul (a.level x y).2 + a.f.smul x + a.u.smul w'
  return if high then v else -v

/-- `Tubed.zerosOf l` is the angles where the factor `l = (a, b, c)`, that is `a + b cos + c sin`, is zero. It is `none`
where they need a square root that is not told exactly. -/
def Tubed.zerosOf (l : Surd × Surd × Surd) : Option (List Turn) := do
  let (a, b, c) := l
  let n := b * b + c * c
  if n.isZero then return []
  let e := n - a * a
  if e.sign < 0 then return []
  -- The point of the line `a + b x + c y = 0` nearest the centre, and the way along the line.
  let (x, y) := (-(a * b) / n, -(a * c) / n)
  if e.isZero then return [(x, y)]
  let s := (← e.root?) / n
  return [(x - c * s, y + b * s), (x + c * s, y - b * s)]

/-- `a.backs` lists the angles where the two roots of the curve coincide: where it turns back from one root to the
other, flagged `false`, and where the two roots cross, flagged `true`. An angle where the radicand is zero and does not
change sign, being negative on both sides, is a point of the curve alone, and is not listed. It is `none` where the
angles are not told exactly, or where the radicand is zero there to a higher order than two. -/
def Tubed.backs (a : Tubed) : Option (List (Turn × Bool)) := do
  let all := (← a.root.2.mapM Tubed.zerosOf).flatten
  let same := fun (x y : Turn) => (x.1 - y.1).isZero && (x.2 - y.2).isZero
  let turns := all.foldl (fun (acc : List Turn) t => if acc.any (same t) then acc else acc ++ [t]) []
  let l ← turns.mapM fun t =>
    let j := a.underJet t.1 t.2
    if !j.c1.isZero then some (some (t, false))
    else if j.c2.isZero then none
    else some (if j.c2.sign > 0 then some (t, true) else none)
  return l.filterMap id

/-- `a.onTurn far` is the point of the curve at the angle given by `t`, the tangent of half the angle from the outside
of the tube, or from its inside when `far` holds, and at offset `w` along `u`, together with the radicand there. -/
def Tubed.onTurn (a : Tubed) (far : Bool) : V3 Wed × Turned :=
  let k : Surd := if far then -1 else 1
  let X : Turned := ⟨Poly.trim [k, 0, -k], 1⟩
  let Y : Turned := ⟨Poly.trim [0, 2 * k], 1⟩
  let of : Surd → Turned := Arith.of
  -- Terms with a zero coefficient are left out, so that the degree does not grow for nothing.
  let sum := fun (n : Surd) (l : List (Surd × Turned)) =>
    l.foldl (fun acc (k, t) => if k.isZero then acc else acc + of k * t) (of n)
  let (n, mx, my, xx, yy, xy) := a.mean
  let A := sum n [(mx, X), (my, Y), (xx, X * X), (yy, Y * Y), (xy, X * Y)]
  let D := a.root.2.foldl (fun acc (p, q, r) => acc * sum p [(q, X), (r, Y)]) (of a.root.1)
  let side := fun (c n f u : Surd) => (⟨[sum c [(n, A), (f, Y)], of u]⟩ : Wed)
  (⟨side a.c.x a.n.x a.f.x a.u.x, side a.c.y a.n.y a.f.y a.u.y, side a.c.z a.n.z a.f.z a.u.z⟩, D)

/-- `a.meets s` lists the points where the curve `a` meets the surface `s`, each once and exactly, as `Along.meets`
gives them, with the angle measured from the outside of the tube. The result is `none` if the curve lies in the
surface. -/
def Tubed.meets (a : Tubed) (s : Surf) : Res (Option (List (Bool × Alg × Option Bool))) :=
  meetsOn a.onTurn false s

/-- `a.boxesAt x y` holds the points of the curve at the angles whose cosine lies in `x` and whose sine lies in `y`: one
box on each root, or none where the radicand is below zero there. -/
def Tubed.boxesAt (a : Tubed) (x y : Iv) : List Box :=
  let of : Surd → Iv := Iv.ofSurd
  let (n, mx, my, xx, yy, xy) := a.mean
  let m := of n + of mx * x + of my * y + of xx * x * x + of yy * y * y + of xy * x * y
  let d := a.root.2.foldl (fun acc (p, q, r) => acc * (of p + of q * x + of r * y)) (of a.root.1)
  if d.hi < 0 then [] else
    let w := Iv.sqrtHi d.hi
    let v := if d.lo > 0 then Iv.sqrtLo d.lo else 0
    [(⟨v, w⟩ : Iv), ⟨-w, -v⟩].map fun w =>
      let p : V3 Iv := V3.of a.c + (V3.of a.n).smul m + (V3.of a.f).smul y + (V3.of a.u).smul w
      ⟨(p.x.lo, p.y.lo, p.z.lo), (p.x.hi, p.y.hi, p.z.hi)⟩

/-- `a.box` is a box that contains the whole curve. -/
def Tubed.box (a : Tubed) : Box :=
  let one : Iv := ⟨-1, 1⟩
  match a.boxesAt one one with
  | b :: rest => rest.foldl Box.join b
  | [] => Box.point a.c

/-- `eighthTan high x y` is a lower bound on the tangent of an eighth of the angle from `x` to `y`, counter-clockwise
when `high` holds and clockwise otherwise, a few times `2⁻¹⁰⁰` below it. From an angle to itself it is a whole turn,
and the bound is `1`. -/
def eighthTan (high : Bool) (x y : Turn) : Rat :=
  let (c, s) := if high then turnFrom x y else turnFrom y x
  if s.isZero && c.sign > 0 then 1 else
    let c := Iv.ofSurd c
    -- At most the cosine of half the angle: positive under half a turn, negative past it.
    let c2 : Rat := match s.sign with
      | 1 => Iv.sqrtHi ((1 + c.hi) / 2)
      | 0 => 0
      | _ => -Iv.sqrtLo (max 0 ((1 + c.lo) / 2))
    -- The sine and the cosine of a quarter of the angle, at most a quarter turn, give the tangent of half that, which
    -- falls as `c2` rises.
    Iv.sqrtLo (max 0 ((1 - c2) / 2)) / (1 + Iv.sqrtHi ((1 + c2) / 2))

/-- `turnBy x high τ` encloses the angle `x` turned by eight times the angle whose tangent is `τ`, counter-clockwise when
`high` holds and clockwise otherwise, each product rounded outward to `Iv.bits` bits. -/
def turnBy (x : Iv × Iv) (high : Bool) (τ : Rat) : Iv × Iv :=
  let mul := fun (a b : Iv) => Iv.mul a b Iv.bits
  let t := if high then τ else -τ
  -- The turn by twice the angle, doubled twice.
  let twice := fun ((c, s) : Iv × Iv) => (mul c c - mul s s, Iv.ofRat 2 * mul c s)
  let (c, s) := twice (twice (Iv.ofRat ((1 - t * t) / (1 + t * t)), Iv.ofRat (2 * t / (1 + t * t))))
  (mul x.1 c - mul x.2 s, mul x.1 s + mul x.2 c)

/-- `a.piece high x y back back'` is the piece of the curve `a` from the angle `x` along the higher or the lower root
to the angle `y`, for drawing it and writing it out: the point at `σ` from `0` at `x` to `1` at `y`, where the angle
from `x` has eight times the arc tangent of `σ` times `eighthTan` of the whole. Where the roots coincide at the start,
as `back` says, or at the end, as `back'` says, the root of the radicand grows as the square root of the angle from
there, so the angle runs from there as the square of the parameter and the point moves smoothly. The point is the middle
of the box `Tubed.boxesAt` gives about it, which is a few times `2⁻⁵⁰` wide where the radicand is near zero and much
narrower elsewhere. It is `none` where the curve is not there. -/
def Tubed.piece (a : Tubed) (high : Bool) (x y : Turn) (back back' : Bool) (σ : Rat) : Option P3 := do
  let g := if back && back' then σ * σ * (3 - 2 * σ) else if back then σ * σ else if back' then σ * (2 - σ) else σ
  let (c, s) := turnBy (Iv.ofSurd x.1, Iv.ofSurd x.2) high (eighthTan high x y * g)
  let b ← (a.boxesAt c s)[if high then 0 else 1]?
  let mid := fun (lo hi : Rat) => Surd.ofRat ((lo + hi) / 2)
  return vec (mid b.lo.1 b.hi.1) (mid b.lo.2.1 b.hi.2.1) (mid b.lo.2.2 b.hi.2.2)

/-- The curve `a` on the torus and the surface `t`, as the boundary is cut from it. On a cone, only the nappe it opens
to bounds anything. -/
def Tubed.branched (a : Tubed) (t : Surf) : Branched where
  backs := a.backs
  one := false
  under := a.under
  point := a.at
  way := a.way
  sheet p := match t with
    | .cone o b _ => decide (((p - o).dot b).sign > 0)
    | _ => true

/-- `towardAxis c k o b t` is, for the torus about `c` along the unit vector `k`, and the surface `t` about the axis
through `o` along `b`, the unit vector across the torus's axis toward that axis, the distance `δ` between the two axes,
and how far along the torus's axis `o` is. -/
def towardAxis (c k o b : P3) (t : Surf) : Res (P3 × Surd × Surd) := do
  if (b.dot b).isZero then refuse .invalid "a surface about no axis" [.surf t]
  unless b.parallel k do
    refuse .unsupported "a crossing with a torus about an axis that is not parallel to its own is not taken round its tube"
  let e := (o - c) - k.smul ((o - c).dot k)
  if e.isZero then refuse .unsupported "a crossing with a torus about its own axis is not taken round its tube"
  let δ ← rootOf "a crossing's frame" (e.dot e)
  return (e.smul δ.inv, δ, (o - c).dot k)

/-- `tubeOf c k R r t` is, for the torus about `c` along the unit vector `k` with radii `R` and `r`, and the surface
`t`, the unit vector across the axis toward the plane's normal or the other surface's axis, the coefficients of the
level across the axis in the cosine and the sine of the angle round the tube, and the radicand: a factor and the
factors linear in the cosine and the sine whose product it is. -/
def tubeOf (c k : P3) (R r : Surd) (t : Surf) :
    Res (P3 × (Surd × Surd × Surd × Surd × Surd × Surd) × Surd × List (Surd × Surd × Surd)) := do
  let of := rootOf "a crossing's frame"
  let toward := fun (o b : P3) => towardAxis c k o b t
  match t with
  | .plane m d => do
    -- There `A = (d - m · c - r sin θ m · k) / |m'|`, where `m'` is the part of `m` across the axis.
    let m' := m - k.smul (m.dot k)
    if m'.isZero then refuse .unsupported "a plane across a torus's axis cuts it in circles"
    let l ← of (m'.dot m')
    let (a0, ay) := ((d - m.dot c) / l, -(r * m.dot k) / l)
    return (m'.smul l.inv, (a0, 0, ay, 0, 0, 0), ((1 : Surd), [(R - a0, r, -ay), (R + a0, r, ay)]))
  | .cyl o b r2 => do
    -- There `A = (ρ² + δ² - r₂) / 2δ`, and `4δ² (ρ² - A²) = -((ρ - δ)² - r₂) ((ρ + δ)² - r₂)`.
    let (e, δ, _) ← toward o b
    let g ← of r2
    let q := (2 * δ).inv
    return (e, ((R * R + δ * δ - r2) * q, 2 * R * r * q, 0, r * r * q, 0, 0),
      (-(q * q), [(R - δ - g, r, 0), (R - δ + g, r, 0), (R + δ - g, r, 0), (R + δ + g, r, 0)]))
  | .cone o b k2 => do
    -- With `z` the height of the apex, `A = (ρ² + δ² - k₂ (r sin θ - z)²) / 2δ`, and the radicand factors as for a
    -- cylinder, with `√k₂ (r sin θ - z)` for the radius.
    let (e, δ, z) ← toward o b
    let g ← of k2
    let q := (2 * δ).inv
    return (e, ((R * R + δ * δ - k2 * z * z) * q, 2 * R * r * q, 2 * k2 * r * z * q, r * r * q, -(k2 * r * r) * q, 0),
      (-(q * q), [(R - δ + g * z, r, -(g * r)), (R - δ - g * z, r, g * r), (R + δ + g * z, r, -(g * r)), (R + δ - g * z, r, g * r)]))
  | .sphere o r2 => do
    -- With `z` the height of the centre, `A = (ρ² + δ² + (r sin θ - z)² - r₂) / 2δ`, which is linear on the circle
    -- `cos² θ + sin² θ = 1`, and the radicand factors into two such terms.
    let (e, δ, z) ← toward o k
    let q := (2 * δ).inv
    let at_ := fun (h : Surd) => (h * h + r * r + z * z - r2, 2 * h * r, -(2 * r * z))
    return (e, ((R * R + r * r + δ * δ + z * z - r2) * q, 2 * R * r * q, -(2 * r * z) * q, 0, 0, 0),
      (-(q * q), [at_ (R - δ), at_ (R + δ)]))
  | _ => refuse .unsupported s!"a torus's crossing with {t.told} is not taken round its tube"

/-- `Surf.mirrored s t` is, for two tori of the same size that share a circle round their tubes in the plane of their axes, the
centre of that circle, the normal of the plane of the axes, and the plane that mirrors one torus into the other. All that
they share besides the circle is on that plane (see the module docstring). -/
def Surf.mirrored (s t : Surf) : Option (P3 × P3 × Surf) := do
  let (.torus c a R r, .torus c' a' R' r') := (s, t) | none
  guard ((R - R').isZero && (r - r').isZero && !a.isZero && !a'.isZero)
  let d := c' - c
  let across := a.cross a'
  let n := if across.isZero then a.cross d else across
  guard (!n.isZero && (n.dot d).isZero)
  -- From each centre, the way within the plane of the axes to the circles round the tube there.
  let out := fun (a : P3) => do let v := a.cross n; some (v.smul (R * (← (rootOf "a torus's way out" (v.dot v)).toOption).inv))
  let e ← out a
  let e' ← out a'
  let (e, e') ← [(e, e'), (e, -e'), (-e, e'), (-e, -e')].find? fun (e, e') => (d + e' - e).isZero
  let m := c + e
  let w := e - e'
  guard !w.isZero
  return (m, n, .plane w (w.dot m))

/-- `Surf.tubed s t` is the intersection curve of the torus `s` and the surface `t`, taken round the tube: `t` is a plane
not perpendicular to the torus's axis, or a circular cylinder, a cone or a sphere whose axis is parallel to the torus's
and does not coincide with it. The torus is a ring, its tube narrower than its centre is far from the axis. -/
def Surf.tubed (s t : Surf) : Res Tubed := do
  let .torus c a R r := s | refuse .unsupported "a crossing with no torus in it is not taken round a tube"
  unless r.sign > 0 && (R - r).sign > 0 do refuse .unsupported "a crossing on a torus that is no ring is not taken round its tube"
  if (a.dot a).isZero then refuse .invalid "a torus with no axis" [.surf s]
  let k := a.smul (← rootOf "a crossing's frame" (a.dot a)).inv
  let (n, mean, root) ← tubeOf c k R r t
  if root.2.any fun (p, q, r) => p.isZero && q.isZero && r.isZero then
    refuse .unsupported "a crossing that lies in a torus all round is not taken round its tube"
  let al : Tubed := ⟨c, n, k.cross n, k.smul r, mean, root⟩
  if al.backs.isNone then refuse .noRoot "where a crossing round a torus's tube turns back is no square root"
  return al

/-- `Surf.ringed s t` is `Surf.tubed s t`, or, where `t` is the mirror image of the torus `s` (`Surf.mirrored`), the curve that
they share besides their circle: that of `s` and the plane that mirrors them. -/
def Surf.ringed (s t : Surf) : Res Tubed := s.tubed (((s.mirrored t).map (·.2.2)).getD t)

end LeanKernel
