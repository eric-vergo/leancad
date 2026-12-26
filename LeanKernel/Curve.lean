import LeanKernel.Trace
import LeanKernel.Alg
import LeanKernel.Along
import LeanKernel.Tubed

/-!
# Intersection curves

In this file we define `Curve`, the intersection curves of surfaces where they are lines and conics, and we compute the
points where a curve meets another surface.

## Main definitions

* `Curve`: a line, a conic, a cubic, the parallel curve of an ellipse, or a traced arc of an intersection.
* `Curve.meets`: where a curve meets a surface.
* `Curve.meetsNear`: where a curve meets a surface, for cases that square roots cannot express.
* `solved`: the real roots of a polynomial as exact numbers.
* `Surf.planesOf`: the planes in which two quadrics intersect.
* `crossings`: the intersection curves of two surfaces.

## Tags

intersection curve, line, circle, ellipse, parabola, hyperbola, conic, quadric, torus
-/

namespace LeanKernel

open scoped Quick

inductive Curve where
  /-- The line `p + t v`. -/
  | line (p v : P3)
  /-- The circle `c + cos θ u + sin θ w`, where `u` and `w` are perpendicular to each other, as long as the radius, and
  counter-clockwise about `a`. -/
  | circle (c a u w : P3) (r2 : Surd)
  /-- The ellipse `c + cos θ u + sin θ w`, with `u` and `w` of any lengths and angle. -/
  | ellipse (c u w : P3)
  /-- The parabola `c + t u + t² w`. With `back`, it is instead the branch `c + t u + t⁻¹ w`, for positive `t`, of the
  hyperbola centred at `c` with asymptotes `u` and `w`. -/
  | bow (c u w : P3) (back : Bool)
  /-- The cubic `c + t² v + (t³ + b t) w`. -/
  | cube (c v w : P3) (b : Surd)
  /-- The parallel curve of the ellipse with semi-axes `u` and `w`, in its plane, offset outward by `s` times `|u|`, the
  longer semi-axis, or inward for negative `s`. Its parameters are those of the ellipse points they lie beside. -/
  | beside (c u w : P3) (s : Surd)
  /-- The intersection curve `a` of the surfaces `s` and `t`, a circular cylinder and a quadric, or a cone and a sphere.
  It runs counter-clockwise along the higher root and back along the lower. -/
  | crossed (s t : Surf) (a : Along)
  /-- The intersection curve `a` of the torus `s` and the surface `t`, taken round the torus's tube. It runs
  counter-clockwise along the higher root and back along the lower. -/
  | tubed (s t : Surf) (a : Tubed)
  /-- An arc of the intersection of two surfaces, where it is none of these. -/
  | traced (g : Arc)
deriving BEq, DecidableEq, Repr, Inhabited

/-- The semi-axes of an ellipse, the longer first, from two conjugate directions `u` and `w` of it. We make the two
directions perpendicular, keeping the orientation. -/
def squared (u w : P3) : Res (P3 × P3) := do
  let longer := fun ((u, w) : P3 × P3) => if (u.dot u - w.dot w).sign < 0 then (w, -u) else (u, w)
  if (u.dot w).isZero then return longer (u, w)
  let (h, d) := (u.dot u - w.dot w, 2 * u.dot w)
  let x := h + (← rootOf "an ellipse's axes" (h * h + d * d))
  let l ← rootOf "an ellipse's axes" (x * x + d * d)
  return longer ((u.smul x + w.smul d).smul l.inv, (w.smul x - u.smul d).smul l.inv)

/-- The profile of a conic of revolution in the half-plane `out` from its axis, where `out` has unit length. It is an
ellipse or a parabola in its own axes, oriented so that it curves around to its left, with `out` to the right and `a`
up. The flag is whether that side is outside the conic. -/
def Surf.profile (c a : P3) (q : Conic) (out : P3) : Res (Curve × Bool) := do
  let at_ := fun (x y : Surd) => out.smul x + a.smul y
  let right := fun (u w : P3) => ((u.cross w).dot (out.cross a)).sign < 0
  let det := 4 * q.xx * q.yy - q.xy * q.xy
  if det.sign > 0 then
    let (x, y) := ((q.xy * q.y - 2 * q.yy * q.x) / det, (q.xy * q.x - 2 * q.xx * q.y) / det)
    let k := -(q.at_ x y / q.xx)
    if k.sign ≤ 0 then refuse .invalid "a turned conic with nothing in it"
    let (r, s) := (← rootOf "a conic's half axis" k, ← rootOf "a conic's half axis" (k / det))
    let (u, w) ← squared (at_ r 0) (at_ (-(q.xy * s)) (2 * q.xx * s))
    return (.ellipse (c + at_ x y) u (if right u w then -w else w), decide (q.xx.sign < 0))
  if det.sign < 0 then refuse .unsupported "a turned hyperbola's section is not done"
  -- The parabola is `m + t v + t² w`, with `t` the coordinate that appears squared.
  let k := if q.xx.isZero then q.x else q.y - q.xy * q.x / (2 * q.xx)
  if k.isZero then refuse .invalid "a turned conic of two lines"
  let (m, v, w) := if q.xx.isZero then (at_ (-(q.o / k)) 0, at_ (-(q.y / k)) 1, at_ (-(q.yy / k)) 0) else
    let lean := fun (x : Surd) => at_ (q.xy * x / (2 * q.xx * k)) (-(x / k))
    (lean q.o, lean q.x + at_ 1 0, lean q.xx)
  if w.isZero then refuse .invalid "a turned conic of two lines"
  -- We measure it from its vertex.
  let t := -(v.dot w / (2 * w.dot w))
  let (m, v) := (m + v.smul t + w.smul (t * t), v + w.smul (2 * t))
  let (x, y) := (m.dot out, m.dot a / a.dot a)
  let way := (2 * q.xx * x + q.xy * y + q.x) * w.dot out + (q.xy * x + 2 * q.yy * y + q.y) * (w.dot a / a.dot a)
  return (.bow (c + m) (if right v w then -v else v) w false, decide (way.sign > 0))

/-- The conic `q` revolved about the axis through `c` along `a`. A conic centred on the axis gives a quadric. -/
def Surf.turned (c a : P3) (q : Conic) : Surf :=
  if q.xy.isZero && q.x.isZero && q.xx.sign > 0 then .quad c a (-(q.o / q.xx)) (-(q.y / q.xx)) (-(q.yy / q.xx)) else .spun c a q

/-- The parallel curve offset from the ellipse with centre `c` and semi-axes `u` and `w` by `s` times `|u|`, the longer
semi-axis. -/
def Curve.aside (c u w : P3) (s : Surd) : Res Curve := do
  if s.isZero then return .ellipse c u w
  if (w.dot w / u.dot u + s).sign < 0 then refuse .invalid "a curve beside an ellipse past where its normals meet"
  return .beside c u w s

/-- An eave's cross-section at height `h`, measured in multiples of its `a`. -/
def Curve.eaveAt (c u w a : P3) (h : Surd) : Res Curve := aside (c + a.smul h) u w (-h)

/-- How far the centre of a bead's sphere lies off its ellipse, relative to `|u|`. -/
def Curve.beadOff (u a : P3) (outer : Bool) : Res Surd := do
  let s ← rootOf "a round's radius" (a.dot a / u.dot u)
  return if outer then s else -s

/-- Whether a point `x` off the ellipse at `t` belongs to the bead. The point must lie on the sphere, and no further out
than the sphere's centre, which is at `s`. -/
def Curve.onBead (s t x : Surd) : Bool :=
  (x * x - 2 * (x * s) + s * s * (t * t)).isZero && (x * s).sign ≥ 0 && ((s - x) * s).sign ≥ 0

/-- The two circular cylinders through an ellipse whose plane is oblique to them. For each we give its direction and the
semi-axes of the curve on it that lies `s` times the longer semi-axis `u` out from the ellipse's points. Those are that
far from them, perpendicular to the ellipse. -/
def Curve.plateRims (u w : P3) (s : Surd) : Res (List (P3 × P3 × P3)) := do
  let (u2, w2) := (u.dot u, w.dot w)
  let d := s * (← rootOf "an ellipse's half axis" u2)
  let r ← rootOf "an ellipse's half axis" w2
  -- We want a direction `m` perpendicular to `w`, of length 1, whose component along `u` is as long as `w`.
  let up := u.cross w
  let k ← rootOf "how an ellipse leans" ((u2 - w2) / (u2 * up.dot up))
  return [k, -k].map fun k =>
    let m := u.smul (r / u2) + up.smul k
    (w.cross m, u + m.smul d, w.smul (1 + d / r))

namespace Curve

/-- The circle with centre `c`, axis `a` and squared radius `r2`, with a frame. We seek its start point perpendicular to
`a`, among the directions available. -/
def mkCircle (c a : P3) (r2 : Surd) : Res Curve := do
  let es := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map a.cross
  let ways := (es ++ es.map a.cross).filter (!·.isZero)
  let len ← rootOf "a circle's axis" (a.dot a)
  let least := fun (root : Surd → Option Surd) => ways.findSome? fun e => (root (r2 / e.dot e)).map e.smul
  match (least Surd.sqrt?).orElse fun _ => least Surd.root? with
  | some u => .ok (.circle c a u ((a.cross u).smul len.inv) r2)
  | none => .error { kind := .noRoot, why := s!"a circle of radius √({r2}) has no exact point in the directions tried" }

/-- A point on a curve, given by `t` along a line, or by a cosine and a sine around a circle. -/
inductive At where
  | t (t : Surd)
  | turn (cos sin : Surd)
  /-- On an intersection curve, at an angle on the higher or the lower root. Where the roots coincide, `side` says on
  which side (`true` for counter-clockwise) the piece that ends there lies. -/
  | on (cos sin : Surd) (high : Bool) (side : Option Bool)
deriving BEq, DecidableEq, Repr, Inhabited

def point : Curve → At → P3
  | line p v, .t t => p + v.smul t
  | circle c _ u w _, .turn x y => c + u.smul x + w.smul y
  | ellipse c u w, .turn x y => c + u.smul x + w.smul y
  | bow c u w back, .t t => c + u.smul t + w.smul (if back then t.inv else t * t)
  | bow c .., _ => c
  | cube c v w b, .t t => c + v.smul (t * t) + w.smul (t * (t * t + b))
  | cube c .., _ => c
  | beside c u w s, .turn x y =>
    -- Where the root is not exact we approximate it, since it is only needed exactly at the ends of the axes.
    let k := w.dot w / u.dot u
    let r2 := x * x + y * y / k
    let r := if y.isZero then x.abs else (r2.root?).getD (Surd.ofRat (Iv.sqrtOfSquare (.ofSurd r2)).hi)
    c + u.smul x + w.smul y + (u.smul x + w.smul (y / k)).smul (s / r)
  | beside c .., _ => c
  | line p _, _ => p
  | circle c .., _ => c
  | ellipse c .., _ => c
  | crossed _ _ a, .on x y high _ => (a.at x y high).getD a.c
  | crossed _ _ a, _ => a.c
  | tubed _ _ a, .on x y high _ => (a.at x y high).getD a.c
  | tubed _ _ a, _ => a.c
  | traced g, .t s => F3.exact (g.at_ (Surd.float s)).1
  | traced g, _ => (g.knots.head?.map (·.1)).getD (vec 0 0 0)

/-- The parameter of `p`, if `p` is on the curve `g`. It is not used for a traced curve. -/
def at? (g : Curve) (p : P3) : Option At :=
  let x : Option At := match g with
    | line o v => some (At.t (v.dot (p - o) / v.dot v))
    -- Its semi-axes need not be perpendicular, so we solve the two equations for the components along them.
    | circle c _ u w _ | ellipse c u w =>
      let (q, uw) := (p - c, u.dot w)
      let det := u.dot u * w.dot w - uw * uw
      some (At.turn ((w.dot w * u.dot q - uw * w.dot q) / det) ((u.dot u * w.dot q - uw * u.dot q) / det))
    -- The component perpendicular to `w` gives `t`.
    | bow c u w _ => let n := (u.cross w).cross w; some (At.t (n.dot (p - c) / n.dot u))
    -- Where it crosses itself, no single `t` gives the point.
    | cube c v w b => let (x, y) := Surf.flat v w (p - c)
      if (x + b).isZero then if x.isZero then some (.t 0) else none else some (.t (y / (x + b)))
    | beside .. | traced _ | crossed .. | tubed .. => none
  -- A cosine and a sine also give a circle's centre, though not those of any angle.
  x.filter fun x => g.point x == p && match x with | .turn c s => c * c + s * s == 1 | .t t => !(g matches .bow _ _ _ true) || t.sign > 0 | .on .. => true

/-- The curve's tangent direction at a point. -/
def way : Curve → At → P3
  | line _ v, _ => v
  | circle _ _ u w _, .turn x y => w.smul x - u.smul y
  | ellipse _ u w, .turn x y => w.smul x - u.smul y
  | beside _ u w _, .turn x y => w.smul x - u.smul y
  | beside _ _ w _, _ => w
  | bow _ u w back, .t t => u + w.smul (if back then -(t * t).inv else 2 * t)
  | cube _ v w b, .t t => v.smul (2 * t) + w.smul (3 * t * t + b)
  | cube _ _ w _, _ => w
  | circle _ a .., _ => a
  | ellipse _ u _, _ => u
  | bow _ u .., _ => u
  | crossed _ _ a, .on x y high side => (a.wayOn x y high side).getD (vec 0 0 0)
  | crossed _ _ a, _ => a.k
  | tubed _ _ a, .on x y high side => (a.wayOn x y high side).getD (vec 0 0 0)
  | tubed _ _ a, _ => a.f
  | traced g, .t s => F3.exact (g.at_ (Surd.float s)).2
  | traced g, _ => (g.knots.head?.map (·.2)).getD (vec 0 0 0)

/-- The curvature vector at `p` of the curve in which the surfaces `s` and `t` cross, where they do not touch there.

A curve on `s` with the unit tangent `d` and the curvature vector `k` has `∇s · k = -d · Hₛ d`, where `Hₛ` holds the second
derivatives of the polynomial of `s`. The same holds on `t`, and `k` is across `d`. -/
def crossingBend (s t : Surf) (p : P3) : Option P3 :=
  -- The gradient of the polynomial itself, whose second derivatives go with it.
  let grad := fun (s : Surf) => let on := fun (d : P3) => (s.onLine p d).c.getD 1 0; vec (on (vec 1 0 0)) (on (vec 0 1 0)) (on (vec 0 0 1))
  let (m, n) := (grad s, grad t)
  let d := m.cross n
  let d2 := d.dot d
  if d2.isZero then none else
    let across := fun (s : Surf) => -(2 * (s.onLine p d).c.getD 2 0 / (d2 * d2))
    some ((n.cross d).smul (across s) + (d.cross m).smul (across t))

/-- The rate of change of a curve's tangent at a point, divided by the tangent's squared length. Its component across the
tangent is the curvature vector, the rate of change of the unit tangent, and only that component is used. It is not
computed for a traced curve or an ellipse's parallel, nor for a crossing where its surfaces touch. -/
def bend : Curve → At → Option P3
  | line .., _ => some (vec 0 0 0)
  | g@(crossed s t _), x@(.on ..) | g@(tubed s t _), x@(.on ..) => crossingBend s t (g.point x)
  | traced _, _ | crossed .., _ | tubed .., _ | beside .., _ => none
  | g, x => match g, x with
    | circle _ _ u w _, .turn x y | ellipse _ u w, .turn x y =>
      let v := w.smul x - u.smul y
      some ((u.smul x + w.smul y).smul (-(v.dot v).inv))
    | bow _ _ w back, .t t =>
      let v := g.way x
      some (w.smul ((if back then 2 * (t * t * t).inv else 2) / v.dot v))
    | cube _ v w _, .t t =>
      let d := g.way x
      some ((v.smul 2 + w.smul (6 * t)).smul (d.dot d).inv)
    | _, _ => none

/-- A closed curve's centre and the two semi-axes that parametrise it. -/
def frame? : Curve → Option (P3 × P3 × P3)
  | line .. | bow .. | cube .. | beside .. | traced _ | crossed .. | tubed .. => none
  | circle c _ u w _ => some (c, u, w)
  | ellipse c u w => some (c, u, w)

/-- Where the tangents of an open conic at two of its points meet. The arc between them lies in the triangle of the
three points, and is the quadratic rational spline on them, with a weight on the middle point whose square is the
number returned. -/
def shoulder (g : Curve) (a b : At) : P3 × Surd := match g, a, b with
  | bow c u w back, .t a, .t b =>
    if back then (c + (u.smul (a * b) + w).smul (2 / (a + b)), (a + b) * (a + b) / (4 * a * b))
    else (c + u.smul ((a + b) / 2) + w.smul (a * b), 1)
  | _, _, _ => (g.point a, 1)

/-- The control points of the segment of the cubic `g` from `a` to `b`. -/
def poles (g : Curve) (a b : Surd) : List P3 :=
  let third := (b - a) * Surd.ofRat (1 / 3)
  let (p, q) := (g.point (.t a), g.point (.t b))
  [p, p + (g.way (.t a)).smul third, q - (g.way (.t b)).smul third, q]

/-- The curve `g`, written as a circle if it is an ellipse whose semi-axes are perpendicular and equally long. -/
def rounded : Curve → Curve
  | ellipse c u w =>
    if (u.dot w).isZero && (u.dot u - w.dot w).isZero then circle c (u.cross w) u w (u.dot u) else ellipse c u w
  | g => g

/-- A canonical form of a curve's point set. Two curves have the same points if their keys are equal. -/
def key : Curve → Option Arc × List Surd :=
  let of := fun (p : P3) => [p.x, p.y, p.z]
  let along := fun (v : P3) => v.smul v.lead.inv
  fun
  | line p v =>
    -- We take its point where the direction's leading coordinate is zero.
    let v := along v
    let at_ := if !v.x.isZero then p.x else if !v.y.isZero then p.y else p.z
    (none, of v ++ of (p - v.smul at_))
  | circle c a _ _ r2 => (none, of c ++ of (along a) ++ [r2])
  -- We use `u uᵀ + w wᵀ`, which is the same for any pair of conjugate semi-axes.
  | ellipse c u w => (none, of c ++ of (u.smul u.x + w.smul w.x) ++ [u.y * u.y + w.y * w.y, u.y * u.z + w.y * w.z, u.z * u.z + w.z * w.z])
  -- We use the asymptote directions at any lengths and in either order, since `t` times a number is another valid `t`.
  -- We also record which branch it is.
  | bow c u w true =>
    let side := (u.smul w.lead.abs + w.smul u.lead.abs).lead.sign
    (none, of c ++ (if side < 0 then -1 else 1) :: of (u.smul w.x + w.smul u.x) ++ [u.y * w.y, u.y * w.z + u.z * w.y, u.z * w.z])
  -- We take it about its vertex, where `u` is perpendicular to `w`.
  | bow c u w false =>
    let t := -(u.dot w / (2 * w.dot w))
    let (c, u, l) := (c + u.smul t + w.smul (t * t), u + w.smul (2 * t), w.lead.abs)
    (none, of c ++ of (w.smul l.inv) ++ of (u.smul (u.x / l)) ++ [u.y * u.y / l, u.y * u.z / l, u.z * u.z / l])
  -- This is the same for `t` scaled by any number.
  | cube c v w b =>
    let l := v.lead.abs
    let w' := w.smul (l * l * l).inv
    (none, of c ++ of (v.smul l.inv) ++ of (w'.smul w.x) ++ [w'.y * w.y, w'.y * w.z, w'.z * w.z, b * l])
  | beside c u w s => (none, of c ++ of (u.smul u.x) ++ of (w.smul w.x) ++ [u.y * u.y, u.y * u.z, w.y * w.y, w.y * w.z, w.z * w.z, s])
  | crossed _ _ a =>
    let (n, mx, my, xx, yy, xy) := a.mean
    let (p, q, r) := a.root.getD (0, 0, 0)
    (none, of a.c ++ of a.k ++ of a.e ++ of a.f ++ [n, mx, my, xx, yy, xy, p, q, r, a.flare.getD 0])
  -- On a cone it is the part on the nappe that the cone opens to, and the opposite cone gives the other part.
  | tubed _ t a =>
    let (n, mx, my, xx, yy, xy) := a.mean
    let opens : Surd := match t with | .cone _ b _ => if (b.dot a.f).sign > 0 then 1 else -1 | _ => 0
    (none, of a.c ++ of a.n ++ of a.u ++ of a.f ++ [n, mx, my, xx, yy, xy, a.root.1, opens] ++ a.root.2.flatMap fun (p, q, r) => [p, q, r])
  | traced g => (some g, [])

def toString : Curve → String
  | line p v => s!"line through {p} along {v}"
  | circle c a _ _ r2 => s!"circle about {c}, axis {a}, radius² {r2}"
  | ellipse c u w => s!"ellipse about {c} by {u} and {w}"
  | bow c u w back => s!"{if back then "hyperbola" else "parabola"} about {c} by {u} and {w}"
  | cube c v w b => s!"cubic about {c} by {v}, {w} and {b}"
  | beside c u w s => s!"parallel, at {s}, of the ellipse about {c} by {u} and {w}"
  | crossed s t _ | tubed s t _ => s!"crossing of {s.told} and {t.told}"
  | traced g => s!"crossing of {g.a.told} and {g.b.told}"
instance : ToString Curve := ⟨toString⟩

/-- The surfaces of an intersection curve with two roots over an angle, with the curve as the boundary is cut from it,
or `none` for any other curve. -/
def branched? : Curve → Option (Surf × Surf × Branched)
  | crossed s t a => some (s, t, a.branched)
  | tubed s t a => some (s, t, a.branched t)
  | _ => none

/-- The point of an intersection curve at the angle `θ` on the root `high`, in floats, for drawing. -/
def _root_.LeanKernel.Along.floatAt (a : Along) (θ : Float) (high : Bool) : F3 :=
  let f := Surd.float
  let (cx, sy) := (θ.cos, θ.sin)
  let (n, mx, my, xx, yy, xy) := a.mean
  let m := f n + f mx * cx + f my * sy + f xx * cx * cx + f yy * sy * sy + f xy * cx * sy
  let w := match a.root with | some (p, q, r) => (max 0 (f p * cx * cx + f q * cx + f r)).sqrt | none => 0
  let z := m + (if high then w else -w)
  let (c, e, fw, k) := (P3.float a.c, P3.float a.e, P3.float a.f, P3.float a.k)
  match a.flare with
  | none => c + e.smul cx + fw.smul sy + k.smul z
  | some h => c + (e.smul cx + fw.smul sy + k.smul (f h)).smul z

/-- A piece of an intersection curve from the vertex `x` to the next, `y`, on one root, in floats: a function on `[0, 1]`,
counter-clockwise along the higher root, smooth up to its ends. Where the roots are one, the root is the square root of
a function with a simple zero there, so it rises as the square root of the angle: we take the angle from there as the
square of the parameter, at that end alone. -/
def _root_.LeanKernel.Along.floatPiece (a : Along) (x y : At) : Option (Float → F3) := do
  let (.on ca sa r m, .on cb sb _ m') := (x, y) | none
  let tau := 4 * Float.acos 0
  let from_ := Float.atan2 (Surd.float sa) (Surd.float ca)
  let d := Float.atan2 (Surd.float sb) (Surd.float cb) - from_
  let d := if r then (if d ≤ 0 then d + tau else d) else (if d ≥ 0 then d - tau else d)
  some fun σ => a.floatAt (from_ + d * match m.isSome, m'.isSome with
    | true, true => σ * σ * (3 - 2 * σ)
    | true, false => σ * σ
    | false, true => σ * (2 - σ)
    | false, false => σ) r

/-- The tightest bounding box of an ellipse. -/
def roundBox (c u w : P3) : Box :=
  let b := Box.point c
  let reach := fun (x y : Surd) =>
    let r := x * x + y * y
    if r.isZero then (0 : Rat) else Iv.sqrtHi (Iv.ofSurd r).hi
  let (x, y, z) := (reach u.x w.x, reach u.y w.y, reach u.z w.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

/-- The tightest bounding box of the disc of radius `r` centred at `c` and perpendicular to `a`. -/
def discBox (c a : P3) (r : Surd) : Box :=
  let b := Box.point c
  let reach := fun (x : Surd) => Iv.sqrtHi (Iv.ofSurd (r * r * (1 - x * x / a.dot a))).hi
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

/-- A bounding box of a whole closed curve. -/
def box? (g : Curve) : Option Box := match g with
  | .crossed _ _ a => some a.box
  | .tubed _ _ a => some a.box
  | .traced g => some g.box
  | .beside c u w s => some ((roundBox c u w).grow (Iv.sqrtOfSquare (.ofSurd (s * s * u.dot u))).hi)
  | _ => g.frame?.map fun (c, u, w) => roundBox c u w

/-- The points on the circle where `a cos + b sin + c = 0`, as a cosine and a sine. -/
def turns (a b c : Surd) : Res (List At) := do
  let n := a * a + b * b
  if n.isZero then return []
  let disc := n - c * c
  let s := disc.sign
  if s < 0 then return []
  let k := n.inv
  let mid := (-(c * a) * k, -(c * b) * k)
  if s = 0 then return [.turn mid.1 mid.2]
  let r := (← rootOf "where a circle meets a surface" disc) * k
  return [.turn (mid.1 - b * r) (mid.2 + a * r), .turn (mid.1 + b * r) (mid.2 - a * r)]

/-- The roots of `a t² + b t + c`. -/
def roots (a b c : Surd) : Res (List Surd) := do
  if a.isZero then return if b.isZero then [] else [-(c / b)]
  let disc := b * b - 4 * a * c
  let s := disc.sign
  if s < 0 then return []
  let k := (2 * a).inv
  if s = 0 then return [-b * k]
  let r ← rootOf "where a line meets a surface" disc
  return [(-b - r) * k, (-b + r) * k]

/-- Every real root of a polynomial, each once, as an exact number. The gcd of the polynomial and its derivative holds
its repeated roots, and the rest are roots of a lower-degree factor. A rational root is recognised as one and divided
out. The number `fuel` is at least the degree. -/
def _root_.LeanKernel.solved : Nat → Poly → Res (List Surd)
  | 0, _ => return []
  | fuel + 1, p => do
    let at_ := fun (i : Nat) => p.c.getD i 0
    if p.isZero then refuse .unsupported "a polynomial that is zero everywhere"
    if p.degree ≤ 2 then return ← roots (at_ 2) (at_ 1) (at_ 0)
    let gcd := fun (p q : Poly) => (Poly.chain p q).getLast?.getD p
    let twice := gcd p p.deriv
    if twice.degree > 0 then
      let once := (p.divMod twice).1
      return (← solved fuel twice) ++ (← solved fuel (once.divMod (gcd once twice)).1)
    -- A polynomial symmetric about the mean of its roots is a quadratic in the squared distance from it.
    let mid := -(at_ (p.degree - 1) / (Surd.ofRat p.degree * at_ p.degree))
    let q := p.c.foldr (fun a (q : Poly) => (q.mul ⟨[mid, 1]⟩).add (.const a)) ⟨[]⟩
    if p.degree = 4 && (q.c.getD 1 0).isZero then
      let squares ← roots (q.c.getD 4 0) (q.c.getD 2 0) (q.c.getD 0 0)
      return (← (squares.filter (·.sign ≥ 0)).mapM fun x => do
        let r ← rootOf "where two surfaces cross" x
        return [mid + r, mid - r]).flatten
    let some l := p.roots | refuse .undecided "the roots of a polynomial were not told apart"
    if l.isEmpty then return []
    match l.findSome? fun x => let r := Surd.ofRat (x.rat 53); if (p.eval r).isZero then some r else none with
    | some r => return r :: (← solved fuel (p.divMod ⟨[-r, 1]⟩).1)
    | none => refuse .unsupported "what is at the roots of a polynomial of more than the second degree"

/-- `turnMeets l backs` is the points `l` where an intersection curve with two roots meets a surface, as `Along.meets`
gives them, with their exact parameters, where `backs` is the angles at which its roots coincide. Where the two roots
coincide the point is that angle itself, and its parameter is the quotient that angle gives. Elsewhere its parameter is a
root (`Num.root`), and the point is given on its root of the curve by a rational angle close to it, with the tangent of
the half angle at most 1. That angle depends on how the root is written, so points of several surfaces are compared
by their parameters, and placed together by `turnPlaces`. -/
def turnMeets (l : List (Bool × Alg × Option Bool)) (backs : List (Turn × Bool)) : List (At × Option (Bool × Num)) :=
  -- A point where the roots coincide and the curve continues is an angle of `backs`. Any other such point is an
  -- isolated point that no piece of the curve passes through, so nothing is cut there.
  l.filterMap fun (far, x, h) =>
    match h with
    | some high =>
      let (c, s) := turnOf far ((x.narrow 53).rat 53)
      some (At.on c s high none, some (far, Num.root x))
    | none =>
      let t := fun ((c, s) : Turn) => if far then -s / (1 - c) else s / (1 + c)
      (backs.find? fun ((c, s), _) => (if far then (1 - c).sign > 0 else (1 + c).sign > 0) && x.cmpAt (t (c, s)) == 0).map
        fun ((c, s), _) => (At.on c s true none, some (far, .quot (t (c, s)) 1))

/-- `turnPlaces backs l` gives the points `l`, where several surfaces meet an intersection curve with two roots, as
`turnMeets` gives them for each, at angles that agree with their parameters: two points with one parameter are at one
angle, and any others are in the order of their parameters, among one another and among the angles `backs`, where the
curve's roots coincide. For that each root is enclosed until no two enclosures meet and none holds another such number, and
its angle is taken within its enclosure. Points too close for that are refused. -/
def turnPlaces (backs : List (Turn × Bool)) (l : List (At × Option (Bool × Num))) : Res (List At) := do
  -- The numbers in the half `far` that are given exactly: the ends of the half and its middle, and the angles `backs`.
  let fixed := fun (far : Bool) => ([-1, 0, 1] : List Surd) ++ backs.filterMap fun ((c, s), _) =>
    if far then (if (1 - c).sign > 0 then some (-s / (1 - c)) else none)
    else if (1 + c).sign > 0 then some (s / (1 + c)) else none
  -- Each root once, and for each point the place of its root among them.
  let (once, which) := l.foldl (init := ((#[] : Array (Bool × Alg)), (#[] : Array (Option Nat)))) fun (once, which) (_, n) =>
    match n with
    | some (far, .root x) =>
      let x := x.narrow 53
      match once.findIdx? fun (far', y) => far == far' && x.cmp y == 0 with
      | some i => (once, which.push (some i))
      | none => (once.push (far, x), which.push (some once.size))
    | _ => (once, which.push none)
  let meets := fun (x y : Alg) => decide (x.lo ≤ y.hi ∧ y.lo ≤ x.hi)
  let rec apart (bits : Nat) : Nat → Array (Bool × Alg) → Res (Array (Bool × Alg))
    | 0, _ => refuse .tooClose "corners of a crossing too close to be told apart"
    | fuel + 1, once => do
      let close := (once.toList.zipIdx).map fun ((far, x), i) =>
        (x.lo ≠ x.hi && (fixed far).any fun c => (Surd.ofRat x.lo - c).sign ≤ 0 && (c - Surd.ofRat x.hi).sign ≤ 0) ||
          (once.toList.zipIdx).any fun ((far', y), j) => i ≠ j && far == far' && meets x y
      if !close.any id then return once
      apart (2 * bits) fuel ((once.toList.zip close).map fun ((far, x), c) => if c then (far, x.narrow (2 * bits)) else (far, x)).toArray
  -- A root that is one of the rational ends or the middle is that number.
  let once := once.map fun (far, x) => (far, (([-1, 0, 1] : List Rat).find? (x.cmpRat · == 0)).elim x Alg.ofRat)
  let once ← apart 53 6 once
  let turns := once.map fun (far, x) => turnOf far (x.rat 53)
  return (l.zip which.toList).map fun ((a, _), i) => match a, i.bind (turns[·]?) with
    | .on _ _ high side, some (c, s) => .on c s high side
    | a, _ => a

/-- The points where the intersection curve `a` meets the surface `s`, with their exact parameters, as `turnMeets`
gives them. -/
def crossedMeets (a : Along) (s : Surf) : Res (Option (List (At × Option (Bool × Num)))) := do
  let some l ← a.meets s | return none
  let some backs := a.backs | refuse .noRoot "where a crossing's roots are one is no square root"
  return some (turnMeets l backs)

/-- The points where the intersection curve `a` on a torus meets the surface `s`, with their exact parameters, as
`turnMeets` gives them. -/
def tubedMeets (a : Tubed) (s : Surf) : Res (Option (List (At × Option (Bool × Num)))) := do
  let some l ← a.meets s | return none
  let some backs := a.backs | refuse .noRoot "where a crossing's roots are one is no square root"
  return some (turnMeets l backs)

/-- Where the curve `g` meets the quadric `s`. It is `none` where the curve lies on the quadric. -/
def meetsSquare (g : Curve) (s : Surf) : Res (Option (List At)) := do
  match g, s with
  | line p v, s =>
    -- A quadric along a line is a quadratic in t, so its jet at 0 is all of it.
    let j := s.poly (Surf.along p v (vec 0 0 0))
    if j.c0.isZero && j.c1.isZero && j.c2.isZero then return none
    let ts ← roots j.c2 j.c1 j.c0
    return some (ts.map .t)
  | circle c _ u w _, s | ellipse c u w, s =>
    -- On the circle it is A + B cos + C sin + D cos² + E cos sin + F sin², which we find from its
    -- values at six points.
    let f := fun (x y : Surd) => s.poly (c + u.smul x + w.smul y)
    let half : Surd := Surd.ofRat (1 / 2)
    let p := f 1 0; let q := f (-1) 0; let m := f 0 1; let n := f 0 (-1)
    let b := (p - q) * half
    let cc := (m - n) * half
    let ad := (p + q) * half       -- A + D
    let af := (m + n) * half       -- A + F
    let e := f 1 1 - f 1 0 - f 0 1 + f 0 0
    let d := ad - af               -- D - F, so it is A + F + B cos + C sin + (D - F) cos² + E cos sin.
    if b.isZero && cc.isZero && d.isZero && e.isZero then
      return if af.isZero then none else some []
    if d.isZero && e.isZero then return some (← turns b cc af)
    -- The sizes of its terms may bound it away from zero all the way around.
    let mid := af + d * half
    if (mid.abs - b.abs - cc.abs - (d.abs + e.abs) * half).sign > 0 then return some []
    let on := fun (xs : List Surd) (place : Surd → Surd → At) =>
      xs.foldlM (init := ([] : List At)) fun acc x => do
        let s2 := 1 - x * x
        if s2.sign < 0 then return acc
        let y ← rootOf "where a circle meets a surface" s2
        return place x y :: (if y.isZero then acc else place x (-y) :: acc)
    if cc.isZero && e.isZero then
      return some (← on (← roots d b af) .turn)
    if b.isZero && e.isZero then
      return some (← on (← roots (-d) cc (af + d)) fun y x => .turn x y)
    if b.isZero && cc.isZero then
      -- We write A + F + (D - F) cos² + E cos sin in terms of twice the angle, and take each point and the one
      -- opposite.
      let twice ← turns (d * half) (e * half) (af + d * half)
      return some (← twice.foldlM (init := ([] : List At)) fun acc at_ => do
        let .turn x y := at_ | return acc
        let co ← rootOf "where an ellipse meets a surface" ((1 + x) * half)
        let si ← rootOf "where an ellipse meets a surface" ((1 - x) * half)
        let si := if y.sign < 0 then -si else si
        return .turn co si :: .turn (-co) (-si) :: acc)
    refuse .unsupported "a curve and a surface that meet in more than two points aslant are not done"
  | bow c u w back, s =>
    let p := s.onBow c u w back
    if p.isZero then return none
    if p.degree > 2 then refuse .noRoot "where a conic meets a surface is no square root"
    let l ← roots (p.c.getD 2 0) (p.c.getD 1 0) (p.c.getD 0 0)
    return some ((if back then l.filter (·.sign > 0) else l).map .t)
  | cube c v w b, s =>
    let p := s.onCube c v w b
    if p.isZero then return none
    return some ((← solved (p.degree + 1) p).map .t)
  | beside c u w s, .plane n d =>
    let axis := u.cross w
    let off := d - n.dot c
    if n.parallel axis then return if off.isZero then none else some []
    let flat := n - axis.smul (n.dot axis / axis.dot axis)
    let (i, j) := (n.dot u, n.dot w)
    let far := (← rootOf "how far an ellipse reaches" (i * i + j * j)) + s * (← rootOf "how far its parallel does" (u.dot u * flat.dot flat))
    if (off.abs - far).sign ≥ 0 then return some []
    refuse .noRoot "where the parallel of an ellipse meets a plane is no square root"
  | beside .., _ => refuse .unsupported "where the parallel of an ellipse meets a surface is not told"
  | crossed _ _ a, s => return (← crossedMeets a s).map (·.map (·.1))
  | tubed _ _ a, s => return (← tubedMeets a s).map (·.map (·.1))
  | traced _, _ => refuse .unsupported "a traced curve"

/-- The knots of a traced curve as floats. -/
def floats : Curve → Array (F3 × F3)
  | traced g => g.floats
  | _ => #[]

/-- Where the curve `g` meets the surface `s`. It is `none` where the curve lies on the surface. -/
def meets (g : Curve) (s : Surf) (knots : Array (F3 × F3) := g.floats) : Res (Option (List At)) := do
  match g, s with
  | line p v, s@(.torus c' a' R r) =>
    if (v.dot a').isZero then
      let (some x, some y) ← levels c' a' R r (a'.dot (p - c')) | return some []
      return some (← both (.line p v) (.cyl c' a' x) (.cyl c' a' y))
    let way := a'.cross v
    if (way.dot (p - c')).isZero then
      -- In a plane containing the axis, the torus is two circles.
      -- The direction away from the axis is the line's own or, where that is along the axis, the direction to the line.
      let b := if way.isZero then p - c' - a'.smul (a'.dot (p - c') / a'.dot a') else way.cross a'
      -- On the axis itself it meets both circles where they intersect.
      if b.isZero then return ← (Curve.line p v).meetsSquare (.sphere c' (r * r - R * R))
      let o := b.smul (R / (← rootOf "a torus's section" (b.dot b)))
      return some (← both (.line p v) (.sphere (c' + o) (r * r)) (.sphere (c' - o) (r * r)))
    -- This has degree four in `t` at most. We solve it where, about the midpoint, only its even powers remain.
    let f := fun (t : Surd) => s.poly (p + v.smul t)
    let (e, f1, f1', f2, f2') := (f 0, f 1, f (-1), f 2, f (-2))
    let a := (f2 + f2' - 4 * (f1 + f1') + 6 * e) / 24
    let c := (f1 + f1' - 2 * e) / 2 - a
    let b := ((f2 - f2') - 2 * (f1 - f1')) / 12
    let d := (f1 - f1') / 2 - b
    -- With t = u + m it is a u⁴ + c' u² + d' u + e'.
    let m := -(b / (4 * a))
    let c' := c + 3 * b * m + 6 * a * m * m
    let d' := d + 2 * c * m + 3 * b * m * m + 4 * a * m * m * m
    let e' := f m
    if !d'.isZero then refuse .noRoot "where a line meets a torus is no square root"
    let l ← (← roots a c' e').mapM fun x => do
      if x.sign < 0 then return []
      if x.isZero then return [At.t m]
      let r ← rootOf "where a line meets a torus" x
      return [At.t (m + r), At.t (m - r)]
    return some l.flatten
  | circle c a u w r2, .torus c' a' R r =>
    -- On the circle it has degree four at most, so zero at nine points means zero all the way around.
    let places : List (Rat × Rat) := [(1, 0), (0, 1), (-1, 0), (0, -1), (3/5, 4/5), (-3/5, 4/5), (3/5, -4/5), (-3/5, -4/5), (4/5, 3/5)]
    if places.all fun (x, y) =>
        ((Surf.torus c' a' R r).poly (c + u.smul (Surd.ofRat x) + w.smul (Surd.ofRat y))).isZero then return none
    let d := c - c'
    if a.parallel a' && d.parallel a' then return some []
    -- In a plane containing the axis, or one perpendicular to it, the torus is two circles.
    if (a.dot a').isZero && (a.dot d).isZero then
      let way := a.cross a'
      let o := way.smul (R / (← rootOf "a torus's section" (way.dot way)))
      return some (← both (.circle c a u w r2) (.sphere (c' + o) (r * r)) (.sphere (c' - o) (r * r)))
    if a.parallel a' then
      let (some p, some q) ← levels c' a' R r (a'.dot d) | return some []
      return some (← both (.circle c a u w r2) (.cyl c' a' p) (.cyl c' a' q))
    refuse .unsupported "a circle aslant to a torus is not done"
  | ellipse .., .torus .. => refuse .unsupported "an ellipse against a torus is not done"
  | beside c u w s, .husk c' u' v' w' _ s' =>
    if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then return if s == s' then none else some []
    refuse .unsupported "where the parallel of an ellipse meets a spheroid's is not told"
  | _, .husk .. => refuse .noRoot "where a curve meets a spheroid's parallel is no square root"
  | beside c u w s, .plate c' u' w' s' =>
    if c == c' && s == s' && (Surf.tube c u w).same (.tube c' u' w') == some false then return none
    refuse .unsupported "where the parallel of an ellipse meets a plate's is not told"
  | ellipse c u w, .plate c' u' w' s' =>
    if c == c' && (← plateRims u' w' s').any (fun (_, x, y) => (Surf.tube c u w).same (.tube c x y) == some false) then return none
    refuse .unsupported "where an ellipse meets a plate's parallel is not told"
  -- Either it lies on it or it lies entirely at another height of it.
  | beside c u w s, .eave c' u' w' a =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if (s + a.dot (c - c') / a.dot a).isZero then none else some []
    refuse .unsupported "where the parallel of an ellipse meets a slope round another is not told"
  | ellipse c u w, .eave c' u' w' a =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then return if (a.dot (c - c')).isZero then none else some []
    refuse .unsupported "where an ellipse meets a slope round another is not told"
  | beside c u w x, .bead c' u' w' a outer =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if onBead (← beadOff u' a outer) (a.dot (c - c') / a.dot a) x then none else some []
    refuse .unsupported "where the parallel of an ellipse meets a round along another is not told"
  | ellipse c u w, .bead c' u' w' a outer =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if onBead (← beadOff u' a outer) (a.dot (c - c') / a.dot a) 0 then none else some []
    refuse .unsupported "where an ellipse meets a round along another is not told"
  | circle c a u _ _, s@(.spun c' a' _) =>
    if a.parallel a' && a.parallel (c - c') then return if s.side (c + u) = 0 then none else some []
    refuse .noRoot "where a circle meets a turned conic about another axis is no square root"
  | _, .spun .. => refuse .noRoot "where a curve meets a turned conic is no square root"
  | circle c a u _ _, s@(.lathe c' a' ..) =>
    if a.parallel a' && a.parallel (c - c') then return if s.side (c + u) = 0 then none else some []
    refuse .unsupported "where a circle meets a turned cubic about another axis is not told"
  | _, .lathe .. => refuse .unsupported "where a curve meets a turned cubic is not told"
  | _, .bead .. => refuse .noRoot "where a curve meets a round along an ellipse is no square root"
  | _, .eave .. => refuse .noRoot "where a curve meets a slope round an ellipse is no square root"
  | _, .plate .. => refuse .noRoot "where a curve meets a plate's parallel is no square root"
  | traced g, s => return (g.meets s knots).map fun l => l.map fun x => .t (Surd.ofRat (floatRat x))
  | g, s => g.meetsSquare s
where
  /-- Where `g` meets either of the surfaces `s` and `t`. -/
  both (g : Curve) (s t : Surf) : Res (List At) := do
    let l ← g.meetsSquare s
    let m ← g.meetsSquare t
    return l.getD [] ++ m.getD []
  /-- The squared radii of a torus's two circles at height `h` along its axis. -/
  levels (_ a : P3) (R r h : Surd) : Res (Option Surd × Option Surd) := do
    let off2 := r * r - h * h / a.dot a
    if off2.sign < 0 then return (none, none)
    let off ← rootOf "a torus at a height" off2
    return (some ((R + off) * (R + off)), some ((R - off) * (R - off)))

/-- `g.meets s knots`, with the exact parameters of the points where they are roots (`turnMeets`), which are the points on
an intersection curve with two roots. -/
def meetsTold (g : Curve) (s : Surf) (knots : Array (F3 × F3) := g.floats) :
    Res (Option (List (At × Option (Bool × Num)))) :=
  match g with
  | crossed _ _ a => crossedMeets a s
  | tubed _ _ a => tubedMeets a s
  | g => return (← g.meets s knots).map (·.map (·, none))

/-- A point as a number. Along a line this is its own parameter. Around a closed curve it is the tangent of half its
angle, measured from the end of `u` or, for the half further from it (`true`), from the opposite end. -/
def At.num : At → Bool × Num
  | .t x => (false, .quot x 1)
  | .turn c s | .on c s _ _ => if c.sign ≥ 0 then (false, .quot s (1 + c)) else (true, .quot (-s) (1 - c))

/-- Where the curve `g` meets the surface `s`, for cases that square roots cannot express. It is `none` where the curve
lies in the surface. How many intersection points a line, circle or ellipse has, and which, are determined exactly
(`Alg`). Each is given as a rational as close as a float at the solid's size, with the exact number (`At.num`). Only a
traced curve is evaluated in floats, and has no exact number. -/
def meetsNear (g : Curve) (s : Surf) (b : Box) : Res (Option (List (At × Option (Bool × Num)))) := do
  let all := fun {α : Type} (p : Poly) (l : Option (List α)) (f : α → At × Option (Bool × Num)) => match l with
    | some l => .ok (some (l.map f))
    | none => if p.isZero then .ok none else .error
        { kind := .undecided, why := s!"where the {g} meets a {s.kind}: its places are not told apart" }
  -- We take enough bits of `t` that a direction whose squared length is at most this places the point that closely.
  let size := max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))
  let bits := fun (way2 : Rat) => 53 + (if size > 0 then (way2 / (size * size)).ceil.toNat.log2 / 2 + 1 else 0)
  let on := fun (bits : Nat) (x : Alg) => let x := x.narrow bits; (At.t (Surd.ofRat (x.rat bits)), some (false, Num.root x))
  match g with
  | .line p v =>
    all (s.onLine p v) (s.meetsLine p v) (on (bits (Iv.ofSurd (v.dot v)).hi))
  | .bow c u w back =>
    -- Within reach of the box, `t⁻¹ w` is no longer than the box plus the distance to it from the centre, and nor is
    -- `t² w`.
    let far := b.join (Box.point c)
    let far := (far.hi.1 - far.lo.1) + (far.hi.2.1 - far.lo.2.1) + (far.hi.2.2 - far.lo.2.2)
    let (u2, w2) := (Iv.ofSurd (u.dot u), Iv.ofSurd (w.dot w))
    let way2 := if back then 2 * (u2.hi + far * far * far * far / w2.lo) else 2 * (u2.hi + 4 * (far * (1 + w2.hi) + u2.hi))
    all (s.onBow c u w back) (s.meetsBow c u w back) (on (bits way2))
  | .cube c v w k =>
    -- Within reach of the box, `t² v` is no longer than the distance to it from `c` over the sine of the angle from
    -- `v` to `w`.
    let far := b.join (Box.point c)
    let far := (far.hi.1 - far.lo.1) + (far.hi.2.1 - far.lo.2.1) + (far.hi.2.2 - far.lo.2.2)
    let n := v.cross w
    let (v2, w2, k2, t2) := (Iv.ofSurd (v.dot v), Iv.ofSurd (w.dot w), Iv.ofSurd (k * k), far * far * (Iv.ofSurd (w.dot w / n.dot n)).hi + 1)
    let p := s.onCube c v w k
    all p p.roots (on (bits (3 * (4 * t2 * v2.hi + 9 * t2 * t2 * w2.hi + k2.hi * w2.hi))))
  | .circle c _ u w _ | .ellipse c u w =>
    -- The point is still exactly on the curve, at an angle whose cosine and sine are rational. The tangent is at most
    -- 1.
    all (s.onRound c u w) (s.meetsRound c u w) fun (far, x) =>
      let x := x.narrow 53
      let t := x.rat 53
      let d := 1 + t * t
      let k : Rat := if far then -1 else 1
      (At.turn (Surd.ofRat (k * (1 - t * t) / d)) (Surd.ofRat (k * (2 * t) / d)), some (far, .root x))
  | .beside .. => refuse .unsupported "where the parallel of an ellipse meets a surface is not told"
  | .crossed _ _ a => crossedMeets a s
  | .tubed _ _ a => tubedMeets a s
  | .traced g => return (g.meets s).map fun l => l.map fun x => (.t (Surd.ofRat (floatRat x)), none)

end Curve

/-- A surface of revolution given by its profile, with `h` along the axis, in lengths of the axis vector, and `ρ` the
distance out. -/
inductive Section where
  | level (h : Surd)
  /-- The profile `ρ² = p + q h + s h²`. -/
  | square (p q s : Surd)
  /-- The circle `(ρ - R)² + a² (h - h₀)² = r²`. -/
  | round (R h r : Surd)
  | conic (q : Conic)
  /-- The cubic `o + t² v + (t³ + b t) w` in `(ρ, h)`. -/
  | cubic (o v w : Surd × Surd) (b : Surd)

/-- A surface's profile about the axis through `c` along `a`, where that is the surface's own axis. -/
def Surf.section? (s : Surf) (c a : P3) : Option Section :=
  let a2 := a.dot a
  let at_ := fun (p : P3) => a.dot (p - c) / a2
  match s with
  | .plane n d => if n.parallel a then some (.level ((d - n.dot c) / n.dot a)) else none
  | .sphere o r2 =>
    if a.parallel (o - c) then
      let h := at_ o
      some (.square (r2 - a2 * h * h) (2 * a2 * h) (-a2))
    else none
  | .cyl o b r2 => if a.parallel b && a.parallel (o - c) then some (.square r2 0 0) else none
  | .cone o b k2 =>
    if a.parallel b && a.parallel (o - c) then
      let h := at_ o
      let m := k2 * a2
      some (.square (m * h * h) (-(2 * m * h)) m)
    else none
  | .torus o b R r =>
    if a.parallel b && a.parallel (o - c) then some (.round R (at_ o) r) else none
  | .quad o b p q s =>
    if a.parallel b && a.parallel (o - c) then
      -- In its own units the height is h' = (h - h₀) k.
      let h := at_ o
      let k := a.dot b / b.dot b
      let q := q * k
      let s := s * k * k
      some (.square (p - q * h + s * h * h) (q - 2 * s * h) s)
    else none
  | .spun o b q => if a.parallel b && a.parallel (o - c) then some (.conic (q.along (a.dot b / b.dot b) (at_ o))) else none
  | .lathe o b p v w k =>
    if a.parallel b && a.parallel (o - c) then
      -- Its own heights are `m h + e`.
      let (m, e) := (a.dot b / b.dot b, b.dot (c - o) / b.dot b)
      some (.cubic (p.1, (p.2 - e) / m) (v.1, v.2 / m) (w.1, w.2 / m) k)
    else none
  | .tube .. | .trough .. | .wall .. | .horn .. | .husk .. | .plate .. | .eave .. | .bead .. | .egg .. | .saddle .. => none

def Surf.axis? : Surf → Option (P3 × P3)
  | .cyl c a _ | .cone c a _ | .torus c a _ _ | .quad c a _ _ _ | .spun c a _ | .lathe c a .. => some (c, a)
  | _ => none

/-- Where two conics meet off the axis. Eliminating `ρ` from both leaves a polynomial that is zero at the heights
where they meet. -/
def Conic.meet (p q : Conic) : Res (List (Surd × Surd)) := do
  let (b, c) := (fun (q : Conic) => Poly.trim [q.x, q.xy], fun (q : Conic) => Poly.trim [q.o, q.y, q.yy])
  let cross := fun (f g f' g' : Poly) => Poly.sub (f.mul g') (f'.mul g)
  let (a, a') := (Poly.const p.xx, Poly.const q.xx)
  let (lin, con, low) := (cross a (b p) a' (b q), cross a (c p) a' (c q), cross (b p) (c p) (b q) (c q))
  let left := if p.xx.isZero && q.xx.isZero then low else (con.mul con).sub (lin.mul low)
  let hs ← solved (left.degree + 1) left
  return (← hs.mapM fun h => do
    let l := lin.eval h
    -- Where `lin` is zero there, we take the roots in `ρ` of a conic that is not constant in `ρ` at that height, and keep
    -- those on the other.
    let (s, t) := if p.xx.isZero && (p.xy * h + p.x).isZero then (q, p) else (p, q)
    let rhos ← if l.isZero then (·.filter fun x => (t.at_ x h).isZero) <$> Curve.roots s.xx (s.xy * h + s.x) (s.at_ 0 h) else pure [-(con.eval h / l)]
    return (rhos.filter (·.sign > 0)).map fun rho => (h, rho * rho)).flatten

/-- A profile as a conic, with `a2` the axis's squared length. -/
def Section.conic? (a2 : Surd) : Section → Option Conic
  | .level _ => none
  | .square p q s => some ⟨1, 0, -s, 0, -q, -p⟩
  | .round R h r => some ⟨1, 0, a2, -(2 * R), -(2 * a2 * h), R * R + a2 * h * h - r * r⟩
  | .conic q => some q
  | .cubic .. => none

/-- `Section.height a2 R h0 r h` gives the two points of the circle `(ρ - R)² + a² (h - h₀)² = r²` at the height `h`. -/
def Section.height (a2 R h0 r h : Surd) : Res (List (Surd × Surd)) := do
  let off2 := r * r - a2 * (h - h0) * (h - h0)
  if off2.sign < 0 then return []
  let off ← rootOf "a ring's section" off2
  let at_ := fun rho => if Surd.sign rho > 0 then [(h, rho * rho)] else []
  return if off.isZero then at_ R else at_ (R + off) ++ at_ (R - off)

/-- `Section.slant a2 m b R h0 r` meets the line `ρ = m h + b` with the circle `(ρ - R)² + a² (h - h₀)² = r²`. -/
def Section.slant (a2 m b R h0 r : Surd) : Res (List (Surd × Surd)) := do
  let d := b - R
  let hs ← Curve.roots (m * m + a2) (2 * (m * d - a2 * h0)) (d * d + a2 * h0 * h0 - r * r)
  return hs.filterMap fun h =>
    let rho := m * h + b
    if rho.sign > 0 then some (h, rho * rho) else none

/-- Where two circles meet, on the line given by the difference of their equations. -/
def Section.rounds (a2 R h r R' h' r' : Surd) : Res (List (Surd × Surd)) := do
  let k := R * R - R' * R' + a2 * (h * h - h' * h') - r * r + r' * r'
  let dR := 2 * (R - R')
  let dh := 2 * a2 * (h - h')
  if dR.isZero then
    if dh.isZero then return [] else Section.height a2 R h r (k / dh)
  else Section.slant a2 (-(dh / dR)) (k / dR) R h r

/-- `Section.across m b q` meets the line `ρ = m h + b` with the conic `q`. -/
def Section.across (m b : Surd) (q : Conic) : Res (List (Surd × Surd)) := do
  let hs ← Curve.roots (q.xx * m * m + q.xy * m + q.yy) (2 * q.xx * m * b + q.xy * b + q.x * m + q.y) (q.at_ b 0)
  return hs.filterMap fun h => let rho := m * h + b; if rho.sign > 0 then some (h, rho * rho) else none

/-- The points where the profiles `s` and `t` meet, each as `h` and `ρ²`. -/
def Section.meet (a2 : Surd) (s t : Section) : Res (Option (List (Surd × Surd))) := do
  let others := do
    let (some p, some q) := (s.conic? a2, t.conic? a2) | return none
    return some (← p.meet q)
  match s, t with
  | .level h, .conic q | .conic q, .level h =>
    return some (((← Curve.roots q.xx (q.xy * h + q.x) (q.at_ 0 h)).filter (·.sign > 0)).map fun rho => (h, rho * rho))
  | .square p m s, .conic q | .conic q, .square p m s =>
    if m.isZero && s.isZero then return some (← Section.across 0 (← rootOf "a cylinder's radius" p) q)
    if s.sign > 0 && (m * m - 4 * p * s).isZero then
      let k ← rootOf "a cone's angle" s
      let b := m / (2 * k)
      return some ((← Section.across k b q) ++ (← Section.across (-k) (-b) q))
    others
  | .level h, .cubic o v w b | .cubic o v w b, .level h =>
    -- The cubic is at height `h` where `o.2 + t² v.2 + (t³ + b t) w.2 = h`.
    let ts ← solved 4 (Poly.trim [o.2 - h, b * w.2, v.2, w.2])
    return some (ts.filterMap fun t =>
      let rho := o.1 + t * t * v.1 + (t * t * t + b * t) * w.1
      if rho.sign > 0 then some (h, rho * rho) else none)
  | .cubic .., _ | _, .cubic .. => return none
  | .conic _, _ | _, .conic _ => others
  | .level _, .level _ => return some []
  | .level h, .square p q s | .square p q s, .level h =>
    let r2 := p + q * h + s * h * h
    return some (if r2.sign > 0 then [(h, r2)] else [])
  | .level h, .round R h0 r | .round R h0 r, .level h => return some (← Section.height a2 R h0 r h)
  | .square p q s, .square p' q' s' =>
    let hs ← Curve.roots (s - s') (q - q') (p - p')
    return some (hs.filterMap fun h =>
      let r2 := p + q * h + s * h * h
      if r2.sign > 0 then some (h, r2) else none)
  | .round R h r, .round R' h' r' => return some (← Section.rounds a2 R h r R' h' r')
  | .square p q s, .round R h0 r | .round R h0 r, .square p q s =>
    if q.isZero && s.isZero then return some (← Section.slant a2 0 (← rootOf "a cylinder's radius" p) R h0 r)
    if s == -a2 then
      -- For a sphere, the circle is centred on the axis itself.
      let h := q / (2 * a2)
      return some (← Section.rounds a2 0 h (← rootOf "a ball's radius" (p + a2 * h * h)) R h0 r)
    if s.sign > 0 && (q * q - 4 * p * s).isZero then
      let m ← rootOf "a cone's angle" s
      let tip := -(q / (2 * s))
      return some ((← Section.slant a2 m (-(m * tip)) R h0 r) ++ (← Section.slant a2 (-m) (m * tip) R h0 r))
    others

/-- The point `p` projected along `a` onto the plane `n · x = d`. For a direction, with `d` zero, this is the
direction in the plane that it projects to. -/
def _root_.LeanKernel.V3.drawn (n : P3) (d : Surd) (a p : P3) : P3 := p - a.smul ((n.dot p - d) / n.dot a)

/-- The intersection line of two planes, if they are not parallel. -/
def planePlane (n : P3) (d : Surd) (m : P3) (e : Surd) : List Curve :=
  let v := n.cross m
  if v.isZero then [] else [.line (((m.cross v).smul d + (v.cross n).smul e).smul (1 / v.dot v)) (v.smul (1 / v.lead.abs))]

/-- The intersection circle of a plane and a sphere, if they do more than touch. -/
def planeSphere (n : P3) (d : Surd) (c : P3) (r2 : Surd) : Res (List Curve) :=
  let s := n.dot c - d
  let off := r2 - s * s / n.dot n
  if off.sign ≤ 0 then .ok [] else (Curve.mkCircle (c - n.smul (s / n.dot n)) n off).map ([·])

/-- A plane through an oblique cone's apex cuts it in the rulings whose ends on its ellipse lie in the plane. A plane
parallel to that ellipse cuts it in a copy of the ellipse, larger or smaller. Other planes are not handled here. -/
def planeHorn (n : P3) (d : Surd) (c u w m : P3) : Res (Option (List Curve)) := do
  let (x, y, z, s) := (n.dot u, n.dot w, n.dot m, d - n.dot c)
  if s.isZero then
    -- The rulings in the plane satisfy `x cos θ + y sin θ + z = 0`.
    let r2 := x * x + y * y
    let off := r2 - z * z
    if off.sign < 0 || r2.isZero then return some []
    let foot := m - (u.smul x + w.smul y).smul (z / r2)
    let k := (← rootOf "a plane's lines on a leaning cone" off) / r2
    let aside := (w.smul x - u.smul y).smul k
    return some (if off.isZero then [.line c foot] else [.line c (foot + aside), .line c (foot - aside)])
  if x.isZero && y.isZero then
    return some (if z.isZero then [] else [.ellipse (c + m.smul (s / z)) (u.smul (s / z)) (w.smul (s / z))])
  if z.isZero then return none
  -- At `p` along `(x, y)` and `q` perpendicular to that, `p² + q² = ((s - r p) / z)²`. This is an ellipse if the plane
  -- tilts less than the cone.
  let r2 := x * x + y * y
  let k := 1 - r2 / (z * z)
  if k.sign ≤ 0 then return none
  let at_ := fun (a b : Surd) => u.smul a + w.smul b - m.smul ((x * a + y * b) / z)
  let far := s / (z * (← rootOf "a plane's ellipse on a leaning cone" r2))
  let mid := -(s / (z * z * k))
  return some [.ellipse (c + m.smul (s / z) + at_ (x * mid) (y * mid)) (at_ (x * far / k) (y * far / k))
    ((at_ (-y * far) (x * far)).smul (← rootOf "a plane's ellipse on a leaning cone" k).inv)]

/-- Where a bead is `p + q t` off its ellipse at a height of `t` times its `a`. -/
def beadMeets (c u w a : P3) (outer : Bool) (p q : Surd) : Res (List Curve) := do
  let s ← Curve.beadOff u a outer
  let l ← Curve.roots (q * q + s * s) (2 * ((p - s) * q)) ((p - s) * (p - s) - s * s)
  (l.filter fun t => Curve.onBead s t (p + q * t)).mapM fun t => Curve.aside (c + a.smul t) u w (p + q * t)

/-- The planes in which two quadrics intersect, if everything they share lies in such planes. Then among all `s - λ t`
there is one that is a pair of planes. There the determinant that decides whether one is a cone, a square in `λ` of
twice the degree, has a double root. -/
def Surf.planesOf (s t : Surf) : Res (Option (List (P3 × Surd))) := do
  let quadric := fun (s : Surf) => s matches .sphere .. | .cyl .. | .cone .. | .quad .. | .tube .. | .trough .. | .horn .. | .egg .. | .saddle ..
  if !(quadric s && quadric t) then return none
  let ways := [vec 1 0 0, vec 0 1 0, vec 0 0 1]
  let half := Surd.ofRat (1 / 2)
  let entry := fun (s : Surf) =>
    let f := fun (p : P3) => s.poly p
    let z := f (vec 0 0 0)
    let one := ways.map fun e => (f e, f (-e))
    ((List.range 4).map fun i => (List.range 4).map fun j =>
      match ways[i]?, ways[j]?, one[i]?, one[j]? with
      | some e, some g, some (x, x'), some (y, _) => if i = j then (x + x') * half - z else (f (e + g) - x - y + z) * half
      | some _, none, some (x, x'), _ | none, some _, _, some (x, x') => (x - x') * half * half
      | _, _, _, _ => z).toArray
  let (m, n) := (entry s, entry t)
  let of := fun (l : Array (List Surd)) (i j : Nat) => ((l.getD i []).getD j 0 : Surd)
  let rec det : Nat → List Nat → Nat → Poly
    | 0, _, _ => .const 1
    | k + 1, cols, row => ((cols.zipIdx.map fun (c, i) =>
        ((⟨[of m row c, -(of n row c)]⟩ : Poly).mul (det k (cols.erase c) (row + 1))).scale (if i % 2 = 0 then 1 else -1)).foldl Poly.add ⟨[]⟩)
  let p := det 4 [0, 1, 2, 3] 0
  if p.isZero then return none
  let .ok l := solved 5 ((Poly.chain p p.deriv).getLast?.getD p) | return none
  l.findSomeM? fun x => do
    let on := fun (i j : Nat) => of m i j - x * of n i j
    let all := List.range 4
    let row := fun (i : Nat) => all.map (on i)
    let planes := fun (l : List (List Surd)) => some (l.filterMap fun r =>
      match r with | [a, b, c, d] => let n := vec a b c; if n.isZero then none else some (n, -d) | _ => none)
    match all.find? fun i => !(on i i).isZero with
    | some i =>
      -- `mᵢᵢ` times it is the square of its row minus the form `rest`, which must also be a square.
      let rest := fun (j k : Nat) => on i j * on i k - on i i * on j k
      match all.find? fun k => !(rest k k).isZero with
      | none => return if all.all fun j => all.all fun k => (rest j k).isZero then planes [row i] else none
      | some k =>
        if !(all.all fun a => all.all fun b => (rest a b * rest k k - rest k a * rest k b).isZero) then return none
        if (rest k k).sign < 0 then return none
        let by_ := (← rootOf "two planes" (rest k k)).inv
        return planes [all.map fun j => on i j + by_ * rest k j, all.map fun j => on i j - by_ * rest k j]
    | none =>
      let some (i, j) := all.findSome? fun i => (all.find? fun j => !(on i j).isZero).map (i, ·) | return none
      return if all.all fun a => all.all fun b => (on i a * on j b + on j a * on i b - on i j * on a b).isZero then planes [row i, row j] else none

/-- The intersection of the plane `n · x = d` with the saddle `c + x u + y v + x y w`. In the saddle's own directions the
plane is `i x + j y + k x y = e`. That is two lines where it reduces to `(k x + j) (k y + i) = 0`, and a hyperbola
otherwise, or, when `k` is zero, a line or a parabola. -/
def planeSaddle (n : P3) (d : Surd) (c u v w : P3) : List Curve :=
  let (i, j, k, e) := (n.dot u, n.dot v, n.dot w, d - n.dot c)
  let x := fun (x : Surd) => Curve.line (c + u.smul x) (v + w.smul x)
  let y := fun (y : Surd) => Curve.line (c + v.smul y) (u + w.smul y)
  let C := k * e + i * j
  if !k.isZero then
    if C.isZero then [x (-(j / k)), y (-(i / k))]
    else
      -- A hyperbola: with `k x + j = t`, `k y + i = C / t`. The branch `o + t U + t⁻¹ W` is for positive `t`, and the
      -- other for negative `t`.
      let o := c - u.smul (j / k) - v.smul (i / k) + w.smul ((C + i * j) / (k * k))
      let U := u.smul (1 / k) - w.smul (i / (k * k))
      let W := v.smul (C / k) - w.smul (j * C / (k * k))
      [.bow o U W true, .bow o (-U) (-W) true]
  else if j.isZero then [x (e / i)]
  else if i.isZero then [y (e / j)]
  -- A parabola: along it `x = t` and `y = (e - i t) / j`, with height `x y`.
  else [.bow (c + v.smul (e / j)) (u - v.smul (i / j) + w.smul (e / j)) (w.smul (-(i / j))) false]

/-- The intersection curves of two different surfaces. It is `none` where they are not all lines, circles and
ellipses, or are not handled here. -/
def crossings (s t : Surf) : Res (Option (List Curve)) := do
  let pair := fun (off2 : Surd) (what : String) (of : Surd → Res Curve) => do
    -- There are two curves, one on either side, where they cut. There is one where they touch, and none where they
    -- miss.
    let sg := off2.sign
    if sg < 0 then return some []
    if sg = 0 then return some [← of 0]
    let r ← rootOf what off2
    return some [← of r, ← of (-r)]
  let line := fun (p v : P3) => (.ok (.line p v) : Res Curve)
  -- We parametrise a plane oblique to a surface of revolution about `a` by its line of steepest slope `g` there.
  let aslant := fun (n : P3) (d : Surd) (s : Surf) (c a : P3) => do
    let short := fun (v : P3) => v.smul v.lead.abs.inv
    let b := short (a.cross n)
    let g := short (n.cross b)
    let q := c - n.smul ((n.dot c - d) / n.dot n)
    let j := s.poly (Surf.along q g (vec 0 0 0))
    let disc := j.c1 * j.c1 - 4 * j.c0 * j.c2
    -- With `x` along `g` and `y` along `b`, the surface is `c₀ + c₁ x + c₂ x² + b² y²`. A cone's other nappe is not
    -- part of it.
    let b2 := b.dot b
    let own := fun (p : P3) => match s with | .cone c a _ => (a.dot (p - c)).sign > 0 | _ => true
    if j.c2.isZero && !j.c1.isZero then
      let o := q - g.smul (j.c0 / j.c1)
      return some (if own o then [.bow o b (g.smul (-(b2 / j.c1))) false] else [])
    if j.c2.sign < 0 && !disc.isZero then
      let o := q + g.smul (-(j.c1 / (2 * j.c2)))
      let e := s.poly o
      -- At `α` along one asymptote and `β` along the other, `α β` is `e / 4 b²`. One root gives both directions.
      let root ← rootOf "a hyperbola's slope" (-(b2 * j.c2))
      let g := g.smul (root / -j.c2)
      let u := g + b; let w := (g - b).smul (e / (4 * b2))
      return some (([(u, w), (-u, -w)].filter fun (u, w) => own (o + u + w)).map fun (u, w) => .bow o u w true)
    if j.c2.sign ≤ 0 then return none
    if disc.sign ≤ 0 then return some []
    let mid := q + g.smul (-(j.c1 / (2 * j.c2)))
    let nappe : Int := match s with
      | .cone c a _ => (a.dot (mid - c)).sign
      | _ => 1
    if nappe < 0 then return some []
    let u := g.smul ((← rootOf "an ellipse's length" disc) / (2 * j.c2))
    let w := b.smul (← rootOf "an ellipse's breadth" (-(s.poly mid) / b.dot b))
    return some [.ellipse mid u w]
  let cylAslant := fun (n : P3) (d : Surd) (c a : P3) (r2 : Surd) => do
    match aslant n d (.cyl c a r2) c a with
    | .ok x => return x
    | .error _ =>
      -- We project any frame of the cylinder itself along it onto the plane.
      let .circle _ _ u w _ ← Curve.mkCircle c a r2 | return none
      return some [.ellipse (V3.drawn n d a c) (V3.drawn n 0 a u) (V3.drawn n 0 a w)]
  let planeCone := fun (n : P3) (d : Surd) (c a : P3) (k2 : Surd) => do
    if !(n.dot c - d).isZero then return ← aslant n d (.cone c a k2) c a
    let b := a.cross n
    let g := a - n.smul (a.dot n / n.dot n)
    let ag := a.dot g
    pair (((1 + k2) * ag * ag / a.dot a - g.dot g) / b.dot b) "a plane's lines on a cone"
      fun off => line c (g + b.smul off)
  let go := fun (s t : Surf) => (do
    match s, t with
    | .plane n d, .plane m e => return some (planePlane n d m e)
    | .plane n d, .sphere c r2 => return some (← planeSphere n d c r2)
    | .plane n d, .cyl c a r2 =>
      if !(n.dot a).isZero then return ← cylAslant n d c a r2
      let n2 := n.dot n
      let s := n.dot c - d
      let foot := c - n.smul (s / n2)
      let b := a.cross n
      pair ((r2 - s * s / n2) / b.dot b) "a plane's lines on a cylinder" fun off =>
        line (foot + b.smul off) a
    | .plane n d, .tube c u w =>
      let a := u.cross w
      if !(n.dot a).isZero then return some [.ellipse (V3.drawn n d a c) (V3.drawn n 0 a u) (V3.drawn n 0 a w)]
      -- We solve n · (c + u cos + w sin) = d.
      let some l ← Curve.meets (.ellipse c u w) (.plane n d) | return none
      return some (l.map fun at_ => .line ((Curve.ellipse c u w).point at_) a)
    | .plane n d, .trough c u w =>
      let a := u.cross w
      if !(n.dot a).isZero then return some [.bow (V3.drawn n d a c) (V3.drawn n 0 a u) (V3.drawn n 0 a w) false]
      let some l ← Curve.meets (.bow c u w false) (.plane n d) | return none
      return some (l.map fun at_ => .line ((Curve.bow c u w false).point at_) a)
    | .plane n d, .wall c v w b =>
      let a := v.cross w
      if !(n.dot a).isZero then return some [.cube (V3.drawn n d a c) (V3.drawn n 0 a v) (V3.drawn n 0 a w) b]
      let some l ← Curve.meets (.cube c v w b) (.plane n d) | return none
      return some (l.map fun at_ => .line ((Curve.cube c v w b).point at_) a)
    | .plane n d, .cone c a k2 => planeCone n d c a k2
    | .plane n d, .horn c u w m => planeHorn n d c u w m
    | .plane n d, .egg c u v w =>
      -- We take the circle on the sphere that is stretched into the ellipsoid, and stretch it the same way.
      let put := fun (p : P3) => u.smul p.x + v.smul p.y + w.smul p.z
      let l := some (← planeSphere (vec (n.dot u) (n.dot v) (n.dot w)) (d - n.dot c) (vec 0 0 0) 1)
      return l.map fun l => l.filterMap fun
        | .circle o _ a b _ => some (.ellipse (c + put o) (put a) (put b))
        | _ => none
    | .plane n d, .saddle c u v w => return some (planeSaddle n d c u v w)
    | .plane n d, .husk c u v w long s =>
      -- It reaches as far along `n` as its spheroid does, plus the offset. A plane that cuts it is not handled here.
      let (i, j, k) := (n.dot u, n.dot v, n.dot w)
      if v.isZero then
        let axis := u.cross w
        if n.parallel axis then return some [.beside (c + axis.smul ((d - n.dot c) / n.dot axis)) u w s]
        if !(n.dot axis).isZero then return none
      let far := (← rootOf "how far a spheroid reaches" (i * i + j * j + k * k)) +
        s * (← rootOf "a spheroid's parallel" (n.dot n * (if long then w.dot w else u.dot u)))
      return if ((d - n.dot c).abs - far).sign ≥ 0 then some [] else none
    | .plane n d, .plate c u w s =>
      let (i, j, off) := (n.dot u, n.dot w, d - n.dot c)
      let far := (← rootOf "how far an ellipse reaches" (i * i + j * j)) + s * (← rootOf "how far a plate does" (u.dot u * n.dot n))
      let beyond := (off.abs - far).sign
      -- The plane of one of its flat sides shares that side with it, and not a curve.
      if beyond = 0 && i.isZero && j.isZero then return none
      if beyond ≥ 0 then return some []
      if !off.isZero then return none
      if i.isZero && j.isZero then return some [.beside c u w s]
      return (← Curve.plateRims u w s).findSome? fun (_, u', w') =>
        if (n.dot u').isZero && (n.dot w').isZero then some [.ellipse c u' w'] else none
    | .plane n d, .eave c u w a =>
      if n.parallel a then return some [← Curve.eaveAt c u w a ((d - n.dot c) / n.dot a)]
      return none
    -- A bead meets a surface lying along the same ellipse, `p + q t` off at a height of `t`, where they meet in a
    -- cross-section.
    | .plane n d, .bead c u w a outer =>
      if !n.parallel a then return none
      let t := (d - n.dot c) / n.dot a
      if (1 - t * t).sign < 0 then return some []
      let s ← Curve.beadOff u a outer
      return some [← Curve.aside (c + a.smul t) u w (s - s * (← rootOf "a round at a height" (1 - t * t)))]
    | .tube c' u' w', .bead c u w a outer =>
      if (Surf.tube c u w).same (.tube c' u' w') == some false then return some (← beadMeets c u w a outer 0 0) else return none
    | .husk c' u' v' w' _ s, .bead c u w a outer =>
      if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then return some (← beadMeets c u w a outer s 0) else return none
    | .eave c' u' w' b, .bead c u w a outer =>
      if (Surf.tube c u w).same (.tube c' u' w') == some false then
        return some (← beadMeets c u w a outer (b.dot (c' - c) / b.dot b) (-(b.dot a / b.dot b)))
      return none
    | .eave c' u' w' b, .eave c u w a =>
      -- Each moves inward as much as it rises, by `-t` and by `p + q t`.
      let (p, q) := (b.dot (c' - c) / b.dot b, -(b.dot a / b.dot b))
      if !((Surf.tube c u w).same (.tube c' u' w') == some false) then return none
      if (1 + q).isZero then return if p.isZero then none else some []
      return some [← Curve.eaveAt c u w a (-(p / (1 + q)))]
    | .bead c' u' w' a' _, .bead c u w a _ =>
      let far := (a.dot (c - c')).abs - a.dot a - (a.dot a').abs
      return if (Surf.tube c u w).same (.tube c' u' w') == some false && far.sign ≥ 0 then some [] else none
    | .tube c' u' w', .eave c u w _ =>
      return if (Surf.tube c u w).same (.tube c' u' w') == some false then some [.ellipse c u w] else none
    | .husk c' u' v' w' _ s, .eave c u w a =>
      if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then return some [← Curve.eaveAt c u w a (-s)]
      return none
    -- A cylinder around a plate's rim only touches it.
    | .cyl c' a r2, .plate c u w s =>
      return (← Curve.plateRims u w s).findSome? fun (b, _, w') =>
        if a.parallel b && a.parallel (c - c') && r2 == w'.dot w' then (Curve.plateRims u w s).toOption.bind fun l =>
          l.findSome? fun (b', u', w') => if b' == b then some [.ellipse c u' w'] else none else none
    | .husk c' u' v' w' _ s', .plate c u w s =>
      return if v'.isZero && s == s' && (Surf.tube c u w).same (.tube c' u' w') == some false then some [.beside c u w s] else none
    -- Parallel surfaces of one spheroid never meet.
    | .quad c a p q s, .husk c' u v w _ _ =>
      return if !v.isZero && q.isZero && c == c' && a.parallel w && p == u.dot u && (s * w.dot w + p * a.dot a).isZero then some [] else none
    | .tube c u w, .husk c' u' v' w' _ _ =>
      return if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then some [] else none
    | .husk c u v w _ s, .husk c' u' v' w' _ s' =>
      if v.isZero && v'.isZero then
        return if (Surf.tube c u w).same (.tube c' u' w') == some false && s != s' then some [] else none
      return if v.isZero == v'.isZero && c == c' && w.parallel w' && w.dot w == w'.dot w' && u.dot u == u'.dot u' && s != s' then some [] else none
    | .plane n d, .quad c a p q s => aslant n d (.quad c a p q s) c a
    | .plane n d, .torus c a R r =>
      if (n.dot a).isZero && (d - n.dot c).isZero then
        let b := a.cross n
        let k ← rootOf "a torus's section" (b.dot b)
        let o := b.smul (R / k)
        return some [← Curve.mkCircle (c + o) n (r * r), ← Curve.mkCircle (c - o) n (r * r)]
      -- The plane tangent to the tube from above on one side of the axis and from below on the
      -- other cuts two circles of radius `R`, the Villarceau circles.
      let n2 := n.dot n
      let a2 := a.dot a
      let na := n.dot a
      -- Parallel to the axis, it may miss or only touch it.
      if na.isZero && ((d - n.dot c) * (d - n.dot c) - n2 * (R + r) * (R + r)).sign ≥ 0 && R.sign > 0 then return some []
      if (d - n.dot c).isZero && (na * na * R * R - n2 * a2 * (R * R - r * r)).isZero && (R - r).sign > 0 then
        let b := (a.cross n)
        let o := b.smul (r / (← rootOf "a torus's section" (b.dot b)))
        return some [← Curve.mkCircle (c + o) n (R * R), ← Curve.mkCircle (c - o) n (R * R)]
      return none
    | .sphere c r2, .sphere c' r2' =>
      let n := c' - c
      if n.isZero then return some []
      return some (← planeSphere (n.smul 2) (r2 - r2' + c'.dot c' - c.dot c) c r2)
    | .cyl c a r2, .cyl c' a' r2' =>
      let w := c' - c
      if !a.parallel a' then return none
      let d := w - a.smul (w.dot a / a.dot a)
      let d2 := d.dot d
      if d2.isZero then return some []
      let s := (d2 + r2 - r2') / (2 * d2)
      let b := a.cross d
      pair ((r2 - s * s * d2) / b.dot b) "two cylinders' lines" fun off =>
        line (c + d.smul s + b.smul off) a
    | .cone c a k2, .cone c' a' k2' =>
      if c != c' then return none
      if k2 != k2' then
        -- With the same apex, they meet in the directions `d` at their half angles to both axes. We take those with `d · a = 1`,
        -- so that `d · d = l`, and find `d` from what `d · a'` is then, as `a` and `a'` and their normal span the space.
        let n := a.cross a'
        if n.isZero then return none
        let (aa, bb, ab, nn) := (a.dot a, a'.dot a', a.dot a', n.dot n)
        let l := (1 + k2) / aa
        let h ← rootOf "two cones' axes" (bb * l / (1 + k2'))
        let (x, y) := ((bb - h * ab) / nn, (h * aa - ab) / nn)
        return ← pair ((l - x - y * h) / nn) "two cones' lines" fun off => line c (a.smul x + a'.smul y + n.smul off)
      -- With the same apex and the same angle, they meet in the plane between their axes.
      let n := a - a'.smul (← rootOf "two cones' axes" (a.dot a / a'.dot a'))
      let b := a.cross n
      let g := a - n.smul (a.dot n / n.dot n)
      let ag := a.dot g
      pair (((1 + k2) * ag * ag / a.dot a - g.dot g) / b.dot b) "two cones' lines"
        fun off => line c (g + b.smul off)
    | .torus c a R r, .torus c' a' R' r' =>
      if a.parallel a' && a.parallel (c - c') && R == R' && r == r' then
        let n := c' - c
        let h2 := r * r - n.dot n * Surd.ofRat (1 / 4)
        pair h2 "two rings' circles" fun off =>
          Curve.mkCircle ((c + c').smul (Surd.ofRat (1 / 2))) a ((R + off) * (R + off))
      else return none
    | _, _ => return none : Res (Option (List Curve)))
  let rank : Surf → Nat
    | .plane .. => 0 | .sphere .. => 1 | .cyl .. => 2 | .cone .. => 3 | .torus .. => 4
    | .quad .. => 5 | .tube .. => 6 | .egg .. => 7 | .saddle .. => 8 | .trough .. => 9 | .horn .. => 10 | .husk .. => 11 | .plate .. => 12 | .eave .. => 13 | .bead .. => 14 | .spun .. => 15 | .wall .. => 16 | .lathe .. => 17
  -- A sphere may lie inside a cylinder or outside it, possibly touching it at one point.
  if let some (o, r2, c, a, q2) := (match s, t with
      | .sphere o r2, .cyl c a q2 | .cyl c a q2, .sphere o r2 => some (o, r2, c, a, q2)
      | _, _ => none) then
    let w := o - c
    let d2 := w.dot w - (w.dot a) * (w.dot a) / a.dot a
    if d2.sign > 0 then
      if let (some r, some q, some d) := (r2.sqrt?, q2.sqrt?, d2.sqrt?) then
        if (q - r - d).sign ≥ 0 || (d - q - r).sign ≥ 0 then return some []
  -- Two surfaces of revolution about the same axis intersect in circles about it.
  match (s.axis?).or t.axis? with
  | some (c, a) =>
    if let some x := s.section? c a then
      if let some y := t.section? c a then
        let some l ← x.meet (a.dot a) y | return none
        let l := l.filter fun (h, _) => [s, t].all fun
          | .cone o b _ => (b.dot (c + a.smul h - o)).sign > 0
          | _ => true
        return some (← l.mapM fun (h, r2) => Curve.mkCircle (c + a.smul h) a r2)
  | none => pure ()
  match s, t with
  | .sphere o r2, .torus c a R r | .torus c a R r, .sphere o r2 =>
    -- A sphere the size of the tube, centred on the tube's centre circle, is tangent all the way around.
    let w := o - c
    if r2 == r * r && (w.dot a).isZero && w.dot w == R * R && (R - r).sign > 0 then
      return some [← Curve.mkCircle o (a.cross w) r2]
    return none
  | _, _ => pure ()
  if let some l ← if rank s ≤ rank t then go s t else go t s then return some l
  let some planes ← s.planesOf t | return none
  let some l := (← planes.mapM fun (n, d) => go (.plane n d) s).mapM id | return none
  -- A cone's other nappe is not part of it.
  return some (l.flatten.filter fun g => g matches .line .. || (t.side (g.point (if g matches .bow .. then .t 1 else .turn 1 0))) = 0)

end LeanKernel
