/-
The curves surfaces cross in, where they are lines and conics, and the points where a curve
meets a further surface.
-/
import LeanKernel.Trace
import LeanKernel.Alg
import LeanKernel.Along
namespace LeanKernel

inductive Curve where
  /-- `p + t v` -/
  | line (p v : P3)
  /-- `c + cos θ u + sin θ w`: `u`, `w` square to each other, as long as the radius, and
  counter-clockwise about `a` -/
  | circle (c a u w : P3) (r2 : Surd)
  /-- `c + cos θ u + sin θ w`, `u` and `w` of any lengths and angle -/
  | ellipse (c u w : P3)
  /-- The parabola `c + t u + t² w`; or, `back`, the one branch `c + t u + t⁻¹ w`, `t` above zero, of the hyperbola with the
  asymptotes `u` and `w` about `c` -/
  | bow (c u w : P3) (back : Bool)
  /-- The cubic `c + t² v + (t³ + b t) w` -/
  | cube (c v w : P3) (b : Surd)
  /-- As far out of the ellipse of the half axes `u` and `w`, in its plane, as `s` times `u`, the longer; or, `s` below zero, in. Its
  places are those of the ellipse they lie beside. -/
  | beside (c u w : P3) (s : Surd)
  /-- What a round cylinder and a surface of the second degree, or a cone and a ball, cross in: `a` it, of `s` and `t`. It goes
  counter-clockwise along the higher root and back along the lower. -/
  | crossed (s t : Surf) (a : Along)
  /-- One of the arcs two surfaces share, where it is none of these. -/
  | traced (g : Arc)
deriving BEq, DecidableEq, Repr, Inhabited

/-- An ellipse's half axes, the longer first: two ways of it taken square to each other, and turned the same way. -/
def squared (u w : P3) : Res (P3 × P3) := do
  let longer := fun ((u, w) : P3 × P3) => if (u.dot u - w.dot w).sign < 0 then (w, -u) else (u, w)
  if (u.dot w).isZero then return longer (u, w)
  let (h, d) := (u.dot u - w.dot w, 2 * u.dot w)
  let x := h + (← rootOf "an ellipse's axes" (h * h + d * d))
  let l ← rootOf "an ellipse's axes" (x * x + d * d)
  return longer ((u.smul x + w.smul d).smul l.inv, (w.smul x - u.smul d).smul l.inv)

/-- A turned conic's section in the half plane `out` from its axis, `out` of length 1: an ellipse or a parabola by its own axes, which goes
with what it bends round to its left, `out` to the right and `a` up. And whether that is what is not in the conic. -/
def Surf.profile (c a : P3) (q : Conic) (out : P3) : Res (Curve × Bool) := do
  let at_ := fun (x y : Surd) => out.smul x + a.smul y
  let right := fun (u w : P3) => ((u.cross w).dot (out.cross a)).sign < 0
  let det := 4 * q.xx * q.yy - q.xy * q.xy
  if det.sign > 0 then
    let (x, y) := ((q.xy * q.y - 2 * q.yy * q.x) / det, (q.xy * q.x - 2 * q.xx * q.y) / det)
    let k := -(q.at_ x y / q.xx)
    if k.sign ≤ 0 then throw "a turned conic with nothing in it"
    let (r, s) := (← rootOf "a conic's half axis" k, ← rootOf "a conic's half axis" (k / det))
    let (u, w) ← squared (at_ r 0) (at_ (-(q.xy * s)) (2 * q.xx * s))
    return (.ellipse (c + at_ x y) u (if right u w then -w else w), decide (q.xx.sign < 0))
  if det.sign < 0 then throw "a turned hyperbola's section is not done"
  -- `m + t v + t² w`, `t` what is squared in it.
  let k := if q.xx.isZero then q.x else q.y - q.xy * q.x / (2 * q.xx)
  if k.isZero then throw "a turned conic of two lines"
  let (m, v, w) := if q.xx.isZero then (at_ (-(q.o / k)) 0, at_ (-(q.y / k)) 1, at_ (-(q.yy / k)) 0) else
    let lean := fun (x : Surd) => at_ (q.xy * x / (2 * q.xx * k)) (-(x / k))
    (lean q.o, lean q.x + at_ 1 0, lean q.xx)
  if w.isZero then throw "a turned conic of two lines"
  -- (From its vertex.)
  let t := -(v.dot w / (2 * w.dot w))
  let (m, v) := (m + v.smul t + w.smul (t * t), v + w.smul (2 * t))
  let (x, y) := (m.dot out, m.dot a / a.dot a)
  let way := (2 * q.xx * x + q.xy * y + q.x) * w.dot out + (q.xy * x + 2 * q.yy * y + q.y) * (w.dot a / a.dot a)
  return (.bow (c + m) (if right v w then -v else v) w false, decide (way.sign > 0))

/-- A conic turned about an axis: one with its middle on that is of the second degree in space. -/
def Surf.turned (c a : P3) (q : Conic) : Surf :=
  if q.xy.isZero && q.x.isZero && q.xx.sign > 0 then .quad c a (-(q.o / q.xx)) (-(q.y / q.xx)) (-(q.yy / q.xx)) else .spun c a q

/-- What is `s` of `u`, the longer half axis, out of an ellipse. -/
def Curve.aside (c u w : P3) (s : Surd) : Res Curve := do
  if s.isZero then return .ellipse c u w
  if (w.dot w / u.dot u + s).sign < 0 then throw "a curve beside an ellipse past where its normals meet"
  return .beside c u w s

/-- What an eave is at a height, in lengths of its `a`. -/
def Curve.eaveAt (c u w a : P3) (h : Surd) : Res Curve := aside (c + a.smul h) u w (-h)

/-- How far off its ellipse the middle of a bead's ball goes, to `u`. -/
def Curve.beadOff (u a : P3) (outer : Bool) : Res Surd := do
  let s ← rootOf "a round's radius" (a.dot a / u.dot u)
  return if outer then s else -s

/-- Whether a place `x` off the ellipse at `t` is one of the bead's own: on the ball, and no further than its middle, `s` off. -/
def Curve.onBead (s t x : Surd) : Bool :=
  (x * x - 2 * (x * s) + s * s * (t * t)).isZero && (x * s).sign ≥ 0 && ((s - x) * s).sign ≥ 0

/-- The two round cylinders on an ellipse, its plane aslant to them: the way along each, and the half axes of what one as far out of it as
`s` times the longer half axis `u` has over the ellipse's points. Those are as far from them, square to the ellipse. -/
def Curve.plateRims (u w : P3) (s : Surd) : Res (List (P3 × P3 × P3)) := do
  let (u2, w2) := (u.dot u, w.dot w)
  let d := s * (← rootOf "an ellipse's half axis" u2)
  let r ← rootOf "an ellipse's half axis" w2
  -- A way square to `w`, of length 1, whose part along `u` is as long as `w`.
  let up := u.cross w
  let k ← rootOf "how an ellipse leans" ((u2 - w2) / (u2 * up.dot up))
  return [k, -k].map fun k =>
    let m := u.smul (r / u2) + up.smul k
    (w.cross m, u + m.smul d, w.smul (1 + d / r))

namespace Curve

/-- A circle with a frame: its start is sought square to `a`, in the directions at hand. -/
def mkCircle (c a : P3) (r2 : Surd) : Res Curve := do
  let es := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map a.cross
  let ways := (es ++ es.map a.cross).filter (!·.isZero)
  let len ← rootOf "a circle's axis" (a.dot a)
  let least := fun (root : Surd → Option Surd) => ways.findSome? fun e => (root (r2 / e.dot e)).map e.smul
  match (least Surd.sqrt?).orElse fun _ => least Surd.root? with
  | some u => .ok (.circle c a u ((a.cross u).smul len.inv) r2)
  | none => .error s!"a circle of radius √({r2}) has no exact point in the directions tried"

/-- A place on a curve: `t` along a line, a cosine and a sine round a circle. -/
inductive At where
  | t (t : Surd)
  | turn (cos sin : Surd)
  /-- On a crossing: at a turn on the higher root or the lower; where they are one, on which side of it (`true` the
  counter-clockwise) the piece is that it ends. -/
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
    -- (Where the root is not told it is taken near: only at the ends of the axes is it asked for exactly.)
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
  | traced g, .t s => F3.exact (g.at_ (Surd.float s)).1
  | traced g, _ => (g.knots.head?.map (·.1)).getD (vec 0 0 0)

/-- Where on it a point is, if it is on it: not asked of one that is followed. -/
def at? (g : Curve) (p : P3) : Option At :=
  let x : Option At := match g with
    | line o v => some (At.t (v.dot (p - o) / v.dot v))
    -- (Its half axes may lean to each other: how much of each the point is, of the two equations of what it has along them.)
    | circle c _ u w _ | ellipse c u w =>
      let (q, uw) := (p - c, u.dot w)
      let det := u.dot u * w.dot w - uw * uw
      some (At.turn ((w.dot w * u.dot q - uw * w.dot q) / det) ((u.dot u * w.dot q - uw * u.dot q) / det))
    -- (What is across `w` tells `t`.)
    | bow c u w _ => let n := (u.cross w).cross w; some (At.t (n.dot (p - c) / n.dot u))
    -- (Where it crosses itself no one `t` tells the place.)
    | cube c v w b => let (x, y) := Surf.flat v w (p - c)
      if (x + b).isZero then if x.isZero then some (.t 0) else none else some (.t (y / (x + b)))
    | beside .. | traced _ | crossed .. => none
  -- (The middle of a circle is told by a cosine and a sine too, but of no angle.)
  x.filter fun x => g.point x == p && match x with | .turn c s => c * c + s * s == 1 | .t t => !(g matches .bow _ _ _ true) || t.sign > 0 | .on .. => true

/-- The way the curve goes at a place. -/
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
  | traced g, .t s => F3.exact (g.at_ (Surd.float s)).2
  | traced g, _ => (g.knots.head?.map (·.2)).getD (vec 0 0 0)

/-- How it bends at a place: the rate of its way, over the way's length squared. Its part across the way is the rate the way's
direction turns at along the curve, and only that part is asked of it. Not told of one followed. -/
def bend : Curve → At → Option P3
  | line .., _ => some (vec 0 0 0)
  | traced _, _ | crossed .., _ | beside .., _ => none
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

/-- A closed curve's centre and the two half axes it goes round by. -/
def frame? : Curve → Option (P3 × P3 × P3)
  | line .. | bow .. | cube .. | beside .. | traced _ | crossed .. => none
  | circle c _ u w _ => some (c, u, w)
  | ellipse c u w => some (c, u, w)

/-- Where the ways of an open conic at two places of it meet: the part between is in the triangle of the three, and is the spline of
the second degree by them, with a weight for that one whose square this is. -/
def shoulder (g : Curve) (a b : At) : P3 × Surd := match g, a, b with
  | bow c u w back, .t a, .t b =>
    if back then (c + (u.smul (a * b) + w).smul (2 / (a + b)), (a + b) * (a + b) / (4 * a * b))
    else (c + u.smul ((a + b) / 2) + w.smul (a * b), 1)
  | _, _, _ => (g.point a, 1)

/-- The poles of a part of a cubic. -/
def poles (g : Curve) (a b : Surd) : List P3 :=
  let third := (b - a) * Surd.ofRat (1 / 3)
  let (p, q) := (g.point (.t a), g.point (.t b))
  [p, p + (g.way (.t a)).smul third, q - (g.way (.t b)).smul third, q]

/-- A curve's points, in the one way they are written: two curves are of the same points if theirs are one. -/
def key : Curve → Option Arc × List Surd :=
  let of := fun (p : P3) => [p.x, p.y, p.z]
  let along := fun (v : P3) => v.smul v.lead.inv
  fun
  | line p v =>
    -- (Its place where what the way leads with is zero.)
    let v := along v
    let at_ := if !v.x.isZero then p.x else if !v.y.isZero then p.y else p.z
    (none, of v ++ of (p - v.smul at_))
  | circle c a _ _ r2 => (none, of c ++ of (along a) ++ [r2])
  -- (`u uᵀ + w wᵀ`, the same for any two half axes of it.)
  | ellipse c u w => (none, of c ++ of (u.smul u.x + w.smul w.x) ++ [u.y * u.y + w.y * w.y, u.y * u.z + w.y * w.z, u.z * u.z + w.z * w.z])
  -- (The asymptotes' ways to any lengths, `t` times a number being one more `t`, and either first; and which branch it is.)
  | bow c u w true =>
    let side := (u.smul w.lead.abs + w.smul u.lead.abs).lead.sign
    (none, of c ++ (if side < 0 then -1 else 1) :: of (u.smul w.x + w.smul u.x) ++ [u.y * w.y, u.y * w.z + u.z * w.y, u.z * w.z])
  -- (About its vertex, where `u` is square to `w`.)
  | bow c u w false =>
    let t := -(u.dot w / (2 * w.dot w))
    let (c, u, l) := (c + u.smul t + w.smul (t * t), u + w.smul (2 * t), w.lead.abs)
    (none, of c ++ of (w.smul l.inv) ++ of (u.smul (u.x / l)) ++ [u.y * u.y / l, u.y * u.z / l, u.z * u.z / l])
  -- (The same for `t` times any number.)
  | cube c v w b =>
    let l := v.lead.abs
    let w' := w.smul (l * l * l).inv
    (none, of c ++ of (v.smul l.inv) ++ of (w'.smul w.x) ++ [w'.y * w.y, w'.y * w.z, w'.z * w.z, b * l])
  | beside c u w s => (none, of c ++ of (u.smul u.x) ++ of (w.smul w.x) ++ [u.y * u.y, u.y * u.z, w.y * w.y, w.y * w.z, w.z * w.z, s])
  | crossed _ _ a =>
    let (n, mx, my, xx, yy, xy) := a.mean
    let (p, q, r) := a.root.getD (0, 0, 0)
    (none, of a.c ++ of a.k ++ of a.e ++ of a.f ++ [n, mx, my, xx, yy, xy, p, q, r, a.flare.getD 0])
  | traced g => (some g, [])

def toString : Curve → String
  | line p v => s!"line through {p} along {v}"
  | circle c a _ _ r2 => s!"circle about {c}, axis {a}, radius² {r2}"
  | ellipse c u w => s!"ellipse about {c} by {u} and {w}"
  | bow c u w back => s!"{if back then "hyperbola" else "parabola"} about {c} by {u} and {w}"
  | cube c v w b => s!"cubic about {c} by {v}, {w} and {b}"
  | beside c u w s => s!"parallel, at {s}, of the ellipse about {c} by {u} and {w}"
  | crossed s t _ => s!"crossing of {s.told} and {t.told}"
  | traced g => s!"crossing of {g.a.told} and {g.b.told}"
instance : ToString Curve := ⟨toString⟩

/-- A point of a crossing at an angle, on a root, in floats: for drawing. -/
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

/-- A piece of a crossing from one corner to the next, on one root, in floats: the angle it sets out at and how far it turns,
counter-clockwise along the higher root. -/
def crossedSweep (x y : At) : Option (Float × Float × Bool) := do
  let (.on ca sa r _, .on cb sb _ _) := (x, y) | none
  let tau := 4 * Float.acos 0
  let from_ := Float.atan2 (Surd.float sa) (Surd.float ca)
  let d := Float.atan2 (Surd.float sb) (Surd.float cb) - from_
  some (from_, (if r then (if d ≤ 0 then d + tau else d) else (if d ≥ 0 then d - tau else d)), r)

/-- The box an ellipse just fits. -/
def roundBox (c u w : P3) : Box :=
  let b := Box.point c
  let reach := fun (x y : Surd) =>
    let r := x * x + y * y
    if r.isZero then (0 : Rat) else Iv.sqrtHi (Iv.ofSurd r).hi
  let (x, y, z) := (reach u.x w.x, reach u.y w.y, reach u.z w.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

/-- The box the disc of radius `r` about `c` and square to `a` just fits. -/
def discBox (c a : P3) (r : Surd) : Box :=
  let b := Box.point c
  let reach := fun (x : Surd) => Iv.sqrtHi (Iv.ofSurd (r * r * (1 - x * x / a.dot a))).hi
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

/-- A box a whole closed curve fits. -/
def box? (g : Curve) : Option Box := match g with
  | .crossed _ _ a => some a.box
  | .traced g => some g.box
  | .beside c u w s => some ((roundBox c u w).grow (Iv.sqrtOfSquare (.ofSurd (s * s * u.dot u))).hi)
  | _ => g.frame?.map fun (c, u, w) => roundBox c u w

/-- Where on the circle `a cos + b sin + c = 0`, the cosine and sine. -/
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

/-- Every real root of a polynomial, each once, as a number: what divides it and its slope is its roots that are more than once, and
those apart from the others are of a lower degree; a fraction is told as one, and divided out. `fuel` is no less than the degree. -/
def _root_.LeanKernel.solved : Nat → Poly → Res (List Surd)
  | 0, _ => return []
  | fuel + 1, p => do
    let at_ := fun (i : Nat) => p.c.getD i 0
    if p.isZero then throw "every number is a root of nothing"
    if p.degree ≤ 2 then return ← roots (at_ 2) (at_ 1) (at_ 0)
    let gcd := fun (p q : Poly) => (Poly.chain p q).getLast?.getD p
    let twice := gcd p p.deriv
    if twice.degree > 0 then
      let once := (p.divMod twice).1
      return (← solved fuel twice) ++ (← solved fuel (once.divMod (gcd once twice)).1)
    -- (One as great either side of the middle of its roots is of the second degree in the square of how far from it.)
    let mid := -(at_ (p.degree - 1) / (Surd.ofRat p.degree * at_ p.degree))
    let q := p.c.foldr (fun a (q : Poly) => (q.mul ⟨[mid, 1]⟩).add (.const a)) ⟨[]⟩
    if p.degree = 4 && (q.c.getD 1 0).isZero then
      let squares ← roots (q.c.getD 4 0) (q.c.getD 2 0) (q.c.getD 0 0)
      return (← (squares.filter (·.sign ≥ 0)).mapM fun x => do
        let r ← rootOf "where two surfaces cross" x
        return [mid + r, mid - r]).flatten
    let some l := p.roots | throw "the roots of a polynomial were not told apart"
    if l.isEmpty then return []
    match l.findSome? fun x => let r := Surd.ofRat (x.rat 53); if (p.eval r).isZero then some r else none with
    | some r => return r :: (← solved fuel (p.divMod ⟨[-r, 1]⟩).1)
    | none => throw "what is at the roots of a polynomial of more than the second degree"

/-- The places where a crossing meets a surface, with the numbers they are: where the two roots are one, the turn itself; else one
of rationals near enough that it is told from the others (as a circle's, the tangent being no more than 1), on its root. -/
def crossedMeets (a : Along) (s : Surf) : Res (Option (List (At × Option (Bool × Num)))) := do
  let some l ← a.meets s | return none
  let some backs := a.backs | throw "where a crossing's roots are one is no square root"
  -- (A place where the roots are one and the crossing goes on is a turn of `backs`; at any other it is that point alone, which
  -- no piece of it passes, so that nothing is cut there.)
  let l := l.filterMap fun (far, x, h) =>
    match h with
    | some high =>
      let (c, s) := turnOf far ((x.narrow 53).rat 53)
      some (At.on c s high none, some (far, Num.root x))
    | none =>
      let t := fun ((c, s) : Turn) => if far then -s / (1 - c) else s / (1 + c)
      (backs.find? fun ((c, s), _) => (if far then (1 - c).sign > 0 else (1 + c).sign > 0) && x.cmpAt (t (c, s)) == 0).map
        fun ((c, s), _) => (At.on c s true none, some (far, Num.root x))
  return some l

/-- Where a curve meets a surface of the second degree: none where it lies on it. -/
def meetsSquare (g : Curve) (s : Surf) : Res (Option (List At)) := do
  match g, s with
  | line p v, s =>
    -- (A quadric along a line is a square in t: its jet at 0 is the whole of it.)
    let j := s.poly (Surf.along p v (vec 0 0 0))
    if j.c0.isZero && j.c1.isZero && j.c2.isZero then return none
    let ts ← roots j.c2 j.c1 j.c0
    return some (ts.map .t)
  | circle c _ u w _, s | ellipse c u w, s =>
    -- On the circle it is A + B cos + C sin + D cos² + E cos sin + F sin²: found from its
    -- values at six places.
    let f := fun (x y : Surd) => s.poly (c + u.smul x + w.smul y)
    let half : Surd := Surd.ofRat (1 / 2)
    let p := f 1 0; let q := f (-1) 0; let m := f 0 1; let n := f 0 (-1)
    let b := (p - q) * half
    let cc := (m - n) * half
    let ad := (p + q) * half       -- A + D
    let af := (m + n) * half       -- A + F
    let e := f 1 1 - f 1 0 - f 0 1 + f 0 0
    let d := ad - af               -- D - F: A + F + B cos + C sin + (D - F) cos² + E cos sin
    if b.isZero && cc.isZero && d.isZero && e.isZero then
      return if af.isZero then none else some []
    if d.isZero && e.isZero then return some (← turns b cc af)
    -- (Clear of zero all round, by the sizes of its parts.)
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
      -- A + F + (D - F) cos² + E cos sin, in twice the angle; each place and the one across.
      let twice ← turns (d * half) (e * half) (af + d * half)
      return some (← twice.foldlM (init := ([] : List At)) fun acc at_ => do
        let .turn x y := at_ | return acc
        let co ← rootOf "where an ellipse meets a surface" ((1 + x) * half)
        let si ← rootOf "where an ellipse meets a surface" ((1 - x) * half)
        let si := if y.sign < 0 then -si else si
        return .turn co si :: .turn (-co) (-si) :: acc)
    throw "a curve and a surface that meet in more than two points aslant are not done"
  | bow c u w back, s =>
    let p := s.onBow c u w back
    if p.isZero then return none
    if p.degree > 2 then throw "where a conic meets a surface is no square root"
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
    throw "where the parallel of an ellipse meets a plane is no square root"
  | beside .., _ => throw "where the parallel of an ellipse meets a surface is not told"
  | crossed _ _ a, s => return (← crossedMeets a s).map (·.map (·.1))
  | traced _, _ => throw "a traced curve"

/-- The knots of a traced one as floats. -/
def floats : Curve → Array (F3 × F3)
  | traced g => g.floats
  | _ => #[]

/-- Where a curve meets a surface: none where it lies on it. -/
def meets (g : Curve) (s : Surf) (knots : Array (F3 × F3) := g.floats) : Res (Option (List At)) := do
  match g, s with
  | line p v, s@(.torus c' a' R r) =>
    if (v.dot a').isZero then
      let (some x, some y) ← levels c' a' R r (a'.dot (p - c')) | return some []
      return some (← both (.line p v) (.cyl c' a' x) (.cyl c' a' y))
    let way := a'.cross v
    if (way.dot (p - c')).isZero then
      -- (In a plane that holds the axis the torus is two circles.)
      -- (Which way out of the axis: the line's own or, where that is along the axis, the way to it.)
      let b := if way.isZero then p - c' - a'.smul (a'.dot (p - c') / a'.dot a') else way.cross a'
      -- (On the axis itself it meets both where they cross.)
      if b.isZero then return ← (Curve.line p v).meetsSquare (.sphere c' (r * r - R * R))
      let o := b.smul (R / (← rootOf "a torus's section" (b.dot b)))
      return some (← both (.line p v) (.sphere (c' + o) (r * r)) (.sphere (c' - o) (r * r)))
    -- Four of `t` at most: found where, about the middle, only its even powers are left.
    let f := fun (t : Surd) => s.poly (p + v.smul t)
    let (e, f1, f1', f2, f2') := (f 0, f 1, f (-1), f 2, f (-2))
    let a := (f2 + f2' - 4 * (f1 + f1') + 6 * e) / 24
    let c := (f1 + f1' - 2 * e) / 2 - a
    let b := ((f2 - f2') - 2 * (f1 - f1')) / 12
    let d := (f1 - f1') / 2 - b
    -- t = u + m: a u⁴ + c' u² + d' u + e'
    let m := -(b / (4 * a))
    let c' := c + 3 * b * m + 6 * a * m * m
    let d' := d + 2 * c * m + 3 * b * m * m + 4 * a * m * m * m
    let e' := f m
    if !d'.isZero then throw "where a line meets a torus is no square root"
    let l ← (← roots a c' e').mapM fun x => do
      if x.sign < 0 then return []
      if x.isZero then return [At.t m]
      let r ← rootOf "where a line meets a torus" x
      return [At.t (m + r), At.t (m - r)]
    return some l.flatten
  | circle c a u w r2, .torus c' a' R r =>
    -- (On the circle it is of the fourth degree at most: zero at nine places, zero all round.)
    let places : List (Rat × Rat) := [(1, 0), (0, 1), (-1, 0), (0, -1), (3/5, 4/5), (-3/5, 4/5), (3/5, -4/5), (-3/5, -4/5), (4/5, 3/5)]
    if places.all fun (x, y) =>
        ((Surf.torus c' a' R r).poly (c + u.smul (Surd.ofRat x) + w.smul (Surd.ofRat y))).isZero then return none
    let d := c - c'
    if a.parallel a' && d.parallel a' then return some []
    -- In a plane that holds the axis, or one square to it, the torus is two circles.
    if (a.dot a').isZero && (a.dot d).isZero then
      let way := a.cross a'
      let o := way.smul (R / (← rootOf "a torus's section" (way.dot way)))
      return some (← both (.circle c a u w r2) (.sphere (c' + o) (r * r)) (.sphere (c' - o) (r * r)))
    if a.parallel a' then
      let (some p, some q) ← levels c' a' R r (a'.dot d) | return some []
      return some (← both (.circle c a u w r2) (.cyl c' a' p) (.cyl c' a' q))
    throw "a circle aslant to a torus is not done"
  | ellipse .., .torus .. => throw "an ellipse against a torus is not done"
  | beside c u w s, .husk c' u' v' w' _ s' =>
    if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then return if s == s' then none else some []
    throw "where the parallel of an ellipse meets a spheroid's is not told"
  | _, .husk .. => throw "where a curve meets a spheroid's parallel is no square root"
  | beside c u w s, .plate c' u' w' s' =>
    if c == c' && s == s' && (Surf.tube c u w).same (.tube c' u' w') == some false then return none
    throw "where the parallel of an ellipse meets a plate's is not told"
  | ellipse c u w, .plate c' u' w' s' =>
    if c == c' && (← plateRims u' w' s').any (fun (_, x, y) => (Surf.tube c u w).same (.tube c x y) == some false) then return none
    throw "where an ellipse meets a plate's parallel is not told"
  -- (Either lies on it or is all over another height of it.)
  | beside c u w s, .eave c' u' w' a =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if (s + a.dot (c - c') / a.dot a).isZero then none else some []
    throw "where the parallel of an ellipse meets a slope round another is not told"
  | ellipse c u w, .eave c' u' w' a =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then return if (a.dot (c - c')).isZero then none else some []
    throw "where an ellipse meets a slope round another is not told"
  | beside c u w x, .bead c' u' w' a outer =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if onBead (← beadOff u' a outer) (a.dot (c - c') / a.dot a) x then none else some []
    throw "where the parallel of an ellipse meets a round along another is not told"
  | ellipse c u w, .bead c' u' w' a outer =>
    if (Surf.tube c u w).same (.tube c' u' w') == some false then
      return if onBead (← beadOff u' a outer) (a.dot (c - c') / a.dot a) 0 then none else some []
    throw "where an ellipse meets a round along another is not told"
  | circle c a u _ _, s@(.spun c' a' _) =>
    if a.parallel a' && a.parallel (c - c') then return if s.side (c + u) = 0 then none else some []
    throw "where a circle meets a turned conic about another axis is no square root"
  | _, .spun .. => throw "where a curve meets a turned conic is no square root"
  | circle c a u _ _, s@(.lathe c' a' ..) =>
    if a.parallel a' && a.parallel (c - c') then return if s.side (c + u) = 0 then none else some []
    throw "where a circle meets a turned cubic about another axis is not told"
  | _, .lathe .. => throw "where a curve meets a turned cubic is not told"
  | _, .bead .. => throw "where a curve meets a round along an ellipse is no square root"
  | _, .eave .. => throw "where a curve meets a slope round an ellipse is no square root"
  | _, .plate .. => throw "where a curve meets a plate's parallel is no square root"
  | traced g, s => return (g.meets s knots).map fun l => l.map fun x => .t (Surd.ofRat (floatRat x))
  | g, s => g.meetsSquare s
where
  /-- Where it meets either of two surfaces. -/
  both (g : Curve) (s t : Surf) : Res (List At) := do
    let l ← g.meetsSquare s
    let m ← g.meetsSquare t
    return l.getD [] ++ m.getD []
  /-- A ring's two circles at `h` along its axis: their radii squared. -/
  levels (_ a : P3) (R r h : Surd) : Res (Option Surd × Option Surd) := do
    let off2 := r * r - h * h / a.dot a
    if off2.sign < 0 then return (none, none)
    let off ← rootOf "a torus at a height" off2
    return (some ((R + off) * (R + off)), some ((R - off) * (R - off)))

/-- A place as a number: along a line its own, and round a closed curve the tangent of half its angle, from the end
of `u` or, for the half that is further from that (`true`), from the other end. -/
def At.num : At → Bool × Num
  | .t x => (false, .quot x 1)
  | .turn c s | .on c s _ _ => if c.sign ≥ 0 then (false, .quot s (1 + c)) else (true, .quot (-s) (1 - c))

/-- Where a curve meets a surface, for where no square root says it; none where it lies in it. How many places a line,
circle or ellipse has, and which, are told exactly (`Alg`), and each is given as a rational as near it as a float of the
solid's size is, with the number itself (`At.num`). (Only a followed curve is asked in floats, and has none.) -/
def meetsNear (g : Curve) (s : Surf) (b : Box) : Res (Option (List (At × Option (Bool × Num)))) := do
  let all := fun {α : Type} (p : Poly) (l : Option (List α)) (f : α → At × Option (Bool × Num)) => match l with
    | some l => .ok (some (l.map f))
    | none => if p.isZero then .ok none else .error s!"where the {g} meets a {s.kind}: its places are not told apart"
  -- (So many bits of `t` that a way whose square is at most this takes it as near as that.)
  let size := max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))
  let bits := fun (way2 : Rat) => 53 + (if size > 0 then (way2 / (size * size)).ceil.toNat.log2 / 2 + 1 else 0)
  let on := fun (bits : Nat) (x : Alg) => let x := x.narrow bits; (At.t (Surd.ofRat (x.rat bits)), some (false, Num.root x))
  match g with
  | .line p v =>
    all (s.onLine p v) (s.meetsLine p v) (on (bits (Iv.ofSurd (v.dot v)).hi))
  | .bow c u w back =>
    -- (In reach of the box `t⁻¹ w` is no longer than it and the way to it from the middle, nor is `t² w`.)
    let far := b.join (Box.point c)
    let far := (far.hi.1 - far.lo.1) + (far.hi.2.1 - far.lo.2.1) + (far.hi.2.2 - far.lo.2.2)
    let (u2, w2) := (Iv.ofSurd (u.dot u), Iv.ofSurd (w.dot w))
    let way2 := if back then 2 * (u2.hi + far * far * far * far / w2.lo) else 2 * (u2.hi + 4 * (far * (1 + w2.hi) + u2.hi))
    all (s.onBow c u w back) (s.meetsBow c u w back) (on (bits way2))
  | .cube c v w k =>
    -- (In reach of the box `t² v` is no longer than the way to it from `c` is long over the sine from `v` to `w`.)
    let far := b.join (Box.point c)
    let far := (far.hi.1 - far.lo.1) + (far.hi.2.1 - far.lo.2.1) + (far.hi.2.2 - far.lo.2.2)
    let n := v.cross w
    let (v2, w2, k2, t2) := (Iv.ofSurd (v.dot v), Iv.ofSurd (w.dot w), Iv.ofSurd (k * k), far * far * (Iv.ofSurd (w.dot w / n.dot n)).hi + 1)
    let p := s.onCube c v w k
    all p p.roots (on (bits (3 * (4 * t2 * v2.hi + 9 * t2 * t2 * w2.hi + k2.hi * w2.hi))))
  | .circle c _ u w _ | .ellipse c u w =>
    -- (Still on the curve itself: a turn whose cosine and sine are rational. The tangent is no more than 1.)
    all (s.onRound c u w) (s.meetsRound c u w) fun (far, x) =>
      let x := x.narrow 53
      let t := x.rat 53
      let d := 1 + t * t
      let k : Rat := if far then -1 else 1
      (At.turn (Surd.ofRat (k * (1 - t * t) / d)) (Surd.ofRat (k * (2 * t) / d)), some (far, .root x))
  | .beside .. => throw "where the parallel of an ellipse meets a surface is not told"
  | .crossed _ _ a => crossedMeets a s
  | .traced g => return (g.meets s).map fun l => l.map fun x => (.t (Surd.ofRat (floatRat x)), none)

end Curve

/-- A surface turned about an axis, as its section: `h` along it in lengths of the axis, `ρ` out. -/
inductive Section where
  | level (h : Surd)
  /-- `ρ² = p + q h + s h²` -/
  | square (p q s : Surd)
  /-- The circle `(ρ - R)² + a² (h - h₀)² = r²` -/
  | round (R h r : Surd)
  | conic (q : Conic)
  /-- The cubic `o + t² v + (t³ + b t) w` of `(ρ, h)` -/
  | cubic (o v w : Surd × Surd) (b : Surd)

/-- A surface's section by the axis through `c` along `a`, where that is one of its own. -/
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
      -- (h' = (h - h₀) k, of its own lengths.)
      let h := at_ o
      let k := a.dot b / b.dot b
      let q := q * k
      let s := s * k * k
      some (.square (p - q * h + s * h * h) (q - 2 * s * h) s)
    else none
  | .spun o b q => if a.parallel b && a.parallel (o - c) then some (.conic (q.along (a.dot b / b.dot b) (at_ o))) else none
  | .lathe o b p v w k =>
    if a.parallel b && a.parallel (o - c) then
      -- (Its own heights are `m h + e`.)
      let (m, e) := (a.dot b / b.dot b, b.dot (c - o) / b.dot b)
      some (.cubic (p.1, (p.2 - e) / m) (v.1, v.2 / m) (w.1, w.2 / m) k)
    else none
  | .tube .. | .trough .. | .wall .. | .horn .. | .husk .. | .plate .. | .eave .. | .bead .. | .egg .. | .saddle .. => none

def Surf.axis? : Surf → Option (P3 × P3)
  | .cyl c a _ | .cone c a _ | .torus c a _ _ | .quad c a _ _ _ | .spun c a _ | .lathe c a .. => some (c, a)
  | _ => none

/-- Where two conics meet out of the axis. What is left of both without `ρ` is zero at the heights where they do. -/
def Conic.meet (p q : Conic) : Res (List (Surd × Surd)) := do
  let (b, c) := (fun (q : Conic) => Poly.trim [q.x, q.xy], fun (q : Conic) => Poly.trim [q.o, q.y, q.yy])
  let cross := fun (f g f' g' : Poly) => Poly.sub (f.mul g') (f'.mul g)
  let (a, a') := (Poly.const p.xx, Poly.const q.xx)
  let (lin, con, low) := (cross a (b p) a' (b q), cross a (c p) a' (c q), cross (b p) (c p) (b q) (c q))
  let left := if p.xx.isZero && q.xx.isZero then low else (con.mul con).sub (lin.mul low)
  let hs ← solved (left.degree + 1) left
  return (← hs.mapM fun h => do
    let l := lin.eval h
    -- (Where they are alike there, the roots of one that is not the same at every `ρ` there.)
    let (s, t) := if p.xx.isZero && (p.xy * h + p.x).isZero then (q, p) else (p, q)
    let rhos ← if l.isZero then (·.filter fun x => (t.at_ x h).isZero) <$> Curve.roots s.xx (s.xy * h + s.x) (s.at_ 0 h) else pure [-(con.eval h / l)]
    return (rhos.filter (·.sign > 0)).map fun rho => (h, rho * rho)).flatten

/-- A section as a conic, `a2` the square of the axis. -/
def Section.conic? (a2 : Surd) : Section → Option Conic
  | .level _ => none
  | .square p q s => some ⟨1, 0, -s, 0, -q, -p⟩
  | .round R h r => some ⟨1, 0, a2, -(2 * R), -(2 * a2 * h), R * R + a2 * h * h - r * r⟩
  | .conic q => some q
  | .cubic .. => none

/-- Where the circle `(ρ - R)² + a² (h - h₀)² = r²` is at a height: its two places. -/
def Section.height (a2 R h0 r h : Surd) : Res (List (Surd × Surd)) := do
  let off2 := r * r - a2 * (h - h0) * (h - h0)
  if off2.sign < 0 then return []
  let off ← rootOf "a ring's section" off2
  let at_ := fun rho => if Surd.sign rho > 0 then [(h, rho * rho)] else []
  return if off.isZero then at_ R else at_ (R + off) ++ at_ (R - off)

/-- Where `ρ = m h + b` meets the circle `(ρ - R)² + a² (h - h₀)² = r²`. -/
def Section.slant (a2 m b R h0 r : Surd) : Res (List (Surd × Surd)) := do
  let d := b - R
  let hs ← Curve.roots (m * m + a2) (2 * (m * d - a2 * h0)) (d * d + a2 * h0 * h0 - r * r)
  return hs.filterMap fun h =>
    let rho := m * h + b
    if rho.sign > 0 then some (h, rho * rho) else none

/-- Where two circles meet: on the line their difference is. -/
def Section.rounds (a2 R h r R' h' r' : Surd) : Res (List (Surd × Surd)) := do
  let k := R * R - R' * R' + a2 * (h * h - h' * h') - r * r + r' * r'
  let dR := 2 * (R - R')
  let dh := 2 * a2 * (h - h')
  if dR.isZero then
    if dh.isZero then return [] else Section.height a2 R h r (k / dh)
  else Section.slant a2 (-(dh / dR)) (k / dR) R h r

/-- Where `ρ = m h + b` meets a conic. -/
def Section.across (m b : Surd) (q : Conic) : Res (List (Surd × Surd)) := do
  let hs ← Curve.roots (q.xx * m * m + q.xy * m + q.yy) (2 * q.xx * m * b + q.xy * b + q.x * m + q.y) (q.at_ b 0)
  return hs.filterMap fun h => let rho := m * h + b; if rho.sign > 0 then some (h, rho * rho) else none

/-- Where two sections meet: `h` and `ρ²`. -/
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
    -- (Where the cubic is as high: `o.2 + t² v.2 + (t³ + b t) w.2 = h`.)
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
      -- A ball: the circle about the axis itself.
      let h := q / (2 * a2)
      return some (← Section.rounds a2 0 h (← rootOf "a ball's radius" (p + a2 * h * h)) R h0 r)
    if s.sign > 0 && (q * q - 4 * p * s).isZero then
      let m ← rootOf "a cone's angle" s
      let tip := -(q / (2 * s))
      return some ((← Section.slant a2 m (-(m * tip)) R h0 r) ++ (← Section.slant a2 (-m) (m * tip) R h0 r))
    others

/-- A point carried along `a` to the plane `n · x = d`; a way, with `d` none, to the way along the plane it is drawn to. -/
def _root_.LeanKernel.V3.drawn (n : P3) (d : Surd) (a p : P3) : P3 := p - a.smul ((n.dot p - d) / n.dot a)

/-- The line two planes cross in, if they are not along each other. -/
def planePlane (n : P3) (d : Surd) (m : P3) (e : Surd) : List Curve :=
  let v := n.cross m
  if v.isZero then [] else [.line (((m.cross v).smul d + (v.cross n).smul e).smul (1 / v.dot v)) (v.smul (1 / v.lead.abs))]

/-- The circle a plane and a ball cross in, if they do more than touch. -/
def planeSphere (n : P3) (d : Surd) (c : P3) (r2 : Surd) : Res (List Curve) :=
  let s := n.dot c - d
  let off := r2 - s * s / n.dot n
  if off.sign ≤ 0 then .ok [] else (Curve.mkCircle (c - n.smul (s / n.dot n)) n off).map ([·])

/-- A plane through a leaning cone's tip has the lines of it whose ends on its ellipse are in the plane; one along that ellipse has it
again, larger or smaller. Others are not told here. -/
def planeHorn (n : P3) (d : Surd) (c u w m : P3) : Res (Option (List Curve)) := do
  let (x, y, z, s) := (n.dot u, n.dot w, n.dot m, d - n.dot c)
  if s.isZero then
    -- `x cos θ + y sin θ + z = 0`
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
  -- At `p` along `(x, y)` and `q` square to that, `p² + q² = ((s - r p) / z)²`: an ellipse if it leans on it by less than the cone does.
  let r2 := x * x + y * y
  let k := 1 - r2 / (z * z)
  if k.sign ≤ 0 then return none
  let at_ := fun (a b : Surd) => u.smul a + w.smul b - m.smul ((x * a + y * b) / z)
  let far := s / (z * (← rootOf "a plane's ellipse on a leaning cone" r2))
  let mid := -(s / (z * z * k))
  return some [.ellipse (c + m.smul (s / z) + at_ (x * mid) (y * mid)) (at_ (x * far / k) (y * far / k))
    ((at_ (-y * far) (x * far)).smul (← rootOf "a plane's ellipse on a leaning cone" k).inv)]

/-- Where a bead is `p + q t` off its ellipse at a height of `t` lengths of its `a`. -/
def beadMeets (c u w a : P3) (outer : Bool) (p q : Surd) : Res (List Curve) := do
  let s ← Curve.beadOff u a outer
  let l ← Curve.roots (q * q + s * s) (2 * ((p - s) * q)) ((p - s) * (p - s) - s * s)
  (l.filter fun t => Curve.onBead s t (p + q * t)).mapM fun t => Curve.aside (c + a.smul t) u w (p + q * t)

/-- The planes that two surfaces of the second degree cross in, if all they share is in such: of all `s - λ t` there is one that is two
planes, where what tells whether one is a cone, a square in `λ` of twice the degree, is zero twice over. -/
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
      -- (`mᵢᵢ` times it is the square of its row less the form `rest`, which is to be a square too.)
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

/-- Where the plane `n · x = d` crosses the saddle `c + x u + y v + x y w`: `i x + j y + k x y = e` by the saddle's own ways, two
lines where that comes to `(k x + j) (k y + i) = 0`, else a hyperbola, or with no `k` a line or a parabola. -/
def planeSaddle (n : P3) (d : Surd) (c u v w : P3) : List Curve :=
  let (i, j, k, e) := (n.dot u, n.dot v, n.dot w, d - n.dot c)
  let x := fun (x : Surd) => Curve.line (c + u.smul x) (v + w.smul x)
  let y := fun (y : Surd) => Curve.line (c + v.smul y) (u + w.smul y)
  let C := k * e + i * j
  if !k.isZero then
    if C.isZero then [x (-(j / k)), y (-(i / k))]
    else
      -- A hyperbola: with `k x + j = t`, `k y + i = C / t`; the branch `o + t U + t⁻¹ W` above zero, and below it the other.
      let o := c - u.smul (j / k) - v.smul (i / k) + w.smul ((C + i * j) / (k * k))
      let U := u.smul (1 / k) - w.smul (i / (k * k))
      let W := v.smul (C / k) - w.smul (j * C / (k * k))
      [.bow o U W true, .bow o (-U) (-W) true]
  else if j.isZero then [x (e / i)]
  else if i.isZero then [y (e / j)]
  -- A parabola: along `x = t`, `y = (e - i t) / j`, and its height `x y`.
  else [.bow (c + v.smul (e / j)) (u - v.smul (i / j) + w.smul (e / j)) (w.smul (-(i / j))) false]

/-- The curves two different surfaces cross in; none where they are not all lines, circles and
ellipses, or not known here. -/
def crossings (s t : Surf) : Res (Option (List Curve)) := do
  let pair := fun (off2 : Surd) (what : String) (of : Surd → Res Curve) => do
    -- (Two either side, one where they touch, none where they miss.)
    let sg := off2.sign
    if sg < 0 then return some []
    if sg = 0 then return some [← of 0]
    let r ← rootOf what off2
    return some [← of r, ← of (-r)]
  let line := fun (p v : P3) => (.ok (.line p v) : Res Curve)
  -- A plane aslant across a surface turned about `a`: by its line of steepest rise `g` there.
  let aslant := fun (n : P3) (d : Surd) (s : Surf) (c a : P3) => do
    let short := fun (v : P3) => v.smul v.lead.abs.inv
    let b := short (a.cross n)
    let g := short (n.cross b)
    let q := c - n.smul ((n.dot c - d) / n.dot n)
    let j := s.poly (Surf.along q g (vec 0 0 0))
    let disc := j.c1 * j.c1 - 4 * j.c0 * j.c2
    -- (By `x` along `g` and `y` along `b` the surface is `c₀ + c₁ x + c₂ x² + b² y²`; and a cone's other half is none of it.)
    let b2 := b.dot b
    let own := fun (p : P3) => match s with | .cone c a _ => (a.dot (p - c)).sign > 0 | _ => true
    if j.c2.isZero && !j.c1.isZero then
      let o := q - g.smul (j.c0 / j.c1)
      return some (if own o then [.bow o b (g.smul (-(b2 / j.c1))) false] else [])
    if j.c2.sign < 0 && !disc.isZero then
      let o := q + g.smul (-(j.c1 / (2 * j.c2)))
      let e := s.poly o
      -- (By so much `α` along the one asymptote and `β` along the other, `α β` is `e / 4 b²`. One root tells those two ways.)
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
      -- (Any frame of the cylinder's own, drawn along it to the plane.)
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
      -- n · (c + u cos + w sin) = d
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
      -- The circle of the ball that is stretched to it, stretched.
      let put := fun (p : P3) => u.smul p.x + v.smul p.y + w.smul p.z
      let l := some (← planeSphere (vec (n.dot u) (n.dot v) (n.dot w)) (d - n.dot c) (vec 0 0 0) 1)
      return l.map fun l => l.filterMap fun
        | .circle o _ a b _ => some (.ellipse (c + put o) (put a) (put b))
        | _ => none
    | .plane n d, .saddle c u v w => return some (planeSaddle n d c u v w)
    | .plane n d, .husk c u v w long s =>
      -- (It reaches as far along `n` as its spheroid does and so much more. One that it crosses is not told here.)
      let (i, j, k) := (n.dot u, n.dot v, n.dot w)
      if v.isZero then
        let axis := u.cross w
        if n.parallel axis then return some [.beside (c + axis.smul ((d - n.dot c) / n.dot axis)) u w s]
        if !(n.dot axis).isZero then return none
      let far := (← rootOf "how far a spheroid reaches" (i * i + j * j + k * k)) +
        s * (← rootOf "a spheroid's parallel" (n.dot n * (if long then w.dot w else u.dot u)))
      return if ((d - n.dot c).abs - far).sign ≥ 0 then some [] else none
    | .plane n d, .plate c u w s =>
      let axis := u.cross w
      let (i, j, off) := (n.dot u, n.dot w, d - n.dot c)
      let far := (← rootOf "how far an ellipse reaches" (i * i + j * j)) + s * (← rootOf "how far a plate does" (u.dot u * n.dot n))
      if (off.abs - far).sign ≥ 0 then return some []
      if !off.isZero then return none
      if i.isZero && j.isZero then return some [.beside c u w s]
      return (← Curve.plateRims u w s).findSome? fun (_, u', w') =>
        if (n.dot u').isZero && (n.dot w').isZero then some [.ellipse c u' w'] else none
    | .plane n d, .eave c u w a =>
      if n.parallel a then return some [← Curve.eaveAt c u w a ((d - n.dot c) / n.dot a)]
      return none
    -- (What lies beside one ellipse as it does, each `p + q t` off at a height of `t`, it meets where it does in a section.)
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
      -- (Each goes in by as much as it rises, `-t` and `p + q t`.)
      let (p, q) := (b.dot (c' - c) / b.dot b, -(b.dot a / b.dot b))
      if !((Surf.tube c u w).same (.tube c' u' w') == some false) then return none
      if (1 + q).isZero then return if p.isZero then none else some []
      return some [← Curve.eaveAt c u w a (-(p / (1 + q)))]
    | .bead c' u' w' a' _, .bead c u w a _ =>
      let far := (a.dot (c - c')).abs - a.dot a - (a.dot a').abs
      return if (Surf.tube c u w).same (.tube c' u' w') == some false && far.sign ≥ 0 then some [] else none
    | .tube c' u' w', .eave c u w a =>
      return if (Surf.tube c u w).same (.tube c' u' w') == some false then some [.ellipse c u w] else none
    | .husk c' u' v' w' _ s, .eave c u w a =>
      if v'.isZero && (Surf.tube c u w).same (.tube c' u' w') == some false then return some [← Curve.eaveAt c u w a (-s)]
      return none
    -- (One round its brim, which only touches it.)
    | .cyl c' a r2, .plate c u w s =>
      return (← Curve.plateRims u w s).findSome? fun (b, _, w') =>
        if a.parallel b && a.parallel (c - c') && r2 == w'.dot w' then (Curve.plateRims u w s).toOption.bind fun l =>
          l.findSome? fun (b', u', w') => if b' == b then some [.ellipse c u' w'] else none else none
    | .husk c' u' v' w' _ s', .plate c u w s =>
      return if v'.isZero && s == s' && (Surf.tube c u w).same (.tube c' u' w') == some false then some [.beside c u w s] else none
    -- (Parallels of one spheroid, which are nowhere at one place.)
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
      -- The plane that touches the tube above on the one side of the axis and below on the
      -- other cuts two circles of radius `R` (Villarceau's).
      let n2 := n.dot n
      let a2 := a.dot a
      let na := n.dot a
      -- (Upright, it may miss or only touch it.)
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
      if c != c' || k2 != k2' then return none
      -- One apex and one angle: in the plane between their axes.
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
  -- A ball that lies within a cylinder, or out of it, and may touch it at one point.
  if let some (o, r2, c, a, q2) := (match s, t with
      | .sphere o r2, .cyl c a q2 | .cyl c a q2, .sphere o r2 => some (o, r2, c, a, q2)
      | _, _ => none) then
    let w := o - c
    let d2 := w.dot w - (w.dot a) * (w.dot a) / a.dot a
    if d2.sign > 0 then
      if let (some r, some q, some d) := (r2.sqrt?, q2.sqrt?, d2.sqrt?) then
        if (q - r - d).sign ≥ 0 || (d - q - r).sign ≥ 0 then return some []
  -- Two surfaces turned about one axis cross in circles about it.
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
    -- A ball as big as the tube, with its centre on the tube's middle: touching all round it.
    let w := o - c
    if r2 == r * r && (w.dot a).isZero && w.dot w == R * R && (R - r).sign > 0 then
      return some [← Curve.mkCircle o (a.cross w) r2]
    return none
  | _, _ => pure ()
  if let some l ← if rank s ≤ rank t then go s t else go t s then return some l
  let some planes ← s.planesOf t | return none
  let some l := (← planes.mapM fun (n, d) => go (.plane n d) s).mapM id | return none
  -- (A cone's other half is none of it.)
  return some (l.flatten.filter fun g => g matches .line .. || (t.side (g.point (if g matches .bow .. then .t 1 else .turn 1 0))) = 0)

end LeanKernel
