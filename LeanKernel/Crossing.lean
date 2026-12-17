/-
What a curve that a round cylinder and another surface, or a cone and a ball, cross in comes to, exactly: all round, or from one place that is known
exactly to another.

Along a cylinder's line at an angle `θ` a surface of the second degree is `A z² + B z + C`, so that the curve stands at
`z = m ± √D`, with `m` and `D` made of the angle's cosine and sine. What the faces on either side of it are measured by are
`∮ z dθ`, `∮ z cos θ dθ` and `∮ z sin θ dθ`, and on a ball `∮ z dφ` about its middle: `m` gives a part of `π`, and the root an
elliptic integral, or a closed form where the curve goes through a point in which the surfaces touch. On a cone's line `z` is how far
out it is from the apex, a ball is of the second degree in that too, and `∮ z² dθ` is asked for.

Which of the two roots a run goes along, and which way, is told exactly from where it sets out and the way it goes there: on along
its root to an angle where the roots are one, back along the other, and so on to its end.
-/
import LeanKernel.Brep
namespace LeanKernel

def Face.signed (out : Bool) (v : Val) : Val := if out then v else -v

/-- `∫ √(a h² + b h + c) dh` up to `h`, from a place that is the same for all `h`. -/
def Face.rootSum (a b c h : Surd) : Res Val := do
  let of := rootOf "a quadric's slant"
  let r ← of (a * h * h + b * h + c)
  if a.isZero then
    return if b.isZero then r * h else 2 * r * r * r / (3 * b)
  -- (`2 a h + b`, and how far the square is from that of one number.)
  let k := 2 * a * h + b
  let d := b * b - 4 * a * c
  let flat := Val.ofSurd (k * r / (4 * a))
  if d.isZero then return flat
  let part := fun (x : Val) => do return flat - Val.ofSurd (d / (8 * a * (← of a.abs))) * x
  if a.sign < 0 then
    part (Val.ofSurd (Surd.ofRat (1 / 2)) * Val.pi - Val.acos (-k / (← of d)))
  else
    let x ← if d.sign > 0 then of (k * k / d) else of (4 * a * r * r / -d)
    part (signed (k.sign > 0) (Val.acosh x))

/-- `∫ h √(a h² + b h + c) dh` up to `h`, from a place that is the same for all `h`. -/
def Face.rootFirst (a b c h : Surd) : Res Val := do
  let r ← rootOf "a crossing's slant" (a * h * h + b * h + c)
  if !a.isZero then return Val.ofSurd (r * r * r / (3 * a)) - Val.ofSurd (b / (2 * a)) * (← rootSum a b c h)
  return Val.ofSurd (if b.isZero then r * h * h / 2 else 2 * r * r * r * (3 * b * h - 2 * c) / (15 * b * b))

/-- `∫ √(p s² + q s + r) dθ`, `s = cos θ`, over the angles from 0 to `π` with `s` from `lo` to `hi`, times a weight, as an elliptic
integral: the root of the first of `|p|`, `|q|`, `|r|` that is not nothing taken out, so that what is left is the same for
all multiples of the square. -/
def Val.swingAtom (w : Weight) (p q r lo hi : Surd) : Res Val := do
  let m := if !p.isZero then p.abs else if !q.isZero then q.abs else r.abs
  -- (And one over what is below zero is, from the other side, one over what is above. Alike from both sides it is told on the side it
  -- has more of.)
  let back : Bool := match w with | .over k => k.sign < 0 | _ => q.sign > 0 || q.isZero && (lo + hi).sign < 0
  let odd := w matches .cos | .over _
  let w := match w with | .over k => if back then .over (-k) else w | _ => w
  let (q, lo, hi) := if back then (-q, -hi, -lo) else (q, lo, hi)
  let one : Surd := if back && odd then -1 else 1
  return ⟨[(⟨0, [], [⟨w, p / m, q / m, r / m, lo, hi⟩]⟩, one * (← rootOf "a crossing's integral" m))]⟩

/-- At the cosine `s`, `x` the cosine of half its angle: `∫ √(a + b x²) dx` and `∫ (2 x² - 1) √(a + b x²) dx` up to `x`, from a
place that is the same for all `x`. -/
def Val.halfPart (a b s : Surd) : Res (Val × Val) := do
  let of := rootOf "a crossing's integral"
  let x ← of ((1 + s) / 2)
  let plain ← Face.rootSum b 0 a x
  let root ← of (a + b * x * x)
  let square := if b.isZero then Val.ofSurd (root * x * x * x / 3) else
    Val.ofSurd (x * root * root * root / (4 * b)) - Val.ofSurd (a / (4 * b)) * plain
  return (plain, 2 * square - plain)

/-- The same where the root is of `(1 - s) (r - p s)`, `q'` the middle number: with `x` the cosine of half the angle it is
`√2 √(1 - x²) √(a + b x²)`, and the angle goes by `2 dx / √(1 - x²)`. Weighed by one, and by the cosine. -/
def Val.swingHalf (p q' r lo hi : Surd) : Res (Option (Val × Val)) := do
  if !(p + q' + r).isZero then return none
  let (a, b) := (r + p, -2 * p)
  let l ← Val.halfPart a b lo; let h ← Val.halfPart a b hi
  let k := Val.ofSurd (2 * Surd.sqrtRat 2)
  return some (k * (h.1 - l.1), k * (h.2 - l.2))

/-- `∫ √(p s² + q s + r) dθ`, `s = cos θ`, over the angles from 0 to `π` with `s` from `lo` to `hi`, times a weight. -/
def Val.swing (w : Weight) (p q r lo hi : Surd) : Res Val := do
  let of := rootOf "a crossing's integral"
  let atom := Val.swingAtom w p q r lo hi
  match w with
  | .over _ => atom
  | .square =>
    if !(p.isZero && q.isZero) then atom else
      let up := fun (s : Surd) => do return s * (← of (1 - s * s))
      return Val.ofSurd ((← of r) / 2) * (Val.acos lo - Val.acos hi + Val.ofSurd ((← up lo) - (← up hi)))
  | _ =>
    let pick := fun (v : Val × Val) => if w == .one then v.1 else v.2
    if p.isZero && q.isZero then
      let c ← of r
      let sin := fun (s : Surd) => of (1 - s * s)
      return pick (Val.ofSurd c * (Val.acos lo - Val.acos hi), Val.ofSurd (c * ((← sin lo) - (← sin hi))))
    if let some v ← Val.swingHalf p q r lo hi then return pick v
    if let some (v, v') ← Val.swingHalf p (-q) r (-hi) (-lo) then return pick (v, -v')
    atom

/-- `∫ dθ / √(1 - m sin² θ)` up to the angle whose sine is `s`, `m` from 0 to 1 and `s` from 0 up to below 1: from the other side of a
right angle, by the cosine `u`, it is the root of `1 - m u²` over that, which is one half of `1 / (1 - √m u)` and of `1 / (1 + √m u)`. -/
def Val.firstKind (m s : Surd) : Res Val := do
  let of := rootOf "an elliptic integral's modulus"
  if m.isZero then return Val.ofSurd (Surd.ofRat (1 / 2)) * Val.pi - Val.acos s
  if (1 - m).isZero then return Val.acosh (← of (1 - s * s)).inv
  let k := (← of m).inv
  return Val.ofSurd (k / 2) * (← Val.swing (.over k) (-m) 0 1 (-s) s)

/-- `∫ √(1 - m sin² θ) dθ` up to there. -/
def Val.secondKind (m s : Surd) : Res Val := Val.swing .one (-m) 0 1 0 s

/-- An ellipsoid's area by its half axes, as Legendre has it: with `a` the longest, `c` the shortest, and `cos φ = c / a`. -/
def Val.ellipsoid (l : List Surd) : Res Val := do
  let [c, b, a] := l.mergeSort fun a b => !Surd.lt b a | throw "an ellipsoid of other than three half axes"
  if (a - c).isZero then return Val.ofSurd (4 * a * a) * Val.pi
  let s2 := 1 - c * c / (a * a)
  let s ← rootOf "an ellipsoid's half axes" s2
  let m := (b * b - c * c) / (b * b * s2)
  return 2 * Val.pi * Val.ofSurd (c * c) + Val.ofSurd (2 * a * b / s) * Val.pi *
    (Val.ofSurd s2 * (← Val.secondKind m s) + Val.ofSurd (1 - s2) * (← Val.firstKind m s))

/-- A curve on a cylinder by its angle `θ` about the axis, from `e` on to `f`, both as long as the radius: so far along the axis
from the cylinder's point as `m ± √(p cos² θ + q cos θ + r)`, `m` with the numbers `mean` of 1, the cosine, the sine, their
squares and their product. On a cone `e` and `f` are of length one, and the point is at so many times `cos θ e + sin θ f + h k` from its
apex, `flare` the `h`. -/
structure Along where
  c : P3
  k : P3
  e : P3
  f : P3
  mean : Surd × Surd × Surd × Surd × Surd × Surd
  root : Option (Surd × Surd × Surd)
  flare : Option Surd

/-- The angle a point is at, by its cosine and sine, and how far on. -/
def Along.place (a : Along) (p : P3) : (Surd × Surd) × Surd :=
  let d := p - a.c
  let z := d.dot a.k
  match a.flare with
  | none => let r2 := a.e.dot a.e; ((d.dot a.e / r2, d.dot a.f / r2), z)
  | some h => ((d.dot a.e * h / z, d.dot a.f * h / z), z / h)

/-- The curve that a cylinder and a surface of the second degree cross in. -/
def Surf.crossed (s t : Surf) : Res Along := do
  if let (.cone c a k2, .sphere o r2) := (s, t) then
    -- Along a line of the cone a ball is a square in how far out it is: `(1 + h²) ρ² - 2 (d cos θ + h z) ρ + |o - c|² - r²`.
    let of := rootOf "a crossing's frame"
    let k := a.smul (← of (a.dot a)).inv
    let w := o - c
    let z := w.dot k
    let aside := w - k.smul z
    let d ← of (aside.dot aside)
    if d.isZero then throw "a ball in a cone's middle crosses it in circles"
    let e := aside.smul d.inv
    let h := (← of k2).inv
    let s := 1 + h * h
    let (m, n) := (h * z / s, d / s)
    return ⟨c, k, e, k.cross e, (m, n, 0, 0, 0, 0), some (n * n, 2 * m * n, m * m - (w.dot w - r2) / s), some h⟩
  let .cyl c a r2 := s | throw "a crossing with no round cylinder in it is not measured"
  if t matches .torus .. then throw "a cylinder's crossing with a ring is not measured"
  let of := rootOf "a crossing's frame"
  let k := a.smul (← of (a.dot a)).inv
  let u := if k.x.isZero && k.y.isZero then (vec 1 0 0 : P3) else vec (-k.y) k.x 0
  let u := u.smul (← of (r2 / u.dot u))
  let v := k.cross u
  -- The surface by its numbers, from its polynomial at ten places.
  let at_ := fun (x y z : Surd) => t.poly (c + u.smul x + v.smul y + k.smul z)
  let n := at_ 0 0 0
  let pair := fun (p q : Surd) => ((p - q) / 2, (p + q) / 2 - n)
  let (x, xx) := pair (at_ 1 0 0) (at_ (-1) 0 0)
  let (y, yy) := pair (at_ 0 1 0) (at_ 0 (-1) 0)
  let (z, zz) := pair (at_ 0 0 1) (at_ 0 0 (-1))
  let xy := at_ 1 1 0 - n - x - xx - y - yy
  let xz := at_ 1 0 1 - n - x - xx - z - zz
  let yz := at_ 0 1 1 - n - y - yy - z - zz
  if zz.isZero then
    if !(xz.isZero && yz.isZero) || z.isZero then throw "a crossing that runs along a cylinder without end"
    let m := fun (a : Surd) => -a / z
    return ⟨c, k, u, v, (m n, m x, m y, m xx, m yy, m xy), none, none⟩
  -- What is under the root, by the cosine and the sine; and `e` the way it is alike on both sides of, which way about so that
  -- the part that goes by the cosine falls.
  let w := 4 * zz * zz
  let dx := (2 * z * xz - 4 * zz * x) / w; let dy := (2 * z * yz - 4 * zz * y) / w
  let dxx := (xz * xz - 4 * zz * xx) / w; let dyy := (yz * yz - 4 * zz * yy) / w
  let dxy := (2 * xz * yz - 4 * zz * xy) / w
  let (p, q) : Surd × Surd ←
    if !(dx.isZero && dy.isZero) then pure (-dx, -dy)
    else if dxy.isZero then pure (1, 0)
    else do let h := dxx - dyy; pure (h + (← of (h * h + dxy * dxy)), dxy)
  let len ← of (p * p + q * q)
  let (p, q) := (p / len, q / len)
  if !(q * dx - p * dy).isZero || !(2 * p * q * (dyy - dxx) + (p * p - q * q) * dxy).isZero then
    throw "a crossing that is not alike on two sides is not measured"
  let along := dxx * p * p + dxy * p * q + dyy * q * q
  let aside := dxx * q * q - dxy * p * q + dyy * p * p
  let m := fun (a : Surd) => -a / (2 * zz)
  return ⟨c, k, u.smul p + v.smul q, v.smul p - u.smul q, (m z, m (xz * p + yz * q), m (yz * p - xz * q), 0, 0, 0),
    some (along - aside, dx * p + dy * q, (z * z - 4 * zz * n) / w + aside), none⟩

/-- An angle, by its cosine and sine. -/
abbrev Turn := Surd × Surd

/-- The angle on from one turn to another, from just above nothing up to a whole one: on to itself is all round. -/
def Coedge.angle (a b : Turn) : Val :=
  let (c, s) := turnFrom a b
  if s.sign < 0 || s.isZero && c.sign > 0 then 2 * Val.pi - Val.acos c else Val.acos c

/-- What a run of a crossing comes to: how often it goes about the cylinder if it closes, whether along the higher root all the way,
how far it turns, and `∫ z dθ`, `∫ z cos θ dθ` and `∫ z sin θ dθ`. -/
structure Round where
  about : Int
  high : Bool
  turn : Val
  plain : Val
  cos : Val
  sin : Val
  /-- The part that is the root's, with a weight, and (`true`) with the sine. -/
  root : Weight → Bool → Res Val
  /-- What a part of no root comes to, given as `Along.mean` is: and with the cosine, and the sine. -/
  first : Surd × Surd × Surd × Surd × Surd × Surd → Val × Val × Val
  /-- The cosines it has, where it does not go round. -/
  span : Surd × Surd
  /-- Where it is cut short: its legs along a root (`true` the higher), the one way about (`true` counter-clockwise), from one
  turn to another. -/
  legs : List (Bool × Bool × Turn × Turn) := []

/-- What the first part of the height comes to from one turn to another, so far on. -/
def Along.first (a : Along) (from_ to : Turn) (turn : Val) : Val × Val × Val :=
  let d := fun (g : Surd → Surd → Surd) => Val.ofSurd (g to.1 to.2 - g from_.1 from_.2)
  let half := Val.ofSurd (Surd.ofRat (1 / 2)) * turn
  let third := Surd.ofRat (1 / 3)
  let (n, x, y, xx, yy, xy) := a.mean
  -- (`∫ cosⁱ sinʲ dθ`.)
  let c := d fun _ s => s; let s := d fun c _ => -c
  let cc := half + d fun c s => s * c / 2; let ss := half - d fun c s => s * c / 2; let cs := d fun _ s => s * s / 2
  let ccc := d fun _ s => s - third * s * s * s; let ccs := d fun c _ => -(third * c * c * c)
  let css := d fun _ s => third * s * s * s; let sss := d fun c _ => third * c * c * c - c
  let all := fun (a b c d e f : Val) => Val.sum [n * a, x * b, y * c, xx * d, yy * e, xy * f]
  (all turn c s cc ss cs, all c cc cs ccc css ccs, all s cs ss ccs sss css)

/-- What the root comes to over the cosines from `lo` to `hi` on one half of the circle, `above` the line or below it, with a
weight, or (`sine`) with the sine. -/
def sweptHalf (p q r : Surd) (w : Weight) (sine above : Bool) (lo hi : Surd) : Res Val :=
  if !sine then Val.swing w p q r lo hi else do
    let up := if w == .cos then Face.rootFirst else Face.rootSum
    let v := (← up p q r hi) - (← up p q r lo)
    pure (if above then v else -v)

/-- What the root comes to from one turn on to another, counter-clockwise and less than all round, with a weight, and
(`sine`) with the sine: of no weight but the cosine. -/
def swept (p q r : Surd) (w : Weight) (sine : Bool) : Nat → Turn → Turn → Res Val
  | 0, _, _ => .error "a turn with no end"
  | fuel + 1, a, b => do
    -- (As far as the sine is of one sign the cosine tells the angle.)
    let above := a.2.sign > 0 || a.2.isZero && a.1.sign > 0
    let there := if above then b.2.sign ≥ 0 && Surd.lt b.1 a.1 else (b.2.sign < 0 || b.1 == 1) && Surd.lt a.1 b.1
    let stop : Surd := if there then b.1 else if above then -1 else 1
    let (lo, hi) := if above then (stop, a.1) else (a.1, stop)
    let here ← sweptHalf p q r w sine above lo hi
    if there || b.1 == stop && b.2.isZero then return here
    return here + (← swept p q r w sine fuel (stop, 0) b)

/-- How far on from `a` a turn is, the one way about or the other, as an order: on to the half turn first, by the cosine, and
then on. `none` for `a` itself. -/
def Turn.ahead (a : Turn) (ccw : Bool) (x : Turn) : Option (Bool × Surd) :=
  let (c, s) := if ccw then turnFrom a x else turnFrom x a
  if s.isZero && c.sign > 0 then none
  else if s.sign > 0 || s.isZero then some (true, -c) else some (false, c)

def Turn.before (k l : Bool × Surd) : Bool := if k.1 != l.1 then k.1 else Surd.lt k.2 l.2

/-- Of some turns, the first on from `pos` the one way about, with how far on it is: not `pos` itself. -/
def Turn.first (pos : Turn) (ccw : Bool) (l : List Turn) : Option (Turn × (Bool × Surd)) :=
  l.foldl (fun b t => match Turn.ahead pos ccw t, b with
    | none, _ => b
    | some k, none => some (t, k)
    | some k, some (_, k') => if Turn.before k k' then some (t, k) else b) none

/-- The legs of a run, along a root (`true` the higher) and the one way about (`true` counter-clockwise), from one turn to
another: from `pos` on to the first angle where the roots are one, which it turns back at along the other, until it comes to `to`
on the root it is on there (`none` where they are one). Through a place where the roots cross it is not measured. -/
def Along.walk (backs through : List Turn) (to : Turn) (toAt : Option Bool) :
    Nat → Turn → Bool → Bool → Res (List (Bool × Bool × Turn × Turn))
  | 0, _, _, _ => .error "a crossing that does not come to its end"
  | fuel + 1, pos, high, ccw => do
    let key := Turn.ahead pos ccw
    let first := Turn.first pos ccw
    let not_before := fun (k : Bool × Surd) (o : Option (Turn × (Bool × Surd))) => o.all fun (_, k') => !Turn.before k' k
    if toAt.all (· == high) then
      if let some k := key to then
        if not_before k (first backs) && not_before k (first through) then return [(high, ccw, pos, to)]
    let some (t, k) := first backs | .error "a crossing that does not come to its end"
    if !not_before k (first through) then .error "a crossing that goes on through where it touches is not measured"
    return (high, ccw, pos, t) :: (← Along.walk backs through to toAt fuel t (!high) (!ccw))

/-- At a place on a run, going a way: the angle, how far it is from the mean, how fast it turns about the axis for so far along
the way, and how fast it leaves the mean. -/
def Along.look (a : Along) (start way : P3) : Turn × Surd × Surd × Surd :=
  let (n, mx, my, xx, yy, xy) := a.mean
  let (at_, z) := a.place start
  let d := start - a.c
  let (x, y) := (d.dot a.e, d.dot a.f)
  let spin := (x * way.dot a.f - y * way.dot a.e) / (x * x + y * y)
  let rise := way.dot a.k / a.flare.getD 1
  let slope := at_.1 * (my + 2 * yy * at_.2 + xy * at_.1) - at_.2 * (mx + 2 * xx * at_.1 + xy * at_.2)
  (at_, z - (n + mx * at_.1 + my * at_.2 + xx * at_.1 * at_.1 + yy * at_.2 * at_.2 + xy * at_.1 * at_.2), spin, rise - slope * spin)

/-- A run by where it sets out and the way it goes there, and its ends if it does not close; one that closes by its knots, at
the one where it is told best which root it is on (or, of no root, which way about it goes): the farthest from the mean. -/
def Along.round (a : Along) (start way : P3) (knots : List (P3 × P3)) (ends : Option (P3 × P3)) : Res Round := do
  let (n, mx, my, xx, yy, xy) := a.mean
  let level := fun ((x, y) : Turn) => n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y
  let best := fun (f : Turn × Surd × Surd × Surd → Surd) =>
    knots.foldl (fun (b : P3 × P3) k => if Surd.lt (f (a.look b.1 b.2)).abs (f (a.look k.1 k.2)).abs then k else b) (start, way)
  let (start, way) := if ends.isSome then (start, way) else best fun l => if a.root.isNone then l.2.2.1 else l.2.1
  let (at_, off, spin, leaves) := a.look start way
  -- On the higher root or the lower: by how far it is from the mean, or where it is at it, by how fast it leaves it.
  let high : Bool := if off.isZero then leaves.sign > 0 else off.sign > 0
  let times := fun (n : Int) (v : Val) => (Val.ofSurd (Surd.ofRat n)) * v
  match a.root with
  | none =>
    if spin.isZero then throw "a crossing that does not go about its cylinder"
    let ccw : Bool := spin.sign > 0
    match ends with
    | none =>
      let about : Int := if ccw then 1 else -1
      let turn := times (2 * about) Val.pi
      let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) turn
      let (plain, cos, sin) := first_ a.mean
      return ⟨about, true, turn, plain, cos, sin, fun _ _ => .ok 0, first_, (-1, 1), []⟩
    | some (_, q) =>
      let to := (a.place q).1
      let turn := if ccw then Coedge.angle at_ to else -Coedge.angle to at_
      let first_ := fun m => ({ a with mean := m }).first at_ to turn
      let (plain, cos, sin) := first_ a.mean
      return ⟨0, true, turn, plain, cos, sin, fun _ _ => .ok 0, first_, (-1, 1), [(true, ccw, at_, to)]⟩
  | some (p, q, r) =>
  let roots ← if p.isZero then pure (if q.isZero then [] else [-r / q]) else
      if (q * q - 4 * p * r).sign < 0 then pure [] else do
        let d ← rootOf "where a crossing turns back" (q * q - 4 * p * r)
        pure [(-q - d) / (2 * p), (-q + d) / (2 * p)]
  let roots := roots.eraseDups.filter fun s => !(Surd.lt 1 s || Surd.lt s (-1))
  let places ← roots.flatMapM fun s => do
    let y ← rootOf "where a crossing turns back" (1 - s * s)
    return (if y.isZero then [(s, y)] else [(s, y), (s, -y)] : List Turn)
  -- (Where the square under the root is nothing twice over, or at the top or bottom of the cosine, the roots cross there and do
  -- not turn back.)
  let crosses := fun ((s, y) : Turn) => ((2 * p * s + q) * y).isZero
  let (through, backs) := places.partition crosses
  -- Which way about it sets out: where it turns back, on to where the square under the root is above nothing.
  let ccw : Bool ← if !spin.isZero then pure (spin.sign > 0) else do
    let grows := 2 * p * at_.1 + q
    if grows.isZero || at_.2.isZero then throw "a crossing that sets out along its cylinder's line"
    pure (decide (grows.sign > 0) == decide (at_.2.sign < 0))
  match ends with
  | some (_, qe) =>
    let (to, zq) := a.place qe
    let toOff := zq - level to
    let legs ← Along.walk backs through to (if toOff.isZero then none else some (toOff.sign > 0)) (backs.length + 2) at_ high ccw
    let turn := Val.sum (legs.map fun (_, on, a, b) => if a == b then 0 else if on then Coedge.angle a b else -Coedge.angle b a)
    let first_ := fun m => ({ a with mean := m }).first at_ to turn
    let (plain, cos, sin) := first_ a.mean
    let root := fun (w : Weight) (sine : Bool) => do
      let parts ← legs.mapM fun (high, on, a, b) => do
        if a == b then return (0 : Val)
        let v ← if on then swept p q r w sine 4 a b else swept p q r w sine 4 b a
        return if high = on then v else -v
      return Val.sum parts
    return ⟨0, high, turn, plain + (← root .one false), cos + (← root .cos false), sin + (← root .one true), root, first_, (-1, 1), legs⟩
  | none =>
  if backs.isEmpty then
    -- Along one root all round.
    let about : Int := if ccw then 1 else -1
    let turn := times (2 * about) Val.pi
    let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) turn
    let (plain, cos, sin) := first_ a.mean
    let n := if high then about else -about
    let root := fun (w : Weight) (sine : Bool) => do if sine then return (0 : Val) else return times (2 * n) (← Val.swing w p q r (-1) 1)
    return ⟨about, high, turn, plain + (← root .one false), cos + (← root .cos false), sin, root, first_, (-1, 1), []⟩
  -- It goes there along one root and back along the other, between the cosines where they are one about where it sets out: from
  -- one of them, on the side it sets out to.
  let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) 0
  let (s, t) := at_
  let up : Bool := if t.isZero then s.sign < 0 else ccw == decide (t.sign < 0)
  let at_root := roots.any (· == s)
  let lo := if at_root && up then s else (roots.filter fun x => Surd.lt x s).foldl (fun a x => if Surd.lt a x then x else a) (-1)
  let hi := if at_root && !up then s else (roots.filter fun x => Surd.lt s x).foldl (fun a x => if Surd.lt x a then x else a) 1
  let way : Int := if high == ccw then 1 else -1
  let above : Bool := if t.isZero then ccw == decide (s.sign > 0) else t.sign > 0
  -- (Such a stretch is two of one size, if it goes on over the top of the cosine or the bottom: not where the roots are one
  -- there, as at a point that the surfaces touch in.)
  let over := fun (s t : Surd) => s == t && !(p + q * t + r).isZero
  let both := over lo (-1) || over hi 1
  if both && lo == -1 && hi == 1 then throw "a crossing that turns back nowhere"
  let root := fun (w : Weight) (sine : Bool) => do
    if !sine then return times (if both then 4 * way else 2 * way) (← Val.swing w p q r lo hi)
    if both then return 0
    let up := if w == .cos then Face.rootFirst else Face.rootSum
    return times (if above then 2 * way else -2 * way) ((← up p q r hi) - (← up p q r lo))
  return ⟨0, true, 0, ← root .one false, ← root .cos false, ← root .one true, root, first_, (lo, hi), []⟩
end LeanKernel
