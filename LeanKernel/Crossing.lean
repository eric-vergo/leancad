/-
What a curve that a round cylinder and another surface, or a cone and a ball, cross in comes to, exactly: all round, or from one place that is known
exactly to another.

Along a cylinder's line at an angle `θ` a surface of the second degree is `A z² + B z + C`, so that the curve stands at
`z = m ± √D`, with `m` and `D` made of the angle's cosine and sine. What the faces on either side of it are measured by are
`∮ z dθ`, `∮ z cos θ dθ` and `∮ z sin θ dθ`, and on a ball `∮ z dφ` about its middle: `m` gives a part of `π`, and the root an
elliptic integral, or a closed form where the curve goes through a point in which the surfaces touch. On a cone's line `z` is how far
out it is from the apex, a ball is of the second degree in that too, and `∮ z² dθ` is asked for.

Which of the two roots a run goes along, and which way, is read off the points it was followed by: no more than that.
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

/-- A whole turn, as a float. -/
def wholeTurn : Float := 2 * Float.acos (-1)

/-- The angle from one turn to another by a way that goes `about` so far: that tells how many whole turns it has more or less. -/
def Turn.by_ (a b : Turn) (about : Float) : Val :=
  let (c, s) := turnFrom a b
  let t := (Surd.float s).atan2 (Surd.float c)
  -- (As `Coedge.angle` has it, which is told from the exact numbers.)
  let t := if s.sign < 0 || s.isZero && c.sign > 0 then (if t ≤ 0 then t + wholeTurn else t) else t
  let n := ((about - t) / wholeTurn).round
  Coedge.angle a b + Val.ofSurd (2 * Surd.ofRat (floatRat n)) * Val.pi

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

/-- A run by the points it goes through, and its ends if it does not close. -/
def Along.round (a : Along) (points : List F3) (ends : Option (P3 × P3)) : Res Round := do
  let (c, k, e, f) := (P3.float a.c, P3.float a.k, P3.float a.e, P3.float a.f)
  let r2 := e.dot e
  let level := fun (x y : Float) => let (n, mx, my, xx, yy, xy) := a.mean
    Surd.float n + Surd.float mx * x + Surd.float my * y + Surd.float xx * x * x + Surd.float yy * y * y + Surd.float xy * x * y
  let seen := points.map fun p =>
    let d := p - c
    let z := d.dot k / a.flare.elim 1 Surd.float
    let r2 := if a.flare.isSome then z else r2
    let (x, y) := (d.dot e / r2, d.dot f / r2)
    (x, y, z, z - level x y)
  let steps := (seen.zip (seen.drop 1)).map fun ((x, y, z, _), (x', y', z', _)) =>
    ((x * y' - y * x').atan2 (x * x' + y * y'), (z + z') / 2)
  let turned := steps.foldl (fun s (t : Float × Float) => s + t.1) 0
  let times := fun (n : Int) (v : Val) => (Val.ofSurd (Surd.ofRat n)) * v
  let roots ← match a.root with
    | none => pure []
    | some (p, q, r) => if p.isZero then pure (if q.isZero then [] else [-r / q]) else
        if (q * q - 4 * p * r).sign < 0 then pure [] else do
          let d ← rootOf "where a crossing turns back" (q * q - 4 * p * r)
          pure [(-q - d) / (2 * p), (-q + d) / (2 * p)]
  if let some (from_, to) := ends then
    let (from_, to) := ((a.place from_).1, (a.place to).1)
    let turn := Turn.by_ from_ to turned
    let first_ := fun m => ({ a with mean := m }).first from_ to turn
    let (plain, cos, sin) := first_ a.mean
    let some (p, q, r) := a.root | return ⟨0, true, turn, plain, cos, sin, fun _ _ => .ok 0, first_, (-1, 1)⟩
    -- Where it turns back: each time it goes from one root to the other it is at one of the angles they are one at. (A
    -- place at such an angle may lie on either side by what floats leave out: twice over at one angle is not at all.)
    let turns ← (roots.eraseDups.filter fun s => !(Surd.lt 1 s || Surd.lt s (-1))).flatMapM fun s => do
      let y ← rootOf "where a crossing turns back" (1 - s * s)
      return ([(s, y), (s, -y)] : List Turn)
    let near := fun (x y : Float) => turns.foldl (fun (b : Option (Float × Turn)) t =>
      let d := (Surd.float t.1 - x).abs + (Surd.float t.2 - y).abs
      if b.all fun b => d < b.1 then some (d, t) else b) none
    let inner := ((seen.zip (0 :: steps.map (·.1))).drop 1).dropLast
    let side := fun (t : Float × Float × Float × Float) => decide (t.2.2.2 > 0)
    let some (one, _) := inner.head? | throw "a crossing too short to tell"
    let flips := (inner.zip (inner.drop 1)).filterMap fun (u, v) =>
      if side u.1 = side v.1 then none else (near u.1.1 u.1.2.1).map (·.2)
    -- (Where the surfaces touch the roots cross, and do not turn back.)
    if flips.any fun (s, y) => ((2 * p * s + q) * y).isZero then throw "a crossing that goes on through where it touches is not measured"
    let back := flips.foldl (fun (l : List Turn) t => match l with | u :: rest => if u = t then rest else t :: l | [] => [t]) []
    let back := back.reverse
    -- Along one root from each such angle to the next, the one way and the other by turns.
    let places := from_ :: back ++ [to]
    let first : Float := match back with
      | [] => turned
      | t :: _ => (inner.foldl (fun ((s, best, at_) : Float × Float × Float) (u, step) =>
          let s := s + step
          let d := (Surd.float t.1 - u.1).abs + (Surd.float t.2 - u.2.1).abs
          if d < best then (s, d, s) else (s, best, at_)) ((0, 1 / 0, 0) : Float × Float × Float)).2.2
    let legs := (places.zip (places.drop 1)).zipIdx.map fun ((a, b), i) =>
      ((if i % 2 = 0 then side one else !side one), (if i % 2 = 0 then decide (first > 0) else !decide (first > 0)), a, b)
    let root := fun (w : Weight) (sine : Bool) => do
      let parts ← legs.mapM fun (high, on, a, b) => do
        if a = b then return (0 : Val)
        let v ← if on then swept p q r w sine 4 a b else swept p q r w sine 4 b a
        return if high = on then v else -v
      return Val.sum parts
    return ⟨0, side one, turn, plain + (← root .one false), cos + (← root .cos false), sin + (← root .one true), root, first_, (-1, 1)⟩
  let about : Int := if turned > wholeTurn / 2 then 1 else if turned < -(wholeTurn / 2) then -1 else 0
  let side := seen.foldl (fun s (t : Float × Float × Float × Float) => s + t.2.2.2) 0
  let turn := times (2 * about) Val.pi
  let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) turn
  let (plain, cos, sin) := first_ a.mean
  match a.root with
  | none =>
    if about = 0 then throw "a crossing that comes back without going round"
    return ⟨about, true, turn, plain, cos, sin, fun _ _ => .ok 0, first_, (-1, 1)⟩
  | some (p, q, r) =>
    if about ≠ 0 then
      let n := if side > 0 then about else -about
      let root := fun (w : Weight) (sine : Bool) => do if sine then return (0 : Val) else return times (2 * n) (← Val.swing w p q r (-1) 1)
      return ⟨about, side > 0, turn, plain + (← root .one false), cos + (← root .cos false), sin, root, first_, (-1, 1)⟩
    -- It goes there along one root and back along the other, between the angles where they are one.
    let way : Int := if steps.foldl (fun s (t : Float × Float) => s + t.1 * t.2) 0 > 0 then 1 else -1
    let (x, y, _, _) := seen.foldl (fun (s t : Float × Float × Float × Float) => if t.2.2.2.abs > s.2.2.2.abs then t else s) (0, 0, 0, 0)
    let here := Surd.ofRat (floatRat x)
    let lo := (roots.filter fun s => Surd.lt s here).foldl (fun a s => if Surd.lt a s then s else a) (-1)
    let hi := (roots.filter fun s => Surd.lt here s).foldl (fun a s => if Surd.lt s a then s else a) 1
    -- (Such a stretch is two of one size, if it goes on over the top of the cosine or the bottom: not where the roots are one
    -- there, as at a point that the surfaces touch in.)
    let over := fun (s t : Surd) => s = t && !(p + q * t + r).isZero
    let both := over lo (-1) || over hi 1
    if both && lo = -1 && hi = 1 then throw "a crossing that turns back nowhere"
    let root := fun (w : Weight) (sine : Bool) => do
      if !sine then return times (if both then 4 * way else 2 * way) (← Val.swing w p q r lo hi)
      if both then return 0
      let up := if w == .cos then Face.rootFirst else Face.rootSum
      return times (if y > 0 then 2 * way else -2 * way) ((← up p q r hi) - (← up p q r lo))
    return ⟨0, true, 0, ← root .one false, ← root .cos false, ← root .one true, root, first_, (lo, hi)⟩
end LeanKernel
