/-
The curve a round cylinder and a surface of the second degree cross in, or a cone and a ball: along the cylinder's line at an
angle `θ` the surface is `A z² + B z + C`, so that the curve stands at `z = m ± √D`, `m` and `D` made of the angle's cosine and
sine. Where it meets a further surface is told exactly, by the roots of a polynomial in the tangent of half the angle.
-/
import LeanKernel.Alg
namespace LeanKernel

abbrev Res := Except String

/-- A root that is needed exactly, or the reason there is none. -/
def rootOf (what : String) (x : Surd) : Res Surd :=
  match x.root? with
  | some r => .ok r
  | none => .error s!"{what}: the root of {x}, which is below zero or of numbers too long"

/-- An angle, by its cosine and sine. -/
abbrev Turn := Surd × Surd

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
deriving BEq, DecidableEq, Repr, Inhabited

/-- A polynomial in `w`, how far a crossing is from its mean, its numbers `Turned`: what a surface comes to along a crossing. -/
structure Wed where
  c : List Turned

namespace Wed
def zero : Turned := ⟨⟨[]⟩, 0⟩
def zip (f : Turned → Turned → Turned) : List Turned → List Turned → List Turned
  | [], b => b.map (f zero)
  | x :: a, b => f x (b.headD zero) :: zip f a b.tail
instance : Arith Wed where
  add a b := ⟨zip (· + ·) a.c b.c⟩
  sub a b := ⟨zip (· - ·) a.c b.c⟩
  mul a b := ⟨a.c.foldr (fun x acc => zip (· + ·) (b.c.map (x * ·)) (zero :: acc)) []⟩
  of x := ⟨[Arith.of x]⟩
/-- `A + B w`, where `w² = d`. -/
def split (a : Wed) (d : Turned) : Turned × Turned := a.c.foldr (fun x (A, B) => (x + d * B, A)) (zero, zero)
end Wed

/-- Its point at the turn `(X, Y)` and so far `w` from its mean, and what is under the root there, the turn by `t`, the tangent of
half the angle from `e` (or, `far`, from `-e`). -/
def Along.onTurn (a : Along) (far : Bool) : V3 Wed × Turned :=
  let k : Surd := if far then -1 else 1
  let X : Turned := ⟨Poly.trim [k, 0, -k], 1⟩
  let Y : Turned := ⟨Poly.trim [0, 2 * k], 1⟩
  let of : Surd → Turned := Arith.of
  let (n, mx, my, xx, yy, xy) := a.mean
  let M := of n + of mx * X + of my * Y + of xx * X * X + of yy * Y * Y + of xy * X * Y
  let D := match a.root with
    | some (p, q, r) => of p * X * X + of q * X + of r
    | none => Wed.zero
  let side := fun (c e f k : Surd) => match a.flare with
    | none => (⟨[of c + of e * X + of f * Y + of k * M, of k]⟩ : Wed)
    | some h => let L := of e * X + of f * Y + of (h * k); ⟨[of c + M * L, L]⟩
  (⟨side a.c.x a.e.x a.f.x a.k.x, side a.c.y a.e.y a.f.y a.k.y, side a.c.z a.e.z a.f.z a.k.z⟩, D)

/-- Where a crossing meets a surface: every place once, and exactly, as the tangent of half its angle, from -1 to 1, from `e` (`false`)
or from `-e` for the half of it further from that (`true`), and on which root: the higher (`true`), the lower, or `none` where the
two are one (where there is one root, it is the higher). Each between two numbers between which the crossing is all there, on that root. None where it lies in the surface. -/
def Along.meets (a : Along) (s : Surf) : Res (Option (List (Bool × Alg × Option Bool))) := do
  let chart := fun (far : Bool) => (do
    let (p, D) := a.onTurn far
    let (A, B) := (s.poly (α := Wed) p).split D
    let one := a.root.isNone
    if A.num.isZero && (one || B.num.isZero) then return none
    let R := if one then A else A * A - B * B * D
    if R.num.isZero then throw "a crossing one root of which lies in a surface"
    -- (Each between two numbers with no root of `D` between them but where it is one of `R`: any number there is on it.)
    let some l := (if one then R else R * D).num.roots | throw "the roots of a polynomial were not told apart"
    let l := if one then l else l.filter fun x => x.sign R.num == 0
    let l := l.filter fun x => if far then x.cmpRat (-1) > 0 && x.cmpRat 1 < 0 else x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0
    return some (l.flatMap fun x =>
      if one then [(far, x, some true)]
      else if x.sign B.num == 0 then
        let d := x.sign D.num
        if d < 0 then [] else if d == 0 then [(far, x, none)] else [(far, x, some true), (far, x, some false)]
      else
        let ab := x.sign (A * B).num
        if ab == 0 then [(far, x, none)] else [(far, x, some (ab < 0))]) : Res (Option (List (Bool × Alg × Option Bool))))
  let (some near, some far) := (← chart false, ← chart true) | return none
  return some (near ++ far)

/-- The angle a point is at, by its cosine and sine, and how far on. -/
def Along.place (a : Along) (p : P3) : (Surd × Surd) × Surd :=
  let d := p - a.c
  let z := d.dot a.k
  match a.flare with
  | none => let r2 := a.e.dot a.e; ((d.dot a.e / r2, d.dot a.f / r2), z)
  | some h => ((d.dot a.e * h / z, d.dot a.f * h / z), z / h)

/-- A frame about a round cylinder's axis `a`, its radius `√r2`: the axis's way `k`, of length one, and `u` and `v` square to it
and to each other, as long as the radius. -/
def cylFrame (a : P3) (r2 : Surd) : Res (P3 × P3 × P3) := do
  let of := rootOf "a crossing's frame"
  let k := a.smul (← of (a.dot a)).inv
  let u := if k.x.isZero && k.y.isZero then (vec 1 0 0 : P3) else vec (-k.y) k.x 0
  let u := u.smul (← of (r2 / u.dot u))
  return (k, u, k.cross u)

/-- A surface's polynomial about the frame `c`, `u`, `v`, `k`, as one of the second degree, by its values at ten places: its
numbers `n`, `x`, `y`, `z`, `xx`, `yy`, `zz`, `xy`, `xz`, `yz`. -/
def Surf.tenAt (t : Surf) (c u v k : P3) : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd :=
  let at_ := fun (x y z : Surd) => t.poly (c + u.smul x + v.smul y + k.smul z)
  let n := at_ 0 0 0
  let pair := fun (p q : Surd) => ((p - q) / 2, (p + q) / 2 - n)
  let (x, xx) := pair (at_ 1 0 0) (at_ (-1) 0 0)
  let (y, yy) := pair (at_ 0 1 0) (at_ 0 (-1) 0)
  let (z, zz) := pair (at_ 0 0 1) (at_ 0 0 (-1))
  (n, x, y, z, xx, yy, zz, at_ 1 1 0 - n - x - xx - y - yy, at_ 1 0 1 - n - x - xx - z - zz, at_ 0 1 1 - n - y - yy - z - zz)

/-- The way, of length one, that `dx cos + dy sin + dxx cos² + dxy cos sin + dyy sin²` may be alike on both sides of: that of
`(dx, dy)`, backwards so that the part by the cosine falls; with none, an axis of the part of the second degree. -/
def alikeWay (dx dy dxx dyy dxy : Surd) : Res (Surd × Surd) := do
  let of := rootOf "a crossing's frame"
  let (p, q) : Surd × Surd ←
    if !(dx.isZero && dy.isZero) then pure (-dx, -dy)
    else if dxy.isZero then pure (1, 0)
    else do let h := dxx - dyy; pure (h + (← of (h * h + dxy * dxy)), dxy)
  let len ← of (p * p + q * q)
  return (p / len, q / len)

/-- The crossing of a round cylinder, its frame `c`, `k`, `u`, `v`, with the quadric of the numbers `q` about that frame. -/
def crossedIn (c k u v : P3) (q : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd) : Res Along := do
  let (n, x, y, z, xx, yy, zz, xy, xz, yz) := q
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
  let (p, q) ← alikeWay dx dy dxx dyy dxy
  if !(q * dx - p * dy).isZero || !(2 * p * q * (dyy - dxx) + (p * p - q * q) * dxy).isZero then
    throw "a crossing that is not alike on two sides is not measured"
  let along := dxx * p * p + dxy * p * q + dyy * q * q
  let aside := dxx * q * q - dxy * p * q + dyy * p * p
  let m := fun (a : Surd) => -a / (2 * zz)
  return ⟨c, k, u.smul p + v.smul q, v.smul p - u.smul q, (m z, m (xz * p + yz * q), m (yz * p - xz * q), 0, 0, 0),
    some (along - aside, dx * p + dy * q, (z * z - 4 * zz * n) / w + aside), none⟩

/-- The crossing of the cone at `c` along `a`, its slope's square `k2`, with the ball about `o`, its radius's square `r2`. -/
def crossedCone (c a : P3) (k2 : Surd) (o : P3) (r2 : Surd) : Res Along := do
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

/-- The curve that a cylinder and a surface of the second degree cross in. -/
def Surf.crossed (s t : Surf) : Res Along := do
  if let (.cone c a k2, .sphere o r2) := (s, t) then return ← crossedCone c a k2 o r2
  let .cyl c a r2 := s | throw "a crossing with no round cylinder in it is not measured"
  -- (It is told by its polynomial at ten places, which tell no more than one of the second degree.)
  unless t.second do throw s!"a cylinder's crossing with {t.told}, not of the second degree, is not measured"
  let (k, u, v) ← cylFrame a r2
  crossedIn c k u v (t.tenAt c u v k)

/-- Its mean at a turn, and how fast that changes as the angle grows. -/
def Along.level (a : Along) (x y : Surd) : Surd × Surd :=
  let (n, mx, my, xx, yy, xy) := a.mean
  (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y,
    my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y))

/-- What is under its root at a turn, and how fast that changes as the angle grows; nothing where it has none. -/
def Along.under (a : Along) (x y : Surd) : Surd × Surd :=
  match a.root with
  | some (p, q, r) => (p * x * x + q * x + r, -(2 * p * x + q) * y)
  | none => (0, 0)

/-- Its point at a turn on the higher root or the lower: none where it has none there. -/
def Along.at (a : Along) (x y : Surd) (high : Bool) : Option P3 := do
  let w ← if a.root.isNone then some 0 else (a.under x y).1.root?
  let z := (a.level x y).1 + (if high then w else -w)
  match a.flare with
  | none => some (a.c + a.e.smul x + a.f.smul y + a.k.smul z)
  | some h => some (a.c + (a.e.smul x + a.f.smul y + a.k.smul h).smul z)

/-- The way it goes at a turn on the higher root or the lower, so long as twice the root: counter-clockwise along the higher root
and back along the lower, which is one way along it where they are one, turning back there. -/
def Along.way (a : Along) (x y : Surd) (high : Bool) : Option P3 := do
  let (m, m') := a.level x y
  let (d, d') := a.under x y
  let w ← if a.root.isNone then some 0 else d.root?
  let (two, w, d') := if a.root.isNone then ((1 : Surd), (0 : Surd), (0 : Surd)) else (2 * w, (if high then w else -w), if high then d' else -d')
  let turn := a.e.smul (-y) + a.f.smul x
  let v := match a.flare with
    | none => turn.smul two + a.k.smul (two * m' + d')
    | some h => (a.e.smul x + a.f.smul y + a.k.smul h).smul (two * m' + d') + turn.smul (two * (m + w))
  some (if high || a.root.isNone then v else -v)

/-- The turn of the tangent `t` of half the angle from `e`, or `far` from `-e`. -/
def turnOf (far : Bool) (t : Rat) : Turn :=
  let d := 1 + t * t
  let k : Rat := if far then -1 else 1
  (Surd.ofRat (k * (1 - t * t) / d), Surd.ofRat (k * (2 * t) / d))

/-- The way it goes at a turn on a root, as `Along.way`; where the roots cross there, along it on the one side (`true` the
counter-clockwise) or the other, where the root goes on by so much that what is under it grows as its square. -/
def Along.wayOn (a : Along) (x y : Surd) (high : Bool) (side : Option Bool) : Option P3 := do
  let (d, d') := a.under x y
  let some sd := side | a.way x y high
  let some (p, q, _) := a.root | a.way x y high
  if !(d.isZero && d'.isZero) then return ← a.way x y high
  -- (`√D` goes on as `g |θ - θ₀|`, `2 g²` the rate of `D'`.)
  let g ← ((2 * p * y * y - (2 * p * x + q) * x) / 2).root?
  let (m, m') := a.level x y
  let w' := if sd == high then g else -g
  let turn := a.e.smul (-y) + a.f.smul x
  let v := match a.flare with
    | none => turn + a.k.smul (m' + w')
    | some h => (a.e.smul x + a.f.smul y + a.k.smul h).smul (m' + w') + turn.smul m
  return if high then v else -v

/-- A box all of it is in. -/
def Along.box (a : Along) : Box :=
  let one : Iv := ⟨-1, 1⟩
  let of : Surd → Iv := Iv.ofSurd
  let (n, mx, my, xx, yy, xy) := a.mean
  let m := of n + of mx * one + of my * one + of xx * one * one + of yy * one * one + of xy * one * one
  let reach : Rat := match a.root with
    | some (p, q, r) => let d := of p * one * one + of q * one + of r; if d.hi ≤ 0 then 0 else Iv.sqrtHi d.hi
    | none => 0
  let z : Iv := ⟨m.lo - reach, m.hi + reach⟩
  let v : V3 Iv := V3.of a.c + match a.flare with
    | none => (V3.of a.e).smul one + (V3.of a.f).smul one + (V3.of a.k).smul z
    | some h => ((V3.of a.e).smul one + (V3.of a.f).smul one + (V3.of a.k).smul (of h)).smul z
  ⟨(v.x.lo, v.y.lo, v.z.lo), (v.x.hi, v.y.hi, v.z.hi)⟩

/-- Where what is under a crossing's root, `p c² + q c + r` in the cosine `c`, is nothing at `c`, once or twice of the cosine:
the turns there, where it turns back from the one root to the other (`false`) or where they cross (`true`). At a cosine of 1
or -1 a root of it once is one twice of the angle: one where it goes on on both sides; none where neither, the crossing that
point alone. -/
def backsAt (p q c : Surd) (twice : Bool) : Option (List (Turn × Bool)) := do
  if (c - 1).sign > 0 || (c + 1).sign < 0 then return []
  let s ← (1 - c * c).root?
  if !s.isZero then
    return if twice then (if p.sign > 0 then [((c, s), true), ((c, -s), true)] else []) else [((c, s), false), ((c, -s), false)]
  -- (Within, the cosine is below 1 or above -1.)
  let rising := if twice then p.sign > 0 else (2 * p * c + q).sign * c.sign < 0
  return if rising then [((c, (0 : Surd)), true)] else []

/-- The turns where its two roots are one (`backsAt`), what is under the root being of the cosine alone: where a quadratic in it
is nothing. None where the numbers are too long. -/
def Along.backs (a : Along) : Option (List (Turn × Bool)) := do
  let some (p, q, r) := a.root | some []
  if p.isZero then
    if q.isZero then return []
    return ← backsAt p q (-r / q) false
  let disc := q * q - 4 * p * r
  if disc.sign < 0 then return []
  if disc.isZero then return ← backsAt p q (-q / (2 * p)) true
  let root ← disc.root?
  return (← backsAt p q ((-q + root) / (2 * p)) false) ++ (← backsAt p q ((-q - root) / (2 * p)) false)

/-- The turn from `a` to `b`. -/
def turnFrom {α : Type} [Add α] [Sub α] [Mul α] (a b : α × α) : α × α :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

/-- How far on from `a` a turn is, the one way about or the other, as an order: on to the half turn first, by the cosine, and
then on. `none` for `a` itself. -/
def Turn.ahead (a : Turn) (ccw : Bool) (x : Turn) : Option (Bool × Surd) :=
  let (c, s) := if ccw then turnFrom a x else turnFrom x a
  if s.isZero && c.sign > 0 then none
  else if s.sign > 0 || s.isZero then some (true, -c) else some (false, c)

def Turn.before (k l : Bool × Surd) : Bool := if k.1 != l.1 then k.1 else Surd.lt k.2 l.2

/-- Of some things, the first by a key (`Turn.before`), none for those with no key; of two alike, the one seen first. -/
def firstBy {β : Type} (key : β → Option (Bool × Surd)) (l : List β) : Option (β × (Bool × Surd)) :=
  l.foldl (fun b t => match key t, b with
    | none, _ => b
    | some k, none => some (t, k)
    | some k, some (_, k') => if Turn.before k k' then some (t, k) else b) none

/-- Of some corners, each a turn and the root it is on (`none` where it is on both), the first on from a turn along a root, the
way it goes there: all round to the turn itself last. -/
def Along.next (corners : List (Turn × Option Bool)) (pos : Turn) (high : Bool) : Option (Turn × Option Bool) :=
  let at_ := fun (x : Turn) => (x.1 - pos.1).isZero && (x.2 - pos.2).isZero
  let key := fun (x : Turn) => if at_ x then some (false, (1 : Surd)) else Turn.ahead pos high x
  (firstBy (key ·.1) (corners.filter fun (_, h) => h.all (· == high))).map (·.1)

/-- A box all of a piece of it is in: on a root, from one turn the way it goes along that root to another. -/
def Along.arcBox (a : Along) (high : Bool) (x y : Turn) : V3 Iv :=
  let of : Surd → Iv := Iv.ofSurd
  -- (The cosine and sine over it: those at its ends, and 1 or -1 where it passes a quarter turn at which they are.)
  let to := Turn.ahead x high y
  let passes := fun (t : Turn) => match Turn.ahead x high t, to with
    | some k, some l => !Turn.before l k
    | _, none => true
    | none, _ => true
  let span := fun (u v : Surd) (top bottom : Bool) =>
    let (i, j) := (of u, of v)
    (⟨if bottom then -1 else min i.lo j.lo, if top then 1 else max i.hi j.hi⟩ : Iv)
  let c := span x.1 y.1 (passes (1, 0)) (passes (-1, 0))
  let s := span x.2 y.2 (passes (0, 1)) (passes (0, -1))
  let (n, mx, my, xx, yy, xy) := a.mean
  let m := of n + of mx * c + of my * s + of xx * c * c + of yy * s * s + of xy * c * s
  let w : Iv := match a.root with
    | none => ⟨0, 0⟩
    | some (p, q, r) =>
      let d := of p * c * c + of q * c + of r
      let (lo, hi) := (if d.lo > 0 then Iv.sqrtLo d.lo else 0, if d.hi > 0 then Iv.sqrtHi d.hi else 0)
      if high then ⟨lo, hi⟩ else ⟨-hi, -lo⟩
  let z := m + w
  V3.of a.c + match a.flare with
    | none => (V3.of a.e).smul c + (V3.of a.f).smul s + (V3.of a.k).smul z
    | some h => ((V3.of a.e).smul c + (V3.of a.f).smul s + (V3.of a.k).smul (of h)).smul z

end LeanKernel
