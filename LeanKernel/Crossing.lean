import LeanKernel.Brep

/-!
# Integrals along intersection curves

In this file we compute exact integrals along the intersection curve of a circular cylinder and another surface, or of a
cone and a sphere, either all the way around or from one exactly known point to another.

Along a ruling of a cylinder at angle `θ`, a quadric is `A z² + B z + C`, so the curve lies at `z = m ± √D`, with `m`
and `D` built from the cosine and sine of the angle. The faces on either side of the curve are measured by `∮ z dθ`,
`∮ z cos θ dθ` and `∮ z sin θ dθ`, and on a sphere by `∮ z dφ` about its centre. The part `m` gives a term in `π`, and
the root gives an elliptic integral, or a closed form where the curve passes through a point where the surfaces are
tangent. On a ruling of a cone, `z` is the distance out from the apex. A sphere is quadratic in that too, and there we
also need `∮ z² dθ`.

We decide exactly which of the two roots a branch follows, and in which direction, from its start point and its
direction there. It follows its root to an angle where the two roots coincide, turns back along the other, and so on to
its end.

## Main definitions

* `Round`: the integrals over a branch of an intersection curve.
* `Along.walk`: the legs of a branch between two angles, each along one root.
* `Along.round`: the integrals over a branch, from its start point and its direction there.
* `Val.firstKind`, `Val.secondKind`: incomplete elliptic integrals of the first and second kind.
* `Val.ellipsoid`: the surface area of an ellipsoid.

## Tags

intersection curve, cylinder, cone, sphere, quadric, elliptic integral, exact integral
-/

namespace LeanKernel

def Face.signed (out : Bool) (v : Val) : Val := if out then v else -v

/-- The integral `∫ √(a h² + b h + c) dh` up to `h`, from a lower limit that is the same for all `h`. -/
def Face.rootSum (a b c h : Surd) : Res Val := do
  let of := rootOf "a quadric's slant"
  let r ← of (a * h * h + b * h + c)
  if a.isZero then
    return if b.isZero then r * h else 2 * r * r * r / (3 * b)
  -- These are `2 a h + b` and the discriminant, which measures how far the quadratic is from a perfect square.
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

/-- The integral `∫ h √(a h² + b h + c) dh` up to `h`, from a lower limit that is the same for all `h`. -/
def Face.rootFirst (a b c h : Surd) : Res Val := do
  let r ← rootOf "a crossing's slant" (a * h * h + b * h + c)
  if !a.isZero then return Val.ofSurd (r * r * r / (3 * a)) - Val.ofSurd (b / (2 * a)) * (← rootSum a b c h)
  return Val.ofSurd (if b.isZero then r * h * h / 2 else 2 * r * r * r * (3 * b * h - 2 * c) / (15 * b * b))

/-- `Val.swingAtom w p q r lo hi` is `Val.swing w p q r lo hi` written as an elliptic integral. The root of the first
nonzero one of `|p|`, `|q|` and `|r|` is factored out, so that what remains is the same for every multiple of the
radicand. -/
def Val.swingAtom (w : Weight) (p q r lo hi : Surd) : Res Val := do
  let m := if !p.isZero then p.abs else if !q.isZero then q.abs else r.abs
  -- A weight of one over something negative is, from the other side, one over something positive. A weight that is
  -- the same from both sides is evaluated on the side it has more of.
  let back : Bool := match w with | .over k => k.sign < 0 | _ => q.sign > 0 || q.isZero && (lo + hi).sign < 0
  let odd := w matches .cos | .over _
  let w := match w with | .over k => if back then .over (-k) else w | _ => w
  let (q, lo, hi) := if back then (-q, -hi, -lo) else (q, lo, hi)
  let one : Surd := if back && odd then -1 else 1
  return ⟨[(⟨0, [], [⟨w, p / m, q / m, r / m, lo, hi⟩]⟩, one * (← rootOf "a crossing's integral" m))]⟩

/-- `Val.halfPart a b s` is the pair of integrals `∫ √(a + b x²) dx` and `∫ (2 x² - 1) √(a + b x²) dx` up to `x`, the
cosine of half the angle whose cosine is `s`, from a lower limit that is the same for all `x`. -/
def Val.halfPart (a b s : Surd) : Res (Val × Val) := do
  let of := rootOf "a crossing's integral"
  let x ← of ((1 + s) / 2)
  let plain ← Face.rootSum b 0 a x
  let root ← of (a + b * x * x)
  let square := if b.isZero then Val.ofSurd (root * x * x * x / 3) else
    Val.ofSurd (x * root * root * root / (4 * b)) - Val.ofSurd (a / (4 * b)) * plain
  return (plain, 2 * square - plain)

/-- `Val.swingHalf p q' r lo hi` is `Val.swing` with the weights one and the cosine, where the radicand, with middle
coefficient `q'`, is `(1 - s) (r - p s)`. Let `x` be the cosine of the half angle. Then the root is
`√2 √(1 - x²) √(a + b x²)`, and the angle changes by `2 dx / √(1 - x²)`. It is `none` for any other radicand. -/
def Val.swingHalf (p q' r lo hi : Surd) : Res (Option (Val × Val)) := do
  if !(p + q' + r).isZero then return none
  let (a, b) := (r + p, -2 * p)
  let l ← Val.halfPart a b lo; let h ← Val.halfPart a b hi
  let k := Val.ofSurd (2 * Surd.sqrtRat 2)
  return some (k * (h.1 - l.1), k * (h.2 - l.2))

/-- The integral `∫ √(p s² + q s + r) dθ`, with `s = cos θ`, over the angles in [0, `π`] where `s` runs from `lo` to
`hi`, times the weight `w`. -/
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

/-- The incomplete elliptic integral of the first kind, `∫ dθ / √(1 - m sin² θ)` up to the angle whose sine is `s`, for
`m` in $[0, 1]$ and `s` in $[0, 1)$. From the other side of a right angle, in terms of the cosine `u`, it is the root of
`1 - m u²` over that, which is one half of `1 / (1 - √m u)` and of `1 / (1 + √m u)`. -/
def Val.firstKind (m s : Surd) : Res Val := do
  let of := rootOf "an elliptic integral's modulus"
  if m.isZero then return Val.ofSurd (Surd.ofRat (1 / 2)) * Val.pi - Val.acos s
  if (1 - m).isZero then return Val.acosh (← of (1 - s * s)).inv
  let k := (← of m).inv
  return Val.ofSurd (k / 2) * (← Val.swing (.over k) (-m) 0 1 (-s) s)

/-- The incomplete elliptic integral of the second kind, `∫ √(1 - m sin² θ) dθ`, up to the same angle. -/
def Val.secondKind (m s : Surd) : Res Val := Val.swing .one (-m) 0 1 0 s

/-- The surface area of an ellipsoid from its semi-axes, by **Legendre's formula**, with `a` the longest semi-axis, `c`
the shortest, and `cos φ = c / a`. -/
def Val.ellipsoid (l : List Surd) : Res Val := do
  let [c, b, a] := l.mergeSort fun a b => !Surd.lt b a | refuse .unsupported "an ellipsoid of other than three half axes"
  if (a - c).isZero then return Val.ofSurd (4 * a * a) * Val.pi
  let s2 := 1 - c * c / (a * a)
  let s ← rootOf "an ellipsoid's half axes" s2
  let m := (b * b - c * c) / (b * b * s2)
  return 2 * Val.pi * Val.ofSurd (c * c) + Val.ofSurd (2 * a * b / s) * Val.pi *
    (Val.ofSurd s2 * (← Val.secondKind m s) + Val.ofSurd (1 - s2) * (← Val.firstKind m s))

/-- The angle from the direction `a` on to `b`, in $(0, 2π]$. From a direction to itself it is a full revolution. -/
def Coedge.angle (a b : Turn) : Val :=
  let (c, s) := turnFrom a b
  if s.sign < 0 || s.isZero && c.sign > 0 then 2 * Val.pi - Val.acos c else Val.acos c

/-- The integrals over a branch of an intersection curve. They record how many times it winds around the cylinder if
it closes, whether it follows the higher root all the way, its turn angle, and `∫ z dθ`, `∫ z cos θ dθ` and
`∫ z sin θ dθ`. -/
structure Round where
  about : Int
  high : Bool
  turn : Val
  plain : Val
  cos : Val
  sin : Val
  /-- The root's part, with a weight, and times the sine when the flag is `true`. -/
  root : Weight → Bool → Res Val
  /-- The integral of a part without a root, whose coefficients are given as in `Along.mean`. The result is the
  integral plain, times the cosine, and times the sine. -/
  first : Surd × Surd × Surd × Surd × Surd × Surd → Val × Val × Val
  /-- The range of cosines it covers, where it does not go around. -/
  span : Surd × Surd
  /-- For a branch with ends, its legs, each along one root (`true` for the higher) in one direction (`true` for
  counter-clockwise), from one angle to another. -/
  legs : List (Bool × Bool × Turn × Turn) := []

/-- The integral of the root-free part of the height from the angle `from_` to `to`, over the given turn. -/
def Along.first (a : Along) (from_ to : Turn) (turn : Val) : Val × Val × Val :=
  let d := fun (g : Surd → Surd → Surd) => Val.ofSurd (g to.1 to.2 - g from_.1 from_.2)
  let half := Val.ofSurd (Surd.ofRat (1 / 2)) * turn
  let third := Surd.ofRat (1 / 3)
  let (n, x, y, xx, yy, xy) := a.mean
  -- These are the integrals `∫ cosⁱ sinʲ dθ`.
  let c := d fun _ s => s; let s := d fun c _ => -c
  let cc := half + d fun c s => s * c / 2; let ss := half - d fun c s => s * c / 2; let cs := d fun _ s => s * s / 2
  let ccc := d fun _ s => s - third * s * s * s; let ccs := d fun c _ => -(third * c * c * c)
  let css := d fun _ s => third * s * s * s; let sss := d fun c _ => third * c * c * c - c
  let all := fun (a b c d e f : Val) => Val.sum [n * a, x * b, y * c, xx * d, yy * e, xy * f]
  (all turn c s cc ss cs, all c cc cs ccc css ccs, all s cs ss ccs sss css)

/-- `sweptHalf p q r w sine above lo hi` is the integral of the root over the cosines from `lo` to `hi` on one half of
the circle, above the line through the axis or below it as `above` says, with the weight `w`, or times the sine when
`sine` holds. -/
def sweptHalf (p q r : Surd) (w : Weight) (sine above : Bool) (lo hi : Surd) : Res Val :=
  if !sine then Val.swing w p q r lo hi else do
    let up := if w == .cos then Face.rootFirst else Face.rootSum
    let v := (← up p q r hi) - (← up p q r lo)
    pure (if above then v else -v)

/-- The integral of the root from one angle on to another, counter-clockwise and less than a full revolution, with the
weight `w`. When `sine` holds it is also times the sine, and then with no weight other than the cosine. -/
def swept (p q r : Surd) (w : Weight) (sine : Bool) : Nat → Turn → Turn → Res Val
  | 0, _, _ => refuse .unsupported "a turn with no end"
  | fuel + 1, a, b => do
    -- While the sine keeps one sign, the cosine determines the angle.
    let above := a.2.sign > 0 || a.2.isZero && a.1.sign > 0
    let there := if above then b.2.sign ≥ 0 && Surd.lt b.1 a.1 else (b.2.sign < 0 || b.1 == 1) && Surd.lt a.1 b.1
    let stop : Surd := if there then b.1 else if above then -1 else 1
    let (lo, hi) := if above then (stop, a.1) else (a.1, stop)
    let here ← sweptHalf p q r w sine above lo hi
    if there || b.1 == stop && b.2.isZero then return here
    return here + (← swept p q r w sine fuel (stop, 0) b)

/-- `Turn.first pos ccw l` is the first angle of `l` after `pos` in the direction `ccw`, other than `pos` itself,
together with how far on it is. -/
def Turn.first (pos : Turn) (ccw : Bool) (l : List Turn) : Option (Turn × (Bool × Surd)) :=
  firstBy (Turn.ahead pos ccw) l

/-- `Along.walk backs through to toAt fuel pos high ccw` lists the legs of a branch from the angle `pos` to `to`, each
along one root (`true` for the higher) in one direction (`true` for counter-clockwise). From `pos` it goes on to the
first angle of `backs`, where the roots coincide, and turns back there along the other root, until it reaches `to` on
the root `toAt` (`none` where the roots coincide there). A branch through an angle of `through`, where the roots cross,
is not measured. -/
def Along.walk (backs through : List Turn) (to : Turn) (toAt : Option Bool) :
    Nat → Turn → Bool → Bool → Res (List (Bool × Bool × Turn × Turn))
  | 0, _, _, _ => refuse .undecided "a crossing that does not come to its end"
  | fuel + 1, pos, high, ccw => do
    let key := Turn.ahead pos ccw
    let first := Turn.first pos ccw
    let not_before := fun (k : Bool × Surd) (o : Option (Turn × (Bool × Surd))) => o.all fun (_, k') => !Turn.before k' k
    if toAt.all (· == high) then
      if let some k := key to then
        if not_before k (first backs) && not_before k (first through) then return [(high, ccw, pos, to)]
    let some (t, k) := first backs | refuse .undecided "a crossing that does not come to its end"
    if !not_before k (first through) then
      .error { kind := .unsupported, why := "a crossing that goes on through where it touches is not measured" }
    return (high, ccw, pos, t) :: (← Along.walk backs through to toAt fuel t (!high) (!ccw))

/-- `a.look start way` describes the branch at the point `start`, moving in the direction `way`. It returns the angle,
the offset from the mean, the rate of turning about the axis per unit of `way`, and the rate of moving away from the
mean. -/
def Along.look (a : Along) (start way : P3) : Turn × Surd × Surd × Surd :=
  let (n, mx, my, xx, yy, xy) := a.mean
  let (at_, z) := a.place start
  let d := start - a.c
  let (x, y) := (d.dot a.e, d.dot a.f)
  let spin := (x * way.dot a.f - y * way.dot a.e) / (x * x + y * y)
  let rise := way.dot a.k / a.flare.getD 1
  let slope := at_.1 * (my + 2 * yy * at_.2 + xy * at_.1) - at_.2 * (mx + 2 * xx * at_.1 + xy * at_.2)
  (at_, z - (n + mx * at_.1 + my * at_.2 + xx * at_.1 * at_.1 + yy * at_.2 * at_.2 + xy * at_.1 * at_.2), spin, rise - slope * spin)

/-- The integrals over a branch, from its start point `start`, its direction `way` there, and its ends if it does not
close. A closed branch is evaluated at whichever of its `knots` best decides the root it is on (or, without a root, its
direction): the one farthest from the mean. -/
def Along.round (a : Along) (start way : P3) (knots : List (P3 × P3)) (ends : Option (P3 × P3)) : Res Round := do
  let (n, mx, my, xx, yy, xy) := a.mean
  let level := fun ((x, y) : Turn) => n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y
  let best := fun (f : Turn × Surd × Surd × Surd → Surd) =>
    knots.foldl (fun (b : P3 × P3) k => if Surd.lt (f (a.look b.1 b.2)).abs (f (a.look k.1 k.2)).abs then k else b) (start, way)
  let (start, way) := if ends.isSome then (start, way) else best fun l => if a.root.isNone then l.2.2.1 else l.2.1
  let (at_, off, spin, leaves) := a.look start way
  -- It is on the higher root or the lower according to its offset from the mean, or, where that is zero, according
  -- to the rate at which it moves away from the mean.
  let high : Bool := if off.isZero then leaves.sign > 0 else off.sign > 0
  let times := fun (n : Int) (v : Val) => (Val.ofSurd (Surd.ofRat n)) * v
  match a.root with
  | none =>
    if spin.isZero then refuse .unsupported "a crossing that does not go about its cylinder"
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
  -- Where the radicand has a double zero, or a zero at the maximum or minimum of the cosine, the roots cross each other
  -- and the curve does not turn back.
  let crosses := fun ((s, y) : Turn) => ((2 * p * s + q) * y).isZero
  let (through, backs) := places.partition crosses
  -- The direction it starts in. Where it starts at a turning point, it goes toward where the radicand is positive.
  let ccw : Bool ← if !spin.isZero then pure (spin.sign > 0) else do
    let grows := 2 * p * at_.1 + q
    if grows.isZero || at_.2.isZero then refuse .unsupported "a crossing that sets out along its cylinder's line"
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
    -- It follows one root all the way around.
    let about : Int := if ccw then 1 else -1
    let turn := times (2 * about) Val.pi
    let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) turn
    let (plain, cos, sin) := first_ a.mean
    let n := if high then about else -about
    let root := fun (w : Weight) (sine : Bool) => do if sine then return (0 : Val) else return times (2 * n) (← Val.swing w p q r (-1) 1)
    return ⟨about, high, turn, plain + (← root .one false), cos + (← root .cos false), sin, root, first_, (-1, 1), []⟩
  -- It goes out along one root and back along the other, between the cosines around its start point where they
  -- coincide. At one of those cosines, it goes toward the side it starts toward.
  let first_ := fun m => ({ a with mean := m }).first (1, 0) (1, 0) 0
  let (s, t) := at_
  let up : Bool := if t.isZero then s.sign < 0 else ccw == decide (t.sign < 0)
  let at_root := roots.any (· == s)
  let lo := if at_root && up then s else (roots.filter fun x => Surd.lt x s).foldl (fun a x => if Surd.lt a x then x else a) (-1)
  let hi := if at_root && !up then s else (roots.filter fun x => Surd.lt s x).foldl (fun a x => if Surd.lt x a then x else a) 1
  let way : Int := if high == ccw then 1 else -1
  let above : Bool := if t.isZero then ccw == decide (s.sign > 0) else t.sign > 0
  -- Such a stretch is two equal halves if it continues past the cosine's maximum or minimum, except where the roots
  -- coincide there, as at a point where the surfaces are tangent.
  let over := fun (s t : Surd) => s == t && !(p + q * t + r).isZero
  let both := over lo (-1) || over hi 1
  if both && lo == -1 && hi == 1 then refuse .unsupported "a crossing that turns back nowhere"
  let root := fun (w : Weight) (sine : Bool) => do
    if !sine then return times (if both then 4 * way else 2 * way) (← Val.swing w p q r lo hi)
    if both then return 0
    let up := if w == .cos then Face.rootFirst else Face.rootSum
    return times (if above then 2 * way else -2 * way) ((← up p q r hi) - (← up p q r lo))
  return ⟨0, true, 0, ← root .one false, ← root .cos false, ← root .one true, root, first_, (lo, hi), []⟩
end LeanKernel
