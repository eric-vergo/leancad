/-
What a closed curve that a round cylinder and another surface cross in comes to, exactly.

Along a cylinder's line at an angle `θ` a surface of the second degree is `A z² + B z + C`, so that the curve stands at
`z = m ± √D`, with `m` and `D` made of the angle's cosine and sine. What the faces on either side of it are measured by are
`∮ z dθ`, `∮ z cos θ dθ` and `∮ z sin θ dθ`, and on a ball `∮ z dφ` about its middle: `m` gives a part of `π`, and the root an
elliptic integral, or a closed form where the curve goes through a point in which the surfaces touch.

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

/-- `∫ √(p s² + q s + r) dθ`, `s = cos θ`, over the angles from 0 to `π` with `s` from `lo` to `hi`, times a weight. -/
def Val.swing (w : Weight) (p q r lo hi : Surd) : Res Val := do
  let of := rootOf "a crossing's integral"
  let atom : Res Val := do
    let m := if p.isZero then q.abs else p.abs
    let back := w matches .one | .cos && q.sign > 0
    let (q, lo, hi) := if back then (-q, -hi, -lo) else (q, lo, hi)
    let one : Surd := if back && w == .cos then -1 else 1
    return ⟨[(⟨0, [], [⟨w, p / m, q / m, r / m, lo, hi⟩]⟩, one * (← of m))]⟩
  -- Where the root is of `(1 - s) (r - p s)`, with `x` the cosine of half the angle it is `√2 √(1 - x²) √(a + b x²)`, and the
  -- angle goes by `2 dx / √(1 - x²)`.
  let half := fun (q' lo hi : Surd) => do
    if !(p + q' + r).isZero then return none
    let a := r + p; let b := -2 * p
    let part := fun (s : Surd) => do
      let x ← of ((1 + s) / 2)
      let plain ← Face.rootSum b 0 a x
      let root ← of (a + b * x * x)
      let square := if b.isZero then Val.ofSurd (root * x * x * x / 3) else
        Val.ofSurd (x * root * root * root / (4 * b)) - Val.ofSurd (a / (4 * b)) * plain
      return (plain, 2 * square - plain)
    let l ← part lo; let h ← part hi
    let k := Val.ofSurd (2 * Surd.sqrtRat 2)
    return some (k * (h.1 - l.1), k * (h.2 - l.2))
  match w with
  | .over _ => atom
  | _ =>
    let pick := fun (v : Val × Val) => if w == .one then v.1 else v.2
    if p.isZero && q.isZero then
      let c ← of r
      let sin := fun (s : Surd) => of (1 - s * s)
      return pick (Val.ofSurd c * (Val.acos lo - Val.acos hi), Val.ofSurd (c * ((← sin lo) - (← sin hi))))
    if let some v ← half q lo hi then return pick v
    if let some (v, v') ← half (-q) (-hi) (-lo) then return pick (v, -v')
    atom

/-- A curve on a cylinder by its angle `θ` about the axis, from `e` on to `f`, both as long as the radius: so far along the axis
from the cylinder's point as `m₀ + m₁ cos θ + m₂ sin θ ± √(p cos² θ + q cos θ + r)`, with more of `cos 2θ` and `sin 2θ` in the
first part that tells nothing here. -/
structure Along where
  c : P3
  k : P3
  e : P3
  f : P3
  mean : Surd × Surd × Surd
  /-- The first part at a place, as a float. -/
  level : Float → Float → Float
  root : Option (Surd × Surd × Surd)

/-- The curve that a cylinder and a surface of the second degree cross in. -/
def Surf.crossed (s t : Surf) : Res Along := do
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
    let level := fun (cos sin : Float) => Surd.float (m n) + Surd.float (m x) * cos + Surd.float (m y) * sin +
      Surd.float (m xx) * cos * cos + Surd.float (m yy) * sin * sin + Surd.float (m xy) * cos * sin
    return ⟨c, k, u, v, (m (n + (xx + yy) / 2), m x, m y), level, none⟩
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
  let (m0, m1, m2) := (m z, m (xz * p + yz * q), m (yz * p - xz * q))
  return ⟨c, k, u.smul p + v.smul q, v.smul p - u.smul q, (m0, m1, m2),
    fun cos sin => Surd.float m0 + Surd.float m1 * cos + Surd.float m2 * sin,
    some (along - aside, dx * p + dy * q, (z * z - 4 * zz * n) / w + aside)⟩

/-- What a closed run of a crossing comes to: how often it goes about the cylinder, whether along the higher root, and `∮ z dθ`,
`∮ z cos θ dθ` and `∮ z sin θ dθ`. -/
structure Round where
  about : Int
  high : Bool
  plain : Val
  cos : Val
  sin : Val
  /-- The part that is the root's, with a weight. -/
  root : Weight → Res Val

/-- A run by the points it goes through. -/
def Along.round (a : Along) (points : List F3) : Res Round := do
  let (c, k, e, f) := (P3.float a.c, P3.float a.k, P3.float a.e, P3.float a.f)
  let r2 := e.dot e
  let seen := points.map fun p =>
    let d := p - c
    let (x, y) := (d.dot e / r2, d.dot f / r2)
    (x, y, d.dot k, d.dot k - a.level x y)
  let steps := (seen.zip (seen.drop 1)).map fun ((x, y, z, _), (x', y', z', _)) =>
    ((x * y' - y * x').atan2 (x * x' + y * y'), (z + z') / 2)
  let turned := steps.foldl (fun s (t : Float × Float) => s + t.1) 0
  let full := 2 * Float.acos (-1)
  let about : Int := if turned > full / 2 then 1 else if turned < -(full / 2) then -1 else 0
  let side := seen.foldl (fun s (t : Float × Float × Float × Float) => s + t.2.2.2) 0
  let (m0, m1, m2) := a.mean
  let times := fun (n : Int) (v : Val) => (Val.ofSurd (Surd.ofRat n)) * v
  match a.root with
  | none =>
    if about = 0 then throw "a crossing that comes back without going round"
    return ⟨about, true, times about (2 * Val.pi * m0), times about (Val.pi * m1), times about (Val.pi * m2), fun _ => .ok 0⟩
  | some (p, q, r) =>
    if about ≠ 0 then
      let n := if side > 0 then about else -about
      let root := fun (w : Weight) => do return times (2 * n) (← Val.swing w p q r (-1) 1)
      return ⟨about, side > 0, times about (2 * Val.pi * m0) + (← root .one), times about (Val.pi * m1) + (← root .cos),
        times about (Val.pi * m2), root⟩
    -- It goes there along one root and back along the other, between the angles where they are one.
    let way : Int := if steps.foldl (fun s (t : Float × Float) => s + t.1 * t.2) 0 > 0 then 1 else -1
    let (x, y, _, _) := seen.foldl (fun (s t : Float × Float × Float × Float) => if t.2.2.2.abs > s.2.2.2.abs then t else s) (0, 0, 0, 0)
    let ends ← if p.isZero then pure [-r / q] else do
      let d ← rootOf "where a crossing turns back" (q * q - 4 * p * r)
      pure [(-q - d) / (2 * p), (-q + d) / (2 * p)]
    let here := Surd.ofRat (floatRat x)
    let lo := (ends.filter fun s => Surd.lt s here).foldl (fun a s => if Surd.lt a s then s else a) (-1)
    let hi := (ends.filter fun s => Surd.lt here s).foldl (fun a s => if Surd.lt s a then s else a) 1
    -- (Such a stretch is two of one size, if it goes on over the top of the cosine or the bottom: not where the roots are one
    -- there, as at a point that the surfaces touch in.)
    let over := fun (s t : Surd) => s = t && !(p + q * t + r).isZero
    let both := over lo (-1) || over hi 1
    if both && lo = -1 && hi = 1 then throw "a crossing that turns back nowhere"
    let root := fun (w : Weight) => do return times (if both then 4 * way else 2 * way) (← Val.swing w p q r lo hi)
    let flat ← if both then pure (0 : Val) else pure ((← Face.rootSum p q r hi) - (← Face.rootSum p q r lo))
    let sin := times (if y > 0 then 2 * way else -2 * way) flat
    return ⟨0, true, ← root .one, ← root .cos, sin, root⟩
end LeanKernel
