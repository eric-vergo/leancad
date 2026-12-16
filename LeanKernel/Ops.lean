/-
What a user of the kernel builds with.
-/
import LeanKernel.Measure
namespace LeanKernel

instance : OfScientific Surd := ⟨fun m s e => Surd.ofRat (OfScientific.ofScientific m s e)⟩

def ratio (a b : Int) : Surd := Surd.ofRat ((a : Rat) / (b : Rat))
/-- The root of a whole number. -/
def root (n : Nat) : Surd := Surd.sqrtRat n

/-- The root of a rational from zero up. -/
def sqrt (q : Rat) : Surd := Surd.sqrtRat q

/-- `x - x³/3! + x⁵/5! …` and `1 - x²/2! + …`, as rationals of 40 places, `x` up to 4. -/
def sinCos (x : Rat) : Rat × Rat :=
  let cut := fun (q : Rat) => mkRat (q * (10 ^ 40 : Nat)).floor (10 ^ 40)
  let rec go : Nat → Nat → Rat → Rat × Rat → Rat × Rat
    | 0, _, _, acc => acc
    | n + 1, k, t, (s, c) =>
      let t' := cut (t * x / (k + 1 : Nat))
      let acc := match k % 4 with
        | 0 => (s, c + t) | 1 => (s + t, c) | 2 => (s, c - t) | _ => (s - t, c)
      go n (k + 1) t' acc
  go 60 0 1 (0, 0)

/-- The cosine and sine of an angle from 0 to 90°, where they are numbers of square roots: of whole threes of degrees,
which are so many times 30° and 45° less so many times 36°, and of the halves of such. -/
def rooted (a : Rat) : Option (Surd × Surd) :=
  let turned := fun (x y : Surd × Surd) => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let times := fun (n : Nat) (x : Surd × Surd) => n.repeat (turned x) (1, 0)
  let h : Surd := Surd.ofRat (1 / 2)
  let rec go : Nat → Rat → Option (Surd × Surd)
    | 0, a => do
      let a := a.num.toNat
      let k ← (List.range 5).find? fun k => (a + 36 * k) % 15 = 0
      let b := a + 36 * k
      let (i, j) := if b % 30 = 0 then (b / 30, 0) else ((b + 360 - 45) / 30, 1)
      let fifth := ((1 + root 5) * h * h, -(← (10 - 2 * root 5).root?) * h * h)
      return turned (turned (times i (root 3 * h, h)) (times j (root 2 * h, root 2 * h))) (times k fifth)
    | n + 1, a => do
      let (c, _) ← go n (2 * a)
      return (← ((1 + c) * h).root?, ← ((1 - c) * h).root?)
  let halves := a.den.log2
  if a.den = 2 ^ halves then go halves a else none

/-- An angle in degrees as its cosine and sine: exact where they are numbers of square roots. Any other is told by its decimals only, so
it is the simplest turn whose cosine and sine are both rational that is within 10⁻¹⁶ of them: the angle of a slope or of a
triangle of whole numbers, as acos(4/5), comes out as exactly that. -/
def degrees (a : Rat) : Surd × Surd :=
  let quarters := (a / 90).floor
  let rest := a - 90 * quarters
  let (c, s) : Surd × Surd :=
    (rooted rest).getD <|
      let pi := (Iv.pi.lo + Iv.pi.hi) / 2
      let (s, c) := sinCos (pi * rest / 360)
      let (t, off) := (s / c, mkRat 1 (10 ^ 16))
      let t := if t ≤ off then t else simplest 60 (t - off) (t + off)
      (Surd.ofRat ((1 - t * t) / (1 + t * t)), Surd.ofRat (2 * t / (1 + t * t)))
  match quarters % 4 with
  | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)

/-- The angle of this cosine (between -1 and 1), in degrees, to some thirty places: `degrees` gives the cosine back, if
its sine is rational too. -/
def acosDeg (c : Rat) : Rat :=
  let x := (List.range 8).foldl (init := (3 / 2 : Rat)) fun x _ =>
    let (s, d) := sinCos x; let y := x + (d - c) / s; mkRat (y * (10 ^ 40 : Nat)).floor (10 ^ 40)
  x * 360 / (Iv.pi.lo + Iv.pi.hi)

def tanDeg (a : Rat) : Surd := let (c, s) := degrees a; s / c

def up (x : Surd) : Rat := (Iv.ofSurd x).hi

namespace Solid

/-- The points with `n · x ≤ d`. -/
def halfSpace (n : P3) (d : Surd) : Solid := prim [(.plane n d, false)] none

/-- The block between two corners. -/
def block (lo hi : P3) : Solid :=
  prim [(.plane (vec 1 0 0) hi.x, false), (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
    (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
    (.plane (vec 0 0 (-1)) (-lo.z), false)] (some ((Box.point lo).join (Box.point hi)))

/-- A box about the rounds of radius `r` square to `a` from `p` to `q`. -/
def tubeBox (p q a : P3) (r : Surd) : Box :=
  let b := (Box.point p).join (Box.point q)
  -- (The share of `a` that is not along the axis: a sum of two squares over one of three.)
  let reach := fun (x : Surd) => Iv.up (up r * (Iv.sqrtOfSquare (.ofSurd (1 - x * x / a.dot a))).hi)
  -- (Nothing along an axis the rounds are square to, so that flush ends stay flush.)
  let reach := fun (x : Surd) => if (1 - x * x / a.dot a).isZero then 0 else reach x
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

def ball (c : P3) (r : Surd) : Solid :=
  if r.sign ≤ 0 then refused "a ball with no radius" else
  prim [(.sphere c (r * r), false)] (some ((Box.point c).grow (up r)))

/-- A cylinder from `p` to `q`. -/
def cylinder (p q : P3) (r : Surd) : Solid :=
  let a := q - p
  if r.sign ≤ 0 || a.isZero then refused "a cylinder with no radius or no length" else
  prim [(.cyl p a (r * r), false), (.plane a (a.dot q), false), (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

/-- A cone from `p`, of radius `r`, to `q`, of radius `s`. -/
def frustum (p q : P3) (r s : Surd) : Solid :=
  if r == s then cylinder p q r else
  let (p, q, r, s) := if r.lt s then (q, p, s, r) else (p, q, r, s)
  if s.sign < 0 || (q - p).isZero then refused "a cone with a radius below nothing, or no length" else
  let a := q - p
  let tip := p + a.smul (r / (r - s))
  prim [(.cone tip (-a) ((r - s) * (r - s) / a.dot a), false), (.plane a (a.dot q), false),
    (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

def ring (c a : P3) (R r : Surd) : Solid :=
  if r.sign ≤ 0 || R.isZero || a.isZero then refused "a ring with no radius or no axis" else
  -- (With its middle past the axis, a lemon, it reaches furthest at its tips, on the axis.)
  let reach := if R.sign < 0 then (Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).hi else up (R + r)
  prim [(.torus c a R r, false)] (some ((Box.point c).grow reach))

/-- Every point with `ρ² ≤ p + q z + s z²` about the z axis, between two heights. -/
def quadric (p q s lo hi : Surd) : Solid :=
  let rho2 := fun (z : Surd) => (Iv.ofSurd (p + q * z + s * z * z)).hi
  -- (Widest at an end or, where it closes in, in the middle.)
  let mid := if s.sign < 0 then rho2 (-(q / (2 * s))) else 0
  -- (Where `ρ²` would be below zero there are no points, and nothing to hold.)
  let r := Iv.sqrtHi (max 0 (max mid (max (rho2 lo) (rho2 hi))))
  let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
  prim [(.quad (vec 0 0 0) (vec 0 0 1) p q s, false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ⟨(-r, -r, z.lo.2.2), (r, r, z.hi.2.2)⟩)

/-- The ellipse of half axes `a` along x and `b` along y, drawn up from `lo` to `hi`. -/
def ellipticCylinder (a b lo hi : Surd) : Solid :=
  prim [(.tube (vec 0 0 0) (vec a 0 0) (vec 0 b 0), false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ((Box.point (vec a b lo)).join (Box.point (vec (-a) (-b) hi))))

def unions : List Solid → Solid
  | [] => prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] none
  | [a] => a
  | a :: rest => a ∪ unions rest

def cuts (a : Solid) (l : List Solid) : Solid := l.foldl (· \ ·) a

/-! ### Flat outlines -/

abbrev P2 := Surd × Surd

/-- All within the parabola that starts towards `b` at `a` and comes from it to `c`, drawn up: it goes on past both. -/
def parabolic (a b c : P2) : Solid :=
  let of := fun (p : P2) => vec p.1 p.2 0
  let (a, b, c) := (of a, of b, of c)
  let (u, w) := ((b - a).smul 2, a - b.smul 2 + c)
  prim [(.trough a u w, false)] none

/-- Twice the area to the left of `a b` up to `c`. -/
def left (a b c : P2) : Int := ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign

def sides {α : Type} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/-- A counter-clockwise outline in convex parts, an ear at a time. -/
def earParts : Nat → List P2 → List (List P2)
  | 0, _ => []
  | fuel + 1, l =>
    if l.length < 3 then []
    else if (sides l).all fun (a, b) => l.all fun c => left a b c ≥ 0 then [l]
    else
      let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
      let ear := turned.findSome? fun
        | a :: b :: c :: rest =>
          if left a b c > 0 && rest.all fun p =>
            !(left a b p ≥ 0 && left b c p ≥ 0 && left c a p ≥ 0) then some ([a, b, c], a :: c :: rest) else none
        | _ => none
      match ear with
      | some (t, rest) => t :: earParts fuel rest
      | none => []

/-- An outline cut in two at a corner that turns in, along one of the corner's own two sides run
on to the first side it meets: one from or to a point of `hubs` (an arc's centre, so that no cut
runs on along a tangent of the arc), then one that meets it at a corner, then the nearer. -/
def cutIn (hubs l : List P2) : Option (List P2 × List P2) :=
  let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
  let hit := fun (b d : P2) (rest : List P2) =>
    -- `b + t d` on the side from x to y: the nearest, with how many corners go before it.
    ((rest.zip (rest.drop 1)).zipIdx.filterMap fun ((x, y), i) =>
      let e := (y.1 - x.1, y.2 - x.2)
      let det := d.1 * e.2 - d.2 * e.1
      if det.isZero then none else
        let w := (x.1 - b.1, x.2 - b.2)
        let t := (w.1 * e.2 - w.2 * e.1) / det
        let s := (w.1 * d.2 - w.2 * d.1) / det
        if t.sign > 0 && s.sign ≥ 0 && (s - 1).sign ≤ 0 then
          some (t, i, if s.isZero then x else if (s - 1).isZero then y else (x.1 + e.1 * s, x.2 + e.2 * s))
        else none).foldl (fun (acc : Option (Surd × Nat × P2)) h => match acc with
          | some k => if (h.1 - k.1).sign < 0 then some h else acc
          | none => some h) none
  let tidy := fun (l : List P2) =>
    -- (No corner twice, none that does not turn.)
    let l := (sides l).filterMap fun (a, b) => if a == b then none else some a
    let n := l.length
    (((l.drop (n - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))).filter fun (a, b, c) => left a b c ≠ 0).map (·.2.1)
  let cuts := turned.flatMap fun
    | b :: rest => match rest.getLast?, rest.head? with
      | some a, some c =>
        if left a b c ≥ 0 then [] else
          [a, c].filterMap fun from_ =>
            let d := (b.1 - from_.1, b.2 - from_.2)
            (hit b d rest).map fun (t, i, h) =>
              ((if hubs.contains from_ || hubs.contains b then 2 else 0) + (if rest.contains h then 1 else 0), t * t * (d.1 * d.1 + d.2 * d.2), tidy (b :: rest.take (i + 1) ++ [h]), tidy (b :: h :: rest.drop (i + 1)))
      | _, _ => []
    | [] => []
  (cuts.foldl (fun (acc : Option (Nat × Surd × List P2 × List P2)) x => match acc with
    | some k => if x.1 > k.1 || (x.1 = k.1 && (x.2.1 - k.2.1).sign < 0) then some x else acc
    | none => some x) none).map (·.2.2)

/-- A counter-clockwise outline in convex parts: the whole where it is one, else cut along its
own sides run on, so that the parts have no walls but the outline's. -/
def slicedParts (hubs : List P2) : Nat → List P2 → Option (List (List P2))
  | 0, _ => none
  | fuel + 1, l =>
    if l.length < 3 then some []
    else if (sides l).all fun (a, b) => l.all fun c => left a b c ≥ 0 then some [l]
    else do
      let (x, y) ← cutIn hubs l
      return (← slicedParts hubs fuel x) ++ (← slicedParts hubs fuel y)

def convexParts (fuel : Nat) (l : List P2) (hubs : List P2 := []) : List (List P2) :=
  (slicedParts hubs (2 * fuel) l).getD (earParts fuel l)

def ccw (l : List P2) : List P2 :=
  let twice := (sides l).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
  if twice.sign < 0 then l.reverse else l

/-- An outline in the plane `z = lo`, drawn up to `z = hi`. -/
def extrude (outline : List P2) (lo hi : Surd) : Solid :=
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    let walls := (sides part).map fun (a, b) =>
      let n := vec (b.2 - a.2) (a.1 - b.1) 0
      (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
    let boxes := part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))
    prim (walls ++ [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)])
      (match boxes with | b :: rest => some (rest.foldl Box.join b) | [] => none))

/-- What lies left of the line from `a` to `b`, of points `(ρ, z)` turned about the z axis: a
surface and whether it is out of it; nothing where the line is the axis. -/
def turnedSide (a b : P2) : Option (Surf × Bool) :=
  let z := vec 0 0 1
  -- `α ρ + β z ≤ γ`
  let α := b.2 - a.2
  let β := a.1 - b.1
  let γ := α * a.1 + β * a.2
  if α.isZero then some (Surf.plane (vec 0 0 β) γ, false)
  else if β.isZero then
    -- (Beyond the axis it tells nothing.)
    if a.1.sign ≤ 0 then none else some (Surf.cyl (vec 0 0 0) z (a.1 * a.1), α.sign < 0)
  else
    -- (Its apex, and the way its `ρ = (γ - β z) / α` opens.)
    let k := β / α
    some (Surf.cone (vec 0 0 (γ / β)) (vec 0 0 (-k)) (k * k), α.sign < 0)

def joinBoxes (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

/-- An outline of points `(ρ, z)`, `ρ ≥ 0`, turned whole about the z axis. -/
def revolve (outline : List P2) : Solid :=
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    prim ((sides part).filterMap fun (a, b) => turnedSide a b) (joinBoxes (part.map fun p =>
      (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))

/-! ### Outlines with arcs -/

/-- On from where an outline has come to: straight, round a centre, counter-clockwise or not, or by the rational parabola of a
pole between, the square of that one's weight `w2`, the ends' 1. -/
inductive Leg where
  | to (p : P2)
  | arc (centre : P2) (ccw : Bool) (p : P2)
  | bend (pole : P2) (w2 : Surd) (p : P2)

def Leg.stop : Leg → P2 | to p => p | arc _ _ p => p | bend _ _ p => p

/-- The leg of a rational parabola from `a` by the pole `b` to `p`, each with its weight. It is an arc of a
circle where the pole is as far from both ends and the weight is the cosine of half the angle it turns by. -/
def Leg.conic : P2 × Surd → P2 × Surd → P2 × Surd → Res Leg
  | (a, wa), (b, wb), (p, wp) =>
    let dot := fun (x y : P2) => x.1 * y.1 + x.2 * y.2
    let u : P2 := (b.1 - a.1, b.2 - a.2)
    let v : P2 := (p.1 - b.1, p.2 - b.2)
    let d : P2 := (p.1 - a.1, p.2 - a.2)
    let turn := u.1 * v.2 - u.2 * v.1
    if !(wa.sign > 0 && wb.sign > 0 && wp.sign > 0) then throw "a pole's weight that is not above zero"
    else if turn.isZero && (dot u v).sign ≥ 0 then return .to p
    else if !turn.isZero && dot u u == dot v v && 4 * (wb * wb) * dot u u == wa * wp * dot d d then
      -- (The centre is on both the lines square to the piece at its ends.)
      let k := dot u d / turn
      return .arc (p.1 - v.2 * k, p.2 + v.1 * k) (turn.sign > 0) p
    else if turn.isZero then throw "a rational parabola that turns back on itself"
    else return .bend b (wb * wb / (wa * wp)) p

/-- The legs of a spline of these, a pole between each two ends. -/
def Leg.conics : P2 × Surd → List (P2 × Surd) → Res (List Leg)
  | _, [] => return []
  | _, [_] => throw "a spline of rational parabolas with a pole too few"
  | a, b :: p :: rest => return (← Leg.conic a b p) :: (← Leg.conics p rest)

/-- What a leg that is not straight has beyond its chord `a b`, to the left of that: what is there in a conic. It is round a centre, with
its radius squared, or touches the lines from a pole, with that one's weight squared. -/
structure Cap where
  conic : Conic
  a : P2
  b : P2
  by_ : (P2 × Surd) ⊕ (P2 × Surd)

/-- Whether a side is clear of a cap: it runs all on the other side of the chord, or nowhere in the conic. -/
def Cap.clear (c : Cap) : P2 × P2 → Bool
  | (p, q) =>
    let (x, y) := (left c.a c.b p, left c.a c.b q)
    -- (At `t` of the way along it the conic's number is `f + k t + m t²`.)
    let mid := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
    let (f, g, h) := (c.conic.at_ p.1 p.2, c.conic.at_ q.1 q.2, c.conic.at_ mid.1 mid.2)
    let m := 2 * (f + g - 2 * h)
    let k := g - f - m
    x ≤ 0 && y ≤ 0 && (x < 0 || y < 0) ||
      f.sign ≥ 0 && g.sign ≥ 0 && (k.sign ≥ 0 || (k + 2 * m).sign ≤ 0 || (4 * m * f - k * k).sign ≥ 0)

/-- What touches the lines from `at_ p` to `at_ a` and `at_ b` there, drawn along the way square to them: `Conic.blend`. -/
def bent (at_ : P2 → P3) (a p b : P2) (w2 : Surd) : Res Surf := do
  let half := Surd.ofRat (1 / 2)
  let (edge, mid, chord) := (at_ p, (at_ a + at_ b).smul half, (at_ b - at_ a).smul half)
  if w2 == 1 then return .trough ((edge + mid).smul half) chord ((mid - edge).smul half)
  if (1 - w2).sign < 0 then throw "a hyperbola drawn along a line is not done"
  let o := edge + (mid - edge).smul (1 - w2).inv
  let (u, w) ← squared (chord.smul (← rootOf "a conic's half axis" (1 - w2)).inv) ((edge - o).smul (← rootOf "a pole's weight" w2))
  return .tube o u w

/-- The wall through the cubic of four poles drawn along `a`, and whether a place `inner` is to the side it is written from. One
part of it where the cubic crosses itself has the other side within: there is no one wall of both. -/
def cubicWall (p0 p1 p2 p3 a inner : P3) : Res (Surf × Bool) := do
  let across := fun (d : P3) => d - a.smul (d.dot a / a.dot a)
  let u := across ((p1 - p0).smul 3)
  let v := across ((p0 - p1.smul 2 + p2).smul 3)
  let w := across (p3 - p2.smul 3 + p1.smul 3 - p0)
  let n := v.cross w
  if n == vec 0 0 0 then throw "a cubic that goes evenly some way, or is none"
  -- (From `s` on, what is of `t` goes the way of `t³`.)
  let s := -((u.cross w).dot n / (2 * n.dot n))
  let way := u + v.smul (2 * s) + w.smul (3 * s * s)
  let b := way.dot w / w.dot w
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then throw "a cubic on past where its curve crosses itself"
  let wall := Surf.wall (p0 + u.smul s + v.smul (s * s) + w.smul (s * s * s)) (v + w.smul (3 * s)) w b
  match wall.side inner with
  | 0 => throw "a place on a wall that is to be to a side of it"
  | x => return (wall, x > 0)

/-- The cubic of four poles `(ρ, h)` turned about the axis through `c` along `a`, `ρ` how far out from it and `h` how far along it in
lengths of `a`; and whether a place `inner` is to the side it is written from. As a cubic cylinder's, one part of it where the cubic crosses
itself has the other side within. -/
def turnedCubic (p0 p1 p2 p3 : Surd × Surd) (c a inner : P3) : Res (Surf × Bool) := do
  let add := fun (x y : Surd × Surd) => (x.1 + y.1, x.2 + y.2)
  let times := fun (k : Surd) (x : Surd × Surd) => (k * x.1, k * x.2)
  let cross := fun (x y : Surd × Surd) => x.1 * y.2 - x.2 * y.1
  let u := times 3 (add p1 (times (-1) p0))
  let v := times 3 (add (add p0 (times (-2) p1)) p2)
  let w := add (add p3 (times (-3) p2)) (add (times 3 p1) (times (-1) p0))
  let n := cross v w
  if n.isZero then throw "a cubic that goes evenly some way, or is none"
  -- (From `s` on, what is of `t` goes the way of `t³`.)
  let s := -(cross u w / (2 * n))
  let way := add (add u (times (2 * s) v)) (times (3 * s * s) w)
  let b := (way.1 * w.1 + way.2 * w.2) / (w.1 * w.1 + w.2 * w.2)
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then throw "a cubic on past where its curve crosses itself"
  let o := add (add p0 (times s u)) (add (times (s * s) v) (times (s * s * s) w))
  let surf := Surf.lathe c a o (add v (times (3 * s) w)) w b
  match surf.side inner with
  | 0 => throw "a place on a turned cubic that is to be to a side of it"
  | x => return (surf, x > 0)

/-- What is within an odd number of some solids. -/
def odd : Nat → List Solid → Solid
  | 0, l => unions l
  | fuel + 1, l =>
    if l.length ≤ 1 then unions l else
      let a := odd fuel (l.take (l.length / 2)); let b := odd fuel (l.drop (l.length / 2))
      (a \ b) ∪ (b \ a)

/-- The solid over the region within a closed outline (the last leg runs back to the start), of what a convex flat part
and an arc's cap each are of it. Where each cap is clear of all the other sides these bound a polygon, and the caps are
each in it or out of it, to cut or to add: which, the way the polygon is drawn tells. Else nothing is told of how they
lie, and needs not be: a point is within the outline that is within an odd number of them and of the triangles from one
corner to each side. -/
def within (start : P2) (legs : List Leg) (flat : List P2 → Solid) (round : Cap → Solid) : Solid :=
  let starts := start :: legs.map Leg.stop
  let corners := starts.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) ([] : List P2)
  let corners := if corners.getLast? == some start && corners.length > 1 then corners.dropLast else corners
  -- (Each side of the polygon, with its cap and the way the arc turns if it is one's chord.)
  let all := (starts.zip (legs ++ (if starts.getLast? == some start then [] else [Leg.to start]))).filterMap fun (a, l) => match l with
    | .to b => if a == b then none else some ((a, b), (none : Option (Bool × Cap)))
    | .arc c turn b =>
      let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨⟨1, 0, 1, -2 * c.1, -2 * c.2, c.1 * c.1 + c.2 * c.2 - r2⟩, s, t, .inl (c, r2)⟩))
    | .bend p w2 b =>
      let turn := left a b p < 0
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨Conic.blend s p t w2, s, t, .inr (p, w2)⟩))
  let caps := all.zipIdx.filterMap fun ((_, x), i) => x.map (i, ·)
  if caps.all fun (i, _, cap) => all.zipIdx.all fun ((side, _), j) => i == j || cap.clear side then
    let twice := (sides corners).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
    let (added, cut) := caps.partition fun (_, turn, _) => turn == (twice.sign ≥ 0)
    cuts (unions ((convexParts corners.length (ccw corners)).map flat ++ added.map fun (_, _, cap) => round cap))
      (cut.map fun (_, _, cap) => round cap)
  else
    let fan := match corners with
      | hub :: rest => (rest.zip (rest.drop 1)).filterMap fun (a, b) => if left hub a b = 0 then none else some (ccw [hub, a, b])
      | [] => []
    let l := fan.map flat ++ caps.map fun (_, _, cap) => round cap
    odd l.length l

/-- The box, flat at `z = 0`, of a disc's part left of its chord. -/
def arcBox (c : P2) (r2 : Surd) (a b : P2) : Box :=
  let r := (Iv.sqrtOfSquare (.ofSurd r2)).hi
  let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0)
  let o := at_ c
  -- (Each of the four furthest places, where it is left of the chord or may be.)
  let far := [(1, 0), (0, 1), (-1, 0), (0, -1)].filterMap fun ((x, y) : Rat × Rat) =>
    let d := (b.1 - a.1, b.2 - a.2)
    let way := Surd.ofRat x * d.2 * (-1) + Surd.ofRat y * d.1
    let off := (c.2 - a.2) * d.1 - (c.1 - a.1) * d.2
    -- off + r way ≥ 0
    let neg := off.sign < 0 && (way.sign ≤ 0 || (way * way * r2 - off * off).sign < 0) ||
      off.sign = 0 && way.sign < 0 || off.sign > 0 && way.sign < 0 && (way * way * r2 - off * off).sign > 0
    if neg then none else
      some (⟨(o.lo.1 + x * r, o.lo.2.1 + y * r, 0), (o.hi.1 + x * r, o.hi.2.1 + y * r, 0)⟩ : Box)
  far.foldl Box.join ((at_ a).join (at_ b))

/-- The same of a cap: one that touches the lines from a pole is between them and its chord. -/
def Cap.box (c : Cap) : Box := match c.by_ with
  | .inl (o, r2) => arcBox o r2 c.a c.b
  | .inr (p, _) => let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0); ((at_ c.a).join (at_ c.b)).join (at_ p)

/-- An outline drawn up from `z = lo` to `z = hi`. -/
def extrudePath (start : P2) (legs : List Leg) (lo hi : Surd) : Solid :=
  let ends : List (Surf × Bool) := [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
  let side := fun ((a, b) : P2 × P2) =>
    let n := vec (b.2 - a.2) (a.1 - b.1) 0
    (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
  within start legs
    (fun part => prim ((sides part).map side ++ ends)
      (joinBoxes (part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi)))))
    fun c =>
      let b' := c.box
      let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
      let wall : Res Surf := match c.by_ with
        | .inl (o, r2) => .ok (Surf.cyl (vec o.1 o.2 0) (vec 0 0 1) r2)
        | .inr (p, w2) => bent (fun p => vec p.1 p.2 0) c.a p c.b w2
      match wall with
      | .ok s => prim ((s, false) :: (if c.a == c.b then [] else [side (c.a, c.b)]) ++ ends)
          (some ⟨(b'.lo.1, b'.lo.2.1, z.lo.2.2), (b'.hi.1, b'.hi.2.1, z.hi.2.2)⟩)
      | .error why => refused why

/-- An outline of points `(ρ, z)`, `ρ ≥ 0`, turned whole about the z axis. -/
def revolvePath (start : P2) (legs : List Leg) : Res Solid := do
  let s := within start legs
    (fun part => prim ((sides part).filterMap fun (a, b) => turnedSide a b)
      (joinBoxes (part.map fun p => (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))
    fun c =>
      let b' := c.box
      let out := b'.hi.1
      let surf : Res Surf := match c.by_ with
        | .inl (o, r2) => if o.1.isZero then .ok (Surf.sphere (vec 0 0 o.2) r2) else
          (rootOf "an arc's radius" r2).map fun r => Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r
        | .inr _ => .ok (.turned (vec 0 0 0) (vec 0 0 1) c.conic)
      match surf with
      | .ok s => prim ((s, false) :: if c.a == c.b then [] else (turnedSide c.a c.b).toList) (some ⟨(-out, -out, b'.lo.2.1), (out, out, b'.hi.2.1)⟩)
      | .error why => refused why
  match s.no with
  | some why => throw why
  | none => return s

/-- Whether, going round `c` from `a` the way `ccw` says, `x` comes before `y`: by the half turn each is in, then by which
way the one is from the other. -/
def Leg.before (c a : P2) (ccw : Bool) (x y : P2) : Bool :=
  let v := fun (p : P2) => ((p.1 - c.1, p.2 - c.2) : P2)
  let turn := fun (p q : P2) => (if ccw then 1 else -1) * ((v p).1 * (v q).2 - (v p).2 * (v q).1).sign
  let half := fun (p : P2) => let k := turn a p
    if k > 0 || k == 0 && ((v a).1 * (v p).1 + (v a).2 * (v p).2).sign > 0 then 0 else 1
  half x < half y || half x == half y && turn x y > 0

/-- The part of a closed outline of lines and arcs where `ρ ≥ 0`: each leg cut where it crosses the axis, what is past it
left out, and the axis drawn from where the outline comes to it to where it leaves it again. -/
def Leg.clipped (start : P2) (legs : List Leg) : Res (P2 × List Leg) := do
  let froms := start :: legs.map Leg.stop
  -- Each leg as its pieces, each on one side of the axis.
  let pieces ← (froms.zip legs).mapM fun (a, l) => do
    match l with
    | .to b =>
      if a.1.sign * b.1.sign < 0 then
        let x : P2 := (0, a.2 + (b.2 - a.2) * a.1 / (a.1 - b.1))
        return [(a, Leg.to x), (x, Leg.to b)]
      else return [(a, l)]
    | .arc c ccw b =>
      let h2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2) - c.1 * c.1
      if h2.sign ≤ 0 then return [(a, l)]
      let h ← rootOf "where an arc crosses the axis" h2
      let xs := [((0 : Surd), c.2 - h), ((0 : Surd), c.2 + h)].filter fun x => x != a && x != b && Leg.before c a ccw x b
      let xs := match xs with | [x, y] => if Leg.before c a ccw x y then [x, y] else [y, x] | xs => xs
      return ((a :: xs).zip (xs ++ [b])).map fun (p, q) => (p, Leg.arc c ccw q)
    | .bend .. => throw "an outline with a conic, cut at the axis"
  -- (An arc from the axis to the axis is on its right going up anticlockwise, past the place furthest right.)
  let kept := pieces.flatten.filter fun (p, l) => match l with
    | .arc _ ccw q => if !p.1.isZero then p.1.sign > 0 else if !q.1.isZero then q.1.sign > 0 else ccw == Surd.lt p.2 q.2
    | l => (p.1 + l.stop.1).sign ≥ 0
  let (s, _) :: _ := kept | throw "an outline wholly past the axis"
  let (last, out) := kept.foldl (init := (s, ([] : List Leg))) fun (cur, out) (p, l) =>
    (l.stop, out ++ (if p == cur then [] else [Leg.to p]) ++ [l])
  return (s, if last == s then out else out ++ [.to s])

/-- An outline of straight sides, each corner rounded to the radius given with it (0 leaves it
sharp): where it starts and its legs. -/
def rounding (l : List (P2 × Surd)) : Res (P2 × List Leg) := do
  let around := (l.drop (l.length - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))
  let parts ← around.mapM fun ((a, _), (p, r), (b, _)) => do
    if r.isZero then return ([.to p] : List Leg)
    let one := fun (q : P2) => do
      let d := (q.1 - p.1, q.2 - p.2)
      let len ← rootOf "a side's length" (d.1 * d.1 + d.2 * d.2)
      return ((d.1 / len, d.2 / len) : P2)
    let u ← one a
    let v ← one b
    -- From the corner to where the round starts: r / tan of half the angle between the sides.
    let cos := u.1 * v.1 + u.2 * v.2
    let sin := u.1 * v.2 - u.2 * v.1
    let off := r * (1 + cos) / sin.abs
    let s := (p.1 + u.1 * off, p.2 + u.2 * off)
    let t := (p.1 + v.1 * off, p.2 + v.2 * off)
    -- (Its centre, `r` square to a side on the other's side.)
    let turn := sin.sign < 0        -- a left turn, coming along `-u` and going along `v`
    let n := if turn then (u.2, -u.1) else (-u.2, u.1)
    return ([.to s, .arc (s.1 + n.1 * r, s.2 + n.2 * r) turn t] : List Leg)
  let legs := parts.flatten
  match legs with
  | Leg.to s :: rest => return (s, rest ++ [Leg.to s])
  | _ => throw "an outline of nothing"

/-- The least convex solid that holds some points, not all in one plane. -/
def hull (points : List P3) : Solid :=
  -- (Twins told apart as they are written: a pair of the same point gives no plane, whichever way it is written.)
  let points := points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) ([] : List P3)
  let planes := (Brep.pairs points).flatMap fun (p, q) => points.filterMap fun r =>
    let n := (q - p).cross (r - p)
    if n.isZero then none else
      let d := n.dot p
      let s := points.map fun x => (n.dot x - d).sign
      if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none
  let planes := planes.foldl (fun acc s => if acc.any fun t => t.same s = some false then acc else s :: acc) []
  prim (planes.map (·, false)) (joinBoxes (points.map Box.point))

/-- The corners of the block between two. -/
def corners (a b : P3) : List P3 :=
  [a.x, b.x].flatMap fun x => [a.y, b.y].flatMap fun y => [a.z, b.z].map fun z => vec x y z

/-- What a convex solid with these corners passes through as it slides by `d`. -/
def slidHull (points : List P3) (d : P3) : Solid := hull (points ++ points.map (· + d))

/-! ### Placing -/

/-- Drawn in the plane `y = 0`, its second coordinate up: `(x, y, z)` carried to `(x, -z, y)`. -/
def upright (s : Solid) : Res Solid := s.placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)
/-- Turned about the z axis by the angle of a cosine and a sine. -/
def turned (s : Solid) (cos sin : Surd) : Res Solid :=
  s.placed (vec 0 0 0) (vec cos sin 0) (vec (-sin) cos 0) (vec 0 0 1)

/-! ### Faces moved -/

/-- A spheroid by its middle and three half axes, the last along its axis, the first two of one length; and whether the last is
longer. -/
def Surf.spheroid? : Surf → Res (Option (P3 × P3 × P3 × P3 × Bool))
  | .quad c a p q s => do
    let m := p - q * q / (4 * s)
    if s.sign ≥ 0 || m.sign ≤ 0 then return none
    let o := c + a.smul (-(q / (2 * s)))
    let .circle _ _ u v _ ← Curve.mkCircle o a m | throw "no circle"
    let w := a.smul (← rootOf "a spheroid's length" (-(m / s)))
    return some (o, u, v, w, decide ((w.dot w - u.dot u).sign > 0))
  | _ => return none

/-- A spheroid's parallel, from one at `s` by `t`. -/
def Surf.huskOut (c u v w : P3) (long : Bool) (s t : Surd) : Res Surf := do
  let (short, far) := if long then (u, w) else (w, u)
  if v.isZero && (s + t / (← rootOf "an ellipse's half axis" (u.dot u))).isZero then return .tube c u w
  let len ← rootOf "a spheroid's half axis" (far.dot far)
  let s := s + t / len
  if s.isZero then return .quad c w (u.dot u) 0 (-(u.dot u))
  if (s + short.dot short / far.dot far).sign < 0 then throw "a surface over an ellipse moved in past where its normals meet"
  return .husk c u v w long s

/-- A box round a spheroid's parallel. -/
def Surf.huskBox (c u w : P3) (long : Bool) (s : Surd) : Box :=
  (Box.point c).grow (Iv.sqrtOfSquare (.ofSurd ((if long then w.dot w else u.dot u) * ((1 + s) * (1 + s))))).hi

/-- A surface moved out along its normals by `t`, in where it is below zero; none where nothing
is left of what it holds. -/
def Surf.out (s : Surf) (t : Surd) : Res (Option Surf) := do
  match s with
  | .plane n d => return some (.plane n (d + t * (← rootOf "a plane's normal" (n.dot n))))
  | .sphere c r2 =>
    let r := (← rootOf "a ball's radius" r2) + t
    return if r.sign ≤ 0 then none else some (.sphere c (r * r))
  | .cyl c a r2 =>
    let r := (← rootOf "a cylinder's radius" r2) + t
    return if r.sign ≤ 0 then none else some (.cyl c a (r * r))
  | .cone c a k2 =>
    -- Its apex goes back by t / sin.
    let sin ← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a)
    return some (.cone (c - a.smul (t / sin)) a k2)
  | .torus c a R r =>
    let r := r + t
    if r.sign ≤ 0 then return none
    return some (.torus c a R r)
  | .husk c u v w long s => return some (← Surf.huskOut c u v w long s t)
  | .plate c u w s =>
    let s := s + t / (← rootOf "a plate's half axis" (u.dot u))
    return if s.sign ≤ 0 then none else some (.plate c u w s)
  | .tube c u w =>
    let (u, w) ← squared u w
    if (u.dot u - w.dot w).isZero then
      let r := (← rootOf "a cylinder's radius" (u.dot u)) + t
      return if r.sign ≤ 0 then none else some (.cyl c (u.cross w) (r * r))
    return some (← Surf.huskOut c u (vec 0 0 0) w false 0 t)
  | _ =>
    let some (c, u, v, w, long) ← Surf.spheroid? s | throw s!"a {s.kind}'s surface moved out is none of these"
    if (u.dot u - w.dot w).isZero then
      let r := (← rootOf "a ball's radius" (u.dot u)) + t
      return if r.sign ≤ 0 then none else some (.sphere c (r * r))
    return some (← Surf.huskOut c u v w long 0 t)

/-- A box that holds all a boundary bounds, where one is told: it holds the edges, and of the faces those that may go on
past their edges. A flat face, a cylinder's, a cone's or a slope's round an ellipse is drawn by straight lines from edge to edge, or to the cone's apex, and
a round along an ellipse by quarters of a circle that go from edge to edge the way neither passes. -/
def _root_.LeanKernel.Brep.extent (b : Brep) : Option Box := do
  let edges ← b.edges.mapM fun e => match e.ends, e.curve with
    | some _, .line .. => some ((e.corners.map Box.point).foldl Box.join (Box.point (e.corners.headD (vec 0 0 0))))
    | some (a, b), g@(.bow ..) => some ([g.point a, (g.shoulder a b).1, g.point b].map Box.point |>.foldl Box.join (Box.point (g.point a)))
    | some (.t a, .t b), g@(.cube ..) => some ((g.poles a b).map Box.point |>.foldl Box.join (Box.point (g.point (.t a))))
    | _, g => g.box?
  let used := b.edges.flatMap fun e => e.uses.map (·.surf)
  let faces ← (b.surfs.zipIdx.filter fun (_, i) => used.contains i || b.whole.any (·.1 = i)).mapM fun (s, i) => match s with
    | .plane .. | .cyl .. | .tube .. | .trough .. | .wall .. | .eave .. | .bead .. => some []
    | .plate c u w s => some [Surf.huskBox c u w false s]
    | .cone c _ _ | .horn c _ _ _ => some [Box.point c]
    | .husk c u v w long s => some (if v.isZero then [] else [Surf.huskBox c u w long s])
    | .sphere c r2 => some [(Box.point c).grow (Iv.sqrtOfSquare (.ofSurd r2)).hi]
    | .torus c _ R r => some [(Box.point c).grow (up (R.abs + r))]
    | .spun c a q => do
      let .circle _ _ e _ _ ← (Curve.mkCircle c a 1).toOption | none
      let (.ellipse m u w, _) ← (Surf.profile c a q e).toOption | none
      some [(Box.point c).grow ([m - c, u, w].foldl (fun l v => l + (Iv.sqrtOfSquare (.ofSurd (v.dot v))).hi) 0)]
    | .lathe c a o g k kb => do
      -- Its cubic from the first of its rims and of where it comes to the axis to the last, which is in the hull of its four poles there:
      -- turned, that is within the axis between their heights, grown by the furthest out of them.
      let rims := b.edges.filterMap fun e => if !e.uses.any (·.surf == i) then none else match e.curve with
        | .circle m _ _ _ r2 => do Surf.latheAt o g k kb (← (rootOf "a circle's radius" r2).toOption) (a.dot (m - c) / a.dot a)
        | _ => none
      let rho : Poly := Poly.trim [o.1, kb * k.1, g.1, k.1]
      let ts := rims ++ (← (solved (rho.degree + 1) rho).toOption)
      let lo ← ts.foldl (fun x y => if y.lt x then y else x) <$> ts.head?
      let hi ← ts.foldl (fun x y => if x.lt y then y else x) <$> ts.head?
      let at_ := fun (t : Surd) => (o.1 + t * t * g.1 + (t * t * t + kb * t) * k.1, o.2 + t * t * g.2 + (t * t * t + kb * t) * k.2)
      let way := fun (t : Surd) => (2 * t * g.1 + (3 * t * t + kb) * k.1, 2 * t * g.2 + (3 * t * t + kb) * k.2)
      let third := (hi - lo) * Surd.ofRat (1 / 3)
      let poles := [at_ lo, ((at_ lo).1 + third * (way lo).1, (at_ lo).2 + third * (way lo).2),
        ((at_ hi).1 - third * (way hi).1, (at_ hi).2 - third * (way hi).2), at_ hi]
      let far := poles.foldl (fun r (p : Surd × Surd) => max r (up p.1.abs)) 0
      let ends := poles.map fun p => Box.point (c + a.smul p.2)
      some [(ends.foldl Box.join (ends.headD (Box.point c))).grow far]
    | _ => none
  joinBoxes (edges ++ faces.flatten)

/-- A part within some surfaces, and the box it is in, found from its own boundary. -/
def boxed (sides : List (Surf × Bool)) : Res Solid := do
  -- (Its flat sides alone may bound it. That is a box to look for the others' crossings in.)
  let flat := sides.filter fun (s, _) => match s with | .plane .. => true | _ => false
  let outer := (Brep.make (prim flat none)).toOption.bind Brep.extent
  if flat.length = sides.length && outer.isSome then return prim sides outer
  return prim sides ((← Brep.make (prim sides outer)).extent.or outer)

/-- The recipe with each of its faces moved out by `t`, the moved faces run on until they meet,
so that edges stay sharp; the surfaces `still` holds stay. It is the solid of every point at
least `-t` inside for what is met and cut of balls, half spaces and the like. A union's parts
would each be moved: refused. -/
def sharply (t : Surd) (still : Surf → Bool) : Solid → Res Solid
  | prim sides box => do
    let empty := prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] (some ⟨(0, 0, 0), (0, 0, 0)⟩)
    -- (A side that has no face of the part says nothing of it, and would if it were moved: it is left out.)
    let faces := (Brep.make (prim sides box)).toOption.map fun b =>
      ((b.edges.flatMap fun e => e.uses.map (·.surf)) ++ b.whole.map (·.1)).filterMap (b.surfs[·]?)
    let sides : List (Surf × Bool) := match faces with
      | some (f :: l) => sides.filter fun ((s, _) : Surf × Bool) => (f :: l).any fun t => (t.same s).isSome
      | _ => sides
    let l ← sides.mapM fun (s, flip) => do
      if still s then return some (some (s, flip))
      match ← Surf.out s (if flip then -t else t) with
      | some s => return some (some (s, flip))
      | none => return if flip then some none else none
    match l.mapM id with
    | none => return empty
    -- (Moved in, it is in the box it was in.)
    | some l => if t.sign > 0 && box.isSome then boxed (l.filterMap id) else return prim (l.filterMap id) box
  | inter a b => do return inter (← a.sharply t still) (← b.sharply t still)
  | diff a b => do return diff (← a.sharply t still) (← b.sharply (-t) still)
  | union _ _ => throw "a union's faces are not moved one part at a time"
  | refused why => throw why

/-- The solid less what is more than `t` in from its faces, those on the surfaces `opening`
holds left out: they are the wall's rim. -/
def shell (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid := do
  return s \ (← s.sharply (-t) opening)

/-- An opening: the plane with this way out. -/
def facing (n : P3) (d : Surd) : Surf → Bool := fun s => ((Surf.plane n d).same s) = some false

/-- The part of a solid from `+x` round to the angle of the given cosine and sine, up to a whole turn. -/
def sector (s : Solid) (cos sin : Surd) : Solid :=
  -- (Of more than half a turn, what is left of it is cut out.)
  if sin.isZero && cos.sign > 0 then s else
  if sin.sign < 0 then s \ prim [(.plane (vec 0 1 0) 0, false), (.plane (vec sin (-cos) 0) 0, false)] none else
  s ∩ prim [(.plane (vec 0 (-1) 0) 0, false), (.plane (vec (-sin) cos 0) 0, false)] none

/-! ### Chamfers, from the solid's own edges -/

/-- A straight edge between two flat faces: its ends, and for each face the way into it square
to the edge, of length one. -/
def flatEdges (b : Brep) : Res (List (P3 × P3 × P3 × P3)) := b.edges.mapM fun e => do
  match e.uses, e.curve, e.ends with
  | [u, v], .line _ way, some (s, t) =>
    let into := fun (u : Use) => do
      let some (.plane n _) := b.surfs[u.surf]? | throw "a chamfer by a face that is not flat"
      let n := if u.out then n else -n
      let w := n.cross (if u.fwd then way else -way)
      return w.smul (← rootOf "an edge's length" (w.dot w)).inv
    return (e.curve.point s, e.curve.point t, ← into u, ← into v)
  | _, _, _ => throw "a chamfer of an edge that is not straight, between two faces"

/-- Every edge of a convex flat-faced solid cut back by `d` along both its faces. Where
`corners`, each corner is cut flat too, through the points `d` from both edges on its faces. -/
def chamferAll (s : Solid) (d : Surd) (corners : Bool) : Res Solid := do
  let b ← Brep.make s
  let edges ← flatEdges b
  -- (Convex: no corner beyond any face.)
  for e in b.edges do for u in e.uses do
    if let some (.plane n x) := b.surfs[u.surf]? then
      if edges.any fun (p, q, _, _) => [p, q].any fun p => (n.dot p - x).sign * (if u.out then 1 else -1) > 0 then
        throw "a solid to chamfer all round that is not convex"
  let cut := fun (p q r inside : P3) =>
    let n := (q - p).cross (r - p)
    let n := if (n.dot (inside - p)).sign > 0 then -n else n
    halfSpace n (n.dot p)
  let bevels := edges.map fun (p, q, i, j) =>
    cut (p + i.smul d) (q + i.smul d) (p + j.smul d) (p + (i + j).smul (2 * d))
  let s' := bevels.foldl (· ∩ ·) s
  if !corners then return s'
  let points := (edges.flatMap fun (p, q, _, _) => [p, q]).foldl
    (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  points.foldlM (init := s') fun s' p => do
    -- The edges at the corner, each with its way out and its faces' ways in.
    let at_ := edges.filterMap fun (a, b, i, j) =>
      if a == p then some (b - a, i, j) else if b == p then some (a - b, i, j) else none
    -- On a face with edges along `v` and `w`, in by `i` and `j`: the point `d` from both.
    let marks := (Brep.pairs at_).filterMap fun ((v, i, i'), (w, j, j')) =>
      let n := v.cross w
      let pick := fun (a b : P3) => if (n.dot a).isZero then some a else if (n.dot b).isZero then some b else none
      match pick i i', pick j j' with
      | some i, some j =>
        -- p + x v + y w, where (x v + y w) · i = d and · j = d; v · i = 0 = w · j.
        some (p + v.smul (d / v.dot j) + w.smul (d / w.dot i))
      | _, _ => none
    match marks with
    | a :: b :: c :: rest =>
      let n := (b - a).cross (c - a)
      if !(rest.all fun q => (n.dot (q - a)).isZero) then throw "a corner with no one plane to cut it"
      let into := at_.foldl (fun acc (v, _, _) => acc + v) (vec 0 0 0)
      return s' ∩ cut a b c (a + into)
    | _ => throw "a corner of fewer than three faces"

end Solid
end LeanKernel
