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

/-- The fraction of the smallest numbers from `lo` to `hi`, both above zero: the first place where they differ as
continued fractions tells it. (`lo` itself after so many steps; that it lies between them is proved.) -/
def simplest : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let k : Rat := lo.floor
    if k = lo then lo else if k + 1 ≤ hi then k + 1 else k + 1 / simplest n (1 / (hi - k)) (1 / (lo - k))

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
  prim [(.sphere c (r * r), false)] (some ((Box.point c).grow (up r)))

/-- A cylinder from `p` to `q`. -/
def cylinder (p q : P3) (r : Surd) : Solid :=
  let a := q - p
  prim [(.cyl p a (r * r), false), (.plane a (a.dot q), false), (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

/-- A cone from `p`, of radius `r`, to `q`, of radius `s` less than `r`. -/
def frustum (p q : P3) (r s : Surd) : Solid :=
  let a := q - p
  let tip := p + a.smul (r / (r - s))
  prim [(.cone tip (-a) ((r - s) * (r - s) / a.dot a), false), (.plane a (a.dot q), false),
    (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

def ring (c a : P3) (R r : Surd) : Solid :=
  prim [(.torus c a R r, false)] (some ((Box.point c).grow (up (R + r))))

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

/-- On from where an outline has come to: straight, or round a centre, counter-clockwise or
not. -/
inductive Leg where
  | to (p : P2)
  | arc (centre : P2) (ccw : Bool) (p : P2)

def Leg.stop : Leg → P2 | to p => p | arc _ _ p => p

/-- The region within a closed outline (the last leg runs back to the start): convex parts of
the polygon of its corners, and for each arc the disc's part beyond its chord, added or cut. -/
structure Region where
  flat : List (List P2)
  added : List (P2 × Surd × P2 × P2)
  cut : List (P2 × Surd × P2 × P2)

def region (start : P2) (legs : List Leg) : Region :=
  let starts := start :: legs.map Leg.stop
  let corners := (starts.zip (legs.map some ++ [none])).foldr (init := ([] : List P2)) fun (p, _) acc =>
    if acc.head? == some p then acc else p :: acc
  let corners := if corners.getLast? == some start && corners.length > 1 then corners.dropLast else corners
  let twice := (sides corners).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
  let arcs := (starts.zip legs).filterMap fun (a, l) => match l with
    | .to _ => none
    | .arc c turn b =>
      let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
      -- (Its chord so that the arc's part lies left of it.)
      some (turn, if turn then (c, r2, b, a) else (c, r2, a, b))
  -- (Of two arcs alone the corners have no area: they are drawn counter-clockwise.)
  let anti := twice.sign ≥ 0
  ⟨convexParts corners.length (ccw corners), (arcs.filter (·.1 = anti)).map (·.2), (arcs.filter (·.1 ≠ anti)).map (·.2)⟩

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

/-- An outline drawn up from `z = lo` to `z = hi`. -/
def extrudePath (start : P2) (legs : List Leg) (lo hi : Surd) : Solid :=
  let g := region start legs
  let ends : List (Surf × Bool) := [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
  let side := fun ((a, b) : P2 × P2) =>
    let n := vec (b.2 - a.2) (a.1 - b.1) 0
    (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
  let round := fun ((c, r2, a, b) : P2 × Surd × P2 × P2) =>
    let b' := arcBox c r2 a b
    let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
    prim ((Surf.cyl (vec c.1 c.2 0) (vec 0 0 1) r2, false) :: side (a, b) :: ends)
      (some ⟨(b'.lo.1, b'.lo.2.1, z.lo.2.2), (b'.hi.1, b'.hi.2.1, z.hi.2.2)⟩)
  let flat := g.flat.map fun part => prim ((sides part).map side ++ ends)
    (joinBoxes (part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))))
  cuts (unions (flat ++ g.added.map round)) (g.cut.map round)

/-- An outline of points `(ρ, z)`, `ρ ≥ 0`, turned whole about the z axis. -/
def revolvePath (start : P2) (legs : List Leg) : Res Solid := do
  let g := region start legs
  let round := fun ((c, r2, a, b) : P2 × Surd × P2 × P2) => do
    let s ← if c.1.isZero then pure (Surf.sphere (vec 0 0 c.2) r2) else
      pure (Surf.torus (vec 0 0 c.2) (vec 0 0 1) c.1 (← rootOf "an arc's radius" r2))
    let b' := arcBox c r2 a b
    let out := b'.hi.1
    return prim ((s, false) :: (turnedSide a b).toList) (some ⟨(-out, -out, b'.lo.2.1), (out, out, b'.hi.2.1)⟩)
  let flat := g.flat.map fun part => prim ((sides part).filterMap fun (a, b) => turnedSide a b)
    (joinBoxes (part.map fun p => (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2))))
  return cuts (unions (flat ++ (← g.added.mapM round))) (← g.cut.mapM round)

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
  let points := points.foldl (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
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

/-- The recipe with each surface and box changed. -/
def mapped (f : Surf → Res (Surf × Bool)) (g : Box → Box) : Solid → Res Solid
  | prim sides box => do
    return prim (← sides.mapM fun (s, flip) => do let (t, turn) ← f s; return (t, flip != turn)) (box.map g)
  | union a b => do return union (← a.mapped f g) (← b.mapped f g)
  | inter a b => do return inter (← a.mapped f g) (← b.mapped f g)
  | diff a b => do return diff (← a.mapped f g) (← b.mapped f g)

/-- `(x, y, z)` carried to `o + x·i + y·j + z·k`: `i`, `j`, `k` of one length, square to each
other. Their length scales the solid. -/
def placed (s : Solid) (o i j k : P3) : Res Solid := do
  let l2 := i.dot i
  if j.dot j != l2 || k.dot k != l2 || !(i.dot j).isZero || !(j.dot k).isZero || !(k.dot i).isZero then
    throw "placed by a frame that is not square"
  let l ← rootOf "a frame's length" l2
  let way := fun (v : P3) => i.smul v.x + j.smul v.y + k.smul v.z
  let at_ := fun (p : P3) => o + way p
  let surf := fun (s : Surf) => (match s with
    | .plane n d => let m := way n; .plane m (d * l2 + m.dot o)
    | .sphere c r2 => .sphere (at_ c) (r2 * l2)
    | .cyl c a r2 => .cyl (at_ c) (way a) (r2 * l2)
    | .cone c a k2 => .cone (at_ c) (way a) k2
    | .torus c a R r => .torus (at_ c) (way a) (R * l) (r * l)
    | .quad c a p q s => .quad (at_ c) (way a) (p * l2) (q * l2) (s * l2)
    | .tube c u w => .tube (at_ c) (way u) (way w)
    | .egg c u v w => .egg (at_ c) (way u) (way v) (way w)
    | .saddle c u v w => .saddle (at_ c) (way u) (way v) (way w) : Surf)
  let box := fun (b : Box) =>
    let v := b.ivs
    let of := fun (o x y z : Surd) => Iv.ofSurd o + v.x * Iv.ofSurd x + v.y * Iv.ofSurd y + v.z * Iv.ofSurd z
    let x := of o.x i.x j.x k.x
    let y := of o.y i.y j.y k.y
    let z := of o.z i.z j.z k.z
    (⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩ : Box)
  s.mapped (fun s => .ok (surf s, false)) box

def moved (s : Solid) (o : P3) : Res Solid := s.placed o (vec 1 0 0) (vec 0 1 0) (vec 0 0 1)
def scaled (s : Solid) (k : Surd) : Res Solid := s.placed (vec 0 0 0) (vec k 0 0) (vec 0 k 0) (vec 0 0 k)

/-- The least of the boxes the parts of it are in that have one. -/
def extent : Solid → Option Box
  | .prim _ b => b
  | .union a b | .inter a b | .diff a b => match a.extent, b.extent with
    | some x, some y => some (x.join y)
    | x, none => x
    | none, y => y

/-- The boundary of a recipe, made at a size about ten where it is far from that, for the sake
of what is told in floating point, and put back: by a power of two, so exactly. -/
def boundary (s : Solid) : Res Brep := do
  let some b := s.extent | Brep.make s
  let size := max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))
  if size ≤ 0 || (1 ≤ size && size ≤ 512) then Brep.make s else
  let e : Int := (Rat.float size).log2.round.toInt64.toInt - 4
  let k : Rat := if e ≥ 0 then (2 : Rat) ^ e.toNat else 1 / (2 : Rat) ^ (-e).toNat
  let b ← Brep.make (← s.scaled (Surd.ofRat (1 / k)))
  let up := fun (p : P3) => p.smul (Surd.ofRat k)
  let surf := fun (s : Surf) => do
    match ← (Solid.prim [(s, false)] none).scaled (Surd.ofRat k) with
    | .prim [(s, _)] _ => return s
    | _ => throw "a surface scaled"
  let curve := fun (g : Curve) => (do match g with
    | .line p v => return .line (up p) (up v)
    | .circle c a u w r2 => return .circle (up c) a (up u) (up w) (r2 * Surd.ofRat (k * k))
    | .ellipse c u w => return .ellipse (up c) (up u) (up w)
    | .traced g => return .traced ⟨← surf g.a, ← surf g.b, g.knots.map fun (p, v) => (up p, up v)⟩ : Res Curve)
  return ⟨← b.surfs.mapM surf,
    ← b.edges.mapM fun e => do
      return { e with curve := ← curve e.curve, tips := e.tips.map fun (p, q) => (up p, up q) },
    b.whole⟩

/-- Drawn in the plane `y = 0`, its second coordinate up: `(x, y, z)` carried to `(x, -z, y)`. -/
def upright (s : Solid) : Res Solid := s.placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)
/-- Turned about the z axis by the angle of a cosine and a sine. -/
def turned (s : Solid) (cos sin : Surd) : Res Solid :=
  s.placed (vec 0 0 0) (vec cos sin 0) (vec (-sin) cos 0) (vec 0 0 1)

/-! ### Faces moved -/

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
  | _ => throw s!"a {s.kind}'s surface moved out is none of these"

/-- The recipe with each of its faces moved out by `t`, the moved faces run on until they meet,
so that edges stay sharp; the surfaces `still` holds stay. It is the solid of every point at
least `-t` inside for what is met and cut of balls, half spaces and the like. A union's parts
would each be moved: refused. -/
def sharply (t : Surd) (still : Surf → Bool) : Solid → Res Solid
  | prim sides box => do
    let grown := box.map fun b => if t.sign > 0 then b.grow (up t * 8) else b
    let empty := prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] (some ⟨(0, 0, 0), (0, 0, 0)⟩)
    let l ← sides.mapM fun (s, flip) => do
      if still s then return some (some (s, flip))
      match ← Surf.out s (if flip then -t else t) with
      | some s => return some (some (s, flip))
      | none => return if flip then some none else none
    match l.mapM id with
    | none => return empty
    | some l => return prim (l.filterMap id) grown
  | inter a b => do return inter (← a.sharply t still) (← b.sharply t still)
  | diff a b => do return diff (← a.sharply t still) (← b.sharply (-t) still)
  | union _ _ => throw "a union's faces are not moved one part at a time"

/-- The solid less what is more than `t` in from its faces, those on the surfaces `opening`
holds left out: they are the wall's rim. -/
def shell (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid := do
  return s \ (← s.sharply (-t) opening)

/-- An opening: the plane with this way out. -/
def facing (n : P3) (d : Surd) : Surf → Bool := fun s => ((Surf.plane n d).same s) = some false

/-- The part of a solid from `+x` round to the angle of the given cosine and sine, half a turn
at most. -/
def sector (s : Solid) (cos sin : Surd) : Solid :=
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
