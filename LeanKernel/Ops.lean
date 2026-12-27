import LeanKernel.Measure
import LeanKernel.Held
import LeanKernel.Tags

/-!
# Operations

In this file we define the operations a user of the kernel builds solids with.

## Main definitions

* `degrees`: an angle in degrees as its cosine and sine, exact where possible.
* `degreesExactness`: whether `degrees` gives an angle exactly or rounds it.
* `Solid.block`, `Solid.ball`, `Solid.cylinder`, `Solid.frustum`, `Solid.ring`: primitive solids.
* `Solid.extrude`, `Solid.revolve`: solids from outlines of straight edges.
* `Solid.extrudePath`, `Solid.revolvePath`: solids from outlines with arcs and rational parabolas.
* `Solid.solidly`: whether some four of some points are not in one plane.
* `Solid.hull`: the convex hull of some points that span a solid.
* `Solid.sharplyByParts`: the offset with sharp edges of a recipe whose sides can be moved one by one.
* `Solid.chamferAll`: the chamfers of a convex polyhedral solid.

## Tags

extrude, revolve, offset, shell, chamfer, fillet, convex hull, arc, conic
-/

namespace LeanKernel

instance : OfScientific Surd := ⟨fun m s e => Surd.ofRat (OfScientific.ofScientific m s e)⟩

def ratio (a b : Int) : Surd := Surd.ofRat ((a : Rat) / (b : Rat))
/-- `root n` is the square root of the natural number `n`. -/
def root (n : Nat) : Surd := Surd.sqrtRat n

/-- `sqrt q` is the square root of the non-negative rational `q`. -/
def sqrt (q : Rat) : Surd := Surd.sqrtRat q

/-- `sinCos x` is the pair of Taylor series `x - x³/3! + x⁵/5! …` and `1 - x²/2! + …`, as rationals to 40
decimal places, for `x` up to 4. -/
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

/-- `rooted a` is the cosine and sine of the angle `a`, in degrees, where `a` is a whole multiple of 3° or such an
angle halved any number of times, written with square roots, and `none` for any other angle. A whole multiple of 3° is
a sum of multiples of 30° and 45° less a multiple of 36°. Each halving takes the square roots of $(1 + c)/2$ and
$(1 - c)/2$, where $c$ is the cosine of the doubled angle, with the signs of the quarter turn that the angle is in. Some
other angles have a cosine and sine written with square roots too, such as 360°/17, but `rooted` gives none for them. -/
def rooted (a : Rat) : Option (Surd × Surd) :=
  let turned := fun (x y : Surd × Surd) => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let times := fun (n : Nat) (x : Surd × Surd) => n.repeat (turned x) (1, 0)
  let h : Surd := Surd.ofRat (1 / 2)
  let rec go : Nat → Rat → Option (Surd × Surd)
    | 0, a => do
      let a := (a.num % 360).toNat
      let k ← (List.range 5).find? fun k => (a + 36 * k) % 15 = 0
      let b := a + 36 * k
      let (i, j) := if b % 30 = 0 then (b / 30, 0) else ((b + 360 - 45) / 30, 1)
      let fifth := ((1 + root 5) * h * h, -(← (10 - 2 * root 5).root?) * h * h)
      return turned (turned (times i (root 3 * h, h)) (times j (root 2 * h, root 2 * h))) (times k fifth)
    | n + 1, a => do
      -- The doubled angle's cosine gives this angle's cosine and sine up to sign, and the quarter turn it is in gives
      -- their signs.
      let (c, _) ← go n (2 * a)
      let (x, y) := (← ((1 + c) * h).root?, ← ((1 - c) * h).root?)
      let a := a - 360 * (a / 360).floor
      return (if 90 < a ∧ a < 270 then -x else x, if 180 < a then -y else y)
  let halves := a.den.log2
  if a.den = 2 ^ halves then go halves a else none

/-- `degrees a` is the angle `a`, in degrees, as its cosine and sine. They are exact where `rooted` gives them, for a
whole multiple of 3° or such an angle halved any number of times. Any other angle is known only by its decimals, so it
becomes the simplest rotation with rational cosine and sine within 10⁻¹⁶ of them. The angle of a slope or of an integer
triangle, such as $\arccos(4/5)$, then comes out exact.

What is made from these numbers does not carry the rounding: a recipe that takes them is marked by nothing. An
`Angle` from `Angle.ofDegrees` carries it, and `Solid.withMark` marks a recipe that takes them. -/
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

/-- `degreesExactness a` is how exact `degrees a` is: `exact` where `rooted` gives the angle's cosine and sine, for a
whole multiple of 3° or one halved any number of times, and `rounded` for any other angle, which `degrees` replaces by
a nearby one. -/
def degreesExactness (a : Rat) : Exactness :=
  if (rooted (a - 90 * (a / 90).floor)).isSome then .exact else .rounded

/-- `acosDeg c` is the angle, in degrees, whose cosine is `c`, to about thirty places. The cosine `c` lies between -1
and 1. Applied to this angle, `degrees` gives the cosine back exactly if the sine is rational too. What is made from
this number does not carry its rounding (`Solid.withMark`). -/
def acosDeg (c : Rat) : Rat :=
  let x := (List.range 8).foldl (init := (3 / 2 : Rat)) fun x _ =>
    let (s, d) := sinCos x; let y := x + (d - c) / s; mkRat (y * (10 ^ 40 : Nat)).floor (10 ^ 40)
  x * 360 / (Iv.pi.lo + Iv.pi.hi)

/-- `tanDeg a` is the tangent of the angle `a`, in degrees, from `degrees a`, so it is rounded where that is. What is
made from this number does not carry the rounding (`Solid.withMark`). -/
def tanDeg (a : Rat) : Surd := let (c, s) := degrees a; s / c

/-- An `Angle` is an angle given by its cosine `cos` and sine `sin`, with how exact they are. An operation that takes
an `Angle` marks what it makes no more exact than the angle (`Solid.withMark`). -/
structure Angle where
  /-- The cosine of the angle. -/
  cos : Surd
  /-- The sine of the angle. -/
  sin : Surd
  /-- How exact `cos` and `sin` are: `rounded` where they are those of an angle near the one meant. -/
  mark : Exactness := .exact

/-- `Angle.ofDegrees a` is the angle `a`, in degrees, as `degrees a` gives it, marked as `degreesExactness a` says. -/
def Angle.ofDegrees (a : Rat) : Angle :=
  let (cos, sin) := degrees a
  { cos, sin, mark := degreesExactness a }

def up (x : Surd) : Rat := (Iv.ofSurd x).hi

namespace Solid

/-- `halfSpace n d` is the half-space of points with `n · x ≤ d`. -/
def halfSpace (n : P3) (d : Surd) : Solid := prim [(.plane n d, false)] none

/-- `block lo hi` is the block of the points from `lo` to `hi` along each axis. The corner `lo` is the one with the
least coordinates: corners that are in the other order along an axis have no point between them, and are refused. -/
def block (lo hi : P3) : Solid :=
  if (hi - lo).x.isZero || (hi - lo).y.isZero || (hi - lo).z.isZero then refused
      { kind := .invalid,
        why := s!"a block with a side of no length: it runs from {lo} to {hi}; give its two corners different x, y and z",
        operands := [.point lo, .point hi], operation := some "block" } else
  let along : List (String × Surd × Surd) := [("x", lo.x, hi.x), ("y", lo.y, hi.y), ("z", lo.z, hi.z)]
  if let some (axis, a, b) := along.find? fun (_, a, b) => b.lt a then
    let swap := s!"give the smaller {axis} in the first corner"
    refused
        { kind := .invalid,
          why := s!"a block whose corners are in the other order along {axis}, from {a} down to {b}; {swap}",
          operands := [.point lo, .point hi], operation := some "block" } else
  prim [(.plane (vec 1 0 0) hi.x, false), (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
    (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
    (.plane (vec 0 0 (-1)) (-lo.z), false)] (some ((Box.point lo).join (Box.point hi)))

/-- `tubeBox p q a r` is a bounding box of the discs of radius `r` perpendicular to `a`, from `p` to `q`. -/
def tubeBox (p q a : P3) (r : Surd) : Box :=
  let b := (Box.point p).join (Box.point q)
  -- The fraction of `a` that is not along the coordinate axis is a sum of two squares over a sum of three.
  let reach := fun (x : Surd) => Iv.up (up r * (Iv.sqrtOfSquare (.ofSurd (1 - x * x / a.dot a))).hi)
  -- The box has no extent along an axis the discs are perpendicular to, so that flush ends stay flush.
  let reach := fun (x : Surd) => if (1 - x * x / a.dot a).isZero then 0 else reach x
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

def ball (c : P3) (r : Surd) : Solid :=
  if r.sign ≤ 0 then refused
      { kind := .invalid, why := s!"a ball with no radius: its radius is {r}, and has to be above 0",
        operands := [.number r], operation := some "ball" } else
  prim [(.sphere c (r * r), false)] (some ((Box.point c).grow (up r)))

/-- `cylinder p q r` is the cylinder of radius `r` from `p` to `q`. -/
def cylinder (p q : P3) (r : Surd) : Solid :=
  let a := q - p
  if r.sign ≤ 0 || a.isZero then refused
      { kind := .invalid,
        why := s!"a cylinder with no radius or no length: its radius is {r}, and it runs from {p} to {q}",
        operands := [.point p, .point q, .number r], operation := some "cylinder" } else
  prim [(.cyl p a (r * r), false), (.plane a (a.dot q), false), (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

/-- `frustum p q r s` is the truncated cone from `p`, with radius `r`, to `q`, with radius `s`. -/
def frustum (p q : P3) (r s : Surd) : Solid :=
  if r == s then cylinder p q r else
  let given : List Refusal.Operand := [.point p, .point q, .number r, .number s]
  let (p, q, r, s) := if r.lt s then (q, p, s, r) else (p, q, r, s)
  if s.sign < 0 || (q - p).isZero then
    refused
      { kind := .invalid,
        why := s!"a cone with a radius below nothing, or no length: its radii are {r} and {s}, and it runs between {p} and {q}",
        operands := given, operation := some "frustum" } else
  let a := q - p
  let tip := p + a.smul (r / (r - s))
  prim [(.cone tip (-a) ((r - s) * (r - s) / a.dot a), false), (.plane a (a.dot q), false),
    (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

def ring (c a : P3) (R r : Surd) : Solid :=
  if r.sign ≤ 0 || R.isZero || a.isZero then refused
      { kind := .invalid,
        why := s!"a ring with no radius or no axis: its radii are {R} and {r}, and its axis is along {a}",
        operands := [.point c, .number R, .number r], operation := some "ring" } else
  -- With its centre circle past the axis, a lemon reaches furthest at its tips, on the axis.
  let reach := if R.sign < 0 then (Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).hi else up (R + r)
  prim [(.torus c a R r, false)] (some ((Box.point c).grow reach))

/-- `downward what lo hi` is the refusal of `what`, drawn from the height `lo` up to `hi`, where `hi` is below `lo`:
nothing lies between the two. -/
def downward (what : String) (lo hi : Surd) : Refusal :=
  { kind := .invalid,
    why := s!"{what} whose heights are in the other order, from {lo} down to {hi}; give the lower height first",
    operands := [.number lo, .number hi] }

/-- `quadric p q s lo hi` is the set of points with `ρ² ≤ p + q z + s z²` about the z axis, between the heights
`lo` and `hi`. It is refused unless `lo` is below `hi`. -/
def quadric (p q s lo hi : Surd) : Solid :=
  if (hi - lo).isZero then refused
      { kind := .invalid,
        why := s!"a quadric of no height: it runs from {lo} to {hi}",
        operands := [.number lo, .number hi], operation := some "quadric" } else
  if hi.lt lo then refused ((downward "a quadric" lo hi).during "quadric") else
  let rho2 := fun (z : Surd) => (Iv.ofSurd (p + q * z + s * z * z)).hi
  -- The solid is widest at an end or, where it narrows towards both ends, in the middle.
  let mid := if s.sign < 0 then rho2 (-(q / (2 * s))) else 0
  -- Where `ρ²` would be negative there are no points, and nothing to bound.
  let r := Iv.sqrtHi (max 0 (max mid (max (rho2 lo) (rho2 hi))))
  let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
  prim [(.quad (vec 0 0 0) (vec 0 0 1) p q s, false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ⟨(-r, -r, z.lo.2.2), (r, r, z.hi.2.2)⟩)

/-- `ellipticCylinder a b lo hi` is the ellipse with semi-axes `a` along x and `b` along y, extruded from `lo` up to
`hi`. It is refused unless `lo` is below `hi`. -/
def ellipticCylinder (a b lo hi : Surd) : Solid :=
  if a.isZero || b.isZero || (hi - lo).isZero then refused
      { kind := .invalid,
        why := s!"an elliptic cylinder with no width or no height: its semi-axes are {a} and {b}, and it runs from {lo} to {hi}",
        operands := [.number a, .number b, .number lo, .number hi], operation := some "ellipticCylinder" } else
  if hi.lt lo then refused ((downward "an elliptic cylinder" lo hi).during "ellipticCylinder") else
  prim [(.tube (vec 0 0 0) (vec a 0 0) (vec 0 b 0), false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ((Box.point (vec a b lo)).join (Box.point (vec (-a) (-b) hi))))

def unions : List Solid → Solid
  | [] => prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] none
  | [a] => a
  | a :: rest => a ∪ unions rest

def cuts (a : Solid) (l : List Solid) : Solid := l.foldl (· \ ·) a

/-! ### Flat outlines -/

abbrev P2 := Surd × Surd

/-- `parabolic a b c` is the region inside the parabola that leaves `a` towards `b` and comes from `b` to `c`,
extruded upward. It continues past both ends. -/
def parabolic (a b c : P2) : Solid :=
  let of := fun (p : P2) => vec p.1 p.2 0
  let (a, b, c) := (of a, of b, of c)
  let (u, w) := ((b - a).smul 2, a - b.smul 2 + c)
  if (u.cross w).isZero then refused
      { kind := .invalid, why := s!"a parabola through three points on a line: {a}, {b} and {c}",
        operands := [.point a, .point b, .point c], operation := some "parabolic" } else
  prim [(.trough a u w, false)] none

/-- `left a b c` is the sign of twice the signed area of `a b c`, positive with `c` to the left of `a b`. -/
protected def left (a b c : P2) : Int := ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign

protected def sides {α : Type} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/-- `earParts fuel l` splits the counter-clockwise outline `l` into convex parts, one ear at a time. -/
def earParts : Nat → List P2 → List (List P2)
  | 0, _ => []
  | fuel + 1, l =>
    if l.length < 3 then []
    else if (Solid.sides l).all fun (a, b) => l.all fun c => Solid.left a b c ≥ 0 then [l]
    else
      let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
      let ear := turned.findSome? fun
        | a :: b :: c :: rest =>
          if Solid.left a b c > 0 && rest.all fun p =>
            !(Solid.left a b p ≥ 0 && Solid.left b c p ≥ 0 && Solid.left c a p ≥ 0) then some ([a, b, c], a :: c :: rest) else none
        | _ => none
      match ear with
      | some (t, rest) => t :: earParts fuel rest
      | none => []

/-- `cutIn hubs l` splits the outline `l` in two at a reflex vertex, along one of that vertex's two edges extended to
the first edge it meets. Where another edge passes through the vertex, as the chord of an arc can, that edge is the
first, and the outline comes apart there. We prefer a cut from or to a point of `hubs`, the centres of arcs, so that
no cut extends along a tangent of an arc. Next we prefer a cut that ends at a vertex, and then the shorter. -/
def cutIn (hubs l : List P2) : Option (List P2 × List P2) :=
  let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
  let hit := fun (b d : P2) (rest : List P2) =>
    -- We find the nearest point `b + t d` on an edge from x to y, with the number of vertices before it.
    ((rest.zip (rest.drop 1)).zipIdx.filterMap fun ((x, y), i) =>
      let e := (y.1 - x.1, y.2 - x.2)
      let det := d.1 * e.2 - d.2 * e.1
      if det.isZero then none else
        let w := (x.1 - b.1, x.2 - b.2)
        let t := (w.1 * e.2 - w.2 * e.1) / det
        let s := (w.1 * d.2 - w.2 * d.1) / det
        if t.sign ≥ 0 && s.sign ≥ 0 && (s - 1).sign ≤ 0 then
          some (t, i, if s.isZero then x else if (s - 1).isZero then y else (x.1 + e.1 * s, x.2 + e.2 * s))
        else none).foldl (fun (acc : Option (Surd × Nat × P2)) h => match acc with
          | some k => if (h.1 - k.1).sign < 0 then some h else acc
          | none => some h) none
  let tidy := fun (l : List P2) =>
    -- We keep no vertex twice, and none where the outline does not turn.
    let l := (Solid.sides l).filterMap fun (a, b) => if a == b then none else some a
    let n := l.length
    (((l.drop (n - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))).filter fun (a, b, c) => Solid.left a b c ≠ 0).map (·.2.1)
  let cuts := turned.flatMap fun
    | b :: rest => match rest.getLast?, rest.head? with
      | some a, some c =>
        if Solid.left a b c ≥ 0 then [] else
          [a, c].filterMap fun from_ =>
            let d := (b.1 - from_.1, b.2 - from_.2)
            (hit b d rest).map fun (t, i, h) =>
              ((if hubs.contains from_ || hubs.contains b then 2 else 0) + (if rest.contains h then 1 else 0), t * t * (d.1 * d.1 + d.2 * d.2), tidy (b :: rest.take (i + 1) ++ [h]), tidy (b :: h :: rest.drop (i + 1)))
      | _, _ => []
    | [] => []
  (cuts.foldl (fun (acc : Option (Nat × Surd × List P2 × List P2)) x => match acc with
    | some k => if x.1 > k.1 || (x.1 = k.1 && (x.2.1 - k.2.1).sign < 0) then some x else acc
    | none => some x) none).map (·.2.2)

/-- `slicedParts hubs fuel l` splits the counter-clockwise outline `l` into convex parts. Where the outline is
convex, it is the only part. Otherwise we cut along extensions of its own edges, so that the parts have no walls
other than the outline's. -/
def slicedParts (hubs : List P2) : Nat → List P2 → Option (List (List P2))
  | 0, _ => none
  | fuel + 1, l =>
    if l.length < 3 then some []
    else if (Solid.sides l).all fun (a, b) => l.all fun c => Solid.left a b c ≥ 0 then some [l]
    else do
      let (x, y) ← cutIn hubs l
      return (← slicedParts hubs fuel x) ++ (← slicedParts hubs fuel y)

def convexParts (fuel : Nat) (l : List P2) (hubs : List P2 := []) : List (List P2) :=
  (slicedParts hubs (2 * fuel) l).getD (earParts fuel l)

/-- `twiceArea l` is twice the signed area the outline `l` encloses, positive where it goes round counter-clockwise. -/
def twiceArea (l : List P2) : Surd := (Solid.sides l).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)

def ccw (l : List P2) : List P2 :=
  if (twiceArea l).sign < 0 then l.reverse else l

/-- `tidied l` is the closed outline through the points `l` with each point that repeats the one before it left out,
the first point counting as the one after the last. Its signed area is that of `l`. -/
def tidied (l : List P2) : List P2 :=
  let l := l.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) []
  if l.length > 1 && l.getLast? == l.head? then l.dropLast else l

/-- `toldPoint p` writes the point `p` of an outline. -/
def toldPoint (p : P2) : String := s!"({p.1}, {p.2})"

/-- `segmentsMeet a b c d` lists points where the segments from `a` to `b` and from `c` to `d` meet: where they
cross, the ends of either that lie on the other, and, where they overlap along a stretch, a point inside it. It is
empty exactly where they do not meet. -/
def segmentsMeet (a b c d : P2) : List P2 :=
  let on := fun (p q x : P2) =>
    Solid.left p q x = 0 && ((x.1 - p.1) * (x.1 - q.1)).sign ≤ 0 && ((x.2 - p.2) * (x.2 - q.2)).sign ≤ 0
  let e : P2 := (b.1 - a.1, b.2 - a.2)
  let f : P2 := (d.1 - c.1, d.2 - c.2)
  if Solid.left a b c * Solid.left a b d < 0 && Solid.left c d a * Solid.left c d b < 0 then
    let k := ((c.1 - a.1) * f.2 - (c.2 - a.2) * f.1) / (e.1 * f.2 - e.2 * f.1)
    [(a.1 + e.1 * k, a.2 + e.2 * k)]
  else
    let ends := ([a, b].filter (on c d ·) ++ [c, d].filter (on a b ·)).eraseDups
    -- Two different points in common lie on one line, and so does the stretch between them.
    match ends with
    | p :: q :: _ => ends ++ [((p.1 + q.1) / 2, (p.2 + q.2) / 2)]
    | _ => ends

/-- `crossed l` is the first two sides of the closed outline through the points `l` that meet other than where one
ends and the next starts, with the points where they meet. The outline is simple where there are none. No point of
`l` is the one before it. -/
def crossed (l : List P2) : Option ((P2 × P2) × (P2 × P2) × List P2) :=
  let s := (Solid.sides l).zipIdx
  s.findSome? fun ((a, b), i) => (s.drop (i + 1)).findSome? fun ((c, d), j) =>
    -- Two sides that follow each other share the corner between them.
    let shared := (if j = i + 1 then [b] else []) ++ (if i = 0 && j + 1 = s.length then [a] else [])
    match (segmentsMeet a b c d).filter (!shared.contains ·) with
    | [] => none
    | at_ => some ((a, b), (c, d), at_)

/-- `meetAt ps` says that two sides or legs of an outline meet at the first of the points `ps`, and what is asked of
them. -/
def meetAt (ps : List P2) : String :=
  let at_ := match ps with | p :: _ => s!" at {toldPoint p}" | [] => ""
  s!"meet{at_}, and may meet only where one ends and the next starts"

/-- `sidesMeet (a, b) (c, d) ps` says that the sides from `a` to `b` and from `c` to `d` of an outline meet, at the
points `ps`. -/
def sidesMeet (s t : P2 × P2) (ps : List P2) : String :=
  s!"its sides from {toldPoint s.1} to {toldPoint s.2} and from {toldPoint t.1} to {toldPoint t.2} {meetAt ps}"

/-- `notSimple l at_` is the refusal of the closed outline through the points `l` where it is not simple: two of its
sides meet other than where one ends and the next starts. It is about the points where they meet, placed in space by
`at_`. No point of `l` is the one before it. -/
def notSimple (l : List P2) (at_ : P2 → P3) : Option Refusal :=
  (crossed l).map fun (a, b, ps) =>
    { kind := .invalid,
      why := s!"an outline that crosses or touches itself: {sidesMeet a b ps}",
      operands := ps.map fun p => .point (at_ p) }

/-- `noArea outline op` is the refusal of the closed outline through the points `outline`, whose signed area is zero, by
the operation `op`. It says where two sides meet that should not, if any do: they do where the outline crosses itself
into loops that go round opposite ways, or runs back along itself. -/
def noArea (outline : List P2) (op : String) : Refusal :=
  let where_ := match crossed (tidied outline) with
    | some (a, b, ps) => ": " ++ sidesMeet a b ps
    | none => ", so it encloses nothing"
  { kind := .invalid, why := "an outline whose signed area is zero" ++ where_, operation := some op }

/-- `cutWhole l parts` holds when the convex parts `parts` of the counter-clockwise outline `l` each enclose some
area, and together as much as `l`, so that no part lies on a line and none of `l` is left out. -/
def cutWhole (l : List P2) (parts : List (List P2)) : Bool :=
  parts.all (fun p => (twiceArea p).sign > 0) && (parts.foldl (fun acc p => acc + twiceArea p) 0) == twiceArea l

/-- `extrude outline lo hi` is the outline in the plane `z = lo`, extruded up to `z = hi`, and refused unless `lo` is
below `hi`. The outline is closed: its last point is joined to its first. A point that repeats the one before it, the
first counting as the one after the last, is left out (`tidied`). The rest must be a simple outline: no two of its sides
meet other than where one ends and the next starts, so an outline that crosses itself, runs back along itself, as a slit
or a spike does, or touches itself at a corner is refused (`notSimple`). Its signed area must not be zero, and the
convex parts it is cut into must each enclose some area and together make it up (`cutWhole`). -/
def extrude (outline : List P2) (lo hi : Surd) : Solid :=
  if (hi - lo).isZero then refused
      { kind := .invalid,
        why := s!"an outline drawn up by no height: it runs from {lo} to {hi}",
        operands := [.number lo, .number hi], operation := some "extrude" } else
  if hi.lt lo then refused ((downward "an outline drawn up" lo hi).during "extrude") else
  if (twiceArea outline).isZero then refused (noArea outline "extrude") else
  let outline := tidied outline
  match notSimple outline fun p => vec p.1 p.2 lo with
  | some why => refused (why.during "extrude")
  | none =>
  let parts := convexParts outline.length (ccw outline)
  if !cutWhole (ccw outline) parts then
    refused { kind := .unsupported, why := "an outline not cut into convex parts that make it up", operation := some "extrude" } else
  unions (parts.map fun part =>
    -- A point the outline repeats is the end of no side.
    let walls := ((Solid.sides part).filter fun (a, b) => a != b).map fun (a, b) =>
      let n := vec (b.2 - a.2) (a.1 - b.1) 0
      (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
    let boxes := part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))
    prim (walls ++ [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)])
      (match boxes with | b :: rest => some (rest.foldl Box.join b) | [] => none))

/-- `turnedSide a b` is the region left of the line from `a` to `b`, in points `(ρ, z)`, revolved about the z axis.
It is given as a surface and whether the region is outside it, and it is `none` where the line is the axis, or where
`a` and `b` are one point and there is no line. -/
def turnedSide (a b : P2) : Option (Surf × Bool) :=
  let z := vec 0 0 1
  -- The region is `α ρ + β z ≤ γ`.
  let α := b.2 - a.2
  let β := a.1 - b.1
  let γ := α * a.1 + β * a.2
  if α.isZero then (if β.isZero then none else some (Surf.plane (vec 0 0 β) γ, false))
  else if β.isZero then
    -- Beyond the axis it constrains nothing.
    if a.1.sign ≤ 0 then none else some (Surf.cyl (vec 0 0 0) z (a.1 * a.1), α.sign < 0)
  else
    -- We compute its apex, and the direction in which `ρ = (γ - β z) / α` opens.
    let k := β / α
    some (Surf.cone (vec 0 0 (γ / β)) (vec 0 0 (-k)) (k * k), α.sign < 0)

def joinBoxes (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

/-- `revolveCut outline` is the part at `ρ ≥ 0` of the outline of points `(ρ, z)`, revolved a full turn about the z
axis. It reads the outline as `extrude` does: closed, without the points that repeat the one before, and refused unless
it is simple. Unlike `revolve`, it takes an outline that reaches past the axis, as the kernel's own outlines can, such
as the section of a cone offset past its apex; a recipe states its outline at `ρ ≥ 0` and takes `revolve`. An
outline with no point at `ρ > 0` is refused, since its part at `ρ ≥ 0` is at most a piece of the axis. -/
def revolveCut (outline : List P2) : Solid :=
  if (twiceArea outline).isZero then refused (noArea outline "revolve") else
  let outline := tidied outline
  match notSimple outline fun p => vec p.1 0 p.2 with
  | some why => refused (why.during "revolve")
  | none =>
  if !outline.any (·.1.sign > 0) then
    refused
        { kind := .invalid,
          why := "an outline with no point off the axis at ρ above 0: ρ is the distance from the axis",
          operands := (outline.take 1).map fun p => .point (vec p.1 0 p.2), operation := some "revolve" } else
  let parts := convexParts outline.length (ccw outline)
  if !cutWhole (ccw outline) parts then
    refused { kind := .unsupported, why := "an outline not cut into convex parts that make it up", operation := some "revolve" } else
  -- A convex part with no point at `ρ > 0` has only a piece of the axis at `ρ ≥ 0`, and its sides, which constrain
  -- nothing past the axis, would bound no solid; it is left out.
  unions ((parts.filter fun part => part.any (·.1.sign > 0)).map fun part =>
    prim ((Solid.sides part).filterMap fun (a, b) => turnedSide a b) (joinBoxes (part.map fun p =>
      (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))

/-- `revolve outline` is the outline of points `(ρ, z)`, `ρ ≥ 0`, revolved a full turn about the z axis. An outline
with a point at `ρ < 0` is refused; its sides may lie on the axis. It is read as `extrude` reads an outline: closed,
without the points that repeat the one before, and refused unless it is simple (`revolveCut`). -/
def revolve (outline : List P2) : Solid :=
  if (twiceArea outline).isZero then refused (noArea outline "revolve") else
  match outline.find? (·.1.sign < 0) with
  | some p => refused
      { kind := .invalid,
        why := s!"an outline that reaches past the axis, to ρ below 0, at {toldPoint p}: ρ is the distance from the axis",
        operands := [.point (vec p.1 0 p.2)], operation := some "revolve" }
  | none => revolveCut outline

/-! ### Outlines with arcs -/

/-- A `Leg` is the next piece of an outline from the point it has reached. It is a straight line, an arc about a
centre, counter-clockwise or not, or a rational parabola with a control point between its ends. The square of that
control point's weight is `w2`, and the end weights are 1. -/
inductive Leg where
  | to (p : P2)
  | arc (centre : P2) (ccw : Bool) (p : P2)
  | bend (pole : P2) (w2 : Surd) (p : P2)

def Leg.stop : Leg → P2 | to p => p | arc _ _ p => p | bend _ _ p => p

/-- `Leg.conic a b p` is the leg of a rational parabola from `a` via the control point `b` to `p`, each with its
weight. It is a circular arc where the control point is equidistant from both ends and the weight is the cosine of
half the angle it turns through. -/
def Leg.conic : P2 × Surd → P2 × Surd → P2 × Surd → Res Leg
  | (a, wa), (b, wb), (p, wp) =>
    let dot := fun (x y : P2) => x.1 * y.1 + x.2 * y.2
    let u : P2 := (b.1 - a.1, b.2 - a.2)
    let v : P2 := (p.1 - b.1, p.2 - b.2)
    let d : P2 := (p.1 - a.1, p.2 - a.2)
    let turn := u.1 * v.2 - u.2 * v.1
    if !(wa.sign > 0 && wb.sign > 0 && wp.sign > 0) then
      refuse .invalid "a pole's weight that is not above zero" [.number wa, .number wb, .number wp]
    else if turn.isZero && (dot u v).sign ≥ 0 then return .to p
    else if !turn.isZero && dot u u == dot v v && 4 * (wb * wb) * dot u u == wa * wp * dot d d then
      -- The centre lies on both lines perpendicular to the curve at its ends.
      let k := dot u d / turn
      return .arc (p.1 - v.2 * k, p.2 + v.1 * k) (turn.sign > 0) p
    else if turn.isZero then refuse .invalid "a rational parabola that turns back on itself"
    else return .bend b (wb * wb / (wa * wp)) p

/-- `Leg.conics a l` is the list of legs of a spline of rational parabolas, with a control point between each two
ends. -/
def Leg.conics : P2 × Surd → List (P2 × Surd) → Res (List Leg)
  | _, [] => return []
  | _, [_] => refuse .invalid "a spline of rational parabolas with a pole too few"
  | a, b :: p :: rest => return (← Leg.conic a b p) :: (← Leg.conics p rest)

/-- A `Cap` is the region between a curved leg and its chord `a b`, to the left of the chord, which is the part of a
conic there. The curve is either an arc about a centre, given with its radius squared, or tangent to the lines from a
control point, given with that point's weight squared. -/
structure Cap where
  conic : Conic
  a : P2
  b : P2
  by_ : (P2 × Surd) ⊕ (P2 × Surd)

/-- `c.misses p q` is whether the straight line from `p` to `q` is shown to be nowhere inside the conic of the cap `c`. -/
def Cap.misses (c : Cap) (p q : P2) : Bool :=
  -- At fraction `t` of the way along it, the conic's value is `f + k t + m t²`.
  let mid := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  let (f, g, h) := (c.conic.at_ p.1 p.2, c.conic.at_ q.1 q.2, c.conic.at_ mid.1 mid.2)
  let m := 2 * (f + g - 2 * h)
  let k := g - f - m
  f.sign ≥ 0 && g.sign ≥ 0 && (k.sign ≥ 0 || (k + 2 * m).sign ≤ 0 || (4 * m * f - k * k).sign ≥ 0)

/-- `c.crossing p q` is the point at which the line through `p` and `q` crosses the line of the chord of the cap `c`. -/
def Cap.crossing (c : Cap) (p q : P2) : P2 :=
  let off := fun (z : P2) => (c.b.1 - c.a.1) * (z.2 - c.a.2) - (c.b.2 - c.a.2) * (z.1 - c.a.1)
  let (x, y) := (off p, off q)
  ((p.1 * y - q.1 * x) / (y - x), (p.2 * y - q.2 * x) / (y - x))

/-- `c.clear e` is whether the edge `e` is clear of the cap `c`, that is, whether it lies entirely on the other side
of the chord, or nowhere inside the conic, or crosses the chord's line and is nowhere inside the conic on the cap's side of it. -/
def Cap.clear (c : Cap) : P2 × P2 → Bool
  | (p, q) =>
    let (x, y) := (Solid.left c.a c.b p, Solid.left c.a c.b q)
    x ≤ 0 && y ≤ 0 && (x < 0 || y < 0) || c.misses p q ||
      x < 0 && 0 < y && c.misses (c.crossing p q) q || y < 0 && 0 < x && c.misses (c.crossing q p) p

/-- `bent at_ a p b w2` is the surface tangent to the lines from `at_ p` to `at_ a` and `at_ b` at those points,
extruded perpendicular to them. Its cross-section is `Conic.blend`. -/
def bent (at_ : P2 → P3) (a p b : P2) (w2 : Surd) : Res Surf := do
  let half := Surd.ofRat (1 / 2)
  let (edge, mid, chord) := (at_ p, (at_ a + at_ b).smul half, (at_ b - at_ a).smul half)
  if w2 == 1 then return .trough ((edge + mid).smul half) chord ((mid - edge).smul half)
  if (1 - w2).sign < 0 then refuse .unsupported "a hyperbola drawn along a line is not done"
  let o := edge + (mid - edge).smul (1 - w2).inv
  let (u, w) ← squared (chord.smul (← rootOf "a conic's half axis" (1 - w2)).inv) ((edge - o).smul (← rootOf "a pole's weight" w2))
  return .tube o u w

/-- `cubicWall p0 p1 p2 p3 a inner` is the wall through the cubic with control points `p0`, `p1`, `p2` and `p3`,
extruded along `a`, together with whether the point `inner` is on the side the wall is defined from. Where the cubic
crosses itself, one part of it has the other side inside, and no single wall covers both. -/
def cubicWall (p0 p1 p2 p3 a inner : P3) : Res (Surf × Bool) := do
  let across := fun (d : P3) => d - a.smul (d.dot a / a.dot a)
  let u := across ((p1 - p0).smul 3)
  let v := across ((p0 - p1.smul 2 + p2).smul 3)
  let w := across (p3 - p2.smul 3 + p1.smul 3 - p0)
  let n := v.cross w
  if n == vec 0 0 0 then refuse .invalid "a cubic that goes evenly some way, or is none"
  -- Measured from `s`, the coefficient of `t` points the same way as that of `t³`.
  let s := -((u.cross w).dot n / (2 * n.dot n))
  let way := u + v.smul (2 * s) + w.smul (3 * s * s)
  let b := way.dot w / w.dot w
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then refuse .invalid "a cubic on past where its curve crosses itself"
  let wall := Surf.wall (p0 + u.smul s + v.smul (s * s) + w.smul (s * s * s)) (v + w.smul (3 * s)) w b
  match wall.side inner with
  | 0 => refuse .invalid "a place on a wall that is to be to a side of it"
  | x => return (wall, x > 0)

/-- `turnedCubic p0 p1 p2 p3 c a inner` is the cubic with control points `(ρ, h)` revolved about the axis through `c`
along `a`, with `ρ` the distance from the axis and `h` the distance along it in multiples of `a`, together with whether
the point `inner` is on the side the surface is defined from. As for `cubicWall`, where the cubic crosses itself one
part of it has the other side inside. -/
def turnedCubic (p0 p1 p2 p3 : Surd × Surd) (c a inner : P3) : Res (Surf × Bool) := do
  let add := fun (x y : Surd × Surd) => (x.1 + y.1, x.2 + y.2)
  let times := fun (k : Surd) (x : Surd × Surd) => (k * x.1, k * x.2)
  let cross := fun (x y : Surd × Surd) => x.1 * y.2 - x.2 * y.1
  let u := times 3 (add p1 (times (-1) p0))
  let v := times 3 (add (add p0 (times (-2) p1)) p2)
  let w := add (add p3 (times (-3) p2)) (add (times 3 p1) (times (-1) p0))
  let n := cross v w
  if n.isZero then refuse .invalid "a cubic that goes evenly some way, or is none"
  -- Measured from `s`, the coefficient of `t` points the same way as that of `t³`.
  let s := -(cross u w / (2 * n))
  let way := add (add u (times (2 * s) v)) (times (3 * s * s) w)
  let b := (way.1 * w.1 + way.2 * w.2) / (w.1 * w.1 + w.2 * w.2)
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then refuse .invalid "a cubic on past where its curve crosses itself"
  let o := add (add p0 (times s u)) (add (times (s * s) v) (times (s * s * s) w))
  let surf := Surf.lathe c a o (add v (times (3 * s) w)) w b
  match surf.side inner with
  | 0 => refuse .invalid "a place on a turned cubic that is to be to a side of it"
  | x => return (surf, x > 0)

/-- `odd fuel l` is the set of points inside an odd number of the solids `l`. -/
def odd : Nat → List Solid → Solid
  | 0, l => unions l
  | fuel + 1, l =>
    if l.length ≤ 1 then unions l else
      let a := odd fuel (l.take (l.length / 2)); let b := odd fuel (l.drop (l.length / 2))
      (a \ b) ∪ (b \ a)

/-- `within start legs flat round` is the solid over the region inside a closed outline, whose last leg runs back to
the start. The functions `flat` and `round` give what a convex planar part and an arc's cap each become.

Where every cap is clear of all the other edges, the edges bound a polygon, and each cap lies inside it or outside
it, to be cut or added. The polygon's orientation decides which. The polygon can touch itself where the outline does
not, as where a corner lies on the chord of an arc, and need not come apart into convex parts then. So it is taken only
where its parts that enclose some area make it up (`cutWhole`). Otherwise nothing is determined about how they lie, and
nothing needs to be. A point is inside the outline if it is inside an odd number of the caps and of the triangles from
one vertex to each edge. The points on a side that two triangles share, which have no volume, are left out. -/
def within (start : P2) (legs : List Leg) (flat : List P2 → Solid) (round : Cap → Solid) : Solid :=
  let starts := start :: legs.map Leg.stop
  let corners := starts.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) ([] : List P2)
  let corners := if corners.getLast? == some start && corners.length > 1 then corners.dropLast else corners
  -- Each edge of the polygon comes with its cap, and with the arc's turning direction if it is an arc's chord.
  let all := (starts.zip (legs ++ (if starts.getLast? == some start then [] else [Leg.to start]))).filterMap fun (a, l) => match l with
    | .to b => if a == b then none else some ((a, b), (none : Option (Bool × Cap)))
    | .arc c turn b =>
      let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨⟨1, 0, 1, -2 * c.1, -2 * c.2, c.1 * c.1 + c.2 * c.2 - r2⟩, s, t, .inl (c, r2)⟩))
    | .bend p w2 b =>
      let turn := Solid.left a b p < 0
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨Conic.blend s p t w2, s, t, .inr (p, w2)⟩))
  let caps := all.zipIdx.filterMap fun ((_, x), i) => x.map (i, ·)
  let twice := (Solid.sides corners).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
  let parts := (convexParts corners.length (ccw corners)).filter fun p => (twiceArea p).sign > 0
  -- Where the corners enclose no area, as for a whole circle, they do not tell which way the outline turns, and the
  -- points inside are those inside an odd number of caps.
  let apart := caps.all fun (i, _, cap) => all.zipIdx.all fun ((side, _), j) => i == j || cap.clear side
  if !twice.isZero && apart && cutWhole (ccw corners) parts then
    let (added, cut) := caps.partition fun (_, turn, _) => turn == (twice.sign ≥ 0)
    cuts (unions (parts.map flat ++ added.map fun (_, _, cap) => round cap))
      (cut.map fun (_, _, cap) => round cap)
  else
    let fan := match corners with
      | hub :: rest => (rest.zip (rest.drop 1)).filterMap fun (a, b) => if Solid.left hub a b = 0 then none else some (ccw [hub, a, b])
      | [] => []
    let l := fan.map flat ++ caps.map fun (_, _, cap) => round cap
    odd l.length l

/-- `arcBox c r2 a b` is the bounding box, flat at `z = 0`, of the part of a disc left of its chord `a b`. -/
def arcBox (c : P2) (r2 : Surd) (a b : P2) : Box :=
  let r := (Iv.sqrtOfSquare (.ofSurd r2)).hi
  let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0)
  let o := at_ c
  -- We take each of the four extreme points along the axes where it is, or may be, left of the chord.
  let far := [(1, 0), (0, 1), (-1, 0), (0, -1)].filterMap fun ((x, y) : Rat × Rat) =>
    let d := (b.1 - a.1, b.2 - a.2)
    let way := Surd.ofRat x * d.2 * (-1) + Surd.ofRat y * d.1
    let off := (c.2 - a.2) * d.1 - (c.1 - a.1) * d.2
    -- The point is left of the chord where `off + r way ≥ 0`.
    let neg := off.sign < 0 && (way.sign ≤ 0 || (way * way * r2 - off * off).sign < 0) ||
      off.sign = 0 && way.sign < 0 || off.sign > 0 && way.sign < 0 && (way * way * r2 - off * off).sign > 0
    if neg then none else
      some (⟨(o.lo.1 + x * r, o.lo.2.1 + y * r, 0), (o.hi.1 + x * r, o.hi.2.1 + y * r, 0)⟩ : Box)
  far.foldl Box.join ((at_ a).join (at_ b))

/-- `c.box` is the bounding box of the cap `c`. A cap tangent to the lines from a control point lies between them
and its chord. -/
def Cap.box (c : Cap) : Box := match c.by_ with
  | .inl (o, r2) => arcBox o r2 c.a c.b
  | .inr (p, _) => let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0); ((at_ c.a).join (at_ c.b)).join (at_ p)

/-! ### Simple outlines with arcs -/

/-- `line a b` is the linear function `(α, β, γ)`, read as `α x + β y + γ`, that is zero on the line through `a` and
`b` and positive to its left. -/
protected def line (a b : P2) : Surd × Surd × Surd := (a.2 - b.2, b.1 - a.1, a.1 * b.2 - a.2 * b.1)

/-- `Leg.carrier a l` is the line, circle or conic that the leg `l` from `a` lies on, as a conic that is zero there.
A line is a conic with no terms of the second degree. -/
def Leg.carrier (a : P2) : Leg → Conic
  | .to b => let (α, β, γ) := Solid.line a b; ⟨0, 0, 0, α, β, γ⟩
  | .arc c _ _ => ⟨1, 0, 1, -2 * c.1, -2 * c.2, 2 * c.1 * a.1 + 2 * c.2 * a.2 - a.1 * a.1 - a.2 * a.2⟩
  | .bend p w2 b => Conic.blend a p b w2

/-- `Leg.along a l` is the line, circle or conic of the leg `l` from `a` as the point `(X t / D t, Y t / D t)`, with
`X`, `Y` and `D` the polynomials it gives, and `D` above zero from `t = 0` on. A line is gone along from `a` at
`t = 0` to its other end at `t = 1`, a circle from `a` round the way the arc turns, at the tangent of half the angle,
and a conic from `a` to its other end at `t = ∞`. The one point that no `t` gives, if there is one, comes last: the
point across the circle from `a`, or the conic's other end. -/
def Leg.along (a : P2) : Leg → (Poly × Poly × Poly) × Option P2
  | .to b => ((Poly.trim [a.1, b.1 - a.1], Poly.trim [a.2, b.2 - a.2], Poly.const 1), none)
  | .arc c ccw _ =>
    let u : P2 := (a.1 - c.1, a.2 - c.2)
    let v : P2 := if ccw then (-u.2, u.1) else (u.2, -u.1)
    ((Poly.trim [c.1 + u.1, 2 * v.1, c.1 - u.1], Poly.trim [c.2 + u.2, 2 * v.2, c.2 - u.2], Poly.trim [1, 0, 1]),
      some (c.1 - u.1, c.2 - u.2))
  | .bend p w2 b =>
    ((Poly.trim [w2 * a.1, 2 * w2 * p.1, b.1], Poly.trim [w2 * a.2, 2 * w2 * p.2, b.2], Poly.trim [w2, 2 * w2, 1]),
      some b)

/-- `Leg.bounds a l` lists linear functions, each as `line` gives one, that are at least zero exactly at the points of
the leg `l` from `a` among those of its line, circle or conic. A segment lies between its ends, an arc to one side of
its chord, all of a circle where it ends where it starts, and a conic arc in the triangle of its ends and its pole. -/
def Leg.bounds (a : P2) : Leg → List (Surd × Surd × Surd)
  | .to b => [(b.1 - a.1, b.2 - a.2, -(a.1 * (b.1 - a.1) + a.2 * (b.2 - a.2))),
      (a.1 - b.1, a.2 - b.2, -(b.1 * (a.1 - b.1) + b.2 * (a.2 - b.2)))]
  | .arc _ ccw b => if a == b then [] else [Solid.line (if ccw then b else a) (if ccw then a else b)]
  | .bend p _ b =>
    let k : Surd := Surd.ofRat (Solid.left a p b)
    [Solid.line a p, Solid.line p b, Solid.line b a].map fun (α, β, γ) => (k * α, k * β, k * γ)

/-- `Leg.inside a l` is a point of the leg `l` from `a` that is neither of its ends. -/
def Leg.inside (a : P2) : Leg → P2
  | .to b => ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  | .arc c ccw b =>
    let u : P2 := (a.1 - c.1, a.2 - c.2)
    let v : P2 := if ccw then (-u.2, u.1) else (u.2, -u.1)
    let (x, y) := (b.1 - c.1, b.2 - c.2)
    -- Where the arc turns less than half a turn, we take the point at half the tangent of half its angle, and
    -- otherwise the point a quarter turn on.
    let s := x * v.1 + y * v.2
    if s.sign > 0 then
      let t := s / (2 * (u.1 * u.1 + u.2 * u.2 + x * u.1 + y * u.2))
      let k := (1 + t * t).inv
      (c.1 + ((1 - t * t) * u.1 + 2 * t * v.1) * k, c.2 + ((1 - t * t) * u.2 + 2 * t * v.2) * k)
    else (c.1 + v.1, c.2 + v.2)
  | .bend p w2 b => let k := (3 * w2 + 1).inv; ((w2 * a.1 + 2 * w2 * p.1 + b.1) * k, (w2 * a.2 + 2 * w2 * p.2 + b.2) * k)

/-- `Leg.box a l` is a box that holds the leg `l` from `a`. -/
def Leg.box (a : P2) : Leg → Box
  | .to b => (Box.point (vec a.1 a.2 0)).join (Box.point (vec b.1 b.2 0))
  | .arc c ccw b =>
    let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
    if ccw then arcBox c r2 b a else arcBox c r2 a b
  | .bend p _ b => ((Box.point (vec a.1 a.2 0)).join (Box.point (vec p.1 p.2 0))).join (Box.point (vec b.1 b.2 0))

/-- `Leg.holds a l x` is whether the point `x` of the line, circle or conic of the leg `l` from `a` is on the leg. -/
def Leg.holds (a : P2) (l : Leg) (x : P2) : Bool :=
  (Leg.bounds a l).all fun (α, β, γ) => (α * x.1 + β * x.2 + γ).sign ≥ 0

/-- `Leg.exactly z` is the root `z` as a number, where its polynomial is of the first degree, or where it is rational and
the simplest fraction in a narrow interval about it. Otherwise it is `none`. -/
def Leg.exactly (z : Alg) : Option Surd :=
  if z.lo = z.hi then some (Surd.ofRat z.lo) else
  match z.p.c with
  | [a, b] => some (-a / b)
  | _ =>
    let y := z.tight
    let r : Rat :=
      if y.lo ≤ 0 && 0 ≤ y.hi then 0 else if 0 < y.lo then simplest 64 y.lo y.hi else -simplest 64 (-y.hi) (-y.lo)
    if y.lo ≤ r && r ≤ y.hi && (z.p.eval (Surd.ofRat r)).isZero then some (Surd.ofRat r) else none

/-- `Leg.meets (a, l) (b, m) shared` lists the points where the leg `l` from `a` and the leg `m` from `b` meet,
other than the points `shared`, which both end at. It is empty exactly where they meet nowhere else. A point where they
meet that `Leg.exactly` does not give is replaced by the ends of both legs. It is `none` where the roots that decide it
are not found. -/
def Leg.meets (x y : P2 × Leg) (shared : List P2) : Option (List P2) := do
  let rank := fun (l : Leg) => match l with | .to _ => 0 | .arc .. => 1 | .bend .. => 2
  -- We go along the leg of lower degree, and meet it with the curve of the other.
  let ((a, l), (b, m)) := if rank x.2 ≤ rank y.2 then (x, y) else (y, x)
  let ends := [a, l.stop, b, m.stop].eraseDups
  if ((Leg.box a l).meet (Leg.box b m)).isNone then return []
  if let (.to p, .to q) := (l, m) then return (segmentsMeet a p b q).filter (!shared.contains ·)
  let both := fun (z : P2) => Leg.holds a l z && Leg.holds b m z && !shared.contains z
  let q := Leg.carrier b m
  let ((X, Y, D), far) := Leg.along a l
  let f := Poly.scale q.xx (X * X) + Poly.scale q.xy (X * Y) + Poly.scale q.yy (Y * Y) +
    (Poly.scale q.x X + Poly.scale q.y Y) * D + Poly.scale q.o (D * D)
  if f.isZero then
    -- Both lie on one curve. They meet along a stretch where a point inside either is on the other, or an end of
    -- either is inside the other.
    let along := [Leg.inside a l, Leg.inside b m].filter fun z => Leg.holds a l z && Leg.holds b m z
    return (along ++ [a, l.stop, b, m.stop].filter both).eraseDups
  let roots ← f.roots
  let on := fun (z : Alg) ((α, β, γ) : Surd × Surd × Surd) =>
    z.sign (Poly.scale α X + Poly.scale β Y + Poly.scale γ D) * z.sign D ≥ 0
  let hits := roots.filter fun z => z.sign D ≠ 0 &&
    (Leg.bounds a l ++ Leg.bounds b m).all (on z) &&
    !shared.any fun s => z.sign (X - Poly.scale s.1 D) = 0 && z.sign (Y - Poly.scale s.2 D) = 0
  let found := hits.map fun z => match Leg.exactly z with
    | some t => let k := (D.eval t).inv; [(X.eval t * k, Y.eval t * k)]
    | none => ends
  let far := (far.filter fun z => (q.at_ z.1 z.2).isZero && both z).toList
  return (found.flatten ++ far).eraseDups

/-- `Leg.pieces start legs` is the outline from `start` along `legs` as the kernel reads it: each leg with the point
it starts from, a straight leg of no length left out, and a straight leg back to `start` added where the last leg
stops elsewhere. -/
def Leg.pieces (start : P2) (legs : List Leg) : List (P2 × Leg) :=
  let starts := start :: legs.map Leg.stop
  (starts.zip (legs ++ (if starts.getLast? == some start then [] else [Leg.to start]))).filter fun
    | (a, .to b) => a != b
    | _ => true

/-- `Leg.toldAs a l` writes the leg `l` from `a` as a refusal names it. -/
def Leg.toldAs (a : P2) : Leg → String
  | .to b => s!"side from {toldPoint a} to {toldPoint b}"
  | .arc _ _ b => s!"arc from {toldPoint a} to {toldPoint b}"
  | .bend _ _ b => s!"conic arc from {toldPoint a} to {toldPoint b}"

/-- `Leg.unfit a l` is the reason the leg `l` from `a` is not a curve of its kind, if it is not: an arc of no radius
or one that ends off its circle, and a conic arc whose weight is not above zero or whose pole is on the line through
its ends. -/
def Leg.unfit (a : P2) : Leg → Option String
  | .to _ => none
  | .arc c _ b =>
    let r2 := fun (p : P2) => (p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)
    if (r2 a).isZero then some "an arc of no radius"
    else if !(r2 a - r2 b).isZero then some "an arc that ends off its circle" else none
  | .bend p w2 b =>
    if w2.sign ≤ 0 then some "a conic arc whose weight is not above zero"
    else if Solid.left a p b = 0 then some "a conic arc whose pole is on the line through its ends" else none

/-- `Leg.notSimple start legs at_` is the refusal of the outline from `start` along `legs`, as `Leg.pieces` reads it,
where it is not simple: it has no leg; a leg is not a curve of its kind (`Leg.unfit`); a leg ends where it starts, as
a whole circle does, and is not the only leg; or two of its legs meet other than where one ends and the next starts.
The last two refuse an outline that touches itself at a corner. It is about the points where they meet, placed in
space by `at_`, or else about the ends of the leg or legs. -/
def Leg.notSimple (start : P2) (legs : List Leg) (at_ : P2 → P3) : Option Refusal :=
  let s := (Leg.pieces start legs).zipIdx
  if s.isEmpty then some { kind := .invalid, why := "an outline with no legs", operands := [.point (at_ start)] } else
  (s.findSome? fun ((a, l), _) => (Leg.unfit a l).map fun why =>
    { kind := .invalid, why := why, operands := [a, l.stop].map fun p => .point (at_ p) }) <|>
  -- Two legs that follow each other may meet only at the corner between them, which a leg that ends where it starts
  -- shares with both of its neighbours.
  (if s.length < 2 then none else s.findSome? fun ((a, l), _) => if l.stop != a then none else
    some
        { kind := .invalid,
          why := s!"an outline that crosses or touches itself: its {Leg.toldAs a l} ends where it starts, among other legs",
          operands := [.point (at_ a)] }) <|>
  s.findSome? fun ((a, l), i) => (s.drop (i + 1)).findSome? fun ((b, m), j) =>
    -- Two legs that follow each other share the corner between them.
    let shared := (if j = i + 1 then [l.stop] else []) ++ (if i = 0 && j + 1 = s.length then [a] else [])
    match Leg.meets (a, l) (b, m) shared with
    | none => some
        { kind := .unsupported, why := s!"whether an outline's {Leg.toldAs a l} and {Leg.toldAs b m} meet is not told",
          operands := [a, l.stop, b, m.stop].map fun p => .point (at_ p) }
    | some [] => none
    | some ps => some
        { kind := .invalid,
          why := s!"an outline that crosses or touches itself: its {Leg.toldAs a l} and {Leg.toldAs b m} {meetAt ps}",
          operands := ps.map fun p => .point (at_ p) }

/-- `Leg.past a l` is whether the leg `l` from `a`, both of whose ends are at `ρ ≥ 0`, reaches `ρ < 0`. An arc does
where the point of its circle nearest `ρ = -∞` is on it and past the axis. A conic arc is `(w2 a + 2 w2 t p + t² b) / D`
with `D > 0` for `t ≥ 0`, and the first coordinate of that numerator is below zero somewhere exactly where it has its
least value at some `t > 0` and that value is below zero. -/
def Leg.past (a : P2) : Leg → Res Bool
  | .to _ => return false
  | .arc c ccw b => do
    let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
    if !(c.1.sign < 0 || (c.1 * c.1 - r2).sign < 0) then return false
    let r ← rootOf "an arc's radius" r2
    return Leg.holds a (.arc c ccw b) (c.1 - r, c.2)
  | .bend p w2 b => return p.1.sign < 0 && (a.1 * b.1 - w2 * p.1 * p.1).sign < 0

/-- `extrudePath start legs lo hi` is the outline from `start` along `legs`, extruded from `z = lo` up to `z = hi`, and
refused unless `lo` is below `hi`. The outline is read as `Leg.pieces` reads it: a straight leg of no length is left
out, and a straight leg back to `start` is added where the last leg stops elsewhere. It must be simple: an outline with
no legs, with an arc that ends off its circle, with a leg that ends where it starts among other legs, or one whose legs
meet other than where one ends and the next starts, is refused (`Leg.notSimple`). -/
def extrudePath (start : P2) (legs : List Leg) (lo hi : Surd) : Solid :=
  if (hi - lo).isZero then refused
      { kind := .invalid,
        why := s!"an outline drawn up by no height: it runs from {lo} to {hi}",
        operands := [.number lo, .number hi], operation := some "extrudePath" } else
  if hi.lt lo then refused ((downward "an outline drawn up" lo hi).during "extrudePath") else
  match Leg.notSimple start legs fun p => vec p.1 p.2 lo with
  | some why => refused (why.during "extrudePath")
  | none =>
  let ends : List (Surf × Bool) := [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
  let side := fun ((a, b) : P2 × P2) =>
    let n := vec (b.2 - a.2) (a.1 - b.1) 0
    (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
  within start legs
    (fun part => prim ((Solid.sides part).map side ++ ends)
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
      | .error why => refused (why.during "extrudePath")

/-- `revolvePath start legs` is the outline of points `(ρ, z)`, `ρ ≥ 0`, revolved a full turn about the z axis. It is
read as `extrudePath` reads it, and refused unless it is simple. An outline with a point at `ρ < 0`, or with an arc or
a conic arc that reaches past the axis (`Leg.past`), is refused; its legs may lie on the axis. The face of a conic arc
that runs from the axis back to it is not measured (`Face.measure`). -/
def revolvePath (start : P2) (legs : List Leg) : Res Solid := Res.during "revolvePath" do
  let at_ := fun (p : P2) => vec p.1 0 p.2
  if let some why := Leg.notSimple start legs at_ then throwThe Refusal why
  for (a, l) in Leg.pieces start legs do
    if a.1.sign < 0 || (← Leg.past a l) then
      throwThe Refusal
          { kind := .invalid,
            why := s!"an outline that reaches past the axis, to ρ below 0, on its {Leg.toldAs a l}: ρ is the distance from the axis",
            operands := [a, l.stop].map (.point ∘ at_) }
  let s := within start legs
    (fun part => prim ((Solid.sides part).filterMap fun (a, b) => turnedSide a b)
      (joinBoxes (part.map fun p => (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))
    fun c =>
      let b' := c.box
      let out := b'.hi.1
      let surf : Res Surf := match c.by_ with
        | .inl (o, r2) => if o.1.isZero then .ok (Surf.sphere (vec 0 0 o.2) r2) else
          (rootOf "an arc's radius" r2).map fun r => Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r
        | .inr _ => .ok (.turned (vec 0 0 0) (vec 0 0 1) c.conic)
      -- The inside of a conic of weight above 1, a hyperbola, is on two sheets, and the cap is on one of them. The line
      -- through the pole along the chord runs between the two, and meets neither.
      let sheet := match c.by_ with
        | .inr (p, w2) =>
          if (w2 - 1).sign > 0 then (turnedSide (p.1 + c.b.1 - c.a.1, p.2 + c.b.2 - c.a.2) p).toList else []
        | .inl _ => []
      match surf with
      | .ok s => prim ((s, false) :: (if c.a == c.b then [] else (turnedSide c.a c.b).toList) ++ sheet)
          (some ⟨(-out, -out, b'.lo.2.1), (out, out, b'.hi.2.1)⟩)
      | .error why => refused why
  match s.no with
  | some why => throwThe Refusal why
  | none => return s

/-- `Leg.before c a ccw x y` holds when, going around `c` from `a` in the direction `ccw`, `x` comes before `y`. We
compare first the half turn each lies in, then the orientation of one relative to the other. -/
def Leg.before (c a : P2) (ccw : Bool) (x y : P2) : Bool :=
  let v := fun (p : P2) => ((p.1 - c.1, p.2 - c.2) : P2)
  let turn := fun (p q : P2) => (if ccw then 1 else -1) * ((v p).1 * (v q).2 - (v p).2 * (v q).1).sign
  let half := fun (p : P2) => let k := turn a p
    if k > 0 || k == 0 && ((v a).1 * (v p).1 + (v a).2 * (v p).2).sign > 0 then 0 else 1
  half x < half y || half x == half y && turn x y > 0

/-- `Leg.clipped start legs` is the part of a closed outline of lines and arcs where `ρ ≥ 0`. Each leg is cut where it
crosses the axis, the part beyond the axis is dropped, and a segment of the axis joins the point where the outline
reaches it to the point where it leaves it again. -/
def Leg.clipped (start : P2) (legs : List Leg) : Res (P2 × List Leg) := do
  let froms := start :: legs.map Leg.stop
  -- Each leg is split into pieces that each lie on one side of the axis.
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
    | .bend .. => refuse .unsupported "an outline with a conic, cut at the axis"
  -- An arc from the axis back to the axis lies on the positive side when it runs upward counterclockwise, passing
  -- through its rightmost point.
  let kept := pieces.flatten.filter fun (p, l) => match l with
    | .arc _ ccw q => if !p.1.isZero then p.1.sign > 0 else if !q.1.isZero then q.1.sign > 0 else ccw == Surd.lt p.2 q.2
    | l => (p.1 + l.stop.1).sign ≥ 0
  let (s, _) :: _ := kept | refuse .invalid "an outline wholly past the axis"
  let (last, out) := kept.foldl (init := (s, ([] : List Leg))) fun (cur, out) (p, l) =>
    (l.stop, out ++ (if p == cur then [] else [Leg.to p]) ++ [l])
  return (s, if last == s then out else out ++ [.to s])

/-- `rounding l` is the outline of straight edges `l` with each vertex filleted with the radius given with it, as
its start point and its legs. A radius of 0 leaves the vertex sharp. -/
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
    -- The distance from the vertex to where the fillet starts is r / tan of half the angle between the edges.
    let cos := u.1 * v.1 + u.2 * v.2
    let sin := u.1 * v.2 - u.2 * v.1
    let off := r * (1 + cos) / sin.abs
    let s := (p.1 + u.1 * off, p.2 + u.2 * off)
    let t := (p.1 + v.1 * off, p.2 + v.2 * off)
    -- The fillet's centre is `r` from one edge, perpendicular to it, towards the other edge.
    let turn := sin.sign < 0        -- This is a left turn, coming along `-u` and going along `v`.
    let n := if turn then (u.2, -u.1) else (-u.2, u.1)
    return ([.to s, .arc (s.1 + n.1 * r, s.2 + n.2 * r) turn t] : List Leg)
  let legs := parts.flatten
  match legs with
  | Leg.to s :: rest => return (s, rest ++ [Leg.to s])
  | _ => refuse .invalid "an outline of nothing"

/-- `solidly l` holds when some four of the points in `l` are not coplanar. -/
def solidly : List P3 → Bool
  | [] => false
  | p :: l => match l.find? (· != p) with
    | none => false
    | some q => match l.find? fun r => !((q - p).cross (r - p) == vec 0 0 0) with
      | none => false
      | some r => l.any fun s => !((q - p).dot ((r - p).cross (s - p))).isZero

/-- `hull points` is the convex hull of `points`. Points that span no solid, that is fewer than four points or
points all in one plane, so that no four of them are out of one plane (`solidly`), are refused as `invalid`, about
the points as given. -/
def hull (points : List P3) : Solid :=
  if !solidly points then
    refused
        { kind := .invalid,
          why := "a hull of points that span no solid: fewer than four, or all in one plane; add a point off that plane",
          operands := points.map .point, operation := some "hull" } else
  -- We remove duplicates by syntactic comparison. A pair of copies of one point spans no plane, however each is written.
  let points := points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) ([] : List P3)
  let planes := (Brep.pairs points).flatMap fun (p, q) => points.filterMap fun r =>
    let n := (q - p).cross (r - p)
    if n.isZero then none else
      let d := n.dot p
      let s := points.map fun x => (n.dot x - d).sign
      if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none
  let planes := planes.foldl (fun acc s => if acc.any fun t => t.same s = some false then acc else s :: acc) []
  prim (planes.map (·, false)) (joinBoxes (points.map Box.point))

/-- `corners a b` is the list of vertices of the block between `a` and `b`. -/
protected def corners (a b : P3) : List P3 :=
  [a.x, b.x].flatMap fun x => [a.y, b.y].flatMap fun y => [a.z, b.z].map fun z => vec x y z

/-- `slidHull points d` is the volume swept by a convex solid with vertices `points` as it translates by `d`: the hull
of the points and of the points moved by `d`. It is refused as `hull` refuses these points together, about the points
and the points moved: where they span no solid, that is where the points span no plane, or span a plane that `d` is
parallel to. -/
def slidHull (points : List P3) (d : P3) : Solid := hull (points ++ points.map (· + d))

/-! ### Placing -/

/-- `upright s` is the solid `s`, drawn in the plane `y = 0` with its second coordinate pointing up. The point
`(x, y, z)` maps to `(x, -z, y)`. -/
def upright (s : Solid) : Res Solid :=
  (s.placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)).calledAs "upright" "placed"
/-- `s.turned cos sin` is the solid `s` rotated about the z axis by the angle with cosine `cos` and sine `sin`. -/
def turned (s : Solid) (cos sin : Surd) : Res Solid :=
  (s.placed (vec 0 0 0) (vec cos sin 0) (vec (-sin) cos 0) (vec 0 0 1)).calledAs "turned" "placed"

/-- `s.turnedBy a` is the solid `s` rotated about the z axis by the angle `a`, no more exact than `a`. -/
def turnedBy (s : Solid) (a : Angle) : Res Solid := do
  return (← (s.turned a.cos a.sin).calledAs "turnedBy" "turned").withMark a.mark

/-! ### Offset faces -/

/-- `s.spheroid?` gives a spheroid as its centre and three semi-axes, the last along its axis and the first two of
equal length, together with whether the last is longer. -/
def Surf.spheroid? : Surf → Res (Option (P3 × P3 × P3 × P3 × Bool))
  | .quad c a p q s => do
    let m := p - q * q / (4 * s)
    if s.sign ≥ 0 || m.sign ≤ 0 then return none
    let o := c + a.smul (-(q / (2 * s)))
    let .circle _ _ u v _ ← Curve.mkCircle o a m | refuse .unsupported "a spheroid whose widest circle is none"
    let w := a.smul (← rootOf "a spheroid's length" (-(m / s)))
    return some (o, u, v, w, decide ((w.dot w - u.dot u).sign > 0))
  | _ => return none

/-- `Surf.huskOut c u v w long s t` is a spheroid's parallel surface, offset by `t` from the one at `s`. -/
def Surf.huskOut (c u v w : P3) (long : Bool) (s t : Surd) : Res Surf := do
  let (short, far) := if long then (u, w) else (w, u)
  if v.isZero && (s + t / (← rootOf "an ellipse's half axis" (u.dot u))).isZero then return .tube c u w
  let len ← rootOf "a spheroid's half axis" (far.dot far)
  let s := s + t / len
  if s.isZero then return .quad c w (u.dot u) 0 (-(u.dot u))
  if (s + short.dot short / far.dot far).sign < 0 then refuse .invalid "a surface over an ellipse moved in past where its normals meet" [.number t]
  return .husk c u v w long s

/-- `Surf.huskBox c u w long s` is a bounding box of a spheroid's parallel surface. -/
def Surf.huskBox (c u w : P3) (long : Bool) (s : Surd) : Box :=
  (Box.point c).grow (Iv.sqrtOfSquare (.ofSurd ((if long then w.dot w else u.dot u) * ((1 + s) * (1 + s))))).hi

/-- `s.out t` is the surface `s` offset outward along its normals by `t`, or inward where `t` is negative. It is
`none` where nothing is left of the region it bounds. -/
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
    -- Its apex moves back by t / sin.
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
    let some (c, u, v, w, long) ← Surf.spheroid? s | refuse .unsupported s!"a {s.kind}'s surface moved out is none of these"
    if (u.dot u - w.dot w).isZero then
      let r := (← rootOf "a ball's radius" (u.dot u)) + t
      return if r.sign ≤ 0 then none else some (.sphere c (r * r))
    return some (← Surf.huskOut c u v w long 0 t)

/-- `b.extent` is a box containing everything the boundary `b` bounds, where one can be determined. It contains the
edges, and those faces that may extend past their edges. A planar face, or one on a cylinder or a cone, is swept by
straight lines from edge to edge, or to the cone's apex. A face on a slope round an ellipse is too where it ends above
and below; one that runs up to the ridge where the slope's lines meet can reach past its edges, and is not measured. A
round along an ellipse lies no further from the ellipse than the width of the ball that rolls along it, so it gets the
box of the ellipse grown by that width. This holds where every face ends at its edges: the boundary of a part without
end can have faces that go on past them, and a box that misses most of the part, so `Solid.boxed` asks its sides to
show an end first. -/
def _root_.LeanKernel.Brep.extent (b : Brep) : Option Box := do
  let edges ← b.edges.mapM fun e => match e.ends, e.curve with
    | some _, .line .. => some ((e.corners.map Box.point).foldl Box.join (Box.point (e.corners.headD (vec 0 0 0))))
    | some (a, b), g@(.bow ..) => some ([g.point a, (g.shoulder a b).1, g.point b].map Box.point |>.foldl Box.join (Box.point (g.point a)))
    | some (.t a, .t b), g@(.cube ..) => some ((g.poles a b).map Box.point |>.foldl Box.join (Box.point (g.point (.t a))))
    | _, g => g.box?
  let used := b.edges.flatMap fun e => e.uses.map (·.surf)
  let faces ← (b.surfs.zipIdx.filter fun (_, i) => used.contains i || b.whole.any (·.1 = i)).mapM fun (s, i) => match s with
    | .plane .. | .cyl .. | .tube .. | .trough .. | .wall .. | .eave .. => some []
    | .bead c u w a _ => some [(Curve.roundBox c u w).grow (Iv.sqrtOfSquare (.ofSurd (a.dot a))).hi]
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
      -- Its cubic runs from the first to the last of its rims and the points where it reaches the axis, and that piece lies
      -- in the convex hull of its four control points there. Revolved, it lies within the segment of the axis between their
      -- heights, enlarged by the farthest of them from the axis.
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

/-- `planarSides sides` is the sides among `sides` that lie on planes, in their order. -/
def planarSides (sides : List (Surf × Bool)) : List (Surf × Bool) :=
  sides.filter fun (s, _) => match s with | .plane .. => true | _ => false

/-- How many steps `boxed` takes at most to show that a box holds a part. Two or three cylinders that cross take 100 or fewer, so this leaves
room for parts of more sides, and it ends the search for a part that its box does not hold. -/
def boxWork : Nat := 4000

/-- `surely sides b` is a box for the part of the sides `sides` from its boundary `b`: that of the boundary where it is exact or shown to
hold the part (`inBox`), or else that made a sixteenth larger, if it is shown to hold the part (`heldBy`), or none. -/
def surely (sides : List (Surf × Bool)) (b : Brep) : Option Box := do
  let box ← b.extent
  if b.exactness == .exact || inBox sides box then some box else
    if heldBy boxWork (prim sides none) box then some box.widened else none

/-- `boxed sides` is a part bounded by the surfaces `sides`. An improper surface is refused, even where
the planes alone would give a box. Where the sides are shown to give it an end
(`Solid.boundedBy`), it gets a bounding box computed from its own boundary, or, where that boundary is not
built alone, the box of its planes where they bound it by themselves. Otherwise it gets none: the box of the boundary
of a part without end can miss most of it, as the outside of a ball has the ball's box. Such a part is an ordinary part
with no box, which `Brep.make` measures where the rest of its recipe gives it an end and refuses otherwise.
The result is no more exact than the boundaries built for the box, of the planar sides (`planarSides`) and of all
the sides (`Solid.withMark`). The box of an approximate boundary can miss some of the part, so
the part gets a box from it only where that is shown to hold the part (`surely`). -/
def boxed (sides : List (Surf × Bool)) : Res Solid := Res.during "boxed" do
  if let some why := (prim sides none).no then throwThe Refusal why
  if !boundedBy sides then return prim sides none
  -- Its planar sides alone may bound it. That gives a box to search for the other surfaces' intersections in.
  let flat := planarSides sides
  let planes := (Brep.makeUnbounded (prim flat none)).toOption
  let outer := planes.bind (surely flat)
  let mark := (planes.map (·.exactness)).getD .exact
  if flat.length = sides.length && outer.isSome then return (prim sides outer).withMark mark
  -- A boundary that is not built alone may still be built in a recipe that cuts the part, where it is checked again.
  match Brep.makeUnbounded (prim sides outer) with
  | .ok b => return (prim sides ((surely sides b).or outer)).withMark (mark.min b.exactness)
  | .error _ => return (prim sides outer).withMark mark

/-- `s.outward t still` is each surface written in the recipe `s`, with the one it becomes where the faces of `s` are
offset outward by `t`, those staying for which `still` holds as they face out of the solid. One that shrinks away is
left out. -/
def outward (s : Solid) (t : Surd) (still : Surf → Bool) : List (Surf × Surf) :=
  s.oriented.filterMap fun (r, flip) =>
    if still (r.facingOut !flip) then some (r, r) else (Surf.out r (if flip then -t else t)).toOption.join.map (r, ·)

/-- `s.sidesPicked pick` is the predicate by which `sharply` and `shell` keep or move each surface of the recipe `s`,
and the mark of what it was read from. It is `pick`, asked about each surface as the recipe turns it (`Solid.faced`),
unless a plane is written there both ways round and `pick` accepts only one of them. So it is with a pocket cut flush
with a face, whose cutting tool ends in that face's plane turned into the pocket. The boundary of `s` then tells the two
apart: a surface written the way round in which no face of `s` has it goes with the face that does. It is refused where
`pick` accepts no surface but would accept one the other way round (`turnedRight`). -/
def sidesPicked (s : Solid) (pick : Surf → Bool) : Res ((Surf → Bool) × Exactness) := do
  let written := s.faced
  if !written.any (fun f => pick f != pick f.flipped && written.any (·.same f == some true)) then
    turnedRight written pick
    return (pick, .exact)
  let b ← Brep.make s
  let shown := b.faced
  turnedRight shown pick
  let asked := fun f =>
    if shown.any (·.same f == some true) && !shown.any (·.same f == some false) then pick f.flipped else pick f
  return (asked, b.exactness)

/-- `s.keeps box flip` is whether the box `box` is shown to lie wholly on the side of the surface `s` that a part with the
side `(s, flip)` has inside, or on `s`. -/
def Surf.keeps (s : Surf) (box : Box) (flip : Bool) : Bool :=
  match s with
  | .plane n d =>
    let n := if flip then -n else n
    let far := fun (c : Surd) (lo hi : Rat) => c * Surd.ofRat (if c.sign > 0 then hi else lo)
    let most := far n.x box.lo.1 box.hi.1 + far n.y box.lo.2.1 box.hi.2.1 + far n.z box.lo.2.2 box.hi.2.2
    !(if flip then -d else d).lt most
  | s => s.sideIv box.ivs == some (!flip)

/-- `s.trimmed within` is the recipe `s` without the sides of its parts that everything around the part is inside of, as
its boxes show. Such a side bounds nothing: it is where a drill that goes through a plate ends in the air, or where a pocket's cutter
ends level with the face it is cut into. The points are the same as those of `s`, as long as `s` is wanted within the box
`within` alone. An operation that moves the sides of the recipe asks for it first, since such a side, moved, could come to lie
inside the solid. -/
def trimmed (within : Option Box) : Solid → Solid
  | prim sides box => match within with
    | none => prim sides box
    | some w =>
      let l := sides.filter fun (s, flip) => !Surf.keeps s w flip
      if l.isEmpty || l.length = sides.length then prim sides box else prim l none
  | union a b => union (a.trimmed within) (b.trimmed within)
  -- What is kept of `b`, and what is cut away by it, lies in the box of `a`.
  | inter a b => inter (a.trimmed within) (b.trimmed (inBoth within a.extent))
  | diff a b => diff (a.trimmed within) (b.trimmed (inBoth within a.extent))
  | refused why => refused why
  | note n s => note n (s.trimmed within)
where
  /-- A box that holds what two boxes, where they are given, both hold. -/
  inBoth : Option Box → Option Box → Option Box
    | some a, some b => (a.meet b).or (some a)
    | a, b => a.or b

/-- `s.lessSides gone turned` is the recipe `s` without the sides of its parts that `gone` accepts. It is asked about each
surface with whether the solid is inside it there (`Use.out`); `turned` is whether `s` is itself cut away. A part of which no side
would be left keeps them all. -/
def lessSides (gone : Surf × Bool → Bool) (turned : Bool) : Solid → Solid
  | prim sides box =>
    let l := sides.filter fun (s, flip) => !gone (s, flip == turned)
    if l.isEmpty || l.length = sides.length then prim sides box else prim l none
  | union a b => union (a.lessSides gone turned) (b.lessSides gone turned)
  | inter a b => inter (a.lessSides gone turned) (b.lessSides gone turned)
  | diff a b => diff (a.lessSides gone turned) (b.lessSides gone (!turned))
  | refused why => refused why
  | note n s => note n (s.lessSides gone turned)

/-- `facesAs f g` is whether the faces `f` and `g`, each a surface and whether the solid is inside it, lie on one surface with the
solid on the same side of it. -/
def facesAs (f g : Surf × Bool) : Bool := (f.1.same g.1).any fun turned => turned == (f.2 != g.2)

/-- The faces of the boundary `b`, each as its surface and whether the solid is inside that. -/
def _root_.LeanKernel.Brep.sided (b : Brep) : List (Surf × Bool) :=
  b.faceSides.filterMap fun (i, out) => (b.surfs[i]?).map (·, out)

/-- `b.bounds c` is whether the boundaries `b` and `c` are found to be the same: the same edges on the same curves, between
faces on the same surfaces with the solid on the same side, and the same faces without edges. -/
def _root_.LeanKernel.Brep.bounds (b c : Brep) : Bool :=
  let sides := fun (b : Brep) (e : Edge) => e.uses.filterMap fun u => (b.surfs[u.surf]?).map (·, u.out)
  let whole := fun (b : Brep) => b.whole.filterMap fun (i, out) => (b.surfs[i]?).map (·, out)
  let alike := fun (l m : List (Surf × Bool)) => l.length = m.length && l.all fun s => m.any (facesAs s)
  b.edges.length = c.edges.length && alike (whole b) (whole c) &&
    (b.edges.all fun e => c.edges.any fun h => e.mark == h.mark && e.corners.length = h.corners.length &&
      e.corners.all h.corners.contains && alike (sides b e) (sides c h))

/-- `shifted t still (f, out)` is where the face on `f`, with the solid inside `f` where `out` holds, goes when it moves out of the
solid by `t`, or into it where `t` is negative. It stays where `still` holds for it. It is `none` where nothing is left of `f`. -/
def shifted (t : Surd) (still : Surf → Bool) : Surf × Bool → Option (Surf × Bool)
  | (f, out) => if still (f.facingOut out) then some (f, out) else (Surf.out f (if out then t else -t)).toOption.join.map (·, out)

/-- `b.moves c move` is whether the boundary `c` is found to be that of `b` with each face moved to where `move` says, and
extended until the faces meet. That is so where the two have the same shape: every face of `b` has moved to one of `c`, and
their edges correspond, between the same faces, bent the same way, with the same faces at each end. An end is the point
that its faces share, so at least three have to meet there, or it divides one crossing of two faces, as where a hole goes into
a pipe. Where else fewer do, as where a hole's rim touches an edge, none of them may move, and `c` has to have the same point. Where a face vanishes, or two come together that did not meet
before, the shapes differ, and this does not hold. -/
def _root_.LeanKernel.Brep.moves (b c : Brep) (move : Surf × Bool → Option (Surf × Bool)) : Bool :=
  let there := c.sided
  let place := fun (f : Surf × Bool) => there.findIdx? (facesAs f)
  let sorted := sortBy (α := Nat) (decide <| · < ·)
  let points := c.edges.flatMap Edge.corners
  -- Each edge: which way it bends, the faces beside it, and those at its ends, told by their places in `there`.
  let shape := fun (b : Brep) (to : Surf × Bool → Option Nat) (stays : Nat × Bool → Bool) =>
      show Option (List (Int × List Nat × List (List Nat)) × List Nat) from do
    let known := b.faceSides.map fun f => (f, (b.surfs[f.1]?).bind fun s => to (s, f.2))
    let at_ := fun (f : Nat × Bool) => (known.find? (·.1 == f)).bind (·.2)
    let beside ← b.edges.mapM fun e => return (e, e.corners, ← e.uses.mapM fun u => at_ (u.surf, u.out))
    let edges ← beside.mapM fun (e, ends, l) => do
      let ends ← ends.mapM fun p => do
        let met := beside.filter fun (_, ends, _) => ends.contains p
        let faces := sorted (met.flatMap fun (_, _, l) => l)
        if faces.length < 3 && (met.flatMap fun (_, ends, _) => ends.filter (· == p)).length ≠ 2 && !(points.contains p && met.all fun (e, _) => e.uses.all fun u => stays (u.surf, u.out)) then none
        return faces
      let start := match e.curve, e.ends with
        | _, some (x, _) => x
        | .line .., _ => .t 0
        | _, _ => .turn 1 0
      let p := e.curve.point start
      -- The way out of the solid at `p`.
      let out := fun (u : Use) => (b.surfs[u.surf]?).map fun s => if u.out then s.grad p else -(s.grad p)
      let bend := match e.uses.map fun u => (u, out u) with
        | [(u, some n), (_, some m)] => (m.dot (n.cross (if u.fwd then e.curve.way start else -(e.curve.way start)))).sign
        | _ => 0
      return (bend, sorted l, ends)
    return (edges, ← b.whole.mapM at_)
  let stays := fun (f : Nat × Bool) => (b.surfs[f.1]?).any fun s => (move (s, f.2)).any (facesAs (s, f.2))
  match shape b (fun f => (move f).bind place) stays, shape c place fun _ => true with
  | some (l, whole), some (m, whole') =>
    let alike := fun (x y : Int × List Nat × List (List Nat)) =>
      x.1 = y.1 && x.2.1 = y.2.1 && (x.2.2 = y.2.2 || x.2.2 = y.2.2.reverse)
    l.length = m.length && sorted whole = sorted whole' && whole.length = whole'.length &&
      l.all fun x => l.countP (alike x) = m.countP (alike x)
  | _, _ => false

/-- Whether the recipe `s` is one convex part, or parts with only an intersection of such. Moved into it, all its sides
together bound the points that far inside its faces, also those sides that bound no face. -/
def convexly : Solid → Bool
  | prim sides _ => sides.length ≤ 1 || sides.all fun (s, flip) => match s with
    | .plane .. => true
    | .sphere .. | .cyl .. | .cone .. | .plate .. => !flip
    | _ => false
  | inter a b => a.convexly && b.convexly
  | note _ s => s.convexly
  | _ => false

/-- Whether a recipe holds a union. -/
def hasUnion : Solid → Bool
  | prim .. | refused _ => false
  | union .. => true
  | inter a b | diff a b => a.hasUnion || b.hasUnion
  | note _ s => s.hasUnion

/-- `s.sharplyByParts t still` is `s.sharply t still` made from the recipe `s` alone, each side of its parts moved by itself.
A union is refused. A part with a surface that is not proper is refused with that surface: moved, it could become a surface
of another kind, one that is proper. Where the boundary of a part decides which of its sides bound a face, the part offset
is no more exact than that boundary (`Solid.withMark`).

A side that bounds no face of `s` must not come out as one, as the end of a drill would that goes through a plate, so such
sides are left out where `s` is the same without them (`trimmed`, `lessSides`). Two parts that were cut out side by side, moved
apart, would leave a web between them. So the boundary of what is made is compared with that of `s`, and it is refused
where that does not show it to be `s` with its faces moved (`Brep.moves`). It need not be where `s` is one convex part, or
where the faces of a convex `s` (`convexly`) move inward: all of them, or some if every side of the recipe bounds a face. A
face may vanish there, as the opening of a ball does where the hollow does not come up to it. -/
def sharplyByParts (s : Solid) (t : Surd) (still : Surf → Bool) : Res Solid := do
  let s := s.trimmed none
  let (still, mark) ← s.sidesPicked still
  let stays := s.oriented.any fun (f, flip) => still (f.facingOut !flip)
  if s.convexly && ((s.peeled).2 matches prim .. || t.sign ≤ 0 && !stays) then return (← go t still s).withMark mark
  let b ← Brep.make s
  let bare := fun (f : Surf × Bool) => !b.sided.any (facesAs f)
  let mark := mark.min b.exactness
  let spare := fun (s : Solid) => s.oriented.any fun (f, flip) => bare (f, !flip)
  let less := if spare s then s.lessSides bare false else s
  let same := !spare s || !spare less && (Brep.make less).toOption.any b.bounds
  let made ← go t still (if same then less else s)
  if same && s.convexly && t.sign ≤ 0 then return made.withMark mark
  let after ← Brep.make made
  if !b.moves after (shifted t still) then
    refuse .unsupported ("its faces cannot be moved one part at a time: a face would vanish, or come out where the solid has none")
  return made.withMark (mark.min after.exactness)
where go (t : Surd) (still : Surf → Bool) : Solid → Res Solid
  | prim sides box => do
    if let some why := (prim sides box).no then throwThe Refusal why
    let empty := prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] (some ⟨(0, 0, 0), (0, 0, 0)⟩)
    -- A side that bounds no face of the part does not affect it, but would if it were offset, so we leave it out. The
    -- part's boundary decides that, so what is made is no more exact than it.
    let found := (Brep.makeUnbounded (prim sides box)).toOption
    let faces := found.map fun b =>
      ((b.edges.flatMap fun e => e.uses.map (·.surf)) ++ b.whole.map (·.1)).filterMap (b.surfs[·]?)
    let sides : List (Surf × Bool) := match faces with
      | some (f :: l) => sides.filter fun ((s, _) : Surf × Bool) => (f :: l).any fun t => (t.same s).isSome
      | _ => sides
    let l ← sides.mapM fun (s, flip) => do
      if still (s.facingOut !flip) then return some (some (s, flip))
      match ← Surf.out s (if flip then -t else t) with
      | some s => return some (some (s, flip))
      | none => return if flip then some none else none
    let made ← match l.mapM id with
      | none => pure empty
      -- Offset inward, it stays inside its original box.
      | some l => if t.sign > 0 && box.isSome then boxed (l.filterMap id) else pure (prim (l.filterMap id) box)
    return made.withMark ((found.map (·.exactness)).getD .exact)
  | inter a b => do return inter (← go t still a) (← go t still b)
  -- What is cut out faces the other way.
  | diff a b => do return diff (← go t still a) (← go (-t) (fun f => still f.flipped) b)
  | union _ _ => refuse .unsupported "a union's faces are not moved one part at a time: `shelledOn`, `hollowed`, `grown` and `shrunk` take a union"
  | refused why => throwThe Refusal why
  | note n s => do
    -- A name goes where its surface goes. Where surfaces come to be one, it keeps only the names that all of them had.
    let went := s.outward t still
    let noted := went.filterMap fun (r, u) => if r.among (n.sides.map (·.1)) then some u else none
    let sides := (agreed (went.map fun (r, u) => (u, r.tagsIn n.sides))).filter (·.1.among noted)
    return note { n with sides := if n.sides.isEmpty then [] else sides, named := n.named && sides.all (!·.2.isEmpty) } (← go t still s)

/-- `facing n d` selects the face in the plane `n · x = d` whose normal out of the solid is `n`. Every operation asks it
about a face as that faces out of the solid (`Surf.facingOut`), so the wall of a hole is named by the direction into the
hole: in `block (vec 0 0 0) (vec 9 9 3) \ block (vec 3 3 0) (vec 6 6 3)`, `facing (vec 1 0 0) 3` is the hole's wall at
`x = 3`. -/
def facing (n : P3) (d : Surd) : Surf → Bool := fun s => ((Surf.plane n d).same s) = some false

/-- `s.sector cos sin` is the part of the solid `s` from `+x` around to the angle with cosine `cos` and sine `sin`,
up to a full turn. -/
def sector (s : Solid) (cos sin : Surd) : Solid :=
  if sin.isZero && cos.isZero then refused
      { kind := .invalid,
        why := "a sector of no angle: its cosine and its sine are both 0",
        operands := [.number cos, .number sin], operation := some "sector" } else
  -- For more than half a turn, the rest of the turn is cut out.
  if sin.isZero && cos.sign > 0 then s else
  if sin.sign < 0 then s \ prim [(.plane (vec 0 1 0) 0, false), (.plane (vec sin (-cos) 0) 0, false)] none else
  s ∩ prim [(.plane (vec 0 (-1) 0) 0, false), (.plane (vec (-sin) cos 0) 0, false)] none

/-- `s.sectorBy a` is the part of the solid `s` from `+x` around to the angle `a`, up to a full turn, no more exact
than `a`. -/
def sectorBy (s : Solid) (a : Angle) : Solid := (s.sector a.cos a.sin).withMark a.mark

/-! ### Chamfers, from the solid's own edges -/

namespace PlaneEdges

/-! ### The edges of a solid of planes

The edges are found from the recipe, exactly. Each two planes meet in a line, and the other planes cross it at points
that cut it into pieces. Along a piece no plane changes side but those holding the line, and seen along the line those
are lines through a point, as two planes appear as edges in the view that shows their line as a point, where their
dihedral angle is measured (Hawk, *Descriptive Geometry*, 6.1). Those lines cut the view into sectors, and the recipe's
verdict at a sample of each sector and each ray between them decides whether the piece is an edge, and of which wedge.
The proofs are in `proofs/Proofs/Sectors.lean`, `Local.lean` and `EdgePlanes.lean`. -/

/-- `n · x - d` for a plane; zero for any other surface. -/
def lin : Surf → P3 → Surd
  | .plane n d, x => n.dot x - d
  | _, _ => 0

/-- The normal of a plane; zero for any other surface. -/
def normalOf : Surf → P3
  | .plane n _ => n
  | _ => vec 0 0 0

/-- The dot product of two vectors of a plane. -/
def dt (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2

/-- The view along `e` of a normal `n`, in the frame of `u` and `e × u`. -/
def view (u e n : P3) : P2 := (n.dot u, n.dot (e.cross u))

/-- Zero, the directions along and across each line of a view, both ways, and the sums of two of them. Every
direction of the view is on the same side of each line as one of these. -/
def samples (ls : List P2) : List P2 :=
  let r := (0, 0) :: ls.flatMap fun (x, y) => [(x, y), (-x, -y), (-y, x), (y, -x)]
  r.flatMap fun a => r.map fun b => (a.1 + b.1, a.2 + b.2)

/-- A recipe's verdict from the side each of its surfaces gives. -/
def verdict : Solid → (Surf → Int) → Bool
  | .prim sides _, σ => sides.all fun (s, flip) => if flip then σ s > 0 else σ s ≤ 0
  | .union a b, σ => verdict a σ || verdict b σ
  | .inter a b, σ => verdict a σ && verdict b σ
  | .diff a b, σ => verdict a σ && !verdict b σ
  | .refused _, _ => false
  | .note _ s, σ => verdict s σ

/-- Whether a vector is zero. -/
def zero (v : P3) : Bool := v.x.isZero && v.y.isZero && v.z.isZero

/-- Whether the segment from `p` to `q` is an edge of the solid of planes `s` between the planes `n₁ · x = d₁` and
`n₂ · x = d₂`, convex or not: the planes hold it, no other plane crosses its inside, and seen along it the recipe is
the wedge at every sample of the view. -/
def isEdge (s : Solid) (p q n₁ n₂ : P3) (d₁ d₂ : Surd) (convex : Bool) : Bool :=
  let fs := s.surfsOf
  let e := q - p
  let on := fun f => (lin f p).isZero && (lin f q).isZero
  let ls := view n₁ e n₁ :: view n₁ e n₂ :: (fs.filter on).map fun f => view n₁ e (normalOf f)
  let side := fun (w : P2) (f : Surf) =>
    if on f then (dt (view n₁ e (normalOf f)) w).sign else (lin f p + lin f q).sign
  let inside := fun (n : P3) (w : P2) => (dt (view n₁ e n) w).sign ≤ 0
  let wedge := fun (w : P2) => if convex then inside n₁ w && inside n₂ w else inside n₁ w || inside n₂ w
  fs.all (· matches .plane ..) && !zero e && !zero (n₁.cross n₂) && n₁.dot p == d₁ && n₂.dot p == d₂ &&
    n₁.dot q == d₁ && n₂.dot q == d₂ && fs.all (fun f => on f || (lin f p * lin f q).sign ≥ 0) &&
    (samples ls).all fun w => verdict s (side w) == wedge w

/-- The pieces of the line where the planes `a` and `b` meet, cut by the points where the other planes cross it, each
given by two points of it: between two crossings with none between, and out from the first and the last crossing. -/
def pieces (planes : List (P3 × Surd)) (a b : P3 × Surd) : List (P3 × P3) :=
  let dir := a.1.cross b.1
  let x₀ := ((b.1.cross dir).smul a.2 + (dir.cross a.1).smul b.2).smul (1 / dir.dot dir)
  let at_ := fun t => x₀ + dir.smul t
  -- Where several planes cross at one point, the point is kept once, so that each piece is given once.
  let ts := (planes.filterMap fun (c, dc) =>
    let cd := c.dot dir
    if cd.isZero then none else some ((dc - c.dot x₀) / cd)).foldl (fun l t => if l.any (· == t) then l else t :: l) []
  let between := ts.flatMap fun t => ts.filterMap fun t' =>
    if t.lt t' && ts.all (fun u => !(t.lt u && u.lt t')) then some (at_ t, at_ t') else none
  let ends := ts.flatMap fun t =>
    (if ts.all (fun u => !u.lt t) then [(at_ (t - 1), at_ t)] else []) ++
      (if ts.all (fun u => !t.lt u) then [(at_ t, at_ (t + 1))] else [])
  if ts.isEmpty then [(x₀, at_ 1)] else between ++ ends

/-- The plane of a surface, refused for any other surface. -/
def planeOf : Surf → Res (P3 × Surd)
  | .plane n d => pure (n, d)
  | _ => refuse .unsupported "a solid to chamfer all round that is not made only of planes: `bevelled` chamfers the edges that are picked"

/-- Every piece of every line where two of the planes meet, with the two planes turned each way. -/
def tries (planes : List (P3 × Surd)) : List (P3 × P3 × P3 × P3 × Surd × Surd) :=
  (Brep.pairs planes).flatMap fun (a, b) =>
    if zero (a.1.cross b.1) then [] else (pieces planes a b).flatMap fun (p, q) =>
      [((1 : Surd), (1 : Surd)), (1, -1), (-1, 1), (-1, -1)].map fun (σ, τ) =>
        (p, q, a.1.smul σ, b.1.smul τ, σ * a.2, τ * b.2)

/-- The unit vector from an edge along `e` into the face of normal `n`, square to both, away from the other face's
normal `m`. -/
def into (e n m : P3) : Res P3 := do
  let w := n.cross e
  let w := if (w.dot m).sign > 0 then -w else w
  return w.smul (← rootOf "an edge's length" (w.dot w)).inv

/-- The convex edges of a solid made only of planes, found from its recipe: each by its ends and, for each face, the
unit vector from it into the face, square to it. Refused for a solid with a concave edge. -/
def edges (s : Solid) : Res (List (P3 × P3 × P3 × P3)) := do
  let ts := tries (← s.surfsOf.mapM planeOf)
  if ts.any fun (p, q, n₁, n₂, d₁, d₂) => isEdge s p q n₁ n₂ d₁ d₂ false then
    refuse .unsupported "a solid to chamfer all round that is not convex: `bevelled` chamfers the edges that are picked"
  (ts.filter fun (p, q, n₁, n₂, d₁, d₂) => isEdge s p q n₁ n₂ d₁ d₂ true).mapM fun (p, q, n₁, n₂, _, _) =>
    return (p, q, ← into (q - p) n₁ n₂, ← into (q - p) n₂ n₁)

end PlaneEdges

/-- `chamferAll s d corners` is the convex polyhedral solid `s` with every edge chamfered back by `d` along both its
faces. With `corners`, each vertex is cut flat too, through the points on its faces at distance `d` from both
edges. A `d` that is not above 0 is refused. -/
def chamferAll (s : Solid) (d : Surd) (corners : Bool) : Res Solid := Res.during "chamferAll" do
  if d.sign ≤ 0 then refuse .invalid s!"a chamfer all round of the size {d}, which has to be above 0" [.number d]
  let edges ← PlaneEdges.edges s
  let cut := fun (p q r inside : P3) =>
    let n := (q - p).cross (r - p)
    let n := if (n.dot (inside - p)).sign > 0 then -n else n
    halfSpace n (n.dot p)
  let bevels := edges.map fun (p, q, i, j) =>
    cut (p + i.smul d) (q + i.smul d) (p + j.smul d) (p + (i + j).smul (2 * d))
  -- The new faces are told, so that `Solid.naming` can name them.
  let new := if s.surfTags.all (·.2.isEmpty) then [] else bevels.flatMap fun c => c.surfsOf.map (·, [])
  let s' := (bevels.foldl (· ∩ ·) s).withSides new
  if !corners then return s'
  let points := (edges.flatMap fun (p, q, _, _) => [p, q]).foldl
    (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  points.foldlM (init := s') fun s' p => do
    -- We collect the edges at the vertex, each with its outgoing direction and its faces' inward directions.
    let at_ := edges.filterMap fun (a, b, i, j) =>
      if a == p then some (b - a, i, j) else if b == p then some (a - b, i, j) else none
    -- On a face with edges along `v` and `w` and inward directions `i` and `j`, we take the point at distance `d`
    -- from both.
    let marks := (Brep.pairs at_).filterMap fun ((v, i, i'), (w, j, j')) =>
      let n := v.cross w
      let pick := fun (a b : P3) => if (n.dot a).isZero then some a else if (n.dot b).isZero then some b else none
      match pick i i', pick j j' with
      | some i, some j =>
        -- The point is `p + x v + y w`, where `(x v + y w) · i = d` and `(x v + y w) · j = d`. We use
        -- `v · i = 0 = w · j`.
        some (p + v.smul (d / v.dot j) + w.smul (d / w.dot i))
      | _, _ => none
    match marks with
    | a :: b :: c :: rest =>
      let n := (b - a).cross (c - a)
      if !(rest.all fun q => (n.dot (q - a)).isZero) then refuse .unsupported "a corner with no one plane to cut it"
      let into := at_.foldl (fun acc (v, _, _) => acc + v) (vec 0 0 0)
      return s' ∩ cut a b c (a + into)
    | _ => refuse .unsupported "a corner of fewer than three faces"

end Solid
end LeanKernel
