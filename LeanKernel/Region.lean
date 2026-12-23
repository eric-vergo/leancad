import LeanKernel.Bezier

/-!
# Which loops bound one region of a surface, and which shells one solid

In this file we decide on which side of a loop a point of a surface is, and how often a closed shell goes round a point of
space. The loops are chains of Bézier pieces, and nothing is decided by sampling them.

An `Unrolled` unrolls a surface onto the plane, or onto a strip that is periodic. Its axis is left out, where the strip has its
ends. A piece whose box in the chart does not hold a point can be drawn straight without passing over that point, so the loop goes
round it as often as the polygon does, and for a polygon that is a count of signed crossings. We halve the pieces near the point
until their boxes do not hold it.

Every loop is taken to run with its region on the left, as seen from outside the solid. A set of loops bounds one region if each
is to the left of all the others, and no other loop of the surface is to the left of all of them.

## Main definitions

* `Unrolled`, `Unrolled.of`: how a surface is unrolled.
* `Loop`, `Loop.of`: a loop in a chart.
* `Loop.left`: whether a point is to the left of a loop.
* `Region.grouped`: whether sets of loops are each the boundary of one region.
* `Region.around`: how often a shell goes round a point.

## Tags

winding number, Jordan curve theorem, polygon, face, hole, shell, cavity
-/

namespace LeanKernel

/-- An enclosure of an angle, as a number that grows with it by 4 in a full turn: the angle of `(x, y)` is that of a point of the
square `|x| + |y| = 1`, measured along its sides. It is `none` where the box is not on one side of an axis. -/
def Iv.angle (x y : Iv) : Option Iv :=
  -- For positive `x` it is `y / (x + |y|)`, which grows with `y`, and with `x` falls or grows as `y` is positive or not.
  let right := fun (x y : Iv) =>
    let f := fun (x y : Rat) => y / (x + y.abs)
    (⟨Iv.down (min (f x.lo y.lo) (f x.hi y.lo)), Iv.up (max (f x.lo y.hi) (f x.hi y.hi))⟩ : Iv)
  let on := fun (k : Rat) (a : Iv) => some (⟨a.lo + k, a.hi + k⟩ : Iv)
  if x.lo > 0 then on 0 (right x y) else if y.lo > 0 then on 1 (right y (-x))
  else if x.hi < 0 then on 2 (right (-x) (-y)) else if y.hi < 0 then on 3 (right (-y) x) else none

/-- A way to unroll a surface. The frame is a point and three vectors, of which the first two are across the third. -/
inductive Unrolled where
  /-- The two coordinates along `e` and `g`, for a surface that no line across both meets twice. -/
  | flat (e g : V3 Iv)
  /-- The angle about the axis and the height along it, for a surface that has one point at most for the two. -/
  | round (o e g z : V3 Iv)
  /-- The angle about the axis and the slope from `o`, for a closed surface that is seen from `o` all round. -/
  | ball (o e g z : V3 Iv)
  /-- The angle about the axis and the one round the circle at the distance `R` from it, for a torus. The vector `z` has the length 1. -/
  | ring (o e g z : V3 Iv) (R : Iv)

/-- What a region that ends within a surface may not reach: the ends of the strip that are no point of the surface. For a plane
both stand for what is far off. A surface in two sheets has each on a side of its own, 1 or -1. -/
structure Unrolled.Open where
  low : Bool
  high : Bool
  sheet : Int := 0
deriving BEq

namespace Unrolled

/-- An enclosure of where the chart has the points of a box. -/
def at_ (k : Unrolled) (b : V3 Iv) : Option (Iv × Iv) := do
  let short := fun (x : Iv) => (⟨Iv.down x.lo, Iv.up x.hi⟩ : Iv)
  match k with
  | .flat e g => return (short (e.dot b), short (g.dot b))
  | .round o e g z => let d := b - o; return (← Iv.angle (short (e.dot d)) (short (g.dot d)), short (z.dot d))
  | .ball o e g z =>
    let d := b - o
    let (x, y) := (short (e.dot d), short (g.dot d))
    let size := fun (x : Iv) => (⟨max 0 (max x.lo (-x.hi)), max x.hi (-x.lo)⟩ : Iv)
    let a ← Iv.angle x y
    return (a, short (z.dot d * Iv.over (size x + size y)))
  | .ring o e g z R =>
    let d := b - o
    let h := z.dot d
    let a ← Iv.angle (short (e.dot d)) (short (g.dot d))
    return (a, ← Iv.angle (Iv.sqrtOfSquare (short (d.dot d - h * h)) - R) (short h))

/-- Whether the first coordinate has a period, which is 4, and whether the second has. -/
def turns : Unrolled → Bool × Bool
  | .flat .. => (false, false)
  | .round .. | .ball .. => (true, false)
  | .ring .. => (true, true)

/-- The chart seen from the other side. -/
def turned : Unrolled → Unrolled
  | .flat e g => .flat (e.smul (.ofRat (-1))) g
  | .round o e g z => .round o e (g.smul (.ofRat (-1))) z
  | .ball o e g z => .ball o e (g.smul (.ofRat (-1))) z
  | .ring o e g z R => .ring o e (g.smul (.ofRat (-1))) z R

/-- Two vectors across `a` and each other, which turn to the left about it. -/
private def across (a : P3) : P3 × P3 :=
  let u := a.cross (if (a.cross (vec 1 0 0)).isZero then vec 0 1 0 else if (a.cross (vec 0 1 0)).isZero then vec 0 0 1 else vec 1 0 0)
  (u, a.cross u)

/-- An axis for a surface that has none, which no curve that one draws along the coordinates runs through. -/
private def aslant : V3 Iv × V3 Iv × V3 Iv :=
  let v := fun (x y z : Int) => (⟨.ofRat (mkRat x 7), .ofRat (mkRat y 7), .ofRat (mkRat z 7)⟩ : V3 Iv)
  (v 2 3 6, v 3 (-6) 2, v 6 2 (-3))

/-- The chart of a surface, as seen from the side to which its gradient points, and which of its ends are open. For a surface in
two sheets it is one of the sheet on which one of the points `on` is, and `none` where that is not told. -/
def of (s : Surf) (on : List (V3 Iv)) : Option (Unrolled × Open) :=
  let whole := fun (c : V3 Iv) => let (e, g, z) := aslant; some (Unrolled.ball c e g z, (⟨false, false, 0⟩ : Open))
  let round := fun (c u w : P3) => some (Unrolled.round (V3.of c) (V3.of u) (V3.of w) (V3.of (u.cross w)), (⟨true, true, 0⟩ : Open))
  -- A bowl, seen along its axis. One that opens towards `u × w` is seen from below.
  let bowl := fun (u w : P3) (up : Bool) (sheet : Int) =>
    let k := Unrolled.flat (V3.of u) (V3.of w)
    some (if up then k.turned else k, (⟨true, true, sheet⟩ : Open))
  let above := fun (a o : P3) => on.findSome? fun p => ((V3.of a).dot (p - V3.of o)).signOf
  match s with
  | .plane n _ => let (e, g) := across n; bowl e g false 0
  | .sphere c _ | .egg c .. => whole (V3.of c)
  | .husk c u v w .. => if v.isZero then round c u w else whole (V3.of c)
  | .cyl c a _ => let (e, g) := across a; round c e g
  | .cone _ a _ => let (e, g) := across a; bowl e g true 0
  | .tube c u w => round c u w
  | .trough _ u w => let a := u.cross w; bowl (w.cross a) a false 0
  | .saddle _ u v w => bowl (v.cross w) (w.cross u) (((u.cross v).dot w).sign < 0) 0
  | .horn c u w m =>
    let a := u.cross w
    let flat := fun (u : P3) => u - a.smul (u.dot m / a.dot m)
    (above a c).bind fun k => bowl (flat u) (flat w) (k > 0) k
  | .torus c a R r => if (R - r).sign < 0 then none else tube c a R 0
  | .spun c a q =>
    -- About the middle of an ellipse that is clear of the axis.
    let d := 4 * q.xx * q.yy - q.xy * q.xy
    if d.sign ≤ 0 then none else
      let (x, y) := ((q.xy * q.y - 2 * q.yy * q.x) / d, (q.xy * q.x - 2 * q.xx * q.y) / d)
      let low := q.o + (q.x * x + q.y * y) / 2
      if x.sign ≤ 0 || (x * x + 4 * q.yy * low / d).sign ≤ 0 then none else tube c a x y
  | .quad c a p q k =>
    let (e, g) := across a
    if k.sign < 0 then whole (V3.of (c - a.smul (q / (2 * k)))) else
    if k.isZero then (if q.isZero then round c e g else bowl e g (q.sign > 0) 0) else
      let o := c - a.smul (q / (2 * k))
      if (q * q - 4 * p * k).sign < 0 then round o e g else (above a o).bind fun i => bowl e g (i > 0) i
  | _ => none
where
  /-- A tube round the axis `a`, about the circle with the radius `R` at the height `h`. -/
  tube (c a : P3) (R h : Surd) : Option (Unrolled × Open) :=
    let (e, g) := across a
    let z : V3 Iv := V3.of a
    some (.ring (V3.of (c + a.smul h)) (V3.of e) (V3.of g) (z.smul (Iv.over z.long)) (Iv.ofSurd R), ⟨false, false, 0⟩)
end Unrolled

/-- A stretch of a loop in a chart: its piece, if it is not just the gap between two, a box that holds it, and its ends. -/
structure Stretch where
  piece : Option Patch
  x : Iv
  y : Iv
  start : Rat × Rat
  stop : Rat × Rat
deriving Inhabited

/-- A loop in a chart, as its stretches in order. Where the chart has a period each goes on where the one before ends, so that the last
one ends as many periods from where the first starts as `round` says. -/
structure Loop where
  all : List Stretch
  x : Iv
  y : Iv
  round : Int × Int
  /-- Points of the loop. -/
  points : List (V3 Iv)

namespace Loop

private def join (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩
private def moved (x : Iv) (k : Int) : Iv := ⟨x.lo + k, x.hi + k⟩
/-- The whole number of periods by which `x` is to be moved to come nearest to `to`. -/
private def nearest (turns : Bool) (x to : Rat) : Int := if turns then 4 * ((to - x) / 4 + 1 / 2).floor else 0

/-- One piece as a stretch that starts near `near`, if its box in the chart is small enough to tell the period. -/
private def stretch (k : Unrolled) (p : Patch) (near : Option (Rat × Rat)) : Option Stretch := do
  let (x, y) ← k.at_ p.box
  let (ax, ay) ← k.at_ p.first.place
  let (bx, by_) ← k.at_ p.last.place
  let turns := k.turns
  -- A quarter of a period tells where a stretch goes on. Rims round a torus are told apart by their heights, more closely.
  let most := if turns.2 then mkRat 1 8 else 1
  guard ((!turns.1 || x.hi - x.lo ≤ most) && (!turns.2 || y.hi - y.lo ≤ most))
  -- An angle near a full turn is told as one near none for some boxes.
  let same := fun (t : Bool) (a x : Iv) => let i := nearest t a.mid x.mid; moved a i
  let (ax, bx, ay, by_) := (same turns.1 ax x, same turns.1 bx x, same turns.2 ay y, same turns.2 by_ y)
  let (i, j) := match near with | some (u, v) => (nearest turns.1 ax.mid u, nearest turns.2 ay.mid v) | none => (0, 0)
  return ⟨some p, moved (join x (join ax bx)) i, moved (join y (join ay by_)) j, (ax.mid + i, ay.mid + j), (bx.mid + i, by_.mid + j)⟩

private def stretches (k : Unrolled) : Nat → Patch → Option (Rat × Rat) → Option (List Stretch)
  | n, p, near => match stretch k p near with
    | some s => some [s]
    | none => match n with
      | 0 => none
      | n + 1 => do
        let (a, b) := p.halves
        let l ← stretches k n a near
        return l ++ (← stretches k n b ((l.getLast?.map (·.stop)).or near))

/-- The gap from the end `a` of one stretch to the start `b` of the next, for a piece that starts at `p` after one that ends at `q`. -/
private def gap (k : Unrolled) (q p : Pole) (a b : Rat × Rat) : Option Stretch := do
  let (x, y) ← k.at_ q.place
  let (u, v) ← k.at_ p.place
  let at_ := fun (t : Bool) (x : Iv) (to : Rat) => moved x (nearest t x.mid to)
  let turns := k.turns
  let (x, y, u, v) := (at_ turns.1 x a.1, at_ turns.2 y a.2, at_ turns.1 u b.1, at_ turns.2 v b.2)
  return ⟨none, join x u, join y v, a, b⟩

/-- The loop through the pieces `l`, in this order and direction. -/
def of (k : Unrolled) (l : List Patch) : Option Loop := do
  let first ← l.head?
  let mut done : List Stretch := []
  let mut last : Option (Pole × (Rat × Rat)) := none
  for p in l do
    let s ← stretches k 24 p (last.map (·.2))
    if let some (q, a) := last then
      if let some b := s.head? then done := (← gap k q p.first a b.start) :: done
    done := s.reverse ++ done
    last := s.getLast?.map fun e => (p.last, e.stop)
  let some (q, a) := last | none
  let start ← done.getLast?.map (·.start)
  let turns := k.turns
  let (i, j) := (nearest turns.1 start.1 a.1, nearest turns.2 start.2 a.2)
  let all := ((← gap k q first.first a (start.1 + i, start.2 + j)) :: done).reverse
  let over := fun (f : Stretch → Iv) => (all.map f).foldl join (f (all.headD default))
  return ⟨all, over (·.x), over (·.y), (i / 4, j / 4), (l.flatMap fun p => [p.halves.1.last.place, p.first.place]).take 8⟩

/-- `s.passes k n x y` is how often the stretch `s` passes over the points of the box `(x, y)`, to the left counting as 1 and to the
right as -1. It is `none` where a point of the box may be on the stretch. -/
private def Stretch.passes (k : Unrolled) : Nat → Stretch → Iv → Iv → Option Int
  | n, s, x, y =>
    let apart := fun (a b : Iv) => a.hi < b.lo || b.hi < a.lo
    if s.y.hi < y.lo then some 0
    else if apart s.x x || apart s.y y then
      let q := x.mid
      let w := if s.start.1 ≤ q && q < s.stop.1 then -1 else if s.stop.1 ≤ q && q < s.start.1 then 1 else 0
      -- Its box holds both of its ends, so it is above where it is passed.
      some (if w != 0 && s.y.lo > y.hi then w else 0)
    else match n, s.piece with
      | n + 1, some p => do
        let (a, b) := p.halves
        let a ← stretch k a (some s.start)
        let b ← stretch k b (some a.stop)
        return (← passes k n a x y) + (← passes k n b x y)
      | _, _ => none

/-- How often the loop `l` goes round to the left about a point of the box `(x, y)` of the chart, in all of its periods. For a loop that
goes round the strip, it is how often it passes above. -/
private def about (k : Unrolled) (l : Loop) (x y : Iv) (depth : Nat := 48) : Option Int :=
  let turns := k.turns
  let moves : Bool → Iv → Iv → List Int := fun t a x => if !t then [0] else
    let lo := ((x.lo - a.hi) / 4).ceil; let hi := ((x.hi - a.lo) / 4).floor
    (List.range (hi + 1 - lo).toNat).map fun (i : Nat) => 4 * (lo + (i : Int))
  (moves turns.2 l.y y).foldlM (init := 0) fun acc j =>
    (moves turns.1 l.x x).foldlM (init := acc) fun acc i =>
      let (x, y) := (moved x (-i), moved y (-j))
      if y.lo > l.y.hi then some acc else
      l.all.foldlM (init := acc) fun acc s => (Stretch.passes k depth s x y).map (acc + ·)

/-- A stretch in `2ⁿ` parts, so that the straight lines between their ends keep close to it. -/
private def Stretch.parts (k : Unrolled) : Nat → Stretch → List Stretch
  | 0, s => [s]
  | n + 1, s => ((do
      let (a, b) := (← s.piece).halves
      let a ← stretch k a (some s.start)
      return parts k n a ++ parts k n (← stretch k b (some a.stop))) : Option (List Stretch)).getD [s]

/-- Whether a loop that does not go round the strip turns to the left. We look for a point inside it, between two places where a line
straight up passes it. Which points are tried is a guess, and `about` tells. -/
private def leftward (k : Unrolled) (l : Loop) : Option Bool :=
  let all := l.all.flatMap (Stretch.parts k 3)
  [mkRat 1 2, mkRat 2 7, mkRat 5 7, mkRat 1 9, mkRat 8 9, mkRat 3 7, mkRat 4 7].findSome? fun t =>
    let x := l.x.lo + t * (l.x.hi - l.x.lo)
    let ys := all.filterMap fun s =>
      let ((a, b), (c, d)) := (s.start, s.stop)
      if a ≤ x && x < c || c ≤ x && x < a then some (b + (d - b) * (x - a) / (c - a)) else none
    let ys := ys.mergeSort
    let gaps := (ys.zip (ys.drop 1)).filterMap fun (a, b) => if a < b then some (b - a, (a + b) / 2) else none
    (gaps.mergeSort fun a b => b.1 ≤ a.1).findSome? fun (_, y) => match about k l (.ofRat x) (.ofRat y) with
      | some 1 => some true
      | some (-1) => some false
      | _ => none

/-- What is to the left of a loop: the points about which it goes as often as `inside`, and not `outside`. -/
structure Side where
  loop : Loop
  inside : Int
  outside : Int

/-- The side of the loop `l` on which its region is, if the loop goes round no more than the axis. -/
def side (k : Unrolled) (l : Loop) : Option Side :=
  match l.round with
  | (0, 0) => (leftward k l).map fun left => if left then ⟨l, 1, 0⟩ else ⟨l, 0, -1⟩
  -- Its region is above it where it goes to the right.
  | (1, 0) => if k.turns.2 then none else some ⟨l, 0, -1⟩
  | (-1, 0) => if k.turns.2 then none else some ⟨l, 1, 0⟩
  | _ => none

/-- Whether the points of the box `(x, y)` are to the left of a loop. -/
def Side.left (k : Unrolled) (s : Side) (x y : Iv) (depth : Nat := 48) : Option Bool := do
  let n ← about k s.loop x y depth
  if n = s.inside then some true else if n = s.outside then some false else none

/-- Whether the end of the strip is to the left of a loop, above for `high` and below otherwise. -/
def Side.reaches (s : Side) (high : Bool) : Bool :=
  (if high || s.loop.round.1 = 0 then 0 else -s.loop.round.1) = s.inside

private def Side.keepsPart (k : Unrolled) (s : Side) : Nat → Stretch → Bool
  -- A thousandth of a piece of `s` is as short as need be before `t` is halved, unless the two all but touch.
  | n, t => match s.left k t.x t.y 10 with
    | some b => b
    | none => match n, t.piece with
      | n + 1, some p => ((do
        let (a, b) := p.halves
        let a ← stretch k a (some t.start)
        let b ← stretch k b (some a.stop)
        return keepsPart k s n a && keepsPart k s n b) : Option Bool).getD false
      | _, _ => false

/-- Whether all of the loop `t` is to the left of the loop `s`. Its stretches are halved until each is told. -/
def Side.keeps (k : Unrolled) (s : Side) (t : Loop) : Bool := t.all.all (keepsPart k s 24)

/-- Whether the loop `t` is to the left of the loop `s`, by the first of its points that tells. -/
def Side.holds (k : Unrolled) (s : Side) (t : Loop) : Option Bool :=
  t.points.findSome? fun p => (k.at_ p).bind fun (x, y) => s.left k x y

end Loop

namespace Region
open Loop

/-- An angle, moved by whole periods until it starts in the first one. -/
private def first (a : Iv) : Iv := moved a (-4 * (a.lo / 4).floor)

/-- Loops that all go once round a torus the same way, as rims of bands: whether they go round its axis, and the heights, or angles, that
each is within, with whether its region is on the side where these increase. -/
private def rims (l : List Loop) : Option (Bool × List (Iv × Bool)) := do
  let along := l.all fun r => r.round.2 = 0
  guard (l.all fun r => if along then r.round.1.natAbs = 1 else r.round.1 = 0 && r.round.2.natAbs = 1)
  -- Its region is above it where it goes to the right, and to the left of it where it goes up.
  return (along, l.map fun r => if along then (first r.y, decide (r.round.1 > 0)) else (first r.x, decide (r.round.2 < 0)))

/-- Whether bands round a torus have two rims each, next to each other. -/
private def bands (l : List (List Loop)) : Option Bool := do
  let (_, all) ← rims l.flatten
  let rims : List (Iv × Bool × Nat) := (all.zip (l.zipIdx.flatMap fun (f, i) => f.map fun _ => i)).map fun ((a, up), i) => (a, up, i)
  let rims := rims.mergeSort fun a b => a.1.lo ≤ b.1.lo
  guard ((rims.zip (rims.drop 1)).all fun (a, b) => a.1.hi < b.1.lo)
  let last ← rims.getLast?
  let first ← rims.head?
  guard (last.1.hi < first.1.lo + 4)
  return (rims.zip (rims.drop 1 ++ rims.take 1)).all fun (a, b) => if a.2.1 then !b.2.1 && a.2.2 = b.2.2 else b.2.1

/-- `grouped k ends l` is whether each of the sets `l` of loops is the whole boundary of one region of a surface with the chart `k`,
where the loops are all that the surface has. -/
def grouped (k : Unrolled) (ends : Unrolled.Open) (l : List (List Loop)) : Option Bool := do
  if l.any (·.isEmpty) then if l.length = 1 then return true else none
  if k.turns.2 && l.flatten.any fun r => r.round != (0, 0) then
    -- Two that go round a torus bound a band, and one alone bounds nothing.
    if l.length = 1 && l.flatten.length = 2 && l.flatten.all fun r => r.round != (0, 0) then return true
    return ← bands l
  let l ← l.mapM fun f => f.mapM (side k)
  let mut all := some true
  let both := fun (a b : Option Bool) => match a, b with | some false, _ | _, some false => some false | some true, some true => some true | _, _ => none
  let not_ := fun (a : Option Bool) => a.map (!·)
  let any := fun (l : List (Unit → Option Bool)) => l.foldl (fun acc f => if acc = some true then acc else not_ (both (not_ acc) (not_ (f ())))) (some false)
  for (f, i) in l.zipIdx do
    for (high, isOpen) in [(true, ends.high), (false, ends.low)] do
      if isOpen && f.all (·.reaches high) then return false
    for (s, a) in f.zipIdx do
      for (t, b) in f.zipIdx do
        if a != b then all := both all (s.holds k t.loop)
    for (g, j) in l.zipIdx do
      if i != j then
        for t in g do all := both all (any (f.map fun s _ => not_ (s.holds k t.loop)))
    if all = some false then return false
  all

/-- A test of whether the points of a box of the chart `k` are in the region that the loops `l` bound. -/
private def within (k : Unrolled) (l : List Loop) : Option (Iv → Iv → Option Bool) := do
  if k.turns.2 && l.any (·.round != (0, 0)) then
    let (along, [(a, up), (b, down)]) ← rims l | none
    guard (up != down)
    let (low, high) := if up then (a, b) else (b, a)
    let after := fun (x : Iv) => let x := first ⟨x.lo - low.hi, x.hi - low.lo⟩; if x.hi < 4 then some x else none
    let high ← after high
    return fun x y => do
      let a ← after (if along then y else x)
      if a.hi < high.lo then some true else if high.hi < a.lo then some false else none
  let l ← l.mapM (side k)
  return fun x y => l.foldl (init := some true) fun all s => match all, s.left k x y with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none

/-- A face for `around`: its surface, whether that faces out of the solid, whether loops bound it, and a test of whether a small box about
a point of its surface is in it, or `none` where there is none. -/
structure Side where
  surf : Surf
  out : Bool
  bounded : Bool
  within : Option (V3 Iv → Option Bool)

/-- The face with the loops `loops`, given as pieces. -/
def Side.of (surf : Surf) (out : Bool) (loops : List (List Patch)) : Side :=
  ⟨surf, out, !loops.isEmpty, do
    let (k, ends) ← Unrolled.of surf (loops.headD [] |>.map (·.first.place))
    let k := if out then k else k.turned
    let within ← Region.within k (← loops.mapM (Loop.of k))
    return fun b => do
      -- A sheet that ends elsewhere is another one.
      if (← Unrolled.of surf [b]).2 != ends then return false
      let (x, y) ← k.at_ b
      within x y⟩

private def ofRat (p : V3 Rat) : P3 := ⟨Surd.ofRat p.x, Surd.ofRat p.y, Surd.ofRat p.z⟩

/-- Whether a small box about a point of its surface is in a face, or outside of it. -/
private def Side.has (f : Side) (b : V3 Iv) : Option Bool := if f.bounded then f.within.bind (· b) else some true

/-- Where the line `p + t v` passes through a face between `lo` and `hi`, as for `passes`. We halve the way until each part is clear of
the surface or crosses it once, and off the middle, where a point of the surface is more likely. -/
private def Side.along (f : Side) (p v : V3 Rat) (whole : Bool) : Nat → Rat → Rat → Option (List (Iv × Int))
  | 0, _, _ => none
  | n + 1, lo, hi =>
    if !whole && hi < 0 then some [] else
    let t : Iv := ⟨lo, hi⟩
    let at_ := fun (t : Iv) => (⟨.ofRat p.x + t * .ofRat v.x, .ofRat p.y + t * .ofRat v.y, .ofRat p.z + t * .ofRat v.z⟩ : V3 Iv)
    let halved := fun (_ : Unit) => do
      let m := lo + (hi - lo) * mkRat 5 11
      return (← along f p v whole n lo m) ++ (← along f p v whole n m hi)
    let b := at_ t
    if (f.surf.sideIv b).isSome then some [] else
    match ((f.surf.gradOver b).dot ⟨.ofRat v.x, .ofRat v.y, .ofRat v.z⟩).signOf with
    | none => halved ()
    | some k => match f.surf.sideIv (at_ ⟨lo, lo⟩), f.surf.sideIv (at_ ⟨hi, hi⟩) with
      | some c, some d =>
        if c == d then some [] else match f.has b with
        | some true => if whole || t.signOf.isSome then some [(t, if f.out then k else -k)] else halved ()
        | some false => some []
        | none => if f.within.isNone then none else halved ()
      | _, _ => halved ()

/-- Where the ray from `p` along `v`, or the `whole` line, passes through a shell, with how far along that is, and 1 where it goes out
and -1 where it goes in. It is `none` where it touches a face or passes an edge, or where that is not told. -/
def passes (l : List Side) (p v : V3 Rat) (whole : Bool := false) : Option (List (Iv × Int)) := do
  let (q, w) := (ofRat p, ofRat v)
  let found ← l.mapM fun f => match f.surf with
    | .torus c _ R r => do
      -- It is within `R + r` of its middle, and so are the points of the line that it could have.
      let far := (Iv.ofSurd (R + r)).hi + 1
      let (vv, m) := (v.x * v.x + v.y * v.y + v.z * v.z, Iv.ofSurd ((c - q).dot w))
      let most := far * (Iv.over (Iv.sqrtOfSquare (.ofRat vv))).hi
      f.along p v whole 40 (m.lo / vv - most) (m.hi / vv + most)
    | _ => do
      let .ok (some at_) := (Curve.line q w).meets f.surf | none
      at_.filterMapM fun
        | .t t => do
          let ahead := (Iv.ofSurd t).signOf
          if !whole && ahead = some (-1) then return none
          let x := q + w.smul t
          let b : V3 Iv := V3.of x
          unless f.surf.onSheet b do
            -- It may be on the other sheet of the polynomial, clear of this one.
            guard (f.surf.side x != 0)
            return none
          unless ← f.has b do return none
          guard (whole || ahead.isSome)
          let k ← ((V3.of (f.surf.grad x)).dot (V3.of w) : Iv).signOf
          return some (Iv.ofSurd t, if f.out then k else -k)
        | _ => none
  return found.flatten

private def ways : List (V3 Rat) := [⟨5, 3, 11⟩, ⟨-7, 2, 3⟩, ⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨2, -9, 5⟩, ⟨0, 0, -1⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨3, 4, -8⟩]

/-- How often the closed shell `l` goes round the point `p`: 1 for a point inside a shell that faces out, -1 for one inside a shell
that faces in, and 0 for one outside. -/
def around (l : List Side) (p : V3 Rat) : Option Int :=
  ways.findSome? fun v => (passes l p v).map fun l => (l.map (·.2)).sum

/-- Whether the closed shell `l` faces out. A line leaves it for the last time through a face that does. We take lines through the
points `on`. -/
def outward (l : List Side) (on : List (V3 Rat)) : Option Bool :=
  on.findSome? fun p => ways.findSome? fun v => do
    let l ← passes l p v true
    let (t, k) :: l := l.mergeSort fun a b => b.1.hi ≤ a.1.hi | none
    guard (l.all fun a => a.1.hi < t.lo)
    return k > 0

end Region
end LeanKernel
