import LeanKernel.Gears

/-!
# Pairs of gears rolled through each other

The teeth of two gears that `Gear.Spec.meets` puts together must not run into each other anywhere, and must touch where there is no backlash. Here the
outline of each gear is drawn from its numbers with formulas of its own, the second gear is put where `meets` tells, and one tooth of each goes all the
way through the other gear. Only the radii of the tips and the roots are taken from the record, which cuts some of them.

A gear is cut across its axis, and a bevel gear by a sphere about its apex. In such a section a point has a height, which is the distance from the axis,
the angle from the axis, or the height over the pitch line of a rack, and a place beside it, which is an angle about the axis or a length along the rack.
The room between a point and a gear is measured at its height, along the circle or the rack.

## Accuracy

* A flank is met at `points` places, and the least room is then looked for between the places beside the nearest one, where the room has one lowest place.
  So how far these places are from each other does not enter into it. That holds for the corner of a tip on its way through the other gear too.
* What is left is rounding. The frame of the second gear is within `2 ^ -40` of the right one, in radians and in the unit of lengths, so a point at the
  distance `r` from its axis is off by less than `(r + 1) * 2 ^ -40`. Floating-point numbers of the size of the gears, through fewer than a hundred
  operations, are off by less than `r * 2 ^ -45`. Along the circle this is as much more as the flank leans there: it is divided by the cosine of the
  angle between the flank and the line to the axis. All together are below `slack`.
* The room is never below the distance between the gears, and an overlap told is one along the circle: the true depth is that times about the cosine
  of the pressure angle.

A rack is taken to have teeth without end. The root of a bevel gear below its base cone is not told by its numbers. It is taken to be straight towards the
apex, so gears with undercut are left out. Worms and their wheels are tested elsewhere.

## Tags

gear, helical, herringbone, ring gear, rack, bevel gear, profile shift, overlap, test
-/

namespace GearRollTests
open LeanKernel Gear

def pi : Float := 3.141592653589793
def float (q : Rat) : Float := q.num.toFloat / q.den.toFloat
def mid (x : Iv) : Float := float x.mid
def length (x : Surd) : Float := mid (.ofSurd x)
def radian (a : Rat) : Float := float a * pi / 180
/-- The involute function, of the tangent of the angle. -/
def inv (t : Float) : Float := t - t.atan

/-- The place between `a` and `b` where `takes` begins to hold. -/
def turnover (takes : Float → Bool) (a b : Float) : Float :=
  -- Sixty halvings leave nothing of a stretch in floating-point numbers.
  ((List.range 60).foldl (init := (a, b)) fun (a, b) _ => let m := (a + b) / 2; if takes m then (a, m) else (m, b)).2

/-- The least value of `f` between `a` and `b`, where it falls and then rises. -/
def lowest (f : Float → Float) (a b : Float) : Float := Id.run do
  let mut (a, b) := (a, b)
  -- Near the lowest place a value is off by the square of how far the place is off. A third is dropped each time, and `(2 / 3) ^ 50 < 2 ^ -29`.
  for _ in [0:50] do
    let (p, q) := (a + (b - a) / 3, b - (b - a) / 3)
    if f p < f q then b := q else a := p
  return f ((a + b) / 2)

abbrev Point := Float × Float × Float

/-- How the points of a section are told. -/
inductive Ground where
  | round
  | flat
  | sphere

/-- The point of the section at `z` with the height `h` and the place `a`. On a sphere `z` is its radius. -/
def Ground.point (z h a : Float) : Ground → Point
  | round => (h * a.cos, h * a.sin, z)
  | flat => (a, h, z)
  | sphere => (z * h.sin * a.cos, z * h.sin * a.sin, z * h.cos)

/-- The height and the place of a point. -/
def Ground.of : Ground → Point → Float × Float
  | round, (x, y, _) => ((x * x + y * y).sqrt, Float.atan2 y x)
  | flat, (x, y, _) => (y, x)
  | sphere, (x, y, z) => (Float.atan2 (x * x + y * y).sqrt z, Float.atan2 y x)

/-- What one step beside is worth, as a length, at the height `h`. -/
def Ground.long (z h : Float) : Ground → Float
  | round => h
  | flat => 1
  | sphere => z * h.sin

/-- A gear as it is cut across. -/
structure Toothed where
  ground : Ground
  /-- From one tooth to the next. -/
  step : Float
  pitch : Float
  tip : Float
  root : Float
  /-- Whether the teeth point inwards. -/
  inner : Bool := false
  /-- The flank: its height and half the width of the tooth there for a number from `from_` to `to`. -/
  flank : Float → Float × Float
  from_ : Float
  to : Float
  /-- Half the width of a tooth at any height between the tip and the root. -/
  half : Float → Float
  /-- One over the cosine of the greatest angle between a flank and the line to the axis. -/
  steep : Float
  /-- The place of a tooth in the section at the height `z` over the foot of the gear, or at the distance `z` from the apex. -/
  turn : Float → Float

/-- The teeth of a cylinder. The root is the curve that a rack with round corners leaves, whose teeth are straight as far as one module below its
pitch line and reach 5/4 below it. -/
def cylinder (g : Spec) (s : Gear.Round) (inner : Bool) : Toothed := Id.run do
  let (m, z) := (length g.module, g.teeth.toFloat)
  let (c, x, play) := ((radian g.angle).cos, m * float g.shift, length g.backlash)
  let slope := (radian g.pressure).tan / c
  let a := slope.atan
  let r := m * z / (2 * c)
  let base := r * a.cos
  let sign : Float := if inner then -1 else 1
  let half := (pi * m / (2 * c) + sign * 2 * x * slope - play / 2) / (2 * r)
  let roll := fun (h : Float) => (max 0 ((h / base) ^ 2 - 1)).sqrt
  let involute := fun (h : Float) => half + sign * (inv slope - inv (roll h))
  let flank := fun (t : Float) => let h := base * (1 + t * t).sqrt; (h, half + sign * (inv slope - inv t))
  let twist := (if g.hand == .right then 1 else -1) * (radian g.angle).tan / r
  let width := length g.width
  let turn := fun (z : Float) => twist * if g.double then min z (width - z) else z
  let tip := mid s.tip
  let root := mid s.root
  if inner then
    return { ground := .round, step := 2 * pi / z, pitch := r, tip, root, inner, flank, from_ := roll tip, to := roll root, half := involute, steep := root / base, turn }
  -- The rack: half its tooth on the pitch line, how deep it reaches, and the round corner with its centre.
  let wide := pi * m / (4 * c) + play / 4 - x * slope
  let deep := 5 / 4 * m - x
  let low := wide - deep * slope
  let side := a.cos / (1 + a.sin)
  let round := min (m / 4 / (1 - a.sin)) (19 / 20 * low / side)
  let corner := fun (b : Float) =>
    let (across, up) := (low - round * side + round * b.cos, round - deep - round * b.sin)
    let beside := -up / b.tan
    let f := (across - beside) / r
    let (u, v) := (beside * f.cos + (r + up) * f.sin, (r + up) * f.cos - beside * f.sin)
    ((u * u + v * v).sqrt, pi / z - Float.atan2 u v)
  let takes := fun (b : Float) => let (h, w) := corner b; h < base || w < involute h
  -- Where the corner reaches below the foot of the involute it takes some of the flank, up to where the curves cross.
  let first :=
    if deep - round * (1 - a.sin) ≤ r * a.sin ^ 2 then a else
      let at_ := fun (i : Nat) => a + (pi / 2 - a) * i.toFloat / 256
      match (List.range 257).find? (takes <| at_ ·) with
      | some (i + 1) => turnover takes (at_ i) (at_ (i + 1))
      | _ => a
  let start := (corner first).1
  let half := fun (h : Float) => if h ≥ start then involute h else (corner (turnover (fun b => (corner b).1 < h) first (pi / 2))).2
  return { ground := .round, step := 2 * pi / z, pitch := r, tip, root, flank, from_ := roll start, to := roll tip, half, steep := tip / base, turn }

/-- The teeth of a rack. -/
def straight (g : Spec) (s : Gear.Flat) : Toothed :=
  let (m, c) := (length g.module, (radian g.angle).cos)
  let step := pi * m / c
  let half := fun (h : Float) => step / 4 - length g.backlash / 4 - h * (radian g.pressure).tan / c
  let lean := (if g.hand == .right then -1 else 1) * (radian g.angle).tan
  let width := length g.width
  { ground := .flat, step, pitch := 0, tip := mid s.tip, root := mid s.root, flank := fun h => (h, half h), from_ := mid s.root, to := mid s.tip, half
    steep := (1 + ((radian g.pressure).tan / c) ^ 2).sqrt
    turn := fun z => (if g.teeth % 2 = 0 then step / 2 else 0) + lean * if g.double then min z (width - z) else z }

/-- The teeth of a cone, with spherical involutes: a great circle rolls off the base cone. -/
def conic (g : Spec) (s : Gear.Cone) (other : Nat) (shaft : Rat) : Toothed :=
  let (z, a) := (g.teeth.toFloat, ((radian g.pressure).tan / (radian g.angle).cos).atan)
  let pitch := Float.atan2 (radian shaft).sin (other.toFloat / z + (radian shaft).cos)
  let base := (pitch.sin * a.cos).asin
  let far := length g.module * z / (2 * pitch.sin)
  let roll := fun (h : Float) => (min 1 (h.cos / base.cos)).acos
  let turned := fun (t : Float) => t / base.sin - Float.atan2 (t.sin / base.sin) t.cos
  let half := pi / (2 * z) - length g.backlash / (2 * z * length g.module)
  let flank := fun (t : Float) => ((base.cos * t.cos).acos, half + turned (roll pitch) - turned t)
  let spiral := (if g.hand == .right then 1 else -1) * (radian g.angle).tan / pitch.sin
  { ground := .sphere, step := 2 * pi / z, pitch, tip := mid s.tip, root := mid s.root, flank, from_ := roll (max base (mid s.root)), to := roll (mid s.tip)
    steep := (mid s.tip).sin / base.sin
    half := fun h => (flank (roll (max base h))).2, turn := fun r => spiral * (r / (far - length g.width / 2)).log }

def Toothed.of (g : Spec) : Option Toothed := match g.kind, g.mate with
  | .external, _ => g.round.map (cylinder g · false)
  | .ring _, _ => g.round.map (cylinder g · true)
  | .rack _, _ => g.flat.map (straight g)
  | .bevel shaft, some mate => g.cone.map (conic g · mate.teeth shaft)
  | _, _ => none

/-- A frame: its origin and its directions. -/
structure Frame where
  o : Point := (0, 0, 0)
  i : Point := (1, 0, 0)
  j : Point := (0, 1, 0)
  k : Point := (0, 0, 1)

def dot (p q : Point) : Float := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def Frame.out (f : Frame) (p : Point) : Point :=
  let of := fun (c : Point → Float) => c f.o + p.1 * c f.i + p.2.1 * c f.j + p.2.2 * c f.k
  (of (·.1), of (·.2.1), of (·.2.2))
def Frame.into (f : Frame) (p : Point) : Point :=
  let d := (p.1 - f.o.1, p.2.1 - f.o.2.1, p.2.2 - f.o.2.2)
  (dot d f.i, dot d f.j, dot d f.k)

/-- One section of a gear in its place: `z` is the height of the section in the frame of the gear, and `turn` the place of a tooth. -/
structure Cut where
  gear : Toothed
  frame : Frame
  z : Float
  turn : Float

/-- How much room there is between the point `p` and the gear, below 0 for a point inside, and `none` for one that is not between the teeth. -/
def Cut.room (c : Cut) (p : Point) : Option Float :=
  let g := c.gear
  let (h, a) := g.ground.of (c.frame.into p)
  if (if g.inner then h < g.tip else h > g.tip) then none
  else if (if g.inner then h ≥ g.root else h ≤ g.root) then some (-(h - g.root).abs * if g.ground matches .sphere then c.z else 1)
  else
    let off := (a - c.turn) / g.step
    some (((off - off.round).abs * g.step - g.half h) * g.ground.long c.z h)

/-- At how many places a flank is met at first, and how many places of one gear there are to a tooth on its way. -/
def points : Nat := 12
def steps : Nat := 24

/-- One tooth of `s` goes through `c`, where `on f` gives both once the tooth has gone on by the share `f` of a tooth. `near` is where it is on its way to begin with.
For each side of the tooth we get the least room at each of `steps` places of the two gears, over all teeth that touch then, and also the least at all for the
corner of the tip and its middle. -/
def through (on : Float → Cut × Cut) (near : Float) : Array Float × Array Float × Float := Id.run do
  let far : Float := 1 / 0
  let room := fun (side f t : Float) =>
    let (s, c) := on f
    let (h, w) := s.gear.flank t
    (c.room (s.frame.out (s.gear.ground.point s.z h (s.turn + side * w)))).getD far
  let g := (on 0).1.gear
  let at_ := fun (i : Nat) => g.from_ + (g.to - g.from_) * i.toFloat / points.toFloat
  let tip := if g.inner then g.from_ else g.to
  let mut sides : Array (Array Float) := #[.replicate steps far, .replicate steps far]
  let mut worst := far
  -- From the middle outwards, tooth by tooth, until a whole step meets nothing.
  for way in [(1 : Float), -1] do
    for n in [0:1000] do
      let mut met := n == 0
      for i in [0:steps] do
        let f := near + way * (n.toFloat + i.toFloat / steps.toFloat)
        for side in [0, 1] do
          let sign : Float := if side = 0 then 1 else -1
          let rooms := (List.range (points + 1)).map (room sign f <| at_ ·)
          let (least, k) := rooms.zipIdx.foldl (init := (far, 0)) fun (a, i) (b, k) => if b < a then (b, k) else (a, i)
          if least < far then
            met := true
            let least := min least (lowest (room sign f) (at_ (k - 1)) (at_ (min points (k + 1))))
            let slot := (if way > 0 then i else (steps - i) % steps)
            sides := sides.modify side (·.modify slot (min least))
          -- The corner of the tip between this step and the two beside it.
          let corner := fun (f : Float) => room sign f tip
          let d := 1 / steps.toFloat
          if corner f < far && corner f ≤ corner (f - d) && corner f ≤ corner (f + d) then worst := min worst (lowest corner (f - d) (f + d))
        let (s, c) := on f
        if let some r := c.room (s.frame.out (s.gear.ground.point s.z g.tip s.turn)) then met := true; worst := min worst r
      unless met do break
  return (sides[0]!, sides[1]!, worst)

/-- What came of rolling a pair: the least room anywhere, and the most room that there is at any time between the flanks of one side. -/
structure Rolled where
  least : Float
  most : Float
  /-- How far rounding may be off. -/
  slack : Float

/-- Rolls `g` and `h`, the second in the frame `seat`. The tips may be given, as heights. -/
def rolled (g h : Spec) (seat : Loft.Seat) (tips : Option (Float × Float) := none) : Option Rolled := do
  let mut a ← Toothed.of g
  let mut b ← Toothed.of h
  if let some (s, t) := tips then
    let set := fun (g : Toothed) (tip : Float) =>
      let place := turnover (fun t => (g.flank t).1 ≥ tip) 0 (g.to + 1)
      if g.inner then { g with tip, from_ := place } else { g with tip, to := place }
    a := set a s; b := set b t
  let of := fun (p : P3) => (length p.x, length p.y, length p.z)
  let frame : Frame := { o := of seat.o, i := of seat.i, j := of seat.j, k := of seat.k }
  let sphere := a.ground matches .sphere
  -- The sections: at both ends of the common width, in its middle and between. Straight teeth on a cylinder have one section.
  let far := fun (g : Spec) => (g.cone.map (mid ·.distance)).getD 0
  let (low, high) := if sphere then (max (far g - length g.width) (far h - length h.width), far g) else
    (max 0 frame.o.2.2, min (length g.width) (frame.o.2.2 + length h.width))
  let parts : List Float := if g.angle = 0 then (if sphere then [0, 1] else [0.5]) else [0, 0.25, 0.5, 0.8, 1]
  -- Where the pitch circles touch: on the side of `+x`, and for a rack below its gear.
  let first := if a.ground matches .flat then frame.o.1 else 0
  -- Teeth that pass outside of each other turn opposite ways.
  let sign : Float := if (g.kind matches .external && h.kind matches .external) || sphere then -1 else 1
  let mut least : Float := 1 / 0
  let mut left := #[]
  for part in parts do
    let z := low + (high - low) * part
    let up := if sphere then z else z - frame.o.2.2
    let on := fun (f : Float) =>
      (({ gear := a, frame := {}, z, turn := a.turn z + f * a.step } : Cut), ({ gear := b, frame, z := up, turn := b.turn up + sign * f * b.step } : Cut))
    let touch := a.ground.point z a.pitch first
    let mark := (b.ground.of (frame.into touch)).2
    let (s, c) := on 0
    let nearA := (first - s.turn) / a.step
    let nearB := sign * (mark - c.turn) / b.step
    let (p, q, r) := through on (nearA.round)
    let (p', q', r') := through (fun f => (on f).swap) (nearB.round)
    -- The sides of the second gear's teeth face the other sides of the first one's; on a side that passes inside, the same.
    let (p', q') := if sign < 0 then (p', q') else (q', p')
    least := ([r, r'] ++ p.toList ++ q.toList ++ p'.toList ++ q'.toList).foldl min least
    let now := #[p.zipWith min p', q.zipWith min q']
    left := if left.isEmpty then now else left.zipWith (·.zipWith min) now
  let size := if sphere then 2 * high else a.pitch + b.pitch + 2 * length g.module
  return { least, most := left.foldl (fun a s => s.foldl max a) (-1 / 0), slack := (size + 1) * (0.5 ^ 40 + 0.5 ^ 45) * max a.steep b.steep }

/-! ### Pairs -/

/-- Two gears beside each other, each made for the other: teeth, shifts, and what else is wanted of both. -/
def beside (z z' : Nat) (s s' : Rat := 0) (like : Spec := { teeth := 0, module := 1, width := 10 }) (width : Surd := like.width) : Spec × Spec :=
  ({ like with teeth := z, shift := s, mate := some { teeth := z', shift := s' } },
    { like with teeth := z', shift := s', width, hand := if like.hand == .right then .left else .right, mate := some { teeth := z, shift := s } })

/-- A gear and a ring that is made for it. -/
def inside (z z' : Nat) (s s' : Rat := 0) (like : Spec := { teeth := 0, module := 1, width := 10 }) (width : Surd := like.width) : Spec × Spec :=
  ({ like with teeth := z, shift := s },
    { like with kind := .ring (like.module * .ofRat (2 * z')), teeth := z', shift := s', width, mate := some { teeth := z, shift := s } })

/-- A gear and a rack. -/
def along (z z' : Nat) (s : Rat := 0) (like : Spec := { teeth := 0, module := 1, width := 10 }) (width : Surd := like.width) : Spec × Spec :=
  ({ like with teeth := z, shift := s }, { like with kind := .rack 2, teeth := z', width, hand := if like.hand == .right then .left else .right })

/-- Two bevel gears. -/
def meeting (z z' : Nat) (shaft : Rat := 90) (like : Spec := { teeth := 0, module := 1, width := 5 }) : Spec × Spec :=
  ({ like with kind := .bevel shaft, teeth := z, mate := some { teeth := z' } },
    { like with kind := .bevel shaft, teeth := z', hand := if like.hand == .right then .left else .right, mate := some { teeth := z } })

def helix (angle : Rat) (double : Bool := false) (hand : Approx.Hand := .right) : Spec :=
  { teeth := 0, module := 2, width := 20, angle, double, hand }
def pressed (pressure : Rat) : Spec := { teeth := 0, module := 1, width := 5, pressure }
def loose : Spec := { teeth := 0, module := 1, width := 5, backlash := 0.1 }

/-- Pairs that fit. A tip that is not cut as it should be shows first in those with undercut, with shifts whose sum is below 0, and with a ring. -/
def pairs : List (String × Spec × Spec) :=
  [("12 and 13", beside 12 13), ("200 and 12", beside 200 12), ("6 and 20", beside 6 20 0.65), ("9 and 9", beside 9 9 0.474 0.474),
    ("20 and 30, shifted out", beside 20 30 1 1),
    ("30 and 40, shifted against each other", beside 30 40 0.5 (-0.3)), ("30 and 30, shifted in", beside 30 30 (-0.5) (-0.5)),
    ("40 and 100, shifted in", beside 40 100 (-1) (-0.8)), ("100 and 40, one shifted out", beside 100 40 (-0.8) 0.3),
    ("17 and 100, one shifted in", beside 17 100 0 (-1)),
    ("60 and 60 at 14, shifted in", beside 60 60 (-0.5) (-0.5) (pressed 14)), ("25 and 40 at 30", beside 25 40 (-0.4) (-0.4) (pressed 30)),
    ("helical", beside 20 31 (like := helix 25) (width := 16)), ("left-handed helical, shifted in", beside 30 40 (-0.4) (-0.3) (helix 20 (hand := .left))),
    ("herringbone", beside 20 31 (like := helix 25 true) (width := 16)),
    ("narrow herringbone", beside 31 20 (like := { helix 25 true .left with width := 7 }) (width := 20)),
    ("with play", beside 20 31 (like := loose)), ("shifted in, with play", beside 30 30 (-0.5) (-0.5) loose),
    ("30 in 60", inside 30 60), ("15 in 42", inside 15 42), ("20 in 27", inside 20 27), ("15 in 42, shifted", inside 15 42 0.2 0.5), ("6 in 16", inside 6 16 0.65 0.65),
    ("herringbone in a ring", inside 20 60 (like := helix 25 true) (width := 12)),
    ("ring about a helical gear", (inside 20 51 (like := helix 25 (hand := .left)) (width := 12)).swap),
    ("in a ring with play", inside 20 60 (like := loose)),
    ("12 on 9", along 12 9), ("8 under 6", (along 6 8 0.65).swap), ("60 on 9, shifted in", along 60 9 (-1)),
    ("herringbone on a rack", along 31 9 (like := helix 25 true) (width := 12)),
    ("rack under a helical gear", (along 31 8 (like := helix 25 (hand := .left)) (width := 12)).swap),
    ("bevel", meeting 20 30), ("bevel at 120", meeting 30 20 120), ("bevel at 60 with play", meeting 20 30 60 loose), ("spiral bevel", meeting 20 30 90 (helix 35)),
    ("left-handed spiral bevel", meeting 40 40 90 (helix 45 (hand := .left)))]

/-- Pairs that run into each other: with tips that are not cut for the other gear, given as radii, or with a frame that is not turned for the height at which a
narrower gear stands, or with a root that is straight in spite of undercut. The depth, of the flanks and tips of one gear in the other along its circle, is that
of a separate program, which draws the outlines as many short lines. With lines of a tenth of the length it gives the same to within 1 part in 2000. -/
def clashes : List (String × (Spec × Spec) × Option (Float × Float) × (Loft.Seat → Loft.Seat) × Float) :=
  [("30 in 60, tips not cut", inside 30 60, some (16, 29), id, 0.0140634), ("40 in 80, tips not cut", inside 40 80, some (21, 39), id, 0.0084264),
    ("30 and 30, tips cut for the distance alone", beside 30 30 (-0.5) (-0.5), some (15.272912779266314, 15.272912779266314), id, 0.0243485),
    ("40 and 100, tips cut for the distance alone", beside 40 100 0.3 (-0.8), some (21.285331374957977, 50.185331374957975), id, 0.00020672),
    ("herringbone, not turned", beside 20 31 (like := helix 25 true) (width := 16), none,
      fun s => { Spec.seated (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 0, 1) (180 + 180 / 31) with o := s.o }, 1.003174),
    ("bevel with undercut", meeting 12 60 90 { teeth := 0, module := 2, width := 5 }, none, id, 0.0181996)]

/-- What is wrong with a pair that fits. -/
def wrong (g h : Spec) : Option String := match g.meets h with
  | .error e => e.why
  | .ok p => match rolled g h p.seat with
    | none => "no outline"
    | some r =>
      if r.least < -r.slack then s!"{-r.least} into each other"
      else if g.backlash.isZero then if r.most > r.slack then s!"{r.most} apart at some time" else none
      else if r.least ≤ r.slack then "no room, for all their play" else none

/-- Gears with the length by which their tips are cut for the mate, worked out with the textbook formulas
to eight places. For a module of 1, two gears with the
shifts `s` and `s'` whose axes are `C` apart lose `s + s' - (C - (z + z') / 2)`. With shifts that sum below 0 a tip ends at `√(r_b² + (C sin α' - l)²)`
from the axis, and in a ring at `√(r_b² + (C sin α' + l)²)`, where the mate's flank begins at `l = r sin α - (1 - s) / sin α`. -/
def shortened : List (String × Spec × String) :=
  [("20 for 31", (beside 20 31).1, "0.00000000"), ("40 for 60, shifted out", { (beside 40 60 0.5 0.5).1 with module := 2 }, "0.12481590"),
    ("30 for 30, shifted in", (beside 30 30 (-0.5) (-0.5)).1, "0.53940504"), ("a ring of 60 for 30", (inside 30 60).2, "0.12985809")]

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let fit := pairs.map fun (what, g, h) => (what, Task.spawn fun _ => wrong g h)
  let clash := clashes.map fun (what, (g, h), tips, moved, deep) => (what, Task.spawn fun _ =>
    match (g.meets h).toOption.bind fun p => rolled g h (moved p.seat) tips with
    | none => some "not rolled"
    | some r => if (-r.least - deep).abs < deep / 1000 then none else some s!"{-r.least} into each other, not {deep}")
  -- Gears that stand a thousandth of the module too far apart do not touch.
  let (g, h) := beside 20 30
  let apart := Task.spawn fun _ => match (g.meets h).toOption.bind fun p => rolled g h { p.seat with o := p.seat.o + vec (.ofRat 0.001) 0 0 } with
    | none => some "not rolled"
    | some r => if r.most > r.slack && r.least > r.slack then none else some "they touch"
  let mut failed := 0
  for (what, t) in fit ++ clash ++ [("20 and 30 moved apart", apart)] do
    if let some why := t.get then failed := failed + 1; say s!"FAILED {what}: {why}"
  for (what, g, by_) in shortened do
    match g.cutForMate with
    | some x => unless Iv.decimalOf x 8 = by_ do failed := failed + 1; say s!"FAILED {what}: the tips are cut by {Iv.decimalOf x 8}, not {by_}"
    | none => failed := failed + 1; say s!"FAILED {what}: no sizes"
  say s!"gears rolled: {pairs.length} pairs that fit, {clashes.length + 1} that do not"
  return failed

end GearRollTests
