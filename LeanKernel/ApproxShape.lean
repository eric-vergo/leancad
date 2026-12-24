import LeanKernel.Bodies
import LeanKernel.Carry
import LeanKernel.LoftBuilt

/-!
# Threads, pipes and smooth outlines in floating point

In this file we make the surfaces of the shapes whose recipes are in `Approx.lean`, and refuse those that would cross
themselves, with the number that would not. All of it is computed in floating point. Nothing here is exact, and nothing is
proved.

A thread is what lies within a radius that depends on the angle and the height through `z - rise · θ / 2π` alone. So every
cross-section of it is the same, turned, and has the area of a revolved profile divided by the pitch. A pipe is a disc or a ring carried along a path
square to it. Where it is nowhere tighter than its radius, its volume is that disc times the length of the path. The volumes of
outlines are integrals along them. These formulas (`Approx.formula`) use none of the surfaces.

## Main definitions

* `LeanKernel.Approx.sheets`: the surfaces of a shape, each with the name of its face.
* `LeanKernel.Approx.shape`: the shape as a solid with surfaces of any kind.
* `LeanKernel.Approx.formula`: its volume by a formula.

## Tags

thread, helix, pipe, spline, floating point
-/

namespace LeanKernel.Approx

open Net (Pt Skin Shape Frame pi lower upper)
open Solid (P2)
open scoped FloatConst

/-- A point in floating point. -/
def pt (p : P3) : Pt := let p := P3.float p; ⟨p.x, p.y, p.z⟩

/-- A number in a sentence, with four decimals, rounded down or up. -/
def said (x : Float) (up : Bool := false) : String :=
  let q := floatRat x * 10000
  Iv.decimalOf ((if up then q.ceil else q.floor : Int) / 10000) 4

def saidAt (p : Pt) : String := s!"({said p.x}, {said p.y}, {said p.z})"

/-- The integral of a smooth function over `[0, 1]`, by the five-point rule of Gauss in eight parts. -/
def integral (f : Float → Float) : Float := Id.run do
  let a := (5 - 2 * (10 / 7 : Float).sqrt).sqrt / 6; let b := (5 + 2 * (10 / 7 : Float).sqrt).sqrt / 6
  let r := 13 * (70 : Float).sqrt
  let rule : Array (Float × Float) := #[(0, 128 / 450), (a, (322 + r) / 1800), (-a, (322 + r) / 1800), (b, (322 - r) / 1800), (-b, (322 - r) / 1800)]
  let mut sum := 0.0
  for i in [0:8] do
    for (x, w) in rule do sum := sum + w * f ((i.real + 0.5 + x) / 8)
  return sum / 8

/-! ### Smooth curves through points -/

/-- A cubic piece of a curve, by its four control points. -/
abbrev Piece := Array Pt

def Piece.at_ (b : Piece) : Net.Path := Net.bez b
/-- The derivative of a piece. -/
def Piece.rate (b : Piece) : Net.Path := Net.bez ((Array.range 3).map fun i => (b[i + 1]! - b[i]!).smul 3)
/-- The second derivative of a piece. -/
def Piece.bend (b : Piece) : Net.Path :=
  Net.bez ((Array.range 2).map fun i => (b[i + 2]! - (b[i + 1]!).smul 2 + b[i]!).smul 6)

/-- The cubic spline through the points `p`, which are apart, in pieces from each to the next: its first two derivatives have no jump, over
parameters that are as far apart as the points. A closed one goes on from the last point to the first. An open one
does not bend at its ends. -/
def smooth (p : Array Pt) (closed : Bool) : Array Piece := Id.run do
  let n := p.size
  let many := if closed then n else n - 1
  let h := (Array.range many).map fun i => (p[(i + 1) % n]! - p[i]!).len
  let d := (Array.range many).map fun i => (p[(i + 1) % n]! - p[i]!).smul (1 / h[i]!)
  -- The slopes solve a system in which each is at least twice the share of its neighbours, so each round halves the error.
  let mut m := (Array.range n).map fun i => d[min i (many - 1)]!
  for _ in [0:64] do
    for i in [0:n] do
      let slope :=
        if !closed && i == 0 then ((d[0]!).smul 3 - m[1]!).smul (1 / 2)
        else if !closed && i + 1 == n then ((d[many - 1]!).smul 3 - m[n - 2]!).smul (1 / 2)
        else
          let j := (i + n - 1) % n
          let (a, b) := (h[j]!, h[i]!)
          ((d[j]!).smul (3 * b) + (d[i]!).smul (3 * a) - (m[j]!).smul b - (m[(i + 1) % n]!).smul a).smul (1 / (2 * (a + b)))
      m := m.set! i slope
  return (Array.range many).map fun i =>
    let j := (i + 1) % n; let k := h[i]! / 3
    #[p[i]!, p[i]! + (m[i]!).smul k, p[j]! - (m[j]!).smul k, p[j]!]

/-- The most points that an outline or a path may have. -/
def mostPoints : Nat := 200

/-- Refuses points that make no curve. -/
def checkPoints (what : String) (p : Array Pt) (least : Nat) (closed : Bool) : Res Unit := do
  if p.size < least then refuse .invalid s!"{what} through {p.size} points; it needs at least {least}"
  if p.size > mostPoints then refuse .unsupported s!"{what} through {p.size} points; at most {mostPoints} are taken"
  let size := (p.foldl upper p[0]! - p.foldl lower p[0]!).len
  for i in [0:if closed then p.size else p.size - 1] do
    let j := (i + 1) % p.size
    if (p[j]! - p[i]!).len ≤ Tol.corner * size then
      refuse .invalid s!"{what} whose points {i + 1} and {j + 1} are the same, {saidAt p[i]!}"

/-! ### Paths -/

/-- What a stretch of a path is. -/
inductive Kind where
  | straight
  /-- About the axis `z` through `o`, at the distance `radius`. -/
  | round (o z : Pt) (radius : Float)
  | free

/-- A stretch of a path over the parameters 0 to 1. -/
structure Stretch where
  at_ : Net.Path
  /-- Its direction, of length one. -/
  way : Net.Path
  length : Float
  kind : Kind
  /-- The parameter of its point nearest to a point. -/
  near : Pt → Float
  /-- The smallest radius of its bends, and where that is. -/
  tightest : Option (Float × Pt)
instance : Inhabited Stretch := ⟨⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, 1⟩, 0, .straight, fun _ => 0, none⟩⟩

def clamped (t : Float) : Float := max 0 (min 1 t)

def straight (a b : Pt) : Stretch :=
  let d := b - a; let w := d.unit
  ⟨fun t => a.mix b t, fun _ => w, d.len, .straight, fun p => clamped ((p - a).dot d / d.dot d), none⟩

/-- The arc from `a` about the axis `z` through `o` by the angle `turn`, in stretches of at most a third of a turn. -/
def arc (o z a : Pt) (turn : Float) : Array Stretch :=
  let n := (turn / (2 * pi / 3)).ceil.toUInt64.toNat
  let x := a - o; let y := z.cross x; let r := x.len
  let on := fun (w : Float) => o + x.smul w.cos + y.smul w.sin
  (Array.range n).map fun i =>
    let each := turn / n.real; let first := each * i.real
    ⟨fun t => on (first + each * t), fun t => let w := first + each * t; (y.smul w.cos - x.smul w.sin).unit, each * r, .round o z r,
      fun p =>
        let q := p - o; let w := Float.atan2 (q.dot y) (q.dot x) - (first + each / 2)
        clamped ((w - 2 * pi * (w / (2 * pi)).round) / each + 1 / 2),
      some (r, on first)⟩

/-- A piece of a spline in stretches that each turn by no more than about a unit. -/
def bending (b : Piece) : Array Stretch :=
  let look := 64
  let ways := (Array.range (look + 1)).map fun i => (b.rate (i.real / look.real)).unit
  let turn := (Array.range look).foldl (init := 0.0) fun s i => s + (ways[i + 1]! - ways[i]!).len
  let n := turn.floor.toUInt64.toNat + 1
  (Array.range n).map fun i =>
    let to := fun (t : Float) => (i.real + t) / n.real
    let f : Net.Path := fun t => b.at_ (to t)
    let spots := (Array.range 33).map fun k => f (k.real / 32)
    let bends := (Array.range (look + 1)).map fun k =>
      let t := to (k.real / look.real); let d := b.rate t
      (d.len * d.len * d.len / ((d.cross (b.bend t)).len + Tol.tiny), b.at_ t)
    ⟨f, fun t => (b.rate (to t)).unit, integral (fun t => (b.rate (to t)).len) / n.real, .free,
      fun p =>
        let best := (Array.range 33).foldl (fun m k => if (spots[k]! - p).len < (spots[m]! - p).len then k else m) 0
        let t := best.real / 32
        Net.nearestIn f p t (max 0 (t - 1 / 32)) (min 1 (t + 1 / 32)),
      some (bends.foldl (fun m x => if x.1 < m.1 then x else m) bends[0]!)⟩

/-- A path as its stretches, and whether it is closed. A path with a corner is refused. -/
def Path.stretches (path : Path) : Res (Array Stretch × Bool) := do
  let l ← match path with
    | .legs start steps =>
      let mut a := pt start
      let mut l : Array Stretch := #[]
      for (g, i) in steps.zipIdx do
        match g with
        | .line to =>
          let b := pt to
          if (b - a).len == 0 then refuse .invalid s!"a path whose leg {i + 1} has no length"
          l := l.push (straight a b); a := b
        | .arc middle to =>
          let (m, b) := (pt middle, pt to)
          let u := m - a; let v := b - a; let w := u.cross v
          if w.len ≤ Tol.way * u.len * v.len then refuse .invalid s!"a path whose leg {i + 1} is an arc through three points in one line"
          let o := a + ((w.cross u).smul (v.dot v) + (v.cross w).smul (u.dot u)).smul (1 / (2 * w.dot w))
          let z := w.unit
          let turn := Float.atan2 ((a - o).cross (b - o) |>.dot z) ((a - o).dot (b - o))
          l := l ++ arc o z a (if turn < 0 then turn + 2 * pi else turn); a := b
        | .turn to =>
          let some last := l.back? | refuse .invalid "a path that begins with a turn: there is no direction yet that it goes on in"
          let (w, b) := (last.way 1, pt to)
          let u := b - a; let side := u - w.smul (u.dot w)
          if side.len ≤ Tol.way * u.len then refuse .invalid s!"a path whose leg {i + 1} is a turn to a point straight ahead or behind: a line goes there"
          let r := u.dot u / (2 * side.len); let o := a + side.unit.smul r
          let z := w.cross side.unit
          let turn := Float.atan2 ((a - o).cross (b - o) |>.dot z) ((a - o).dot (b - o))
          l := l ++ arc o z a (if turn < 0 then turn + 2 * pi else turn); a := b
      if l.isEmpty then refuse .invalid "a path without a leg"
      pure l
    | .bent points bend =>
      let p := (points.map pt).toArray; let r := bend.float
      checkPoints "a bent path" p 2 false
      if p.size > 2 && !(r > 0) then refuse .invalid "a bent path whose bends have no radius" [.number bend]
      -- How far before and after each corner its arc begins and ends.
      let backs := (Array.range p.size).map fun i => if i = 0 || i + 1 = p.size then 0.0 else
        let v := (p[i]! - p[i - 1]!).unit; let w := (p[i + 1]! - p[i]!).unit
        (v.cross w).len / (1 + v.dot w)
      for i in [1:p.size - 1] do
        if (p[i]! - p[i - 1]!).unit.dot (p[i + 1]! - p[i]!).unit < -1 + Tol.way then
          refuse .invalid s!"a path that turns back at {saidAt p[i]!}"
      let mut l : Array Stretch := #[]
      for i in [0:p.size - 1] do
        let (a, b) := (p[i]!, p[i + 1]!); let d := b - a; let w := d.unit
        let spent := r * (backs[i]! + backs[i + 1]!)
        if spent > d.len * (1 + Tol.way) then
          refuse .invalid s!"a path whose bends of radius {said r} do not fit between {saidAt a} and {saidAt b}: \
            a radius of at most {said (d.len / (backs[i]! + backs[i + 1]!))} does" [.number bend]
        if spent < d.len * (1 - Tol.way) then l := l.push (straight (a + w.smul (r * backs[i]!)) (b - w.smul (r * backs[i + 1]!)))
        if i + 2 < p.size && backs[i + 1]! > Tol.way then
          let next := (p[i + 2]! - b).unit; let z := (w.cross next).unit
          let from_ := b - w.smul (r * backs[i + 1]!)
          l := l ++ arc (from_ + (z.cross w).smul r) z from_ (2 * (backs[i + 1]!).atan)
      pure l
    | .through points =>
      let p := (points.map pt).toArray
      let closed := p.size > 3 && (p.back! - p[0]!).len == 0
      let p := if closed then p.pop else p
      checkPoints "a smooth path" p 2 closed
      pure ((smooth p closed).flatMap bending)
  let size := l.foldl (fun s g => s + g.length) 0
  let closed := (l.back!.at_ 1 - l[0]!.at_ 0).len ≤ Tol.corner * size
  for i in [0:if closed then l.size else l.size - 1] do
    let (v, w) := (l[i]!.way 1, l[(i + 1) % l.size]!.way 0)
    if (v - w).len > Tol.way then
      let turn := Float.atan2 (v.cross w).len (v.dot w) * 180 / pi
      refuse .invalid s!"a path with a corner of {said turn true} degrees at {saidAt (l[i]!.at_ 1)}: the wall of a pipe has to go on smoothly there. \
        A bend larger than the radius of the pipe does it (Approx.Path.bent)"
  return (l, closed)

/-- The stretch of a path nearest to a point, the parameter there, and the distance. -/
def nearest (l : Array Stretch) (p : Pt) : Nat × Float × Float :=
  (Array.range l.size).foldl (init := (0, 0, 1 / 0)) fun best i =>
    let g := l[i]!; let t := g.near p; let d := (g.at_ t - p).len
    if d < best.2.2 then (i, t, d) else best

/-- How long the path is before each stretch, and all of it. -/
def before (l : Array Stretch) : Array Float := l.foldl (fun s g => s.push (s.back! + g.length)) #[0]

/-- Refuses a pipe of the radius `r` that crosses itself: where the path bends more tightly than that, or where two parts of it that are
further than half a turn of such a bend apart along it come closer to each other than twice the radius. A path that bends no more
tightly keeps nearer parts apart. -/
def checkRoom (l : Array Stretch) (closed : Bool) (r : Float) (radius : Surd) : Res Unit := do
  let tight := l.filterMap (·.tightest)
  let least := tight.foldl (fun (m : Float × Pt) x => if x.1 < m.1 then x else m) (1 / 0, ⟨0, 0, 0⟩)
  if least.1 ≤ r * (1 + Tol.way) then
    refuse .invalid s!"a pipe of radius {said r} on a path that bends with the radius {said least.1} at {saidAt least.2}: it would cross \
      itself there. A pipe of a radius below {said least.1} fits, or a bend larger than {said r true}" [.number radius]
  let s := before l; let all := s.back!
  let n := min 4000 ((4 * all / r).ceil.toUInt64.toNat + 1)
  let place := fun (x : Float) =>
    let i := ((Array.range l.size).foldl (fun m i => if s[i]! ≤ x then i else m) 0)
    let g := l[i]!; g.at_ (clamped ((x - s[i]!) / g.length))
  let spots := (Array.range (n + 1)).map fun i => place (all * i.real / n.real)
  let step := all / n.real
  let apart := fun (x y : Float) => let d := (x - y).abs; if closed then min d (all - d) else d
  let found := ((Array.range (n + 1)).map fun i => Task.spawn fun _ => Id.run do
    let mut best := (2 * r + 2 * step, n + 1)
    for j in [i + 1:n + 1] do
      if apart (step * i.real) (step * j.real) > pi * r then
        let d := (spots[i]! - spots[j]!).len
        if d < best.1 then best := (d, j)
    return best).map Task.get
  -- The least distance of all, so that the radius named fits everywhere.
  let mut closest : Float × Pt := (1 / 0, ⟨0, 0, 0⟩)
  for i in [0:n + 1] do
    let (_, j) := found[i]!
    if j ≤ n then
      -- The two places are moved to where they are closest, each a little at a time.
      let mut x := step * i.real; let mut y := step * j.real; let mut by_ := step / 2
      for _ in [0:24] do
        for (dx, dy) in [(by_, 0.0), (-by_, 0), (0, by_), (0, -by_)] do
          let (u, v) := (max 0 (min all (x + dx)), max 0 (min all (y + dy)))
          if (place u - place v).len < (place x - place y).len && apart u v > pi * r then x := u; y := v
        by_ := by_ / 2
      let d := (place x - place y).len
      if d < closest.1 then closest := (d, place x)
  if closest.1 ≤ 2 * r * (1 + Tol.way) then
    refuse .invalid s!"a pipe of radius {said r} on a path of which two parts come within {said closest.1} of each other, at \
      {saidAt closest.2}: it would cross itself there. A pipe of a radius below {said (min (closest.1 / 2) least.1)} fits" [.number radius]

/-- The surfaces about a path at the distance `r`, two for each stretch, with borders that run on from one stretch to the next, and the circles in
which they begin and end, each in two halves. -/
def around (l : Array Stretch) (closed : Bool) (r : Float) : Array Skin × Array Net.Path × Array Net.Path := Id.run do
  let first := (Frame.along (l[0]!.at_ 0) (l[0]!.way 0)).x
  -- A direction across the path that goes along with it.
  let carry := fun (g : Stretch) (x : Pt) (t : Float) => match g.kind with
    | .straight => x
    | .round _ z _ =>
      let (v, w) := (g.way 0, g.way t); let turn := Float.atan2 ((v.cross w).dot z) (v.dot w)
      Net.Motion.turn ⟨0, 0, 0⟩ z turn x
    | .free => let w := g.way t; (x - w.smul (x.dot w)).unit
  let mut starts := #[first]
  for g in l do
    let w := g.way 1; let x := carry g starts.back! 1
    starts := starts.push (x - w.smul (x.dot w)).unit
  -- Around a closed path it comes back turned. We turn the borders the rest of the way, evenly.
  let w := l[0]!.way 0; let last := starts.back!
  let rest := if closed then Float.atan2 ((last.cross first).dot w) (last.dot first) else 0
  let s := before l; let all := s.back!
  let on := fun (i : Nat) (t w : Float) =>
    let g := l[i]!; let z := g.way t; let x := carry g starts[i]! t
    let a := w + rest * (s[i]! + g.length * t) / all
    g.at_ t + x.smul (r * a.cos) + (z.cross x).smul (r * a.sin)
  let skins := (Array.range l.size).flatMap fun i => (Array.range 2).map fun half =>
    let g := l[i]!
    let form : Net.Form := match g.kind with
      | .straight => .cyl (g.at_ 0) (g.way 0) r
      | .round o z R => .ring o z R r
      | .free => .spline
    (⟨fun u v => on i v (pi * (half.real + u)), form⟩ : Skin)
  let rim := fun (i : Nat) (t : Float) => (Array.range 2).map fun half => ((fun u => on i t (pi * (half.real + u))) : Net.Path)
  return (skins, rim 0 0, rim (l.size - 1) 1)

/-! ### Threads -/

/-- The profile of a thread over one pitch in floating point: the radius of the crest and of the root, half the width of the crest, and how far a
flank goes along the axis. -/
structure Profile where
  crest : Float
  root : Float
  half : Float
  flank : Float
  pitch : Float

/-- The corners of the profile, as radius and height, from the crest at the height 0 on. -/
def Profile.corners (p : Profile) : Array Pt :=
  #[⟨p.crest, -p.half, 0⟩, ⟨p.crest, p.half, 0⟩, ⟨p.root, p.half + p.flank, 0⟩, ⟨p.root, p.pitch - p.half - p.flank, 0⟩, ⟨p.crest, p.pitch - p.half, 0⟩]

/-- The profile of a thread, or why there is none. -/
def profile (diameter pitch length : Surd) (side : Side) (clearance depth : Surd) : Res Profile := do
  for (x, what) in [(diameter, "diameter"), (pitch, "pitch"), (length, "length")] do
    if x.sign ≤ 0 then refuse .invalid s!"a thread whose {what} is {x}" [.number x]
  for (x, what) in [(clearance, "clearance"), (depth, "depth")] do
    if x.sign < 0 then refuse .invalid s!"a thread whose {what} is {x}" [.number x]
  let p := pitch.float; let root3 := (3 : Float).sqrt
  let r := diameter.float / 2 + (if side == .inside then 1 else -1) * clearance.float
  let deep := if depth.isZero then 5 / 16 * root3 * p else depth.float
  let flank := deep / root3
  if 2 * flank ≥ 7 / 8 * p then
    refuse .invalid s!"a thread of the depth {depth} and the pitch {pitch}: its turns would cross each other. A pitch above {said (16 / 7 * flank) true} \
      leaves room, or a depth below {said (7 / 16 * root3 * p)}" [.number pitch, .number depth]
  if deep ≥ r then
    let fits := if depth.isZero then s!"a pitch below {said (r * 16 / (5 * root3))}" else s!"a depth below {said r}"
    refuse .invalid s!"a thread of the diameter {diameter} and the pitch {pitch}: it is cut to its axis. It takes {fits}" [.number diameter, .number pitch]
  return ⟨r, r - deep, p / 16, flank, p⟩

/-- The most turns that a thread may have. -/
def mostTurns : Nat := 60

def threadSheets (p : Profile) (length : Float) (hand : Hand) (side : Side) (f : Frame) : Res (Array (String × Skin)) := do
  if length > mostTurns.real * p.pitch then
    refuse .unsupported s!"a thread of {said (length / p.pitch)} turns; at most {mostTurns} are drawn"
  let c := p.corners
  let rise := if hand == .right then p.pitch else -p.pitch
  -- No patch goes round a whole turn, where it would meet itself.
  let n := max 1 (length / (7 / 8 * p.pitch)).ceil.toUInt64.toNat
  let on := fun (q : Pt) (h : Float) => let a := (h - q.y) * (2 * pi / rise); f.at_ (q.x * a.cos) (q.x * a.sin) h
  let names := if side == .outside then #["crest", "flank", "root", "flank"] else #["root", "flank", "crest", "flank"]
  let walls := (Array.range n).flatMap fun i => (Array.range 4).map fun k =>
    let form : Net.Form := if k % 2 == 0 then .cyl f.o f.z c[k]!.x else .spline
    (names[k]!, (⟨fun u v => on ((c[k]!).mix c[k + 1]! u) (length * (i.real + v) / n.real), form⟩ : Skin))
  let ends := #[("start", 0.0), ("end", length)].flatMap fun (name, h) => (Array.range 4).map fun k =>
    (name, Net.ruled (fun _ => f.at_ 0 0 h) (fun u => on ((c[k]!).mix c[k + 1]! u) h) (.plane (f.at_ 0 0 h) f.z))
  return walls ++ ends

/-- About how far a point of the frame of a thread is outside it. -/
def threadSide (p : Profile) (length : Float) (hand : Hand) (q : Pt) : Float :=
  let rise := if hand == .right then p.pitch else -p.pitch
  let r := (q.x * q.x + q.y * q.y).sqrt
  let z := q.z - rise * Float.atan2 q.y q.x / (2 * pi)
  -- The height within the pitch about the crest. The profile is the same above it as below.
  let z := (z - p.pitch * (z / p.pitch).round).abs
  let edge := if z ≤ p.half then p.crest else if z ≥ p.half + p.flank then p.root
    else p.crest + (p.root - p.crest) * (z - p.half) / p.flank
  -- Square to a flank a point is half as far away as along the radius.
  let c := p.pitch / (2 * pi)
  let share := 1 / 2 * p.root / (p.root * p.root + c * c).sqrt
  max (share * (r - edge)) (max (-q.z) (q.z - length))

/-! ### Outlines -/

/-- The pieces of the smooth closed outline through points, or why they make none. -/
def outline (points : List P2) : Res (Array Piece) := do
  let p := (points.map fun (x, y) => (⟨x.float, y.float, 0⟩ : Pt)).toArray
  checkPoints "a smooth outline" p 3 true
  let l := smooth p true
  -- Where the outline crosses itself, two chords of it do, looked at closely enough.
  let n := 16
  let q := l.flatMap fun b => (Array.range n).map fun i => b.at_ (i.real / n.real)
  let m := q.size
  let turn := fun (a b c : Pt) => ((b - a).cross (c - a)).z
  let hits := ((Array.range m).map fun i => Task.spawn fun _ => (Array.range m).find? fun j =>
    let (a, b, c, d) := (q[i]!, q[(i + 1) % m]!, q[j]!, q[(j + 1) % m]!)
    i + 1 < j && (j + 1) % m != i && (turn a b c > 0) != (turn a b d > 0) && (turn c d a > 0) != (turn c d b > 0)).map Task.get
  if let some i := hits.findIdx? Option.isSome then
    refuse .invalid s!"a smooth outline that crosses itself near ({said q[i]!.x}, {said q[i]!.y}). Its points have to go round it once, in order"
  return l

/-- The region within an outline. Its pieces are cut where `y` turns back, since the region is told by the ends of short stretches, and
one that goes up and down again between its ends would be passed over. -/
def region (l : Array Piece) : Net.Row :=
  Net.Row.of <| l.flatMap fun b =>
    -- The rate of `y` as a polynomial, `c + d t + e t²`.
    let rate := fun (i : Nat) => (b[i + 1]!).y - (b[i]!).y
    let c := rate 0; let d := (rate 1 - c) * 2; let e := c - rate 1 * 2 + rate 2
    let k := (d * d - c * e * 4).sqrt
    let m := if d < 0 then (k - d) / 2 else -(d + k) / 2
    let turns : Array Float := (#[c / m, m / e].filter fun t => 0 < t && t < 1).qsort (· < ·)
    let ends : Array Float := #[0.0] ++ turns ++ #[1]
    (Array.range (ends.size - 1)).map fun i =>
      let (lo, hi) := (ends[i]!, ends[i + 1]!)
      fun t => b.at_ (if t == 1 then hi else lo + (hi - lo) * t)

/-- The box about an outline. -/
def boxOf (l : Array Piece) : Pt × Pt :=
  let q := l.flatMap fun b => (Array.range 65).map fun i => b.at_ (i.real / 64)
  (q.foldl lower q[0]!, q.foldl upper q[0]!)

/-- `checkAxis l` refuses an outline that comes to the y axis. -/
def checkAxis (l : Array Piece) : Res Unit := do
  let (lo, hi) := boxOf l
  if lo.x ≤ Tol.corner * (hi - lo).len then
    refuse .invalid s!"a smooth outline that comes to the axis it is revolved about, x = {said lo.x} at the least. Moved by more than {said (-lo.x) true} away from it, it can be revolved"

/-! ### Shapes -/

/-- The surfaces of the shape `a` in the frame `f`, each with the name of its face, how far about a point is outside of it, and whether the surfaces are its
whole boundary and no more. -/
def sheets (a : Approx) (f : Frame) : Res (Array (String × Skin) × (Pt → Float) × Bool) := do
  match a with
  | .threadOf diameter pitch length hand side clearance depth =>
    let p ← profile diameter pitch length side clearance depth
    let long := length.float
    return (← threadSheets p long hand side f, fun q => threadSide p long hand (f.back q), true)
  | .pipeOf path radius wall =>
    let r := radius.float; let w := wall.float
    if radius.sign ≤ 0 then refuse .invalid s!"a pipe whose radius is {radius}" [.number radius]
    if wall.sign < 0 then refuse .invalid s!"a pipe whose wall is {wall} thick" [.number wall]
    if (radius - wall).sign ≤ 0 then
      refuse .invalid s!"a pipe of the radius {radius} whose wall is {wall} thick: it leaves no bore. A wall below {radius} does, and 0 is for none" [.number wall]
    let (l, closed) ← path.stretches
    checkRoom l closed r radius
    let put := fun (s : Skin) => (⟨fun u v => f.put (s.at_ u v), s.form.map f.put⟩ : Skin)
    let (outer, first, last) := around l closed r
    let bore := if wall.isZero then none else some (around l closed (r - w))
    let mut out := outer.map fun s => ("outside", put s)
    if let some (inner, _) := bore then out := out ++ inner.map fun s => ("inside", put s)
    if !closed then
      for (name, rim, own, p, z) in [("start", first, bore.map (·.2.1), l[0]!.at_ 0, l[0]!.way 0), ("end", last, bore.map (·.2.2), l.back!.at_ 1, l.back!.way 1)] do
        let within := own.getD (rim.map fun _ => fun _ => p)
        out := out ++ rim.zipWith (fun g h => (name, put (Net.ruled h g (.plane p z)))) within
    let s := before l; let all := s.back!
    let side := fun (q : Pt) =>
      let q := f.back q; let (i, t, d) := nearest l q; let g := l[i]!
      let wall := fun (d : Float) => if bore.isSome then max (d - r) (r - w - d) else d - r
      if closed then wall d else
        -- Beyond an end its disc is the nearest part of the pipe.
        let past := if i == 0 && t == 0 then (g.at_ 0 - q).dot (g.way 0) else if i + 1 == l.size && t == 1 then (q - g.at_ 1).dot (g.way 1) else 0
        if past > 0 then max past (wall ((d * d - past * past) |> max 0).sqrt) else
          let along := s[i]! + g.length * t
          max (wall d) (-(min along (all - along)))
    -- A closed pipe with a bore has two surfaces that do not touch. Only the side tells that one of them is around the other.
    return (out, side, !(closed && bore.isSome))
  | .extrudedOf points lo hi =>
    if (hi - lo).sign ≤ 0 then refuse .invalid s!"a smooth outline extruded from {lo} to {hi}" [.number lo, .number hi]
    let l ← outline points
    let (lo, hi) := (lo.float, hi.float)
    let up := f.z.smul (hi - lo)
    let walls := l.map fun b =>
      let g : Net.Path := fun t => let p := b.at_ t; f.at_ p.x p.y lo
      ("wall", Net.ruled g fun t => g t + up)
    let (a, b) := boxOf l; let m := (a + b).smul (1 / 2); let half := (b - a).smul (9 / 16)
    let ends := #[("bottom", lo), ("top", hi)].map fun (name, h) => (name, Net.flat (f.at_ m.x m.y h) (f.x.smul half.x) (f.y.smul half.y))
    let row := region l
    return (walls ++ ends, fun q => let q := f.back q; max (row.far ⟨q.x, q.y, 0⟩) (max (lo - q.z) (q.z - hi)), false)
  | .revolvedOf points degrees =>
    if degrees ≤ 0 || degrees > 360 then refuse .invalid s!"a smooth outline revolved by {degrees} degrees; more than 0 and at most 360 can be" [.number degrees]
    let l ← outline points
    checkAxis l
    let whole := degrees == 360
    let turn := Rat.float degrees * pi / 180
    let n := if whole then 2 else (turn / (7 / 8 * pi)).ceil.toUInt64.toNat
    let on := fun (p : Pt) (w : Float) => f.at_ (p.x * w.cos) p.y (-(p.x * w.sin))
    let walls := l.flatMap fun b => (Array.range n).map fun i =>
      ("wall", (⟨fun u v => on (b.at_ u) (turn * (i.real + v) / n.real), .spline⟩ : Skin))
    let (a, b) := boxOf l
    -- An end does not come to the axis, beyond which the other one can lie in the same plane.
    let more := min (b.x - a.x) a.x / 16; let up := (b.y - a.y) / 16
    let m := (a + b).smul (1 / 2)
    let ends := if whole then #[] else #[("start", 0.0), ("end", turn)].map fun (name, w) =>
      let x := on ⟨1, 0, 0⟩ w - f.o
      (name, Net.flat (on m w) (x.smul ((b.x - a.x) / 2 + more)) (f.y.smul ((b.y - a.y) / 2 + up)))
    let row := region l
    return (walls ++ ends, fun q =>
      let q := f.back q; let r := (q.x * q.x + q.z * q.z).sqrt; let d := row.far ⟨r, q.y, 0⟩
      if whole then d else
        let w := Float.atan2 (-q.z) q.x; let w := if w < 0 then w + 2 * pi else w
        -- How far a point is past the nearer end, or within both.
        let off := if w ≤ turn then -(min w (turn - w)) else min (w - turn) (2 * pi - w)
        max d (r * (if off.abs < 1 then off.sin else off)), whole)

/-- The shape as a solid with surfaces of any kind. -/
def shape (a : Approx) (f : Frame := {}) : Res Shape := do
  let (l, side, whole) ← a.sheets f
  return { skins := l.map (·.2), side, plain := whole }

/-- The volume of the shape by a formula that uses none of its surfaces. -/
def formula (a : Approx) : Res Float := do
  match a with
  | .threadOf diameter pitch length _ side clearance depth =>
    let p ← profile diameter pitch length side clearance depth
    let (r, k) := (p.crest, p.root)
    let floor := p.pitch - 2 * p.half - 2 * p.flank
    return pi * length.float / p.pitch * (2 * p.half * r * r + floor * k * k + 2 * p.flank * (r * r + r * k + k * k) / 3)
  | .pipeOf path radius wall =>
    let (l, _) ← path.stretches
    let r := radius.float; let k := r - wall.float
    return pi * (if wall.isZero then r * r else r * r - k * k) * (before l).back!
  | .extrudedOf points lo hi =>
    let l ← outline points
    return (l.foldl (fun s b => s + integral fun t => (b.at_ t).x * (b.rate t).y) 0).abs * (hi - lo).float
  | .revolvedOf points degrees =>
    let l ← outline points
    return (l.foldl (fun s b => s + integral fun t => let p := b.at_ t; p.x * p.x / 2 * (b.rate t).y) 0).abs * (Rat.float degrees * pi / 180)

end LeanKernel.Approx
