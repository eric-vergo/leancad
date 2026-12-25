import LeanKernel.Approx
import LeanKernel.Bodies
import LeanKernel.Carry

/-!
# The middle line of a pipe in floating point

In this file we make smooth curves through points, and the middle line of a pipe as a row of stretches: lines, arcs and pieces of a
spline. A path with a corner is refused. All of it is computed in floating point.

## Main definitions

* `LeanKernel.Approx.smooth`: the cubic spline through points.
* `LeanKernel.Approx.Stretch`: a piece of a path.
* `LeanKernel.Approx.Path.stretches`: a path as its stretches.

## Tags

path, spline, bend, floating point
-/

namespace LeanKernel.Approx

open Net (Pt pi lower upper)
open scoped FloatConst

/-- A point in floating point. -/
def pt (p : P3) : Pt := let p := P3.float p; ⟨p.x, p.y, p.z⟩

/-- How many decimals a number is told with: four, and more where it is so small that they would not have four figures. -/
def digits (x : Float) : Nat := Id.run do
  let mut n := 4
  for _ in [0:300] do
    if x == 0 || x.abs * (10 : Float) ^ n.toFloat ≥ 1000 || x.abs ≥ 0.01 then return n
    n := n + 1
  return n

/-- A number with as many decimals as it is told with, rounded down or up. One that is a number of so many decimals but for the last bits of
a float is that. -/
def rounded (x : Float) (up : Bool := false) : Rat :=
  let one := (10 ^ digits x : Nat)
  let q := floatRat x * one; let near := (q + 1 / 2).floor
  let off := if q < near then near - q else q - near
  (if off ≤ floatRat (Tol.way * x.abs) * one then near else if up then q.ceil else q.floor : Int) / one

/-- A number in a sentence, rounded down or up. -/
def said (x : Float) (up : Bool := false) : String := Iv.decimalOf (rounded x up) (digits x)

/-- A place in a sentence. -/
def saidAt (p : Pt) : String :=
  let say := fun (x : Float) => let t := Iv.decimalOf (floatRat x) 4; if t == "-0.0000" then "0.0000" else t
  s!"({say p.x}, {say p.y}, {say p.z})"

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
  /-- A piece of a spline, over the same parameters. -/
  | free (piece : Piece)

/-- A stretch of a path over the parameters 0 to 1. -/
structure Stretch where
  at_ : Net.Path
  /-- Its direction, of length one. -/
  way : Net.Path
  length : Float
  /-- The most of the path that a unit of the parameter goes along. -/
  speed : Float
  /-- About how far its direction turns, in radians. -/
  turns : Float
  kind : Kind
  /-- The parameter of its point nearest to a point. -/
  near : Pt → Float
  /-- The smallest radius of its bends, and where that is. -/
  tightest : Option (Float × Pt)
instance : Inhabited Stretch := ⟨⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, 1⟩, 0, 0, 0, .straight, fun _ => 0, none⟩⟩

def clamped (t : Float) : Float := max 0 (min 1 t)

def straight (a b : Pt) : Stretch :=
  let d := b - a; let w := d.unit
  ⟨fun t => a.mix b t, fun _ => w, d.len, d.len, 0, .straight, fun p => clamped ((p - a).dot d / d.dot d), none⟩

/-- The arc from `a` about the axis `z` through `o` by the angle `turn`, in stretches of at most a third of a turn. -/
def arc (o z a : Pt) (turn : Float) : Array Stretch :=
  let n := (turn / (2 * pi / 3)).ceil.toUInt64.toNat
  let x := a - o; let y := z.cross x; let r := x.len
  let on := fun (w : Float) => o + x.smul w.cos + y.smul w.sin
  (Array.range n).map fun i =>
    let each := turn / n.real; let first := each * i.real
    ⟨fun t => on (first + each * t), fun t => let w := first + each * t; (y.smul w.cos - x.smul w.sin).unit, each * r, each * r, each, .round o z r,
      fun p =>
        let q := p - o; let w := Float.atan2 (q.dot y) (q.dot x) - (first + each / 2)
        clamped ((w - 2 * pi * (w / (2 * pi)).round) / each + 1 / 2),
      some (r, on first)⟩

/-- The part of a cubic piece between two parameters, as a piece over the parameters 0 to 1. -/
def Piece.part (b : Piece) (lo hi : Float) : Piece :=
  let third := (hi - lo) / 3
  let (p, q) := (b.at_ lo, b.at_ hi)
  #[p, p + (b.rate lo).smul third, q - (b.rate hi).smul third, q]

/-- How far the direction of a piece turns, about. -/
def Piece.turning (b : Piece) : Float :=
  let ways := (Array.range 65).map fun k => (b.rate (k.real / 64)).unit
  (Array.range 64).foldl (fun s k => s + (ways[k + 1]! - ways[k]!).len) 0

/-- A piece of a spline as a stretch. -/
def free (b : Piece) : Stretch :=
  let look := 64
  let spots := (Array.range 33).map fun k => b.at_ (k.real / 32)
  let bend := fun (t : Float) => let d := b.rate t; d.len * d.len * d.len / ((d.cross (b.bend t)).len + Tol.tiny)
  let bends := (Array.range (look + 1)).map fun k => bend (k.real / look.real)
  let worst := ((Array.range (look + 1)).foldl (fun m k => if bends[k]! < bends[m]! then k else m) 0).real / look.real
  -- The tightest of these places is moved to where the path is tightest, a little at a time.
  let worst := (Array.range 30).foldl (init := worst) fun t k =>
    #[t - 1 / look.real / k.real.exp2, t + 1 / look.real / k.real.exp2].foldl (init := t) fun m u =>
      if bend (clamped u) < bend m then clamped u else m
  let near := fun (p : Pt) =>
    let best := (Array.range 33).foldl (fun m k => if (spots[k]! - p).len < (spots[m]! - p).len then k else m) 0
    let t := best.real / 32
    Net.nearestIn b.at_ p t (max 0 (t - 1 / 32)) (min 1 (t + 1 / 32))
  ⟨b.at_, fun t => (b.rate t).unit, integral fun t => (b.rate t).len, (Array.range 3).foldl (fun m k => max m ((b[k + 1]! - b[k]!).smul 3).len) 0,
    b.turning, .free b, near, some (bend worst, b.at_ worst)⟩

/-- A piece of a spline in stretches that each turn by no more than about a unit. -/
def bending (b : Piece) : Array Stretch :=
  let n := b.turning.floor.toUInt64.toNat + 1
  (Array.range n).map fun i => free (b.part (i.real / n.real) ((i.real + 1) / n.real))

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
      -- The largest radius that fits between all of the points.
      let most := (Array.range (p.size - 1)).foldl (fun m i => min m ((p[i + 1]! - p[i]!).len / (backs[i]! + backs[i + 1]!))) (1 / 0)
      let mut l : Array Stretch := #[]
      for i in [0:p.size - 1] do
        let (a, b) := (p[i]!, p[i + 1]!); let d := b - a; let w := d.unit
        let spent := r * (backs[i]! + backs[i + 1]!)
        if spent > d.len * (1 + Tol.way) then
          refuse .invalid s!"a path whose bends of radius {said r} do not fit between {saidAt a} and {saidAt b}: \
            a radius of at most {said most} does" [.number bend]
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

end LeanKernel.Approx
