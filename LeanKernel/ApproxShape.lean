import LeanKernel.ApproxRoom
import LeanKernel.Bodies
import LeanKernel.GearPatch
import LeanKernel.LoftBuilt

/-!
# Threads, pipes and smooth outlines in floating point

In this file we make the surfaces of the shapes whose recipes are in `Approx.lean`, and refuse those that would cross
themselves, with the number that would not. All of it is computed in floating point. Nothing here is exact, and nothing is
proved.

A thread is what lies within a radius that depends on the angle and the height through `z - rise · θ / 2π` alone. So every
cross-section of it is the same, turned, and has the area of a revolved profile divided by the pitch. A pipe is a disc or a ring carried along a path
square to it. Where it is nowhere tighter than its radius, its volume is that disc times the length of the path. The volumes of
outlines are integrals along them. The surfaces of gears are those of `Gear.Spec.sheets`, and their volume is `Gear.Spec.volume`. These formulas (`Approx.formula`) use none of the surfaces.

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

/-! ### Pipes -/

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
    | .free _ => let w := g.way t; (x - w.smul (x.dot w)).unit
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
      | .free _ => .spline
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

/-- The most turns that a thread may have. -/
def mostTurns : Nat := 60

/-- The profile of a thread, or why there is none. -/
def profile (diameter pitch length : Surd) (side : Side) (clearance depth : Surd) : Res Profile := do
  for (x, what) in [(diameter, "diameter"), (pitch, "pitch"), (length, "length")] do
    if x.sign ≤ 0 then refuse .invalid s!"a thread whose {what} is {x}" [.number x]
  for (x, what) in [(clearance, "clearance"), (depth, "depth")] do
    if x.sign < 0 then refuse .invalid s!"a thread whose {what} is {x}" [.number x]
  let p := pitch.float; let root3 := (3 : Float).sqrt
  let r := diameter.float / 2 + (if side == .inside then 1 else -1) * clearance.float
  if r ≤ 0 then refuse .invalid s!"a thread of the diameter {diameter} and the clearance {clearance}: nothing is left of it. A clearance below \
    {said (diameter.float / 2)} leaves some" [.number clearance]
  let deep := if depth.isZero then 5 / 16 * root3 * p else depth.float
  let flank := deep / root3
  -- A number is named only where the thread with it is not refused for another reason. The thread may have no more than so many turns.
  let short := length.float / mostTurns.real
  if 2 * flank ≥ 7 / 8 * p then
    let more := if deep < r then s!"A pitch above {said (16 / 7 * flank) true} leaves room, or a" else "A"
    refuse .invalid s!"a thread of the depth {depth} and the pitch {pitch}: its turns would cross each other. \
      {more} depth below {said (min r (7 / 16 * root3 * p))}{if deep < r then "" else " leaves room"}" [.number pitch, .number depth]
  if deep ≥ r then
    let most := r * 16 / (5 * root3)
    let fits := if !depth.isZero then s!"It takes a depth below {said r}"
      else if most > short then s!"It takes a pitch below {said most}"
      else s!"A pitch below {said most} would do, but at this length that is more than {mostTurns} turns"
    refuse .invalid s!"a thread of the diameter {diameter} and the pitch {pitch}: it is cut to its axis. {fits}" [.number diameter, .number pitch]
  return ⟨r, r - deep, p / 16, flank, p⟩

def threadSheets (p : Profile) (length : Float) (hand : Hand) (side : Side) (f : Frame) : Res (Array (String × Skin)) := do
  if length > mostTurns.real * p.pitch then
    refuse .unsupported s!"a thread of {said (length / p.pitch)} turns; at most {mostTurns} are drawn, which are {said (mostTurns.real * p.pitch)} long"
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
    checkRoom path l closed radius wall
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
  | .gearOf g => g.sheets f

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
  | .gearOf g =>
    let some v := g.volume | g.notMade
    return Rat.float v.mid

end LeanKernel.Approx
