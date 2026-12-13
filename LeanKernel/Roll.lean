/-
A ball rolled between two sheets, touching both.

Its centre goes along the curve where the two, each moved out by the ball's radius, cross: that is
found as any crossing is. What the ball draws there is round its centre's way from the one place it
touches to the other, so each sheet of the round is that arc carried along the curve.

The round fills a corner, or is cut from an edge: either way what changes is the part of space
between the ball and the corner, which a place is told to be in by the nearest place of the curve.
-/
import LeanKernel.Sweep
namespace LeanKernel.Net
open scoped FloatConst

/-- A sheet over some more of its numbers to each side. -/
def Skin.wider (s : Skin) (k : Float) : Skin :=
  ⟨fun u v => s.at_ (-k + (1 + 2 * k) * u) (-k + (1 + 2 * k) * v), s.form⟩

/-- Part way round from one way to another, both of length one. (By the half angle, which is as good for a small one.) -/
def turnTo (x y : Pt) (t : Float) : Pt :=
  let w := 2 * Float.atan2 (x - y).len (x + y).len
  if w < 1e-12 then x else x.smul ((w * (1 - t)).sin / w.sin) + y.smul ((w * t).sin / w.sin)

/-- What a ball of radius `r` draws along a curve, from one way square to it round to another. -/
def rolled (f : Path) (a b : Path) (r : Float) : Skin := ⟨fun u v => f u + (turnTo (a u) (b u) v).smul r, .spline⟩

/-- The way of a ball's centre, and the ways from it to the two places it touches. -/
structure Spine where
  path : Path
  a : Path
  b : Path
  r : Float
instance : Inhabited Spine := ⟨⟨fun _ => default, fun _ => default, fun _ => default, 0⟩⟩

/-- A crossing as curves smooth in their numbers: cut where it has turned far from the way it set
out, each part goes evenly along the line between its ends. -/
def Strand.evenly (s : Strand) (a b : Skin) (size : Float) : Array (Float → Array Float) := Id.run do
  let l := s.knots
  let mut out := #[]
  let mut i := 0
  for _ in [0:l.size] do
    if i + 1 ≥ l.size then break
    let p := (l[i]!).p
    let first := ((l[i + 1]!).p - p).unit
    let mut j := i + 1
    for _ in [0:l.size] do
      if j + 1 ≥ l.size || ((l[j + 1]!).p - (l[j]!).p).unit.dot first < 0.6 then break
      j := j + 1
    if j + 4 ≥ l.size && (Array.range (l.size - 1 - j)).all fun k => ((l[j + k + 1]!).p - (l[j + k]!).p).unit.dot first > 0.4 then j := l.size - 1
    let part := l.extract i (j + 1)
    let span := (part.back!).p - p
    let d := span.unit; let len := span.len
    let far := part.map fun x => (x.p - p).dot d
    out := out.push fun (t : Float) => Id.run do
      if t ≤ 0 then return (part[0]!).par
      if t ≥ 1 then return (part.back!).par
      let c := t * len
      let k := Id.run do
        for k in [1:part.size] do if far[k]! ≥ c then return k
        return part.size - 1
      let x := part[k - 1]!; let y := part[k]!
      let m := (c - far[k - 1]!) / (far[k]! - far[k - 1]!)
      let z := x.par.zipWith (fun s e => s + m * (e - s)) y.par
      -- (As near as it comes: on a sheet much narrower than the body, what it is moved by is known less
      -- closely, and a place given up for that would lie off its neighbours along the curve.)
      return (onBoth a b z (p + d.smul c) d 0.5 (size * 1e-9)).getD z
    i := j
  return out

/-- The ways of a ball of radius `r` that touches two sheets, each on the side it is moved to: along
its normal, or against it where `da` or `db` is below zero. -/
def spines (a b : Skin) (da db : Float) (r : Float) : Array Spine :=
  let a' := a.moved (if da > 0 then r else -r); let b' := b.moved (if db > 0 then r else -r)
  let ga := a'.grid 1e300; let gb := b'.grid 1e300
  let size := ((upper ga.hi gb.hi) - (lower ga.lo gb.lo)).len / 1.7320508
  let ga := a'.grid (size / 16); let gb := b'.grid (size / 16)
  (shared a' b' ga gb size).flatMap fun s =>
    (s.evenly a' b' size).map fun f =>
      let c := tabled (fun t => let x := f t; a'.at_ x[0]! x[1]!) (size * 1e-11)
      let p := tabled (fun t => let x := f t; (a.at_ x[0]! x[1]! - a'.at_ x[0]! x[1]!).unit) 1e-11
      let q := tabled (fun t => let x := f t; (b.at_ x[2]! x[3]! - b'.at_ x[2]! x[3]!).unit) 1e-11
      ⟨c.at_, p.at_, q.at_, r⟩

/-- Those of every sheet of one row with every sheet of another that come near each other, each sheet
with the side it is moved to. -/
def spinesAll (a b : Array (Skin × Float)) (r : Float) : Array Spine :=
  let prep := fun (l : Array (Skin × Float)) => (l.map fun (s, d) => Task.spawn fun _ =>
    let g := (s.moved (if d > 0 then r else -r)).grid 1e300; (s, d, g.lo, g.hi)).map Task.get
  let a := prep a; let b := prep b
  (a.flatMap fun (s, d, lo, hi) => b.filterMap fun (t, e, lo', hi') =>
    if meets lo hi lo' hi' then some (Task.spawn fun _ => spines s t d e r) else none).flatMap Task.get

/-- Those of a ball outside two bodies that touches both, as fills the corner between them; or inside
both, as rounds the edge they share: the ones whose middle is to be had. -/
def ways (a b : Shape) (r : Float) (fill : Bool) (have_ : Pt → Bool := fun _ => true) : Array Spine := Id.run do
  let signs := fun (s : Shape) => s.skins.map fun k => if k.looksOut s.side (r * 1e-4) == fill then 1.0 else -1.0
  let sa := signs a; let sb := signs b
  let jobs := (Array.range a.skins.size).flatMap fun i => (Array.range b.skins.size).map fun j =>
    Task.spawn fun _ => spines a.skins[i]! b.skins[j]! sa[i]! sb[j]! r
  return (jobs.flatMap Task.get).filter fun s => have_ (s.path 0.5)

def Spine.sheet (s : Spine) : Skin := rolled s.path s.a s.b s.r

/-- One from a number on it to another. -/
def Spine.part (s : Spine) (a b : Float) : Spine :=
  let f := fun (g : Path) (t : Float) => g (a + (b - a) * t)
  ⟨f s.path, f s.a, f s.b, s.r⟩

/-- Whether the ball, outside two bodies, touches both at a place of its way: past each foot is the
body, before it is not. -/
def Spine.touches (s : Spine) (a b : Pt → Float) (t : Float) : Bool :=
  let c := s.path t; let h := s.r * 1e-6
  let on := fun (side : Pt → Float) (w : Pt) => side (c + w.smul (s.r + h)) < 0 && side (c + w.smul (s.r - h)) > 0
  on a (s.a t) && on b (s.b t)

/-- The ways of a ball that rolls on from sheet to sheet where they lie smooth beside each other.
Each was found on the whole of a sheet, also where the body has another there. One ends at the border of its
sheet, and the ball there is on the next sheet's way too: that is cut there, and of the parts
those stay on which the ball touches both bodies. -/
def rolling (l : Array Spine) (a b : Pt → Float) : Array Spine := Id.run do
  if l.isEmpty then return l
  let ends := l.flatMap fun s => #[s.path 0, s.path 1]
  let size := (ends.foldl upper ends[0]! - ends.foldl lower ends[0]!).len + l[0]!.r
  let near := size * 1e-8; let n := 32
  let jobs := l.map fun s => Task.spawn fun _ => Id.run do
    let places := (Array.range (n + 1)).map fun i => s.path (i.real / n.real)
    let step := (Array.range n).foldl (fun m i => max m (places[i + 1]! - places[i]!).len) 0
    let mut cuts := #[0.0, 1]
    for e in ends do
      let mut d := 1e300; let mut j := 0
      for i in [0:n + 1] do
        let x := (places[i]! - e).len
        if x < d then d := x; j := i
      if d > step then continue
      let t := nearest s.path e (j.real / n.real); let p := s.path t
      if (p - e).len < near && cuts.all fun c => (s.path c - p).len > near then cuts := cuts.push t
    let at_ := cuts.qsort (· < ·)
    return (Array.range (at_.size - 1)).filterMap fun i =>
      let q := if at_.size = 2 then s else s.part at_[i]! at_[i + 1]!
      if q.touches a b 0.5 then some q else none
  return jobs.flatMap Task.get

/-- Below zero in what is between the ball and the corner, no further than `reach` from its centre;
where a curve goes on past what it rounds, `real` tells by the place on it. -/
def wedge (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Pt → Float :=
  let n := 24
  let places := l.map fun s => (Array.range (n + 1)).map fun i => s.path (i.real / n.real)
  -- (What each lies within, with all it can reach.)
  let boxes := places.map fun q =>
    let step := (Array.range n).foldl (fun m i => max m (q[i + 1]! - q[i]!).len) 0 + reach
    let g : Pt := ⟨step, step, step⟩
    (q.foldl lower q[0]! - g, q.foldl upper q[0]! + g)
  let lo := places.foldl (fun m q => q.foldl lower m) places[0]![0]!
  let hi := places.foldl (fun m q => q.foldl upper m) places[0]![0]!
  fun p => Id.run do
    let away := (p - ⟨max lo.x (min hi.x p.x), max lo.y (min hi.y p.y), max lo.z (min hi.z p.z)⟩).len
    if away > 2 * reach then return away - reach
    -- Between the ball at a place of one and the corner.
    let from_ := fun (k : Nat) (t : Float) =>
      let s := l[k]!
      let w := p - s.path t; let e := w.len; let x := s.a t; let y := s.b t
      -- How much of each way it goes.
      let c := x.dot y; let k := 1 / (1 - c * c + 1e-300)
      let u := (w.dot x - c * w.dot y) * k; let v := (w.dot y - c * w.dot x) * k
      let o := max (max (s.r - e) (e - reach)) (max (-u) (-v))
      if o < 0 && !real s t then -o else o
    let mut best := 1e300; let mut at_ := (0, 0.0)
    let mut out := 1e300
    for k in [0:l.size] do
      let (a, b) := boxes[k]!
      if !meets p p a b then continue
      let q := places[k]!
      let mut d := 1e300; let mut j := 0
      for i in [0:n + 1] do
        let e := (q[i]! - p).len
        if e < d then d := e; j := i
      let wide := (q[min n (j + 1)]! - q[j]!).len + (q[j]! - q[j - 1]!).len
      if d > reach + wide && d > best + wide then continue
      let t := nearest l[k]!.path p (j.real / n.real)
      let e := (l[k]!.path t - p).len
      if e < best then best := e; at_ := (k, t)
      -- (Each has what is beside it, and the nearest what is past its ends too.)
      if t > 0 && t < 1 && e < reach then out := min out (from_ k t)
    if best > reach then return min (best - reach) reach
    return min out (from_ at_.1 at_.2)

/-- A corner filled by the ball, or an edge cut to it. -/
def Shape.filled (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  ⟨s.skins ++ l.map Spine.sheet, fun p => min (s.side p) (w p), false⟩
def Shape.rounded (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  ⟨s.skins ++ l.map Spine.sheet, fun p => max (s.side p) (-(w p)), false⟩

/-- The ball's own sheet where it touches three at once, between the ways from its centre to them. -/
def ballPatch (c x y z : Pt) (r : Float) : Skin :=
  ⟨fun u v => c + (turnTo (turnTo x y u) z v).smul r, .ball c r⟩

/-- A corner where three rounded edges meet, cut to the ball that touches all three faces. -/
def Shape.ballCorner (s : Shape) (c x y z : Pt) (r reach : Float) : Shape :=
  let det := x.dot (y.cross z)
  ⟨s.skins.push (ballPatch c x y z r), fun p =>
    let w := p - c
    -- How much of each way it goes: all of them, past the ball.
    let a := w.dot (y.cross z) / det; let b := w.dot (z.cross x) / det; let g := w.dot (x.cross y) / det
    let cut := min (min (min a b) g) (min (w.len - r) (reach - w.len))
    max (s.side p) cut, false⟩

/-- The centres of the balls of radius `r` that touch three sheets, each on the side told, from
near a place: with the ways from each to what it touches. -/
def touching (a b d : Skin) (da db dd : Float) (r : Float) (near : Pt) : Option (Pt × Pt × Pt × Pt) :=
  let m := fun (s : Skin) (e : Float) => s.moved (if e > 0 then r else -r)
  let a' := m a da; let b' := m b db; let d' := m d dd
  let from_ := fun (s : Skin) => s.footOut near 0.5 0.5
  let (u, v) := from_ a'; let (k, l) := from_ b'; let (i, j) := from_ d'
  (root (fun x => let p := a'.at_ x[0]! x[1]!; let e := p - b'.at_ x[2]! x[3]!; let f := p - d'.at_ x[4]! x[5]!
    #[e.x, e.y, e.z, f.x, f.y, f.z]) #[u, v, k, l, i, j] 2 (1e-13 * (1 + near.len))).map fun x =>
    let c := a'.at_ x[0]! x[1]!
    (c, (a.at_ x[0]! x[1]! - c).unit, (b.at_ x[2]! x[3]! - c).unit, (d.at_ x[4]! x[5]! - c).unit)

end LeanKernel.Net
