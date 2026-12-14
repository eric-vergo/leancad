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

/-- With its ends where `tip` has them, if it tells. (What was beside one no further than that was moved goes with it.) -/
def Strand.tipped (s : Strand) (tip : Knot → Option Knot) : Strand := Id.run do
  if s.knots.size < 2 then return s
  let x := s.knots[0]!; let y := s.knots.back!
  let p := tip x; let q := tip y
  if p.isNone && q.isNone then return s
  let x' : Knot := p.getD x; let y' : Knot := q.getD y
  let inner := (s.knots.extract 1 (s.knots.size - 1)).filter fun (k : Knot) =>
    decide ((k.p - x'.p).len > 3 * (x'.p - x.p).len) && decide ((k.p - y'.p).len > 3 * (y'.p - y.p).len)
  return { s with knots := (#[x'] ++ inner).push y' }

/-- The patches of a sheet, fine for its own size. -/
def Skin.spread (s : Skin) : Grid := let g := s.grid 1e300; s.grid ((g.hi - g.lo).len / 1.7320508 / 16)

/-- The curves two sheets share, each smooth in its numbers, with the size of what the two are in. `tip`: for that size, where
one ends if that is known better than by where a border passes a sheet. -/
def crossed (a b : Skin) (ga gb : Grid) (tip : Float → Knot → Option Knot := fun _ _ => none) : Array (Float → Array Float) × Float :=
  if !meets ga.lo ga.hi gb.lo gb.hi then (#[], 0) else
  -- (Nor if no patch of the one comes near one of the other.)
  if !(ga.tree.get.meeting gb.lo gb.hi).any (fun (i : Nat) => let c := ga.cells[i]!; !(gb.tree.get.meeting c.lo c.hi).isEmpty) then (#[], 0) else
  let size := ((upper ga.hi gb.hi) - (lower ga.lo gb.lo)).len / 1.7320508
  ((shared a b ga gb size).flatMap fun s => (s.tipped (tip size)).evenly a b size, size)

/-- Where a ball of radius `r` touches both its sheets at one place, or at two across from each other, if a way of it ends
there: at `k`, as near as a border told. The two its centre is on touch there too, so that how far they are apart tells the
place by no more than the root of how well they are known. Which way the ball's two touching places lie from it tells it as
well as any other is: those are one way there. (Where it ends by a border of a sheet, that has to be on that still.) -/
def lastTouch (a b a' b' : Skin) (r size : Float) (k : Knot) : Option Knot := do
  let way := fun (s s' : Skin) (u v : Float) => ((s.at_ u v - s'.at_ u v).smul (1 / r) : Pt)
  let n := (way a a' k.par[0]! k.par[1]!).unit; let m := (way b b' k.par[2]! k.par[3]!).unit
  guard ((n.cross m).len < 1e-3)
  let same : Float := if n.dot m < 0 then -1 else 1
  let e := n.across; let f := n.cross e
  let x ← root (fun (x : Array Float) =>
    let d := (both a' b' x).smul (1 / size); let w := way a a' x[0]! x[1]! - (way b b' x[2]! x[3]!).smul same
    #[d.dot e, d.dot f, w.dot e, w.dot f]) k.par 1e-2 1e-9
  let p := a'.at_ x[0]! x[1]!
  guard ((p - k.p).len < size * 1e-5 && (both a' b' x).len < held * size)
  guard ((Array.range 4).all fun (i : Nat) => !rim k.par[i]! || (x[i]! - k.par[i]!).abs < 1e-6)
  return { k with p, par := x }

/-- The ways of a ball of radius `r` that touches two sheets `a` and `b`, by those moved to where its centre may be and
their patches. -/
def spinesOf (a b a' b' : Skin) (ga gb : Grid) (r : Float) : Array Spine :=
  let (l, size) := crossed a' b' ga gb (fun (size : Float) (k : Knot) => lastTouch a b a' b' r size k)
  l.map fun f =>
    let t := tabledAll (fun t => let x := f t; let c := a'.at_ x[0]! x[1]!
      #[c, (a.at_ x[0]! x[1]! - c).unit, (b.at_ x[2]! x[3]! - b'.at_ x[2]! x[3]!).unit]) #[size * 1e-11, 1e-11, 1e-11]
    ⟨t[0]!.at_, t[1]!.at_, t[2]!.at_, r⟩

/-- The same, each sheet on the side it is moved to: along its normal, or against it where `da` or `db` is below zero. -/
def spines (a b : Skin) (da db : Float) (r : Float) : Array Spine :=
  let a' := a.moved (if da > 0 then r else -r); let b' := b.moved (if db > 0 then r else -r)
  spinesOf a b a' b' a'.spread b'.spread r

/-- Those of every sheet of one row with every sheet of another that come near each other, each sheet
with the side it is moved to. -/
def spinesAll (a b : Array (Skin × Float)) (r : Float) : Array Spine :=
  let prep := fun (l : Array (Skin × Float)) => (l.map fun (s, d) => Task.spawn fun _ =>
    let m := s.moved (if d > 0 then r else -r); ((s, m, m.spread) : Skin × Skin × Grid)).map Task.get
  let a := prep a; let b := prep b
  (a.flatMap fun ((s, s', g) : Skin × Skin × Grid) => b.filterMap fun ((t, t', h) : Skin × Skin × Grid) =>
    if meets g.lo g.hi h.lo h.hi then some (Task.spawn fun _ => spinesOf s t s' t' g h r) else none).flatMap Task.get

/-- Those of a ball outside two bodies that touches both, as fills the corner between them; or inside
both, as rounds the edge they share: the ones whose middle is to be had. -/
def ways (a b : Shape) (r : Float) (fill : Bool) (have_ : Pt → Bool := fun _ => true) : Array Spine := Id.run do
  let signs := fun (s : Shape) => s.skins.map fun k => if k.looksOut s.side (r * 1e-4) == fill then 1.0 else -1.0
  let sa := signs a; let sb := signs b
  let jobs := (Array.range a.skins.size).flatMap fun i => (Array.range b.skins.size).map fun j =>
    Task.spawn fun _ => spines a.skins[i]! b.skins[j]! sa[i]! sb[j]! r
  return (jobs.flatMap Task.get).filter fun s => have_ (s.path 0.5)

/-- The ways of a ball of radius `r` that touches one sheet and leans on the edge two others share, as where it rolls off
the end of one of them: each of the three with the side of it the ball is on, and the patches of those two. It leans there
as long as its centre lies from the edge between the ways square to those two. Where it no longer does it touches one of
them, and goes on as `spines` has it. -/
def leaning (s x y : Skin × Float) (gx gy : Grid) (r : Float) : Array Spine := Id.run do
  let a : Skin := s.1; let a' : Skin := a.moved (if s.2 > 0 then r else -r)
  let square := fun (k : Skin × Float) (u v : Float) => ((k.1.normal u v).unit.smul (if k.2 > 0 then 1 else -1) : Pt)
  let (l, size) := crossed x.1 y.1 gx gy
  let n := 64
  let mut out : Array Spine := #[]
  for f in l do
    -- At a number of the edge: its place, the first sheet's numbers where the ball touches that, and how far it is from where
    -- it ends, below zero past it.
    let at_ : Float → Option (Pt × Array Float × Float) := fun t => do
      let z := f t; let q := x.1.at_ z[0]! z[1]!
      let i := square x z[0]! z[1]!; let j := square y z[2]! z[3]!
      let way := (i.cross j).unit; let (u, v) := a'.footOut (q + (i + j).unit.smul r) 0.5 0.5
      let w : Array Float ← root (fun (w : Array Float) => let d := a'.at_ w[0]! w[1]! - q; #[d.len - r, d.dot way]) #[u, v] 0.5 (size * 2e-12)
      let d := (a'.at_ w[0]! w[1]! - q).smul (1 / r); let k := i.dot j
      let in_ := fun (c : Float) => min c (1 - c)
      let within : Float := min (in_ w[0]!) (in_ w[1]!)
      return (q, w, min within (min (d.dot i - k * d.dot j) (d.dot j - k * d.dot i)))
    let leans := fun (t : Float) => match at_ t with | some (_, _, far) => decide (far > 0) | none => false
    let told := (Array.range (n + 1)).map fun i => leans (i.real / n.real)
    -- Where it ends, between a number where it leans and one where it does not.
    let last := fun (i j : Nat) => Id.run do
      let mut a := i.real / n.real; let mut b := j.real / n.real
      for _ in [0:50] do
        let m := (a + b) / 2
        if leans m then a := m else b := m
      return a
    let mut i := 0
    for j in [0:n + 1] do
      if !told[j]! then
        i := j + 1
        continue
      if j < n && told[j + 1]! then continue
      let from_ := if i = 0 then 0.0 else last i (i - 1); let to := if j = n then 1.0 else last j (j + 1)
      if to - from_ < 1e-9 then continue
      let t := tabledAll (fun t => let (q, w, _) := (at_ (from_ + (to - from_) * t)).getD default; let c := a'.at_ w[0]! w[1]!
        #[c, (a.at_ w[0]! w[1]! - c).unit, (q - c).unit]) #[size * 1e-11, 1e-11, 1e-11]
      out := out.push ⟨t[0]!.at_, t[1]!.at_, t[2]!.at_, r⟩
  return out

def leaningAll (s x y : Array (Skin × Float)) (r : Float) : Array Spine :=
  let prep := fun (l : Array (Skin × Float)) => (l.map fun (k : Skin × Float) => Task.spawn fun _ => ((k, k.1.spread) : (Skin × Float) × Grid)).map Task.get
  let x := prep x; let y := prep y
  (s.flatMap fun (a : Skin × Float) => x.flatMap fun ((b, g) : (Skin × Float) × Grid) => y.filterMap fun ((c, h) : (Skin × Float) × Grid) =>
    if meets g.lo g.hi h.lo h.hi then some (Task.spawn fun _ => leaning a b c g h r) else none).flatMap Task.get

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

/-- What is between the ball and the corner along some of its ways, no further than `reach` from its centre; where a
curve goes on past what it rounds, `real` tells by the place on it. With places on each way and what it lies within, held
here: a function of a place that had them in itself would work them all out at every place it is asked about. -/
structure Wedge where
  l : Array Spine
  reach : Float
  real : Spine → Float → Bool
  places : Array (Array Pt)
  boxes : Boxes
  lo : Pt
  hi : Pt

def wedge (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Wedge :=
  let n := 24
  let places := l.map fun s => (Array.range (n + 1)).map fun i => s.path (i.real / n.real)
  -- (What each lies within, with all it can reach.)
  let boxes := places.map fun q =>
    let step := (Array.range n).foldl (fun m i => max m (q[i + 1]! - q[i]!).len) 0 + reach
    let g : Pt := ⟨step, step, step⟩
    (q.foldl lower q[0]! - g, q.foldl upper q[0]! + g)
  let lo := places.foldl (fun m q => q.foldl lower m) places[0]![0]!
  let hi := places.foldl (fun m q => q.foldl upper m) places[0]![0]!
  { l, reach, real, places, boxes := .of boxes, lo, hi }

/-- The ways a place is by: each as its number, where on it is nearest and how far off that is. -/
def Wedge.over (g : Wedge) (p : Pt) : Array (Nat × Float × Float) := Id.run do
  let n := 24
  let mut best := 1e300
  let mut out : Array (Nat × Float × Float) := #[]
  for k in g.boxes.meeting p p do
    let q := g.places[k]!
    let mut d := 1e300; let mut j := 0
    for i in [0:n + 1] do
      let e := (q[i]! - p).len
      if e < d then d := e; j := i
    let wide := (q[min n (j + 1)]! - q[j]!).len + (q[j]! - q[j - 1]!).len
    if d > g.reach + wide && d > best + wide then continue
    let f := (g.l[k]!).path
    let t := nearest f p (j.real / n.real)
    let e := (f t - p).len
    best := min best e
    out := out.push (k, t, e)
  return out

/-- Below zero in it. -/
def Wedge.at_ (g : Wedge) (p : Pt) : Float :=
  let ⟨l, reach, real, _, _, lo, hi⟩ := g
  Id.run do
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
    for (k, t, e) in g.over p do
      if e < best then best := e; at_ := (k, t)
      -- (Each has what is beside it, and the nearest what is past its ends too.)
      if t > 0 && t < 1 && e < reach then out := min out (from_ k t)
    if best > reach then return min (best - reach) reach
    return min out (from_ at_.1 at_.2)

/-- A corner filled by the ball, or an edge cut to it. -/
def Shape.filled (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  -- (Where the body alone tells, the corner is not asked; nor below.)
  ⟨s.skins ++ l.map Spine.sheet, fun p => let d := s.side p; if d < 0 then d else min d (w.at_ p), false⟩
def Shape.rounded (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  ⟨s.skins ++ l.map Spine.sheet, fun p => let d := s.side p; if d > 0 then d else max d (-(w.at_ p)), false⟩

/-- What a ball fills between two walls along `s`, down to what both stand on (`base`, below zero on the body's side of it),
and its edge there rounded by a ball of radius `r` inside, along `feet`: that goes on round the fill from the one wall's own
round to the other's. A body to be one with the walls', whose edges there are rounded already. -/
def Spine.footedAlong (s : Spine) (feet : Array Spine) (base : Pt → Float) (r reach : Float) : Shape :=
  let fill := wedge #[s] reach
  -- How far in past that ball's middle it goes: the walls less `r` meet as much further from the fill's middle than the
  -- walls do as the ball's middle is than the fill.
  let deep := (reach / s.r - 1) * (s.r + r)
  let foot := wedge feet (deep + 2 * r)
  ⟨(feet.push s).map Spine.sheet, fun p =>
    let (k, t, e) := (foot.over p).foldl (fun (m : Nat × Float × Float) x => if x.2.2 < m.2.2 then x else m) (0, 0.0, 1e300)
    let here :=
      if e ≥ 1e300 then fill.at_ p else
        let f := feet[k]!; let w := p - f.path t; let x := f.a t; let y := f.b t; let c := x.dot y
        -- How much it goes to the fill, and to the base: not to that, it is beside the fill; else under the ball's middle,
        -- within the ball or further in.
        let u := (w.dot x - c * w.dot y) / (1 - c * c); let v := (w.dot y - c * w.dot x) / (1 - c * c)
        if v ≤ 0 then fill.at_ p else if u ≤ 0 && t > 0 && t < 1 then -u - deep else e - r
    max (base p) here, false⟩

/-- The same on a body that has what they stand on as its boundary, along the ways found between the fill and that. -/
def Spine.footed (s : Spine) (base : Shape) (r reach : Float) : Shape :=
  s.footedAlong (ways ⟨#[s.sheet], (wedge #[s] reach).at_, false⟩ base r false) base.side r reach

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
