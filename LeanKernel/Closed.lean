/-
Bodies told by their sheets alone.

Sheets that close round a body tell what is in it: a ray from a place there passes through them an
odd number of times. Seen along a ray a small patch that turns one side to it all over is met once at
most, and how often is then known; one that folds over may be met twice. Of rays along some ways the
first that comes to none that may fold is taken, else what most say.
-/
import LeanKernel.Roll
namespace LeanKernel.Net
open scoped FloatConst

/-- How near along itself a ray may meet a patch and the place still be known: places are asked about
no nearer a sheet than 5e-8 of the body's size (`Piece.clear`), and met to within 1e-10 of a sheet. -/
def grazing : Float := 1e-10 / 5e-8

/-- Whether a patch of a sheet, seen along `z`, turns one side to it all over: it does so at its corners, the
middles of its sides and its own, and by more than it can turn from one of them to half way to the next (half as
much as it does over the whole). `du` and `dv` are half of what it goes over. -/
def Patch.single (c : Patch) (s : Skin) (du dv : Float) : Bool := Id.run do
  let mut lo := 1e300; let mut hi := -1e300
  for i in [0:3] do for j in [0:3] do
    -- (A hair within its rim, as a rim may be all one point, with no way out of its own.)
    let in_ := 1 - 1.0 / 1024
    let (a, b) := s.rates (c.u + (i.real - 1) * du * in_) (c.v + (j.real - 1) * dv * in_)
    let z := (a.cross b).unit.z
    if !z.isFinite then return false
    lo := min lo z; hi := max hi z
  return (lo > 0 || hi < 0) && min lo.abs hi.abs > max grazing ((hi - lo) / 2)

/-- How far along its two ways a patch goes from its middle, each a quarter further than its own border is measured. -/
def Patch.spans (c : Patch) : Array (Pt × Float) :=
  c.ways.map fun ((w, _) : Pt × Float) => (w, 1.25 * c.q.foldl (fun (m : Float) (p : Pt) => max m ((p - c.p).dot w).abs) 0)

/-- From how far on to how far a ray along `z` from a place is in the layer a patch is in, taken three times as thick. -/
def Patch.layer (c : Patch) (q : Pt) : Float × Float :=
  let h := (q - c.p).dot c.n; let more := c.high - c.low + 1e-12 * (q.len + c.p.len)
  let a := (c.low - more - h) / c.n.z; let b := (c.high + more - h) / c.n.z
  (min a b, max a b)

/-- Where along its two ways such a ray passes a patch's plane, from its middle, 1 from side to side. -/
def Patch.passedAt (c : Patch) (q : Pt) : Float × Float :=
  let d := q - c.p; let t := -(d.dot c.n) / c.n.z
  let at_ := fun (w : Pt) => d.dot w + t * w.z
  (at_ (c.ways[0]!).1, at_ (c.ways[1]!).1)

/-- How far from its middle a ray that passes its plane there is sure to meet it: up to its sides, less twice what tells its
own border's places wrong by that. (None where it may be met twice.) -/
def Patch.sure (c : Patch) (single : Bool) : Float :=
  if !single || c.folds then -1 else
    let ends : Array (Float × Float) := #[(-0.5, -0.5), (0, -0.5), (0.5, -0.5), (-0.5, 0), (0.5, 0), (-0.5, 0.5), (0, 0.5), (0.5, 0.5)]
    0.5 - 2 * (c.q.zip ends).foldl (fun (m : Float) ((p, u, v) : Pt × Float × Float) =>
      let (x, y) := c.passedAt p; max m (max (x - u).abs (y - v).abs)) 0

/-- Whether a ray along `z` from a place passes by a patch for sure: what it may meet is in the layer the patch is in, and
there no further along its two ways than it goes. (Where it folds its ways do not tell.) -/
def Patch.missed (c : Patch) (spans : Array (Pt × Float)) (q : Pt) : Bool :=
  let d := q - c.p; let (lo, hi) := c.layer q
  !c.folds && (hi < 0 || spans.any fun ((w, far) : Pt × Float) =>
    let x := d.dot w + lo * w.z; let y := d.dot w + hi * w.z
    min x y > far || max x y < -far)

/-- A patch of one of some sheets as a ray sees it: whether it is met once at most, how far along its two ways it goes, and
half of what it goes over. -/
structure Seen where
  skin : Nat
  c : Patch
  single : Bool
  /-- how far from its middle it is met for sure -/
  sure : Float
  spans : Array (Pt × Float)
  du : Float
  dv : Float
deriving Inhabited

/-- The inner side of some sheets that close round it, by how often a ray along `w` passes them. -/
structure RayNet where
  f : Frame
  skins : Array Skin
  cells : Array Seen
  /-- which of those are over a place, or it is in their box -/
  over : Boxes

def rayNet (skins : Array Skin) (w : Pt) : RayNet :=
  let w := w.unit; let x := w.across; let f : Frame := ⟨⟨0, 0, 0⟩, x, w.cross x, w⟩
  let seen := skins.map fun s => (⟨fun u v => f.back (s.at_ u v), .spline⟩ : Skin)
  let size := Id.run do
    let mut lo := seen[0]!.at_ 0 0; let mut hi := lo
    for s in seen do for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1), (0.5, 0.5)] do lo := lower lo (s.at_ u v); hi := upper hi (s.at_ u v)
    return (hi - lo).len
  let cells : Array Seen := ((Array.range seen.size).map fun (i : Nat) => Task.spawn fun _ =>
    let s := seen[i]!; let g := s.grid (size / 8); let du := 0.5 / g.nu.real; let dv := 0.5 / g.nv.real
    g.cells.map fun (c : Patch) => let single := c.single s du dv; (⟨i, c, single, c.sure single, c.spans, du, dv⟩ : Seen)).flatMap Task.get
  ⟨f, seen, cells, .of (cells.map fun (x : Seen) => ((⟨x.c.lo.x, x.c.lo.y, -1e300⟩ : Pt), x.c.hi))⟩

/-- How many of them the ray from a place passes, and whether that is sure. -/
def RayNet.count (r : RayNet) (p : Pt) : Nat × Bool := Id.run do
  let q := r.f.back p
  let mut n := 0; let mut sure := true
  for i in Boxes.gather q q r.over #[] do
    let ⟨skin, c, single, inner, spans, du, dv⟩ := r.cells[i]!
    if c.missed spans q then continue
    -- (Well within its sides, and the place well under it, it is met.)
    let (x, y) := c.passedAt q
    if x.abs < inner && y.abs < inner && (c.layer q).1 > 0 then
      n := n + 1
      continue
    let s := r.skins[skin]!
    if !single then sure := false
    -- (From its middle, and where that comes to nothing from its quarters.)
    let mut told := false
    for (du', dv') in #[(0.0, 0.0), (0.5, 0.5), (-0.5, -0.5), (0.5, -0.5), (-0.5, 0.5)] do
      if told then break
      let mut u := c.u + du' * du; let mut v := c.v + dv' * dv
      let mut at_ := if du' == 0 then c.p else s.at_ u v
      for _ in [0:16] do
        let (a, b) := s.rates u v
        let x := q.x - at_.x; let y := q.y - at_.y
        let det := a.x * b.y - a.y * b.x
        let e := (x * b.y - y * b.x) / det; let g := (a.x * y - a.y * x) / det
        if !(e.isFinite && g.isFinite) then break
        let k := min 1 (min (2 * du / (e.abs + 1e-300)) (2 * dv / (g.abs + 1e-300)))
        u := u + k * e; v := v + k * g
        if (u - c.u).abs > 6 * du || (v - c.v).abs > 6 * dv then break
        at_ := s.at_ u v
        if k == 1 && e.abs + g.abs < 1e-10 then told := true; break
      -- (Half open, as those beside it take the rest.)
      if told && u ≥ c.u - du && u < c.u + du && v ≥ c.v - dv && v < c.v + dv && at_.z > q.z then n := n + 1
      -- (Gone well away from it on a patch that turns little, it is not there.)
      if !told && ((u - c.u).abs > 6 * du || (v - c.v).abs > 6 * dv) then told := true
    if !told then sure := false
  return (n, sure)

/-- The body some sheets close round. -/
def closed (skins : Array Skin) : Shape :=
  let first := rayNet skins ⟨0.3127, 0.2419, 0.9185⟩
  -- (The rest each made once it is asked for, which few places do. As a task, for it waits on others.)
  let rest : Array (Thunk (Task RayNet)) := (#[(0.7713, -0.5231, 0.3625), (-0.2791, 0.8817, 0.3803), (-0.6733, -0.4391, 0.5949), (0.5207, 0.6833, -0.5118)] : Array (Float × Float × Float)).map
    fun ((x, y, z) : Float × Float × Float) => Thunk.mk fun _ => Task.spawn fun _ => rayNet skins ⟨x, y, z⟩
  let boxes : Array (Pt × Pt) := (skins.map fun s => Task.spawn fun _ => let g := s.grid 1e300; (g.lo, g.hi)).map Task.get
  let (lo, hi) := boxes.foldl (init := boxes[0]!) fun ((lo, hi) : Pt × Pt) ((a, b) : Pt × Pt) => (lower lo a, upper hi b)
  ⟨skins, fun p => if !meets p p lo hi then 1 else Id.run do
    let (n, sure) := first.count p
    if sure then return if n % 2 = 1 then -1 else 1
    let mut odd := n % 2
    for r in rest do
      let (n, sure) := r.get.get.count p
      if sure then return if n % 2 = 1 then -1 else 1
      odd := odd + n % 2
    return if odd * 2 > rest.size + 1 then -1 else 1, false⟩

/-! ### Prisms on outlines of any curves -/

/-- A curve of an outline, with places on it between which its y goes one way, and what it lies within. -/
structure Outline where
  path : Path
  at_ : Array Float
  q : Array Pt
  lo : Pt
  hi : Pt

/-- Curves that go round, each with places along it and the box those and what bulges between are in:
all in the plane of x and y. -/
def outlined (l : Array Path) : Array Outline :=
  l.map fun f => Id.run do
    -- Cut where y turns, so that between two places it goes one way.
    let rise : Float → Float := fun t => (f (t + 1e-5)).y - (f (t - 1e-5)).y
    let mut at_ : Array Float := #[0.0]
    for i in [0:8] do
      let mut a := i.real / 8; let mut b := (i + 1).real / 8
      let x := rise (a + 2e-5); let y := rise (b - 2e-5)
      if x * y < 0 then
        for _ in [0:40] do
          let m := (a + b) / 2
          if rise m * x > 0 then a := m else b := m
        at_ := at_.push a
      at_ := at_.push ((i + 1).real / 8)
    let q := at_.map f
    let lo := q.foldl lower q[0]!; let hi := q.foldl upper q[0]!
    let g := (Array.range (q.size - 1)).foldl (fun m i => max m (f ((at_[i]! + at_[i + 1]!) / 2) - (q[i]!).mix q[i + 1]! 0.5).len) 0
    let g : Pt := ⟨2 * g, 2 * g, 0⟩
    return ⟨f, at_, q, lo - g, hi + g⟩

/-- Where a function that goes one way from below zero to above it, or the other way, is zero. -/
def passing (g : Float → Float) (a b : Float) : Float := Id.run do
  let mut a := a; let mut b := b
  let mut x := g a; let mut y := g b
  let mut t := a
  for i in [0:60] do
    -- (By the line between the two, and from time to time by halves.)
    t := if i % 4 == 3 then (a + b) / 2 else max a (min b ((a * y - b * x) / (y - x)))
    let h := 1e-6
    let z := g t
    let d := (g (t + h) - g (t - h)) / (2 * h)
    let s := t - z / d
    if (s - t).abs < 1e-15 then return s
    -- (And each by its slope, where that stays between.)
    let (m, w) := if s > a && s < b then (s, g s) else (t, z)
    if w == 0 then return m
    if (w > 0) == (x > 0) then a := m; x := w else b := m; y := w
    if b - a < 1e-16 then break
  return t

/-- Whether a place is within outlines: a ray along x passes them an odd number of times. -/
def within2 (l : Array Outline) (x y : Float) : Bool := Id.run do
  let mut odd := false
  for ⟨f, at_, q, lo, hi⟩ in l do
    if x > hi.x || y < lo.y - (hi.x - lo.x) * 1e-9 || y > hi.y + (hi.x - lo.x) * 1e-9 then continue
    let a := q[0]!; let b := q.back!
    if x < lo.x then
      if (a.y > y) != (b.y > y) then odd := !odd
      continue
    for i in [0:q.size - 1] do
      let a := q[i]!; let b := q[i + 1]!
      if (a.y > y) != (b.y > y) then
        let g := (hi.x - lo.x) * 0.02
        let s := at_[i]!; let e := at_[i + 1]!
        let there := if x < min a.x b.x - g then a.x else if x > max a.x b.x + g then a.x else
          (f (passing (fun t => (f t).y - y) s e)).x
        if x < there then odd := !odd
  return odd

/-- Outlines in a frame's plane of x and y, the holes with the rest, carried up from it by `h`. -/
def prism (f : Frame) (l : Array Path) (h : Float) : Shape :=
  let lo := l.foldl (fun m p => (Array.range 9).foldl (fun m i => lower m (p (i.real / 8))) m) (l[0]! 0)
  let hi := l.foldl (fun m p => (Array.range 9).foldl (fun m i => upper m (p (i.real / 8))) m) (l[0]! 0)
  let g := (hi - lo).len * 0.0731
  let m := (lo + hi).smul 0.5; let r := (hi - lo).smul 0.5
  let o := outlined l
  let lo' := o.foldl (fun m x => lower m x.lo) lo; let hi' := o.foldl (fun m x => upper m x.hi) hi
  -- (Its ends are what their planes have within the walls.)
  let end_ := fun (z : Float) => flat (f.at_ m.x m.y z) (f.x.smul (r.x + g)) (f.y.smul (r.y + g * 1.13))
  let up := if h > 0 then (0, h) else (h, 0)
  ⟨l.map (fun p =>
      let a := p 0; let b := p 1; let c := p 0.37
      let d := (b - a).unit
      let form := if ((c - a).cross d).len < 1e-12 * (b - a).len then Form.plane (f.put a) (f.way ⟨d.y, -d.x, 0⟩) else .spline
      -- (A line that goes evenly is as good told by its ends.)
      let even := #[0.37, 0.71, 0.89].all fun (t : Float) => (p t - a.mix b t).len < 1e-12 * (b - a).len
      let o := f.at_ a.x a.y 0; let e := f.way ⟨b.x - a.x, b.y - a.y, 0⟩; let up := f.z.smul h
      if even then (⟨fun u v => o + e.smul u + up.smul v, form⟩ : Skin) else
        ⟨fun u v => let q := p u; f.at_ q.x q.y (h * v), form⟩) ++ #[end_ 0, end_ h],
    fun p =>
      let q := f.back p
      if q.z < up.1 || q.z > up.2 || q.x < lo'.x || q.x > hi'.x || q.y < lo'.y || q.y > hi'.y then 1
      else if within2 o q.x q.y then -1 else 1, false⟩

/-- What some planes, each by a way square to it and how far along that, shut in round a place. -/
def cell (planes : Array (Pt × Float)) (inside : Pt) : Shape := Id.run do
  let unit := planes.map fun (n, d) =>
    let l := n.len; let n := n.smul (1 / l); let d := d / l
    if n.dot inside > d then (-n, -d) else (n, d)
  let mut at_ : Array (Array Pt) := unit.map fun _ => #[]
  for a in [0:unit.size] do for b in [a + 1:unit.size] do for c in [b + 1:unit.size] do
    let (x, p) := unit[a]!; let (y, q) := unit[b]!; let (z, r) := unit[c]!
    let det := x.dot (y.cross z)
    if det.abs < 1e-9 then continue
    let v := ((y.cross z).smul p + (z.cross x).smul q + (x.cross y).smul r).smul (1 / det)
    if unit.all fun (n, d) => n.dot v - d ≤ 1e-9 then
      for f in #[a, b, c] do
        if !(at_[f]!.any fun w => (w - v).len < 1e-9) then at_ := at_.modify f (·.push v)
  let mut faces := #[]
  for f in [0:unit.size] do
    let l := at_[f]!
    if l.size < 3 then continue
    let n := (unit[f]!).1
    let c := l.foldl (fun s p => s + p.smul (1 / l.size.real)) ⟨0, 0, 0⟩
    let u := (l[0]! - c).unit; let w := n.cross u
    faces := faces.push (l.qsort fun p q => Float.atan2 ((p - c).dot w) ((p - c).dot u) < Float.atan2 ((q - c).dot w) ((q - c).dot u))
  return ⟨faces.flatMap facet, fun p => unit.foldl (fun m (n, d) => max m (n.dot p - d)) (-1e300), false⟩

/-! ### Splines with weights -/

/-- A pole with its weight. -/
structure Pole where
  p : Pt
  w : Float
deriving Inhabited

/-- A spline's degree, knots and poles. -/
structure Nurbs where
  d : Nat
  knots : Array Float
  poles : Array Pole
deriving Inhabited

/-- The numbers by each power of a part of a spline, times its weight, and of that where it has one. -/
structure Span where
  top : FloatArray
  low : FloatArray

def Span.at_ (s : Span) (t : Float) : Pt :=
  if s.low.size = 0 then powers s.top t else (powers s.top t).smul (1 / (powers s.low t).x)

/-- Each of its spans, from 0 to 1. -/
def Nurbs.spans (c : Nurbs) : Array Path :=
  let plain := c.poles.all fun p => p.w == 1
  let all := (Array.range c.poles.size).filter fun k => k ≥ c.d && c.knots[k + 1]! > c.knots[k]!
  let top := c.poles.map fun p => p.p.smul p.w
  -- (The numbers first, whole, and then what uses them.)
  let data : Array Span := all.map fun k =>
    ⟨spanPowers c.d c.knots top k, if plain then FloatArray.empty else spanPowers c.d c.knots (c.poles.map fun p => ⟨p.w, 0, 0⟩) k⟩
  data.map Span.at_

/-- A spline sheet by its rows of poles: a row to each span of the first number. -/
def nurbsNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pole)) : Array (Array Skin) :=
  let top := splineNet d e us vs (net.map (·.map fun p => p.p.smul p.w))
  if net.all (·.all fun p => p.w == 1) then top else
    let low := splineNet d e us vs (net.map (·.map fun p => ⟨p.w, 0, 0⟩))
    top.zipWith (fun a b => a.zipWith (fun s w => ⟨fun u v => (s.at_ u v).smul (1 / (w.at_ u v).x), .spline⟩) b) low

end LeanKernel.Net
