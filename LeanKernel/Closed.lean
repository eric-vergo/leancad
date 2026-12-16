import LeanKernel.Roll

/-!
# Bodies bounded by surfaces

In this file we define bodies by their boundary surfaces alone.

Surfaces that enclose a body determine what is inside it, since a ray from an inside point crosses them an odd number
of times. Seen along a ray, a small patch that faces it with the same side everywhere is hit at most once, so the count
is then certain. A patch that folds over may be hit twice. Of rays in several directions we use the first that meets no
patch that may fold, and otherwise the majority decides.

## Main definitions

* `RayNet`: the inside of some surfaces, decided by the number of times a ray crosses them.
* `closed`: the body that some surfaces enclose.
* `prism`: profiles made of any curves, extruded.
* `cell`: the region that some planes enclose around a point.
* `Nurbs`, `nurbsNet`: splines with weights, and spline surfaces.

## Tags

ray casting, parity, inside, boundary, prism, spline, NURBS
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- How close to grazing a ray may hit a patch with the hit still reliable. Points are queried no closer to a surface
than 5e-8 of the body's size (see `Piece.clear`), and hits are found to within 1e-10 of a surface. -/
def grazing : Float := 1e-10 / 5e-8

/-- `c.single s du dv` is `true` when the patch `c` of the surface `s`, seen along `z`, faces it with the same side
everywhere. This holds when it does so at its corners, the midpoints of its sides and its centre, by more than it can
turn from one of those to halfway to the next, which is half as much as it turns over the whole patch. Here `du` and
`dv` are half its parameter extent. -/
def Patch.single (c : Patch) (s : Skin) (du dv : Float) : Bool := Id.run do
  let mut lo := 1e300; let mut hi := -1e300
  for i in [0:3] do for j in [0:3] do
    -- We sample a little inside its boundary, since a boundary may collapse to one point, with no normal of its own.
    let in_ := 1 - 1.0 / 1024
    let (a, b) := s.rates (c.u + (i.real - 1) * du * in_) (c.v + (j.real - 1) * dv * in_)
    let z := (a.cross b).unit.z
    if !z.isFinite then return false
    lo := min lo z; hi := max hi z
  return (lo > 0 || hi < 0) && min lo.abs hi.abs > max grazing ((hi - lo) / 2)

/-- How far a patch extends from its centre along each of its two axes, a quarter beyond where its own boundary is
measured. -/
def Patch.spans (c : Patch) : Array (Pt × Float) :=
  c.ways.map fun ((w, _) : Pt × Float) => (w, 1.25 * c.q.foldl (fun (m : Float) (p : Pt) => max m ((p - c.p).dot w).abs) 0)

/-- The interval along a ray in `z` from the point `q` over which the ray is in the patch's layer, taken three times as
thick. -/
def Patch.layer (c : Patch) (q : Pt) : Float × Float :=
  let h := (q - c.p).dot c.n; let more := c.high - c.low + 1e-12 * (q.len + c.p.len)
  let a := (c.low - more - h) / c.n.z; let b := (c.high + more - h) / c.n.z
  (min a b, max a b)

/-- Where such a ray crosses the patch's plane, measured along the patch's two axes from its centre and scaled to 1
from side to side. -/
def Patch.passedAt (c : Patch) (q : Pt) : Float × Float :=
  let d := q - c.p; let t := -(d.dot c.n) / c.n.z
  let at_ := fun (w : Pt) => d.dot w + t * w.z
  (at_ (c.ways[0]!).1, at_ (c.ways[1]!).1)

/-- How far from the centre of the patch a ray that crosses its plane there is sure to hit it. This is up to its
sides, less twice the error that this measure makes for the patch's own boundary points. It is negative where the
patch may be hit twice. -/
def Patch.sure (c : Patch) (single : Bool) : Float :=
  if !single || c.folds then -1 else
    let ends : Array (Float × Float) := #[(-0.5, -0.5), (0, -0.5), (0.5, -0.5), (-0.5, 0), (0.5, 0), (-0.5, 0.5), (0, 0.5), (0.5, 0.5)]
    0.5 - 2 * (c.q.zip ends).foldl (fun (m : Float) ((p, u, v) : Pt × Float × Float) =>
      let (x, y) := c.passedAt p; max m (max (x - u).abs (y - v).abs)) 0

/-- `c.missed spans q` is `true` when a ray along `z` from the point `q` certainly misses the patch `c`. Any hit is in
the patch's layer, and there no further along its two axes than the patch extends. Where the patch folds, its axes
decide nothing. -/
def Patch.missed (c : Patch) (spans : Array (Pt × Float)) (q : Pt) : Bool :=
  let d := q - c.p; let (lo, hi) := c.layer q
  !c.folds && (hi < 0 || spans.any fun ((w, far) : Pt × Float) =>
    let x := d.dot w + lo * w.z; let y := d.dot w + hi * w.z
    min x y > far || max x y < -far)

/-- A patch of one of several surfaces, as seen along a ray. It records whether it is hit at most once, how far it
extends along its two axes, and half its parameter extent. -/
structure Seen where
  skin : Nat
  c : Patch
  single : Bool
  /-- How far from its centre the patch is certainly hit. -/
  sure : Float
  spans : Array (Pt × Float)
  du : Float
  dv : Float
deriving Inhabited

/-- The inside of some surfaces that enclose it, decided by how many times a ray along `w` crosses them. -/
structure RayNet where
  f : Frame
  skins : Array Skin
  cells : Array Seen
  /-- The patches that lie over a point, that is, that have it in their box. -/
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

/-- The number of surfaces that the ray from the point `p` crosses, together with whether that count is certain. -/
def RayNet.count (r : RayNet) (p : Pt) : Nat × Bool := Id.run do
  let q := r.f.back p
  let mut n := 0; let mut sure := true
  for i in Boxes.gather q q r.over #[] do
    let ⟨skin, c, single, inner, spans, du, dv⟩ := r.cells[i]!
    if c.missed spans q then continue
    -- Well within its sides, with the point well below it, the ray hits it.
    let (x, y) := c.passedAt q
    if x.abs < inner && y.abs < inner && (c.layer q).1 > 0 then
      n := n + 1
      continue
    let s := r.skins[skin]!
    if !single then sure := false
    -- We search from its centre, and if that finds nothing, from its quarter points.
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
      -- The patch is half-open, since the neighbouring patches cover the rest.
      if told && u ≥ c.u - du && u < c.u + du && v ≥ c.v - dv && v < c.v + dv && at_.z > q.z then n := n + 1
      -- Once the search has gone well away from a patch that turns little, the hit is not on it.
      if !told && ((u - c.u).abs > 6 * du || (v - c.v).abs > 6 * dv) then told := true
    if !told then sure := false
  return (n, sure)

/-- The body that some surfaces enclose. -/
def closed (skins : Array Skin) : Shape :=
  let first := rayNet skins ⟨0.3127, 0.2419, 0.9185⟩
  -- The other rays are each built only when needed, which few points need. Each is a task, since it waits on
  -- others.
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

/-! ### Prisms over profiles made of any curves -/

/-- A curve of a profile, with parameters on it between which its y is monotonic, and its bounding box. -/
structure Outline where
  path : Path
  at_ : Array Float
  q : Array Pt
  lo : Pt
  hi : Pt

/-- Closed curves in the xy-plane, each with points along it and the box that holds those points and what bulges out
between them. -/
def outlined (l : Array Path) : Array Outline :=
  l.map fun f => Id.run do
    -- We split where `y` turns back, so that between two points it is monotonic.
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

/-- The root of a monotonic function that goes from negative to positive, or the reverse. -/
def passing (g : Float → Float) (a b : Float) : Float := Id.run do
  let mut a := a; let mut b := b
  let mut x := g a; let mut y := g b
  let mut t := a
  for i in [0:60] do
    -- We step by the secant between the two, and every so often by bisection.
    t := if i % 4 == 3 then (a + b) / 2 else max a (min b ((a * y - b * x) / (y - x)))
    let h := 1e-6
    let z := g t
    let d := (g (t + h) - g (t - h)) / (2 * h)
    let s := t - z / d
    if (s - t).abs < 1e-15 then return s
    -- Each step is refined by the slope, where that stays inside the bracket.
    let (m, w) := if s > a && s < b then (s, g s) else (t, z)
    if w == 0 then return m
    if (w > 0) == (x > 0) then a := m; x := w else b := m; y := w
    if b - a < 1e-16 then break
  return t

/-- `within2 l x y` is `true` when the point `(x, y)` is inside the profiles `l`, that is, when a ray along the x axis
crosses them an odd number of times. -/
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

/-- Profiles in a frame's xy-plane, holes included, extruded from it by `h`. -/
def prism (f : Frame) (l : Array Path) (h : Float) : Shape :=
  let lo := l.foldl (fun m p => (Array.range 9).foldl (fun m i => lower m (p (i.real / 8))) m) (l[0]! 0)
  let hi := l.foldl (fun m p => (Array.range 9).foldl (fun m i => upper m (p (i.real / 8))) m) (l[0]! 0)
  let g := (hi - lo).len * 0.0731
  let m := (lo + hi).smul 0.5; let r := (hi - lo).smul 0.5
  let o := outlined l
  let lo' := o.foldl (fun m x => lower m x.lo) lo; let hi' := o.foldl (fun m x => upper m x.hi) hi
  -- Its end caps are the parts of their planes within the walls.
  let end_ := fun (z : Float) => flat (f.at_ m.x m.y z) (f.x.smul (r.x + g)) (f.y.smul (r.y + g * 1.13))
  let up := if h > 0 then (0, h) else (h, 0)
  ⟨l.map (fun p =>
      let a := p 0; let b := p 1; let c := p 0.37
      let d := (b - a).unit
      let form := if ((c - a).cross d).len < 1e-12 * (b - a).len then Form.plane (f.put a) (f.way ⟨d.y, -d.x, 0⟩) else .spline
      -- A line parametrized evenly is equally well given by its ends.
      let even := #[0.37, 0.71, 0.89].all fun (t : Float) => (p t - a.mix b t).len < 1e-12 * (b - a).len
      let o := f.at_ a.x a.y 0; let e := f.way ⟨b.x - a.x, b.y - a.y, 0⟩; let up := f.z.smul h
      if even then (⟨fun u v => o + e.smul u + up.smul v, form⟩ : Skin) else
        ⟨fun u v => let q := p u; f.at_ q.x q.y (h * v), form⟩) ++ #[end_ 0, end_ h],
    fun p =>
      let q := f.back p
      if q.z < up.1 || q.z > up.2 || q.x < lo'.x || q.x > hi'.x || q.y < lo'.y || q.y > hi'.y then 1
      else if within2 o q.x q.y then -1 else 1, false⟩

/-- The region some planes enclose around a point, each plane given by a normal and its offset along it. -/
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

/-- A spline, given by its degree, knots and poles. -/
structure Nurbs where
  d : Nat
  knots : Array Float
  poles : Array Pole
deriving Inhabited

/-- The polynomial coefficients of one span of a spline, times its weight, and of the weight where it has one. -/
structure Span where
  top : FloatArray
  low : FloatArray

def Span.at_ (s : Span) (t : Float) : Pt :=
  if s.low.size = 0 then powers s.top t else (powers s.top t).smul (1 / (powers s.low t).x)

/-- The spans of the spline, each parametrized from 0 to 1. -/
def Nurbs.spans (c : Nurbs) : Array Path :=
  let plain := c.poles.all fun p => p.w == 1
  let all := (Array.range c.poles.size).filter fun k => k ≥ c.d && c.knots[k + 1]! > c.knots[k]!
  let top := c.poles.map fun p => p.p.smul p.w
  -- We compute the coefficients first, in full, and then what uses them.
  let data : Array Span := all.map fun k =>
    ⟨spanPowers c.d c.knots top k, if plain then FloatArray.empty else spanPowers c.d c.knots (c.poles.map fun p => ⟨p.w, 0, 0⟩) k⟩
  data.map Span.at_

/-- A spline surface given by its rows of poles. The result has a row for each span in the first parameter. -/
def nurbsNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pole)) : Array (Array Skin) :=
  let top := splineNet d e us vs (net.map (·.map fun p => p.p.smul p.w))
  if net.all (·.all fun p => p.w == 1) then top else
    let low := splineNet d e us vs (net.map (·.map fun p => ⟨p.w, 0, 0⟩))
    top.zipWith (fun a b => a.zipWith (fun s w => ⟨fun u v => (s.at_ u v).smul (1 / (w.at_ u v).x), .spline⟩) b) low

end LeanKernel.Net
