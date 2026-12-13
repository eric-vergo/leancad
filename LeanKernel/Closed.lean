/-
Bodies told by their sheets alone.

Sheets that close round a body tell what is in it: a ray from a place there passes through them an
odd number of times. Where a ray only just touches a sheet the number may come out wrong, so it is
asked along two ways, and along a third where those differ.
-/
import LeanKernel.Roll
namespace LeanKernel.Net
open scoped FloatConst

/-- The inner side of some sheets that close round it, by how often a ray along `w` passes them. -/
structure RayNet where
  f : Frame
  skins : Array Skin
  /-- of each its patches seen along the ray, and the box they are all in -/
  cells : Array (Array Patch × Pt × Pt × Float × Float)

def rayNet (skins : Array Skin) (w : Pt) : RayNet :=
  let w := w.unit; let x := w.across; let f : Frame := ⟨⟨0, 0, 0⟩, x, w.cross x, w⟩
  let seen := skins.map fun s => (⟨fun u v => f.back (s.at_ u v), .spline⟩ : Skin)
  let size := Id.run do
    let mut lo := seen[0]!.at_ 0 0; let mut hi := lo
    for s in seen do for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1), (0.5, 0.5)] do lo := lower lo (s.at_ u v); hi := upper hi (s.at_ u v)
    return (hi - lo).len
  ⟨f, seen, (seen.map fun s => Task.spawn fun _ => let g := s.grid (size / 8); (g.cells, g.lo, g.hi, 0.5 / g.nu.real, 0.5 / g.nv.real)).map Task.get⟩

/-- How many of them the ray from a place passes. -/
def RayNet.count (r : RayNet) (p : Pt) : Nat := Id.run do
  let q := r.f.back p
  let mut n := 0
  for i in [0:r.skins.size] do
    let (cells, lo, hi, du, dv) := r.cells[i]!
    if q.x < lo.x || q.x > hi.x || q.y < lo.y || q.y > hi.y || q.z > hi.z then continue
    let s := r.skins[i]!
    for c in cells do
      if q.x < c.lo.x || q.x > c.hi.x || q.y < c.lo.y || q.y > c.hi.y || q.z > c.hi.z then continue
      let mut u := c.u; let mut v := c.v
      let mut at_ := c.p
      let mut ok := false
      for _ in [0:12] do
        let (a, b) := s.rates u v
        let x := q.x - at_.x; let y := q.y - at_.y
        let det := a.x * b.y - a.y * b.x
        let e := (x * b.y - y * b.x) / det; let g := (a.x * y - a.y * x) / det
        if !(e.abs < 4 * du + 0.1 && g.abs < 4 * dv + 0.1) then break
        u := u + e; v := v + g
        at_ := s.at_ u v
        if e.abs + g.abs < 1e-10 then ok := true; break
      -- (Half open, as those beside it take the rest.)
      if ok && u ≥ c.u - du && u < c.u + du && v ≥ c.v - dv && v < c.v + dv && at_.z > q.z then n := n + 1
  return n

/-- The body some sheets close round. -/
def closed (skins : Array Skin) : Shape :=
  let a := rayNet skins ⟨0.3127, 0.2419, 0.9185⟩
  let b := rayNet skins ⟨0.7713, -0.5231, 0.3625⟩
  let c := rayNet skins ⟨-0.2791, 0.8817, 0.3803⟩
  let lo := a.skins.foldl (fun m s => lower m (a.f.put (s.at_ 0.5 0.5))) (skins[0]!.at_ 0 0)
  let hi := a.skins.foldl (fun m s => upper m (a.f.put (s.at_ 0.5 0.5))) (skins[0]!.at_ 0 0)
  let (lo, hi) := skins.foldl (init := (lo, hi)) fun (lo, hi) s => let g := s.grid 1e300; (lower lo g.lo, upper hi g.hi)
  ⟨skins, fun p => if !meets p p lo hi then 1 else
    let x := a.count p % 2; let y := b.count p % 2
    let o := if x = y then x else c.count p % 2
    if o = 1 then -1 else 1, false⟩

/-! ### Prisms on outlines of any curves -/

/-- Curves that go round, each with places along it and the box those and what bulges between are in:
all in the plane of x and y. -/
def outlined (l : Array Path) : Array (Path × Array Pt × Pt × Pt) :=
  l.map fun f =>
    let q := (Array.range 9).map fun i => f (i.real / 8)
    let lo := q.foldl lower q[0]!; let hi := q.foldl upper q[0]!
    let g := (Array.range 8).foldl (fun m i => max m (f ((i.real + 0.5) / 8) - (q[i]!).mix q[i + 1]! 0.5).len) 0
    let g : Pt := ⟨2 * g, 2 * g, 0⟩
    (f, q, lo - g, hi + g)

/-- Whether a place is within outlines: a ray along x passes them an odd number of times. -/
def within2 (l : Array (Path × Array Pt × Pt × Pt)) (x y : Float) : Bool := Id.run do
  let mut odd := false
  for (f, q, lo, hi) in l do
    if x > hi.x || y < lo.y - (hi.x - lo.x) * 1e-9 || y > hi.y + (hi.x - lo.x) * 1e-9 then continue
    let a := q[0]!; let b := q[8]!
    if x < lo.x then
      if (a.y > y) != (b.y > y) then odd := !odd
      continue
    for i in [0:8] do
      let a := q[i]!; let b := q[i + 1]!
      if (a.y > y) != (b.y > y) then
        let g := (hi.x - lo.x) * 0.02
        let at_ := if x < min a.x b.x - g then a.x else if x > max a.x b.x + g then a.x else
          (f (zeroNear (fun t => (f t).y - y) ((i.real + (y - a.y) / (b.y - a.y)) / 8) (i.real / 8) ((i + 1).real / 8))).x
        if x < at_ then odd := !odd
  return odd

/-- Outlines in a frame's plane of x and y, the holes with the rest, carried up from it by `h`. -/
def prism (f : Frame) (l : Array Path) (h : Float) : Shape :=
  let lo := l.foldl (fun m p => (Array.range 9).foldl (fun m i => lower m (p (i.real / 8))) m) (l[0]! 0)
  let hi := l.foldl (fun m p => (Array.range 9).foldl (fun m i => upper m (p (i.real / 8))) m) (l[0]! 0)
  let g := (hi - lo).len * 0.0731
  let m := (lo + hi).smul 0.5; let r := (hi - lo).smul 0.5
  let o := outlined l
  let lo' := o.foldl (fun m x => lower m x.2.2.1) lo; let hi' := o.foldl (fun m x => upper m x.2.2.2) hi
  -- (Its ends are what their planes have within the walls.)
  let end_ := fun (z : Float) => flat (f.at_ m.x m.y z) (f.x.smul (r.x + g)) (f.y.smul (r.y + g * 1.13))
  let up := if h > 0 then (0, h) else (h, 0)
  ⟨l.map (fun p =>
      let a := p 0; let b := p 1; let c := p 0.37
      let d := (b - a).unit
      let form := if ((c - a).cross d).len < 1e-12 * (b - a).len then Form.plane (f.put a) (f.way ⟨d.y, -d.x, 0⟩) else .spline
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

/-- Each of its spans, from 0 to 1. -/
def Nurbs.spans (c : Nurbs) : Array Path :=
  let plain := c.poles.all fun p => p.w == 1
  let all := (Array.range c.poles.size).filter fun k => k ≥ c.d && c.knots[k + 1]! > c.knots[k]!
  let top := c.poles.map fun p => p.p.smul p.w
  all.map fun k =>
    let a := spanPowers c.d c.knots top k
    if plain then powers a else
      let b := spanPowers c.d c.knots (c.poles.map fun p => ⟨p.w, 0, 0⟩) k
      fun t => (powers a t).smul (1 / (powers b t).x)

/-- A spline sheet by its rows of poles: a row to each span of the first number. -/
def nurbsNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pole)) : Array (Array Skin) :=
  let top := splineNet d e us vs (net.map (·.map fun p => p.p.smul p.w))
  if net.all (·.all fun p => p.w == 1) then top else
    let low := splineNet d e us vs (net.map (·.map fun p => ⟨p.w, 0, 0⟩))
    top.zipWith (fun a b => a.zipWith (fun s w => ⟨fun u v => (s.at_ u v).smul (1 / (w.at_ u v).x), .spline⟩) b) low

end LeanKernel.Net
