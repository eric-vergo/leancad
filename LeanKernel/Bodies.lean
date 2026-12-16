import LeanKernel.Closed
import LeanKernel.Loft
import LeanKernel.Mould
import LeanKernel.Plainer

/-!
# Bodies defined by their boundaries

In this file we define bodies by their boundaries. These are surface patches that enclose a body, the volume under a
surface or between it and its offset, curves revolved or extruded, the polygons through several guide curves, a profile
that changes with height, and a profile swept along a helix.

## Main definitions

* `LeanKernel.Net.bounded`: the body that some surface patches enclose.
* `LeanKernel.Net.coons`: the Coons patch that fills a loop of four curves.
* `LeanKernel.Net.thick`: the volume between a surface and its offset.
* `LeanKernel.Net.spun`: a closed chain of curves revolved about an axis.
* `LeanKernel.Net.guided`: the body between some guide curves.
* `LeanKernel.Net.layered`: the body whose profile changes with height.
* `LeanKernel.Net.drawnUp`, `LeanKernel.Net.splayed`: extrusions, straight and tapered.
* `LeanKernel.Net.Screw.thread`: a profile swept along a helix.

## Tags

boundary representation, Coons patch, revolve, extrude, loft, taper, helix, thread
-/

namespace LeanKernel

/-- `s.sheets` is the spline `s`, which has exact coefficients, as surface patches. There is one row of patches per
knot span of its first parameter. -/
def Spline.sheets (s : Spline) : Array (Array Net.Skin) :=
  let knots := fun (l : Array Rat) => l.map fun (q : Rat) => (Surd.ofRat q).float
  Net.nurbsNet s.d s.e (knots s.us) (knots s.vs) (s.net.map fun (row : Array (P3 × Surd)) => row.map fun ((p, w) : P3 × Surd) =>
    (⟨⟨p.x.float, p.y.float, p.z.float⟩, w.float⟩ : Net.Pole))

namespace Net
open scoped FloatConst

/-! ### From surface patches -/

/-- `bounded skins` is the body enclosed by the surface patches `skins`. Each patch is complete and joined to others
along its whole boundary. -/
def bounded (skins : Array Skin) : Shape :=
  -- We build the inside test separately, since the shape doesn't need it as it stands. We use a task, not a thunk.
  -- Threads waiting on a task make room for what it waits on itself, whereas a thunk's waiters take all the room and it
  -- never finishes.
  let s : Task Shape := Task.spawn fun _ => closed skins
  ⟨skins, fun p => s.get.side p, true⟩

/-- `s.over u0 v0 u1 v1` is the patch `s` restricted to the part of its parameter domain from `(u0, v0)` to
`(u1, v1)`. -/
def Skin.over (s : Skin) (u0 v0 u1 v1 : Float) : Skin := ⟨fun u v => s.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v), s.form⟩

/-- `below top z` is the body between the surface `top` over a rectangle, given in patches, and the horizontal plane at
height `z`. -/
def below (top : Array (Array Skin)) (z : Float) : Shape := bounded (under top z)

/-- The surface that fills a loop of four curves: the Coons patch with linear blending. The curves `south` and `north`
run along its first parameter and `west` and `east` along its second, each pair running from the starts of the other
pair. -/
def coons (south north west east : Path) : Skin :=
  ⟨fun u v => (south u).mix (north u) v + (west v).mix (east v) u - ((south 0).mix (south 1) u).mix ((north 0).mix (north 1) u) v, .spline⟩

/-- `thick s d` is the volume between the surface `s` and its offset by `d` along its normals. Its sides are ruled
from one surface's boundary to the other's. -/
def thick (s : Skin) (d : Float) : Shape :=
  let t := s.moved d
  bounded (#[s, t] ++ (Array.range 4).map fun (i : Nat) => ruled (s.border i) (t.border i))

/-! ### From curves -/

/-- `spun f l` is the solid swept by the closed chain of curves `l` revolved once about the z axis of the frame `f`.
Each of their points `(r, 0, z)` is `r` from the axis and `z` along it. Curves lying on the axis itself sweep
nothing. -/
def spun (f : Frame) (l : Array Path) : Shape :=
  let five := (Array.range 5).map fun (i : Nat) => i.real / 4
  let l := l.filter fun (p : Path) => five.any fun (t : Float) => decide ((p t).x.abs > 1e-12)
  bounded (l.flatMap fun (p : Path) =>
    let form : Form := if five.all fun (t : Float) => (p t).z == (p 0).z then .plane (f.at_ 0 0 (p 0).z) f.z else .spline
    (#[0.0, 1.0] : Array Float).map fun (h : Float) =>
      (⟨fun u v => let q := p v; let a := pi * (h + u); f.at_ (q.x * a.cos) (q.x * a.sin) q.z, form⟩ : Skin))

/-- `guided guides times` is the body between the curves `guides`. At each parameter its cross-section is the polygon
through their points there, which is planar at the start and at the end. There the body has a planar face, or none
where the guides converge. -/
def guided (guides : Array Path) (times : Nat := 1) : Shape :=
  let n := guides.size
  let at_ := fun (i : Nat) (t : Float) => (guides[i % n]!) t
  let wide := ((at_ 0 0 - at_ 1 0).len + (at_ 0 1 - at_ 1 1).len)
  let end_ := fun (t : Float) => if (at_ 0 t - at_ 1 t).len < 1e-9 * wide then (#[] : Array Skin) else facet (guides.map fun (g : Path) => g t)
  bounded ((Array.range times).flatMap (fun (k : Nat) => (Array.range n).map fun (i : Nat) =>
    (⟨fun u v => let t := (k.real + v) / times.real; (at_ i t).mix (at_ (i + 1) t) u, .spline⟩ : Skin)) ++ end_ 0 ++ end_ 1)

/-- `layered f sec z0 z1 c` is the body whose cross-section at each height from `z0` to `z1` is the profile `sec` at
that height. The profile has the same number of segments at every height and is star-shaped about `c`. -/
def layered (f : Frame) (sec : Float → Array Turned) (z0 z1 : Float) (c : Float × Float := (0, 0)) : Shape :=
  let n := (sec z0).size
  let place := fun (i : Nat) (z u : Float) => ((sec z)[i]!).path z u
  let walls := (Array.range n).map fun (i : Nat) => (⟨fun u v => f.put (place i (z0 + (z1 - z0) * v) u), .spline⟩ : Skin)
  let end_ := fun (z : Float) => lid (f.at_ c.1 c.2 z) ((Array.range n).map fun (i : Nat) => ((fun u => f.put (place i z u)) : Path))
  -- This is the steepest outward lean of its walls per unit height. The walls are nearer by that much than the
  -- section's distance says.
  let h := (z1 - z0) / 16
  let lean := (Array.range n).foldl (init := 0.0) fun (m : Float) (i : Nat) => (Array.range 256).foldl (init := m) fun (m : Float) (j : Nat) =>
    let z := z0 + h * (j / 16).real; let u := ((j % 16).real + 0.5) / 16
    let way := (place i z (u + 1e-3) - place i z (u - 1e-3)).unit
    max m (((place i (z + h) u - place i z u).cross way).z / h).abs
  let k := 1 / (1 + lean * lean).sqrt
  ⟨walls ++ end_ z0 ++ end_ z1, fun p =>
    let q := f.back p
    max (k * insideOf (sec (max z0 (min z1 q.z))) (q.x, q.y)) (max (z0 - q.z) (q.z - z1)), true⟩

/-- A curve with sample points along it and the largest spacing between them, stored so that they are computed
once. -/
structure Track where
  path : Path
  at_ : Array Pt
  step : Float

def Track.of (f : Path) (n : Nat) : Track :=
  let q := (Array.range (n + 1)).map fun (i : Nat) => f (i.real / n.real)
  ⟨f, q, (Array.range n).foldl (fun (m : Float) (i : Nat) => max m (q[i + 1]! - q[i]!).len) 0⟩

/-- `nearestIn f p t lo hi` is the parameter of the curve `f` nearest to `p`, between the parameters `lo` and `hi`, where
the curve is farther, starting from `t`. We use **Newton's method** on the distance's first and second derivatives, and
bisect where a step leaves the bracket or finds no minimum. The second derivative matters. From a point near the
curve's center of curvature it is close to zero, and any step that ignores it stops well short. -/
def nearestIn (f : Path) (p : Pt) (t lo hi : Float) : Float := Id.run do
  let mut x := t; let mut lo := lo; let mut hi := hi
  for _ in [0:40] do
    let h := 1e-6; let g := 1e-4
    let m := f x; let w := p - m
    let d := (f (x + h) - f (x - h)).smul (0.5 / h)
    let bend := (f (x + g) + f (x - g) - m.smul 2).smul (1 / (g * g))
    let e := w.dot d; let k := d.dot d - w.dot bend
    if e > 0 then lo := x else hi := x
    let y := x + e / k
    let y := if k > 0 && lo ≤ y && y ≤ hi then y else (lo + hi) / 2
    let done : Bool := (y - x).abs < 1e-12
    x := y
    if done then break
  return x

/-- `g.far p` is the distance from `p` to the curve. We measure it from the sample points, and on the curve itself
around those near enough. -/
def Track.far (g : Track) (p : Pt) : Float := Id.run do
  let n := g.at_.size - 1
  let mut far := g.at_.foldl (fun (m : Float) (q : Pt) => min m (q - p).len) 1e300
  let near := far + g.step
  let mut a := 1e300; let mut b := (g.at_[0]! - p).len
  for i in [0:n + 1] do
    let c := if i < n then (g.at_[i + 1]! - p).len else 1e300
    if b ≤ a && b ≤ c && b < near then
      let t := i.real / n.real; let h := 1 / n.real
      far := min far (g.path (nearestIn g.path p t (max 0 (t - h)) (min 1 (t + h))) - p).len
    a := b; b := c
  return far

/-- Closed curves in the xy plane, joined end to end into a loop, together with their bounding box. -/
structure Row where
  l : Array Track
  lo : Pt
  hi : Pt

def Row.of (l : Array Path) : Row :=
  let l := l.map fun (f : Path) => Track.of f 16
  let all := l.flatMap fun (g : Track) => g.at_
  let g := l.foldl (fun (m : Float) (g : Track) => max m g.step) 0; let pad : Pt := ⟨g, g, g⟩
  ⟨l, all.foldl lower all[0]! - pad, all.foldl upper all[0]! + pad⟩

/-- `r.far p reach` is the signed distance from `p` to the region that the curves enclose, negative inside. From well
more than `reach` outside their bounding box, it is the distance to the box. -/
def Row.far (r : Row) (p : Pt) (reach : Float := 0) : Float := Id.run do
  let dx := max (max (r.lo.x - p.x) (p.x - r.hi.x)) 0; let dy := max (max (r.lo.y - p.y) (p.y - r.hi.y)) 0
  let away := (dx * dx + dy * dy).sqrt
  if away > reach + 0.2 * (r.hi - r.lo).len then return away
  let n := 16
  let mut far := 1e300; let mut odd := false
  for g in r.l do
    let ⟨f, q, step⟩ := g
    far := min far (g.far p)
    for i in [0:n] do
      let a := q[i]!; let b := q[i + 1]!
      if (a.y > p.y) != (b.y > p.y) then
        -- We find the crossing on the curve itself if the point may be on either side of it.
        let x := if p.x < min a.x b.x - step then a.x else if p.x > max a.x b.x + step then a.x else
          (f (zeroNear (fun t => (f t).y - p.y) ((i.real + (p.y - a.y) / (b.y - a.y)) / n.real) (i.real / n.real) ((i + 1).real / n.real))).x
        if p.x < x then odd := !odd
  return if odd then -far else far

/-- `drawnUp f l h c` is the closed chain of curves `l` in the xy plane of the frame `f`, star-shaped about `c`,
extruded by `h`. Its inside is given by distance, as a sweep requires. In contrast, `prism` takes any profiles, holes
included, and only decides what is inside. -/
def drawnUp (f : Frame) (l : Array Path) (h : Float) (c : Pt := ⟨0, 0, 0⟩) : Shape :=
  let row := Row.of l
  ⟨(carried #[fun t => { f with o := f.at_ 0 0 (h * t) }] l c).skins, fun p =>
    let q := f.back p; max (row.far ⟨q.x, q.y, 0⟩) (max (-q.z) (q.z - h)), true⟩

/-- `splayed f l h angle c` is `drawnUp f l h c` with its walls tapered outward at `angle` as they rise. Each wall is
ruled, and at every height the section is the profile offset by that much. -/
def splayed (f : Frame) (l : Array Path) (h angle : Float) (c : Pt := ⟨0, 0, 0⟩) : Shape :=
  let row := Row.of l; let k := angle.tan
  let at_ := fun (z : Float) => l.map fun (g : Path) => ((fun (t : Float) => let p := (g.beside (k * z)) t; f.at_ p.x p.y z) : Path)
  let low := at_ 0; let high := at_ h
  ⟨low.zipWith (fun (a b : Path) => ruled a b) high ++ lid (f.at_ c.x c.y 0) low ++ lid (f.at_ c.x c.y h) high, fun p =>
    let q := f.back p; max (row.far ⟨q.x, q.y, 0⟩ (max 0 (k * q.z)) - k * q.z) (max (-q.z) (q.z - h)), true⟩

/-! ### Along a helix -/

/-- `s.thread l x` is the solid swept by the profile `l`, in a half-plane bounded by the axis of the helix `s`, as it
moves along the helix. This is the way a thread's ridge or a coil is specified. The profile is given as radius and
height, with the half-plane along `x` at angle 0. The solid measures a point's distance in the half-plane through that
point, accurately near the profile and only roughly near the axis. -/
def Screw.thread (s : Screw) (l : Array Turned) (x : Pt := ⟨1, 0, 0⟩) : Shape :=
  let l := l.flatMap (·.parted)
  let y := s.z.cross x; let rise := s.rise / (2 * pi); let turn := s.stop - s.start
  let n := max 1 (turn.abs / pi - 1e-9).ceil.toUInt64.toNat
  let walls := l.flatMap fun (g : Turned) => (Array.range n).map fun (i : Nat) =>
    (⟨fun u v => let q := g.path 0 v; let a := s.start + turn * (i.real + u) / n.real;
      s.o + x.smul (q.x * a.cos) + y.smul (q.x * a.sin) + s.z.smul (q.y + rise * a), .spline⟩ : Skin)
  let box := l.map fun (g : Turned) => match g with
    | .line (a, b) (c, d) => ((⟨min a c, min b d, 0⟩ : Pt), (⟨max a c, max b d, 0⟩ : Pt))
    | .arc (c, d) r _ _ => ((⟨c - r, d - r, 0⟩ : Pt), (⟨c + r, d + r, 0⟩ : Pt))
  let lo := box.foldl (fun m b => lower m b.1) box[0]!.1; let hi := box.foldl (fun m b => upper m b.2) box[0]!.2
  -- These are its start and end, as planar patches that cover the whole profile.
  let m := (lo + hi).smul 0.5; let half := (hi - lo).smul 0.5
  let ends := (#[s.start, s.stop] : Array Float).map fun (a : Float) =>
    let w := x.smul a.cos + y.smul a.sin
    flat (s.o + w.smul m.x + s.z.smul (m.y + rise * a)) (w.smul (half.x * 1.0531)) (s.z.smul (half.y * 1.0717))
  -- Measured perpendicular to the thread, a point is nearer than in the half-plane, most of all near the axis.
  let near := max 1e-9 lo.x; let k := near / (near * near + rise * rise).sqrt
  let a0 := min s.start s.stop; let a1 := max s.start s.stop
  ⟨walls ++ ends, fun p => Id.run do
    let d := p - s.o; let h := d.dot s.z; let u := d.dot x; let v := d.dot y; let r := (u * u + v * v).sqrt
    let a := Float.atan2 v u
    -- We go through the turns whose half-plane this is, starting with the one whose profile is nearest in height.
    let first := ((a0 - pi - a) / (2 * pi)).ceil
    let many := (((a1 + pi - a) / (2 * pi)).floor - first + 1).toUInt64.toNat
    let at_ := fun (i : Nat) => a + 2 * pi * (first + i.real)
    let off := fun (i : Nat) => let z := h - rise * at_ i; max (lo.y - z) (z - hi.y)
    let one := fun (i : Nat) => let b := at_ i; max (insideOf l (r, h - rise * b)) (max (a0 - b) (b - a1) * r * 0.3)
    let best := (Array.range many).foldl (fun (j i : Nat) => if off i < off j then i else j) 0
    let mut far := one best
    for i in [0:many] do
      if i != best && off i < far then far := min far (one i)
    return k * far, false⟩

end Net
end LeanKernel
