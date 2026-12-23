import LeanKernel.LoftBody
import LeanKernel.Loft
import LeanKernel.NetMesh
import LeanKernel.Draw

/-!
# Meshes, pictures and files of smooth lofts

In this file a loft is made into triangles, into a picture, and into a solid of `Net`, which is written out as STEP.
All of it is in floating point, and approximate.

## Main definitions

* `LeanKernel.Loft.mesh`: triangles over the skin and the two ends, with normals.
* `LeanKernel.Loft.picture`: a picture, in the colours of `Solid.picture`.
* `LeanKernel.Loft.shape`: the loft as a solid with surfaces of any kind.
* `LeanKernel.Loft.step`: the loft as a STEP file.

## Tags

loft, mesh, triangulation, picture, STEP
-/

namespace LeanKernel.Loft
open Net (Pt Mesh)
open scoped FloatConst

local notation "B" => Outline.bits

/-- The weights of the outlines at the share `u` of the layer `k`, and how fast they change with the height. -/
def weightsAt (t : Loft) (k : Nat) (u : Float) : Array (Float × Float) :=
  let h := Rat.float (t.heights[k + 1]! - t.heights[k]!)
  t.weights[k]!.map fun c =>
    let c : FloatArray := ⟨c.map Rat.float⟩
    (c.get! 0 + u * (c.get! 1 + u * (c.get! 2 + u * c.get! 3)), (c.get! 1 + u * (2 * c.get! 2 + 3 * u * c.get! 3)) / h)

/-- A piece of an outline in floating point: a line from a point with its way to the other end, or an arc with its
centre, its radius, the angle where it starts and how far it turns, or a part of an ellipse about a centre, as `Span.oval`. -/
inductive Run where
  | line (x y u v : Float)
  | arc (x y r a turn : Float)
  | oval (x y u u' v v' a turn : Float)
deriving Inhabited

/-- The pieces of the outlines in floating point, in the unit of what was given. -/
def runs (t : Loft) : Array (Array Run) :=
  let unit := (Float.ofInt t.scale).exp2
  let near := fun (x : Fix) => Float.ofInt x.mid / Float.ofInt (2 ^ B)
  let one := fun (x : Fix) => near x * unit
  t.spans.map (·.map fun
    | .line p q => .line (one p.1) (one p.2) (one (q.1 - p.1)) (one (q.2 - p.2))
    | .arc c r a e => .arc (one c.1) (one c.2) (one r) (near a) (near (e - a))
    | .oval c u v a e => .oval (one c.1) (one c.2) (one u.1) (one u.2) (one v.1) (one v.2) (near a) (near (e - a)))

/-- `across l w i s` gives, at the share `s` of the length of the piece `i`, the point of the cross-section of the
outlines `l` with the weights `w`, and the rates at which it changes along the outline and with the height. -/
def across (l : Array (Array Run)) (w : Array (Float × Float)) (i : Nat) (s : Float) : (Float × Float) × (Float × Float) × (Float × Float) := Id.run do
  let mut p := (0.0, 0.0); let mut a := (0.0, 0.0); let mut b := (0.0, 0.0)
  for (l, v, v') in l.zip w do
    let (x, y, dx, dy) := match l[i]! with
      | .line x y u v => (x + u * s, y + v * s, u, v)
      | .arc x y r a turn => let (c, k) := (r * (a + turn * s).cos, r * (a + turn * s).sin); (x + c, y + k, -k * turn, c * turn)
      | .oval x y u u' v v' a turn =>
        let (c, k) := ((a + turn * s).cos, (a + turn * s).sin)
        (x + u * c + v * k, y + u' * c + v' * k, (v * c - u * k) * turn, (v' * c - u' * k) * turn)
    p := (p.1 + v * x, p.2 + v * y)
    a := (a.1 + v * dx, a.2 + v * dy)
    b := (b.1 + v' * x, b.2 + v' * y)
  return (p, a, b)

/-- For the weights of a layer, how much higher the skin is than the height that it is given by, as `z + a x + b y`, and how fast
these three change with that height. -/
def liftAt (t : Loft) (w : Array (Float × Float)) : Pt × Pt :=
  let near := fun (x : Fix) => Float.ofInt x.mid / Float.ofInt (2 ^ B)
  (t.planes.zip w).foldl (init := (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)) fun (s, r) (p, v, v') => match p with
    | some p => let p : Pt := ⟨near p.a, near p.b, near p.z⟩; (s + p.smul v, r + p.smul v')
    | none => (s, r)

/-! ### Triangles -/

/-- The triangles of a polygon that does not cross itself, counterclockwise: ear after ear is cut off. -/
def ears (l : Array (Float × Float)) : Array (Nat × Nat × Nat) := Id.run do
  let left := fun (a b c : Float × Float) => (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let mut rest := Array.range l.size
  let mut out := #[]
  while rest.size > 3 do
    let n := rest.size
    let ear := (List.range n).find? fun i =>
      let (a, b, c) := (l[rest[(i + n - 1) % n]!]!, l[rest[i]!]!, l[rest[(i + 1) % n]!]!)
      left a b c > 0 && (List.range (n - 3)).all fun j =>
        let p := l[rest[(i + 2 + j) % n]!]!
        !(left a b p ≥ 0 && left b c p ≥ 0 && left c a p ≥ 0)
    -- Where rounding leaves no ear, the first corner is cut off, which has next to no area then.
    let i := ear.getD 0
    out := out.push (rest[(i + n - 1) % n]!, rest[i]!, rest[(i + 1) % n]!)
    rest := rest.eraseIdxIfInBounds i
  if rest.size == 3 then out := out.push (rest[0]!, rest[1]!, rest[2]!)
  return out

/-- `t.mesh n` is the loft in triangles, with `n` steps along each piece of the outline and `n` from each outline to
the next. -/
def mesh (t : Loft) (n : Nat := 24) : Mesh := Id.run do
  let n := max 1 n
  let l := t.runs
  let pieces := t.spans[0]!.size
  let z := t.heights.map Rat.float
  let mut points : Array Pt := #[]
  let mut normals : Array Pt := #[]
  let mut triangles : Array (Nat × Nat × Nat) := #[]
  let mut rows : Array (Array Pt) := #[]
  for k in [0:t.weights.size] do
    for j in [if k == 0 then 0 else 1:n + 1] do
      let u := j.toFloat / n.toFloat
      let w := t.weightsAt k u
      -- In a point the skin has no normal, and takes the one a little way from there.
      let near := 1 / 1024
      let w' := if t.tips.1 && k == 0 && j == 0 then t.weightsAt k near
        else if t.tips.2 && k + 1 == t.weights.size && j == n then t.weightsAt k (1 - near) else w
      let h := z[k]! + (z[k + 1]! - z[k]!) * u
      let (up, more) := t.liftAt w
      let mut row : Array Pt := #[]
      for i in [0:pieces] do
        for s in [0:n + 1] do
          let (p, _) := across l w i (s.toFloat / n.toFloat)
          let (_, a, b) := across l w' i (s.toFloat / n.toFloat)
          row := row.push ⟨p.1, p.2, h + up.z + up.x * p.1 + up.y * p.2⟩
          let along : Pt := ⟨a.1, a.2, up.x * a.1 + up.y * a.2⟩
          let rise : Pt := ⟨b.1, b.2, 1 + more.z + more.x * p.1 + more.y * p.2 + up.x * b.1 + up.y * b.2⟩
          normals := normals.push (along.cross rise).unit
      points := points ++ row
      rows := rows.push row
  let wide := pieces * (n + 1)
  for r in [0:rows.size - 1] do
    for i in [0:pieces] do
      for s in [0:n] do
        let a := r * wide + i * (n + 1) + s
        if r > 0 || !t.tips.1 then triangles := triangles.push (a, a + 1, a + wide + 1)
        if r + 2 < rows.size || !t.tips.2 then triangles := triangles.push (a, a + wide + 1, a + wide)
  let skin := triangles.size
  -- An end leaves out the last point of each piece, which is the first of the next.
  let ring := (Array.range wide).filter fun i => i % (n + 1) != n
  for (row, up) in (if t.tips.1 then [] else [(rows[0]!, false)]) ++ if t.tips.2 then [] else [(rows.back!, true)] do
    let l := ring.map fun i => row[i]!
    let from_ := points.size
    let (s, _) := t.liftAt (if up then t.weightsAt (t.weights.size - 1) 1 else t.weightsAt 0 0)
    let way := (⟨-s.x, -s.y, 1⟩ : Pt).unit.smul (if up then 1 else -1)
    points := points ++ l
    normals := normals ++ l.map fun _ => way
    triangles := triangles ++ (ears (l.map fun p => (p.x, p.y))).map fun (a, b, c) =>
      if up then (from_ + a, from_ + b, from_ + c) else (from_ + a, from_ + c, from_ + b)
  let around := (Array.range t.heights.size).map fun k => rows[k * n]!
  let along := (Array.range pieces).map fun i => rows.map fun row => row[i * (n + 1)]!
  return { points, normals, triangles, skin, lines := around ++ along }

/-! ### Pictures -/

/-- `m.picture way size` is a picture of the triangles along `way`, as a PNG of `size` pixels each way, in the colours of
`Solid.picture`: the flat faces blue and the curved ones gold. With `lines`, it shows the lines of the mesh as well. -/
def _root_.LeanKernel.Net.Mesh.picture (m : Mesh) (way : P3) (size : Nat) (lines : Bool := true) : Res ByteArray := do
  if (way.cross (vec 0 0 1)).isZero then refuse .unsupported "a picture from straight above"
  if m.points.isEmpty then refuse .invalid "a picture of nothing"
  let v := P3.float way
  let d := Pt.unit ⟨v.x, v.y, v.z⟩
  let right := Pt.unit (d.cross ⟨0, 0, 1⟩)
  let up := right.cross d
  let seen := m.points.map fun p => (⟨p.dot right, p.dot up, p.dot d⟩ : Pt)
  let lo := seen.foldl Net.lower seen[0]!; let hi := seen.foldl Net.upper seen[0]!
  let mid := (lo + hi).smul 0.5; let half := (hi - lo).smul 0.5
  -- Each pixel is four, and the solid leaves a thirtieth of the picture free on each side.
  let n := 2 * size
  let wide := (max half.x half.y) * 1.07
  let k := n.toFloat / (2 * wide)
  let put := fun (p : Pt) => (⟨(p.x - mid.x + wide) * k, (wide - (p.y - mid.y)) * k, (p.z - mid.z) / half.z⟩ : Pt)
  let light := Pt.unit (up.smul 2 - d.smul 2 - right)
  let mut depth : FloatArray := ⟨Array.replicate (n * n) 1e300⟩
  let mut shade : FloatArray := ⟨Array.replicate (n * n) 0⟩
  let clamp := fun (x : Float) => (max 0 (min x (n.toFloat - 1))).toUInt64.toNat
  for i in [0:m.triangles.size] do
    let (a, b, c) := m.triangles[i]!
    let (p, q, r) := (put seen[a]!, put seen[b]!, put seen[c]!)
    let whole := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)
    if whole == 0 then continue
    let lit := fun (a : Nat) => let w := m.normals[a]!; (if w.dot d > 0 then -w else w).dot light
    let (la, lb, lc) := (lit a, lit b, lit c)
    for y in [clamp (min p.y (min q.y r.y)):clamp (max p.y (max q.y r.y)) + 1] do
      for x in [clamp (min p.x (min q.x r.x)):clamp (max p.x (max q.x r.x)) + 1] do
        let (fx, fy) := (x.toFloat + 0.5, y.toFloat + 0.5)
        let w := ((q.x - fx) * (r.y - fy) - (q.y - fy) * (r.x - fx)) / whole
        let v := ((r.x - fx) * (p.y - fy) - (r.y - fy) * (p.x - fx)) / whole
        let u := 1 - w - v
        if w ≥ 0 && v ≥ 0 && u ≥ 0 then
          let z := w * p.z + v * q.z + u * r.z
          if z < depth.get! (y * n + x) then
            depth := depth.set! (y * n + x) z
            let s := (0.2 + 0.8 * max 0 (w * la + v * lb + u * lc)) * (0.75 - 0.25 * z)
            shade := shade.set! (y * n + x) ((if i < m.skin then 128 else 1) + 126 * min 1 (max 0 s))
  if lines then
    for l in m.lines do
      let l := l.map fun p => put ⟨p.dot right, p.dot up, p.dot d⟩
      for i in [0:l.size - 1] do
        let (p, q) := (l[i]!, l[i + 1]!)
        let steps := (max (p.x - q.x).abs (p.y - q.y).abs).ceil.toUInt64.toNat + 1
        for j in [0:steps + 1] do
          let c := p.mix q (j.toFloat / steps.toFloat)
          for (dx, dy) in ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (Float × Float)) do
            let at_ := clamp (c.y + dy - 0.5) * n + clamp (c.x + dx - 0.5)
            -- A line is drawn where it is in front, or behind by no more than a few of the pixels it is wide.
            if c.z ≤ depth.get! at_ + 8 / (k * half.z) then shade := shade.set! at_ 1
  let pixels : ByteArray := ⟨(Array.range (size * size)).map fun i => Id.run do
    let (x, y) := (2 * (i % size), 2 * (i / size))
    let l := [shade.get! (y * n + x), shade.get! (y * n + x + 1), shade.get! ((y + 1) * n + x), shade.get! ((y + 1) * n + x + 1)].filter (· > 0)
    if l.length < 2 then return 0
    -- The colours of the skin and of the ends are not mixed: the more frequent of the two is taken.
    let gold := l.filter (· ≥ 128)
    let l := if gold.length * 2 ≥ l.length then gold ++ (l.filter (· == 1)).map (fun _ => 128) else l.filter (· < 128)
    return (l.foldl (· + ·) 0 / l.length.toFloat).toUInt8⟩
  let mix := fun (a b : Float × Float × Float) (t : Float) =>
    ((a.1 + (b.1 - a.1) * t).toUInt8, (a.2.1 + (b.2.1 - a.2.1) * t).toUInt8, (a.2.2 + (b.2.2 - a.2.2) * t).toUInt8)
  let ramp := fun (a b : Float × Float × Float) => (Array.range 127).map fun i => mix a b (i.toFloat / 126)
  let colours := #[(0, 0, 0)] ++ ramp (8, 14, 40) (170, 215, 255) ++ ramp (50, 20, 0) (255, 205, 90)
  return Draw.png size size colours pixels

/-- `t.picture way size` is a picture of the loft along `way` (`Net.Mesh.picture`): the ends blue and the skin gold, with
the outlines and the lines along which their matched corners go. -/
def picture (t : Loft) (way : P3) (size : Nat) (lines : Bool := true) : Res ByteArray := t.mesh.picture way size lines

/-! ### As a solid with surfaces of any kind -/

/-- The loft as a solid of `Net`, with a wall for each piece of the outlines, from the lowest outline to the
highest or from crease to crease. -/
def shape (t : Loft) : Net.Shape :=
  let z := t.heights.map Rat.float
  let top := z.back!
  -- The layer that a height is in, from the layer `a` on and before the layer `b`. Past these the last one goes on.
  let layer := fun (a b : Nat) (h : Float) =>
    let k := ((List.range' a (b - a)).find? fun k => h ≤ z[k + 1]!).getD (b - 1)
    t.weightsAt k ((h - z[k]!) / (z[k + 1]! - z[k]!))
  let l := t.runs
  let point := fun (a b : Nat) (i : Nat) (h s : Float) => let ((x, y), _) := across l (layer a b h) i s; (⟨x, y, h⟩ : Pt)
  let pieces := t.spans[0]!.size
  -- A wall goes on over an outline where its slope does, and a new one begins where the skin has a crease.
  let far := fun (a b : Array (Float × Float)) => (a.zip b).foldl (fun (m : Float) (a, b) => max m (a.2 - b.2).abs) 0
  let all := t.weights.size
  let cuts := (List.range (all - 1)).filter fun k => far (t.weightsAt k 1) (t.weightsAt (k + 1) 0) * (top - z[0]!) > Tol.way
  let cuts := #[0] ++ (cuts.map (· + 1)).toArray ++ #[all]
  let wall := fun (a b : Nat) (i : Nat) => (⟨fun u v => point a b i (z[a]! + (z[b]! - z[a]!) * v) u, .spline⟩ : Net.Skin)
  let whole := Net.walled {} ((Array.range pieces).map (wall 0 all)) z[0]! top fun h x y =>
    Net.within2 (Net.outlined ((Array.range pieces).map fun i => point 0 all i h)) x y
  let walls := (Array.range (cuts.size - 1)).flatMap fun k => (Array.range pieces).map (wall cuts[k]! cuts[k + 1]!)
  let flat : Net.Shape := { whole with skins := walls ++ whole.skins.extract pieces whole.skins.size }
  if !t.isTilted then flat else
  -- Each point is lifted as its cross-section is.
  let up := fun (h x y : Float) => let (s, _) := t.liftAt (layer 0 all h); h + s.z + s.x * x + s.y * y
  let put := fun (p : Pt) => (⟨p.x, p.y, up p.z p.x p.y⟩ : Pt)
  let ends := (whole.skins.extract pieces whole.skins.size).map fun k =>
    let o := put (k.at_ 0.5 0.5)
    Net.flat o (put (k.at_ 1 0.5) - o) (put (k.at_ 0.5 1) - o)
  let low := z[0]!
  { flat with
    skins := walls.map (fun k => { at_ := fun u v => put (k.at_ u v), form := .spline }) ++ ends
    side := fun p =>
      if p.z < up low p.x p.y || p.z > up top p.x p.y then 1 else
      whole.side ⟨p.x, p.y, Id.run do
        -- The place where a line between two known values has the height, over and over. The weight of a value that stays is halved.
        let mut (a, u) := (low, up low p.x p.y - p.z)
        let mut (b, v) := (top, up top p.x p.y - p.z)
        let mut m := a
        for _ in [0:40] do
          if v == u then break
          m := (a * v - b * u) / (v - u)
          let w := up m p.x p.y - p.z
          if w.abs < Tol.rounding * (top - low) then break
          if w < 0 then a := m; u := w; v := v / 2 else b := m; v := w; u := u / 2
        return m⟩ }

/-- The loft as a STEP file, its skin written as splines. -/
def step (t : Loft) (name : String) : Except String String := t.shape.step name

end LeanKernel.Loft
