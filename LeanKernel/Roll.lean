import LeanKernel.Sweep

/-!
# Rolling-ball fillets

In this file we construct fillets as the surfaces swept by a ball rolled between two surfaces while touching both.

The centre of the ball follows the intersection curve of the two surfaces, each offset by the ball's radius, and we
find it like any other intersection. Around its centre the ball sweeps the arc from one contact point to the other, so
each fillet surface is that arc swept along the curve.

A fillet either fills a corner or is cut from an edge. In both cases what changes is the region between the ball and
the corner, and we decide whether a point lies in it by the nearest point of the curve.

## Main definitions

* `Spine`: the path of a ball's centre, with the directions from it to its two contact points.
* `spinesAll`: the centre paths of a ball touching two lists of surfaces.
* `ways`: the centre paths of a ball filling the corner between two bodies, or filleting their shared edge.
* `leaning`: the centre paths of a ball that rests on an edge while touching another surface.
* `rolling`: the centre paths of a ball that rolls on from surface to surface.
* `Wedge`: the region between the ball and the corner along some centre paths.
* `Shape.filled`, `Shape.rounded`: a corner filled by the ball, or an edge cut back to it.
* `touching`: the centre of a ball touching three surfaces.

## Tags

fillet, rolling ball, offset, intersection curve, sweep, corner
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- `s.wider k` is the surface `s` extended over more of its parameter range, by `k` on each side. -/
def Skin.wider (s : Skin) (k : Float) : Skin :=
  ⟨fun u v => s.at_ (-k + (1 + 2 * k) * u) (-k + (1 + 2 * k) * v), s.form⟩

/-- `turnTo x y t` is the unit direction a fraction `t` of the way round from the unit direction `x` to `y`.
We compute the angle from its half, which stays accurate when the angle is small. -/
def turnTo (x y : Pt) (t : Float) : Pt :=
  let w := 2 * Float.atan2 (x - y).len (x + y).len
  if w < 1e-12 then x else x.smul ((w * (1 - t)).sin / w.sin) + y.smul ((w * t).sin / w.sin)

/-- `rolled f a b r` is the surface that a ball of radius `r` sweeps along the curve `f`, from the direction `a`
perpendicular to it round to the direction `b`. -/
def rolled (f : Path) (a b : Path) (r : Float) : Skin := ⟨fun u v => f u + (turnTo (a u) (b u) v).smul r, .spline⟩

/-- The path of a ball's centre, together with the directions from it to the ball's two contact points. -/
structure Spine where
  path : Path
  a : Path
  b : Path
  r : Float
instance : Inhabited Spine := ⟨⟨fun _ => default, fun _ => default, fun _ => default, 0⟩⟩

/-- `s.evenly a b size` is the intersection curve `s` of `a` and `b` as curves that are smooth in their parameter.
We split it wherever it has turned far from its starting direction, and parametrize each piece evenly along the chord
between its ends. -/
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
      -- We take the nearest point it reaches. On a surface much narrower than the body the offset is known less
      -- precisely, and a point rejected for that reason would lie off its neighbours along the curve.
      return (onBoth a b z (p + d.smul c) d 0.5 (size * 1e-9)).getD z
    i := j
  return out

/-- `s.tipped tip` is the curve `s` with each end moved to where `tip` puts it, when `tip` gives a point. Points
beside an end, no further from it than it moved, go with it. -/
def Strand.tipped (s : Strand) (tip : Knot → Option Knot) : Strand := Id.run do
  if s.knots.size < 2 then return s
  let x := s.knots[0]!; let y := s.knots.back!
  let p := tip x; let q := tip y
  if p.isNone && q.isNone then return s
  let x' : Knot := p.getD x; let y' : Knot := q.getD y
  let inner := (s.knots.extract 1 (s.knots.size - 1)).filter fun (k : Knot) =>
    decide ((k.p - x'.p).len > 3 * (x'.p - x.p).len) && decide ((k.p - y'.p).len > 3 * (y'.p - y.p).len)
  return { s with knots := (#[x'] ++ inner).push y' }

/-- The surface's grid of patches, fine enough for its own size. -/
def Skin.spread (s : Skin) : Grid := let g := s.grid 1e300; s.grid ((g.hi - g.lo).len / 1.7320508 / 16)

/-- `crossed a b ga gb tip` is the list of intersection curves of `a` and `b`, each smooth in its parameter, together
with the size of their joint bounding box. For that size, `tip` gives where a curve ends, when this is known better than
from where a boundary crosses a surface. -/
def crossed (a b : Skin) (ga gb : Grid) (tip : Float → Knot → Option Knot := fun _ _ => none) : Array (Float → Array Float) × Float :=
  if !meets ga.lo ga.hi gb.lo gb.hi then (#[], 0) else
  -- There are none either if no patch of one surface comes near a patch of the other.
  if !(ga.tree.get.meeting gb.lo gb.hi).any (fun (i : Nat) => let c := ga.cells[i]!; !(gb.tree.get.meeting c.lo c.hi).isEmpty) then (#[], 0) else
  let size := ((upper ga.hi gb.hi) - (lower ga.lo gb.lo)).len / 1.7320508
  ((shared a b ga gb size).flatMap fun s => (s.tipped (tip size)).evenly a b size, size)

/-- `lastTouch a b a' b' r size k` is the point where a ball of radius `r` touches both its surfaces at one point, or at
two diametrically opposite points, if a centre path ends there. The path's end `k` is only as accurate as the boundary
crossing that found it. The two offset surfaces on which the centre lies are tangent there too, so their distance apart
fixes the point only to the square root of their accuracy. The directions from the centre to the two contact points fix
it as well as anything does, since they are parallel there. Where the path ends at a surface's boundary, the result must
still lie on that boundary. -/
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

/-- `spinesOf a b a' b' ga gb r` is the list of centre paths of a ball of radius `r` that touches the two surfaces `a`
and `b`. We find them from `a'` and `b'`, those surfaces offset to where the centre can be, and their grids `ga` and
`gb`. -/
def spinesOf (a b a' b' : Skin) (ga gb : Grid) (r : Float) : Array Spine :=
  let (l, size) := crossed a' b' ga gb (fun (size : Float) (k : Knot) => lastTouch a b a' b' r size k)
  l.map fun f =>
    let t := tabledAll (fun t => let x := f t; let c := a'.at_ x[0]! x[1]!
      #[c, (a.at_ x[0]! x[1]! - c).unit, (b.at_ x[2]! x[3]! - b'.at_ x[2]! x[3]!).unit]) #[size * 1e-11, 1e-11, 1e-11]
    ⟨t[0]!.at_, t[1]!.at_, t[2]!.at_, r⟩

/-- The centre paths of `spinesOf`, with each surface offset to its given side. Each is offset along its normal, or
against it where `da` or `db` is negative. -/
def spines (a b : Skin) (da db : Float) (r : Float) : Array Spine :=
  let a' := a.moved (if da > 0 then r else -r); let b' := b.moved (if db > 0 then r else -r)
  spinesOf a b a' b' a'.spread b'.spread r

/-- The centre paths of `spines` for every pair of surfaces, one from each list, that come near each other. Each
surface comes with the side it is offset to. -/
def spinesAll (a b : Array (Skin × Float)) (r : Float) : Array Spine :=
  let prep := fun (l : Array (Skin × Float)) => (l.map fun (s, d) => Task.spawn fun _ =>
    let m := s.moved (if d > 0 then r else -r); ((s, m, m.spread) : Skin × Skin × Grid)).map Task.get
  let a := prep a; let b := prep b
  (a.flatMap fun ((s, s', g) : Skin × Skin × Grid) => b.filterMap fun ((t, t', h) : Skin × Skin × Grid) =>
    if meets g.lo g.hi h.lo h.hi then some (Task.spawn fun _ => spinesOf s t s' t' g h r) else none).flatMap Task.get

/-- `ways a b r fill have_` is the list of centre paths of a ball of radius `r` that touches both bodies `a` and `b`.
With `fill` the ball lies outside both and fills the corner between them. Otherwise it lies inside both and fillets
the edge they share. We keep only the paths whose midpoint `have_` accepts. -/
def ways (a b : Shape) (r : Float) (fill : Bool) (have_ : Pt → Bool := fun _ => true) : Array Spine := Id.run do
  let signs := fun (s : Shape) => s.skins.map fun k => if k.looksOut s.side (r * 1e-4) == fill then 1.0 else -1.0
  let sa := signs a; let sb := signs b
  let jobs := (Array.range a.skins.size).flatMap fun i => (Array.range b.skins.size).map fun j =>
    Task.spawn fun _ => spines a.skins[i]! b.skins[j]! sa[i]! sb[j]! r
  return (jobs.flatMap Task.get).filter fun s => have_ (s.path 0.5)

/-- `leaning s x y gx gy r` is the list of centre paths of a ball of radius `r` that touches the surface `s` and rests
on the edge shared by `x` and `y`, as where it rolls off the end of one of them. Each of the three surfaces comes with
the side the ball is on, and `gx` and `gy` are the grids of the last two. The ball rests on the edge as long as the
direction from the edge to its centre lies between the normals of those two surfaces. Where it no longer does, it
touches one of them and continues as `spines` finds it. -/
def leaning (s x y : Skin × Float) (gx gy : Grid) (r : Float) : Array Spine := Id.run do
  let a : Skin := s.1; let a' : Skin := a.moved (if s.2 > 0 then r else -r)
  let square := fun (k : Skin × Float) (u v : Float) => ((k.1.normal u v).unit.smul (if k.2 > 0 then 1 else -1) : Pt)
  let (l, size) := crossed x.1 y.1 gx gy
  let n := 64
  let mut out : Array Spine := #[]
  for f in l do
    -- At a parameter of the edge, this gives the edge's point, the parameters on the first surface where the ball
    -- touches it, and how far it is from where the resting ends, which is negative past that.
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
    -- This is where the resting ends, found between a parameter where it rests and one where it does not.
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

/-- `s.part a b` is the part of the centre path `s` from parameter `a` to parameter `b`. -/
def Spine.part (s : Spine) (a b : Float) : Spine :=
  let f := fun (g : Path) (t : Float) => g (a + (b - a) * t)
  ⟨f s.path, f s.a, f s.b, s.r⟩

/-- `s.touches a b t` says whether the ball, lying outside the two bodies `a` and `b`, touches both at the point of its
path with parameter `t`. It does when, at each contact point, the body lies a little past the point and not a little
before it. -/
def Spine.touches (s : Spine) (a b : Pt → Float) (t : Float) : Bool :=
  let c := s.path t; let h := s.r * 1e-6
  let on := fun (side : Pt → Float) (w : Pt) => side (c + w.smul (s.r + h)) < 0 && side (c + w.smul (s.r - h)) > 0
  on a (s.a t) && on b (s.b t)

/-- `rolling l a b` is the list of centre paths of a ball that rolls on from surface to surface where they meet
smoothly. Each path in `l` was found over the whole of a surface, also where the body has another surface there.
Where one path ends at its surface's boundary, the ball there is on the next surface's path too. We split that path
there and keep only the pieces on which the ball touches both bodies. -/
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

/-- The region between the ball and the corner along some of its centre paths, within `reach` of the ball's centre.
Where a curve goes on past what it fillets, `real` decides by the point on the curve. We store sample points on each
path and their bounding boxes here, since a point function that held them itself would recompute them all at every
point where it is evaluated. -/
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
  -- This is each path's bounding box, grown by all that it can reach.
  let boxes := places.map fun q =>
    let step := (Array.range n).foldl (fun m i => max m (q[i + 1]! - q[i]!).len) 0 + reach
    let g : Pt := ⟨step, step, step⟩
    (q.foldl lower q[0]! - g, q.foldl upper q[0]! + g)
  let lo := places.foldl (fun m q => q.foldl lower m) places[0]![0]!
  let hi := places.foldl (fun m q => q.foldl upper m) places[0]![0]!
  { l, reach, real, places, boxes := .of boxes, lo, hi }

/-- `g.over p` is the list of paths near the point `p`. Each is given by its index, the parameter of its nearest point
to `p`, and the distance to that point. -/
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

/-- `g.at_ p` is a function of the point `p` that is negative inside the region `g`. -/
def Wedge.at_ (g : Wedge) (p : Pt) : Float :=
  let ⟨l, reach, real, _, _, lo, hi⟩ := g
  Id.run do
    let away := (p - ⟨max lo.x (min hi.x p.x), max lo.y (min hi.y p.y), max lo.z (min hi.z p.z)⟩).len
    if away > 2 * reach then return away - reach
    -- This is the region between the corner and the ball at a point of one path.
    let from_ := fun (k : Nat) (t : Float) =>
      let s := l[k]!
      let w := p - s.path t; let e := w.len; let x := s.a t; let y := s.b t
      -- These are the components of `w` along the two contact directions.
      let c := x.dot y; let k := 1 / (1 - c * c + 1e-300)
      let u := (w.dot x - c * w.dot y) * k; let v := (w.dot y - c * w.dot x) * k
      let o := max (max (s.r - e) (e - reach)) (max (-u) (-v))
      if o < 0 && !real s t then -o else o
    let mut best := 1e300; let mut at_ := (0, 0.0)
    let mut out := 1e300
    for (k, t, e) in g.over p do
      if e < best then best := e; at_ := (k, t)
      -- Each path covers what lies beside it, and the nearest one also covers what lies past its ends.
      if t > 0 && t < 1 && e < reach then out := min out (from_ k t)
    if best > reach then return min (best - reach) reach
    return min out (from_ at_.1 at_.2)

/-- `s.filled l reach real` is the body `s` with a corner filled by the ball along the centre paths `l`.
`Shape.rounded` instead cuts an edge back to the ball. -/
def Shape.filled (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  -- Where the body alone decides, we do not evaluate the corner, and likewise below.
  ⟨s.skins ++ l.map Spine.sheet, fun p => let d := s.side p; if d < 0 then d else min d (w.at_ p), false⟩
def Shape.rounded (s : Shape) (l : Array Spine) (reach : Float) (real : Spine → Float → Bool := fun _ _ => true) : Shape :=
  let w := wedge l reach real
  ⟨s.skins ++ l.map Spine.sheet, fun p => let d := s.side p; if d > 0 then d else max d (-(w.at_ p)), false⟩

/-- `s.footedAlong feet base r reach` is the fill that a ball leaves between two walls along `s`, down to the base
`base` that both walls stand on, where `base` is negative on the body's side. Its edge at the base is filleted by a ball
of radius `r` inside it, along `feet`, and that fillet continues around the fill from one wall's own fillet to the
other's. The result is a body to be united with the walls' bodies, whose edges there are already filleted. -/
def Spine.footedAlong (s : Spine) (feet : Array Spine) (base : Pt → Float) (r reach : Float) : Shape :=
  let fill := wedge #[s] reach
  -- This is how far in past that ball's middle the fill goes. The walls less `r` meet as much further from the fill's
  -- middle than the walls do as the ball's middle is than the fill.
  let deep := (reach / s.r - 1) * (s.r + r)
  let foot := wedge feet (deep + 2 * r)
  ⟨(feet.push s).map Spine.sheet, fun p =>
    let (k, t, e) := (foot.over p).foldl (fun (m : Nat × Float × Float) x => if x.2.2 < m.2.2 then x else m) (0, 0.0, 1e300)
    let here :=
      if e ≥ 1e300 then fill.at_ p else
        let f := feet[k]!; let w := p - f.path t; let x := f.a t; let y := f.b t; let c := x.dot y
        -- These are the components of `w` toward the fill and toward the base. With none toward the base, the point is
        -- beside the fill. Otherwise, below the ball's centre, it is within the ball or further in.
        let u := (w.dot x - c * w.dot y) / (1 - c * c); let v := (w.dot y - c * w.dot x) / (1 - c * c)
        if v ≤ 0 then fill.at_ p else if u ≤ 0 && t > 0 && t < 1 then -u - deep else e - r
    max (base p) here, false⟩

/-- `s.footed base r reach` is `Spine.footedAlong` on a body `base` whose boundary is the base the walls stand on, along
the centre paths found between the fill and that body. -/
def Spine.footed (s : Spine) (base : Shape) (r reach : Float) : Shape :=
  s.footedAlong (ways ⟨#[s.sheet], (wedge #[s] reach).at_, false⟩ base r false) base.side r reach

/-- `ballPatch c x y z r` is the patch of the surface of the ball with centre `c` and radius `r` where it touches three
surfaces at once, between the directions `x`, `y` and `z` from its centre to them. -/
def ballPatch (c x y z : Pt) (r : Float) : Skin :=
  ⟨fun u v => c + (turnTo (turnTo x y u) z v).smul r, .ball c r⟩

/-- `s.ballCorner c x y z r reach` is the body `s` with a corner where three rounded edges meet cut to the ball that
touches all three faces. -/
def Shape.ballCorner (s : Shape) (c x y z : Pt) (r reach : Float) : Shape :=
  let det := x.dot (y.cross z)
  ⟨s.skins.push (ballPatch c x y z r), fun p =>
    let w := p - c
    -- These are the components of `w` along each direction. The cut is where all of them are positive and the point
    -- lies past the ball.
    let a := w.dot (y.cross z) / det; let b := w.dot (z.cross x) / det; let g := w.dot (x.cross y) / det
    let cut := min (min (min a b) g) (min (w.len - r) (reach - w.len))
    max (s.side p) cut, false⟩

/-- `touching a b d da db dd r near` is the centre of a ball of radius `r` that touches the three surfaces `a`, `b` and
`d`, each on the given side, searched for from near the point `near`. It comes with the directions from the centre to
the three contact points. -/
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
