import LeanKernel.Net

/-!
# Screw sweeps

In this file we construct the solid that a rigid body passes through as it moves along a screw motion.

In the body's own frame the screw motion never changes, since each of its points always moves the same way. So where
the swept solid can touch the body does not change either. On a face it touches along the curve where the face's normal
is perpendicular to that direction. Along a convex edge it touches on the parts where one face there moves forward and
the other back. The walls of the swept solid lie on what those curves sweep, and the rest of it lies on the body at its
start and end positions. A point is inside if the body covers it at some moment.

## Main definitions

* `Screw`: a screw motion.
* `level`: the curves on a surface where a function is zero.
* `silhouette`: the curves on a body that sweep out its walls under a motion.
* `tabledAll`: curves tabulated as polynomials through points on them.
* `Screw.sweep`: the solid a body sweeps along a screw motion.
* `convex`, `turned`: convex bodies and bodies of revolution.

## Tags

sweep, screw motion, swept volume, silhouette, rigid motion
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- A rotation about an axis with unit direction that rises as it turns, from the angle `start` to the angle
`stop`. -/
structure Screw where
  o : Pt := ⟨0, 0, 0⟩
  z : Pt := ⟨0, 0, 1⟩
  /-- How far the motion rises per full revolution. -/
  rise : Float
  start : Float
  stop : Float

namespace Screw
def move (s : Screw) (a : Float) (p : Pt) : Pt :=
  let d := p - s.o; let h := d.dot s.z; let w := d - s.z.smul h
  s.o + w.smul a.cos + (s.z.cross w).smul a.sin + s.z.smul (h + s.rise * a / (2 * pi))
def back (s : Screw) (a : Float) (p : Pt) : Pt :=
  let d := p - s.o; let h := d.dot s.z; let w := d - s.z.smul h
  s.o + w.smul a.cos - (s.z.cross w).smul a.sin + s.z.smul (h - s.rise * a / (2 * pi))
/-- The direction in which a point of the body moves. -/
def way (s : Screw) (p : Pt) : Pt := s.z.cross (p - s.o) + s.z.smul (s.rise / (2 * pi))
end Screw

/-! ### Where a function on a surface is zero -/

/-- `changes f a b` is where the function `f` changes sign between the parameters `a` and `b` in [0, 1], with `a` the
smaller, kept bracketed as in bisection. We use Ridders' method, which steps from the midpoint along the curve
`(p + q x) eʳˣ` through it and the two ends, so a smooth function converges in a few steps instead of sixty. Steps stay
a hair from each end, so that an end already at the root is closed in on from the other side. -/
def changes (f : Float → Float) (a b : Float) : Float := Id.run do
  let hair := 3e-16
  let mut a := a; let mut b := b; let mut fa := f a; let mut fb := f b
  for _ in [0:60] do
    if b - a < 3 * hair then break
    let m := (a + b) / 2; let fm := f m
    let d := fm * fm - fa * fb
    let x := if d > 0 then m + (m - a) * (if fa ≥ 0 then fm else -fm) / d.sqrt else m
    if decide (fm ≥ 0) == decide (fa ≥ 0) then
      a := m; fa := fm
    else
      b := m; fb := fm
    let x := max (a + hair) (min (b - hair) x)
    let fx := f x
    if decide (fx ≥ 0) == decide (fa ≥ 0) then
      a := x; fa := fx
    else
      b := x; fb := fx
  return (a + b) / 2

/-- The polylines where the function `g` on the unit square is zero, found from the edges of small grid cells that it
changes sign across. -/
def zeros (g : Float → Float → Float) (n : Nat := 48) : Array (Array (Float × Float)) := Id.run do
  -- The grid lines avoid round numbers, since a curve often passes through one.
  let place := fun (i : Nat) => if i = 0 then 0.0 else if i ≥ n then 1.0 else (i.real + 0.1237 * (1 + (i.real * 1.7).sin)) / n.real
  let xs := (Array.range (n + 1)).map place
  -- Where it is zero all along a border, its sign there is taken from a little way inside.
  let g := fun (u w : Float) =>
    let y := g u w
    if y.abs > 1e-9 then y else
      let inner := fun (x : Float) => max 1e-6 (min (1 - 1e-6) x)
      g (inner u) (inner w)
  let v := xs.map fun u => xs.map fun w => g u w
  -- We index cell edges so that the one along `u` at `(i, j)` is `2 (i (n + 1) + j)`, and the one along `v` is
  -- the next.
  let side := fun (along : Nat) (i j : Nat) => 2 * (i * (n + 1) + j) + along
  let mut at_ : Array (Option (Float × Float)) := Array.replicate (2 * (n + 1) * (n + 1)) none
  for i in [0:n + 1] do
    for j in [0:n + 1] do
      let here := (v[i]!)[j]! ≥ 0
      if i < n && here != ((v[i + 1]!)[j]! ≥ 0) then
        at_ := at_.set! (side 0 i j) (some (changes (fun u => g u xs[j]!) xs[i]! xs[i + 1]!, xs[j]!))
      if j < n && here != ((v[i]!)[j + 1]! ≥ 0) then
        at_ := at_.set! (side 1 i j) (some (xs[i]!, changes (fun w => g xs[i]! w) xs[j]! xs[j + 1]!))
  let mut links : Array (Nat × Nat) := #[]
  for i in [0:n] do
    for j in [0:n] do
      let l := #[side 0 i j, side 1 (i + 1) j, side 0 i (j + 1), side 1 i j].filter fun k => at_[k]!.isSome
      if l.size = 2 then links := links.push (l[0]!, l[1]!)
      if l.size = 4 then
        let m := g ((xs[i]! + xs[i + 1]!) / 2) ((xs[j]! + xs[j + 1]!) / 2) ≥ 0
        links := if m == ((v[i]!)[j]! ≥ 0) then links ++ #[(l[0]!, l[1]!), (l[2]!, l[3]!)] else links ++ #[(l[0]!, l[3]!), (l[1]!, l[2]!)]
  let mut near : Array (List Nat) := Array.replicate at_.size []
  for (a, b) in links do near := (near.modify a (b :: ·)).modify b (a :: ·)
  let mut out := #[]
  let mut done := Array.replicate at_.size false
  -- We collect the open polylines first, then the closed ones.
  for open_ in [true, false] do
    for k in [0:at_.size] do
      if done[k]! || near[k]!.isEmpty || (open_ && near[k]!.length != 1) then continue
      let mut row := #[k]
      done := done.set! k true
      for _ in [0:links.size] do
        match (near[row.back!]!).find? fun b => !done[b]! with
        | some b => row := row.push b; done := done.set! b true
        | none => break
      if !open_ then row := row.push k
      out := out.push (row.map fun k => (at_[k]!).getD (0, 0))
  return out

/-- A root of the function `f` between the bounds `lo` and `hi`, or near them, starting from the guess `x0`. -/
def zeroNear (f : Float → Float) (x0 lo hi : Float) : Float := Id.run do
  let mut x := x0
  for _ in [0:40] do
    let h := 1e-6
    let y := f x
    let d := (f (x + h) - f (x - h)) / (2 * h)
    let e := y / d
    if !e.isFinite then return x
    let w := (hi - lo).abs + 1e-3
    x := max (lo - w) (min (hi + w) (x - max (-w) (min w e)))
    if e.abs < 1e-15 then break
  return x

/-- `level s g` is the list of curves on the surface `s` where the function `g` is zero, each smooth in its parameter.
We split each curve wherever it has turned far from its starting direction, and parametrize each piece evenly along the
chord between its ends. -/
def level (s : Skin) (g : Float → Float → Float) : Array (Float → Float × Float) := Id.run do
  let mut most := 0.0
  for i in [0:9] do for j in [0:9] do most := max most (g (i.real / 8) (j.real / 8)).abs
  if most < 1e-9 then return #[]
  let mut out := #[]
  for row in zeros g do
    -- Coincident points count as one.
    let all := row.map fun (u, v) => (u, v, s.at_ u v)
    let mut long := 0.0
    for i in [1:all.size] do long := long + ((all[i]!).2.2 - (all[i - 1]!).2.2).len
    -- Points that all lie at one degenerate point of the surface form no curve.
    if long < 1e-7 * (s.at_ 0 0 - s.at_ 0.5 0.5).len then continue
    let mut l := #[all[0]!]
    for x in all do
      if (x.2.2 - (l.back!).2.2).len > 1e-3 * long then l := l.push x
    -- We keep its actual end point.
    if l.size > 1 then l := l.pop.push all.back!
    if l.size < 2 then continue
    let mut i := 0
    for _ in [0:l.size] do
      if i + 1 ≥ l.size then break
      let p := (l[i]!).2.2
      let first := ((l[i + 1]!).2.2 - p).unit
      let mut j := i + 1
      for _ in [0:l.size] do
        if j + 1 ≥ l.size || ((l[j + 1]!).2.2 - (l[j]!).2.2).unit.dot first < 0.6 then break
        j := j + 1
      -- We leave no short leftover piece at the end.
      if j + 4 ≥ l.size && (Array.range (l.size - 1 - j)).all fun k => ((l[j + k + 1]!).2.2 - (l[j + k]!).2.2).unit.dot first > 0.4 then j := l.size - 1
      let part := l.extract i (j + 1)
      let span := (part.back!).2.2 - p
      let d := span.unit; let len := span.len
      let far := part.map fun x => (x.2.2 - p).dot d
      out := out.push fun (t : Float) => Id.run do
        if t ≤ 0 then return ((part[0]!).1, (part[0]!).2.1)
        if t ≥ 1 then return ((part.back!).1, (part.back!).2.1)
        let c := t * len
        let k := Id.run do
          for k in [1:part.size] do if far[k]! ≥ c then return k
          return part.size - 1
        let a := part[k - 1]!; let b := part[k]!
        let m := (c - far[k - 1]!) / (far[k]! - far[k - 1]!)
        let mut u := a.1 + m * (b.1 - a.1); let mut v := a.2.1 + m * (b.2.1 - a.2.1)
        let w := (b.1 - a.1).abs + (b.2.1 - a.2.1).abs + 1e-6
        for _ in [0:30] do
          let h := 1e-6
          let y := g u v
          let gu := (g (u + h) v - g (u - h) v) / (2 * h); let gv := (g u (v + h) - g u (v - h)) / (2 * h)
          let (su, sv) := s.rates u v
          let e := (s.at_ u v - p).dot d - c
          let det := gu * sv.dot d - gv * su.dot d
          let du := (y * sv.dot d - gv * e) / det; let dv := (gu * e - y * su.dot d) / det
          if !(du.isFinite && dv.isFinite) then break
          let q := min 1 (w / (max du.abs dv.abs + 1e-300))
          u := u - q * du; v := v - q * dv
          if du.abs + dv.abs < 1e-14 then break
        return (u, v)
      i := j
  return out

/-- `s.looksOut side h` is `true` when the surface `s` of a body has its normal pointing outward. We decide this where
the surface bounds the body, wherever that is on it. -/
def Skin.looksOut (s : Skin) (side : Pt → Float) (h : Float) : Bool := Id.run do
  let at_ := fun (u v : Float) => let p := s.at_ u v; let n := (s.normal u v).unit.smul h; (side (p - n), side (p + n))
  let first := #[(0.5, 0.5), (0.31, 0.62), (0.67, 0.29)].map fun (u, v) => at_ u v
  for (a, b) in first do if (a < 0) != (b < 0) then return a < 0
  for i in [0:64] do
    let (a, b) := at_ (((i / 8).real + 0.47) / 8) (((i % 8).real + 0.53) / 8)
    if (a < 0) != (b < 0) then return a < 0
  -- Where it bounds the body nowhere, we decide by the direction in which the side function increases.
  return first.foldl (fun m (a, b) => m + b - a) 0.0 > 0

/-- A curve that is slow to evaluate, tabulated as polynomials through points on it. -/
structure Table where
  pts : FloatArray
  parts : Nat
deriving Inhabited

/-- Here `i` is the index of the coordinates of the first of the piece's nine points. -/
def Table.sum (pts : FloatArray) (i : Nat) (y x1 x2 x3 all w : Float) : Nat → Pt
  | 0 => let m := 1 / all; ⟨x1 * m, x2 * m, x3 * m⟩
  | n + 1 =>
    let k := 8 - n
    let e := y - k.real
    let j := i + 3 * k
    if e == 0 then ⟨pts.get! j, pts.get! (j + 1), pts.get! (j + 2)⟩ else
      let c := w / e
      -- The weights are 1, -8, 28, …
      Table.sum pts i y (x1 + c * pts.get! j) (x2 + c * pts.get! (j + 1)) (x3 + c * pts.get! (j + 2)) (all + c) (-w * (8 - k.real) / (k.real + 1)) n
def Table.at_ (g : Table) (t : Float) : Pt :=
  let x := t * g.parts.real
  let i := min (g.parts - 1) (max 0 x).floor.toUInt64.toNat
  Table.sum g.pts (i * 24) ((x - i.real) * 8) 0 0 0 0 1 9

/-- `tabledAll f tols` is the list of tables of some curves evaluated together at each parameter. Each table has enough
pieces to follow its curve as accurately as the curve is known, which is to its `tol`. Where doubling the pieces brings
one within ten times that but does not halve its error, it has the number of pieces that followed it best. The error
left then is the accuracy of its evaluated points. More pieces only follow that, and get worse the more there are. A
curve that gets that close with no number of pieces uses the most pieces there are. It has points known less precisely,
as where a path ends, and those spoil the piece they are in, however close all the others are. -/
def tabledAll (f : Float → Array Pt) (tols : Array Float) : Array Table := Id.run do
  let mut pts : Array (Array Pt) := (Array.range 9).map fun i => f (i.real / 8)
  let mut parts := 1
  let table := fun (rows : Array (Array Pt)) (n k : Nat) => (⟨floats (rows.map fun (x : Array Pt) => x[k]!), n⟩ : Table)
  -- For each curve we keep the best table so far, its error, and whether that table is final.
  let mut best : Array (Table × Float × Bool) := (Array.range tols.size).map fun (k : Nat) => (table pts 1 k, 1e300, false)
  for _ in [0:7] do
    let n := parts; let m := 2 * n * 8
    let l := pts; let had := best
    let finer : Array (Array Pt) := (Array.range (m + 1)).map fun i => if i % 2 = 0 then l[i / 2]! else f (i.real / m.real)
    best := (Array.range tols.size).map fun (k : Nat) =>
      let (t, least, kept) := had[k]!; let tol := tols[k]!
      if kept then (t, least, true) else
        let old := table l n k
        let bad := (Array.range (m / 2)).foldl (fun (b : Float) (i : Nat) => max b (old.at_ ((2 * i + 1).real / m.real) - finer[2 * i + 1]![k]!).len) 0
        if bad < tol then (table finer (2 * n) k, bad, true)
        else if bad < least then (old, bad, decide (bad < 10 * tol) && decide (bad > 0.5 * least))
        else (t, least, decide (least < 10 * tol))
    pts := finer; parts := 2 * n
    if best.all fun (x : Table × Float × Bool) => x.2.2 then break
  let rows := pts; let n := parts
  return (Array.range tols.size).map fun (k : Nat) =>
    let (t, _, kept) := best[k]!
    if kept then t else table rows n k
def tabled (f : Path) (tol : Float) : Table := (tabledAll (fun t => #[f t]) #[tol])[0]!

/-- The segments, within the planar surface `s`, of the line where the linear function `h` of space is zero. -/
def across (s : Skin) (z : Pt) (h : Pt → Float) (size : Float) : Array (Pt × Pt) := Id.run do
  let o := s.at_ 0.5 0.5
  let x := z.across; let y := z.cross x
  let g := x.smul ((h (o + x.smul size) - h o) / size) + y.smul ((h (o + y.smul size) - h o) / size)
  if g.len * size < 1e-9 * (way0 h o size) then return #[]
  let d := z.cross g.unit
  let mut l : Array Pt := #[]
  for side in [0:4] do
    let n := 64
    let f := fun (t : Float) => h (s.border side t)
    for i in [1:n + 1] do
      let a := (i - 1).real / n.real; let b := i.real / n.real
      if (f a ≥ 0) != (f b ≥ 0) then
        let mut a := a; let mut b := b
        let s0 := f a ≥ 0
        for _ in [0:54] do
          let m := (a + b) / 2
          if (f m ≥ 0) == s0 then a := m else b := m
        l := l.push (s.border side ((a + b) / 2))
      else if (f b).abs < 1e-13 * size * g.len then l := l.push (s.border side b)
  -- We project each point onto the line itself.
  l := l.map fun p => p - g.smul (h p / g.dot g)
  let l' := l.qsort fun p q => p.dot d < q.dot d
  let mut out := #[]
  for i in [1:l'.size] do
    let p := l'[i - 1]!; let q := l'[i]!
    if (q - p).len < 1e-8 * size then continue
    let m := p.mix q 0.4871
    let inside := #[(0.5, 0.5), (0.2, 0.3), (0.8, 0.3), (0.2, 0.8), (0.8, 0.8)].any fun (u, v) =>
      let (u, v) := s.foot m u v
      (s.at_ u v - m).len < 1e-8 * size
    if inside then out := out.push (p, q)
  return out
where way0 (h : Pt → Float) (o : Pt) (size : Float) : Float := (h o).abs + (h (o + ⟨size, size, size⟩)).abs + 1e-300

/-- `silhouette body way` is the list of curves on a body, whose surfaces are its whole boundary, that sweep out its
walls under a motion. Here `way` gives the direction in which each point of the body moves. -/
def silhouette (body : Shape) (way : Pt → Pt) : Array Path := Id.run do
  let skins := body.skins
  let mut lo := (skins[0]!).at_ 0.5 0.5; let mut hi := lo
  for s in skins do
    for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1), (0.5, 0.5), (0, 0.5), (1, 0.5), (0.5, 0), (0.5, 1)] do
      lo := lower lo (s.at_ u v); hi := upper hi (s.at_ u v)
  let size := (hi - lo).len
  let outs := skins.map fun s => s.looksOut body.side (size * 1e-5)
  let mut out : Array Path := #[]
  for s in skins do
    let speed := (way (s.at_ 0.5 0.5)).len + 1e-300
    if let .plane _ z := s.form then
      for (p, q) in across s z (fun p => z.dot (way p)) size do out := out.push (line p q)
      continue
    for f in level s fun u v => (s.normal u v).unit.dot (way (s.at_ u v)) / speed do
      let g := tabled (fun t => let (u, v) := f t; s.at_ u v) (size * 1e-11)
      out := out.push g.at_
  for e in seams skins size do
    if e.owners.size != 2 then continue
    let first := e.knots[0]!; let last := e.knots.back!
    -- This is the edge as a function of a parameter from 0 to 1, with the two outward directions there.
    let at_ := fun (t : Float) => if t ≤ 0 then first else if t ≥ 1 then last else
      let i := min (e.knots.size - 2) (t * (e.knots.size - 1).real).floor.toUInt64.toNat
      let a := e.knots[i]!; let b := e.knots[i + 1]!
      -- We find the point by bisection between the two knots it lies between.
      Id.run do
        let mut a := a; let mut b := b
        let mut x := i.real / (e.knots.size - 1).real; let mut y := (i + 1).real / (e.knots.size - 1).real
        for _ in [0:48] do
          let some m := e.on a b 0.5 | return a
          let z := (x + y) / 2
          if t < z then b := m; y := z else a := m; x := z
        return a
    -- This is the outward normal of either surface and the point there, this far inside it. At a degenerate point
    -- there is none.
    let within := fun (far : Float) (k : Knot) (slot : Nat) =>
      let j := e.owners[slot]!; let s := skins[j]!
      let in_ := fun (x : Float) => max far (min (1 - far) x)
      let u := in_ k.par[2 * slot]!; let v := in_ k.par[2 * slot + 1]!
      let n := (s.normal u v).unit
      (if outs[j]! then n else -n, s.at_ u v)
    let normal := fun (k : Knot) (slot : Nat) => (within 1e-7 k slot).1
    let m := at_ 0.4871
    let n0 := normal m 0; let n1 := normal m 1
    let smooth := (n0.cross n1).len < 1e-6
    -- The edge is convex where, a little off the edge, the body is on the inner side of both faces.
    let p := m.p - (n0 + n1).unit.smul (size * 1e-5)
    let q := m.p + (n0 + n1).unit.smul (size * 1e-5)
    let off := (n0 - n1).unit.smul (size * 1e-5)
    if !smooth && !(body.side p < 0 && body.side q > 0 && body.side (m.p + off) > 0 && body.side (m.p - off) > 0) then continue
    let speed := (way m.p).len + 1e-300
    -- This is how fast either face moves outward along the edge. Where one moves within itself there, we take its
    -- speed a little inside, where it does the same.
    let g := fun (slot : Nat) (t : Float) =>
      let k := at_ t; let x := (normal k slot).dot (way k.p) / speed
      if x.abs > 1e-9 then x else let (n, p) := within 1e-6 k slot; n.dot (way p) / speed
    let mut cuts : Array Float := #[0, 1]
    for slot in [0, 1] do
      let n := 64
      let l := (Array.range (n + 1)).map fun i => g slot (i.real / n.real)
      if l.all (·.abs < 1e-9) then continue
      for i in [1:n + 1] do
        if (l[i - 1]! ≥ 0) != (l[i]! ≥ 0) then
          let mut a := (i - 1).real / n.real; let mut b := i.real / n.real
          for _ in [0:50] do
            let m := (a + b) / 2
            if (g slot m ≥ 0) == (l[i - 1]! ≥ 0) then a := m else b := m
          cuts := cuts.push ((a + b) / 2)
    let l := cuts.qsort (· < ·)
    for i in [1:l.size] do
      let a := l[i - 1]!; let b := l[i]!
      if b - a < 1e-7 then continue
      let m := (a + b) / 2
      if g 0 m * g 1 m < -1e-18 then
        let j := e.owners[0]!
        -- We take the surface's boundary itself, at the edge's parameters there.
        let ka := at_ a; let kb := at_ b
        let byU := (kb.par[0]! - ka.par[0]!).abs > (kb.par[1]! - ka.par[1]!).abs
        let s := skins[j]!
        out := out.push fun t => s.at_ (if byU then ka.par[0]! + (kb.par[0]! - ka.par[0]!) * t else ka.par[0]!)
          (if byU then ka.par[1]! else ka.par[1]! + (kb.par[1]! - ka.par[1]!) * t)
  return out

/-- `dip f a x b fx` is the minimum of the function `f` between `a` and `b`, or some negative value there, found from
a point `x` in between that is lower than both. Each step goes to the vertex of the parabola through the three lowest
points, or otherwise follows golden-section search. -/
def dip (f : Float → Float) (a x b fx : Float) : Float := Id.run do
  let mut a := a; let mut b := b; let mut x := x; let mut fx := fx
  let mut w := x; let mut fw := fx; let mut v := x; let mut fv := fx
  let mut d := b - a; let mut e := b - a
  for _ in [0:40] do
    let m := (a + b) / 2
    let tol := 1e-9
    if fx < 0 || (x - m).abs ≤ 2 * tol - (b - a) / 2 then break
    let r := (x - w) * (fx - fv); let q := (x - v) * (fx - fw)
    let p := (x - v) * q - (x - w) * r; let q := 2 * (q - r)
    let s := -p / q
    let last := e
    e := d
    if q != 0 && s.abs < 0.5 * last.abs && a < x + s && x + s < b then d := s
    else e := if x < m then b - x else a - x; d := 0.3819660112501051 * e
    let u := if d.abs ≥ tol then x + d else if d > 0 then x + tol else x - tol
    let fu := f u
    if fu ≤ fx then
      if u < x then b := x else a := x
      v := w; fv := fw; w := x; fw := fx; x := u; fx := fu
    else
      if u < x then a := u else b := u
      if fu ≤ fw || w == x then v := w; fv := fw; w := u; fw := fu
      else if fu ≤ fv || v == x || v == w then v := u; fv := fu
  return fx

/-- `least f rate n` determines whether the function `f` goes negative on [0, 1]. It returns some negative value
there, or else the minimum. The function changes no faster than `rate`, so from a value well above zero we can skip a
long stretch. -/
def least (f : Float → Float) (rate : Float) (n : Nat) : Float := Id.run do
  let h := 1 / n.real
  let mut a := 0.0; let mut b := 0.0          -- These are the last two points.
  let mut fa := 1e300; let mut fb := f 0
  if fb < 0 then return fb
  let mut best := fb
  for _ in [0:4 * n + 4] do
    let last := b ≥ 1
    let c := if last then 1 else min 1 (b + max (fb / rate * 0.999) h)
    let fc := if last then 1e300 else f c
    if fc < 0 then return fc
    if fb ≤ fa && fb ≤ fc && fb < rate * (c - a) then
      let y := dip f a b c fb
      if y < 0 then return y
      best := min best y
    if last then break
    best := min best fc
    a := b; fa := fb; b := c; fb := fc
  return best

/-- The solid that a body sweeps along a screw motion. Its end caps are omitted if they are `clear` of all it is
combined with. -/
def Screw.sweep (s : Screw) (body : Shape) (clear : Bool := false) : Shape :=
  let turn := s.stop - s.start
  let n := max 1 (turn.abs / (pi * 0.75)).ceil.toUInt64.toNat
  let at_ := fun (k : Nat) (v : Float) => s.start + turn * (k.real + v) / n.real
  let walls := (silhouette body s.way).flatMap fun c => (Array.range n).map fun k =>
    (⟨fun u v => s.move (at_ k v) (c u), .spline⟩ : Skin)
  let put := fun (a : Float) => body.skins.map fun k => (⟨fun u v => s.move a (k.at_ u v), k.form.map (s.move a)⟩ : Skin)
  let ends := if clear then #[] else put s.start ++ put s.stop
  ⟨walls ++ ends, fun p => least (fun t => body.side (s.back (s.start + turn * t) p)) (turn.abs * (s.way p).len + 1e-300) (max 64 (turn.abs * 256).ceil.toUInt64.toNat), false⟩

/-! ### Bodies -/

/-- A planar face through some vertices. It is one surface for three or four vertices, and otherwise a piece for each
side. -/
def facet (l : Array Pt) : Array Skin :=
  let n := ((l[1]! - l[0]!).cross (l[2]! - l[0]!)).unit
  if l.size = 3 then #[ruled (fun _ => l[0]!) (line l[1]! l[2]!) (.plane l[0]! n)]
  else if l.size = 4 then #[ruled (line l[0]! l[1]!) (line l[3]! l[2]!) (.plane l[0]! n)]
  else lid (l.foldl (fun s p => s + p.smul (1 / l.size.real)) ⟨0, 0, 0⟩) (sides l)

/-- A convex body, given by the vertices of its faces. -/
def convex (faces : Array (Array Pt)) : Shape :=
  let all := faces.flatten
  let m := all.foldl (fun s p => s + p.smul (1 / all.size.real)) ⟨0, 0, 0⟩
  let planes := faces.map fun l =>
    let n := ((l[1]! - l[0]!).cross (l[2]! - l[0]!)).unit
    (l[0]!, if n.dot (l[0]! - m) > 0 then n else -n)
  ⟨faces.flatMap facet, fun p => planes.foldl (fun d (o, n) => max d ((p - o).dot n)) (-1e300), false⟩

/-- The body between two faces whose vertices correspond in order. -/
def between (a b : Array Pt) : Shape :=
  convex (#[a, b] ++ (Array.range a.size).map fun i => let j := (i + 1) % a.size; #[a[i]!, a[j]!, b[j]!, b[i]!])

/-- The distance from a point of the half-plane to a segment of a profile. -/
def Turned.far (g : Turned) (p : Float × Float) : Float := match g with
  | .line (a, b) (c, d) =>
    let (x, y) := (c - a, d - b)
    let t := max 0 (min 1 (((p.1 - a) * x + (p.2 - b) * y) / (x * x + y * y)))
    ((p.1 - a - t * x).pow 2 + (p.2 - b - t * y).pow 2).sqrt
  | .arc (a, b) r t0 t1 =>
    let (x, y) := (p.1 - a, p.2 - b)
    let t := Float.atan2 y x
    let m := (t0 + t1) / 2
    let t := t - 2 * pi * ((t - m) / (2 * pi)).round
    if (t - m).abs ≤ (t1 - t0).abs / 2 then ((x * x + y * y).sqrt - r).abs
    else min ((x - r * t0.cos).pow 2 + (y - r * t0.sin).pow 2).sqrt ((x - r * t1.cos).pow 2 + (y - r * t1.sin).pow 2).sqrt

/-- The number of times a horizontal ray from the point `p`, pointing away from the axis, crosses the segment `g`. -/
def Turned.met (g : Turned) (p : Float × Float) : Nat := match g with
  | .line (a, b) (c, d) => if (b > p.2) != (d > p.2) && p.1 < a + (p.2 - b) / (d - b) * (c - a) then 1 else 0
  | .arc (a, b) r t0 t1 =>
    -- We split the arc into pieces that only rise or only fall.
    let y0 := fun (t : Float) => b + r * t.sin
    let cuts := (Array.range 9).map fun k => (k.real - 4) * pi + pi / 2
    let lo := min t0 t1; let hi := max t0 t1
    let l := #[lo] ++ cuts.filter (fun t => lo < t && t < hi) ++ #[hi]
    (Array.range (l.size - 1)).foldl (init := 0) fun n i =>
      let s := l[i]!; let e := l[i + 1]!
      if (y0 s > p.2) != (y0 e > p.2) then
        let d := p.2 - b
        let w := (max 0 (r * r - d * d)).sqrt
        let x := if ((s + e) / 2).cos > 0 then a + w else a - w
        if p.1 < x then n + 1 else n
      else n

/-- A body of revolution about a frame's third axis, given by its closed profile in the half-plane, with profile
segments along the axis left out. -/
def turned (f : Frame) (l : Array Turned) (about : Frame := f) : Shape :=
  ⟨l.flatMap (·.skins about), fun p =>
    let q := f.back p
    let w := ((q.x * q.x + q.y * q.y).sqrt, q.z)
    let d := l.foldl (fun d g => min d (g.far w)) 1e300
    if (l.foldl (fun n g => n + g.met w) 0) % 2 = 1 then -d else d, false⟩

def outline (l : Array (Float × Float)) : Array Turned :=
  (Array.range l.size).filterMap fun i =>
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    if a.1 == 0 && b.1 == 0 then none else some (.line a b)

end LeanKernel.Net
