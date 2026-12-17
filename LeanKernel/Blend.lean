import LeanKernel.Roll

/-!
# Chamfers and blends

In this file we chamfer and blend edges with any cross-section.

Where two faces share an edge, each face has a direction into it from the edge, perpendicular to the edge. A blend
starts some distance in on one face and ends some distance in on the other, as far as requested at each point of the
edge. Between them it follows a cross-section defined once for the whole edge, in coordinates `(x, y)` that are
`(1, 0)` and `(0, 1)` at its two ends and `(0, 0)` at the edge. What changes is the material between the section and
the edge: it is cut away at a convex edge and filled in at a concave one.

## Main definitions

* `LeanKernel.Net.Section`: a cross-section of a blend.
* `LeanKernel.Net.Crease`: an edge that two faces share.
* `LeanKernel.Net.Shape.creases`: the edges of a body that a test selects.
* `LeanKernel.Net.Shape.blended`: a body with some of its edges chamfered or blended.

## Tags

chamfer, fillet, blend, conic, cross-section, edge
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- A cross-section from `(1, 0)` to `(0, 1)`, as a function of the cosine of the angle between the two directions
into the faces. -/
abbrev Section := Float → Float → Float × Float

namespace Section
/-- The straight section, which gives a chamfer. -/
def chord : Section := fun _ v => (1 - v, v)
/-- `conic w` is the conic tangent to both faces, with `w` the weight of its middle point. The parabola is
`conic 1`. -/
def conic (w : Float) : Section := fun _ v =>
  let a := (1 - v) * (1 - v); let c := v * v; let k := 1 / (a + c + 2 * w * v * (1 - v)); (a * k, c * k)
/-- The circular section. It is the circle tangent to both faces when it starts the same distance in on each. -/
def round : Section := fun c => conic ((1 - c) / 2).sqrt c
/-- The quartic section, with zero curvature where it meets the faces. -/
def even : Section := fun _ v =>
  let w := 1 - v; (w * w * w * w + 2 * w * w * w * v, v * v * v * v + 2 * v * v * v * w)
end Section

/-- An edge that two faces share. -/
structure Crease where
  path : Path
  /-- `a t d` and `b t d` are the points on the two faces a distance `d` in from the point `path t` of the edge. -/
  a : Float → Float → Pt
  b : Float → Float → Pt
  convex : Bool
  /-- The outward normals of the two faces along the edge. -/
  outA : Path
  outB : Path
  /-- Whether each face is flat. -/
  flat : Bool × Bool
instance : Inhabited Crease := ⟨⟨fun _ => default, fun _ _ => default, fun _ _ => default, true, fun _ => default, fun _ => default, (true, true)⟩⟩

/-- `s.creases pick` are the edges of `s` that `pick` selects, each over its full length and slightly beyond. -/
def Shape.creases (s : Shape) (pick : Pt → Bool) : Array Crease := Id.run do
  let outs := s.skins.map fun k => Task.spawn fun _ => let g := k.grid 1e300; (g.lo, g.hi)
  let boxes := outs.map Task.get
  let size := (boxes.foldl (fun m b => upper m b.2) boxes[0]!.2 - boxes.foldl (fun m b => lower m b.1) boxes[0]!.1).len / 1.7320508
  let h := size * 1e-5
  let grids := s.skins.map fun k => Task.spawn fun _ => k.grid (size / 16)
  -- These are the edges along boundaries that two surface patches share, and those where one patch passes through
  -- another.
  let borders := (seams s.skins size).filterMap fun e =>
    if e.owners.size != 2 then none else
      let k := e.knots[0]!; let l := e.knots.back!
      some (e.owners[0]!, e.owners[1]!, fun (t : Float) => ((e.on k l t).getD (if t < 0.5 then k else l)).par)
  let mut crossings := #[]
  -- The patches of a whole body meet only along their boundaries.
  if !s.plain.isWhole then for j in [0:s.skins.size] do for i in [0:j] do
    let a := s.skins[i]!; let b := s.skins[j]!
    let ga := grids[i]!.get; let gb := grids[j]!.get
    if meets ga.lo ga.hi gb.lo gb.hi then
      crossings := crossings.push (Task.spawn fun _ => (shared a b ga gb size).flatMap fun e => (e.evenly a b size).map fun f => (i, j, f))
  let jobs := (borders ++ crossings.flatMap Task.get).map fun (i, j, f) => Task.spawn fun _ => Id.run do
      let a := s.skins[i]!; let b := s.skins[j]!
      let up := fun (k : Skin) (u v : Float) => (k.normal u v).unit
      -- `both t` is a point on the edge and the directions from it within each patch, perpendicular to the edge.
      let both := fun (t : Float) => let x := f t; let n := up a x[0]! x[1]!; let m := up b x[2]! x[3]!; let e := (n.cross m).unit
        (a.at_ x[0]! x[1]!, e.cross n, e.cross m)
      -- Of the four quadrants around the edge, the body occupies either one or all but one. We record which one, and
      -- whether it is occupied.
      let n := 32
      let kinds := (Array.range n).map fun i =>
        let (p, x, y) := both ((i.real + 0.5) / n.real)
        if !((x.cross y).len > 1e-6) || !pick p then none else
          let l := #[(1.0, 1.0), (1, -1), (-1, 1), (-1, -1)]
          let has := l.map fun (a, b) => (s.side (p + (x.smul a + y.smul b).unit.smul (10 * h)) < 0 : Bool)
          let one := fun (is : Bool) => if (has.filter (· == is)).size = 1 then (has.findIdx? (· == is)).map fun k => (l[k]!, is) else none
          (one true).or (one false)
      let mut out := #[]
      let mut i := 0
      for _ in [0:n] do
        if i ≥ n then break
        let kind := kinds[i]!
        let mut k := i + 1
        for _ in [0:n] do if k < n && kinds[k]! == kind then k := k + 1
        let (from_, to) := (if i ≤ 1 then 0 else (i.real - 1) / n.real, if k + 1 ≥ n then 1 else (k.real + 1) / n.real)
        i := k
        let some ((sa, sb), convex) := kind | continue
        let f := fun (t : Float) => f (from_ + (to - from_) * t)
        let both := fun (t : Float) => both (from_ + (to - from_) * t)
        out := out.push (Id.run do
          let path := (tabled (fun t => (both t).1) (size * 1e-11)).at_
          let ia := (tabled (fun t => (both t).2.1.smul sa) 1e-11).at_
          let ib := (tabled (fun t => (both t).2.2.smul sb) 1e-11).at_
          -- A face's outward normal points away from the other face, or toward it at a concave edge.
          let out := fun (x y : Path) (t : Float) => let x := x t; let y := y t; (y - x.smul (x.dot y)).unit.smul (if convex then -1 else 1)
          let far := fun (k : Skin) (i : Nat) (w : Path) (t d : Float) =>
            let q := path t + (w t).smul d
            match k.form with
            | .plane .. => q
            | _ => let x := f t; let (u, v) := k.footOut q x[i]! x[i + 1]!; k.at_ u v
          let flat := fun (k : Skin) => match k.form with | .plane .. => true | _ => false
          return (⟨path, far a 0 ia, far b 2 ib, convex, out ia ib, out ib ia, (flat a, flat b)⟩ : Crease))
      return out
  return jobs.flatMap Task.get

/-- `r.at_ da db sec t` is the cross-section at the point `t` of the edge `r`. It is given by the edge point, the
vectors from it to the section's two ends, and the section itself. -/
def Crease.at_ (r : Crease) (da db : Pt → Float) (sec : Section) (t : Float) : Pt × Pt × Pt × (Float → Float × Float) :=
  let e := r.path t
  let x := r.a t (da e) - e; let y := r.b t (db e) - e
  (e, x, y, sec (x.unit.dot y.unit))

/-- `r.set da db` is the edge `r` with the ends of its section on each face computed in advance. On a curved face
these ends are searched for. -/
def Crease.set (r : Crease) (da db : Pt → Float) : Crease :=
  let known := fun (far : Float → Float → Pt) (d : Pt → Float) =>
    tabled (fun t => far t (d (r.path t))) (((r.path 0 - r.path 0.5).len + d (r.path 0.5)) * 1e-11)
  let r := if r.flat.1 then r else let l := known r.a da; { r with a := fun t _ => l.at_ t }
  if r.flat.2 then r else let l := known r.b db; { r with b := fun t _ => l.at_ t }

def Crease.sheet (r : Crease) (da db : Pt → Float) (sec : Section) : Skin :=
  ⟨fun u v => let (e, x, y, g) := r.at_ da db sec u; let (a, b) := g v; e + x.smul a + y.smul b, .spline⟩

/-- The regions between some edges and their sections. With each edge we store sample points on it, how far in it
reaches and the box it lies within, so that they are computed once. -/
structure Blends where
  da : Pt → Float
  db : Pt → Float
  sec : Section
  rows : Array (Crease × Array Pt × Float × Pt × Pt)

def between_ (l : Array Crease) (da db : Pt → Float) (sec : Section) : Blends :=
  let n := 24
  let rows := l.map fun r =>
    let q := (Array.range (n + 1)).map fun i => r.path (i.real / n.real)
    let reach := q.foldl (fun m p => max m (max (da p) (db p))) 0
    let step := (Array.range n).foldl (fun m i => max m (q[i + 1]! - q[i]!).len) 0 + 1.5 * reach
    let g : Pt := ⟨step, step, step⟩
    (r, q, reach, q.foldl lower q[0]! - g, q.foldl upper q[0]! + g)
  { da, db, sec, rows }

/-- `b.at_ p` is negative when `p` is inside the regions `b`. -/
def Blends.at_ (b : Blends) (p : Pt) : Float :=
  let ⟨da, db, sec, rows⟩ := b
  let n := 24
  Id.run do
    let mut best := 1e300
    for (r, q, reach, lo, hi) in rows do
      let away := (p - ⟨max lo.x (min hi.x p.x), max lo.y (min hi.y p.y), max lo.z (min hi.z p.z)⟩).len
      if away > 0 then best := min best (away + reach / 2); continue
      let mut d := 1e300; let mut j := 0
      for i in [0:n + 1] do
        let e := (q[i]! - p).len
        if e < d then d := e; j := i
      let t := nearest r.path p (j.real / n.real)
      let (e, x, y, g) := r.at_ da db sec t
      let w := p - e
      let xx := x.dot x; let yy := y.dot y; let c := x.dot y; let k := xx * yy - c * c
      if !(k > 1e-24 * reach.pow 4) then best := min best (w.len + 1e-12); continue
      let a := (w.dot x * yy - w.dot y * c) / k; let b := (w.dot y * xx - w.dot x * c) / k
      let along := (w - x.smul a - y.smul b).len
      let small := (min xx yy).sqrt
      -- A curved face may bulge slightly past the straight line between the edge and the section's end on it.
      let turn := max 0 (min (pi / 2) (Float.atan2 b a))
      let mut v0 := 0.0; let mut v1 := 1.0
      for _ in [0:50] do
        let v := (v0 + v1) / 2
        let (a, b) := g v
        if Float.atan2 b a < turn then v0 := v else v1 := v
      let (a', b') := g ((v0 + v1) / 2)
      let deep := ((a * a + b * b).sqrt - (a' * a' + b' * b').sqrt) * small
      let deep := if r.flat.1 then max deep (-b * small) else deep
      let deep := if r.flat.2 then max deep (-a * small) else deep
      -- A point past the ends of the edge is not inside.
      let past := if t ≤ 0 || t ≥ 1 then (if along > 1e-9 * reach then along else -1e300) else -1e300
      best := min best (max deep past)
    return best

/-- `s.blended pick da db sec first` chamfers or blends the edges of `s` that `pick` selects with the cross-section
`sec`, which starts `da` and `db` in on their two faces at each point. The first face is the one whose outward normal
satisfies `first`. -/
def Shape.blended (s : Shape) (pick : Pt → Bool) (da db : Pt → Float) (sec : Section := .round) (first : Pt → Bool := fun _ => true) : Shape :=
  let l := (s.creases pick).map fun r =>
    (if first (r.outA 0.5) then r else { r with a := r.b, b := r.a, outA := r.outB, outB := r.outA, flat := (r.flat.2, r.flat.1) }).set da db
  let cut := l.filter (·.convex); let fill := l.filter (!·.convex)
  let c := between_ cut da db sec; let f := between_ fill da db sec
  -- A fill at a concave edge ends where its edge does, with a face of its own, unless another fill continues from there.
  let caps := (Array.range fill.size).flatMap fun i => #[0.0, 1].filterMap fun t =>
    let (e, x, y, g) := fill[i]!.at_ da db sec t
    let near := 1e-6 * (x.len + y.len)
    let on := (Array.range fill.size).any fun j => #[0.0, 1].any fun t' => (i != j || t' != t) && (fill[j]!.path t' - e).len < near
    if on || near < 1e-300 then none else
      some (⟨fun u v => let (a, b) := g v; e + (x.smul a + y.smul b).smul u, .plane e (x.cross y).unit⟩ : Skin)
  ⟨s.skins ++ l.map (·.sheet da db sec) ++ caps, fun p => min (max (s.side p) (if cut.isEmpty then -1e300 else -(c.at_ p))) (if fill.isEmpty then 1e300 else f.at_ p), false⟩

end LeanKernel.Net
