import LeanKernel.Net
import LeanKernel.Tol

/-!
# Triangles of solids bounded by surfaces of any kind

In this file the faces of a `Net` are cut into triangles. The points of an edge are the same for the two faces that meet
there, so the triangles close up without gaps. All of it is in floating point, and approximate.

Each face is cut up in the two parameters of its surface: the points of its edges and some points inside are joined to
triangles with no point within the circle through the corners of another (Delaunay), then the edges that are missing are
brought in by exchanging diagonals (Sloan).

## Main definitions

* `LeanKernel.Net.Mesh`: triangles, with normals.
* `LeanKernel.Net.Net.mesh`: the triangles of a solid.

## Tags

mesh, triangulation, Delaunay
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- Triangles, each three places in the arrays of points and of outward normals. -/
structure Mesh where
  points : Array Pt := #[]
  normals : Array Pt := #[]
  triangles : Array (Nat × Nat × Nat) := #[]
  /-- How many of the triangles, from the first on, are of curved faces. The others are of flat ones. -/
  skin : Nat := 0
  /-- Lines for a picture: the edges where the surface has a crease, and on a loft where matched corners go. -/
  lines : Array (Array Pt) := #[]
  /-- For each face, in the order of the triangles, the number of the sheet it lies on and of its first triangle. -/
  faces : Array (Nat × Nat) := #[]
deriving Inhabited

/-! ### Triangles in the plane -/

abbrev Flat := Float × Float

/-- Twice the area of the triangle, positive where it is counterclockwise. -/
@[inline] def turn (a b c : Flat) : Float := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Whether `d` is within the circle through the corners of the counterclockwise triangle `a b c`. -/
def inCircle (a b c d : Flat) : Bool :=
  let f := fun (p : Flat) => let x := p.1 - d.1; let y := p.2 - d.2; (x, y, x * x + y * y)
  let (ax, ay, aa) := f a; let (bx, by', bb) := f b; let (cx, cy, cc) := f c
  ax * (by' * cc - bb * cy) - ay * (bx * cc - bb * cx) + aa * (bx * cy - by' * cx) > 0

/-- Triangles over points in the plane: for each side, in the way round of its triangle, the third corner. -/
structure Trio where
  at_ : Array Flat
  third : Std.HashMap (Nat × Nat) Nat := {}
  /-- For each point another one that a side goes to from it. -/
  to : Array Nat

namespace Trio

def put (t : Trio) (a b c : Nat) : Trio :=
  { t with
    third := ((t.third.insert (a, b) c).insert (b, c) a).insert (c, a) b
    to := ((t.to.set! a b).set! b c).set! c a }

def drop (t : Trio) (a b c : Nat) : Trio := { t with third := ((t.third.erase (a, b)).erase (b, c)).erase (c, a) }

/-- Puts the other diagonal in place of the side from `a` to `b`, between the triangles with the third corners `p` and
`d`. -/
def flip (t : Trio) (a b p d : Nat) : Trio := (((t.drop a b p).drop b a d).put a d p).put d b p

/-- Exchanges the sides across from the new point `p` until no circle has a point in it. -/
def settle (t : Trio) (p : Nat) : Nat → List (Nat × Nat) → Trio
  | 0, _ | _, [] => t
  | n + 1, (a, b) :: rest => match t.third[(b, a)]? with
    | none => t.settle p n rest
    | some d =>
      if inCircle t.at_[a]! t.at_[b]! t.at_[p]! t.at_[d]! then (t.flip a b p d).settle p n ((a, d) :: (d, b) :: rest)
      else t.settle p n rest

/-- The triangle that the point `p` is in, looked for from the side from `a` to `b` on. -/
def find (t : Trio) (p : Flat) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _ => none
  | n + 1, a, b => do
    let c ← t.third[(a, b)]?
    if turn t.at_[a]! t.at_[b]! p < 0 then t.find p n b a
    else if turn t.at_[b]! t.at_[c]! p < 0 then t.find p n c b
    else if turn t.at_[c]! t.at_[a]! p < 0 then t.find p n a c
    else return (a, b, c)

/-- Adds the point numbered `p`. -/
def add (t : Trio) (p : Nat) (from_ : Nat) : Option Trio := do
  let (a, b, c) ← t.find t.at_[p]! (4 * t.at_.size + 16) from_ t.to[from_]!
  let t := (((t.drop a b c).put a b p).put b c p).put c a p
  return t.settle p (64 * t.at_.size + 64) [(a, b), (b, c), (c, a)]

/-- The sides that cross the way from `a` to `b`, which is no side. -/
def across (t : Trio) (a b : Nat) : Option (Array (Nat × Nat)) := do
  let l := fun (p : Nat) => turn t.at_[a]! t.at_[b]! t.at_[p]!
  -- The triangle at `a` that the way goes through.
  let mut x := t.to[a]!
  let mut y ← t.third[(a, x)]?
  for _ in [0:t.at_.size] do
    if l x < 0 && l y > 0 then break
    x := y; y ← t.third[(a, x)]?
  if !(l x < 0 && l y > 0) then none
  let mut out := #[]
  for _ in [0:4 * t.at_.size] do
    out := out.push (x, y)
    let d ← t.third[(y, x)]?
    if d == b then return out
    if l d > 0 then y := d else x := d
  none

/-- Makes the way from `a` to `b` a side. -/
def force (t : Trio) (a b : Nat) : Option Trio := do
  if t.third.contains (a, b) then return t
  let mut t := t
  let mut todo := (← t.across a b).toList
  let l := fun (t : Trio) (p : Nat) => turn t.at_[a]! t.at_[b]! t.at_[p]!
  for _ in [0:8 * todo.length * todo.length + 8] do
    match todo with
    | [] => break
    | (x, y) :: rest =>
      let p ← t.third[(x, y)]?; let q ← t.third[(y, x)]?
      let (px, py, pp, pq) := (t.at_[x]!, t.at_[y]!, t.at_[p]!, t.at_[q]!)
      if turn pp pq px * turn pp pq py < 0 then
        t := t.flip x y p q
        let beyond := p != a && p != b && q != a && q != b && l t p * l t q < 0
        todo := if beyond then rest ++ [(p, q)] else rest
      else todo := rest ++ [(x, y)]
  if t.third.contains (a, b) then return t else none

end Trio

/-- `cutUp loops more` is the triangles of the region to the left of the closed polygons `loops`, whose corners are
numbered one polygon after another, with the points `more` inside as well. -/
def cutUp (loops : Array (Array Flat)) (more : Array Flat) : Option (Array (Nat × Nat × Nat)) := do
  let given := loops.flatten ++ more
  let n := given.size
  -- The points are moved by next to nothing, so that no three are in line and no four on a circle.
  let some_ := fun (i : Nat) (k : Float) => let x := ((i.toFloat + 1) * k).sin * 43758.5453; (x - x.floor - 0.5) * Tol.corner / 4
  let pts := given.mapIdx fun i p => (p.1 + some_ i 12.9898, p.2 + some_ i 78.233)
  let first ← pts[0]?
  let lo := pts.foldl (fun m p => (min m.1 p.1, min m.2 p.2)) first
  let hi := pts.foldl (fun m p => (max m.1 p.1, max m.2 p.2)) first
  let far := 50 * (hi.1 - lo.1 + hi.2 - lo.2) + 1
  let pts := pts ++ #[(lo.1 - far, lo.2 - far), (hi.1 + far, lo.2 - far), ((lo.1 + hi.1) / 2, hi.2 + far)]
  let mut t : Trio := { at_ := pts, to := Array.replicate pts.size 0 }
  t := t.put n (n + 1) (n + 2)
  let mut last := n
  for i in [0:n] do
    t ← t.add i last
    last := i
  let mut sides : Array (Nat × Nat) := #[]
  let mut from_ := 0
  for l in loops do
    for i in [0:l.size] do sides := sides.push (from_ + i, from_ + (i + 1) % l.size)
    from_ := from_ + l.size
  let held : Std.HashSet (Nat × Nat) := sides.foldl (fun h (a, b) => (h.insert (a, b)).insert (b, a)) {}
  for (a, b) in sides do t ← t.force a b
  -- What a side has on its left is in the region, and so is what no side parts from it.
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out := #[]
  let mut todo := sides.toList
  for _ in [0:8 * n + 8 + 4 * sides.size] do
    match todo with
    | [] => break
    | (a, b) :: rest =>
      todo := rest
      if seen.contains (a, b) then continue
      let c ← t.third[(a, b)]?
      if a ≥ n || b ≥ n || c ≥ n then none
      seen := ((seen.insert (a, b)).insert (b, c)).insert (c, a)
      out := out.push (a, b, c)
      for (x, y) in [(b, c), (c, a), (a, b)] do
        if !held.contains (x, y) then todo := (y, x) :: todo
  if todo.isEmpty then return out else none

/-! ### Faces -/

/-- The points along an edge that its triangles have: as few of its knots as leave the lines between them within `tol` of
it, with more where these are too far apart. -/
def Piece.sampled (p : Piece) (skins : Array Skin) (tol : Float) : Array Knot := Id.run do
  let l := p.knots
  let off := fun (a b x : Pt) => let d := b - a; let w := x - a
    let k := d.dot d; if k == 0 then w.len else (w - d.smul (max 0 (min 1 (w.dot d / k)))).len
  let fits := fun (i j : Nat) => l[i]!.way.unit.dot l[j]!.way.unit > 0.95 &&
    (List.range (j - i - 1)).all fun k => off l[i]!.p l[j]!.p l[i + 1 + k]!.p ≤ tol
  let mut out := #[l[0]!]
  let mut i := 0
  while i + 1 < l.size do
    let mut j := i + 1
    while j + 1 < l.size && fits i (j + 1) do j := j + 1
    if j == i + 1 then
      -- Between two knots next to one another there may be a bow.
      let mut part := #[l[i]!, l[j]!]
      for _ in [0:6] do
        let mut more := #[part[0]!]
        let mut grown := false
        for k in [1:part.size] do
          let (a, b) := (part[k - 1]!, part[k]!)
          if let some m := p.on a b 0.5 then
            if off a.p b.p m.p > tol || a.way.unit.dot b.way.unit < 0.9 then
              let par := if m.par.size ≥ 2 * p.owners.size then m.par else
                (Array.range p.owners.size).flatMap fun s =>
                  let (u, v) := skins[p.owners[s]!]!.foot m.p ((a.par[2 * s]! + b.par[2 * s]!) / 2) ((a.par[2 * s + 1]! + b.par[2 * s + 1]!) / 2)
                  #[u, v]
              more := more.push { m with par }
              grown := true
          more := more.push b
        part := more
        if !grown then break
      out := out ++ part.extract 1 part.size
    else out := out.push l[j]!
    i := j
  return out

/-- How far apart points on the surface may be along each of its parameters, within the given ranges, for the triangles
to stay within `tol` of it. -/
def Skin.steps (s : Skin) (lo hi : Flat) (tol : Float) : Flat := Id.run do
  let (du, dv) := (hi.1 - lo.1, hi.2 - lo.2)
  let mut most := (0.0, 0.0, 0.0)
  for i in [0:6] do
    for j in [0:6] do
      let u := lo.1 + du * (0.1 + 0.16 * i.toFloat); let v := lo.2 + dv * (0.1 + 0.16 * j.toFloat)
      let (hu, hv) := (0.09 * du, 0.09 * dv)
      let n := (s.normal u v).unit
      let p := s.at_ u v
      let bow := fun (d : Pt) => (d.dot n).abs
      let uu := bow (s.at_ (u + hu) v + s.at_ (u - hu) v - p.smul 2) / (0.09 * 0.09)
      let vv := bow (s.at_ u (v + hv) + s.at_ u (v - hv) - p.smul 2) / (0.09 * 0.09)
      let uv := bow (s.at_ (u + hu) (v + hv) + s.at_ (u - hu) (v - hv) - s.at_ (u + hu) (v - hv) - s.at_ (u - hu) (v + hv)) / (4 * 0.09 * 0.09)
      most := (max most.1 uu, max most.2.1 vv, max most.2.2 uv)
  let (uu, vv, uv) := most
  -- These are shares of the ranges.
  let mut a := if uu * 0.125 > tol then (8 * tol / uu).sqrt else 1
  let mut b := if vv * 0.125 > tol then (8 * tol / vv).sqrt else 1
  for _ in [0:8] do
    if uv * a * b / 4 > tol then
      if a ≥ b then a := a / 2 else b := b / 2
  return (du * max a (1 / 64), dv * max b (1 / 64))

/-- `n.mesh fine` is the solid in triangles, which stay within about `fine` of its size from its surface. Where a surface is
twisted, as the flank of a helical gear is, that is up to four times as far, since its bends along both parameters and across them add up. It is an error
where a face does not come apart into triangles, or they do not close up. -/
def Net.mesh (n : Net) (fine : Float := 1 / 2000) : Except String Mesh := do
  let used := n.faces.foldl (fun (h : Std.HashSet Nat) f => f.loops.foldl (fun h l => l.foldl (fun h e => h.insert e.piece) h) h) {}
  let all := n.pieces.flatMap fun p => #[p.knots[0]!.p, p.knots[p.knots.size / 2]!.p]
  let some first := all[0]? | throw "a solid without edges"
  let size := (all.foldl upper first - all.foldl lower first).len
  let tol := fine * size
  let runs := (n.pieces.mapIdx fun i p => Task.spawn fun _ => if used.contains i then p.sampled n.skins tol else #[]).map Task.get
  -- An edge begins and ends at its corners, whatever faces it is seen from.
  let place := fun (i : Nat) (k : Nat) => let p := n.pieces[i]!
    if k == 0 then n.corners[p.first]! else if k + 1 == runs[i]!.size then n.corners[p.last]! else runs[i]![k]!.p
  let one := fun (f : Face) => do
    let s := n.skins[f.skin]!
    let flat := match s.form with | .plane .. => true | _ => false
    -- Whether the sides of the triangles of a flat face, which are straight in its plane, are drawn straight in its parameters too: where the surface is
    -- the even map of its four corners.
    let even := flat && f.loops.all fun l => l.all fun e => runs[e.piece]!.all fun x =>
      let (u, v) := (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
      (((s.at_ 0 0).mix (s.at_ 1 0) u).mix ((s.at_ 0 1).mix (s.at_ 1 1) u) v - s.at_ u v).len ≤ solved * size
    let inPlane := flat && !even
    let loops := f.loops.map fun l =>
      let around := l.flatMap fun e => Id.run do
        let run := runs[e.piece]!
        let order := (Array.range run.size).map fun k => if e.fwd then k else run.size - 1 - k
        return order.map fun k => (((run[k]!.par[2 * e.slot]!, run[k]!.par[2 * e.slot + 1]!) : Flat), place e.piece k)
      -- The end of an edge is the start of the next, but at a tip, where they are apart in the parameters. A face that is drawn in its plane is not seen in
      -- these. The parameters of one vertex on two edges are known less well than the vertex, but are nearer than a place that a curve is traced in. Corners
      -- that are one vertex though the surface has them apart are the two sides of something thin, and both are kept.
      let m := around.size
      let around := (Array.range m).filterMap fun i =>
        let ((u, v), p) := around[i]!; let ((u', v'), p') := around[(i + 1) % m]!
        let one := !even && (p - p').len == 0 && (s.at_ u v - s.at_ u' v').len ≤ solved * size
        if one && inPlane || (u - u').abs + (v - v').abs < (if one then Tol.short else Tol.corner / 8) then none else some ((u, v), p)
      if f.out then around else around.reverse
    let ends := loops.flatten.map (·.1)
    let drawn : Array (Array Flat) := match s.form, inPlane with
      | .plane _ z, true =>
        let n := if ends.foldl (fun (t : Float) (u, v) => t + (s.normal u v).dot z) 0 < 0 then -z.unit else z.unit
        let i := ((if n.x.abs < 0.6 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩ : Pt).cross n).unit
        loops.map (·.map fun (_, p) => (p.dot i, p.dot (n.cross i)))
      | _, _ => loops.map fun l => l.map (·.1)
    let some first := drawn.flatten[0]? | throw "a face without an edge"
    let lo := drawn.flatten.foldl (fun (m : Flat) p => (min m.1 p.1, min m.2 p.2)) first
    let hi := drawn.flatten.foldl (fun (m : Flat) p => (max m.1 p.1, max m.2 p.2)) first
    let (du, dv) := if flat then (max (hi.1 - lo.1) Tol.tiny, max (hi.2 - lo.2) Tol.tiny) else s.steps lo hi tol
    let to := fun (p : Flat) => ((p.1 - lo.1) / du, (p.2 - lo.2) / dv)
    let flatly := drawn.map (·.map to)
    let mut more : Array Flat := #[]
    let far := to hi
    if !flat then
      let sides := flatly.flatMap fun l => (Array.range l.size).map fun i => (l[i]!, l[(i + 1) % l.size]!)
      for i in [0:far.1.ceil.toUInt64.toNat] do
        for j in [0:far.2.ceil.toUInt64.toNat] do
          -- Where a range has one step there are no points in the midst of it, and every other row is moved by a half.
          let p : Flat := (i.toFloat + (if j % 2 == 0 then 0.25 else 0.75), j.toFloat + 0.5)
          if far.1 ≤ 1.001 && far.2 ≤ 1.001 then continue
          let clear := sides.all fun (a, b) =>
            let (dx, dy) := (b.1 - a.1, b.2 - a.2); let k := dx * dx + dy * dy
            let t := if k == 0 then 0 else max 0 (min 1 (((p.1 - a.1) * dx + (p.2 - a.2) * dy) / k))
            let (x, y) := (p.1 - a.1 - t * dx, p.2 - a.2 - t * dy)
            x * x + y * y > 0.16
          let in_ := (flatly.foldl (fun (odd : Bool) l => odd != within l p) false)
          if clear && in_ then more := more.push p
    let some cut := cutUp flatly more | throw s!"a face of sheet {f.skin} that does not come apart into triangles, about {repr (loops[0]![0]!).2}"
    let back := more.map fun p => (lo.1 + p.1 * du, lo.2 + p.2 * dv)
    let normal := fun (u v : Float) => let w := (s.normal u v).unit; if f.out then w else -w
    return ({ points := loops.flatten.map (·.2) ++ back.map fun (u, v) => s.at_ u v,
              normals := (ends ++ back).map fun (u, v) => normal u v,
              triangles := cut.map fun (a, b, c) => if f.out then (a, b, c) else (a, c, b), skin := if flat then 0 else 1,
              faces := #[(f.skin, 0)] } : Mesh)
  let parts ← (n.faces.map fun f => Task.spawn fun _ => one f).mapM Task.get
  let mut out : Mesh := {}
  for curved in [true, false] do
    for m in parts do
      if (m.skin == 1) == curved then
        let k := out.points.size
        out := { out with points := out.points ++ m.points, normals := out.normals ++ m.normals,
                          faces := out.faces ++ m.faces.map fun (s, _) => (s, out.triangles.size),
                          triangles := out.triangles ++ m.triangles.map fun (a, b, c) => (a + k, b + k, c + k) }
    if curved then out := { out with skin := out.triangles.size }
  -- A line is drawn where the two faces at an edge do not go on smoothly from one to the other.
  let sides := (n.faces.flatMap fun f => f.loops.flatMap fun l => l.map fun e => (e.piece, f.out, e)).groupByKey (·.1)
  let mut lines := #[]
  for i in [0:n.pieces.size] do
    let l := sides.getD i #[]
    if l.isEmpty then continue
    let p := n.pieces[i]!; let k := p.knots[p.knots.size / 2]!
    let ways := l.map fun (_, out, e) =>
      let w := (n.skins[p.owners[e.slot]!]!.normal k.par[2 * e.slot]! k.par[2 * e.slot + 1]!).unit; if out then w else -w
    if ways.any fun w => w.dot ways[0]! < 0.999 then lines := lines.push ((Array.range runs[i]!.size).map (place i))
  return { out with lines }

/-- Whether each side of a triangle is a side of just one other, the other way round. Points at the same place are the
same. -/
def Mesh.closed (m : Mesh) : Bool :=
  let key := fun (i : Nat) => let p := m.points[i]!; (p.x.toBits, p.y.toBits, p.z.toBits)
  let sides := m.triangles.foldl (init := ({} : Std.HashMap _ Int)) fun h (a, b, c) =>
    [(a, b), (b, c), (c, a)].foldl (init := h) fun h (a, b) =>
      let (a, b) := (key a, key b)
      -- The table is read before it is changed, so that nothing copies it.
      let (i, j) := (h.getD (a, b) 0, h.getD (b, a) 0)
      if a == b then h else (h.insert (a, b) (i + 1)).insert (b, a) (j - 1)
  sides.all fun _ k => k == 0

/-- The volume that the triangles bound. -/
def Mesh.volume (m : Mesh) : Float :=
  let o := m.points[0]?.getD ⟨0, 0, 0⟩
  m.triangles.foldl (init := 0) fun v (a, b, c) => v + (m.points[a]! - o).dot ((m.points[b]! - o).cross (m.points[c]! - o)) / 6

end LeanKernel.Net
