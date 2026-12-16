import LeanKernel.Blend

/-!
# Offsets of bodies

In this file we offset bodies bounded by any surfaces, outward and inward. The outward offset by a distance is every
point within that distance of the body, and the inward offset is every point that far from its outside.

The nearest point of a body is on a face, on an edge or at a vertex. So the outward offset by a distance is made of
each face offset along its normals, the circular arc from one face's outward normal to the other's around each edge
that opens up, and a piece of a sphere around each vertex that opens up. The distance itself decides which parts of
those form the boundary, including where an offset face passes through itself or another.

## Main definitions

* `LeanKernel.Net.Skin.closest`: the point on a surface nearest a given point.
* `LeanKernel.Net.Away.far`: the signed distance from a point to a body.
* `LeanKernel.Net.Shape.offset`: the offset of a body.

## Tags

offset, distance, nearest point, rolling ball
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- `s.closest p u v` gives the parameters of the point on the surface `s` nearest `p`, starting from the parameters
`(u, v)` nearby. It uses the surface's curvature, so it also works from as far away as its radius of curvature or
farther. A parameter at the end of its range stays there while the next step leads outside it. -/
def Skin.closest (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  let mut u := u; let mut v := v
  for _ in [0:60] do
    let (a, b) := s.rates u v; let o := s.at_ u v; let w := p - o
    let h := 1e-4
    let uu := (s.at_ (u + h) v + s.at_ (u - h) v - o.smul 2).smul (1 / (h * h))
    let vv := (s.at_ u (v + h) + s.at_ u (v - h) - o.smul 2).smul (1 / (h * h))
    let uv := (s.at_ (u + h) (v + h) + s.at_ (u - h) (v - h) - s.at_ (u + h) (v - h) - s.at_ (u - h) (v + h)).smul (0.25 / (h * h))
    let gu := w.dot a; let gv := w.dot b
    let toU := !((u ≤ 0 && gu ≤ 0) || (u ≥ 1 && gu ≥ 0)); let toV := !((v ≤ 0 && gv ≤ 0) || (v ≥ 1 && gv ≥ 0))
    -- `one` steps downhill, also where the surface curves the other way.
    let one := fun (g aa bend : Float) => let k := aa - bend; if k > 0.02 * aa then g / k else if aa > 0 then g / aa else 0
    let A := a.dot a - w.dot uu; let B := a.dot b - w.dot uv; let C := b.dot b - w.dot vv
    let det := A * C - B * B
    let (x, y) := if toU && toV then
        if A > 0 && C > 0 && det > 1e-3 * A * C then ((gu * C - gv * B) / det, (gv * A - gu * B) / det)
        else (one gu (a.dot a) (w.dot uu), one gv (b.dot b) (w.dot vv))
      else (if toU then one gu (a.dot a) (w.dot uu) else 0, if toV then one gv (b.dot b) (w.dot vv) else 0)
    if !(x.isFinite && y.isFinite) then return (u, v)
    let k := min 1 (0.1 / (max x.abs y.abs + 1e-300))
    let u' := max 0 (min 1 (u + k * x)); let v' := max 0 (min 1 (v + k * y))
    let much := (u' - u).abs + (v' - v).abs
    u := u'; v := v'
    if much < 1e-13 then break
  return (u, v)

/-- The data from which we compute the distance from a point to a body. These are its surfaces, each with sample points
on it, their spacing and bounding box, and its edges with their sample points. We store them so that they are computed
once. -/
structure Away where
  s : Shape
  rows : Array (Skin × Array Pt × Float × Pt × Pt)
  lines : Array (Path × Array Pt)

def Shape.away (s : Shape) (edges : Array Crease) : Away :=
  let n := 12
  let rows := (s.skins.map fun k => Task.spawn fun _ =>
    let at_ := fun (i : Nat) => ((i / (n + 1)).real / n.real, (i % (n + 1)).real / n.real)
    let q := (Array.range ((n + 1) * (n + 1))).map fun i => let (u, v) := at_ i; k.at_ u v
    let step := (Array.range q.size).foldl (fun (m : Float) i => max m (max (if i % (n + 1) = 0 then 0.0 else (q[i]! - q[i - 1]!).len)
      (if i ≤ n then 0.0 else (q[i]! - q[i - n - 1]!).len))) 0
    (k, q, step, q.foldl lower q[0]!, q.foldl upper q[0]!)).map Task.get
  { s, rows, lines := edges.map fun e => (e.path, (Array.range 33).map fun i => e.path (i.real / 32)) }

/-- `a.far p` is that distance from `p`, negative inside. -/
def Away.far (a : Away) (p : Pt) : Float :=
  let ⟨s, rows, lines⟩ := a
  let n := 12
  let size := (rows.foldl (fun m r => upper m r.2.2.2.2) rows[0]!.2.2.2.2 - rows.foldl (fun m r => lower m r.2.2.2.1) rows[0]!.2.2.2.1).len
  let h := size * 1e-6
  Id.run do
    let mut best := 1e300
    for (f, q) in lines do
      let d := q.map fun x => (x - p).len
      for i in [0:33] do
        if d[i]! ≤ d[i - 1]! && d[i]! ≤ d[min 32 (i + 1)]! then best := min best (f (nearest f p (i.real / 32)) - p).len
    for (k, q, step, lo, hi) in rows do
      let away := (p - ⟨max lo.x (min hi.x p.x), max lo.y (min hi.y p.y), max lo.z (min hi.z p.z)⟩).len
      if away - step > best then continue
      let d := q.map fun x => (x - p).len
      for i in [0:q.size] do
        let a := i / (n + 1); let b := i % (n + 1); let x := d[i]!
        if x - step > best then continue
        if (a > 0 && d[i - n - 1]! < x) || (a < n && d[i + n + 1]! < x) || (b > 0 && d[i - 1]! < x) || (b < n && d[i + 1]! < x) then continue
        let (u, v) := k.closest p (a.real / n.real) (b.real / n.real)
        let o := k.at_ u v; let w := p - o; let e := w.len
        if e ≥ best then continue
        let m := (k.normal u v).unit
        -- The nearest point must be perpendicularly below `p`, and on the body's boundary.
        if (w - m.smul (w.dot m)).len > 1e-7 * size then continue
        if s.plain.isWhole || (s.side (o - m.smul h) < 0) != (s.side (o + m.smul h) < 0) then best := e
    return if s.side p < 0 then -best else best

/-- `s.offset d` is every point within `d` of the body `s`. Where `d` is negative, it is every point that far from its
outside. -/
def Shape.offset (s : Shape) (d : Float) : Shape :=
  let r := d.abs; let up := if d > 0 then 1.0 else -1.0
  let edges := s.creases fun _ => true
  let open_ := edges.filter fun e => e.convex == (d > 0)
  let size := (s.skins.foldl (init := 1e-300) fun m k => max m (k.at_ 0 0 - k.at_ 1 1).len)
  let walls := s.skins.map fun k => k.moved (if k.looksOut s.side (size * 1e-5) then d else -d)
  let rounds := open_.map fun e => rolled e.path (fun t => (e.outA t).smul up) (fun t => (e.outB t).smul up) r
  -- Where three edges end, we collect the outward normals of all the faces there.
  let tips := open_.flatMap fun e => #[0.0, 1].map fun t => (e.path t, (e.outA t).smul up, (e.outB t).smul up)
  let corners := tips.foldl (init := (#[] : Array (Pt × Array Pt × Nat))) fun acc (p, n, m) =>
    let add := fun (l : Array Pt) (n : Pt) => if l.any fun x => (x - n).len < 1e-6 then l else l.push n
    match acc.findIdx? fun (q, _, _) => (q - p).len < 1e-7 * size with
    | some i => acc.modify i fun (q, l, k) => (q, add (add l n) m, k + 1)
    | none => acc.push (p, add #[n] m, 1)
  let balls := corners.flatMap fun (p, l, k) =>
    if k < 3 || l.size < 3 then #[] else if h : l.size = 3 then #[ballPatch p l[0] l[1] l[2] r] else (ball p r).skins
  let away := s.away edges
  ⟨walls ++ rounds ++ balls, fun p => away.far p - d, false⟩

end LeanKernel.Net
