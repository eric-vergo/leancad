import LeanKernel.Roll
import LeanKernel.Loft

/-!
# Moulded bodies

In this file we define bodies from an outline and a profile: the outline offset outward or inward, at each height, by
as much as the profile gives there. A wall, its filleted base, a rim, a chamfer and a draft are each a segment of a
profile. On a straight segment of the outline they make a plane or a cylinder, and on an arc a cylinder, a cone, a
torus or a sphere.

## Main definitions

* `LeanKernel.Net.drawn`: an outline drawn step by step.
* `LeanKernel.Net.rounded`: a polygon with filleted vertices.
* `LeanKernel.Net.moulded`: an outline offset at each height by a profile.
* `LeanKernel.Net.lathe`, `LeanKernel.Net.extruded`: an outline revolved or extruded.
* `LeanKernel.Net.Shape.rooted`: a body filleted to the bodies it stands on.

## Tags

outline, profile, offset, fillet, chamfer, draft, revolve, extrude
-/
namespace LeanKernel.Net
open scoped FloatConst

/-- One step of an outline from where it has got to. It goes straight to a point, or around a centre, counterclockwise
or not. -/
inductive Step where
  | to (p : Float × Float)
  | round (c : Float × Float) (left : Bool) (p : Float × Float)

/-- `drawn start l` is the outline from the point `start`, step by step. -/
def drawn (start : Float × Float) (l : List Step) : Array Turned := Id.run do
  let mut at_ := start; let mut out := #[]
  for s in l do
    match s with
    | .to p => if (p.1 - at_.1).abs + (p.2 - at_.2).abs > 1e-12 then out := out.push (.line at_ p); at_ := p
    | .round c left p =>
      let angle := fun (q : Float × Float) => Float.atan2 (q.2 - c.2) (q.1 - c.1)
      let a := angle at_; let b := angle p
      -- A step from a point back to itself makes a full circle.
      let b := if left then (if b > a + 1e-9 then b else b + 2 * pi) else if b < a - 1e-9 then b else b - 2 * pi
      out := out.push (.arc c ((at_.1 - c.1) ^ (2 : Float) + (at_.2 - c.2) ^ (2 : Float)).sqrt a b); at_ := p
  return out

/-- `rounded l` is the closed polygon `l` with each vertex filleted to its own radius, if it has one. -/
def rounded (l : Array ((Float × Float) × Float)) : Array Turned := Id.run do
  let n := l.size
  let sub := fun (a b : Float × Float) => (a.1 - b.1, a.2 - b.2)
  let unit := fun (a : Float × Float) => let d := (a.1 * a.1 + a.2 * a.2).sqrt; (a.1 / d, a.2 / d)
  -- `corner i` is what each vertex is trimmed to: where its fillet starts and ends, and its centre.
  let corner := fun (i : Nat) =>
    let (p, r) := l[i % n]!
    let a := unit (sub l[(i + n - 1) % n]!.1 p); let b := unit (sub l[(i + 1) % n]!.1 p)
    let c := a.1 * b.1 + a.2 * b.2; let s := a.1 * b.2 - a.2 * b.1
    -- The tangent of half the angle between its sides is `|s| / (1 + c)`.
    let d := r * (1 + c) / s.abs; let h := r * (2 / (1 - c)).sqrt; let m := unit (a.1 + b.1, a.2 + b.2)
    ((p.1 + a.1 * d, p.2 + a.2 * d), (p.1 + b.1 * d, p.2 + b.2 * d), (p.1 + m.1 * h, p.2 + m.2 * h), r, (s < 0 : Bool))
  let mut steps : List Step := []
  for i in [1:n + 1] do
    let (a, b, c, r, left) := corner i
    steps := steps ++ (if r > 0 then [.to a, .round c left b] else [.to a])
  return drawn (corner 0).2.1 steps

/-- `insideOf l p` is the signed distance from `p` to the closed outline `l`, negative inside. -/
def insideOf (l : Array Turned) (p : Float × Float) : Float :=
  let d := l.foldl (fun d g => min d (g.far p)) 1e300
  if (l.foldl (fun n g => n + g.met p) 0) % 2 = 1 then -d else d

/-- `g.along f h` gives the surfaces that the profile segment `h` makes along the segment `g` of a counterclockwise
outline, with its body on its left. -/
def Turned.along (f : Frame) (g h : Turned) : Array Skin := match g with
  | .line (x0, y0) (x1, y1) =>
    let a : Pt := f.at_ x0 y0 0; let b : Pt := f.at_ x1 y1 0; let t := (b - a).unit; let n := t.cross f.z
    let off : Float → Float → Pt := fun d z => n.smul d + f.z.smul z
    match h with
    | .line (d0, z0) (d1, z1) =>
      #[ruled (Net.line (a + off d0 z0) (b + off d0 z0)) (Net.line (a + off d1 z1) (b + off d1 z1)) (.plane (a + off d0 z0) (t.cross (off (d1 - d0) (z1 - z0))).unit)]
    | .arc (d, z) r t0 t1 =>
      #[⟨fun u v => let w := t0 + (t1 - t0) * v; a.mix b u + off (d + r * w.cos) (z + r * w.sin), .cyl (a + off d z) t r⟩]
  | .arc (x, y) r a b =>
    -- About its centre, the arc is offset outward where it turns counterclockwise, and inward where it turns
    -- clockwise.
    let s : Float := if b > a then 1 else -1
    let f := { f with o := f.at_ x y 0 }
    let many := if (b - a).abs > pi + 1e-6 then 2 else 1
    let out : Turned := match h with
      | .line (d0, z0) (d1, z1) => .line (r + s * d0, z0) (r + s * d1, z1)
      | .arc (d, z) k t0 t1 => if s > 0 then .arc (r + d, z) k t0 t1 else .arc (r - d, z) k (pi - t0) (pi - t1)
    -- Where the arc is offset inward past its centre, its neighbours meet and it disappears.
    ((out.parted true).filter fun (g : Turned) => (g.path 0 0.5).x > 0).flatMap fun (g : Turned) => (Array.range many).map fun (i : Nat) =>
      let s := g.over f (a + (b - a) * i.real / many.real) (a + (b - a) * (i + 1).real / many.real)
      -- The inner part of a torus that passes through its own axis is represented as a spline.
      match s.form with
      | .ring _ _ R _ => if R < 0 then ({ s with form := .spline } : Skin) else s
      | _ => s

def Turned.start : Turned → Float × Float | .line a _ => a | .arc (x, y) r t _ => (x + r * t.cos, y + r * t.sin)
def Turned.stop : Turned → Float × Float | .line _ b => b | .arc (x, y) r _ t => (x + r * t.cos, y + r * t.sin)
/-- `g.turns` gives the directions that `g` starts and ends in, as angles. -/
def Turned.turns : Turned → Float × Float
  | .line (a, b) (c, d) => let t := Float.atan2 (d - b) (c - a); (t, t)
  | .arc _ _ a b => let q := if b > a then pi / 2 else -pi / 2; (a + q, b + q)

/-- `moulded f l h` is the body inside the closed outline `l` offset outward, at each height, by the profile `h` of
`(offset, height)`, from one flat end up to the other. -/
def moulded (f : Frame) (l h : Array Turned) : Shape :=
  let walls := l.flatMap fun g => h.flatMap fun p => g.along f p
  -- Beyond a vertex the offset is at a fixed distance from it, so it is rounded.
  let out := h.filter fun p => p.start.1 ≥ 0 && p.stop.1 ≥ 0 && p.start.1 + p.stop.1 > 0
  let walls := walls ++ (Array.range l.size).flatMap fun i =>
    let g := l[i]!; let a := g.turns.2; let b := (l[(i + 1) % l.size]!).turns.1
    let t := b - a; let t := t - 2 * pi * (t / (2 * pi)).round
    if t < 1e-6 then #[] else out.flatMap (Turned.along f (.arc g.stop 0 (a - pi / 2) (a + t - pi / 2)))
  let ends := #[h[0]!.start, h.back!.stop]
  let (lo, hi) := walls.foldl (init := ((⟨1e300, 1e300, 0⟩ : Pt), (⟨-1e300, -1e300, 0⟩ : Pt))) fun m s =>
    (Array.range 25).foldl (init := m) fun (lo, hi) i =>
      let p := f.back (s.at_ ((i / 5).real / 4) ((i % 5).real / 4)); (lower lo p, upper hi p)
  -- The lids are wider than the region they close by an uneven fraction, so that none of their edges lines up with one
  -- of its edges.
  let half := (hi - lo).smul 0.5317 ; let m := (lo + hi).smul 0.5
  let lids := ends.map fun (_, z) => flat (f.at_ m.x m.y z) (f.x.smul half.x) (f.y.smul half.y)
  let (d0, z0) := ends[0]!; let (d1, z1) := ends[1]!
  ⟨walls ++ lids, fun p =>
    let q := f.back p
    let d := insideOf l (q.x, q.y); let w := (d, q.z)
    let far := fun (e z : Float) => ((max 0 (d - e)) ^ (2 : Float) + (q.z - z) ^ (2 : Float)).sqrt
    let near := h.foldl (fun m g => min m (g.far w)) (min (far d0 z0) (far d1 z1))
    if (h.foldl (fun n g => n + g.met w) 0) % 2 = 1 then -near else near, false⟩

/-- `lathe f start l` is the body swept by revolving a closed outline in the half-plane
`(distance from the axis, height)`. -/
def lathe (f : Frame) (start : Float × Float) (l : List Step) : Shape :=
  turned f ((drawn start l).filter fun g => !(g.start.1 == 0 && g.stop.1 == 0))

/-- `extruded f l z0 z1` is the outline `l` extruded from `z0` to `z1`, with vertical walls. -/
def extruded (f : Frame) (l : Array Turned) (z0 z1 : Float) : Shape := moulded f l #[.line (0, z0) (0, z1)]

/-- `s.scaled k` is the solid `s` scaled by `k`. -/
def Shape.scaled (s : Shape) (k : Float) : Shape :=
  let form := fun (f : Form) => match f with
    | .spline => .spline
    | .plane o z => .plane (o.smul k) z
    | .cyl o z r => .cyl (o.smul k) z (r * k)
    | .cone o z r t => .cone (o.smul k) z (r * k) t
    | .ball o r => .ball (o.smul k) (r * k)
    | .ring o z R r => .ring (o.smul k) z (R * k) (r * k)
  ⟨s.skins.map fun f => ⟨fun u v => (f.at_ u v).smul k, form f.form⟩, fun p => k * s.side (p.smul (1 / k)), s.plain⟩

/-- `filledAll l r have_ pair` fills every concave edge between two of the bodies `l` by a rolling ball, for the pairs
of indices that `pair` selects. It gives the ball's path along each edge, as far as it goes before it touches a third
body, and there the ball itself. -/
def filledAll (l : Array Shape) (r : Float) (have_ : Pt → Bool := fun _ => true) (pair : Nat → Nat → Bool := fun _ _ => true) :
    Array Spine × Array Skin := Id.run do
  let mut out := #[]; let mut balls : Array (Pt × Skin) := #[]
  let n := 64
  -- `gap` is how near the ball's centre is to a surface, measured perpendicularly, with the foot point's parameters.
  let gap := fun (k : Skin) (p : Pt) (u v : Float) =>
    let (u, v) := k.footOut p u v; let q := k.at_ u v
    ((q - p).len, u, v)
  let within := fun (u v : Float) => -1e-9 < u && u < 1 + 1e-9 && -1e-9 < v && v < 1 + 1e-9
  for i in [0:l.size] do for j in [0:i] do
    if !pair j i then continue
    for s in ways l[j]! l[i]! r true have_ do
      let mut cuts : Array Float := #[0, 1]
      for k in [0:l.size] do
        if k = i || k = j then continue
        for f in l[k]!.skins do
          let mut was : Option (Float × Float × Float × Float) := none
          for m in [0:n + 1] do
            let t := m.real / n.real
            let (d, u, v) := gap f (s.path t) 0.5 0.5
            if !within u v || d > 3 * r then was := none; continue
            if let some (t0, d0, _, _) := was then
              if (d0 - r) * (d - r) < 0 then
                -- The crossing is bracketed from both sides.
                let mut a := t0; let mut x := d0 - r; let mut b := t; let mut y := d - r; let mut at_ := (u, v)
                for step in [0:80] do
                  let c := if step % 3 = 2 then (a + b) / 2 else a + (b - a) * max 0.001 (min 0.999 (x / (x - y)))
                  let (z, g, h) := gap f (s.path c) at_.1 at_.2
                  at_ := (g, h)
                  if (z - r) * x > 0 then a := c; x := z - r else b := c; y := z - r
                  if (z - r).abs < 1e-14 * r || b - a < 1e-15 then a := c; break
                let c := s.path a
                cuts := cuts.push a
                if !balls.any fun (o, _) => (o - c).len < 1e-6 * r then
                  balls := balls.push (c, ballPatch c (s.a a) (s.b a) (f.at_ at_.1 at_.2 - c).unit r)
            was := some (t, d, u, v)
      let at_ := cuts.qsort (· < ·)
      for m in [1:at_.size] do
        let a := at_[m - 1]!; let b := at_[m]!
        if b - a < 1e-9 then continue
        let c := s.path ((a + b) / 2)
        -- We keep a part only where the ball is clear of all the others.
        let clear := (Array.range l.size).all fun k => k = i || k = j || (l[k]!.side c > 0 && l[k]!.skins.all fun f =>
          let (d, u, v) := gap f c 0.5 0.5; !within u v || d > r * (1 - 1e-6))
        if clear then out := out.push (if at_.size = 2 then s else s.part a b)
  return (out, balls.map (·.2))

/-- `s.rooted on r have_` is the body `s` with every concave edge between it and the bodies `on` that it stands on
filled by a rolling ball, plus the ball itself wherever it touches two of them. The bodies `on` are not part of it, but
together with them it forms one body filleted that way. What several bodies have in common, each standing so, is
rounded too. Where two of them meet at a convex edge, their fillets meet in a mitre. -/
def Shape.rooted (s : Shape) (on : Array Shape) (r : Float) (have_ : Pt → Bool := fun _ => true) : Shape :=
  let (roots, balls) := filledAll (on.push s) r have_ fun _ i => i == on.size
  if roots.isEmpty then s else
    let t := s.filled roots (2 * r)
    ⟨t.skins ++ balls, t.side, false⟩

end LeanKernel.Net
