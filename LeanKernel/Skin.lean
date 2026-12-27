import LeanKernel.Step
import LeanKernel.Tags

/-!
# Offsets and shells

In this file we build solids offset outward, offset inward and shelled, from the boundary of a solid. Every point
within `t` of the boundary has a nearest boundary point, which lies inside a face, on an edge or at a vertex. So the
region near a face is the face offset along its normals, and the region near an edge is the part of the tube around it
between the normals of its two faces. The region near a vertex is the part of the ball there that faces away from its
edges.

## Main definitions

* `slab`: the region a part of a face sweeps when offset along its normals.
* `near`: the region within `t` of some faces of a solid, as pieces to add or to subtract.
* `grown`, `shrunk`: a solid offset outward and inward.
* `sharply`, `shell`: an offset and a shell whose edges stay sharp.
* `hollowed`, `wrapped`: a solid shelled inside and outside.
* `shellFills`, `hollowedFills`: whether the wall of a shell leaves no hollow, where that is shown.
* `Sheet.thickened`: a sheet thickened into a solid.

## Tags

offset, shell, thicken, face, edge, vertex, tube, ball
-/

namespace LeanKernel.Solid
open LeanKernel

/-- `onAxis c a s` is the solid `s`, built about the z axis, moved to the axis through `c` along `a`. Heights become
true distances from `c`. -/
def onAxis (c a : P3) (s : Solid) : Res Solid := do
  let k := a.smul (← rootOf "an axis" (a.dot a)).inv
  let i := Step.across k
  let i := i.smul (← rootOf "a way square to an axis" (i.dot i)).inv
  s.placed c i (k.cross i) k

/-- The position of the point `p` relative to the axis through `c` along `a`, given as `(ρ, h)`. Here `ρ` is its
distance out from the axis and `h` its height along it. -/
def sectionAt (c a p : P3) : Res P2 := do
  let len ← rootOf "an axis" (a.dot a)
  let h := a.dot (p - c) / len
  let w := p - c - a.smul (h / len)
  return (← rootOf "how far a point is from an axis" (w.dot w), h)

/-- `runs e n` is `true` when the curve of the edge of `e` runs counter-clockwise, viewed against `n`. -/
protected def runs (e : Coedge) (n : P3) : Bool :=
  match e.edge.curve.frame? with
  | some (_, u, w) => decide (((u.cross w).dot n).sign > 0)
  | none => false

def dot2' (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2

/-- `flatLoop n l ends reach` is the solid over the planar loop `l`, built from convex parts and the segments of its
arcs, or their sectors, added or subtracted. Here `n` is the plane's normal, about which the loop runs
counter-clockwise, and `ends` are the planes the solid lies between.

The parts are those of the polygon through the loop's corners, or through its corners and the centres of its arcs. A
side of that polygon can run through the segment or the sector of an arc, and then the two overlap. So there it is every
point in an odd number of the parts and of the segments or sectors, as `within` takes an outline then. The polygon
through the corners alone can cross itself there. Where it is not simple, or the parts do not make it up, the triangles
from one corner to each side stand for them. -/
def flatLoop (n : P3) (l : List Coedge) (ends : List (Surf × Bool)) (reach : P3) : Res Solid := do
  let box := fun (b : Box) => some (b.join (b.ivs |> fun v => ⟨((v.x + Iv.ofSurd reach.x).lo, (v.y + Iv.ofSurd reach.y).lo, (v.z + Iv.ofSurd reach.z).lo),
    ((v.x + Iv.ofSurd reach.x).hi, (v.y + Iv.ofSurd reach.y).hi, (v.z + Iv.ofSurd reach.z).hi)⟩))
  match l with
  | [⟨⟨.circle c _ _ _ r2, none, _, _⟩, _⟩] =>
    return prim ((.cyl c n r2, false) :: ends) (some (tubeBox c (c + reach) n (← rootOf "a circle's radius" r2)))
  | _ =>
    let points ← l.mapM fun e => match e.ends with
      | some (p, _) => .ok p
      | none => refuse .unsupported "a loop with a whole curve among other edges is not done"
    -- We project along the coordinate axis closest to the normal, keeping the orientation.
    let big := fun (x y : Surd) => (x * x - y * y).sign ≥ 0
    -- Points are lifted back onto the plane `n · x = level`.
    let level := ((points.head?).map n.dot).getD 0
    let (flat, back) : (P3 → P2) × (P2 → P3) :=
      if big n.z n.x && big n.z n.y then
        let up := fun (x y : Surd) => vec x y ((level - n.x * x - n.y * y) / n.z)
        if n.z.sign > 0 then (fun p => (p.x, p.y), fun q => up q.1 q.2) else (fun p => (p.y, p.x), fun q => up q.2 q.1)
      else if big n.x n.y then
        let up := fun (y z : Surd) => vec ((level - n.y * y - n.z * z) / n.x) y z
        if n.x.sign > 0 then (fun p => (p.y, p.z), fun q => up q.1 q.2) else (fun p => (p.z, p.y), fun q => up q.2 q.1)
      else
        let up := fun (z x : Surd) => vec x ((level - n.x * x - n.z * z) / n.y) z
        if n.y.sign > 0 then (fun p => (p.z, p.x), fun q => up q.1 q.2) else (fun p => (p.x, p.z), fun q => up q.2 q.1)
    -- Each arc goes through its centre where the outline then still does not self-intersect, so that the planes run
    -- through the arc's axis. Where the outline would self-intersect, the arc goes by its chord.
    let hubs := l.map fun e => match e.edge.curve with | .circle c .. => some c | _ => none
    -- Consecutive arcs about one centre pass through it only once.
    let before := hubs.drop (hubs.length - 1) ++ hubs
    let hubbed := ((points.zip (hubs.zip before)).flatMap fun (p, c, b) =>
      if c.isSome && b == c && hubs.length > 1 then [] else p :: c.toList)
    let sound := fun (l : List P2) =>
      let walls := Solid.sides l
      l.Nodup && ccw l == l && (Brep.pairs walls).all fun ((a, b), (c, d)) =>
        -- Two sides that share an end must not fold back along each other, and other sides must not intersect.
        if b == c || d == a then
          let (x, y, z) := if b == c then (a, b, d) else (c, d, b)
          Solid.left x y z ≠ 0 || (dot2' (x.1 - y.1, x.2 - y.2) (z.1 - y.1, z.2 - y.2)).sign < 0
        else Solid.left a b c * Solid.left a b d > 0 || Solid.left c d a * Solid.left c d b > 0 ||
          (Solid.left a b c = 0 && Solid.left a b d = 0 &&
            [(c, a, b), (d, a, b), (a, c, d)].all fun (x, y, z) => (dot2' (x.1 - y.1, x.2 - y.2) (x.1 - z.1, x.2 - z.2)).sign > 0)
    let viaHubs := hubs.any (·.isSome) && points.length ≥ 2 && sound (hubbed.map flat)
    let points := if viaHubs then hubbed else points
    let corners := points.map flat
    let corners := if (Solid.sides corners).all fun (a, b) => corners.all fun c => Solid.left a b c = 0 then [] else corners
    let parts := convexParts corners.length corners (if viaHubs then hubs.filterMap fun c => c.map flat else [])
    let parts := parts.filter fun part => (twiceArea part).sign > 0
    let whole := corners.length < 3 || cutWhole corners parts
    -- Whether a side is clear of the segment of an arc about `c` to the left of its chord from `a` to `b`, as
    -- `Cap.clear` has it.
    let clear := fun (c : P3) (r2 : Surd) (a b : P3) ((p, q) : P3 × P3) =>
      let turn := fun (p : P3) => (((b - a).cross (p - a)).dot n).sign
      let at_ := fun (p : P3) => (p - c).dot (p - c) - r2
      let (f, g) := (at_ p, at_ q)
      let m := (q - p).dot (q - p)
      let k := g - f - m
      turn p ≤ 0 && turn q ≤ 0 && (turn p < 0 || turn q < 0) ||
        f.sign ≥ 0 && g.sign ≥ 0 && (k.sign ≥ 0 || (k + 2 * m).sign ≤ 0 || (4 * m * f - k * k).sign ≥ 0)
    -- Whether a side of the polygon through the centres is clear of the sector about `c` from `a` counter-clockwise to
    -- `b`. Arcs about one centre that follow each other pass through it once. So the only sides at `c` are the first
    -- and the last radius of their sectors, and are clear. The polygon is simple, so another side crosses neither of
    -- these. It can cross a radius that two of the sectors share. So where it is less than the arcs' radius from `c`,
    -- inside these sectors, its point nearest to `c` is in one of them, or on a radius of it.
    let beside := fun (c : P3) (r2 : Surd) (a b : P3) ((p, q) : P3 × P3) =>
      let turn := fun (x y : P3) => ((x.cross y).dot n).sign
      let (u, v, e) := (a - c, b - c, q - p)
      let k := -((p - c).dot e / e.dot e)
      let k := if k.sign < 0 then 0 else if (k - 1).sign > 0 then 1 else k
      let d := p - c + e.smul k
      let within := if turn u v > 0 then turn u d ≥ 0 && turn d v ≥ 0
        else if turn u v < 0 then turn u d ≥ 0 || turn d v ≥ 0 else turn u d ≥ 0
      p == c || q == c || !within || (d.dot d - r2).sign ≥ 0
    let chords := l.filterMap fun e => e.ends
    let apart := l.zipIdx.all fun (e, i) => match e.edge.curve, e.ends with
      | .circle c _ _ _ r2, some (a, b) =>
        let left := decide (e.fwd = Solid.runs e n)
        if viaHubs then !left || (Solid.sides points).all (beside c r2 a b) else
          let (a, b) := if left then (b, a) else (a, b)
          chords.zipIdx.all fun (side, j) => i == j || clear c r2 a b side
      | _, _ => true
    let wall := fun (a b : P3) => let m := (b - a).cross n; (Surf.plane m (m.dot a), false)
    let over := fun (part : List P2) =>
      let part := part.map back
      prim ((Solid.sides part).map (fun (a, b) => wall a b) ++ ends) ((joinBoxes (part.map Box.point)).bind box)
    let arcs ← l.filterMapM fun e => do
      match e.edge.curve, e.ends with
      | .line .., _ => return none
      | .circle c _ _ _ r2, some (a, b) =>
        let turn := Solid.runs e n
        let left := decide (e.fwd = turn)      -- This holds when the arc runs counter-clockwise, viewed against `n`.
        let r ← rootOf "an arc's radius" r2
        let near := tubeBox c (c + reach) n r
        if viaHubs then
          -- This is the sector from one end to the other, of less than half a revolution.
          let (a, b) := if left then (a, b) else (b, a)
          if (((a - c).cross (b - c)).dot n).isZero then
            return some (left, prim ((.cyl c n r2, false) :: wall b a :: ends) (some near))
          if Surd.sign (((a - c).cross (b - c)).dot n) > 0 then
            return some (left, prim ((.cyl c n r2, false) :: wall c a :: wall b c :: ends) (some near))
          else return some (left, prim ((.cyl c n r2, false) :: ends) (some near) \ prim [wall c b, wall a c] none)
        return some (left, prim ((.cyl c n r2, false) :: (if left then wall b a else wall a b) :: ends) (some near))
      | _, _ => refuse .unsupported "a flat face with an edge that is no line or circle is not done"
    let added := (arcs.filter (·.1)).map (·.2)
    let cut := (arcs.filter (!·.1)).map (·.2)
    if !(whole && apart) then
      let fan := match points.map flat with
        | hub :: rest => (rest.zip (rest.drop 1)).filterMap fun (a, b) =>
          if Solid.left hub a b = 0 then none else some (ccw [hub, a, b])
        | [] => []
      -- Through the corners alone the polygon can cross itself. Then parts that enclose as much need not make it up.
      let l := (if whole && sound corners then parts else fan).map over ++ arcs.map (·.2)
      return odd l.length l
    match parts.map over ++ added with
    | [] => refuse .invalid "a flat face with no outline has no wall"
    | all => return cuts (unions all) cut

/-- The solid of every point, revolved about the z axis, that is left of some of the `lines` of its cross-section and
within `more`. -/
protected def between (lines : List (P2 × P2)) (more : List (Surf × Bool)) (points : List P2) (r : Surd) : Solid :=
  let box := joinBoxes (points.map fun p =>
    let out := p.1 + r
    (Box.point (vec out out (p.2 + r))).join (Box.point (vec (-out) (-out) (p.2 - r))))
  prim (more ++ lines.filterMap fun (a, b) => turnedSide a b) box

/-- `turnedSlab s p q t` is the part of a face of revolution between the points `p` and `q` of its profile `s`, offset
by `t` along its normals and revolved about the z axis. Where `t` is negative, the offset is against the normals. Offset
inward past where its normals meet, only the part up to there has its nearest point on the face. -/
def turnedSlab (s : Surf) (p q : P2) (t : Surd) : Res Solid := do
  match s with
  | .cyl .. | .cone .. | .plane .. =>
    let d := (q.1 - p.1, q.2 - p.2)
    let len ← rootOf "a section's length" (d.1 * d.1 + d.2 * d.2)
    -- This is its normal pointing away from the axis, or against it upright.
    let m := (d.2 / len, -d.1 / len)
    let m := if m.1.sign < 0 then (-m.1, -m.2) else m
    let t := match s with
      | .cyl .. => if (p.1 + t).sign < 0 then -p.1 else t
      | _ => t
    let off := fun (x : P2) => (x.1 + m.1 * t, x.2 + m.2 * t)
    return revolveCut [p, q, off q, off p]
  | .torus _ _ R r =>
    -- We take a sector of the tube's cross-section, counter-clockwise from `p` to `q`, of at most half a revolution.
    let o := vec 0 0 0; let z := vec 0 0 1
    let (lo, hi) := if t.sign > 0 then (r, r + t) else (r + t, r)
    let round := (Surf.torus o z R hi, false) :: (if lo.sign > 0 then [(Surf.torus o z R lo, true)] else [])
    return Solid.between [((R, 0), p), (q, (R, 0))] round [(R, 0)] hi
  | _ => refuse .unsupported "a turned face of another kind is not done"

/-- `wedge c a p q s` is the part of the solid `s` about the axis `a` through `c`, from the point `p` round to `q`,
viewed against `a`: nothing more than half a turn. -/
def wedge (c a p q : P3) (s : Solid) : Res Solid := do
  let m := a.cross (p - c)
  let n := a.cross (q - c)
  -- From `p` we keep `m · x ≥ 0`, and up to `q` we keep `n · x ≤ 0`.
  let small := (m.dot (q - c)).sign ≥ 0
  let sides := [(Surf.plane (-m) (-(m.dot c)), false), (Surf.plane n (n.dot c), false)]
  if small then return s ∩ prim sides none
  return s \ prim (sides.map fun (s, f) => (s, !f)) none

/-- `slab f loops t inward` is the region that a part of the face `f` sweeps when offset by `t` along its normals. It
goes out of the solid, or into it when `inward` holds. -/
def slab (f : Face) (loops : List (List Coedge)) (t : Surd) (inward : Bool) : Res Solid := do
  let along := f.out != inward          -- This holds when the offset is along the surface's own outward normal.
  let t' := if along then t else -t
  let all := loops.flatten
  match f.surf with
  | .plane n d =>
    let len ← rootOf "a plane's normal" (n.dot n)
    let n := n.smul len.inv
    let d := d / len
    let out := if f.out then n else -n
    let ends := if along then [(Surf.plane n (d + t), false), (Surf.plane (-n) (-d), false)]
      else [(Surf.plane n d, false), (Surf.plane (-n) (t - d), false)]
    let reach := n.smul t'
    -- The outer loop runs counter-clockwise about the outward normal.
    let sized ← loops.mapM fun l => do
      let v ← l.mapM Coedge.moment
      let turn ← signOf "which way a loop on a flat face runs" (Val.sum (v.map fun (m : V3 Val) => m.dot (V3.of out)))
      return (l, decide (turn > 0))
    match sized.filter (·.2), sized.filter (!·.2) with
    | [(o, _)], holes =>
      let o ← flatLoop out o ends reach
      let holes ← holes.mapM fun (l, _) => flatLoop (-out) l ends reach
      return cuts o holes
    | _, _ => refuse .unsupported "a flat face of more outlines than one is not done"
  | .sphere c r2 =>
    let r ← rootOf "a ball's radius" r2
    let (lo, hi) := if along then (r, r + t) else (r - t, r)
    let shell := (Surf.sphere c (hi * hi), false) :: (if lo.sign > 0 then [(Surf.sphere c (lo * lo), true)] else [])
    let limits ← all.mapM fun e => do
      match e.edge.curve with
      | .circle o a _ _ rr =>
        -- This is the side of the edge that the face is on, bounded by a cone from the centre or a plane through it.
        let p := e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0))
        let g := p - c
        let way := e.edge.curve.way ((e.edge.ends.map (·.1)).getD (.turn 1 0))
        let into := (if f.out then g else -g).cross (if e.fwd then way else -way)
        let w := o - c
        if w.isZero then return (Surf.plane (if (a.dot into).sign > 0 then -a else a) (if (a.dot into).sign > 0 then -(a.dot c) else a.dot c), false)
        return (Surf.cone c w (rr / w.dot w), (w.dot into).sign < 0)
      | _ => refuse .unsupported "a ball's face with an edge that is no circle is not done" [.surf f.surf]
    return prim (shell ++ limits) (some ((Box.point c).grow (up hi)))
  | .torus c a R r =>
    if all.isEmpty then
      let (lo, hi) := if along then (r, r + t) else (r - t, r)
      let whole := fun (r : Surd) => prim [(.torus c a R r, false)] (some ((Box.point c).grow (up (R + r))))
      return if lo.sign > 0 then whole hi \ whole lo else whole hi
    turned c a t' along all
  | .cyl c a _ | .cone c a _ => turned c a t' along all
  | .quad .. | .husk .. =>
    if !all.isEmpty then refuse .unsupported s!"a part of a {f.surf.kind}'s face moved along its normals is not done" [.surf f.surf]
    let some moved ← Solid.Surf.out f.surf t' | refuse .invalid s!"a face on {f.surf.told} moved by {t} is nothing; take a smaller distance" [.surf f.surf]
    let (lo, hi) := if along then (f.surf, moved) else (moved, f.surf)
    let box ← match hi with
      | .husk c u _ w long s => pure (Surf.huskBox c u w long s)
      | .sphere c r2 => pure ((Box.point c).grow (Iv.sqrtOfSquare (.ofSurd r2)).hi)
      | s => do
        let some (c, u, _, w, long) ← Surf.spheroid? s | refuse .unsupported "a surface without end is not done"
        pure (Surf.huskBox c u w long 0)
    return prim [(hi, false), (lo, true)] (some box)
  | _ => refuse .unsupported s!"a {f.surf.kind}'s face moved along its normals is not done" [.surf f.surf]
where
  /-- A face of revolution bounded by circles about its axis, either full or between two of its sections. -/
  turned (c a : P3) (t' : Surd) (along : Bool) (all : List Coedge) : Res Solid := do
    let round := all.filter fun e => match e.edge.curve with
      | .circle o b .. => a.parallel b && a.parallel (o - c)
      | _ => false
    let rest := all.filter fun e => !round.any (·.is e)
    let at_ ← round.mapM fun e => sectionAt c a (e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)))
    let at_ := at_.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) ([] : List P2)
    let whole ← match f.surf, at_ with
      | .torus _ _ R r, [p, q] =>
        -- We go around the tube's cross-section in the face's direction, from the circle it follows to the other.
        let some e := round.find? fun e => (sectionAt c a (e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)))).toOption == some p | refuse .unsupported "a turned face with no circle at an end is not done"
        let turn := Solid.runs e a
        let first := decide (e.fwd = f.out) = turn
        let (p, q) := if first then (p, q) else (q, p)
        -- We go at most a quarter turn at a time.
        let turns := fun (x : P2) => (((x.1 - R) / r, x.2 / r) : Surd × Surd)
        let stop := turnFrom (turns p) (turns q)
        let quarters : List (Surd × Surd) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
        let mids := sortBy (fun x y => turnLt (turnFrom (turns p) x) (turnFrom (turns p) y))
          (quarters.filter fun x => let y := turnFrom (turns p) x; !(y.2.isZero && y.1.sign > 0) && turnLt y stop)
        let l := p :: mids.map (fun x => (R + r * x.1, r * x.2)) ++ [q]
        pure (unions (← (l.zip (l.drop 1)).mapM fun (p, q) => turnedSlab f.surf p q t'))
      | .cone tip _ _, [p] =>
        -- The face closes at its apex. That is a vertex too, where the offset face opens up.
        let o ← sectionAt c a tip
        let s ← turnedSlab f.surf o p t'
        if !along then pure s else
          let d := (p.1 - o.1, p.2 - o.2)
          let len ← rootOf "a section's length" (d.1 * d.1 + d.2 * d.2)
          let m := (d.2.abs / len * t', -(d.1 / len * t') * Surd.ofRat d.2.sign)
          let e := (o.1 + m.1, o.2 + m.2)
          let cap := Solid.between [if d.2.sign > 0 then (e, o) else (o, e)] [(.sphere (vec 0 0 o.2) (t' * t'), false)] [o] t'
          pure (s ∪ cap)
      | _, [p, q] => turnedSlab f.surf p q t'
      | _, _ => refuse .unsupported s!"a {f.surf.kind}'s face between no two circles about its axis is not done" [.surf f.surf]
    limit (← whole.onAxis c a) rest all
  /-- The solid `s` restricted to between two sections, where the face does not go all the way round. -/
  limit (s : Solid) (rest all : List Coedge) : Res Solid := do
    if rest.isEmpty then return s
    let (c, a) := match f.surf with | .cyl c a _ | .cone c a _ | .torus c a _ _ => (c, a) | _ => (vec 0 0 0, vec 0 0 1)
    -- The circular edges run from one section to the other, counter-clockwise about `a`.
    let arcs := all.filterMap fun e => match e.edge.curve, e.edge.ends with
      | .circle o b .., some (x, y) => if !(a.parallel b && a.parallel (o - c)) then none else
        let (p, q) := (e.edge.curve.point x, e.edge.curve.point y)
        some (o, if Solid.runs e a then (p, q) else (q, p))
      | _, _ => none
    let some (o, _) := arcs.head? | refuse .unsupported "a turned face between no arcs is not done"
    if rest.length ≠ 2 then refuse .unsupported "a turned face of more than four edges is not done"
    -- An edge that ends on a circle, or a face that touches this one there, splits it into arcs that follow each other.
    let arcs := (arcs.filter (·.1 == o)).map (·.2)
    let ([p], [q]) := ((arcs.map (·.1)).filter fun p => !arcs.any (·.2 == p),
        (arcs.map (·.2)).filter fun q => !arcs.any (·.1 == q))
      | refuse .unsupported "a turned face whose arcs on a circle do not follow each other is not done"
    wedge c a p q s

/-- One of the faces of the edge `e`, at the point `p` of the edge. It is given with the solid's outward normal and the
direction into the face, both unit vectors. It is refused where the face has no normal, as at a cone's tip. -/
protected def beside (b : Brep) (e : Edge) (p way : P3) (u : Use) : Res (Surf × P3 × P3) := do
  let some s := b.surfs[u.surf]? | refuse .unsupported "an edge on a surface that the boundary does not list is not done"
  let g := s.grad p
  if g.isZero then refuse .unsupported "which way a face looks at a point where it has no normal is not told" [.surf s, .point p]
  let n := if u.out then g else -g
  let n := n.smul (← rootOf "a normal's length" (n.dot n)).inv
  let _ := e
  let w := n.cross (if u.fwd then way else -way)
  return (s, n, w.smul (← rootOf "an edge's length" (w.dot w)).inv)

/-- `offsetSize t` refuses the size `t` of an offset where it is below 0. Whatever offsets by a distance to one side passes it.
`sharply`, whose size has a sign, does not. -/
def offsetSize (t : Surd) : Res Unit := do
  if t.sign < 0 then refuse .invalid "its size is below 0, and has to be 0 or more" [.number t]

/-- `near b t inward kept sharp` is the region within `t` of the faces that `kept` accepts, each asked about by its surface
as it faces out of the solid (`Surf.facingOut`), outside the solid or inside it, as pieces to add or to subtract. When `sharp` holds, the offset faces are extended past an edge until they
meet. The names of the surfaces it makes are those of `nearNames`. Each piece is no more exact than `b`
(`Solid.withMark`). A `t` below 0 is refused (`offsetSize`), and for 0 there are no pieces.

At an edge between a kept face and an opening, a face that `kept` does not accept, the region ends square to the kept
face. Where the opening leans in over the region's side, by less than a right angle from the kept face extended, there
is a gap between the two, and the region runs on along the kept face extended until it meets the opening's surface. A
face runs on where it is flat, or is a cylinder or a cone and the edge goes round its axis. The rest is refused, and so
is an edge that runs on at a corner where the region's side bends round another edge.

At a corner, the region has a part of a ball where the corner itself is nearest. It has none where a face goes on round
the corner by more than half a turn. It is refused about a cone's tip that edges run to, and at a corner where an
opening meets two edges between kept faces that bend away from the region. -/
protected def near (b : Brep) (t : Surd) (inward : Bool) (kept : Surf → Bool) (sharp : Bool := false) :
    Res (List Solid) := do
  offsetSize t
  if t.isZero then return []
  let kept := fun (s : Surf) (out : Bool) => kept (s.facingOut out)
  let faces := (← b.faces).filter fun f => kept f.surf f.out
  let slabs := (← faces.mapM fun f => do
    let groups ← if f.loops.isEmpty then pure [[]] else Step.partsOf f
    groups.mapM fun l => slab f l t inward).flatten
  let met ← b.edges.mapM fun e => do
    -- A straight edge may end at a cone's tip, where the cone has no normal, so we look at its middle.
    let at_ := match e.curve, e.ends with
      | .line .., some (.t x, .t y) => .t ((x + y) * Surd.ofRat (1 / 2))
      | .line .., _ => .t 0
      | _, some (x, _) => x
      | _, none => .turn 1 0
    let p := e.curve.point at_
    let way := e.curve.way at_
    let by_ ← e.uses.mapM fun u => do
      let (s, n, i) ← Solid.beside b e p way u
      -- This is the inside of the offset surface. Nothing bounds it where the face has shrunk away.
      let along := u.out != inward
      let moved ← if sharp && kept s u.out then Surf.out s (if along then t else -t) else pure none
      return (kept s u.out, if inward then -n else n, i, (moved.map (·, !along)).toList, s, along)
    match by_ with
    | [] => return (e, false, [])
    -- This is where a sheet ends.
    | [_] => return (e, true, [])
    | [(k, m, i, o, f, side), (k', m', i', o', f', side')] =>
      if !k && !k' then return (e, false, [])
      if k && k' then
        let s := (m'.dot i).sign
        if s = 0 && (m.dot m').sign < 0 then refuse .unsupported "a wall at an edge as sharp as a knife's is not done"
        return (e, true, if s < 0 then [(m, i, o, none), (m', i', o', none)] else [])
      -- Only one face is kept, and `i'` runs into the opening. There is a gap only where that is on the region's side,
      -- away from the kept face.
      let (m, i, i', g, f, side) := if k then (m, i, i', f, f', side') else (m', i', i, f', f, side)
      -- The way into any other opening turns along a straight edge.
      if (e.curve matches .line ..) && !(f matches .plane .. | .cyl .. | .cone ..) then
        refuse .unsupported "a shell's wall that ends at a straight edge of a surface that twists is not done" [.surf f]
      let rise := (m.dot i').sign
      if (i.dot i').sign ≥ 0 || rise < 0 then return (e, true, []) else
      -- These surfaces run straight on, square to the edge.
      let straight := fun (s : Surf) => match s, e.curve with
        | .plane .., _ | .cyl .., .circle .. | .cone .., .circle .. => true
        | _, _ => false
      if !straight g then refuse .unsupported "a shell's wall that runs on past a curved face to an opening is not done" [.surf g]
      if straight f && rise > 0 then return (e, true, [(m, i, [], some (i'.smul (t / m.dot i')))])
      -- A round opening ends the region where the solid's inside is the inside of its surface.
      if inward && !side && (f matches .sphere .. | .cyl ..) then return (e, true, [(m, i, [(f, false)], none)])
      refuse .unsupported "a shell's wall that runs on to a round opening bent away from it is not done" [.surf f]
    | _ => refuse .unsupported "an edge of more faces than two is not done"
  -- No two points inside a round opening's surface, square to its axis, are further apart than this.
  let across := fun (l : List (Surf × Bool)) => l.foldl (init := (0 : Surd)) fun acc (s, _) => match s with
    | .sphere _ r2 | .cyl _ _ r2 => Surd.ofRat (2 * (Iv.sqrtOfSquare (.ofSurd r2)).hi).ceil
    | _ => acc
  -- No box bounds the extended part, since the offset faces themselves bound it.
  let bounded := fun (ball : Surf × Bool) (moved sides : List (Surf × Bool)) (box : Option Box) =>
    if sharp then prim (moved ++ sides) none else prim (ball :: sides) box
  let tubeOf := fun (e : Edge) (l : List (P3 × P3 × List (Surf × Bool) × Option P3)) =>
    show Res (Option Solid) from do
    if l.isEmpty then return none
    let moved := l.flatMap (·.2.2.1)
    match e.curve, e.ends with
    | .line p v, some (x, y) =>
      let p' := e.curve.point x; let q' := e.curve.point y
      let _ := p
      if let [(m, i, ends, far)] := l then
        -- Only one face is kept. We take the face itself, extended and offset, as far as the opening.
        let sides := [(.plane v (v.dot q'), false), (.plane (-v) (-(v.dot p')), false), (.plane i (i.dot p'), false),
          (.plane m (m.dot p' + t), false)]
        let box := fun (l : List P3) => joinBoxes ([p', q'].flatMap fun x => l.map fun d => Box.point (x + d))
        if let some far := far then
          let n := v.cross far
          let n := if (n.dot m).sign > 0 then -n else n
          return some (prim (sides ++ [(.plane n (n.dot p'), false)]) (box [vec 0 0 0, m.smul t, far]))
        let far := i.smul (-(across ends))
        return some (prim (sides ++ (.plane (-m) (-(m.dot p')), false) :: ends)
          (box [vec 0 0 0, m.smul t, far, far + m.smul t]))
      return some (bounded (.cyl p' v (t * t), false) moved ([(.plane v (v.dot q'), false), (.plane (-v) (-(v.dot p')), false)] ++
        l.map fun (_, i, _) => (.plane i (i.dot p'), false)) (some (tubeBox p' q' v t)))
    | .circle c a u w r2, ends =>
      let p := e.curve.point ((ends.map (·.1)).getD (.turn 1 0))
      let (rho, h) ← sectionAt c a p
      let len ← rootOf "an axis" (a.dot a)
      let flat := fun (m : P3) => ((m.dot (p - c) / rho, m.dot a / len) : P2)
      let _ := r2
      let off := fun (x : P2) (t : Surd) => ((rho + x.1 * t, h + x.2 * t) : P2)
      let s ← match l with
        | [(m, _), (m', _)] =>
          let (x, y) := (flat m, flat m')
          let turn := (x.1 * y.2 - x.2 * y.1).sign > 0
          let (x, y) := if turn then (x, y) else (y, x)
          let lines := [((rho, h), off x t), (off y t, (rho, h))]
          if sharp then
            let prim sides _ ← (Solid.between lines [] [] 0).onAxis c a | refuse .unsupported "an arc whose wedge is no one part is not done"
            pure (prim (moved ++ sides) none)
          else (Solid.between lines [(.torus (vec 0 0 h) (vec 0 0 1) rho t, false)] [(rho, h)] t).onAxis c a
        | [(m, i, ends, far)] =>
          -- Only one face is kept. We take the face itself, extended and offset, as far as the opening.
          let x := flat m
          if let some far := far then (revolveCut [(rho, h), off x t, off (flat far) 1]).onAxis c a else
          let far := fun (p : P2) => let y := flat (-i); ((p.1 + y.1 * across ends, p.2 + y.2 * across ends) : P2)
          let s ← (revolveCut [(rho, h), off x t, far (off x t), far (rho, h)]).onAxis c a
          pure (s ∩ prim ends none)
        | _ => refuse .unsupported "an arc on no face is not done"
      match ends with
      | none => return some s
      | some (x, y) =>
        let a := u.cross w
        return some (← wedge c a (e.curve.point x) (e.curve.point y) s)
    | _, _ => refuse .unsupported "the tube about an edge that is no line or circle is not done"
  let tubes ← met.filterMapM fun (e, _, l) => tubeOf e l
  -- What runs on past an edge ends square to the edge at its corners. Another face can leave a gap beyond that, up to
  -- where the face extended meets both the opening and that face.
  let gaps ← met.flatMapM fun (e, _, l) => do
    let ([(m, i, _, far)], some (x, y)) := (l, e.ends) | return []
    let some a := e.uses.find? fun u => (b.surfs[u.surf]?).any (kept · u.out) | return []
    [(x, -(e.curve.way x)), (y, e.curve.way y)].filterMapM fun (x, w) => do
      let p := e.curve.point x
      let others := b.edges.filter fun h => !(h.curve == e.curve && h.ends == e.ends) && h.corners.contains p &&
        h.uses.any (·.surf == a.surf)
      let [h] := others | refuse .unsupported "a shell's wall that runs on at a corner its face has twice is not done" [.point p]
      let [u] := h.uses.filter (·.surf != a.surf)
        | refuse .unsupported "a shell's wall that runs on at a seam is not done" [.point p]
      let some (hx, hy) := h.ends | refuse .unsupported "a corner at no end of its edge is not done"
      let (s, n, _) ← Solid.beside b h p (h.curve.way (if h.curve.point hx == p then hx else hy)) u
      let c := if inward then n else -n
      if (h.curve matches .line ..) && (h.curve.way hx).parallel w then return none
      if (c.dot w).sign ≤ 0 then
        refuse .unsupported "a shell's wall that runs on at a corner where its side bends round another edge is not done" [.point p]
      if (c.dot m).sign ≥ 0 && (c.dot i).sign ≤ 0 then return none
      let (some far, .line .., .plane ..) := (far, e.curve, s)
        | refuse .unsupported "a shell's wall that runs on at a corner between curved faces is not done" [.point p]
      let n := w.cross far
      let n := if (n.dot m).sign > 0 then -n else n
      let side := fun (n : P3) => (Surf.plane n (n.dot p), false)
      let gap := prim [side i, side (-w), side n, side c, (.plane m (m.dot p + t), false)] none
      return some gap
  -- At each vertex we take the part of the ball that faces away from all its edges.
  let points := (b.edges.filterMap fun e => e.ends.map fun (x, y) => [e.curve.point x, e.curve.point y]).flatten
    |>.foldl (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  let balls ← points.filterMapM fun p => do
    let at_ := met.flatMap fun (e, k, l) => match e.ends with
      | some (x, y) =>
        if !k then [] else
        (if e.curve.point x == p then [(e.curve.way x, l.flatMap (·.2.2.1), l.length != 2)] else []) ++
        (if e.curve.point y == p then [(-(e.curve.way y), l.flatMap (·.2.2.1), l.length != 2)] else [])
      | none => []
    -- What faces away from a cone's tip is bounded by all the lines through it, not by its edges alone.
    let tip := b.edges.any fun e => e.corners.contains p && e.uses.any fun u => match b.surfs[u.surf]? with
      | some (.cone c ..) => c == p
      | _ => false
    if tip && at_.any (!·.2.2) then refuse .unsupported "the region about a cone's tip that edges run to is not done" [.point p]
    -- A vertex with fewer than two edges that bend away between kept faces contributes nothing of its own.
    if (at_.filter (!·.2.2)).length < 2 then return none
    let ds := at_.map (·.1)
    let rays := (Brep.pairs ds).flatMap fun (x, y) => let r := x.cross y; [r, -r]
    let rays := rays.filter fun r => !r.isZero && ds.all fun d => (d.dot r).sign ≤ 0
    let wide := (Brep.pairs rays).any fun (x, y) => let n := x.cross y; rays.any fun z => !(n.dot z).isZero
    if !wide then return none
    -- The outermost edges all bend one way. Where they bend away from the region, the corner is a pit, and what faces
    -- away from its edges is on the other side.
    if !at_.any fun (d, _, none_) => !none_ && rays.any fun r => (r.dot d).isZero then return none
    -- Where a face has a re-entrant angle, it goes on there in every direction, and nothing is nearest to the corner.
    let around := b.edges.flatMap fun e => match e.ends with
      | some (x, y) => (if e.curve.point x == p then [(e, x, e.curve.way x)] else []) ++
          if e.curve.point y == p then [(e, y, -(e.curve.way y))] else []
      | none => []
    let faces := around.flatMap fun (e, x, d) => e.uses.map fun u => (e, x, d, u)
    let goesRound ← faces.anyM fun (e, x, d, u) => do
      let some f := b.surfs[u.surf]? | return false
      if !kept f u.out || f matches .cone .. then return false
      let (_, _, i) ← Solid.beside b e p (e.curve.way x) u
      return around.all fun (h, _, d') =>
        (h.curve == e.curve && d' == d) || !(h.uses.any (·.surf == u.surf)) || (i.dot d').sign < 0
    if goesRound then return none
    -- Beside an opening, the kept edges alone do not bound it.
    if faces.any fun (_, _, _, u) => (b.surfs[u.surf]?).any (!kept · u.out) then
      refuse .unsupported "a shell at a corner where an opening meets two edges between kept faces is not done" [.point p]
    let limits := ds.foldl (fun acc d => if acc.any fun (x : P3) => x.parallel d && (x.dot d).sign > 0 then acc else d :: acc) ([] : List P3)
    return some (bounded (.sphere p (t * t), false) (at_.flatMap (·.2.1)) (limits.map fun d => (.plane d (d.dot p), false)) (some ((Box.point p).grow (up t))))
  return (slabs ++ tubes ++ gaps ++ balls).map (·.withMark b.exactness)

/-- `nearNames b t inward kept named walls` is the surfaces that `near b t inward kept` can make, with their names, where
the surfaces of the recipe with the boundary `b`, with their tags, are `named` (`Solid.surfTags`). The surface of a face
that is offset carries the tags of the face, which has moved there. With `walls`, the face stays where it is, and the
offset one is the far side of a wall: it carries only the tags that every face next to that face has too, and which so name
more than the one face. The surface about an edge or a vertex carries the tags that every face there carries. Where `sole`
gives the names of a face (`Solid.soleNames`), it carries those, and the surfaces about edges and vertices carry none. -/
def nearNames (b : Brep) (t : Surd) (inward : Bool) (kept : Surf → Bool) (named : List (Surf × List String))
    (walls : Bool) (sole : Surf → Bool → Option (List String) := fun _ _ => none) : List (Surf × List String) :=
  let tags := b.surfs.map (·.tagsIn named)
  let tagsAt := fun (l : List Edge) => sharedOf <| l.flatMap fun e => e.uses.map fun u =>
    if (b.surfs[u.surf]?).any fun f => (sole f u.out).isSome then [] else tags[u.surf]?.getD []
  let faces := b.faceSides.filterMap fun (i, out) => do
    let f ← b.surfs[i]?
    if !kept (f.facingOut out) then none
    let moved ← (Surf.out f (if out != inward then t else -t)).toOption.join
    let edges := b.edges.filter (·.uses.any (·.surf == i))
    return (moved, (sole f out).getD (if walls && !edges.isEmpty then tagsAt edges else tags[i]?.getD []))
  let tubes := b.edges.filterMap fun e => match e.curve with
    | .line p v => some (Surf.cyl p v (t * t), tagsAt [e])
    | .circle c a _ _ r2 => (rootOf "a circle's radius" r2).toOption.map fun r => (Surf.torus c a r t, tagsAt [e])
    | _ => none
  let points := (b.edges.flatMap Edge.corners).foldl (fun acc p => if acc.contains p then acc else p :: acc) []
  let balls := points.map fun p => (Surf.sphere p (t * t), tagsAt (b.edges.filter fun e => e.corners.contains p))
  faces ++ tubes ++ balls

/-- `movedBy sides t u` is where the surface `u` goes when each of `sides`, the surfaces of a recipe with the side its
solid is on (`Solid.oriented`), is offset outward by `t`. -/
def movedBy (sides : List (Surf × Bool)) (t : Surd) (u : Surf) : List Surf :=
  sides.filterMap fun (s, flip) =>
    if (s.same u).isSome then (Surf.out s (if flip then -t else t)).toOption.join else none

/-- `grownRod sides t` is the set of points within `t` of a circular or elliptic cylinder between two planar ends at any
angle. It is `none` if `sides` is not such a cylinder, and for a `t` of 0, by which nothing grows. Points by the wall lie inside the offset wall, up to the planes
through its points nearest to the edges of the ends. Points by an end, past such a plane, are within `t` of the end
itself. It is no more exact than the boundary of the cylinder (`Solid.withMark`). A `t` below 0 is refused (`offsetSize`). -/
def grownRod (sides : List (Surf × Bool)) (t : Surd) : Res (Option Solid) := do
  let flats := sides.filterMap fun | (.plane n d, flip) => some (if flip then (-n, -d) else (n, d)) | _ => none
  let walls := sides.filter fun (s, _) => !(s matches .plane ..)
  let ([(wall, false)], [_, _]) := (walls, flats) | return none
  offsetSize t
  if t.isZero then return none
  let along ← match wall with
    | .cyl _ a _ => pure a
    | .tube _ u w => pure (u.cross w)
    | _ => return none
  let b ← Brep.makeUnbounded (prim sides none)
  if b.edges.length ≠ 2 || b.edges.any (·.ends.isSome) then return none
  let some moved ← Solid.Surf.out wall t | return none
  let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
  let ends ← flats.mapM fun (n, d) => do
    let some e := b.edges.find? fun e => ((e.curve.meets (.plane n d)).toOption.any (·.isNone)) | refuse .unsupported "a rod's end with no edge is not done"
    let some (c, u, w) := e.curve.frame? | refuse .unsupported "a rod's end with no round edge is not done"
    if let .circle _ a _ _ r2 := e.curve then
      let r ← rootOf "a cylinder's radius" r2
      let len ← rootOf "a plane's normal" (n.dot n)
      let round := prim [(.torus c a r t, false), side (-n) c] (some ((Box.point c).grow (up (r + t))))
      let flat := prim [(.cyl c a r2, false), side (-n) c, (.plane n (d + t * len), false)] (some ((Box.point c).grow (up (r + t))))
      return ((n, c), [round, flat])
    let (u, w) ← squared u w
    let s := t / (← rootOf "an ellipse's half axis" (u.dot u))
    -- For an end perpendicular to an elliptic wall, the plane is the end's own.
    let m ← if n.parallel along then pure n else do
      let some (_, x, y) := (← Curve.plateRims u w s).find? fun (a, _) => a.parallel along | refuse .unsupported "an elliptic cylinder cut aslant and grown is not done"
      let m := x.cross y
      pure (if (m.dot n).sign < 0 then -m else m)
    return ((m, c), [prim [(.plate c u w s, false), side (-m) c] (some (Surf.huskBox c u w false s))])
  let rod := unions (prim ((moved, false) :: ends.map fun ((m, c), _) => side m c) none :: ends.flatMap (·.2))
  return some (rod.withMark b.exactness)

/-- The set of points within `t` of the solid `s`, which is `s` itself for 0. A `t` below 0 is refused. It is no more exact than the
boundary of `s` it reads (`Solid.withMark`). -/
def grown (s : Solid) (t : Surd) : Res Solid := Res.asked "grown" s!"a solid grown by {t}" do
  -- The notes around a rod do not hide it, and stay around what it grows into, with the names of its faces.
  if let (notes, prim sides _) := s.peeled then
    if let some x ← grownRod sides t then return x.noted (notes.map (·.moved (movedBy sides t)))
  let b ← Brep.make s
  let made := unions (s :: (← Solid.near b t false fun _ => true))
  -- No face of `s` is left, unless nothing grows.
  let new := fun () => nearNames b t false (fun _ => true) s.surfTags false s.soleNames
  return (if t.isZero then made else made.renamed s new).withMark b.exactness

/-- The set of points of the solid `s` at least `t` from its outside, which is `s` itself for 0. A `t` below 0 is refused
(`offsetSize`). Where it reads the boundary of `s`, it is no more exact than that boundary
(`Solid.withMark`). A solid with a surface that is not proper is refused with that surface before any is moved, since moved it
could become a proper surface of another kind. -/
def shrunk (s : Solid) (t : Surd) : Res Solid := Res.asked "shrunk" s!"a solid shrunk by {t}" do
  offsetSize t
  if let some why := s.no then throwThe Refusal why
  -- We shrink an intersection of several half-spaces by shrinking each. For a plane, sphere,
  -- cylinder or cone, that is the same kind of surface offset inward.
  let rec each : Solid → Res (Option Solid)
    | prim sides box => do
      let l ← sides.mapM fun (s, flip) => do
        match s with
        | .plane n d => return (← Solid.Surf.out (if flip then .plane (-n) (-d) else s) (-t)).map (·, false)
        | .sphere .. | .cyl .. | .quad .. | .husk .. | .tube .. => return (← Solid.Surf.out s (if flip then t else -t)).map (·, flip)
        | .cone .. => if flip then return none else return (← Solid.Surf.out s (-t)).map (·, false)
        | _ => return none
      return if l.all (·.isSome) then some (prim (l.filterMap id) box) else none
    | inter a b => do
      match ← each a, ← each b with
      | some a, some b => return some (a ∩ b)
      | _, _ => return none
    | note n s => do return (← each s).map (note (n.moved (movedBy s.oriented (-t))))
    | union .. | diff .. | refused _ => return none
  if let some x ← each s then return x
  let b ← Brep.make s
  let made := cuts s (← Solid.near b t true fun _ => true)
  let new := fun () => nearNames b t true (fun _ => true) s.surfTags false s.soleNames
  return (if t.isZero then made else made.renamed s new).withMark b.exactness

/-- The set of points of the solid `s` within `t` of its faces, except faces on the surfaces that `opening`
accepts. How the wall ends at an opening is told at `near`. A `t` below 0 is refused. It is no more exact than the boundary of `s` it reads
(`Solid.withMark`). -/
def hollowed (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid :=
    Res.asked "hollowed" s!"a shell of thickness {t}" do
  let b ← Brep.make s
  turnedRight b.faced opening
  let made := s ∩ unions (← Solid.near b t true fun f => !opening f)
  return (made.carrying b.shown s fun () => nearNames b t true (fun f => !opening f) s.surfTags true).withMark b.exactness

/-- `s.passedOver b t still` is what the faces of the solid `s` with the boundary `b` pass over where they move outward by `t`,
or inward where `t` is negative, those staying for which `still` holds, and are extended until they meet (`near`). The pieces
are to be added to `s` or taken away. It is refused where that leaves a face that no face of `s` has moved to. So it is at a corner
where a hole's rim touches a wall, or where two pockets meet in a point: the faces there do not tell how they go on. The pieces
are no more exact than the boundary that shows this. -/
def passedOver (s : Solid) (b : Brep) (t : Surd) (still : Surf → Bool) : Res (List Solid) := do
  let inward := decide (t.sign < 0)
  let l ← Solid.near b t.abs inward (fun f => !still f) true
  let .ok after := Brep.make (if inward then cuts s l else s ∪ unions l)
    | refuse .unsupported "what its faces leave when they are moved is not found; take another thickness"
  let moved := b.sided.filterMap (shifted t still)
  if let some (f, _) := after.sided.find? fun f => !moved.any (facesAs f) then
    refuse .unsupported s!"its faces do not tell how they go on at a corner; moved, they would leave a face on {f.told}" [.surf f]
  return l.map (·.withMark after.exactness)

/-- `s.sharply t still` is the solid `s` with each face offset outward by `t`, and the offset faces extended until
they meet so that edges stay sharp. The surfaces for which `still` holds, asked about each as it faces out of the solid
(`Solid.sidesPicked`), do not move. For intersections and
differences of balls, half-spaces and the like, it is the solid of every point at least `-t` inside. A union is refused.

The parts of the recipe are moved where that is shown to give this (`sharplyByParts`), and else what the faces of `s` pass over is
added or taken away (`passedOver`), which is no more exact than the boundary of `s` (`Solid.withMark`). A recipe of a single part is
moved as such or refused. -/
def sharply (s : Solid) (t : Surd) (still : Surf → Bool) : Res Solid :=
  match s.sharplyByParts t still with
  | .ok made => return made
  | .error why => do
    if !(why.kind matches .unsupported) || s.hasUnion || (s.peeled).2 matches prim .. then throwThe Refusal why
    let b ← Brep.make s
    turnedRight b.faced still
    let l ← s.passedOver b t still
    let inward := decide (t.sign < 0)
    let made := if inward then cuts s l else s ∪ unions l
    return (made.renamed s fun () => nearNames b t.abs inward (fun f => !still f) s.surfTags false).withMark b.exactness

/-- `s.shell t opening` is the solid `s` minus everything more than `t` inside its faces. The faces on the surfaces
for which `opening` holds are left out, and they become the rim of the wall. It is asked about each as it faces out of the
solid (`Solid.sidesPicked`). The names of single faces stay on the outside,
and one is given up where the wall's inside lies on the surface it names; a tag of the whole part names both sides. A `t`
below 0 is refused. -/
def shell (s : Solid) (t : Surd) (opening : Surf → Bool) (offset := sharply) : Res Solid :=
    Res.asked "shell" s!"a shell of thickness {t}" do
  offsetSize t
  let (opening, mark) ← s.sidesPicked opening
  let inside := s.oriented.filterMap fun (r, flip) =>
    if opening (r.facingOut !flip) then none else (Surf.out r (if flip then t else -t)).toOption.join
  let outside := s.renoted fun n => { n with sides := if n.named then n.sides else n.sides.filter fun (u, _) => !u.among inside }
  return (outside \ (← offset (s.renoted fun n => { n with sides := [], named := false }) (-t) opening)).withMark mark

/-- `noHollow op t hollow` says that a wall of thickness `t`, made by the operation `op`, leaves no hollow, where
`hollow`, which is what the wall leaves inside the solid, is shown to be empty: its boundary is found exactly and has no
face. Otherwise it says nothing, also where `hollow` is refused. -/
def noHollow (op : String) (t : Surd) (hollow : Res Solid) : Option Refusal :=
  match hollow.bind Brep.make with
  | .ok b =>
    if b.edges.isEmpty && b.whole.isEmpty && b.exactness == .exact then
      some { kind := .invalid, why := s!"the wall of thickness {t} leaves no hollow; take a thinner one",
             operands := [.number t], operation := some op }
    else none
  | .error _ => none

/-- `s.shellFills t opening` says so where the wall of `s.shell t opening` is shown to leave no hollow (`noHollow`). The
shell is then `s` itself, and it is measured, not refused. This finds one more boundary, so it is for a caller that wants
to warn, and nothing in the kernel calls it. -/
def shellFills (s : Solid) (t : Surd) (opening : Surf → Bool) : Option Refusal :=
  noHollow "shell" t do return s ∩ (← s.sharply (-t) opening)

/-- `s.hollowedFills t opening` is `s.shellFills t opening` for the wall of `s.hollowed t opening`. -/
def hollowedFills (s : Solid) (t : Surd) (opening : Surf → Bool) : Option Refusal :=
  noHollow "hollowed" t do return s \ (← s.hollowed t opening)

/-- The set of points outside the solid `s` within `t` of its faces, except faces on the surfaces that `opening`
accepts. How the wall ends at an opening is told at `near`: at a convex edge, square to the wall's own face, whichever
way that leans. A `t` below 0 is refused. It is no more exact than the boundary of `s` it reads (`Solid.withMark`). -/
def wrapped (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid :=
    Res.asked "wrapped" s!"a wall of thickness {t} around a solid" do
  let b ← Brep.make s
  turnedRight b.faced opening
  -- Across a groove, what is near one side reaches into the solid past the other.
  let made := unions (← Solid.near b t false fun f => !opening f) \ s
  return (made.carrying b.shown s fun () => nearNames b t false (fun f => !opening f) s.surfTags true).withMark b.exactness

/-- A sheet is the part of one recipe's boundary that lies inside another, made of faces with no solid behind them.
Its outward side is the recipe's. -/
structure Sheet where
  of : Solid
  within : Solid := prim [] none

/-- `s.thickened out in_ sharp` is the set of points whose nearest point is within the sheet and that are no further
from it than `out` on one side and `in_` on the other. Each face is offset along its normals, with a fillet over its
creases. When `sharp` holds, the offset faces are instead extended until they meet. An `out` or `in_` below 0 is
refused. It is no more exact than the boundary of the sheet it reads (`Solid.withMark`). -/
def Sheet.thickened (s : Sheet) (out in_ : Surd) (sharp : Bool := false) : Res Solid :=
    Res.asked "thickened" s!"a sheet thickened by {out} and {in_}" do
  let b ← Brep.make (s.of ∩ s.within)
  let ends := (s.within.number none []).1.map (·.1)
  let kept := fun f => !ends.any fun e => (e.same f).isSome
  let edges := b.edges.map fun e => { e with uses := e.uses.filter fun u => (b.surfs[u.surf]?).any kept }
  let side := fun (t : Surd) (inward : Bool) => Solid.near { b with edges := edges } t inward kept sharp
  -- What reaches through the sheet to its other side does not belong to this side.
  let o ← side out false
  let i ← side in_ true
  let made := unions ((if o.isEmpty then [] else [unions o \ s.of]) ++ if i.isEmpty then [] else [unions i ∩ s.of])
  let names := fun (t : Surd) (inward : Bool) =>
    if t.isZero then [] else nearNames { b with edges := edges } t inward kept s.of.surfTags true
  return (made.carrying b.shown s.of fun () => names out false ++ names in_ true).withMark b.exactness

end LeanKernel.Solid
