import LeanKernel.Alike
import LeanKernel.Skin

/-!
# Edits

In this file we define edge chamfers and fillets, drafted sides, and deleted and moved faces.

## Main definitions

* `Solid.bevelled`, `Solid.bevelledTo`: chamfers of edges.
* `Solid.blended`: edges shaped to a conic tangent to their faces.
* `Solid.filleted`, `Solid.eased`: fillets of constant radius and of linearly varying radius.
* `Solid.opened`, `Solid.filled`: every convex edge filleted, or every concave edge filled.
* `Solid.edited`: faces deleted or moved.
* `Solid.drafted`: sides drafted.

## Tags

chamfer, fillet, blend, conic, draft, face deletion, edge, cross-section
-/

namespace LeanKernel.Solid
open LeanKernel

open scoped Quick

/-!
### Edges, by their cross-section

In the plane perpendicular to an edge, its two faces are lines or circles that intersect at one point. A chamfer is a
chord between them, and a fillet is an arc tangent to both.
-/

/-- A `Side` is a face's cross-section at an edge, either straight or an arc about a centre. The field `into` is the
unit direction away from the edge. -/
structure Side where
  into : P2
  out : P2
  centre : Option P2

def dot2 (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2
def add2 (a b : P2) (t : Surd) : P2 := (a.1 + b.1 * t, a.2 + b.2 * t)

/-- `s.chord p d` is the point on the side `s` at straight-line distance `d` from the edge at `p`. -/
def Side.chord (s : Side) (p : P2) (d : Surd) : Res P2 := do
  match s.centre with
  | none => return add2 p s.into d
  | some c =>
    let w := (p.1 - c.1, p.2 - c.2)
    let r2 := dot2 w w
    let co := 1 - d * d / (2 * r2)
    let si ← rootOf "a chord's turn" (1 - co * co)
    let r ← rootOf "an arc's radius" r2
    return (c.1 + w.1 * co + s.into.1 * r * si, c.2 + w.2 * co + s.into.2 * r * si)

/-- A `Bevel` specifies where a chamfer goes. It is either `d` along the first face and `e` along the second, or `d`
along the first face at an angle to it, given by its cosine and sine or as an `Angle`. -/
inductive Bevel where
  | two (d e : Surd)
  | angle (d cos sin : Surd)
  | angled (d : Surd) (a : Angle)

/-- The sizes of a bevel, without its angle. -/
def Bevel.sizes : Bevel → List Surd
  | .two d e => [d, e]
  | .angle d .. | .angled d _ => [d]

/-- `b.told what` says the bevel `b` in words, where `what` is what is made by it, such as "a chamfer". -/
def Bevel.told (what : String) (b : Bevel) : String :=
  let above := fun (l : List Surd) => if l.all (0 < ·.sign) then "" else " (a size has to be above 0)"
  match b with
  | .two d e => (if d == e then s!"{what} of {d}" else s!"{what} of {d} and {e}") ++ above [d, e]
  | .angle d .. | .angled d _ => s!"{what} of {d} at an angle" ++ above [d]

/-- How exact the bevel `b` is: that of its angle where it has an `Angle`, and `exact` otherwise. -/
def Bevel.mark : Bevel → Exactness
  | .angled _ a => a.mark
  | _ => .exact

/-- `b.ends p s t` is the pair of ends of the cross-section of the chamfer `b`. -/
def Bevel.ends (b : Bevel) (p : P2) (s t : Side) : Res (P2 × P2) := do
  match b with
  | .two d e => return (← s.chord p d, ← t.chord p e)
  | .angle d cos sin | .angled d { cos, sin, .. } =>
    let a ← s.chord p d
    if s.centre.isSome then refuse .unsupported "a bevel's angle from a round face is not done"
    -- The direction `u` points back toward the edge, rotated toward the other face.
    let side := if (s.into.1 * t.into.2 - s.into.2 * t.into.1).sign < 0 then -1 else (1 : Surd)
    let back := (-s.into.1, -s.into.2)
    let sin := -(sin * side)
    let u := (back.1 * cos - back.2 * sin, back.1 * sin + back.2 * cos)
    match t.centre with
    | none =>
      let n := t.out
      let k := dot2 u n
      if k.isZero then refuse .invalid "its second side runs along the face it should end on; take another angle"
      return (a, add2 a u (dot2 (p.1 - a.1, p.2 - a.2) n / k))
    | some c =>
      let w := (a.1 - c.1, a.2 - c.2)
      let v := (p.1 - c.1, p.2 - c.2)
      let l ← Curve.roots (dot2 u u) (2 * dot2 w u) (dot2 w w - dot2 v v)
      match l.filter (·.sign > 0) with
      | x :: rest => return (a, add2 a u (rest.foldl (fun x y => if (y - x).sign < 0 then y else x) x))
      | [] => refuse .invalid "its second side misses the face it should end on; take a smaller size or another angle"

/-- `touching p s t r convex` is the disc of radius `r` tangent to both sides near the edge, given by its centre and
its two points of tangency. The disc is inside the solid where the edge is convex, and outside it otherwise. Each side
runs through the edge `p`, or through `ps` and `pt`, where the disc has rolled on past the edge's faces. Of two
centres, it keeps those whose disc touches each side at or past where the side starts, and refuses where neither does.
Where a side is a turn the disc rides, a circle of no radius about where the side starts, the disc keeps off the face
beyond the turn. -/
def touching (p : P2) (s t : Side) (r : Surd) (convex : Bool) (ps : P2 := p) (pt : P2 := p) : Res (P2 × P2 × P2) := do
  let k := if convex then -r else r
  -- We offset each side by `k` along its outward normal, which gives a line `n · x = d` or a circle.
  let moved := fun (s : Side) (p : P2) => do
    match s.centre with
    | none => return (none, s.out, dot2 s.out p + k)
    | some c =>
      let w := (p.1 - c.1, p.2 - c.2)
      let rr ← rootOf "an arc's radius" (dot2 w w)
      let rr := if (dot2 w s.out).sign > 0 then rr + k else rr - k
      return ((some c, (0, 0), rr) : Option P2 × P2 × Surd)
  let x ← moved s ps
  let y ← moved t pt
  let onCircle := fun (n : P2) (d : Surd) (c : P2) (rr : Surd) => do
    -- These are the intersections of a line and a circle. The normal `n` may have any length.
    let n2 := dot2 n n
    let off := d - dot2 n c
    let hh := (rr * rr - off * off / n2) / n2
    if hh.sign < 0 then refuse .invalid "there is no room for it between the faces beside its edge; take a smaller radius" [.number r]
    let h ← rootOf "a round's centre" hh
    let m := add2 c n (off / n2)
    return ([add2 m (-n.2, n.1) h, add2 m (n.2, -n.1) h] : List P2)
  let places ← match x, y with
    | (none, n, d), (none, m, e) =>
      let det := n.1 * m.2 - n.2 * m.1
      if det.isZero then refuse .invalid "the two faces beside its edge run on smoothly into each other, so there is no corner to round"
      pure [((d * m.2 - n.2 * e) / det, (n.1 * e - d * m.1) / det)]
    | (none, n, d), (some c, _, rr) | (some c, _, rr), (none, n, d) => onCircle n d c rr
    | (some c, _, rr), (some c', _, rr') =>
      let n := (2 * (c'.1 - c.1), 2 * (c'.2 - c.2))
      onCircle n (dot2 c' c' - dot2 c c + rr * rr - rr' * rr') c rr
  -- Where the disc rides a turn there are two centres, mirror images of each other, and the nearer to the edge may be
  -- the one whose disc touches the other side behind where that side starts, off its face, or reaches over the face
  -- beyond the turn. One place is left to `Corner.rolled`, which tells which side then rides its turn.
  let onward := fun (o : P2) (s : Side) (q : P2) => match s.centre with
    | none => let x := add2 o s.out (-k); decide ((dot2 (x.1 - q.1, x.2 - q.2) s.into).sign ≥ 0)
    | some c => if q == c then decide ((dot2 (o.1 - q.1, o.2 - q.2) s.into).sign ≤ 0)
      else decide ((dot2 (o.1 - c.1, o.2 - c.2) s.into).sign ≥ 0)
  let places ← match places with
    | [o] => pure [o]
    | _ =>
      let kept := places.filter fun o => onward o s ps && onward o t pt
      if kept.isEmpty then refuse .invalid "its ball touches a face beside its edge only past where that face ends; take a smaller radius" [.number r]
      pure kept
  let far := fun (q : P2) => dot2 (q.1 - p.1, q.2 - p.2) (q.1 - p.1, q.2 - p.2)
  -- Where there is a choice, the centre is ahead of the edge.
  let way := (s.into.1 + t.into.1, s.into.2 + t.into.2)
  let ahead := places.filter fun q => (dot2 (q.1 - p.1, q.2 - p.2) way).sign > 0
  let o := match if convex && !ahead.isEmpty then ahead else places with
    | x :: rest => rest.foldl (fun x y => if (far y - far x).sign < 0 then y else x) x
    | [] => p
  let touch := fun (s : Side) (p : P2) => do
    match s.centre with
    | none => return add2 o s.out (-k)
    | some c =>
      let w := (o.1 - c.1, o.2 - c.2)
      let len ← rootOf "a round's touch" (dot2 w w)
      let v := (p.1 - c.1, p.2 - c.2)
      return (add2 c w ((← rootOf "an arc's radius" (dot2 v v)) / len) : P2)
  return (o, ← touch s ps, ← touch t pt)

/-- `bendsIn p s t` is whether the material lies between the sides `s` and `t`, which leave the edge in the same
direction. -/
def bendsIn (p : P2) (s t : Side) : Bool :=
  let bend := fun (s : Side) => match s.centre with
    | none => ((0, 0) : P2)
    | some c => let w := (c.1 - p.1, c.2 - p.2); let k := (dot2 w w).inv; (w.1 * k, w.2 * k)
  let x := bend s; let y := bend t
  (dot2 s.out (y.1 - x.1, y.2 - x.2)).sign < 0

/-- A `Stop` records where an edge ends. The edge ends perpendicular to itself where the next edge continues from it
or a face crosses it perpendicularly. Otherwise it ends at the faces that cross it, on the side it comes from. -/
structure Stop where
  at_ : P3
  /-- The direction continuing out of the edge. -/
  on : P3
  /-- What the faces that cross the edge keep of what runs along it (`keptBy`): the union of these parts, each the
  intersection of its sides. There are none where the edge ends perpendicular to itself, but for a convex edge where
  the solid ends there. -/
  faces : List (List (Surf × Bool))
  /-- The faces that the edge ends at and only touches, on its side. Anything running along the edge goes no further
  than they do. -/
  beside : List (Surf × Bool)
  /-- What `faces` is for a shape that has rolled on past the edge's own faces, and so out of the angle between them,
  where other faces can end it. It is `none` where that is not told. -/
  wide : Option (List (List (Surf × Bool))) := some faces
  /-- Whether the solid goes on past the end within the angle of a convex edge's faces, as below the foot of a post. -/
  goesOn : Bool := false

/-- Whether the edge ends perpendicular to itself at `t`, or runs on there. -/
def Stop.square (t : Stop) : Bool := t.faces.flatten.all fun (s, _) => match s with | .plane n _ => n.parallel t.on | _ => false

/-- `waysFrom b h p` is the directions in which the edge `h` of `b` leaves the point `p`: one where it ends there, two
where `p` lies between its ends, and none where it is not on `h`. An edge can run on through a corner of another, as
the ridge of a solid's end does over the foot of a wall that stands on it. -/
def waysFrom (b : Brep) (h : Edge) (p : P3) : Res (List P3) := do
  -- An end that is known only approximately is at the vertex that the edge shares with others.
  let atEnds := fun (h : Edge) => match h.ends, h.corners with
    | some (x, y), [u, v] => (if u == p then [h.curve.way x] else []) ++ (if v == p then [-(h.curve.way y)] else [])
    | _, _ => []
  let ends := atEnds h
  if !ends.isEmpty then return ends
  let both := fun (t : Curve.At) => let w := h.curve.way t; [w, -w]
  match h.curve with
  | .crossed .. | .tubed .. | .traced _ | .beside .. =>
    -- Where a curve on the same two surfaces ends at the point, this edge is another piece of it.
    let on := h.uses.all fun u => (b.surfs[u.surf]?.map fun s => s.side p == 0).getD false
    if !on || b.edges.any (fun e => e.uses.map (·.surf) == h.uses.map (·.surf) && !(atEnds e).isEmpty) then return []
    refuse .undecided "whether an edge runs through another's end is not told" [.point p]
  | _ =>
    let some t := h.curve.at? p | return []
    match t, h.ends with
    | _, none => return both t
    | .t t', some (.t x, .t y) => return if (x.lt t' && t'.lt y) || (y.lt t' && t'.lt x) then both t else []
    | .turn c s, some (.turn x y, .turn x' y') =>
      return if turnLt (turnFrom (x, y) (c, s)) (turnFrom (x, y) (x', y')) then both t else []
    | _, _ => return []

/-- Why a change along an edge is refused at an end where several faces meet. -/
def untold : String := "a change along an edge where it is not told which faces it ends at"

/-- `sorted le l` is the list `l` in the order `le`, where equal elements stay in the order they had. It recurses on the list alone, so
that Lean's kernel can compute it, which it cannot do for `List.mergeSort`. It is for short lists. -/
def sorted {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  l.foldr put []
where put (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: put a l

/-- `keptBy b g at_ d convex l` is what the faces `l` that cross the edge `g` at its end `at_`, which it leaves in
direction `d`, keep of what runs along the edge, as a union of intersections of their sides.

Seen along `d`, the edge's two faces leave it in two directions, and what is removed or filled lies in the angle between
them. The edges at the end divide that angle into sectors, and in each of them one face stops what runs along the edge,
from the face next to the edge's first face there to the face next to its second. Where the solid goes on within the
angle, as below the foot of a post, or is not there, as at a concave edge, no edge divides it, and those two faces run on
into it until they meet. To first order, how far along `d` the faces stop is a continuous function, linear in each
sector, and so it is the greatest, over the sectors, of the least of the faces that reach at least as far as the sector's
own all across it. So two faces that meet in a ridge both limit the change, and of two that meet in a valley either lets
it pass. Where two faces run on smoothly into each other, the planes along the edge through where they meet part them. -/
def keptBy (b : Brep) (g : Edge) (at_ : Curve.At) (d : P3) (convex : Bool) (l : List (Nat × Surf × Bool)) :
    Res (List (List (Surf × Bool))) := do
  if l.length ≤ 1 then return [l.map (·.2)]
  let p := g.curve.point at_
  let unclear : Refusal :=
      { kind := .unsupported, why := untold, operands := l.map (fun x => .surf x.2.1) ++ [.point p] }
  let [(u, n, i), (v, _, j)] ← g.uses.mapM fun u => do return (u, (← Solid.beside b g p (g.curve.way at_) u).2) | throwThe Refusal unclear
  -- The other edges at the end, each with the direction in which it leaves.
  let near : List (Edge × P3) := (← (b.edges.filter fun h => !(h.curve == g.curve && h.ends == g.ends)).mapM fun h => do
    return (← waysFrom b h p).map (h, ·)).flatten
  let other := fun (h : Edge) (k : Nat) => (h.uses.find? (·.surf ≠ k)).bind fun u => l.find? (·.1 = u.surf)
  -- The face beyond the edge's own face `u`, which leaves the edge in direction `i`. There is none where that face goes
  -- on past the end, or where the next one only touches the edge.
  let next := fun (u : Use) (i : P3) =>
    let all := near.filterMap fun (h, w) => if h.uses.any (·.surf = u.surf) then some (h, (-(w.dot d), w.dot i)) else none
    match all with
    | [] => none
    | x :: rest =>
      let (h, way) := rest.foldl (fun x y => if turnLt y.2 x.2 then y else x) x
      if way.2.sign < 0 then none else other h u.surf
  let (from_, to) : (Nat × Surf × Bool) × (Nat × Surf × Bool) ← match next u i, next v j with
    | some s, some t => pure (s, t)
    | some s, none | none, some s => return [[s.2]]
    | none, none => throwThe Refusal unclear
  let turn := fun (a b : P3) => ((a.cross b).dot d).sign
  let round := if turn i j ≠ 0 then turn i j else turn i (if convex then -n else n)
  let rays : List (Edge × P3) := near.filter fun (_, w) => turn i w = round && turn w j = round
  let rays := sorted (fun x y => turn x.2 y.2 ≠ -round) rays
  if from_.1 = to.1 && rays.isEmpty then return [[from_.2]]
  -- How far along `d`, from the end, the face `s` stops what lies in the direction `w`.
  let grads : List (Nat × P3) ← l.mapM fun (k, s, _) => do
    let g := s.grad p
    if (g.dot d).isZero then throwThe Refusal unclear
    return (k, g.smul (g.dot d).inv)
  let far := fun (k : Nat) (w : P3) => -(((grads.lookup k).getD d).dot w)
  -- How much further than the face `s` the face `t` reaches in the direction `w`, where they do not `meet` there.
  let more := fun (s t : Nat × Surf × Bool) (w : P3) (meet : Bool) => do
    let x := (far t.1 w - far s.1 w).sign
    if x = 0 && !meet && s.1 ≠ t.1 && !(s.2.1 matches .plane .. && t.2.1 matches .plane ..) then throwThe Refusal unclear
    return x
  -- The side toward `w` of the plane along the edge through the curve of `h`, which leaves the end in the direction `r`.
  let part := fun (h : Edge) (r w : P3) => do
    let m := d.cross r
    let s := Surf.plane m (m.dot p)
    if !(g.curve matches .line ..) || !(h.curve.meets s matches .ok none) || (m.dot w).isZero then throwThe Refusal unclear
    return (s, decide ((m.dot w).sign > 0))
  if rays.isEmpty then
    let (x, y) := (← more from_ to i true, ← more from_ to j true)
    if x = 0 && y = 0 then
      let some (h, r) := near.find? fun (h, _) => h.uses.any (·.surf = from_.1) && h.uses.any (·.surf = to.1) | throwThe Refusal unclear
      let (s, t) := (← part h r i, ← part h r j)
      if s.2 == t.2 then throwThe Refusal unclear
      return [[from_.2, s], [to.2, t]]
    let _ ← more from_ to i false
    let _ ← more from_ to j false
    if x ≤ 0 && y ≥ 0 then return [[from_.2], [to.2]]
    if x ≥ 0 && y ≤ 0 then return [(l.filter fun s => s.1 = from_.1 || s.1 = to.1).map (·.2)]
    throwThe Refusal unclear
  let faces : List (Nat × Surf × Bool) ← rays.foldlM (init := [from_]) fun acc (h, _) => do
    let some s := acc.getLast? | return acc
    if !h.uses.any (·.surf = s.1) then throwThe Refusal unclear
    let some t := other h s.1 | throwThe Refusal unclear
    return acc ++ [t]
  if (faces.getLast?.map (·.1)) ≠ some to.1 then throwThe Refusal unclear
  let ways := i :: rays.map (·.2) ++ [j]
  let sectors := faces.zipIdx.zip (ways.zip (ways.drop 1))
  let found ← sectors.mapM fun ((s, k), (x, y)) => do
    faces.zipIdx.mapM fun (t, m) => do
      let next := m + 1 = k || m = k + 1
      return (t, ← more s t x next, ← more s t y next)
  let smooth := (sectors.zip found).any fun (((s, _), _), l) => l.any fun (t, x, y) => t.1 ≠ s.1 && x = 0 && y = 0
  if smooth then
    let middles ← (ways.zip (ways.drop 1)).mapM fun (x, y) => do
      return x.smul (← rootOf "a direction" (x.dot x)).inv + y.smul (← rootOf "a direction" (y.dot y)).inv
    return ← (faces.zipIdx.zip middles).mapM fun ((s, k), w) => do
      let cuts ← (rays.zipIdx.filter fun (_, m) => m = k || m + 1 = k).mapM fun ((h, r), _) => part h r w
      return s.2 :: cuts
  let cells := (found.map fun l' => l.filter fun s => l'.any fun (t, x, y) => t.1 = s.1 && x ≥ 0 && y ≥ 0).eraseDups
  -- A part within another adds nothing.
  let cells := cells.filter fun c => !cells.any fun e => e.length < c.length && e.all fun s => c.any (·.1 = s.1)
  return cells.map (·.map (·.2))

/-- `stopAt b g at_ d e convex` is the `Stop` found where the edge `g`, or the curve it lies on, leaves its end `at_` in
direction `d`, curving by `e`. -/
def stopAt (b : Brep) (g : Edge) (at_ : Curve.At) (d e : P3) (convex : Bool) : Res Stop := do
  let p := g.curve.point at_
  -- An edge that only comes back the way it came, as beside a curved wall the edge touches, does not continue it.
  let goesOn := fun (w : P3) => d.parallel w && decide ((d.dot w).sign > 0)
  let runsOn := b.edges.any fun h => h.curve != g.curve && match h.ends with
    | some (x, y) => (h.curve.point x == p && goesOn (h.curve.way x)) || (h.curve.point y == p && goesOn (-(h.curve.way y)))
    | none => false
  -- Only the surfaces of the faces that meet at `p` end the edge there: others the solid was made from, such as a chord
  -- that a segment of its outline was cut by, have no face there.
  let ending := (← b.edges.mapM fun h => do return if (← waysFrom b h p).isEmpty then [] else h.uses.map (·.surf)).flatten
  let met := if runsOn then [] else b.surfs.zipIdx.filterMap fun (s, i) =>
    if g.uses.any (·.surf = i) || !ending.contains i || s.side p ≠ 0 then none else
      some (i, s, s.sideJet (Surf.along p (-d) e), s.sideJet (Surf.along p d e))
  let crossing := met.filterMap fun (i, s, here, there) =>
    if here = there then none else some (i, s, (if here = 0 then decide (there < 0) else decide (here > 0)))
  let beside := met.filterMap fun (_, s, here, there) =>
    if here = there && here ≠ 0 then some (s, decide (here > 0)) else none
  let square := fun (l : List (Surf × Bool)) => l.all fun (s, _) => match s with | .plane n _ => n.parallel d | _ => false
  let level := square (crossing.map (·.2))
  let faces ← if crossing.isEmpty then pure [] else if level then pure [crossing.map (·.2)] else
    keptBy b g at_ d convex crossing
  let bare := fun (l : List (List (Surf × Bool))) => if l.all square then [] else l
  -- Past the edge's own faces, the one face that stops everything between them gives way to its neighbour. The lesser
  -- of the two stops what lies there where they meet in a ridge, and the greater where they meet in a valley.
  let others := if level then [] else crossing.filter fun (_, s, _) => !faces.flatten.any (·.1 == s)
  let wide : Option (List (List (Surf × Bool))) ← match faces, others with
    | [_], [] | [], _ => pure (some (bare faces))
    | [[s]], [(j, o)] => do
      let some h ← b.edges.findM? fun h => do
          return !(← waysFrom b h p).isEmpty && h.uses.any (·.surf = j) && h.uses.any fun u => b.surfs[u.surf]? == some s.1
        | pure none
      let (q, w) := (h.curve.point h.middle, h.curve.way h.middle)
      let [(_, _, i), (_, m, _)] ← h.uses.mapM (LeanKernel.Solid.beside b h q w) | pure none
      let lean := (m.dot i).sign
      pure (if lean < 0 then some (bare [[s, o]]) else if lean > 0 then some (bare [[s], [o]]) else none)
    | _, _ => pure none
  -- Leaving the edge, one goes out of the solid through a face that ends it, and into it through one that it stands on.
  let into ← if !convex then pure [] else (crossing.filter fun (_, s, _) => faces.flatten.any (·.1 == s)).mapM fun (i, s, flip) => do
    let outs ← b.edges.filterMapM fun h => do
      return if (← waysFrom b h p).isEmpty then none else (h.uses.find? (·.surf = i)).map (·.out)
    if outs.any (· != outs.head?.getD false) then
      if level then return true else refuse .unsupported untold [.surf s, .point p]
    return outs.head? == some flip
  if !level && into.any (· != into.head?.getD false) then refuse .unsupported untold [.point p]
  -- Past a level end of a convex edge something can stand on the face there, in the cross-section's way.
  let carries := into.any id
  let faces := if !convex || level && carries then bare faces else faces
  return { at_ := p, on := d, faces, beside, wide, goesOn := carries && !level }

/-- A `Corner` is an edge together with the parts of its cross-section. -/
structure Corner where
  at_ : P2
  first : Side
  second : Side
  convex : Bool
  /-- How what is drawn on the cross-section is carried along the edge. It goes around this axis, or straight along
  the edge where there is none. -/
  axis : Option (P3 × P3)
  frame : P3 × P3 × P3
  /-- Where the edge starts and where it stops, if it does. -/
  ends : Option (Stop × Stop)
  /-- The semi-axes of an elliptic edge, the longer first. Its cross-section is at the end of the longer one. -/
  oval : Option (P3 × P3)
  /-- The faces of the first side and the second. -/
  uses : Use × Use
  /-- The cross-section of a face from its surface, outward normal and direction away from its edge, where that face
  lies along the edge as the edge's own faces do. -/
  side : Surf → P3 → P3 → Res Side

/-- `tried r` is `r`, and `none` where that is refused, so that another length can be tried. A refusal for the work it would take
is passed on, as another length would take as much. -/
def tried {α : Type} (r : Res (Option α)) : Res (Option α) := match r with
  | .error why => if (why.why.splitOn Poly.tooMuch).length > 1 then .error why else .ok none
  | .ok x => .ok x

/-- `cornersOn b pick first` is the list of cross-sections of the edges that `pick` selects. Each is determined by a
point on the edge and its two faces, which a refusal names where it names no other place, and the face for which `first` holds is put first, asked about its surface as it faces
out of the solid (`Surf.facingOut`). What is past an edge's end is looked at from the plane across the edge there. Where the points
at which that plane meets the crossings that end there take too much work (`Poly.tooMuch`), the edge is refused before any other work
is done on it. -/
def cornersOn (b : Brep) (pick : Edge → Bool) (first : Surf → Bool) : Res (List Corner) := do
  let crossings := (b.edges.filter fun e => e.curve matches .crossed .. | .tubed ..).map fun e => (e.curve, e.corners)
  let l ← b.edges.filterMapM fun e => do
    if !pick e then return none
    let at_ := e.middle
    let p := e.curve.point at_
    -- A refusal that names no place is about this edge.
    Except.mapError (fun (why : Refusal) => if why.operands.isEmpty then { why with operands := [.point p] } else why) do
    let by_ ← e.uses.mapM fun u => do return (u, ← Solid.beside b e p (e.curve.way at_) u)
    let [(us, s, n, i), (ut, t, m, j)] := by_ | refuse .unsupported "an edge of more faces than two is not done"
    let ((us, s, n, i), (ut, t, m, j)) := if first (t.facingOut ut.out) && !first (s.facingOut us.out) then ((ut, t, m, j), (us, s, n, i)) else ((us, s, n, i), (ut, t, m, j))
    let convex := decide ((m.dot i).sign < 0)
    let ends := fun (convex : Bool) => e.ends.mapM fun (x, y) => do
      let stop := fun (x : Curve.At) (back : Bool) => show Res Stop from do
        let q := e.curve.point x; let d := e.curve.way x
        let bend := match e.curve with | .circle c .. => (c - q).smul (Surd.ofRat (1 / 2)) | _ => vec 0 0 0
        for (g, l) in crossings do
          if l.contains q then
            if let .error _ := tried (g.meets (.plane d (d.dot q))) then
              let near := ", ".intercalate ([p.x, p.y, p.z].map fun x => ((Iv.ofSurd x).decimal? 3).getD "?")
              refuse .undecided s!"at an end of the edge whose middle is near ({near}), {Poly.tooMuch}" [.point p]
        stopAt b e x (if back then -d else d) bend convex
      return (← stop x true, ← stop y false)
    match e.curve with
    | .line _ v =>
      -- We take its cross-section in the perpendicular plane, with axes along the first face and its outward normal.
      let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
      let side := fun (s : Surf) (n i : P3) => do
        let centre ← match s with
          | .plane .. => pure none
          | .cyl c a _ => if a.parallel v then pure (some (flat (c - p))) else refuse .unsupported "an edge along a tube aslant is not done"
          | .cone .. => refuse .unsupported <| "an edge that runs straight down a cone is not done: a ball of one size does not " ++
              "roll straight along it. One that grows evenly from the cone's tip can"
          | _ => refuse .unsupported s!"an edge of a {s.kind} along a line is not done"
        return (⟨flat i, flat n, centre⟩ : Side)
      let (x', y') := (← side s n i, ← side t m j)
      let convex := if (m.dot i).isZero then bendsIn (0, 0) x' y' else convex
      return some ⟨(0, 0), x', y', convex, none, (p, i, n), ← ends convex, none, (us, ut), side⟩
    | .circle c a u v _ =>
      let len ← rootOf "an axis" (a.dot a)
      let k := a.smul len.inv
      let w := p - c
      let rho ← rootOf "a rim's radius" (w.dot w)
      let out := w.smul rho.inv
      let flat := fun (w : P3) => ((w.dot out, w.dot k) : P2)
      let side := fun (s : Surf) (n i : P3) => do
        let centre ← match s with
          | .sphere o _ => if a.parallel (o - c) then pure (some (0, (o - c).dot k)) else refuse .unsupported "a rim of a ball off its axis is not done"
          | .torus o d R _ => if a.parallel d && a.parallel (o - c) then pure (some (R, (o - c).dot k)) else
              refuse .unsupported "a rim of a ring off its axis is not done"
          | .plane m _ => if m.parallel a then pure none else refuse .unsupported "a rim aslant to its face is not done"
          | .cyl o d _ | .cone o d _ => if a.parallel d && a.parallel (o - c) then pure none else
              refuse .unsupported "a rim off its face's axis is not done"
          | _ => refuse .unsupported s!"a rim of a {s.kind} is not done"
        return (⟨flat i, flat n, centre⟩ : Side)
      let (x', y') := (← side s n i, ← side t m j)
      let convex := if (m.dot i).isZero then bendsIn (rho, 0) x' y' else convex
      let axis := (c, (u.cross v).smul (u.dot u).inv)
      return some ⟨(rho, 0), x', y', convex, some axis, (c, out, k), ← ends convex, none, (us, ut), side⟩
    | .ellipse c u w =>
      let (u, w) ← squared u w
      let a := u.cross w
      let k := a.smul (← rootOf "an axis" (a.dot a)).inv
      let far ← rootOf "a rim's half axis" (u.dot u)
      let out := u.smul far.inv
      -- We take the cross-section at the end of the longer semi-axis, where the edge runs along the shorter. It goes
      -- around `u × w` as before.
      let sides ← (← e.uses.mapM (Solid.beside b e (c + u) w)).mapM
        fun (s, n, i) => do
          match s with
          | .plane m _ => if !m.parallel a then refuse .unsupported "an elliptic rim aslant to its face is not done"
          | .tube .. => if !(n.dot a).isZero then refuse .unsupported "an elliptic rim aslant to its face is not done"
          | _ => refuse .unsupported s!"an elliptic rim of a {s.kind} is not done"
          return (s, (⟨(i.dot out, i.dot k), (n.dot out, n.dot k), none⟩ : Side))
      let [(s, x), (t, y)] := sides | refuse .unsupported "an edge of more faces than two is not done"
      let (x, y) := if first t && !first s then (y, x) else (x, y)
      return some ⟨(far, 0), x, y, convex, some (c, k), (c, out, k), ← ends convex, some (u, w), (us, ut),
        fun s _ _ => refuse .unsupported "a round rolled on past an elliptic edge's faces is not done" [.surf s]⟩
    | .beside .. | .bow .. | .cube .. | .traced _ | .crossed .. | .tubed .. =>
      let between := " and ".intercalate ((e.uses.filterMap (b.surfs[·.surf]?)).map fun s => s!"a {s.kind}")
      refuse .unsupported (s!"the edge between {between} is neither straight nor a circle nor an ellipse, and it is done only " ++
        "along those; leave that edge out") [.point e.mark]
  if l.isEmpty then refuse .invalid "no edge is picked; an edge is picked by the point at its middle, so check which points `pick` accepts"
  return l

/-- `corners' b pick first` is `cornersOn b` for the edges whose marks (`Edge.mark`) `pick` selects. -/
def corners' (b : Brep) (pick : P3 → Bool) (first : Surf → Bool) : Res (List Corner) := cornersOn b (pick ·.mark) first

/-- `c.conic a b w2` is the surface tangent to both faces at the cross-section points `a` and `b` and curving
between them as a conic. The conic's middle control point is the edge, with weight `√w2`, and the conic is swept
around the axis or along the edge. -/
def Corner.conic (c : Corner) (a b : P2) (w2 : Surd) : Res Surf := do
  if c.oval.isSome then refuse .unsupported "a conic along an elliptic edge is not done"
  if c.first.centre.isSome || c.second.centre.isSome then refuse .unsupported "a conic beside a round face is not done"
  let (p, i, n) := c.frame
  if c.axis.isSome then return .turned p n (Conic.blend a c.at_ b w2)
  let at_ := fun (x : P2) => p + i.smul x.1 + n.smul x.2
  bent at_ a c.at_ b w2

/-- `c.half a b` is the region left of the line from `a` to `b` in the cross-section, swept around or along. It is
`none` where the two ends coincide. -/
def Corner.half (c : Corner) (a b : P2) : Res (Option (Surf × Bool)) := do
  if a == b then return none
  if let some (u, w) := c.oval then
    let (o, _, k) := c.frame
    let far := c.at_.1
    -- The region is `x α + z β ≤ γ`, where `x` is the distance out from the centre at the end of the longer
    -- semi-axis.
    let (α, β) := (b.2 - a.2, a.1 - b.1)
    let γ := α * a.1 + β * a.2
    if α.isZero then return some (.plane (k.smul β) (β * k.dot o + γ), false)
    if β.isZero then
      return some (← if a.1 == far then pure (Surf.tube o u w) else Solid.Surf.huskOut o u (vec 0 0 0) w false 0 (a.1 - far), α.sign < 0)
    return some (.eave (o + k.smul ((γ - α * far) / β)) u w (k.smul (far * α / β)), α.sign < 0)
  match c.axis with
  | some (o, k) =>
    let some s := turnedSide a b | return none
    let .prim [(s, f)] _ ← onAxis o k (prim [s] none) | refuse .unsupported "a side that its box does not keep is not done"
    return some (s, f)
  | none =>
    let (o, i, n) := c.frame
    let m := i.smul (b.2 - a.2) - n.smul (b.1 - a.1)
    return some (.plane m (m.dot (o + i.smul a.1 + n.smul a.2)), false)

/-- `c.disc o r` is the disc of radius `r` about the point `o` of the cross-section, swept around or along. -/
def Corner.disc (c : Corner) (o : P2) (r : Surd) : Res Surf := do
  if let some (u, w) := c.oval then
    let (p, _, k) := c.frame
    let off := o.1 - c.at_.1
    if !(off * off - r * r).isZero then refuse .unsupported "a round along an elliptic edge that does not touch its wall there is not done"
    if (w.dot w - r * c.at_.1).sign < 0 then refuse .invalid "it is wider than the elliptic edge allows where that bends the most; take a smaller radius"
    return .bead (p + k.smul o.2) u w (k.smul r) (off.sign > 0)
  match c.axis with
  | some (p, k) =>
    let len ← rootOf "an axis" (k.dot k)
    let q := p + k.smul (o.2 / len)
    return if o.1.isZero then .sphere q (r * r) else .torus q k o.1 r
  | none =>
    let (p, i, n) := c.frame
    return .cyl (p + i.smul o.1 + n.smul o.2) (i.cross n) (r * r)

/-- `halfway e t after` is an angle about halfway from `e` to `t`, counter-clockwise from `e` where `after` holds, and
clockwise otherwise. Where `t` is half a turn away or more, it is a quarter turn from `e`. It is rational. -/
def halfway (e t : Turn) (after : Bool) : Turn :=
  let to := if after then turnFrom e t else turnFrom t e
  let (x, y) : Surd × Surd :=
    if to.2.sign > 0 then (e.1 + t.1, e.2 + t.2) else if after then (-e.2, e.1) else (e.2, -e.1)
  let (x, y) := ((Iv.ofSurd x).lo, (Iv.ofSurd y).lo)
  let t := y / (Iv.sqrtHi (x * x + y * y) + x.abs)
  let t := mkRat (t * (2 ^ 30 : Nat)).floor (2 ^ 30)
  let (c, s) := ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
  (Surd.ofRat (if x < 0 then -c else c), Surd.ofRat s)

/-- `fewDigits k u r e t after` is `halfway e t after`, or an angle near it whose direction has few digits. Angles are measured from
`u`, of length `r`, about the unit vector `k`, and where `k` is along a coordinate axis, a direction square to it can be rational
though `u` is not. It lies between the angles halfway to `e` and halfway to `t`. -/
def fewDigits (k u : P3) (r : Surd) (e t : Turn) (after : Bool) : Turn :=
  let half := halfway e t after
  let across := ([vec 1 0 0, vec 0 1 0, vec 0 0 1] : List P3).filter fun x => (x.dot k).isZero
  match across, half.ahead after e, half.ahead after t with
  | [x, y], some _, some _ =>
    if r.sign ≤ 0 || !(u.dot u - r * r).isZero then half else
    let w := k.cross u
    let v := u.smul half.1 + w.smul half.2
    let (a, b) := ((Iv.ofSurd (v.dot x)).lo, (Iv.ofSurd (v.dot y)).lo)
    let tan := b / (Iv.sqrtHi (a * a + b * b) + a.abs)
    let ends := (e.ahead after (halfway e half after), e.ahead after (halfway half t after))
    let found := (List.range 28).findSome? fun bits =>
      let q := mkRat (tan * (2 ^ (bits + 2) : Nat) + 1 / 2).floor (2 ^ (bits + 2))
      let (c, s) := ((1 - q * q) / (1 + q * q), 2 * q / (1 + q * q))
      let d := x.smul (.ofRat (if a < 0 then -c else c)) + y.smul (.ofRat s)
      let z : Turn := (d.dot u * r.inv, d.dot w * r.inv)
      match ends.1, e.ahead after z, ends.2 with
      | some lo, some at_, some hi => if Turn.before lo at_ && Turn.before at_ hi then some z else none
      | _, _, _ => none
    found.getD half
  | _, _, _ => half

/-- `sideOver l s` is on which side of the surface `s` the convex hull of the points `l` is shown to lie: `some true` for
its inside. The hull may touch a plane, and the surface of a ball, a cylinder or a cone from inside. -/
def sideOver (l : List P3) (s : Surf) : Option Bool :=
  let v := l.map fun x => (s.side x).sign
  let byBox := fun (_ : Unit) => (joinBoxes (l.map Box.point)).bind fun (b : Box) => s.sideIv b.ivs
  if l.isEmpty then none else match s with
  | .plane .. => if v.all (· ≤ 0) then some true else if v.all (· ≥ 0) then some false else none
  | .sphere .. | .cyl .. | .cone .. => if v.all (· ≤ 0) then some true else byBox ()
  | _ => byBox ()

/-- `solid.agrees side parts` is whether `solid` is shown to be the union of the intersections `parts` wherever `side`
says on which side of the surfaces one is. That has to follow from the sides of the surfaces that bound `parts`, taken
in every way, whatever the sides of the others that `side` does not tell. -/
def agrees (solid : Solid) (side : Surf → Option Bool) (parts : List (List (Surf × Bool))) : Bool :=
  let (tab, rule) := solid.number (some ⟨none, []⟩) []
  let surfs : List (Surf × Nat) := (tab.map (·.1)).zipIdx
  let find : Surf × Bool → Option (Nat × Bool) := fun (s, flip) =>
    surfs.findSome? fun (t, i) => (t.same s).map fun turned => (i, flip != turned)
  match parts.mapM (·.mapM find) with
  | none => false
  | some parts =>
    let known : Array (Option Bool) := (tab.map fun (s, _) => side s).toArray
    let free := (parts.flatten.map (·.1)).eraseDups.filter fun i => ((known[i]?).join).isNone
    let rec go : List Nat → Array (Option Bool) → Bool
      | [], known =>
        let within := fun i => (known[i]?).join
        Brep.settle rule within tab.length == some (parts.any (·.all fun (i, flip) => within i == some !flip))
      | i :: rest, known => go rest (known.setIfInBounds i (some true)) && go rest (known.setIfInBounds i (some false))
    free.length ≤ 6 && go free known

/-- The shells of the boundary `b` that have edges, each as the numbers of its edges: one shell for each part of the
solid, and one for each cavity in it. The edges of a loop hang together, and those of two loops of one face do where they
bound one region of it. Which loops do is asked last on curved faces, where it can take long, and only where it matters. -/
def shellsOf (b : Brep) : Res (List (List Nat)) := do
  let join := fun (groups : List (List Nat)) (l : List Nat) =>
    let (met, apart) := groups.partition (·.any l.contains)
    (l ++ met.flatten).eraseDups :: apart
  let number := fun (l : List Coedge) => l.filterMap (·.number b)
  let faces ← b.faces
  let (flat, curved) := faces.partition (·.surf matches .plane ..)
  let loops := faces.flatMap fun f => f.loops.map number
  let groups ← (flat ++ curved).foldlM (init := loops.foldl join []) fun groups f => do
    if groups.any fun l => f.loops.all fun x => (number x).any l.contains then return groups
    let parts ← Step.partsOf f
    -- On these, loops that no measure tells apart are given as one part.
    let blind := match f.surf with
      | .torus .. | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. => true
      | _ => false
    if blind && parts.length ≤ 1 && f.loops.length > 1 && (f.measure.toOption.map (·.parts)) != some 1 then
      refuse .undecided s!"which part of a {f.surf.kind} a loop bounds is not told"
    return parts.foldl (fun groups part => join groups (part.flatMap number)) groups
  return groups.filter (!·.isEmpty)

/-- The part of the boundary `b` that has the edges with the numbers `l`, as `shellsOf` gives them. -/
def _root_.LeanKernel.Brep.shell (b : Brep) (l : List Nat) : Brep := { b with edges := l.filterMap (b.edges[·]?), whole := [] }

/-- `standsPast b solid t forward from_ to` is whether the solid `solid`, with the boundary `b`, goes on from the plane
`from_` into the region `t`, which reaches from there to the plane `to`. It is `some true` where all that `solid` has
there goes on straight from `from_` and ends before `to`, and `some false` where nothing does, or where what does is one
part with a face on `own`, the change's own surface: it stays on the solid by that face. It is `none` where only a part
does, as under something that hangs over, or where that part goes on past `to`. The mark of the boundary that tells
it comes with the answer. Both planes face the way that leads from the one to the other, and `forward s out` is whether a
face of the surface `s` is shown to look nowhere back. -/
def standsPast (b : Brep) (solid t : Solid) (forward : Surf → Bool → Bool) (from_ to : Surf) (own : Option Surf := none) :
    Res (Option (Bool × Exactness)) := do
  let x ← Brep.make (solid.bare ∩ t)
  if x.edges.isEmpty && x.whole.isEmpty then return some (false, x.exactness)
  let faces := (← x.faces).map fun f => (f.surf, f.out)
  let on := fun (s : Surf) => faces.any fun (f, _) => (f.same s).isSome
  if !on from_ then return some (false, x.exactness)
  if let some s := own then
    -- A face of the solid's own that looks the same way there would hide whether it goes on past `own`.
    let looks := faces.filterMap fun (f, out) => (f.same s).map (· != out)
    let hidden := b.edges.any fun e => e.uses.any fun u =>
      (((b.surfs[u.surf]?).bind (·.same s)).map (· != u.out)).any looks.contains
    if !looks.isEmpty then
      return if !hidden && (← shellsOf x).length ≤ 1 then some (false, x.exactness) else none
  -- Where a part of the solid only begins at `from_`, a face there looks back.
  let begins := b.edges.any fun e => e.uses.any fun u => ((b.surfs[u.surf]?).bind (·.same from_)).any (· == u.out)
  let straight := faces.all fun (f, out) => (f.same from_).isSome || forward f out
  return if straight && !on to && !begins then some (true, x.exactness) else none

/-- Why a change along an edge is refused where the faces at its end do not decide how far it goes. -/
def unended : String := "where a change along an edge ends at faces aslant to it is not told"

/-- `t.tries i n hull` is how far out of the edge from its end `t`, in lengths of `t.on`, the faces there may keep nothing more of the
cross-section, which lies within the polygon `hull` of the plane along `i` and `n`. Floating point proposes these numbers, and nothing
is claimed of them: `Stop.beyond` checks each. -/
def Stop.tries (t : Stop) (i n : P3) (hull : List P2) : List Rat :=
  let on := t.faces.flatten.flatMap fun (s, flip) => hull.filterMap fun q =>
    let f : JetF := s.poly (alongF (P3.float (t.at_ + i.smul q.1 + n.smul q.2)) (P3.float t.on) ⟨0, 0, 0⟩)
    let l := if f.c2.abs < 1e-9 * f.c1.abs then [-f.c0 / f.c1] else
      let h := (max 0 (f.c1 * f.c1 - 4 * f.c2 * f.c0)).sqrt
      [(-f.c1 - h) / (2 * f.c2), (-f.c1 + h) / (2 * f.c2)]
    match l.filter (· > -1e-9) with
    | [] => none
    -- A point that is past the face from the start, as inside a ball that the edge ends on, comes out again further on.
    | [x] => some (if flip && l.length = 2 then (0, some x) else (x, none))
    | x :: y :: _ => if x ≤ y then some (x, some y) else some (y, some x)
  -- It does not continue as far as where it reaches one again.
  let far := on.foldl (fun m x => max m x.1) 0
  let next := on.foldl (fun m x => min m (x.2.getD (2 * x.1 + 1))) (2 * far + 1)
  -- A face that a point crosses only once does not limit it further out, and where the faces' sides are shown
  -- only for a box about the cross-section, it may have to be further out still.
  let again := on.foldl (fun m x => (x.2.map (min m)).getD m) (2 * far + 1)
  [far + max far next, far + max far again, 4 * far + 2].map fun x => floatRat (x / 2)

/-- `t.beyond i n hull d` holds only if the faces at the end `t` of an edge keep nothing of the cross-section, which lies within the
polygon `hull` of the plane along `i` and `n`, at `d` lengths of `t.on` out of the edge. Its arithmetic is exact. In each part of
what the faces keep, one face has the whole cross-section beyond it there.

Where that face keeps a half-space or the inside of a ball, a cylinder or a cone, which is convex and holds the edge's end, it keeps
nothing further out either. Where it keeps the outside of one of these, whatever is carried along the edge is inside it
over one stretch, which holds that place. So up to there the face stops it once and for all, though it may keep
something again further out. -/
def Stop.beyond (t : Stop) (i n : P3) (hull : List P2) (d : Rat) : Bool :=
  let l := hull.map fun q => t.at_ + t.on.smul (Surd.ofRat d) + i.smul q.1 + n.smul q.2
  let gone := fun ((s, flip) : Surf × Bool) => match s with
    | .plane .. => l.all fun x => let v := s.side x; if flip then v < 0 else v > 0
    | .sphere .. | .cyl .. | .cone .. => if flip then l.all (s.side · < 0) else
        -- What the face keeps is convex, so it lies on one side of the face's tangent plane at the edge's end.
        (joinBoxes (l.map Box.point)).any (fun b => s.sideIv b.ivs == some false) ||
          (s.side t.at_ == 0 && let g := s.grad t.at_; l.all fun x => (g.dot (x - t.at_)).sign > 0)
    | _ => false
  t.faces.flatten.all (fun (s, _) => s matches .plane .. | .sphere .. | .cyl .. | .cone ..) && t.faces.all (·.any gone)

/-- `t.reach i n hull` is a place out of the edge from its end `t` where nothing more of the cross-section, which lies within the
polygon `hull` of the plane along `i` and `n`, is kept by the faces there. `Stop.tries` proposes it, and `Stop.beyond` checks it. -/
def Stop.reach (t : Stop) (i n : P3) (hull : List P2) : Res P3 := do
  if t.faces.isEmpty then return t.at_
  match (t.tries i n hull).find? fun d => 0 ≤ d && t.beyond i n hull d with
  | some d => return t.at_ + t.on.smul (Surd.ofRat d)
  | none => refuse .undecided unended [.point t.at_]

/-- `t.nearest i n hull` is a place as `t.reach i n hull` gives, but the nearest to the edge that halving the way there finds. -/
def Stop.nearest (t : Stop) (i n : P3) (hull : List P2) : Option P3 :=
  if t.faces.isEmpty then some t.at_ else
    ((t.tries i n hull).find? fun d => 0 ≤ d && t.beyond i n hull d).map fun d =>
      let near := (List.range 7).foldl (fun d _ => if t.beyond i n hull (d / 2) then d / 2 else d) d
      t.at_ + t.on.smul (Surd.ofRat near)

/-- `t.clear i n hull v` is the place nearest to the end `t` of an edge, among some before the middle of the edge, which
runs along `v`, where the faces at that end keep all of the cross-section, which lies within the polygon `hull`. The corners tell this for a
face that keeps a convex part. For one that keeps the outside of a ball, a cylinder or a cone, the plane tells it that touches the
face at the edge's end: all of the ball is on the one side of it, and the corners have to be on the other. -/
def Stop.clear (t : Stop) (i n : P3) (hull : List P2) (v : P3) : Option P3 :=
  ([1 / 16, 1 / 8, 1 / 4, 1 / 2] : List Rat).findSome? fun k =>
    let p := t.at_ - t.on.smul (Surd.ofRat k * (t.on.dot v).abs / t.on.dot t.on)
    let l := hull.map fun q => p + i.smul q.1 + n.smul q.2
    let holds := fun ((s, flip) : Surf × Bool) => match s, flip with
      | .plane .., true => l.all fun x => s.side x ≥ 0
      | .sphere .., true | .cyl .., true | .cone .., true =>
        s.side t.at_ == 0 && let g := s.grad t.at_; l.all fun x => (g.dot (x - t.at_)).sign > 0
      | _, true => false
      | _, false => l.all fun x => s.side x ≤ 0
    if t.faces.any (·.all holds) then some p else none

/-- Whether the faces at the end `t` of a convex edge are where the solid ends, so that between the edge's ends all of
the cross-section is taken. -/
def Corner.capped (c : Corner) (t : Stop) : Bool := c.convex && !t.goesOn

/-- What `Corner.between` needs to know of the solid that is changed: its recipe, its boundary, the two faces of the
edge, each with whether the solid is inside its surface, where the change stays between them, and the sides `near` on which
alone it is wanted. -/
structure Ground where
  solid : Solid
  brep : Brep
  own : List (Surf × Bool)
  near : List (Surf × Bool)

/-- `s.without p` is whether the recipe `s` is shown not to contain the point that the small step `p` from a point
reaches, not even on its boundary. -/
def without : Solid → V3 Jet → Bool
  | prim sides _, p => sides.any fun (s, flip) => if flip then s.sideJet p < 0 else s.sideJet p > 0
  | union a b, p => a.without p && b.without p
  | inter a b, p => a.without p || b.without p
  | diff a b, p => a.without p || within b p
  | refused _, _ => true
  | note _ s, p => s.without p
where
  /-- Whether the recipe is shown to contain the point, with everything around it. -/
  within : Solid → V3 Jet → Bool
    | prim sides _, p => sides.all fun (s, flip) => if flip then s.sideJet p > 0 else s.sideJet p < 0
    | union a b, p => within a p || within b p
    | inter a b, p => within a p && within b p
    | diff a b, p => within a p && b.without p
    | refused _, _ => false
    | note _ s, p => within s p

/-- `c.ownOnly solid wide r` refuses where the region `r`, which a change along the convex edge of `c` takes from `solid`, holds a part
of it that does not hang together with the edge there, as a piece of another body beside it. A part that does so within `wide`,
which holds `r`, is the edge's own. A hollow that lies all within the region is no part, whatever its faces are. -/
def Corner.ownOnly (c : Corner) (solid wide r : Solid) : Res Unit := do
  if !c.convex then return
  let ends := match c.ends with | some (x, y) => [x.at_, y.at_] | none => []
  let other := fun (r : Solid) => show Res (Option P3) from do
    let x ← Brep.make (solid.bare ∩ r)
    let shells ← shellsOf x
    let balls := x.whole.filter (·.2)
    if shells.length + balls.length ≤ 1 then return none
    -- The faces of a shell that goes round a hollow look into it, so that they enclose less than nothing.
    let sign := fun (l : List Nat) => (do
      let faces ← (← (x.shell l).faces).mapM (·.bounded)
      signOf "a volume" (Val.sum (faces.map (·.volume))) : Res Int).toOption
    let parts := (shells.map fun l => (sign l, l.filterMap (x.edges[·]?))).filter (·.1 != some (-1))
    if parts.length + balls.length ≤ 1 then return none
    if parts.any (·.1.isNone) then
      refuse .undecided "whether what lies where it cuts is a hollow or another part of the solid is not told" [.point c.frame.1]
    let parts := parts.map (·.2)
    let apart := parts.filter fun l => !l.any (·.corners.any ends.contains)
    return some <| ((apart ++ parts).flatten.head?.map (·.mark)).getD c.frame.1
  if let .ok none := other wide then return
  if let some p ← other r then
    refuse .unsupported (s!"it would take a piece of another part of the solid, at {p}, that does not hang together with the edge there; " ++
      "take a smaller size, or make it before that part is joined") [.point p]

/-- `c.between g l hull s keep` is the union of the parts `s`, made from the cross-section points `l` carried along the
edge or around it, limited to what the change of the solid `g` along the edge takes or fills. The cross-section lies
within the polygon of the points `hull`, less the inside of `keep`.

Where the solid ends, at a convex edge, the whole cross-section is taken between the planes square to the edge at its
ends. What is taken past an end is what the faces there keep where these are shown to be all that bounds the solid there
(`agrees`). Elsewhere the solid itself decides, by the boundary of what it has in the cross-section past the end
(`standsPast`). At the other ends, where the solid goes on or a corner is filled, the change ends at the faces that the
edge ends at (`Stop.faces`). Where the faces at the ends are not shown to be all that bounds the solid in the whole region, nothing
but the edge's own part may be there (`Corner.ownOnly`). -/
def Corner.between (c : Corner) (g : Ground) (l hull : List P2) (s : List Solid) (keep : Option Surf) : Res Solid := do
  let made := fun (box : Option Box) => unions (s.map fun s => match s with
    -- The parts are the kernel's own, each a `prim`, with a note of tags around it or none.
    | prim l _ => prim l box
    | note n (prim l _) => note n (prim l box)
    | s => s)
  let less := fun (s : Solid) => match keep with | some k => s \ prim [(k, false)] none | none => s
  let alone := fun (r : Solid) => show Res Solid from do
    c.ownOnly (if g.near.isEmpty then g.solid else g.solid ∩ prim g.near none) r (less r)
    return r
  let within := fun (l : List (List (Surf × Bool))) (s : Solid) => match l with
    | [] => s
    | [l] => s ∩ prim l none
    | l => s ∩ unions (l.map (prim · none))
  let own := fun (s : Surf) => g.own.findSome? fun (t, k) => (t.same s).map (k != ·)
  -- Past a level end the change stops short of what stays on the solid by the change's own surface.
  let cut ← match keep, l with
    | some k, _ => pure (some k)
    | none, a :: b :: _ => pure ((← c.half a b).map (·.1))
    | _, _ => pure none
  match c.ends, c.axis with
  | none, none => refuse .unsupported "an edge with no ends is not done"
  | some (x, y), none =>
    let (_, i, n) := c.frame
    let beside := x.beside ++ y.beside
    let over := fun (l : List P3) => l.flatMap fun z => hull.map fun r => z + i.smul r.1 + n.smul r.2
    let side := fun (l : List P3) (s : Surf) => (own s).or (sideOver (over l) s)
    let span := fun (t u : Stop) (p q : P3) (more : List (Surf × Bool)) =>
      -- What runs from `p`, out of the end `t`, to `q`, out of the end `u`.
      made (joinBoxes ((over [p, q]).map Box.point)) ∩
        prim ([(Surf.plane t.on (t.on.dot p), false), (Surf.plane u.on (u.on.dot q), false)] ++ more ++ beside) none
    let whole := fun (t : Stop) => match t.faces with | [l] => l | _ => []
    let parted := fun (l : List Stop) (s : Solid) => (l.filter (·.faces.length > 1)).foldl (fun s t => within t.faces s) s
    let cap := fun (t : Stop) => c.capped t && !t.faces.isEmpty
    let caps := [x, y].filter cap
    let plain := fun (_ : Unit) => show Res Solid from do
      return parted [x, y] (span x y (← x.reach i n hull) (← y.reach i n hull) (whole x ++ whole y))
    if !caps.isEmpty && [x, y].all (fun t => cap t || t.faces.isEmpty) then
      if let (.ok p, .ok q) := (x.reach i n hull, y.reach i n hull) then
        let both := match caps with
          | [t] => t.faces
          | l => l.foldl (fun acc t => acc.flatMap fun a => t.faces.map (a ++ ·)) [[]]
        if g.solid.agrees (side [p, q]) both then return ← plain ()
    let flat := fun (t : Stop) => t.faces.flatten.all fun (s, _) => s matches .plane ..
    if caps.isEmpty && flat x && flat y then return ← alone (← plain ())
    -- At an end that a curved face stops, that face can come round to the edge again. So it limits the change only up to a
    -- place where it is shown to keep all of the cross-section.
    let held := [x, y].filter fun t => !cap t && flat t
    let more := held.flatMap whole
    let turn := fun (t : Stop) => ({ t with on := -t.on } : Stop)
    let run := y.at_ - x.at_
    let part := fun (t : Stop) => show Res (P3 × List Solid) from do
      if t.faces.isEmpty then return (t.at_, []) else
      if cap t then
        let kept ← match t.reach i n hull with
          | .ok q => pure (if g.solid.agrees (side [t.at_, q]) t.faces then some q else none)
          | .error _ => pure none
        if let some q := kept then
          let there := t.faces.any fun l => l.all fun (s, flip) => side [t.at_, q] s != some flip
          return (t.at_, if there then [within t.faces (span (turn t) t t.at_ q more)] else [])
        let wide := hull.foldl (fun (m : Rat) q => max m (up (dot2 q q))) 0
        let unit := t.on.smul (Surd.ofRat (Iv.sqrtHi (wide / (Iv.ofSurd (t.on.dot t.on)).lo)))
        let some k ← ([2, 8, 32] : List Rat).findSomeM? fun k => (do
          let q := t.at_ + unit.smul (Surd.ofRat k)
          let r := span (turn t) t t.at_ q more
          -- The gradient of a quadric is linear, so where it leans is told at the corners.
          let forward := fun (s : Surf) (out : Bool) => s.second && (over [t.at_, q]).all fun x =>
            let lean := ((s.grad x).dot t.on).sign
            if out then lean ≥ 0 else lean ≤ 0
          let plane := fun (p : P3) => Surf.plane t.on (t.on.dot p)
          match ← tried (standsPast g.brep g.solid (less r) forward (plane t.at_) (plane q) (if t.square then cut else none)) with
          | some (there, m) => return some [(if there then r else unions []).withMark m]
          | none => return none : Res (Option (List Solid)))
          | refuse .undecided unended [.point t.at_]
        return (t.at_, k)
      let q ← t.reach i n hull
      if flat t then return (q, [])
      let some p := t.clear i n hull run | refuse .undecided unended [.point t.at_]
      return (p, [within t.faces (span (turn t) t p q more)])
    let ((p, s), (q, s')) := (← part x, ← part y)
    alone (parted held (unions (span x y p q more :: s ++ s')))
  | ends, some (o, k) => do
    if let some (u, w) := c.oval then
      if ends.isSome then refuse .unsupported "a part of an elliptic rim is not done"
      let off := l.foldl (fun m z => max m (max (up (z.1 - c.at_.1).abs) (up z.2.abs))) 0
      if l.any fun z => (u.dot u - w.dot w).sign != 0 && (w.dot w - (c.at_.1 - z.1) * c.at_.1).sign < 0 then
        refuse .invalid "it is wider than the elliptic edge allows where that bends the most; take a smaller size"
      let ring := made (some ((Curve.roundBox o u w).grow off))
      return ← alone ring
    let big := fun (f : P2 → Surd) => hull.foldl (fun m x => max m (up (f x).abs)) 0
    let box := if c.first.centre.isNone && c.second.centre.isNone then
        -- Straight sides lie within the circles their vertices sweep.
        joinBoxes (l.map fun z => Curve.discBox (o + k.smul z.2) k z.1)
      else some ((Box.point o).grow (big (·.1) + big (·.2)))
    let some (x, y) := ends |
      let ring := made box
      return ← if g.solid.agrees (fun s => (own s).or (box.bind fun b => s.sideIv b.ivs)) [[]] then pure ring else alone ring
    let beside := x.beside ++ y.beside
    let faces := fun (l : List (List (Surf × Bool))) (s : Solid) => match l with
      | [] => if beside.isEmpty then s else s ∩ prim beside none
      | [l] => s ∩ prim (l ++ beside) none
      | _ => (if beside.isEmpty then s else s ∩ prim beside none) ∩ unions (l.map (prim · none))
    let u := x.at_ - o
    let turns := fun (p : P3) =>
      let r := (u.dot u).inv; let w := p - o
      ((w.dot u * r, w.dot (k.cross u) * r) : Turn)
    let on := fun ((a, b) : Turn) => o + u.smul a + (k.cross u).smul b
    let (tx, ty) : Turn × Turn := ((1, 0), turns y.at_)
    let around := fun (t : Turn) => hull.map fun (q : P2) => o + (on t - o).smul (q.1 * c.at_.1.inv) + k.smul q.2
    -- A box about the cross-section carried from the angle of `p` to that of `q`. No point of that arc is further from its
    -- chord than its midpoint is. Past half a turn, this distance is measured from the chord's own midpoint. No point of
    -- the cross-section is further from the edge than twice its vertices are.
    let sector := fun (p q : P3) =>
      let m := (p + q).smul (Surd.ofRat (1 / 2)) - o
      let d := Iv.sqrtOfSquare (.ofSurd (m.dot m))
      let less := decide ((k.dot ((p - o).cross (q - o))).sign ≥ 0)
      let bulge : Rat := up c.at_.1 + (if less then -d.lo else d.hi)
      let aside : Rat := hull.foldl (fun (m : Rat) (z : P2) => max m (up (z.1 - c.at_.1).abs + up (z.2 - c.at_.2).abs)) 0
      ((Box.point p).join (Box.point q)).grow (bulge + 2 * aside)
    -- A surface about the edge's own axis has the cross-section on one side all round where it has it at one place.
    let side := fun (b : Option Box) (s : Surf) =>
      let round := match s with
        | .plane m _ => m.parallel k
        | .cyl q a _ | .cone q a _ => a.parallel k && a.parallel (q - o)
        | .sphere q _ => k.parallel (q - o)
        | _ => false
      (own s).or <| match (if round then sideOver (around tx) s else none) with
        | some x => some x
        | none => match s with
          | .cyl .. => if round && (around tx).all (fun x => (s.side x).sign ≥ 0) && hull.all (·.1.sign ≥ 0) then some false
              else b.bind fun b => s.sideIv b.ivs
          | _ => b.bind fun b => s.sideIv b.ivs
    -- Points whose convex hull holds the cross-section carried from the angle `a` round to `b`, where that is less than
    -- half a turn: those at both angles, and where the tangents there to the circles of its points meet.
    let swept := fun (a b : Turn) =>
      let m := 1 + (a.1 * b.1 + a.2 * b.2)
      if m.sign > 0 && (a.1 * b.2 - a.2 * b.1).sign ≥ 0 then
        around a ++ around b ++ around ((a.1 + b.1) * m.inv, (a.2 + b.2) * m.inv)
      else []
    -- One plane, sphere or cylinder about a parallel axis that the edge ends at both ways parts each circle about the
    -- axis into one arc on either side of it. Then the solid has to be what it keeps all round. A plane along the axis
    -- cuts nothing off the change between the ends where that lies within the edge's circle and goes more than half
    -- round, so there the solid has to be that only from the one end on round to the other.
    let one := x.faces == y.faces && match x.faces with
      | [[(s, _)]] => (match s with | .plane .. | .sphere .. => true | .cyl _ a _ => a.parallel k | _ => false)
      | _ => false
    let gap := match x.faces with
      | [[(.plane m _, _)]] => if (m.dot k).sign == 0 && hull.all (fun q => (q.1 - c.at_.1).sign ≤ 0) then swept ty tx else []
      | _ => []
    if one && (!(c.capped x || c.capped y) || g.solid.agrees (fun s => (sideOver gap s).or (side box s)) x.faces) then
      return faces x.faces (made box)
    -- Whether the face keeps the whole cross-section carried round to `t`, or, where `kept` is false, keeps none of it.
    let clear := fun (t : Turn) (kept : Bool) ((s, flip) : Surf × Bool) =>
      let l := around t
      match s with
      | .plane .. => l.all fun x => let v := s.side x; if flip == kept then v > 0 else v < 0
      -- What the insides of these hold of the corners of a polygon, they hold of all of it.
      | .sphere .. | .cyl .. | .cone .. => if kept && !flip then l.all (s.side · < 0) else
          (joinBoxes (l.map Box.point)).any fun (b : Box) => s.sideIv b.ivs == some (flip != kept)
      | _ => (joinBoxes (l.map Box.point)).any fun (b : Box) => s.sideIv b.ivs == some (flip != kept)
    -- Another face that the edge ends at can reach round to where the edge is still the solid's, or be met again
    -- before the other end. So it limits only what lies between a place past the end where it keeps nothing of the
    -- cross-section and one before the end where it keeps all of it, which we look for nearer and nearer the end. In
    -- between, each circle about the axis goes once over a plane or a sphere.
    let nearer := fun (e other : Turn) (after : Bool) =>
      (List.range 7).foldl (init := ([] : List Turn)) fun acc _ => acc ++ [fewDigits k u c.at_.1 e (acc.getLast?.getD other) after]
    let place := fun (e other : Turn) (l : List (List (Surf × Bool))) (after kept : Bool) (first : Option Turn) =>
      match (first.toList ++ nearer e other after).find? fun t => l.flatten.all (clear t kept) with
      | some t => (pure t : Res Turn)
      | none => refuse .undecided unended [.point (on e)]
    -- What the change is from the angle `a` round to `b`, between the faces `l`.
    let piece := fun (a b : Turn) (l : List (List (Surf × Bool))) => show Res Solid from do
      return faces l (← wedge o k (on a) (on b) (made (some (sector (on a) (on b)))))
    -- What is taken past an end where the solid ends: `e` is the end's angle, and `after` whether past it is onward. With it comes
    -- the angle up to which the rest of the edge is worked: that of the end, or one before it where the faces there are shown to be
    -- all that bounds the solid from there on. Then no side of the change goes through the end, whose angle has long numbers.
    let past := fun (t : Stop) (e other : Turn) (after : Bool) => show Res (Turn × List Solid) from do
      if t.faces.isEmpty then return (e, [])
      let to := fun (z : Turn) => if after then (e, z) else (z, e)
      let alone := fun ((a, b) : Turn × Turn) => g.solid.agrees
        (fun s => (sideOver (swept a b) s).or (side (some (sector (on a) (on b))) s)) t.faces
      let there := (nearer e other after).find? fun z => t.faces.flatten.all (clear z false) && alone (to z)
      if let some z := there then
        let from_ := fun (i : Turn) => if after then (i, z) else (z, i)
        let i := ((nearer e other !after).find? fun i => alone (from_ i)).getD e
        let (a, b) := from_ i
        return (i, [← piece a b t.faces])
      let plane := fun (z : Turn) => let m := (k.cross (on z - o)).smul (if after then 1 else -1); Surf.plane m (m.dot o)
      let some r ← (nearer e other after).findSomeM? fun z => (do
        let (a, b) := to z
        let r ← piece a b []
        -- On these surfaces, how the gradient leans along the circles about the axis is linear.
        let corners := swept a b
        let forward := fun (s : Surf) (out : Bool) =>
          let told := match s with
            | .plane .. | .sphere .. => true
            | .cyl _ m _ | .cone _ m _ => m.parallel k
            | _ => false
          told && !corners.isEmpty && corners.all fun x =>
            let lean := ((s.grad x).dot (k.cross (x - o))).sign
            if out == after then lean ≥ 0 else lean ≤ 0
        match ← tried (standsPast g.brep g.solid (less r) forward (plane e) (plane z) (if t.square then cut else none)) with
        | some (there, m) => return some [(if there then r else unions []).withMark m]
        | none => return none : Res (Option (List Solid)))
        | refuse .undecided unended [.point t.at_]
      return (e, r)
    -- From where on, coming from the end `t`, all of the cross-section is worked, and the parts before that.
    let part := fun (t : Stop) (e other : Turn) (after bare : Bool) => show Res (Turn × List Solid) from do
      if c.capped t then past t e other after else
      if t.faces.isEmpty then return (e, [])
      let z ← place e other t.faces after false none
      let i ← place e other t.faces (!after) true (if bare then some other else none)
      return (i, [← if after then piece i z t.faces else piece z i t.faces])
    let ((i, s), (i', s')) := (← part x tx ty false y.faces.isEmpty, ← part y ty tx true x.faces.isEmpty)
    let mid ← if i == i' then pure [] else (return [← piece i i' []] : Res (List Solid))
    alone (unions (s ++ mid ++ s'))

/-- `c.nothingPast g t a b keep` refuses where something stands on the face at the square end `t` of a straight convex edge,
in the way of the cross-section between the chord `a b` and the edge, less what is in `keep`. It is for a change that
follows no cross-section past its end, since that varies along the edge. -/
def Corner.nothingPast (c : Corner) (g : Solid × Brep) (t : Stop) (a b : P2) (keep : Option Surf) : Res Unit := do
  if !c.capped t || t.faces.isEmpty || a == b then return
  let (a, b) := if Solid.left a b c.at_ < 0 then (b, a) else (a, b)
  let some chord ← c.half a b | return
  let (_, i, n) := c.frame
  let faces := [c.first, c.second].map fun f => let m := i.smul f.out.1 + n.smul f.out.2; (Surf.plane m (m.dot t.at_), false)
  let wide := up (dot2 a a + dot2 b b)
  let q := t.at_ + t.on.smul (Surd.ofRat (2 * Iv.sqrtHi (wide / (Iv.ofSurd (t.on.dot t.on)).lo)))
  let r := prim ([chord, (Surf.plane (-t.on) (-(t.on.dot t.at_)), false), (Surf.plane t.on (t.on.dot q), false)] ++ faces)
    (joinBoxes ([t.at_, q].flatMap fun z => [c.at_, a, b].map fun x => Box.point (z + i.smul x.1 + n.smul x.2)))
  let r := match keep with | some k => r \ prim [(k, false)] none | none => r
  let plane := fun (p : P3) => Surf.plane t.on (t.on.dot p)
  match ← standsPast g.2 g.1 r (fun _ _ => false) (plane t.at_) (plane q) (some (keep.getD chord.1)) with
  | some (false, _) => return
  | _ => refuse .unsupported "a change that varies along its edge, with something past the edge's end is not done" [.point t.at_]

/-- `c.beyond a b p o r2` is a bound of the cross-section that has the triangle `a b p` within and leaves out what the half-lines
from `b` through `a` and through `p` hold beyond the disc about `o` of squared radius `r2`, which both enter at these points: its
line crosses both within the disc. It is square to a direction of the frame, at a number with few digits, and far from the triangle
where the disc is large, so that other surfaces near the edge do not meet it. It is `none` where no such line does. -/
def Corner.beyond (c : Corner) (a b p o : P2) (r2 : Surd) : Res (Option (Surf × Bool)) := do
  let inside := fun (q : P2) => (r2 - dot2 (q.1 - o.1, q.2 - o.2) (q.1 - o.1, q.2 - o.2)).sign > 0
  let l := [a, b, p]
  let spread := fun (f : P2 → Surd) =>
    let l := l.map fun q => Iv.ofSurd (f q)
    l.foldl (fun m x => max m x.hi) (Iv.ofSurd (f b)).hi - l.foldl (fun m x => min m x.lo) (Iv.ofSurd (f b)).hi
  let wide := min (spread (·.1)) (spread (·.2))
  if wide ≤ 0 then return none
  -- Powers of two from the size of the disc down to that of the triangle.
  let across := (Iv.ofSurd r2).hi / (wide * wide)
  let least : Rat := 1 / 2 ^ (wide⁻¹.ceil.toNat.log2 + 1)
  for k in (List.range (across.ceil.toNat.log2 / 2 + 2)).reverse do
    let step := least * 2 ^ k
    for (pos, up) in [(false, true), (false, false), (true, true), (true, false)] do
      let at_ := fun (q : P2) => let x := if pos then q.1 else q.2; if up then x else -x
      let hi := l.foldl (fun m q => max m (Iv.ofSurd (at_ q)).hi) (Iv.ofSurd (at_ b)).hi
      let x : Surd := .ofRat (((hi / step).floor + 1) * step)
      let crosses := fun (q : P2) =>
        let run := at_ q - at_ b
        run.sign > 0 && let k := (x - at_ b) / run; inside (b.1 + (q.1 - b.1) * k, b.2 + (q.2 - b.2) * k)
      if !(crosses a && crosses p) then continue
      let x := if up then x else -x
      let (u, w) : P2 × P2 := if pos then ((x, 0), (x, 1)) else ((1, x), (0, x))
      if c.axis.isSome && pos && x.sign ≤ 0 then continue
      if let some s := ← (if up then c.half u w else c.half w u) then return some s
  return none

/-- `c.lens s t a b` is the region between the chord `a b` and the edge as one part, where the edge's side `s` or `t`, or both, are
arcs. The point `a` is on `s` and `b` on `t`, and the edge lies to the left of the line from `a` to `b`. The part is what is on
the edge's side of the chord and within what bounds each side: the disc of an arc that bends outward from the region, and the
half-plane of a straight side. Where `a` is strictly within the bound of `t`, and `b` strictly within that of `s`, the chord cuts
the outline of this convex region at `a` and `b` alone, so it is bounded by the chord and the two sides from there to the edge. An arc
beside a straight side can also bend into the region, which is then outside its disc and on this side of it (`Corner.beyond`).
It is `none` elsewhere, and where a disc carried around the axis would meet itself. No side of it is the chord of an arc, whose
numbers are long. -/
def Corner.lens (c : Corner) (s t : Side) (a b : P2) : Res (Option Solid) := do
  let p := c.at_
  if c.oval.isSome || Solid.left a b p ≤ 0 then return none
  -- What bounds a side from the edge to `x`, with whether it is an arc. It is `none` where it does not hold `z` within.
  let bound := fun (s : Side) (x z : P2) (straight : Bool) => show Res (Option (List (Surf × Bool) × Bool)) from do
    let some o := s.centre | return (← if Solid.left p x z < 0 then c.half x p else c.half p x).map (([·], false))
    let r2 := dot2 (p.1 - o.1, p.2 - o.2) (p.1 - o.1, p.2 - o.2)
    let r ← rootOf "an arc's radius" r2
    if c.axis.isSome && !o.1.isZero && (o.1 - r).sign < 0 then return none
    let room := (r2 - dot2 (z.1 - o.1, z.2 - o.2) (z.1 - o.1, z.2 - o.2)).sign
    if Solid.left p x o * Solid.left p x z > 0 then
      if room ≤ 0 then return none
      return some ([(← c.disc o r, false)], true)
    if !straight || room ≥ 0 then return none
    let d ← c.disc o r
    return (← c.beyond x z p o r2).map fun s => ([(d, true), s], true)
  let (some chord, some (x, bent), some (y, bent')) :=
    (← c.half a b, ← bound s a b t.centre.isNone, ← bound t b a s.centre.isNone) | return none
  return if bent || bent' then some (prim (chord :: x ++ y) none) else none

/-- `c.piece g a b keep` is the region between the chord `a b` and the edge, except what is in `keep`: what a change of
the solid of `g` along the edge takes at a convex edge, or fills at a concave one. The point `a` is on the edge's first
face. The change stays along the edge, from one end to the other. Only what is on the sides `near` of it is wanted. The
face it makes is on the surface `keep`, or else on the chord's plane. There is no such region where the edge's faces
continue smoothly into each other and `a` and `b` are the edge itself. -/
def Corner.piece (c : Corner) (g : Solid × Brep) (a b : P2) (keep : Option Surf) (va vb : List (P2 × Side) := [])
    (near : List (Surf × Bool) := []) : Res (Option Solid) := do
  let p := c.at_
  if a == p && b == p then return none
  -- We order the points so that the edge lies to the left of the line from `a` to `b`.
  let ((a, s, va), (b, t, vb)) := if Solid.left a b p < 0 then ((b, c.second, vb), (a, c.first, va)) else ((a, c.first, va), (b, c.second, vb))
  -- Each side's pieces, from the edge out: where the shape rolled on past a face, it runs on along the next.
  let path := fun (s : Side) (v : List (P2 × Side)) (x : P2) =>
    let at_ := p :: v.map (·.1); (at_.zip (v.map (·.1) ++ [x])).zip (s :: v.map (·.2))
  let (ps, pt) := (path s va a, path t vb b)
  -- The cross-section is a fan of triangles from the edge, one beyond each piece that does not start there.
  let triangle := fun (x y : P2) => do
    if Solid.left x y p = 0 then return none
    let (x, y) := if Solid.left x y p < 0 then (y, x) else (x, y)
    return some (prim (← [(x, y), (y, p), (p, x)].filterMapM fun (u, w) => c.half u w) none)
  -- A chamfer's face lies on the chord's plane, a side of the first triangle.
  let chord ← triangle a b
  let rest ← ((ps ++ pt).filterMap fun ((x, y), _) => if x == p then none else some (x, y)).filterMapM
    fun (x, y) => triangle x y
  let flat := chord.toList ++ rest
  -- Where a face is curved, we add the region between it and its own chord.
  let bulge := fun (s : Side) (x y z : P2) => do
    let some o := s.centre | return none
    if Solid.left x y o * Solid.left x y z ≤ 0 then return none
    let w := (x.1 - o.1, x.2 - o.2)
    let some side ← c.half y x | return none
    return some (prim [side, (← c.disc o (← rootOf "an arc's radius" (dot2 w w)), false)] none)
  let lens ← if va.isEmpty && vb.isEmpty && (s.centre.isSome || t.centre.isSome) then c.lens s t a b else pure none
  let bulges := (← pt.mapM fun ((x, y), s) => bulge s y x a) ++ (← ps.mapM fun ((x, y), s) => bulge s x y b)
  -- The region between an arc and its chord lies within the triangle of the chord and the point where the tangents at
  -- its ends meet.
  let arcs : List (Side × P2 × P2 × P2) :=
    (pt.map fun ((x, y), s) => (s, y, x, a)) ++ ps.map fun ((x, y), s) => (s, x, y, b)
  let tips ← arcs.filterMapM fun (f, x, y, z) => do
    let some o := f.centre | return none
    if Solid.left x y o * Solid.left x y z ≤ 0 then return none
    let (u, v) := ((x.1 - o.1, x.2 - o.2), (y.1 - o.1, y.2 - o.2))
    let k := dot2 u u + dot2 u v
    if k.sign ≤ 0 then refuse .invalid "it would go half a turn or more across its edge; take a smaller size"
    let f := dot2 u u / k
    return some ((o.1 + (u.1 + v.1) * f, o.2 + (u.2 + v.2) * f) : P2)
  -- A side that rides a turn stays between the edge's faces.
  let c ← if (va ++ vb).all fun (q, s) => s.centre == some q then pure c else do
    let widened ← c.ends.mapM fun (x, y) => do
      let [some f, some f'] := [x.wide, y.wide] |
        refuse .unsupported s!"a round that rolls on past its edge's faces: {untold}" [.point x.at_, .point y.at_]
      return ({ x with faces := f }, { y with faces := f' })
    pure { c with ends := widened }
  let l := a :: b :: p :: (va ++ vb).map (·.1)
  -- A side that has not rolled on keeps the region on the solid's side of its face.
  let own := if va.isEmpty && vb.isEmpty then [c.uses.1, c.uses.2].filterMap fun u => (g.2.surfs[u.surf]?).map (·, u.out) else []
  let own := own ++ near.map fun (s, flip) => (s, !flip)
  let all ← c.between ⟨g.1, g.2, own, near⟩ l (l ++ tips) (match lens with | some s => [s] | none => flat ++ bulges.filterMap id) keep
  return some <| match keep with
    | none => all
    | some s => all \ prim [(s, false)] none

/-- `c.put solid piece` is `solid` without what a change along the edge takes, or with what it fills. -/
def Corner.put (c : Corner) (solid : Solid) : Option Solid → Solid
  | some piece => if c.convex then solid \ piece else solid ∪ piece
  | none => solid

/-- `c.tagsIn b named` is the tags that both faces of the edge of `c` carry, on the boundary `b` of a recipe whose
surfaces, with their tags, are `named` (`Solid.surfTags`). A face that an edit makes along the edge carries them, and, where
both faces have the name of a feature, the name that is `joined` from these. -/
def Corner.tagsIn (c : Corner) (b : Brep) (named : List (Surf × List String)) : List String :=
  let l := [b.tagsOn named c.uses.1.surf, b.tagsOn named c.uses.2.surf]
  sharedOf l ++ joined l

/-- `c.names b named t` is the name of the surface `t` that an edit makes along the edge of `c`, if there is one, with
the tags that `Corner.tagsIn` gives, as `Solid.carrying` takes it. -/
def Corner.names (c : Corner) (b : Brep) (named : List (Surf × List String)) (t : Res (Option Surf)) :
    List (Surf × List String) :=
  match t with
  | .ok (some t) => [(t, c.tagsIn b named)]
  | _ => []

/-- `c.spans solid p` gives the points at which to test an edge's new shape along a straight edge. The line through `p`
parallel to the edge, between the edge's two ends, is cut by the surfaces that `solid` is made of, and the points are the
middles of the pieces. Within one piece the solid neither starts nor stops on the line, so one point decides the whole
piece. For an edge that is not straight, or where a crossing cannot be found, the only point is `p` itself. -/
def Corner.spans (c : Corner) (solid : Solid) (p : P3) : List P3 :=
  match c.axis, c.oval, c.ends with
  | none, none, some (x, y) =>
    let w := y.at_ - x.at_
    let ww := w.dot w
    let (lo, hi) := (w.dot (x.at_ - p) / ww, w.dot (y.at_ - p) / ww)
    match (surfsOf solid).mapM (fun s => (Curve.line p w).meets s) with
    | .ok found =>
      let ts := (found.filterMap id).flatten.filterMap fun t => match t with
        | .t t => if lo.lt t && t.lt hi then some t else none
        | _ => none
      let ts := sorted Surd.le (ts.foldl (fun acc t => if acc.any (· == t) then acc else t :: acc) [])
      let cuts := lo :: ts ++ [hi]
      (cuts.zip (cuts.drop 1)).map fun (a, b) => p + w.smul ((a + b) * Surd.ofRat (1 / 2))
    | .error _ => [p]
  | _, _, _ => [p]

/-- `e.middles cuts` is where on the edge `e` a point lies within each piece into which the surfaces `cuts` divide it. A
surface that the edge lies on does not divide it. Where a surface cuts an open edge at a root of a polynomial of higher degree
(`Alg`), the root is taken as the short interval that it is known to lie in, as wide as such a place is told to on an edge
(`Curve.meetsNear`), and what overlaps counts as one place. -/
def _root_.LeanKernel.Edge.middles (e : Edge) (cuts : List Surf) : Res (List Curve.At) := do
  let pairs := fun {α : Type} (l : List α) => l.zip (l.drop 1)
  let untold : Res (List Curve.At) := refuse .undecided "which way an edge runs beside another is not told" [.point e.mark]
  if let some (.t x, .t y) := e.ends then
    if e.curve matches .traced _ then return ← untold
    let bits := 52
    let ts ← cuts.mapM fun s => match e.curve.meets s with
      | .ok l => return (l.getD []).filterMap fun | .t t => some (t, t) | _ => none
      | .error why => do
        let some l := (match e.curve with
          | .line p v => s.meetsLine p v
          | .bow c u w back => s.meetsBow c u w back
          | .cube c v w b => (s.onCube c v w b).roots
          | _ => none) | throwThe Refusal why
        return l.map fun r =>
          let i := r.within (bits + 1)
          (Surd.ofRat (i.lo - 1 / 2 ^ bits), Surd.ofRat (i.hi + 1 / 2 ^ bits))
    let (x, y) := if x.lt y then (x, y) else (y, x)
    let ts := ts.flatten.filter fun (a, b) => x.lt b && a.lt y
    -- From one place to the next, with those that overlap as one.
    let rec spans : List (Surd × Surd) → Surd → List (Surd × Surd)
      | [], from_ => if from_.lt y then [(from_, y)] else []
      | (a, b) :: l, from_ =>
        let rest := spans l (if from_.lt b then b else from_)
        if from_.lt a then (from_, a) :: rest else rest
    return (spans (sortBy (fun (a, _) (b, _) => a.lt b) ts) x).map fun (a, b) => .t ((a + b) * Surd.ofRat (1 / 2))
  let found := (← cuts.mapM fun s => do return (← e.curve.meets s).getD []).flatten
  match e.curve, e.ends with
  | .traced _, _ | .beside .., _ | .crossed .., none | .tubed .., none => untold
  | g, some (.on x y high _, .on x' y' _ _) =>
    let some (_, _, a) := g.branched? | untold
    let (from_, to) := if high then ((x, y), (x', y')) else ((x', y'), (x, y))
    let before := fun (t u : Turn) => turnLt (turnFrom from_ t) (turnFrom from_ u)
    let ts := found.filterMap fun
      | .on c s h _ =>
        if h == high && turnLt (1, 0) (turnFrom from_ (c, s)) && (from_ == to || before (c, s) to) then some (c, s) else none
      | _ => none
    (pairs (from_ :: sortBy before ts ++ [to])).mapM fun (t, u) => do
      let some (c, s) := (LeanKernel.between t u).filter fun (c, s) => (a.point c s high).isSome
        | refuse .undecided "which way an edge runs beside another is not told" [.point e.mark]
      return .on c s high none
  | _, ends =>
    let ts := found.filterMap fun | .turn c s => some ((c, s) : Turn) | _ => none
    let l ← match ends with
      | some (.turn x y, .turn x' y') =>
        let before := fun (t u : Turn) => turnLt (turnFrom (x, y) t) (turnFrom (x, y) u)
        let ts := ts.filter fun t => turnLt (1, 0) (turnFrom (x, y) t) && before t (x', y')
        pure (pairs ((x, y) :: sortBy before ts ++ [(x', y')]))
      | none => match sortBy turnLt ts with
        | [] => return [.turn 1 0]
        | t :: rest => pure (pairs (t :: rest ++ [t]))
      | _ => return ← untold
    l.mapM fun (t, u) => do
      let some (c, s) := LeanKernel.between t u | refuse .undecided "which way an edge runs beside another is not told" [.point e.mark]
      return .turn c s

/-- `c.places solid p` is the points of `Corner.spans`, and along a circle the middles of the pieces into which the
surfaces of `solid` cut the circle through `p` about the edge's axis. With each comes the direction there of the
cross-section's first axis. -/
def Corner.places (c : Corner) (solid : Solid) (p : P3) : List (P3 × P3) :=
  let (_, i, _) := c.frame
  match c.axis, c.oval with
  | some (o, k), none =>
    let m := o + k.smul (k.dot (p - o))
    let r := (p - m).dot i
    let turn := fun (t : Stop) =>
      let w := (t.at_ - o).smul c.at_.1.inv
      Curve.At.turn (w.dot i) (w.dot (k.cross i))
    let ends := c.ends.map fun (x, y) => (turn x, turn y)
    let e : Edge := ⟨.circle m k (i.smul r) ((k.cross i).smul r) (r * r), ends, [], none⟩
    match if r.sign > 0 then e.middles (surfsOf solid) else .ok [] with
    | .ok (q :: l) => (q :: l).map fun t => let x := e.curve.point t; (x, (x - m).smul r.inv)
    | _ => [(p, i)]
  | _, _ => (c.spans solid p).map (·, i)

/-- `c.fits before after a b` refuses where an edge's new shape, which meets its first face at `a` and its second at
`b`, reaches one of its two faces nowhere along the edge. That is the case if, at every point of the line or circle along which
the shape should meet that face (`Corner.places`), there was no solid, or the change at another edge leaves no solid from
there on, toward the other of the two cross-section points or, at a concave edge, toward the edge, now filled, along the
face where that is hollow. It is also the case where the face ended before the shape reached it, so that the shape only
meets the surface the face lies on: there a step along the face's cross-section toward the edge, and then into the
solid, leaves it, or then out of it, stays in. Where the line crosses a hole, the shape runs across the hole's mouth and
is bounded by the face on either side of it. A side that `ranOn` holds for keeps to the surface past its face's end on
purpose (`Corner.rolled`), and is not checked. -/
def Corner.fits (c : Corner) (before after : Solid) (a b : P2) (sa : P2 × Side := (c.at_, c.first))
    (sb : P2 × Side := (c.at_, c.second)) (ranOn : Bool × Bool := (false, false)) : Res Unit := do
  let (o, i, n) := c.frame
  let at_ := fun (q : P2) => o + i.smul q.1 + n.smul q.2
  let in3 := fun (w : P3) (q : P2) => w.smul q.1 + n.smul q.2
  let none_ := vec 0 0 0
  for (x, (from_, s), y, ran) in [(a, sa, b, ranOn.1), (b, sb, a, ranOn.2)] do
    let (p, q) := (at_ x, if c.convex then y else c.at_)
    -- The face's outward normal at `x`, which on a curved face points the way it does at the edge, and the step along
    -- the cross-section toward the edge: `x + ε t + ε² bend` stays on it, as on an arc about `m`, with `|t| = |x - m|`.
    let (out, t, bend) : P2 × P2 × P2 := match s.centre with
      | none => (s.out, s.into, (0, 0))
      | some m =>
        let w := (x.1 - m.1, x.2 - m.2)
        let out := if (dot2 s.out (from_.1 - m.1, from_.2 - m.2)).sign < 0 then (-w.1, -w.2) else w
        let t := if (dot2 (-w.2, w.1) (from_.1 - x.1, from_.2 - x.2)).sign < 0 then (w.2, -w.1) else (-w.2, w.1)
        (out, t, (-w.1 * Surd.ofRat (1 / 2), -w.2 * Surd.ofRat (1 / 2)))
    let t := if x == from_ then (0, 0) else if s.centre.isNone then (-t.1, -t.2) else t
    -- Past the axis that the edge goes round, the shape would meet the face on the edge's other side.
    if !ran && c.axis.isSome && x.1.sign < 0 then
      refuse .invalid s!"it does not fit a face beside its edge, at {p}; take a smaller size" [.point p]
    let onFace := fun (p' w : P3) (k : Surd) => Surf.along p' (in3 w t) (in3 w (bend.1 + out.1 * k, bend.2 + out.2 * k))
    -- What fills a corner beside a face that is hollow lies between the face and the shape, which both leave `x` in the
    -- face's direction, so there the step keeps to the face, a little off it.
    let hollow := !c.convex && (match s.centre with
      | some m => decide ((dot2 out (m.1 - x.1, m.2 - x.2)).sign > 0)
      | none => false)
    let on := fun (p' w : P3) =>
      if hollow then onFace p' w (Surd.ofRat Tol.offFace) else Surf.along p' (in3 w (q.1 - x.1, q.2 - x.2)) none_
    if !ran && (c.places before p).all fun (p', w) =>
        before.without (Surf.along p' none_ none_) || after.without (on p' w) ||
          before.without (onFace p' w (-1)) || without.within before (onFace p' w 1) then
      refuse .invalid s!"it does not fit a face beside its edge, at {p}; take a smaller size" [.point p]

/-- A `Bed` is the part of a face that a change along an edge covers: from `start` in the cross-section `side` of the face
`use` up to `to`, or, where the change grows along the edge, up to `to` at the edge's first end and to `last` at the
other. -/
structure Bed where
  use : Use
  side : Side
  start : P2
  to : P2
  last : P2
  /-- Whether the change keeps to the surface of the face past where the face ends, along an edge that runs beside the
  one changed. -/
  ranOn : Bool := false
  /-- Whether the face ends at `to`, along an edge that runs beside the one changed. -/
  ended : Bool := false

/-- `Bed.along u s p l x ran` is the beds on the side of an edge that starts at `p` on the face `u`, with the cross-section
`s`, goes on over the faces `l`, and ends at `x`. -/
def Bed.along (u : Use) (s : Side) (p : P2) (l : List (P2 × Use × Side)) (x : P2) (ran : Bool) : List Bed :=
  match l with
  | [] => [⟨u, s, p, x, x, ran, false⟩]
  | (q, u', s') :: rest => ⟨u, s, p, q, q, false, true⟩ :: Bed.along u' s' q rest x ran

/-- `c.beds b ball l` refuses where a face that the change lies on, one of `l`, does not run on beside the edge as the
change does. At a concave edge, or beside an end where the solid goes on aslant, that is where another edge of the face
than those that end it at the edge's ends comes nearer than the change reaches: what is filled would stand out of the
solid there, or cover the mouth of a hole, or what is taken would go into another part of it. At another convex edge it is where the solid goes on
above the face nearer than that, as a ledge or a boss does: it would be left hanging, or a round's ball would run into
it. A hole in the face does no harm at a convex edge, but what stands on the face does, at a concave edge only in the way
of a round's `ball`. Where another edge has been worked first, the face ends at what was `made` there: an edge of that is no hole, and
does not end the face at the edge's ends either, though it may start at one of them. -/
def Corner.beds (c : Corner) (b : Brep) (ball : Bool) (l : List Bed) (made : Surf → Bool := fun _ => false) : Res Unit := do
  -- Beside an elliptic edge the boundary of what is made has to tell.
  if c.oval.isSome then return
  let (o, i, n) := c.frame
  let d := i.cross n
  let up3 := fun (q : P2) => i.smul q.1 + n.smul q.2
  let stops := (c.ends.map fun (x, y) => [x, y]).getD []
  -- A change that has rolled on ends where `Corner.piece` has it end.
  let stops := if l.length > 2 then stops.map fun t => { t with faces := t.wide.getD t.faces } else stops
  let strict := !c.convex || stops.any (·.goesOn)
  let hull := c.at_ :: l.flatMap fun x => [x.start, x.to, x.last]
  let ending := stops.flatMap fun t => t.faces.flatten.map (·.1) ++ t.beside.map (·.1)
  let isEnding := fun (e : Edge) => e.uses.any fun u => (b.surfs[u.surf]?).any ending.contains
  let isMade := fun (e : Edge) => e.uses.any fun u => (b.surfs[u.surf]?).any made
  let through ← b.edges.filterM fun e => do
    if isMade e then return false
    return isEnding e || (← stops.anyM fun t => do return !(← waysFrom b e t.at_).isEmpty)
  let isThrough := fun (e : Edge) => through.any fun h => h.curve == e.curve && h.ends == e.ends
  let run := (c.ends.map fun (x, y) => y.at_ - x.at_).getD d
  -- How far along the edge, or round its axis, the change reaches, and whether a place is before that.
  let (limits, inside) : List Surf × (P3 → Bool) := match c.axis, c.ends with
    | none, some (x, y) =>
      let out := fun (t : Stop) => if c.capped t then t.at_ else (t.reach i n hull).toOption.getD t.at_
      let sides := [(x.on, out x), (y.on, out y)].map fun (m, p) => Surf.plane m (m.dot p)
      -- Past an end whose flat faces limit the change there is only what they keep of it.
      let kept := ([x, y].filter fun t => !c.capped t && !t.faces.isEmpty).map (·.faces)
      let kept := kept.filter (·.flatten.all (·.1 matches .plane ..))
      (sides ++ kept.flatten.flatten.map (·.1), fun p => (sides.all fun s => (s.side p).sign < 0) &&
        kept.all (·.any (·.all fun (s, flip) => if flip then s.side p ≥ 0 else s.side p ≤ 0)))
    | some (q, k), some (x, y) =>
      let u := x.at_ - q
      let turn := fun (p : P3) => ((p - q).dot u, (p - q).dot (k.cross u))
      let to := turn y.at_
      let sides := [x, y].map fun t => let m := k.cross (t.at_ - q); Surf.plane m (m.dot q)
      -- Past an end whose faces limit the change there is only what they keep of it.
      let past := fun (p : P3) =>
        let far := fun (t : Stop) => (p - t.at_).dot (p - t.at_)
        let t := if (far x).lt (far y) then x else y
        t.faces.any (·.all fun (s, flip) => if flip then s.side p ≥ 0 else s.side p ≤ 0)
      (sides ++ if strict then ending.filter (· matches .plane ..) else [],
        fun p => turnLt (1, 0) (turn p) && turnLt (turn p) to || strict && past p)
    | _, _ => ([], fun _ => true)
  -- Whether a place beside a convex edge is near an end where the solid goes on, up to where the faces there keep all.
  let near := fun (p : P3) => !c.convex || stops.any fun t => t.goesOn &&
    (c.axis.isSome || (t.clear i n hull run).all fun q => (t.on.dot (p - q)).sign > 0)
  -- Past a place near a curved face at an end, that face is not to come round to the edge again.
  let again := fun (p : P3) => c.axis.isNone && !stops.isEmpty && stops.all fun t =>
    (t.clear i n hull run).any fun q => (t.on.dot (p - q)).sign < 0
  let curved := ending.any fun s => !(s matches .plane ..)
  let narrow := fun (p : P3) => (refuse .invalid s!"it does not fit a face beside its edge, at {p}; take a smaller size" [.point p] : Res Unit)
  for x in l do
    if x.side.centre == some x.start || (x.start == x.to && x.start == x.last) then continue
    -- The surfaces that bound the bed beside the edge, whether a place is between them, and which way leads across.
    let (cuts, across, away) : List Surf × (P3 → Res Bool) × (P3 → P3) ← match c.axis, x.side.centre with
      | none, none =>
        let into := up3 x.side.into
        let from_ := o + up3 x.start
        let (p, q) := match c.ends with
          | some (t, t') => (t.at_ + up3 x.to, t'.at_ + up3 x.last)
          | none => (o + up3 x.to, o + up3 x.to + d)
        let m := (q - p).cross (up3 x.side.out)
        let m := if (m.dot into).sign < 0 then -m else m
        pure ([Surf.plane into (into.dot from_), Surf.plane m (m.dot p)],
          fun y => pure ((into.dot (y - from_)).sign > 0 && (m.dot (y - p)).sign < 0), fun _ => into)
      | none, some m =>
        let radial := fun (q : P2) => let w := up3 (-(q.2 - m.2), q.1 - m.1); Surf.plane w (w.dot (o + up3 m))
        let l := Solid.left m x.start x.to
        let across := fun (y : P3) => let q := ((y - o).dot i, (y - o).dot n); Solid.left m x.start q == l && Solid.left m q x.to == l
        pure ([radial x.start, radial x.to], fun y => pure (l ≠ 0 && across y),
          fun y => let q := ((y - o).dot i - m.1, (y - o).dot n - m.2); (up3 (-q.2, q.1)).smul (Surd.ofRat l))
      | some (q, k), centre => do
        let kk := (k.dot k).inv
        let far2 := fun (y : P3) => (y - q).dot (y - q) - (k.dot (y - q)) * (k.dot (y - q)) * kk
        let round := fun (z : P2) => if z.1.sign > 0 then [Surf.cyl q k (z.1 * z.1)] else []
        let level := fun (z : P2) => Surf.plane n (n.dot q + z.2)
        let out := fun (y : P3) => (y - q) - k.smul (k.dot (y - q) * kk)
        let cuts := round x.start ++ round x.to ++ [level x.start, level x.to]
        match centre with
        | none =>
          let (r, r') := (x.start.1, if x.to.1.sign < 0 then 0 else x.to.1)
          if r == r' then
            let up := decide ((x.to.2 - x.start.2).sign > 0)
            pure (cuts, fun y => let h := n.dot (y - q)
              pure ((h - x.start.2).sign * (h - x.to.2).sign < 0), fun _ => if up then n else -n)
          else pure (cuts, fun y => pure ((far2 y - r * r).sign * (far2 y - r' * r').sign < 0),
            fun y => if r.lt r' then out y else -(out y))
        | some m =>
          let l := Solid.left m x.start x.to
          pure (cuts, fun y => do
            let z : P2 := (← rootOf "how far a place is from an axis" (far2 y), n.dot (y - q))
            return l ≠ 0 && Solid.left m x.start z == l && Solid.left m z x.to == l, fun y => out y)
    -- Whether a curve of a kind that is not divided into pieces is shown to lie on the far side of one of the bed's bounds,
    -- or past one of a straight edge's ends.
    let far := fun (e : Edge) =>
      let box : Option Box := match e.curve with
        -- We take it that a traced curve strays from its knots by less than they lie apart.
        | .traced g => some <| g.box.grow <| (g.knots.zip (g.knots.drop 1)).foldl (init := 0) fun (m : Rat) ((p, _), (q, _)) =>
            let b := (Box.point p).join (Box.point q)
            max m (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2)))
        | .tubed .. | .beside .. | .crossed .. => e.curve.box?
        | _ => none
      box.any fun (box : Box) => (c.axis.isNone && (limits.take 2).any (·.sideIv box.ivs == some false)) || cuts.any fun s =>
        let here := [x.start, x.to].map fun q => (s.side (o + up3 q)).sign
        (here.find? (· != 0)).any fun k => s.sideIv box.ivs == some (decide (k > 0))
    let beside_ := fun (e : Edge) => match e.curve, c.axis with
      | .line _ v, none => v.parallel d
      | .circle q a .., some (o, k) => a.parallel k && k.parallel (q - o)
      | _, _ => false
    for e in b.edges.filter fun e => e.uses.any fun u => u.surf = x.use.surf && u.out == x.use.out do
      let own := e.uses.any (·.surf = c.uses.1.surf) && e.uses.any (·.surf = c.uses.2.surf) && (e.curve.at? (o + up3 c.at_)).isSome
      if own then continue
      let stopsShort := !isThrough e && (match e.ends with
        | some (u, v) => [u, v].any fun t => let p := e.curve.point t; inside p && !ending.any fun s => s.side p == 0
        | none => false)
      if beside_ e && x.ranOn then
        if stopsShort then narrow e.mark
        continue
      if x.ended && beside_ e && stopsShort then
        let y := e.mark
        let z : P2 := ((y - o).dot i, (y - o).dot n)
        if c.axis.isSome || z == x.to then narrow y
      let thru := isThrough e
      if thru && (!curved || e.curve matches .line ..) then continue
      if far e then continue
      for at_ in ← e.middles (cuts ++ limits) do
        let y := e.curve.point at_
        if !inside y || !(← across y) then continue
        if thru then
          if again y then refuse .undecided unended [.point y]
          continue
        let way := e.curve.way at_
        let ways ← e.uses.mapM fun u => do return (u, (← Solid.beside b e y way u).2)
        let some (_, _, w) := ways.find? (·.1.surf = x.use.surf) | continue
        let some (_, m, _) := ways.find? (·.1.surf ≠ x.use.surf) | continue
        -- Whether the solid goes on above the face past `e`. Where the two faces there are tangent, a step from a flat
        -- one past its end tells it, and beside a curved one we take it that it does.
        let lean := (m.dot w).sign
        let stands := if lean ≠ 0 then decide (lean > 0) else
          match b.surfs[x.use.surf]?, ways.find? (·.1.surf ≠ x.use.surf) with
          | some (.plane ..), some (v, _) =>
            (b.surfs[v.surf]?).any fun s => (s.sideJet (Surf.along y (-w) (vec 0 0 0)) < 0) == v.out
          | _, _ => true
        -- A convex edge's round is cut off where a face ends and only air is beyond, as the solid is.
        if !near y && (!stands || (e.curve matches .line ..) && (w.dot (away y)).sign ≥ 0) then
          continue
        if !isMade e && (← isHole e x.use) then
          if !stands && !c.convex then
            refuse .invalid (s!"it would cover part of the mouth of a hole beside its edge, at {y}; take a smaller size, " ++
              "or make the hole after it") [.point y]
          if !stands || (!c.convex && !ball) then continue
        narrow y
where
  /-- Whether the edge `e` of the face `u` bounds a hole in it, and not one that the changed edge bounds. -/
  isHole (e : Edge) (u : Use) : Res Bool := do
    let faces ← b.faces
    let some f := faces.find? fun f => some f.surf == b.surfs[u.surf]? && f.out == u.out | return false
    let some l := f.loops.find? (·.any fun x => x.edge.curve == e.curve && x.edge.ends == e.ends) | return false
    let changed := l.any fun x => x.edge.uses.any (·.surf = c.uses.1.surf) && x.edge.uses.any (·.surf = c.uses.2.surf) &&
      (x.edge.curve.at? (c.frame.1 + c.frame.2.1.smul c.at_.1 + c.frame.2.2.smul c.at_.2)).isSome
    if changed then return false
    match f.surf with
    | .plane m _ =>
      let out := if u.out then m else -m
      let area := Val.sum ((← l.mapM Coedge.moment).map fun (v : V3 Val) => v.dot (V3.of out))
      return (← signOf "which way a loop on a flat face runs" area) < 0
    | .cyl q a _ | .cone q a _ =>
      if c.ends.isSome then return false
      -- The angle that a crossing turns by is not known, but one that is closed in itself is the whole loop.
      if e.curve matches .crossed .. && l.all (·.edge.curve == e.curve) then return !(← winds e q a)
      return !(← Face.round a l)
    | _ => return false
  /-- Whether the closed crossing that the edge `e` is, on a face about the axis through `q` along `a`, goes round that
  axis: it then crosses a half-plane that the axis bounds an odd number of times. -/
  winds (e : Edge) (q a : P3) : Res Bool := do
    -- The curve has two branches, and the edge lies on one of them.
    let on := fun (t : Curve.At) => match t, e.ends with
      | .on _ _ high _, some (.on _ _ high' _, _) => high == high'
      | _, _ => true
    let u := if a.x.isZero && a.y.isZero then vec 1 0 0 else a.cross (vec 0 0 1)
    let v := a.cross u
    let told ← [(1, 0), (3, 4), (-5, 12)].findSomeM? fun ((x, y) : Rat × Rat) => do
      let w := u.smul (.ofRat x) + v.smul (.ofRat y)
      let m := a.cross w
      match e.curve.meets (Surf.plane m (m.dot q)) with
      | .ok (some l) =>
        let l := l.filter on
        if l.any fun t => ((e.curve.way t).dot m).isZero then return none
        return some ((l.map e.curve.point).eraseDups.countP (fun p => ((p - q).dot w).sign > 0) % 2 == 1)
      | _ => return none
    let some odd := told | refuse .undecided "whether an edge goes round a face's axis is not told"
    return odd

/-- `oneFrom b b'` refuses where a solid with the boundary `b'`, which is one with the boundary `b` less what was taken along its
edges and at their ends, has more parts than that solid: a boss, say, whose foot was taken away under it, or a leg of an angle iron.
A cavity that the change opens leaves one shell fewer, which would hide such a part. So where there are several shells, no two
may come from one shell of `b`. A shell comes from those of `b` that it has a vertex or a closed edge of. Its other faces have to
be on surfaces of these, looking the same way, or, where the change bared what stood against the edge's end, the other way. A
shell with no such vertex or edge has to have all its faces, but for the change's own, on surfaces of one that no other
comes from. It refuses too where the change has a curved face that just reaches another edge, since the solid may hang together
only along that. -/
def oneFrom (b b' : Brep) : Res Unit := do
  let parts ← shellsOf b'
  let apart := refuse .invalid "it cuts off a part of the solid, which would be left loose; take a smaller size"
  -- A face with no edges that was not there before is a part of its own.
  let round := b'.whole.countP fun (k, _) => !((b'.surfs[k]?).any fun s => b.whole.any fun (j, _) =>
    (b.surfs[j]?).any fun t => (t.same s).isSome)
  if parts.length + round > 1 && round > 0 then apart
  if parts.length ≤ 1 then
    -- On a curved face, loops that only touch along another edge can be taken for one.
    let bent := fun (e : Edge) => (e.uses.map (·.surf)).filter fun k => !((b'.surfs[k]?).any (· matches .plane ..))
    let touching := b'.edges.zipIdx.find? fun (e, k) => (b'.edges.drop (k + 1)).any fun f =>
      (bent e).any (bent f).contains && f.mark == e.mark
    if let some (e, _) := touching then
      refuse .undecided ("whether a change along an edge that just reaches another edge cuts off a part of the solid " ++
        "is not told") [.point e.mark]
    return
  let edges := fun (b : Brep) (l : List Nat) => l.filterMap (b.edges[·]?)
  let walls := fun (b : Brep) (l : List Nat) => ((edges b l).flatMap fun e =>
    e.uses.filterMap fun u => (b.surfs[u.surf]?).map fun s => (s, u.out)).eraseDups
  let one := fun (x y : Surf × Bool) => (x.1.same y.1).any fun turned => (x.2 != turned) == y.2
  let marks := fun (b : Brep) (l : List Nat) => show List P3 × List Curve from ((edges b l).flatMap (·.corners),
    (edges b l).filterMap fun e => if e.ends.isNone then some e.curve else none)
  let old := (← shellsOf b).map fun l => (walls b l, (marks b l).1, (marks b l).2)
  let new := parts.map fun l =>
    let (at_, rings) := marks b' l
    let from_ := (List.range old.length).filter fun k => (old[k]?).any
      fun ((_, p, c) : List (Surf × Bool) × List P3 × List Curve) => c.any rings.contains ||
      -- A vertex where two shells touch tells neither.
      p.any fun x => at_.contains x && !(old.eraseIdx k).any (·.2.1.contains x)
    ((walls b' l).filter fun x => old.any (·.1.any (one x)), from_)
  let told := new.flatMap (·.2)
  if told.eraseDups.length < told.length then apart
  let kept := new.all fun (l, from_) => from_.isEmpty || l.all fun x =>
    from_.any fun k => (old[k]?).any (·.1.any fun y => one x y || one (x.1, !x.2) y)
  let rec go : List (List (Surf × Bool)) → List (List (Surf × Bool)) → Bool
    | [], _ => true
    | l :: rest, old => (List.range old.length).any fun k =>
      (old[k]?).any (fun m => !l.isEmpty && l.all fun x => m.any (one x)) && go rest (old.eraseIdx k)
  let left := (List.range old.length).filterMap fun k => if told.contains k then none else (old[k]?).map (·.1)
  if !(kept && go ((new.filter (·.2.isEmpty)).map (·.1)) left) then apart

/-- `inOne b made convex` refuses where `made`, a solid with the boundary `b` less what was taken along its edges and at
their ends, has more parts than that solid, as its boundary tells (`oneFrom`). It is asked where `convex` says that a convex edge
was changed. Where the boundary of `made` cannot be had, that is refused here, since a cut of `made` could have one. -/
def inOne (b : Brep) (made : Solid) (convex : Bool) : Res Unit := do
  if convex then oneFrom b (← Brep.make made)

/-- A `Paring` is what bounds a change along a straight convex edge that comes off without parting the solid: the corners of a
prism that holds it, that side of the prism which faces away from the edge, as a plane with its normal away from the edge, and
the two ends of the edge. -/
structure Paring where
  hull : List P3
  chord : Surf
  ends : P3 × P3

/-- Whether two parings do not get in each other's way: their edges share an end, or the far side of one has all of the other
beyond it. Several that overlap could take a thin part away between them, though none does by itself. -/
def Paring.clearOf (a b : Paring) : Bool :=
  let beyond := fun (a b : Paring) => b.hull.all fun p => a.chord.side p ≥ 0
  let (p, q) := a.ends
  p == b.ends.1 || p == b.ends.2 || q == b.ends.1 || q == b.ends.2 || beyond a b || beyond b a ||
    match joinBoxes (a.hull.map Box.point), joinBoxes (b.hull.map Box.point) with
    | some x, some y => (x.meet y).isNone
    | _, _ => false

/-- `c.paring b tab rule x y` is what is taken along the convex edge `c`, between its corner and the points `x` and `y` of its two
faces in the cross-section, where it is shown that the solid hangs together afterwards as it did before, and `none` elsewhere. It looks
only at that part of the solid with the boundary `b`, which `rule` gives over the surfaces of `tab`. The edge is straight,
between planar faces, and at each end one face at most cuts it off, clear of the middle of the edge. Then every line along the
edge through the cross-section runs in the solid over one stretch, where no other surface bounds the solid there (`Brep.cells`).
So what is left borders on what is taken along one piece, the new face with the end faces that the solid goes on behind, and no
part of it is held by that alone. -/
def Corner.paring (c : Corner) (b : Brep) (tab : Table) (rule : Rule) (x y : P2) : Option Paring :=
  let (o, i, n) := c.frame
  let hull := [c.at_, x, y]
  let (cut, use) := (fun (t : Stop) => t.faces.flatten.map (·.1), fun (u : Use) => (b.surfs[u.surf]?).toList)
  let ended := fun (t : Stop) (v : P3) => t.beside.isEmpty && (cut t).length ≤ 1 && (t.square || (t.clear i n hull v).isSome)
  match c.ends with
  | some (s, t) =>
      if !(c.convex && c.axis.isNone && c.oval.isNone && c.first.centre.isNone && c.second.centre.isNone &&
        ended s (s.at_ - t.at_) && ended t (s.at_ - t.at_)) then none else
      -- An end face square to the edge stops what is taken at the edge's end.
      let last := fun (t : Stop) => if t.square then some t.at_ else t.nearest i n hull
      match last s, last t with
      | some p, some q =>
        let along := fun (p : P3) (q : P2) => p + i.smul (q.1 - c.at_.1) + n.smul (q.2 - c.at_.2)
        let own := cut s ++ cut t ++ use c.uses.1 ++ use c.uses.2
        -- A surface with no face at all bounds nothing, though it may come near, as the chord of an arc does.
        let faced := fun (k : Nat) => b.edges.any (·.uses.any (·.surf = k)) || b.whole.any (·.1 = k)
        let others := (b.surfs.zipIdx.filter fun (e, k) => faced k && !own.any fun t => (t.same e).isSome).map (·.1)
        let others := tab.zipIdx.foldl (fun n ((e, _), k) => if others.any fun t => (t.same e).isSome then n ||| 1 <<< k else n) 0
        -- The third side of the cross-section, with its normal away from the edge.
        let (u, v) := (x.2 - y.2, y.1 - x.1)
        let away := if (dot2 (u, v) (c.at_.1 - x.1, c.at_.2 - x.2)).sign > 0 then (-u, -v) else (u, v)
        let m := i.smul away.1 + n.smul away.2
        let chord := Surf.plane m (m.dot (o + i.smul x.1 + n.smul x.2))
        let outside := fun (z : Box) => ((use c.uses.1).zip [c.uses.1] ++ (use c.uses.2).zip [c.uses.2]).any fun (s, u) =>
          s.sideIv z.ivs == some (!u.out)
        -- What is taken stops at the faces that end the edge.
        let past := fun (z : Box) => (s.faces.flatten ++ t.faces.flatten).any fun (e, flip) => e.sideIv z.ivs == some flip
        let hull := hull.map (along p) ++ hull.map (along q)
        (joinBoxes (hull.map Box.point)).bind fun box =>
          (Brep.cells (tab.map (·.1)) rule (2 ^ 20) (box.grow (box.width / 64)) 1 6).bind fun l =>
            if l.all fun z => chord.sideIv z.box.ivs == some false || outside z.box || past z.box || z.surfs &&& others == 0 then
              some ⟨hull, chord, (s.at_, t.at_)⟩
            else none
      | _, _ => none
  | none => none

/-- `besides b l` is the faces of the boundary `b` beside the edges of the corners `l`, each as it faces out of the solid. -/
def besides (b : Brep) (l : List Corner) : List Surf :=
  l.flatMap fun c => [c.uses.1, c.uses.2].filterMap fun u => (b.surfs[u.surf]?).map (·.facingOut u.out)

/-- `s.bevelledEdges brep bevels first` chamfers, for each `(b, pick)` in `bevels`, the edges of `brep`, the boundary of
`s`, that `pick` selects by `b`. The predicate `first` holds for the face each chamfer is measured from first. It is
refused where `first` holds for no face beside those edges but would for one turned round (`turnedRight`).
Each chamfer's face carries the tags that both faces of its edge carry (`Corner.tagsIn`). What it makes is no more
exact than the boundary of `s` it reads, nor than any bevel that chamfers an edge (`Bevel.mark`, `Solid.withMark`). -/
def bevelledEdges (s : Solid) (brep : Brep) (bevels : List (Bevel × (Edge → Bool))) (first : Surf → Bool) : Res Solid := do
  let found ← bevels.mapM fun (b, pick) => do
    return (b.mark, ← (← cornersOn brep pick first).mapM fun c => do return (c, ← b.ends c.at_ c.first c.second))
  let l := found.flatMap (·.2)
  turnedRight (besides brep (l.map (·.1))) first
  let named := s.surfTags
  let made ← l.foldlM (init := s) fun t (c, x, y) => do
    return c.put t (← c.piece (s, brep) x y none)
  for (c, x, y) in l do
    c.fits s made x y
    let l := [⟨c.uses.1, c.first, c.at_, x, x, false, false⟩, ⟨c.uses.2, c.second, c.at_, y, y, false, false⟩]
    c.beds brep false l
  inOne brep made (l.any (·.1.convex))
  let new := fun () => l.flatMap fun (c, x, y) => c.names brep named (do return (← c.half x y).map (·.1))
  -- A bevel that chamfers no edge leaves no mark.
  return (made.carrying brep.shown s new).withMark (found.foldl (fun m (k, l) => if l.isEmpty then m else m.min k) brep.exactness)

/-- `s.bevelledEach bevels first` chamfers, for each `(b, pick)` in `bevels`, the edges whose marks `pick` selects by `b`,
all found on the one boundary of `s` (`bevelledEdges`). -/
def bevelledEach (s : Solid) (bevels : List (Bevel × (P3 → Bool))) (first : Surf → Bool) : Res Solid :=
    Res.asked "bevelledEach" (" and ".intercalate ((bevels.map (·.1.told "a chamfer")).eraseDups)) do
  s.bevelledEdges (← Brep.make s) (bevels.map fun (b, pick) => (b, (pick ·.mark))) first

/-- `s.bevelled pick first b` chamfers the edges that `pick` selects. The predicate `first` holds for the face each
chamfer is measured from first. Each chamfer ends level with its own edge's end, which leaves a small post in a hollow
corner where two of the edges meet, as round the rim of a pocket. To mitre them there, chamfer them one after the other,
each by a call of its own. -/
def bevelled (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : Bevel) : Res Solid :=
  (s.bevelledEach [(b, pick)] first).calledAs "bevelled" "bevelledEach"

/-- `s.bevelledTo pick first b` chamfers the straight edges between planar faces that `pick` selects. Each is cut
back straight between the points of a chamfer at one end and those of a chamfer at the other. The function `b` gives
each end's chamfer from the position of that end. The part cut away or added carries the tags that both faces of its
edge carry. What it makes is no more exact than the boundary of `s` it reads, nor than the bevels at the ends of
the edges it chamfers (`Bevel.mark`, `Solid.withMark`). -/
def bevelledTo (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : P3 → Bevel) : Res Solid :=
    Res.asked "bevelledTo" "a chamfer that grows along its edge" do
  let brep ← Brep.make s
  let named := s.surfTags
  let l ← corners' brep pick first
  turnedRight (besides brep l) first
  let l ← l.mapM fun c => do
    let (some (x, y), none, none, none) := (c.ends, c.axis, c.first.centre, c.second.centre) |
      refuse .unsupported "one that grows is done only along a straight edge between flat faces"
    if !(x.square && y.square) then refuse .unsupported "one that grows along an edge that does not end square to it is not done"
    let at_ := fun (p : P3) => do return (p, ← (b p).ends c.at_ c.first c.second)
    return (c, ← at_ x.at_, ← at_ y.at_)
  let half := Surd.ofRat (1 / 2)
  let cut ← l.mapM fun (c, (p, a, b), (q, a', b')) => do
    let (_, i, n) := c.frame
    let on := fun (p : P3) (x : P2) => p + i.smul x.1 + n.smul x.2
    let (k, l, k', l') := (on p a, on p b, on q a', on q b')
    let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
    -- The cut is planar where the four points are coplanar.
    let (mid, along, over, bend) := ((k + l + k' + l').smul (half * half), (k' + l' - k - l).smul (half * half), (l + l' - k - k').smul (half * half),
      (l' - k' - l + k).smul (half * half))
    let cut := if (along.dot (over.cross bend)).isZero then
        let m := (l - k + (l' - k')).cross (k' - k + (l' - l)); Surf.plane m (m.dot (if k == l then k' else k))
      else .saddle mid along over bend
    let within := cut.side ((p + q).smul half)
    if within = 0 then refuse .invalid s!"it takes nothing away between {p} and {q}; give it a size above 0" [.point p, .point q]
    let out := fun (f : Side) => (i.smul f.out.1 + n.smul f.out.2).smul (if c.convex then 1 else -1)
    let part := (prim [side (out c.first) p, side (out c.second) p, side (p - q) p, side (q - p) q, (cut, within > 0)]
      (joinBoxes ([p, q, k, l, k', l'].map Box.point)))
    return (c, cut, part)
  let made := cut.foldl (init := s) fun s (c, _, part) => if c.convex then s \ part else s ∪ part
  for (c, (_, a, b), (_, a', b')) in l do
    let l := [⟨c.uses.1, c.first, c.at_, a, a', false, false⟩, ⟨c.uses.2, c.second, c.at_, b, b', false, false⟩]
    c.beds brep false l
    if let some (x, y) := c.ends then
      c.nothingPast (s, brep) x a b none
      c.nothingPast (s, brep) y a' b' none
    let mid := fun (x y : P2) => (((x.1 + y.1) * half, (x.2 + y.2) * half) : P2)
    c.fits s made (mid a a') (mid b b')
  for (c, _, part) in cut do c.ownOnly s part part
  inOne brep made (l.any (·.1.convex))
  let new := fun () => cut.flatMap fun (c, t, _) => c.names brep named (.ok (some t))
  return (made.carrying brep.shown s new).withMark (l.foldl (fun m (_, (p, _), (q, _)) => (m.min (b p).mark).min (b q).mark) brep.exactness)

/-- `s.blended pick first b w2` shapes each edge that `pick` selects to a conic tangent to its faces where a
chamfer's two ends would be. The number `w2` is the square of the weight of the conic's middle control point. A `w2`
of one half gives a quarter ellipse at a right-angled edge, and 1 gives a parabola. Each new face carries the tags that
both faces of its edge carry. What it makes is no more exact than the boundary of `s` it reads, nor, where it chamfers
an edge, than `b` (`Bevel.mark`, `Solid.withMark`). -/
def blended (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : Bevel) (w2 : Surd) : Res Solid :=
    Res.asked "blended" (b.told "a blend") do
  if w2.sign ≤ 0 then refuse .invalid s!"the square of its weight, {w2}, is not above 0" [.number w2]
  let brep ← Brep.make s
  let named := s.surfTags
  let l ← corners' brep pick first
  turnedRight (besides brep l) first
  let l ← l.mapM fun c => do return (c, ← b.ends c.at_ c.first c.second)
  let made ← l.foldlM (init := s) fun t (c, x, y) => do
    return c.put t (← c.piece (s, brep) x y (some (← c.conic x y w2)))
  for (c, x, y) in l do
    c.fits s made x y
    let l := [⟨c.uses.1, c.first, c.at_, x, x, false, false⟩, ⟨c.uses.2, c.second, c.at_, y, y, false, false⟩]
    c.beds brep true l
  inOne brep made (l.any (·.1.convex))
  let new := fun () => l.flatMap fun (c, x, y) => c.names brep named (some <$> c.conic x y w2)
  return (made.carrying brep.shown s new).withMark (if l.isEmpty then brep.exactness else brep.exactness.min b.mark)

/-- `cornered at_ r convex faces ways` is what a ball of radius `r` leaves beyond it, or fills, at a vertex of three
planar faces whose edges it has rolled along. This region lies beyond the planes through the ball's centre
perpendicular to each edge. -/
def cornered (at_ : P3) (r : Surd) (convex : Bool) (faces : List P3) (ways : List P3) : Option Solid :=
  match faces with
  | [a, b, c] =>
    let det := a.dot (b.cross c)
    if det.isZero then none else
      let o := at_ + (b.cross c + c.cross a + a.cross b).smul ((if convex then -r else r) / det)
      let side := fun (n : P3) (p : P3) => (Surf.plane n (n.dot p), false)
      some (prim (ways.map (fun d => side (-d) o) ++ faces.map fun n => side (if convex then n else -n) at_) ((Box.point at_).join (Box.point o) |>.grow (up r))
        \ prim [(.sphere o (r * r), false)] none)
  | _ => none

/-- `swung p r d d' l l'` is what a ball of radius `r` leaves beyond it at a vertex `p` where two convex edges it has
rolled along share a planar face across a reflex corner of that face. Each edge continues past `p` in direction `d` or
`d'`, and `l` and `l'` are the outward normals of its two faces. The ball's centre swings round the concave edge between
the two other faces, on a circle of radius `r` in the plane `r` within the shared face. So it leaves the part of the
cylinder of radius `r` about that edge that lies beyond both edges' ends and between the face and that plane, outside
the horn torus the circle makes. It is a torus only where the concave edge is perpendicular to the shared face. -/
def swung (p : P3) (r : Surd) (d d' : P3) (l l' : List P3) : Res (Option Solid) := do
  let some f := l.find? (l'.contains ·) | return none
  let (some a, some b) := (l.find? (· != f), l'.find? (· != f)) | return none
  -- The corner is reflex where the second edge runs on out of the first edge's other face.
  if (a.dot d').sign ≥ 0 then return none
  if !(a.cross b).parallel f then refuse .unsupported "a round that swings round a concave edge aslant to its face is not done"
  let o := p - f.smul r
  let side := fun (n q : P3) => (Surf.plane n (n.dot q), false)
  return some (prim [(.cyl p f (r * r), false), side (-d) p, side (-d') p, side f p, side (-f) o] ((Box.point p).grow (up r))
    \ prim [(.torus o f r r, false)] none)

/-- `x.ballNames tags` is the surface of the ball in the region `x` that it leaves at a vertex, with the tags `tags`. -/
def ballNames (x : Solid) (tags : List String) : List (Surf × List String) :=
  x.surfsOf.filterMap fun t => if t matches .sphere .. | .torus .. then some (t, tags) else none

/-- The ends of the edge `e`, each with the direction out of the edge there. -/
def _root_.LeanKernel.Edge.outs (e : Edge) : List (P3 × P3) := match e.ends with
  | some (x, y) => [(e.curve.point x, -(e.curve.way x)), (e.curve.point y, e.curve.way y)]
  | none => []

/-- Whether `e` and `h` are the same edge of a boundary. -/
def _root_.LeanKernel.Edge.is (e h : Edge) : Bool := e.ends == h.ends && e.curve == h.curve

/-- Whether an edge with the ends `h` runs on from one with the ends `e`, each as `Edge.outs` gives them, within the angle
whose cosine is `k`: from an end of the one, in a direction at most that angle from the one it leaves it in. With `k = 1`,
only in that direction. -/
def runsOn (k : Rat) (e h : List (P3 × P3)) : Bool :=
  e.any fun (p, d) => h.any fun (q, w) => p == q &&
    let c := -(d.dot w)
    decide (c.sign > 0) && decide ((c * c - d.dot d * w.dot w * Surd.ofRat (k * k)).sign ≥ 0)

/-- `chained k alike start among` is the edges `start`, with the edges of `among` that run on from one of them within
the angle whose cosine is `k` and are `alike` it, and so on from those. The ends of each edge are found once. -/
def chained (k : Rat) (alike : Edge → Edge → Bool) (start among : List Edge) : List Edge :=
  let told := fun (e : Edge) => (e, e.outs)
  (go (among.map told) among.length (start.map told)).map (·.1)
where go (among : List (Edge × List (P3 × P3))) :
    Nat → List (Edge × List (P3 × P3)) → List (Edge × List (P3 × P3))
  | 0, l => l
  | n + 1, l =>
    match among.find? fun (h, to) => !(l.any (·.1.is h)) && l.any fun (e, out) => runsOn k out to && alike e h with
    | some h => go among n (h :: l)
    | none => l

/-- `c.past b u from_ s x` is where the face `u`, whose cross-section `s` runs from `from_`, ends before it reaches the
point `x` of its cross-section: the point where it ends, nearest `from_`, and the face that runs on from there, with its
cross-section, and whether the boundary turns there the other way from the corner. That is where an edge of the face
lies along the corner's edge, as a circle about the same axis or a parallel line, and crosses the cross-section between
the two. It is `none` where the face reaches `x`. The boundary turns there as the next face leans from the way back
along this one, or, where it runs on smoothly, as it bends: toward the solid's inside where its centre is. -/
def Corner.past (c : Corner) (b : Brep) (u : Use) (from_ : P2) (s : Side) (x : P2) :
    Res (Option (P2 × Use × Side × Bool)) := do
  let (o, i, n) := c.frame
  let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
  let between := fun (q : P2) => match s.centre with
    | none => (dot2 (q.1 - from_.1, q.2 - from_.2) (x.1 - from_.1, x.2 - from_.2)).sign > 0 &&
        (dot2 (q.1 - x.1, q.2 - x.2) (from_.1 - x.1, from_.2 - x.2)).sign > 0
    | some m => let l := Solid.left m from_ x; l ≠ 0 && Solid.left m from_ q == l && Solid.left m q x == l
  let found ← b.edges.filterMapM fun e => do
    let some u' := e.uses.find? (·.surf ≠ u.surf) | return none
    if !e.uses.any (·.surf = u.surf) then return none
    let p? : Option P3 ← match e.curve, c.axis with
      | .circle m _ w _ _, some _ => pure (some (m + i.smul (← rootOf "a rim's radius" (w.dot w))))
      | .line q v, none => pure (some (q + v.smul ((o - q).dot v / v.dot v)))
      | _, _ => pure none
    let some p := p? | return none
    let some at' := e.curve.at? p | return none
    if !((p - o).dot (i.cross n)).isZero then return none
    let q := flat (p - o)
    if !between q then return none
    let (t, n', i') ← Solid.beside b e p (e.curve.way at') u'
    let s' ← c.side t n' i'
    let back : P2 := match s.centre with
      | none => (-s.into.1, -s.into.2)
      | some m => let w := (q.1 - m.1, q.2 - m.2)
        if (dot2 (-w.2, w.1) (from_.1 - q.1, from_.2 - q.2)).sign < 0 then (w.2, -w.1) else (-w.2, w.1)
    let lean := (dot2 s'.out back).sign
    let convex : Bool := if lean ≠ 0 then decide (lean < 0) else match s'.centre with
      | some m => decide ((dot2 s'.out (m.1 - q.1, m.2 - q.2)).sign < 0)
      | none => !c.convex
    -- Only an earlier round, which runs on smoothly, is one the disc may keep to the surface past.
    if lean ≠ 0 && convex == c.convex then return none
    return some (q, u', s', convex != c.convex)
  let far := fun (y : P2 × Use × Side × Bool) => dot2 (y.1.1 - from_.1, y.1.2 - from_.2) (y.1.1 - from_.1, y.1.2 - from_.2)
  return found.foldl (fun m y => match m with | some x => if Surd.lt (far y) (far x) then some y else some x | none => some y) none

/-- `c.freeOf solid b o r` refuses where a disc of radius `r` about the cross-section point `o`, which has come to rest
on something past the edge's own faces, runs into the solid at a convex edge's outside or a concave edge's inside: into
another face, where this disc does not fit. The boundary of `solid` is `b`. Where the solid's surfaces near the disc's
way all run along the edge, its outline in the cross-section enters the open disc only at one of its corners, on an edge
of the solid, or along the whole of a line or a circle there, and then also where that comes nearest the disc's centre.
So it is enough to test those points, along the edge as `Corner.spans` does. A surface that does not run along the edge,
and is neither one that the edge ends at nor shown to be clear of the whole way, can come into it between those points.
The boundary of what the solid lacks of the way, or has in it, then decides. -/
def Corner.freeOf (c : Corner) (solid : Solid) (b : Brep) (o : P2) (r : Surd) (turn : Option P2 := none) : Res Unit := do
  let (p, i, n) := c.frame
  let d := i.cross n
  let flat := fun (q : P3) => (((q - p).dot i, (q - p).dot n) : P2)
  let at_ := fun (q : P2) => p + i.smul q.1 + n.smul q.2
  let far2 := fun (q : P2) => dot2 (q.1 - o.1, q.2 - o.2) (q.1 - o.1, q.2 - o.2)
  let inside := fun (q : P2) => decide ((far2 q - r * r).sign < 0)
  let around : Box := (Box.point (at_ o)).grow (up r)
  let untold : Res (List P2) := refuse .undecided "whether a round's ball runs into another face is not told" [.number r]
  -- The point nearest the centre on a circle about `m`, whose radius's square is `R2`.
  let onRound := fun (m : P2) (R2 : Surd) => show Res (List P2) from do
    if far2 m == 0 then return [add2 m (← rootOf "a round face's radius" R2, 0) 1]
    let k ← rootOf "a round face's nearest point" (R2 / far2 m)
    return [add2 m (o.1 - m.1, o.2 - m.2) k]
  let nearest ← b.surfs.mapM fun s => show Res (List P2) from do
    if (s.sideIv around.ivs).isSome then return []
    match s, c.axis with
    | .plane m e, _ =>
      let m' : P2 := (m.dot i, m.dot n)
      if (dot2 m' m').isZero then return []
      return [add2 o m' ((e - m.dot (at_ o)) / dot2 m' m')]
    | .sphere q r2, _ =>
      let h := (q - p).dot d
      let r2 := r2 - h * h
      if r2.sign ≤ 0 then return [] else onRound (flat q) r2
    | .cyl q a r2, none => if a.parallel d then onRound (flat q) r2 else return []
    | .cyl q a r2, some _ =>
      if !(a.parallel n && n.parallel (q - p)) then return [] else
        let x ← rootOf "a round face's radius" r2
        return [(x, o.2), (-x, o.2)]
    | .torus q a R t, some _ =>
      if !(a.parallel n && n.parallel (q - p)) then return [] else
        return (← onRound (R, (flat q).2) (t * t)) ++ (← onRound (-R, (flat q).2) (t * t))
    | .cone q a k2, some _ =>
      if !(a.parallel n && n.parallel (q - p)) then return [] else
        let k ← rootOf "a cone's slope" k2
        let m := flat q
        return [(k, 1), (-k, 1)].map fun v => add2 m v (dot2 (o.1 - m.1, o.2 - m.2) v / dot2 v v)
    | _, _ => return []
  let across := Surf.plane d (d.dot p)
  let corners ← b.edges.mapM fun e => do
    if (e.curve.box?.map fun x => (x.meet around).isNone).getD false then return [] else
    match e.curve.meets across with
    | .ok l => return (l.getD []).map fun t => flat (e.curve.point t)
    | .error _ => untold
  -- The surfaces through a point divide what is around it into sectors, and between any two neighbours of their tangents,
  -- both ways, lies the sum of the two. So some such step goes into each sector, where the solid either is or is not.
  let meets := fun (x : P3) =>
    let normals := (surfsOf solid).filterMap fun s => if s.side x ≠ 0 then none else
      let g := s.grad x; some ((g.dot i, g.dot n) : P2)
    let ways := normals.flatMap fun (a, b) => [(-b, a), (b, -a)]
    let steps := (1, 0) :: normals ++ normals.map (fun (a, b) => (-a, -b)) ++ ways.flatMap fun u => ways.map fun v => add2 u v 1
    steps.any fun (a, b) =>
      let y := Surf.along x (i.smul a + n.smul b) (vec 0 0 0)
      if c.convex then solid.without y else without.within solid y
  -- Beyond the faces that a convex edge ends at there is no solid for the ball to be in.
  let beyond := fun (x : P3) => c.convex && c.ends.any fun (s, t) => [s, t].any fun e =>
    let l := e.wide.getD e.faces
    !l.isEmpty && !l.any (·.all fun (s, flip) => if flip then s.side x ≥ 0 else s.side x ≤ 0)
  for q in (o :: nearest.flatten ++ corners.flatten).filter inside do
    for x in c.spans solid (at_ q) do
      if !beyond x && meets x then
        -- A whole rim's own face can go on elsewhere past where it ends beside the edge's mark.
        if let (some t, true) := (turn, c.ends.isNone && [c.uses.1, c.uses.2].any fun u => (b.surfs[u.surf]?).any (·.side x == 0)) then
          let p := ((b.edges.find? fun e => (e.curve.at? (at_ t)).isSome).map (·.mark)).getD (at_ t)
          refuse .invalid s!"it does not fit a face beside its edge, at {p}; take a smaller size" [.point p]
        refuse .invalid s!"its ball runs into another face, at {at_ q}; take a smaller radius" [.point (at_ q), .number r]
  let square := [(r, r), (r, -r), (-r, r), (-r, -r)].map fun (q : P2) => add2 o q 1
  let ending := (c.ends.map fun (x, y) => (x.wide.getD x.faces ++ y.wide.getD y.faces).flatten.map (·.1)).getD []
  -- The planes square to a straight edge that the way runs between, and that way's corners.
  let limits ← match c.axis, c.ends with
    | none, some (x, y) => [x, y].mapM fun t => do
      let t := { t with faces := t.wide.getD t.faces }
      if c.capped t then return (t.on, t.at_) else return (t.on, ← t.reach i n square)
    | _, _ => pure []
  let way := limits.flatMap fun (_, z) => square.map fun q => z + i.smul q.1 + n.smul q.2
  let along := fun (s : Surf) => match c.axis, s with
    | none, .plane m _ => (m.dot d).isZero
    | none, .cyl _ a _ => a.parallel d
    | some (_, k), .plane m _ => m.parallel k
    | some (q, k), .cyl q' a _ | some (q, k), .cone q' a _ | some (q, k), .torus q' a .. => a.parallel k && k.parallel (q' - q)
    | some (q, k), .sphere q' _ => k.parallel (q' - q)
    | _, _ => false
  let around := if way.isEmpty then
      c.axis.map fun (q, _) => (Box.point q).grow (up o.1.abs + up (o.2 - (q - p).dot n).abs + 2 * up r)
    else joinBoxes (way.map Box.point)
  -- A curved face that the edge ends at can come round to the way again.
  let clear := fun (s : Surf) => along s || (s matches .plane .. | .sphere ..) && ending.any (fun t => (t.same s).isSome) ||
    (if way.isEmpty then around.any fun (x : Box) => (s.sideIv x.ivs).isSome else (sideOver way s).isSome)
  if b.surfs.all clear then return
  let untold : Res Unit := refuse .undecided "whether a round's ball runs into another face is not told" [.number r]
  if c.axis.isSome && c.ends.isSome then return ← untold
  let rod := prim ((← c.disc o r, false) :: limits.map fun (m, z) => (Surf.plane m (m.dot z), false)) around
  let rod := ((c.ends.map fun (x, y) => [x, y]).getD []).foldl (init := rod) fun rod t => match t.wide.getD t.faces with
    | [] => rod
    | l => rod ∩ unions (l.map (prim · none))
  match Brep.make (if c.convex then rod \ solid.bare else solid.bare ∩ rod) with
  | .ok x => if !(x.edges.isEmpty && x.whole.isEmpty) then
      refuse .invalid s!"its ball, with its centre at {at_ o}, runs into another face; take a smaller radius" [.point (at_ o), .number r]
  | .error _ => untold

/-- `c.rolled solid b r` is the disc of radius `r` that `touching` finds at the corner, rolled on past the end of either
face as far as it must: its centre, its two points of tangency, each side's faces past the edge's own, by where they
start, and whether each side ran on past its face instead. Where the boundary turns at the face's end the other way from
the corner, as at a step, the disc rolls onto the next face if it touches that face beyond the turn, and otherwise rides
the turn itself, a circle of no radius. A side that rides a turn comes back onto the face before it, and stays there,
where the disc, as the other side moves on, reaches that face short of the turn. Where the face ends smoothly in a round
that turns the same way, the disc keeps to the surface the face lies on, as if the face ran on, and the solid is cut
back by both rounds. Where a side that has rolled on leaves the disc touching either side behind where it starts, that
side rides its turn too. Where either side could be the one to ride its turn, both are tried, and of two discs at rest
the one nearer the edge is taken, so the order of the edge's faces does not matter. A disc at rest past the edge's own
faces has to be clear of the solid (`Corner.freeOf`). Each face it rolls onto starts further from the edge at one of the
boundary's edges, so there are no more steps than twice the edges. -/
def Corner.rolled (c : Corner) (solid : Solid) (b : Brep) (r : Surd) :
    Res (P2 × P2 × P2 × List (P2 × Use × Side) × List (P2 × Use × Side) × Bool × Bool) :=
  go (2 * b.edges.length) ([], false, false) ([], false, false)
where
  /-- Each side's faces past the edge's own, whether it ran on, and whether it is held, having ran on or come to rest
  on a turn. -/
  go : Nat → List (P2 × Use × Side) × Bool × Bool → List (P2 × Use × Side) × Bool × Bool →
      Res (P2 × P2 × P2 × List (P2 × Use × Side) × List (P2 × Use × Side) × Bool × Bool)
    | fuel, (va, ra, ha), (vb, rb, hb) => do
      let (pa, ua, sa) := va.getLast?.getD (c.at_, c.uses.1, c.first)
      let (pb, ub, sb) := vb.getLast?.getD (c.at_, c.uses.2, c.second)
      -- The disc rides the turn where it last rolled on, in place of the face beyond it.
      let rest := fun (v : List (P2 × Use × Side)) => match v.getLast? with
        | some (q, u, s) => v.dropLast ++ [(q, u, ({ s with centre := some q } : Side))]
        | none => v
      let fresh := fun (v : List (P2 × Use × Side)) (held : Bool) => !held && !v.isEmpty
      let behind := fun (v : List (P2 × Use × Side)) (x : P2) => match v.getLast? with
        | some (q, _, s) => decide ((dot2 (x.1 - q.1, x.2 - q.2) s.into).sign < 0)
        | none => false
      -- Whether the disc touches the flat side `s` behind `q`, where it starts.
      let off := fun (q : P2) (s : Side) (x : P2) =>
        s.centre.isNone && decide ((dot2 (x.1 - q.1, x.2 - q.2) s.into).sign < 0)
      -- A side that rides a turn comes back onto the face before it where the disc reaches that face short of the turn:
      -- the centre then lies behind the turn along the way that face runs there.
      let short := fun (v : List (P2 × Use × Side)) (first : P2 × Side) (o : P2) => match v.reverse with
        | (q, _, s) :: rest => s.centre == some q &&
          let (f, s') : P2 × Side := (rest.head?.map fun ((f, _, s) : P2 × Use × Side) => (f, s)).getD first
          let way : P2 := match s'.centre with
            | none => s'.into
            | some m =>
              let (w, w') := ((f.1 - m.1, f.2 - m.2), (q.1 - m.1, q.2 - m.2))
              if (w.1 * s'.into.2 - w.2 * s'.into.1).sign > 0 then (-w'.2, w'.1) else (w'.2, -w'.1)
          (dot2 (o.1 - q.1, o.2 - q.2) way).sign < 0
        | [] => false
      match fuel with
      | 0 => refuse .unsupported "a round that rolls on past more faces than there are edges is not done" [.number r]
      | fuel + 1 =>
      let restA := fun (_ : Unit) => go fuel (rest va, ra, true) (vb, rb, hb)
      let restB := fun (_ : Unit) => go fuel (va, ra, ha) (rest vb, rb, true)
      let either := fun (_ : Unit) => match restA (), restB () with
        | .ok x, .ok y =>
          let far := fun (o : P2) => dot2 (o.1 - c.at_.1, o.2 - c.at_.2) (o.1 - c.at_.1, o.2 - c.at_.2)
          if (far y.1).lt (far x.1) then .ok y else .ok x
        | .ok x, .error _ | .error _, .ok x => .ok x
        | .error e, .error _ => .error e
      match touching c.at_ sa sb r c.convex pa pb with
      | .error e =>
        if fresh va ha && fresh vb hb then either ()
        else if fresh va ha then restA ()
        else if fresh vb hb then restB ()
        else throwThe Refusal e
      | .ok (o, x, y) =>
        if short va (c.at_, c.first) o then go fuel (va.dropLast, ra, true) (vb, rb, hb)
        else if short vb (c.at_, c.second) o then go fuel (va, ra, ha) (vb.dropLast, rb, true)
        else
        if fresh va ha && behind va x then restA ()
        else if fresh vb hb && behind vb y then restB ()
        else if fresh va ha && off pb sb y then restA ()
        else if fresh vb hb && off pa sa x then restB ()
        else
          let a ← if ha then pure none else c.past b ua pa sa x
          let b' ← if hb then pure none else c.past b ub pb sb y
          let step := fun (v : List (P2 × Use × Side) × Bool × Bool) (f : Option (P2 × Use × Side × Bool)) =>
            match f with
            | some (q, u, s, true) => (v.1 ++ [(q, u, s)], v.2)
            | some (_, _, _, false) => (v.1, true, true)
            | none => v
          match a, b' with
          | none, none =>
            if !(va.isEmpty && vb.isEmpty) && !ra && !rb then c.freeOf solid b o r ((va ++ vb).head?.map (·.1))
            return (o, x, y, va, vb, ra, rb)
          | a, b' => go fuel (step (va, ra, ha) a) (step (vb, rb, hb) b')

/-- `s.filletedEdgesOnce b pick r` fillets the edges of `s` that `pick` selects on its boundary `b` with radius `r`, all at
once, and rounds with a ball each vertex whose three edges are all filleted. Where two convex fillets meet across a
reflex corner of their common face, the ball swings round the concave edge there. Wherever other fillets meet, they are
left as they intersect. Each fillet's face carries the tags that both faces of its edge carry, and what a ball leaves at
a vertex those that every face there carries. What it makes is no more exact than `b` (`Solid.withMark`). -/
def filletedEdgesOnce (s : Solid) (b : Brep) (pick : Edge → Bool) (r : Surd) : Res Solid := do
  let l ← cornersOn b pick fun _ => false
  let named := s.surfTags
  let touched ← l.mapM fun c => do return (c, ← c.rolled s b r)
  let bare := fun (l : List (P2 × Use × Side)) => l.map fun (q, _, s) => (q, s)
  let made ← touched.foldlM (init := s) fun t (c, o, x, y, va, vb, _) => do
    return c.put t (← c.piece (s, b) x y (some (← c.disc o r)) (bare va) (bare vb))
  for (c, _, x, y, va, vb, ran) in touched do
    c.fits s made x y ((bare va).getLast?.getD (c.at_, c.first)) ((bare vb).getLast?.getD (c.at_, c.second)) ran
    let l := Bed.along c.uses.1 c.first c.at_ va x ran.1 ++ Bed.along c.uses.2 c.second c.at_ vb y ran.2
    c.beds b true l
  -- We collect the ends of each straight edge between planar faces, with the directions there, the faces' outward
  -- normals, and the tags both faces carry.
  let tips := l.flatMap fun c => match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (x, y), none, none, none =>
      let (_, i, n) := c.frame
      let out := [c.first, c.second].map fun s => i.smul s.out.1 + n.smul s.out.2
      let tags := (c.tagsIn b named, [b.tagsOn named c.uses.1.surf, b.tagsOn named c.uses.2.surf])
      [(x, c.convex, out, tags), (y, c.convex, out, tags)]
    | _, _, _, _ => []
  let places := tips.foldl (fun acc (t, _) => if acc.contains t.at_ then acc else t.at_ :: acc) ([] : List P3)
  let balls ← places.filterMapM fun p => do
    let here := tips.filter fun (t, _) => t.at_ == p
    let faces := here.foldl (fun acc (_, _, l, _) => l.foldl (fun acc n => if acc.any (· == n) then acc else n :: acc) acc) ([] : List P3)
    -- What a ball leaves at the vertex carries the tags that every face there carries, and a name joined from theirs.
    let tags := sharedOf (here.map (·.2.2.2.1)) ++ joined (here.flatMap (·.2.2.2.2))
    match here with
    | [(_, k, _, _), (_, k', _, _), (_, k'', _, _)] => if k != k' || k != k'' then return none else
      return (cornered p r k faces (here.map (·.1.on))).map fun x => (k, x, tags, false)
    | [(t, true, l, _), (t', true, l', _)] => return (← swung p r t.on t'.on l l').map fun x => (true, x, tags, true)
    | _ => return none
  let done := balls.foldl (fun s (k, x, _) => if k then s \ x else s ∪ x) made
  let new := fun () => touched.flatMap (fun (c, o, _) => c.names b named (some <$> c.disc o r)) ++
    balls.flatMap fun (_, x, tags, _) => x.ballNames tags
  -- Beside a complicated solid the boundary of `done` takes far longer than the change, and a paring needs no look at it.
  let (tab, rule) := s.bare.number (some ⟨none, []⟩) []
  let parings := if balls.any fun (_, _, _, swings) => swings then none else touched.mapM fun (c, _, x, y, va, vb, ran) =>
    if va.isEmpty && vb.isEmpty && ran == (false, false) then c.paring b tab rule x y else none
  if !parings.any fun l => l.zipIdx.all fun (a, i) => (l.drop (i + 1)).all a.clearOf then
    inOne b done (l.any (·.convex))
  return (done.carrying b.shown s new).withMark b.exactness

/-- `s.filletedOnce b pick r` is `s.filletedEdgesOnce b` for the edges whose marks `pick` selects. -/
def filletedOnce (s : Solid) (b : Brep) (pick : P3 → Bool) (r : Surd) : Res Solid := s.filletedEdgesOnce b (pick ·.mark) r

/-- `e.overlaps h` is whether `h`, an edge on the curve of `e`, has a stretch in common with it, told for straight edges and
arcs of circles, and taken to hold on any other curve. Of arcs, one has to hold the middle of the other, as it does where one
is a part of the other. -/
def _root_.LeanKernel.Edge.overlaps (e h : Edge) : Bool :=
  match e.curve, e.ends, h.ends with
  | .line _ v, some (x, y), some (z, w) =>
    let (x, y) := (v.dot (e.curve.point x), v.dot (e.curve.point y))
    let (z, w) := (v.dot (h.curve.point z), v.dot (h.curve.point w))
    let (x, y) := if y.lt x then (y, x) else (x, y)
    let (z, w) := if w.lt z then (w, z) else (z, w)
    x.lt w && z.lt y
  | .circle .., some _, some _ => holds e h.mark || holds h e.mark
  | _, _, _ => true
where
  /-- Whether the arc `e` of a circle holds the point `p` of the circle. -/
  holds (e : Edge) (p : P3) : Bool := match e.curve, e.ends with
    | .circle c a .., some (x, y) =>
      let turns := fun (p q : P3) => (((p - c).cross (q - c)).dot a).sign
      let (x, y) := (e.curve.point x, e.curve.point y)
      if turns x y > 0 then turns x p ≥ 0 && turns p y ≥ 0 else !(turns y p > 0 && turns p x > 0)
    | _, _ => true

/-- `b.runOn picked chain` is the edges `picked` of the boundary `b` and those of the same convexity that run on from them within the
angle whose cosine is `chain` (`chained`). They count also where no round along them is done, so that a round that would stop at one
of them, and leave a ledge there, is refused for it. -/
def _root_.LeanKernel.Brep.runOn (b : Brep) (picked : List Edge) (chain : Rat := 1) : List Edge :=
  let convex := fun (e : Edge) => match cornersOn b (·.is e) fun _ => false with
    | .ok [c] => some c.convex
    | _ =>
      let p := e.curve.point e.middle
      match e.uses.mapM fun u => Solid.beside b e p (e.curve.way e.middle) u with
      | .ok [(_, _, i), (_, m, _)] => if (m.dot i).isZero then none else some (decide ((m.dot i).sign < 0))
      | _ => none
  chained chain (fun e h => convex e == convex h) picked b.edges

/-- `s.filletedEdges b pick r chain` fillets the edges of `b`, the boundary of `s`, that `pick` selects with radius `r`, as
`filletedEdgesOnce` does, and the edges of the same convexity that run on from them within the angle whose cosine is
`chain`, along which the ball rolls on: with 1 only those that run on smoothly. Where both concave and convex edges are
picked, the concave ones are filled first and the convex ones rounded after, since the order changes the result. The
convex ones are then the edges on their curves that have a stretch in common with them, and the edges the fills made that run
on from those, as round a filled concave edge's end. What it makes is no more exact than the boundaries it reads (`Solid.withMark`). -/
def filletedEdges (s : Solid) (b : Brep) (pick : Edge → Bool) (r : Surd) (chain : Rat := 1) : Res Solid := do
  let held := b.runOn (b.edges.filter pick) chain
  let pick := fun e => held.any (·.is e)
  let l ← cornersOn b pick fun _ => false
  if l.all (·.convex) || l.all (!·.convex) then return ← s.filletedEdgesOnce b pick r
  -- `cornersOn` keeps every edge picked, in order.
  let picked := (b.edges.filter pick).zip l
  let filled ← s.filletedEdgesOnce b (fun h => picked.any fun (e, c) => !c.convex && e.is h) r
  let ridges := (picked.filter (·.2.convex)).map fun (e, _) => (e, e.curve.key)
  let b' ← Brep.makeUnbounded filled
  let made := b'.edges.filter fun e => !b.edges.any (·.curve.key == e.curve.key)
  let round := chained 1 (fun _ _ => true) (b'.edges.filter fun h => ridges.any fun (e, k) => k == h.curve.key && e.overlaps h) made
  filled.filletedEdgesOnce b' (fun h => round.any (·.is h)) r

/-- `s.filleted pick r chain` fillets the edges whose marks (`Edge.mark`) `pick` selects with radius `r`, and those of the
same convexity that run on from them within the angle whose cosine is `chain`, by default only smoothly
(`filletedEdges`). -/
def filleted (s : Solid) (pick : P3 → Bool) (r : Surd) (chain : Rat := 1) : Res Solid :=
    Res.asked "filleted" s!"a round of radius {r}" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  s.filletedEdges (← Brep.make s) (pick ·.mark) r chain

/-- A `Spur` is a straight edge that runs out from a point, the tip, between two faces that each are a round cone with this tip or a
plane through it, one of them at least a cone. Seen from the tip, the faces look the same at every distance. -/
structure Spur where
  edge : Edge
  tip : P3
  /-- The direction of the edge, away from the tip. -/
  on : P3
  /-- The two faces, each with whether it faces out of its surface. -/
  faces : (Surf × Bool) × (Surf × Bool)
  convex : Bool
  /-- The ends of the edge other than the tip, each with the surface that the edge ends at there. -/
  ends : List (P3 × Surf)

/-- `b.spurOf e` is the edge `e` of the boundary `b` as a `Spur`, and `none` where it is none. -/
def _root_.LeanKernel.Brep.spurOf (b : Brep) (e : Edge) : Res (Option Spur) := do
  let ([u, v], .line .., some _) := (e.uses, e.curve, e.ends) | return none
  let (some s, some t) := (b.surfs[u.surf]?, b.surfs[v.surf]?) | return none
  let some tip := [s, t].findSome? (fun | .cone c .. => some c | _ => none) | return none
  let about := fun
    | .cone c .. => c == tip
    | .plane n d => (n.dot tip - d).isZero
    | _ => false
  if ![s, t].all about then return none
  let p := e.mark
  let normal := fun (s : Surf) (u : Use) => if u.out then s.grad p else -s.grad p
  -- Seen from outside, a face lies to the left of its edges.
  let left := let d := (s.grad p).cross (e.curve.way e.middle); if u.out == u.fwd then d else -d
  let turn := (left.dot (normal t v)).sign
  if turn = 0 then refuse .unsupported "an edge along which two faces touch is not done" [.point p]
  let ends ← (e.corners.filter (· != tip)).mapM fun q => do
    let on := (b.edges.filter fun f => !f.is e && f.corners.contains q).flatMap fun f => f.uses.map (·.surf)
    match (on.filter fun k => k != u.surf && k != v.surf).eraseDups.filterMap (b.surfs[·]?) with
    | [s] => return (q, s)
    | _ => refuse .unsupported "an edge down a cone that ends at more faces than one, or at none, is not done" [.point q]
  return some ⟨e, tip, p - tip, ((s, u.out), (t, v.out)), turn < 0, ends⟩

/-- `c.behind (s, a) (s', a', out) d d' across` is the normal of a plane through the tip that cuts what is outside of the cone `s` of
the edge `c`, about `a`, on one side of the plane `across · x = across · tip` through the lines along `d` on `s` and along `d'` on
the other face, `s'`: the part that has the edge, between the two lines, is on one side of it, and all the rest on the other. The change is outside of `s'`
if `out` holds, and else inside.

It is spanned by two directions inside `s`. One is by the edge, on the side of `s'` where the change is not, and the other by the line along `d`,
beyond the plane `across`. Seen from the tip, the inside of `s` is a disc less than half round, so all between the two directions
is in it. What is left on this side is then what lies between the two arcs of the faces and the line `across`, seen from the
first direction: no more than the change. The directions are taken with few digits, as near to the edge and the line as they have
to be, and their places are told exactly. Where none is found, the plane through the edge and the line does it as well. -/
def Spur.behind (c : Spur) (face : Surf × P3) (other : Surf × P3 × Bool) (d d' across : P3) : P3 :=
  let ((s, a), (s', a', out)) := (face, other)
  let near := fun (bits : Nat) (v : P3) =>
    let at_ := fun (x : Surd) => Surd.ofRat (mkRat ((Iv.ofSurd x).lo * (2 ^ bits : Nat)).floor (2 ^ bits))
    vec (at_ v.x) (at_ v.y) (at_ v.z)
  -- The direction `v`, about 1 long, and those as long across it that lie toward `u` or away from it.
  let unit := fun (v : P3) => let l := Iv.sqrtHi (Iv.ofSurd (v.dot v)).hi; near 20 (v.smul (.ofRat (1 / l)))
  let lean := fun (v u : P3) => u - v.smul (v.dot u)
  -- The way across `v` that comes nearer to `u` and to `w` by one each, or goes as far from `w`.
  let both := fun (v u w : P3) (toward : Bool) =>
    let (u, w) := (lean v u, lean v w)
    let (uu, uw, ww) := (u.dot u, u.dot w, w.dot w)
    let det := uu * ww - uw * uw
    let k : Surd := if toward then 1 else -1
    if det.isZero then u else (u.smul (ww - k * uw) + w.smul (k * uu - uw)).smul det.inv
  let (e, l, a, a', n) := (unit c.on, unit d, unit a, unit a', unit across)
  let (byEdge, byLine) := (both e a a' out, both l a n false)
  let found := (List.range 12).findSome? fun k =>
    let far := Surd.ofRat (1 / 2 ^ (k + 3))
    let (v, w) := (near (k + 6) (e + byEdge.smul far), near (k + 6) (l + byLine.smul far))
    let m := v.cross w
    let ahead := (m.dot d').sign
    if s.side (c.tip + v) < 0 && s'.side (c.tip + v) = (if out then -1 else 1) && s.side (c.tip + w) < 0 && (across.dot w).sign < 0 &&
      ahead != 0 && (m.dot c.on).sign = ahead && (m.dot d).sign = ahead then some m else none
  found.getD (c.on.cross d)

/-- `c.eased t` is what a round along the edge `c` takes away, or fills in, whose ball is `t` times as large as it is far from the
tip. The balls of all sizes lie in one cone with the same tip, which touches each of the two faces along a line. It comes with this
cone and the directions of these lines.

Where the ball of size `t` touches a cone of half angle `α` at the distance 1 from the tip, its centre is `√(1 + t²)` from the
tip, at an angle to the cone's axis whose cosine times that distance is `cos α ± t sin α`, with `+` inside the cone. A plane is a
cone of half angle 90° for this. -/
def Spur.eased (c : Spur) (t : Surd) : Res (Solid × Surf × List P3) := do
  -- For a face: the direction of its axis, the cosine and the sine of its half angle, and, for the centre of the ball, how far it
  -- is along the axis and how far from the axis.
  let seen := fun ((s, out) : Surf × Bool) => (do
    let (a, cos, sin) : P3 × Surd × Surd ← match s with
      | .cone _ a k2 =>
        let cos := (← rootOf "a cone's slope" (1 + k2)).inv
        pure (a.smul (← rootOf "an axis" (a.dot a)).inv, cos, cos * (← rootOf "a cone's slope" k2))
      | .plane n _ => pure (n.smul (-(← rootOf "a normal" (n.dot n)).inv), 0, 1)
      | _ => refuse .unsupported s!"an edge of a {s.kind} is not done"
    let t := if out == c.convex then t else -t
    return (a, cos, sin, cos + sin * t, sin - cos * t) : Res (P3 × Surd × Surd × Surd × Surd))
  let wide : Res Unit := refuse .invalid "no ball of that size touches both faces there; take a smaller radius" [.point c.edge.mark]
  let ((a, cos, sin, p, q), (a', cos', sin', p', q')) := (← seen c.faces.1, ← seen c.faces.2)
  if q.sign ≤ 0 || q'.sign ≤ 0 then wide
  let n := a.cross a'
  let (g, d, side) := (a.dot a', n.dot n, (n.dot c.on).sign)
  if side = 0 then refuse .unsupported "an edge along which two cones touch is not done" [.point c.edge.mark]
  let (x, y) := ((p - g * p') * d.inv, (p' - g * p) * d.inv)
  let z2 := (1 + t * t - x * p - y * p') * d.inv
  if z2.sign ≤ 0 then wide
  let z ← rootOf "the place of a ball between two cones" z2
  let way := a.smul x + a'.smul y + n.smul (if side > 0 then z else -z)
  let touch := a.smul cos + (way - a.smul p).smul (sin * q.inv)
  let touch' := a'.smul cos' + (way - a'.smul p').smul (sin' * q'.inv)
  let cone := Surf.cone c.tip way (t * t)
  -- Seen from the tip, the change is a triangle whose corners are the edge and the two lines, with the two faces for sides. Its third
  -- side is the plane through the lines, which the ball's cone goes beyond. Where it is inside both faces, that is all there is
  -- on this side of that plane. What is outside of a cone goes on, round the cone and beyond the tip, so there it takes a
  -- plane more, inside the cone (`Spur.behind`).
  let toward := fun (m d : P3) => let m := if (m.dot d).sign > 0 then -m else m; (Surf.plane m (m.dot c.tip), false)
  let bounds := [c.faces.1, c.faces.2].map fun (s, out) => (s, out != c.convex)
  let stops := c.ends.map fun (_, s) => (s, s.side c.edge.mark > 0)
  let across := touch.cross touch'
  let across := if (across.dot c.on).sign < 0 then -across else across
  -- The planes through the middle of the ball and each line hold the change too. They keep it, and what has to be found out about
  -- it, near the edge.
  let beside := [way.cross touch, way.cross touch'].map (toward · c.on)
  let sides := [((c.faces.1, a), (c.faces.2, a'), touch, touch'), ((c.faces.2, a'), (c.faces.1, a), touch', touch)].filterMap
    fun (((s, out), a), ((s', out'), a'), d, d') => if out != c.convex && s matches .cone .. then
      some (toward (c.behind (s, a) (s', a', out' != c.convex) d d' across) d') else none
  return (prim (bounds ++ stops ++ toward across c.on :: beside ++ sides) none \ prim [(cone, false)] none, cone, [touch, touch'])

/-- `c.settles b' cone ways kept` refuses unless the boundary `b'` is the one `c` was read from but for the round along the
edge of `c` whose face is on `cone`. That face has to be bounded by the lines from the tip along `ways`, in which it goes over
into the edge's two faces, and by one edge at each end of `c`. The edges `kept`, which `c` does not reach, have to be there as
they were, those that only share the tip with it among them. -/
def Spur.settles (c : Spur) (b' : Brep) (cone : Surf) (ways : List P3) (kept : List Edge) : Res Unit := do
  let isOn := fun (s : Surf) (u : Use) => (b'.surfs[u.surf]?).any fun t => (t.same s).isSome
  let rims := b'.edges.filter (·.uses.any (isOn cone))
  let lines := rims.filter fun f => f.curve matches .line ..
  let reaches := fun (f : Edge) => c.ends.all fun (_, s) => f.corners.any fun q => s.side q = 0
  let joined := (ways.zip [c.faces.1.1, c.faces.2.1]).all fun (w, s) => lines.any fun f =>
    f.uses.any (isOn s) && reaches f && f.corners.all fun q => ((q - c.tip).cross w).isZero
  let ended := c.ends.all fun (_, s) => (rims.countP fun f => !(f.curve matches .line ..) && f.uses.any (isOn s)) = 1
  if !(joined && ended && rims.length = 2 + c.ends.length) then
    refuse .invalid "there is no room for a round of that size between the edge's faces: it meets another edge; take a smaller radius"
      [.point c.edge.mark]
  if let some f := kept.find? fun f => !b'.edges.any (·.is f) then
    refuse .invalid "a round of that size changes another edge; take a smaller radius" [.point f.mark]

/-- `s.easedEdges brep pick r` fillets the straight edges of `s` that `pick` selects on its boundary `brep`, each with a radius varying
linearly from the value of `r` at one end to its value at the other.

Between planar faces the cross-sections perpendicular to the edge are circles tangent to both faces, so the fillet is made of
lines that all meet where the radius would reach zero. Between two cones with one tip, or such a cone and a plane through its tip,
the radius has to reach zero at the tip. There, the ball that touches both faces as far from the tip as a point `p` of the edge is
has the radius `r p`, and the fillet is a cone with the same tip.

Each fillet's face carries the tags that both faces of its edge carry. What it makes is no more exact than the boundaries it reads
(`Solid.withMark`). -/
def easedEdges (s : Solid) (brep : Brep) (pick : Edge → Bool) (r : P3 → Surd) : Res Solid := do
  let named := s.surfTags
  let spurs ← (brep.edges.filter pick).filterMapM brep.spurOf
  let flat := fun e => pick e && !spurs.any (·.edge.is e)
  for e in brep.edges do
    if flat e then
      if let [some (Surf.cone c _ _), some (Surf.cone c' _ _)] := e.uses.map fun u => brep.surfs[u.surf]? then
        if c != c' then
          refuse .unsupported ("between two cones it is done only where they have one tip. After a set-back they have two: make this " ++
            "round first, and set its face back with the others") [.point e.mark]
  let l ← if !spurs.isEmpty && !brep.edges.any flat then pure [] else cornersOn brep flat fun _ => false
  let grown ← spurs.mapM fun c => do
    let sizes ← c.ends.mapM fun (q, _) => return r q * (← rootOf "an edge's length" ((q - c.tip).dot (q - c.tip))).inv
    let t := sizes.headD 0
    if t.sign ≤ 0 || !sizes.all (· == t) || c.edge.corners.any fun q => q == c.tip && !(r q).isZero then
      refuse .invalid ("between cones the radius has to be above 0 and to grow evenly from 0 at their tip, so that it is to the " ++
        "distance from the tip as at the edge's other end") (.point c.tip :: c.ends.map fun (q, _) => .number (r q))
    return (c, ← c.eased t)
  let parts ← l.mapM fun c => do
    let (some (x, y), none, none, none) := (c.ends, c.axis, c.first.centre, c.second.centre) |
      refuse .unsupported "one that grows is done only along a straight edge between flat faces"
    if !(x.square && y.square) then refuse .unsupported "one that grows along an edge that does not end square to it is not done"
    let (_, i, n) := c.frame
    let [a, b] := [c.first, c.second].map fun f => i.smul f.out.1 + n.smul f.out.2 | refuse .unsupported "an edge of other than two faces is not done"
    let (p, q, e, f) := if (r x.at_).lt (r y.at_) then (x.at_, y.at_, r x.at_, r y.at_) else (y.at_, x.at_, r y.at_, r x.at_)
    if e.sign < 0 || e == f then refuse .invalid s!"its radius has to go from one radius, 0 or more, to another, and it goes from {e} to {f}" [.number e, .number f]
    let touch := fun (t : Stop) => do
      let r := r t.at_
      if r.isZero then return (c.at_, c.at_)
      let (o, a, b) ← touching c.at_ c.first c.second r c.convex
      c.nothingPast (s, brep) t a b (some (← c.disc o r))
      return (a, b)
    let ((a₀, b₀), (a₁, b₁)) := (← touch x, ← touch y)
    let l := [⟨c.uses.1, c.first, c.at_, a₀, a₁, false, false⟩, ⟨c.uses.2, c.second, c.at_, b₀, b₁, false, false⟩]
    c.beds brep true l
    -- From the wider end we find the circle's centre there, and the point where the radius reaches zero.
    let way := q - p
    let tip := q - way.smul (f / (f - e))
    let within : Surd := if c.convex then -1 else 1
    let mid := (a + b).smul (within * f / (1 + a.dot b))
    let foot := a.smul (within * f)
    let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
    -- The region between the circle and the edge lies beyond the plane through the two lines where the circle
    -- touches the faces.
    let past := (a + b).smul within
    let touch := q + mid - foot
    let chord := past - way.smul (past.dot (touch - tip) / way.dot (touch - tip))
    let part := prim [side chord tip, side (a.smul (-within)) q, side (b.smul (-within)) q, side (-way) p, side way q] none
    let horn := Surf.horn tip foot ((way.cross foot).smul (← rootOf "an edge's length" (way.dot way)).inv) (q + mid - tip)
    let round := part \ prim [(horn, false)] none
    c.ownOnly s part round
    return (c, horn, round)
  let made := parts.foldl (init := s) fun s (c, _, part) => if c.convex then s \ part else s ∪ part
  let made := grown.foldl (init := made) fun s (c, part, _) => if c.convex then s \ part else s ∪ part
  let new := fun () => parts.flatMap (fun (c, t, _) => c.names brep named (.ok (some t))) ++ grown.map fun (c, _, cone, _) =>
    let l := c.edge.uses.map fun u => brep.tagsOn named u.surf
    (cone, sharedOf l ++ joined l)
  let done := made.carrying brep.shown s new
  if grown.isEmpty then
    inOne brep made (l.any (·.convex))
    return done.withMark brep.exactness
  let b' ← Brep.make made
  if l.any (·.convex) || spurs.any (·.convex) then oneFrom brep b'
  let ends := (brep.edges.filter flat).flatMap (·.corners) ++ spurs.flatMap (·.ends.map (·.1))
  let kept := brep.edges.filter fun f => !pick f && !f.corners.any ends.contains
  for (c, _, cone, ways) in grown do c.settles b' cone ways kept
  -- Nor is there anything new: every other face lies on a surface that had one, and every other edge along one that was there.
  let made' := parts.map (fun (_, t, _) => t) ++ grown.map fun (_, _, t, _) => t
  let isNew := fun (s : Surf) => made'.any fun t => (t.same s).isSome
  let stray := b'.edges.find? fun f => !(f.uses.any fun u => (b'.surfs[u.surf]?).any isNew) &&
    !brep.edges.any fun e => e.curve.key == f.curve.key && e.overlaps f
  if let some f := stray then
    refuse .undecided "what the round leaves has an edge that neither the part had nor the round makes" [.point f.mark]
  if b'.shown.any fun s => !isNew s && !brep.shown.any fun t => (t.same s).isSome then
    refuse .undecided "what the round leaves has a face that neither the part had nor the round makes"
  return done.withMark (brep.exactness.min b'.exactness)

/-- `s.eased pick r` is `s.easedEdges` for the edges whose marks (`Edge.mark`) `pick` selects. -/
def eased (s : Solid) (pick : P3 → Bool) (r : P3 → Surd) : Res Solid :=
    Res.asked "eased" "a round whose radius grows along its edge" do
  s.easedEdges (← Brep.make s) (pick ·.mark) r

/-- `s.opened r` is the solid `s` with every convex edge filleted with radius `r` and every vertex rounded by a
ball. It is the union of every ball of that radius inside the solid. -/
def opened (s : Solid) (r : Surd) : Res Solid :=
  (do (← s.shrunk r).grown r : Res Solid).calledAs "opened" "shrunk" |>.calledAs "opened" "grown"
/-- `s.filled r` is the solid `s` with every concave edge filled with radius `r`. -/
def filled (s : Solid) (r : Surd) : Res Solid :=
  (do (← s.grown r).shrunk r : Res Solid).calledAs "filled" "grown" |>.calledAs "filled" "shrunk"

/-! ### Faces deleted and moved -/

/-- `goesTo leant t` is the surface that `t` becomes where each first surface of `leant` becomes the second. -/
def goesTo (leant : List (Surf × Surf)) (t : Surf) : Surf := (leant.findSome? fun (u, u') => (u.same t).map fun _ => u').getD t

/-- `replacing leant s` is the recipe `s` with each first surface of `leant` replaced by the second, wherever it is written. -/
def replacing (leant : List (Surf × Surf)) : Solid → Res Solid
  | prim sides box => do
    let l := sides.map fun (s, flip) =>
      (leant.findSome? fun (t, t') => (t.same s).map fun turned => (t', flip != turned)).getD (s, flip)
    if l == sides || box.isNone then return prim l box else boxed l
  | union a b => do return union (← replacing leant a) (← replacing leant b)
  | inter a b => do return inter (← replacing leant a) (← replacing leant b)
  | diff a b => do return diff (← replacing leant a) (← replacing leant b)
  | refused why => throwThe Refusal why
  | note n s => do
    return note { n.moved fun t => [goesTo leant t] with named := n.named } (← replacing leant s)

/-- `goneTo changed faces tags` is the surfaces that faces of a boundary go to, with their tags, where the surface
numbered `i` of the boundary becomes `changed[i]`, has the tags `tags i`, and has a face where `faces` holds `i`. -/
def goneTo (changed : List (Option Surf)) (faces : List Nat) (tags : Nat → List String) : List (Surf × List String) :=
  let l := changed.zipIdx.filterMap fun (t, i) => if faces.contains i then t.map (·, tags i) else none
  if l.all (·.2.isEmpty) then [] else agreed l

/-- `changedOn b change` is what `change` makes of each surface of the boundary `b`. It is asked about the surface as it
faces out of the solid (`Surf.facingOut`), and what it gives is turned back. Where a surface has faces with the solid on
either side of it, both are asked, and it is refused if they would not go to one surface. -/
def changedOn (b : Brep) (change : Surf → Res (Option Surf)) : Res (List (Option Surf)) :=
  b.surfs.zipIdx.mapM fun (s, i) => do
    let outs := (b.faceSides.filter (·.1 = i)).map (·.2)
    let asked := fun (out : Bool) => do
      let u := s.facingOut out
      return (← change u).map fun t => if t = u then s else t.facingOut out
    if !outs.contains false then return ← asked true
    let t ← asked false
    if outs.contains true then
      let one := match ← asked true, t with
        | some x, some y => x.same y == some false
        | none, none => true
        | _, _ => false
      if !one then refuse .invalid "a surface to be changed has the solid on either side of it, in faces that would not stay on one surface; change both alike, or neither" [.surf s]
    return t

/-- What is beside a face of a boundary at one point, on one side of the face: the `face`, as its surface's number and whether the
solid is inside that (`Brep.faceSides`), whether the point is `inside` the solid, and which side of a surface it is on, as far as that
is told. -/
structure Sight where
  face : Nat × Bool
  inside : Bool
  side : Surf → Option Bool

/-- `b.sights cuts` is what is on both sides of each face of the boundary `b` right beside each of its edges, with the edge, and of
each ball without edges. An edge is looked at in every piece into which the surfaces `cuts` divide it (`Edge.middles`). Where
that is not told, it is looked at in the pieces that those of `cuts` divide it into that are known to meet it, or in
three places. -/
def _root_.LeanKernel.Brep.sights (b : Brep) (cuts : List Surf) : List (Edge × List Sight) × List Sight :=
  let sight := fun (s : Surf) (face : Nat × Bool) (side : Surf → Option Bool) (within : Bool) =>
    { face, inside := within == face.2, side := fun t => ((s.same t).map (within != ·)).or (side t) : Sight }
  let places := fun (e : Edge) => match e.middles cuts with
    | .ok l => l
    | .error _ => match e.middles (cuts.filter fun t => (e.curve.meets t).toBool) with
      | .ok l => l
      | .error _ => match e.ends with
        | some (.t x, .t y) => [1, 5, 9].map fun (k : Nat) => .t (x + (y - x) * Surd.ofRat (mkRat k 10))
        | some (.turn x y, .turn x' y') => (Brep.between' (x, y) (x', y')).map fun (c, s) => .turn c s
        | _ => (spots 1).map fun (c, s) => .turn c s
  let beside := fun (e : Edge) => (places e).flatMap fun at_ =>
    let p := e.curve.point at_
    let way := e.curve.way at_
    let about : V3 Iv := V3.of p
    e.uses.flatMap fun u => match b.surfs[u.surf]? with
      | none => []
      | some s =>
        let d := (s.grad p).cross way
        let q := s.step p (if u.fwd = u.out then d else -d)
        [true, false].map (sight s (u.surf, u.out) fun t => (t.sideIv about).or (Brep.told (t.sideJet q)))
  let whole := b.whole.flatMap fun (i, out) => match b.surfs[i]? with
    | some (.sphere c r2) => match Curve.mkCircle c (vec 2 2 1) r2 with
      | .ok g => (spots 1).flatMap fun (x, y) =>
        let p := g.point (.turn x y)
        [true, false].map (sight (.sphere c r2) (i, out) fun t => Brep.told (t.side p))
      | .error _ => []
    | _ => []
  (b.edges.map fun e => (e, beside e), whole)

/-- A region of space by the surfaces around it: the number of each, and whether the region is inside it. -/
abbrev Cell := List (Nat × Bool)

/-- `s.matched t cuts cells` is how exact it is that the recipes `s` and `t` have the same points
outside the regions `cells`, each given by its sides of the surfaces `cuts`, or the reason why that is not shown. The
boundaries of what one recipe has and the other has not decide: beside their edges there may be `cells` only, and outside
those nothing. -/
def matched (s t : Solid) (cuts : List (Nat × Surf)) (cells : List Cell) : Res Exactness := do
  let sides := fun (l : Cell) => l.filterMap fun (i, within) => (cuts.lookup i).map (·, !within)
  let lost : Res Exactness := refuse .undecided "a region between the faces left is not told to be solid or empty"
  let mut mark := Exactness.exact
  for more in [s.bare \ t.bare, t.bare \ s.bare] do
    let b ← Brep.makeUnbounded more
    mark := mark.min b.exactness
    if b.edges.isEmpty && b.whole.isEmpty then continue
    let (edges, whole) := b.sights (cuts.map (·.2))
    let seen := ((edges.flatMap (·.2) ++ whole).filter (·.inside)).filterMap fun x => cuts.mapM fun (i, f) => (x.side f).map (i, ·)
    let seen := seen.eraseDups
    if !seen.all cells.contains then return ← lost
    let b ← Brep.makeUnbounded (more \ unions (seen.map fun l => prim (sides l) none))
    mark := mark.min b.exactness
    if !(b.edges.isEmpty && b.whole.isEmpty) then return ← lost
  return mark

/-- The surfaces of the boundary `b` of `s` that divide space for `fromFaces`, but for those numbered in `gone`: those with faces, or `all`.
Each is given as the recipe writes it, with the number that it has in `b`. -/
def cutsOf (s : Solid) (b : Brep) (gone : List Nat) (all : Bool) : List (Nat × Surf) :=
  let faces := b.faceSides.map (·.1)
  let own := s.surfsOf
  (b.surfs.zipIdx.filter fun (_, i) => (all || faces.contains i) && !gone.contains i).map fun (f, i) =>
    (i, (own.find? fun t => (f.same t).isSome).getD f)

/-- Where the boundary `b` has a face, but for those of its surfaces that `gone` numbers: the number in `cuts` of the surface of the face, and
the regions on both sides of it, as they are seen beside its edges. -/
def _root_.LeanKernel.Brep.wallsOn (b : Brep) (cuts : List (Nat × Surf)) (gone : List Nat := []) : List (Nat × Cell) :=
  let (edges, whole) := b.sights (cuts.map (·.2))
  ((edges.flatMap (·.2) ++ whole).filter (!gone.contains ·.face.1)).filterMap fun x => do
    let f ← b.surfs[x.face.1]?
    let (i, _) ← cuts.find? fun (_, t) => (f.same t).isSome
    return (i, ← cuts.mapM fun (j, t) => (x.side t).map (j, ·))

/-- Whether two regions that meet at a surface have a face between them in `after` only where they have one in `before`, and have it
where they do, unless one of the two is among `open_`, those that a deleted face passes through. -/
def wallsKept (before after : List (Nat × Cell)) (open_ : List Cell) : Bool :=
  let free := fun ((i, l) : Nat × Cell) => !open_.any fun o => o = l || o = l.map fun (j, within) => (j, within != (i == j))
  after.all before.contains && (before.filter free).all after.contains

/-- `s.fromFaces b gone all` is the solid `s`, with the boundary `b`, described by the surfaces of its faces, or, where `all` holds, by all
of its surfaces, without those that `gone` numbers: which of the regions between these surfaces are solid.

Every region beside an edge is looked at, on each face there. Then every region where the solid described is found to differ from `s` is
looked at, until there is none: where all surfaces are planes, by their sides (`unlike`), and else beside the edges of the solid
described. A region that no deleted face passes through is as `s` has it. One that a deleted face does pass through is
solid or empty as the edges of the faces left have it, or, where they do not tell, those of the deleted face. Where that leaves
it open, it goes with the region across a surface that has no face there.

Where faces are deleted, the solid described has a face between two regions only where the faces left have one, and has it where they do,
unless a deleted face passes through one of the two. Where that cannot be, as where a face would be bared that was wholly
covered, it is refused.

The solid described is shown to have the points of `s` in every region that no deleted face passes through (`alike`, `matched`), and is
refused otherwise. It comes with its boundary and with the other regions, each as the sides of a part (`prim`), and is no more
exact than `s`, than `b` and than what shows it. -/
def fromFaces (s : Solid) (b : Brep) (gone : List Nat := []) (all : Bool := false) :
    Res (Solid × Brep × List (List (Surf × Bool))) := do
  let cuts := s.cutsOf b gone all
  let turned := fun (i : Nat) => ((cuts.lookup i).bind fun t => (b.surfs[i]?).bind (·.same t)) == some true
  let sides := fun (l : Cell) => l.filterMap fun (i, within) => (cuts.lookup i).map (·, !within)
  let cellOf := fun (x : Sight) => cuts.mapM fun (i, f) => (x.side f).map (i, ·)
  let stays := fun (x : Sight) => !gone.contains x.face.1
  let (edges, whole) := b.sights (cuts.map (·.2))
  let seen := fun (l : List Sight) => (l.filter stays).filterMap fun x => (cellOf x).map (·, x.inside)
  let (by_, free) := edges.partition fun (e, _) => e.uses.any fun u => gone.contains u.surf
  let sure := (free.flatMap (seen ·.2) ++ seen whole).eraseDups
  -- Next to a deleted face, what is seen may belong only to what that face bounded. It decides a region only
  -- where nothing else does, and only where all of it agrees.
  let rest := (by_.flatMap (seen ·.2)).eraseDups
  let rest := rest.filter fun (l, inside) => !sure.any (·.1 = l) && !rest.contains (l, !inside)
  -- The regions that a deleted face is seen to pass through, with that face: `s` has points in them, and has not all.
  let past := ((by_.flatMap (·.2) ++ whole).filter (!stays ·)).filterMap fun x => (cellOf x).map (x.face, ·, x.inside)
  let past := past.eraseDups
  let past := (past.filter fun (f, l, inside) => inside && past.contains (f, l, false)).map fun (f, l, _) => (f, l)
  let looks := fun (i : Nat) (out : Bool) => b.faceSides.contains (i, out != turned i)
  let holds := fun (part l : Cell) => part.all l.contains
  let build := fun (seen : List (Cell × Bool)) => show Res Solid from do
    let cells := (seen.filter (·.2)).map (·.1)
    let outs := (seen.filter (!·.2)).map (·.1)
    if cells.any outs.contains then refuse .unclosed "the faces left do not close; the faces next to a deleted one have to meet when they are extended"
    -- Beyond a surface that has no face facing that way, what is next to the solid is solid too, and that surface
    -- does not bound the part, provided nothing outside the solid would then fall inside it.
    let parts := cells.foldl (init := ([] : List Cell)) fun acc l =>
      let part := l.foldl (init := l) fun part side =>
        let more := part.erase side
        if looks side.1 side.2 || outs.any (holds more) then part else more
      if acc.any (holds · part) then acc else part :: acc.filter (!holds part ·)
    if parts.isEmpty then refuse .invalid "no face is left; keep the faces that bound the solid"
    return unions (← parts.mapM fun l => boxed (sides l))
  let (tab, rule) := s.number none []
  -- Whether `s` has the point of a sight.
  let has := fun (x : Sight) =>
    let within := (tab.map fun (t, _) => x.side t).toArray
    Brep.tell (fun i => (within[i]?).join) rule
  -- How exact it is that a deleted face passes through a region, where one does. Two points of the region, one in `s` and
  -- one not, show it however they were found.
  let passes := fun (l : Cell) (here : Bool) => show Res (Option Exactness) from do
    if s.alike (if here then everything else nothing) ((sides l).map fun (f, flip) => [(f, !flip)]) then return none
    let part ← Brep.makeUnbounded (s.bare ∩ prim (sides l) none)
    let met := part.sided.any fun f => gone.any fun i => (b.surfs[i]?).any fun t => (t.same f.1).isSome
    if part.exactness == .exact then return if met then some .exact else none
    let (edges, whole) := part.sights (cuts.map (·.2))
    let two := ((edges.flatMap (·.2) ++ whole).filter (cellOf · == some l)).filterMap has
    return if two.contains true && two.contains false then some .exact else if met then some part.exactness else none
  -- `left` is what is seen, and `open_` the regions that are not told by `s`, since a deleted face passes through.
  let flat := s.surfsOf.all (· matches .plane ..)
  let rec look : Nat → List (Cell × Bool) → List Cell → Exactness → Res (Solid × Brep × List Cell × Exactness)
    | 0, _, _, _ => refuse .undecided "the regions between the faces left are too many to look at"
    | n + 1, left, open_, mark => do
      let made ← build left
      let fresh ← if flat then match s.unlike made (open_.map sides) with
          | .ok _ => return (made, ← Brep.makeUnbounded made, open_, mark)
          | .error side => do
            let some x := side.bind fun side => do
                let x : Sight := { face := (0, true), inside := false, side }
                return (← cellOf x, ← has x) | refuse .undecided "a region between the faces left is not told to be solid or empty"
            pure [x]
        else do
          let c ← Brep.makeUnbounded made
          let (edges, whole) := c.sights (cuts.map (·.2))
          let fresh := ((edges.flatMap (·.2) ++ whole).filterMap fun x => do
            let l ← cellOf x
            let here ← has x
            if here == x.inside || (left.lookup l).isSome then none else some (l, here)).eraseDups
          if fresh.isEmpty then return (made, c, open_, mark.min c.exactness)
          pure fresh
      if fresh.any fun (l, _) => (left.lookup l).isSome then refuse .undecided "a region between the faces left is not told to be solid or empty"
      let more ← fresh.mapM fun (l, here) => do
        let some mark ← (if gone.isEmpty then pure none else passes l here) | return (l, here, none)
        let faces := (past.filter (·.2 = l)).map (·.1)
        match ((past.filter (faces.contains ·.1)).filterMap (left.lookup ·.2)).eraseDups with
        | [] => return (l, !here, some mark)
        | [x] => return (l, x, some mark)
        | _ => refuse .undecided "whether a region that a deleted face passes through becomes solid is not told"
      look n (left ++ more.map fun (l, x, _) => (l, x)) (open_ ++ more.filterMap fun (l, _, m) => m.map fun _ => l)
        (more.foldl (fun m (_, _, k) => m.min (k.getD .exact)) mark)
  let (made, c, open_, mark) ← look ((b.edges.length + 1) * (cuts.length + 1)) (sure ++ rest) (past.map (·.2)).eraseDups .exact
  -- A surface without a face does not end one. So the regions here are those between the faces' surfaces.
  let faced := s.cutsOf b gone false
  if !gone.isEmpty && !wallsKept (b.wallsOn faced gone) (c.wallsOn faced) (open_.map (·.filter fun (i, _) => (faced.lookup i).isSome)) then
    refuse .undecided "the faces left can be extended to bound more than one solid; delete the faces next to them too, or cut the part away"
  let open_ := if gone.isEmpty then [] else open_
  let shown : Res Exactness := if s.alike made (open_.map sides) then .ok mark else
    if flat then refuse .undecided "a region between the faces left is not told to be solid or empty" else
      do return mark.min (← s.matched made cuts open_)
  let mark := (s.exactness.min b.exactness).min (← shown)
  return (made.withMark mark, { c with exactness := c.exactness.min mark }, open_.map sides)

/-- `s.swept b moves` is the solid `s`, with the boundary `b`, after its faces have moved as `moves` says, each from the first surface to
the second, as a list of recipes that then have to agree. What a face passes over on its way takes the solid's side of the face, or the
side without it, whatever was there. A face passes over what is between the two surfaces, on the sides of the
surfaces next to the face on which it is itself, seen beside its edges, and where one of these only touches the face, no further than
straight up from the edge there. The recipes are no more exact than `s` and `b`. It is `none` where a surface next to a moved face moves
too. Nothing but the boundary of `s` counts, not how its recipe is written. -/
def swept (s : Solid) (b : Brep) (moves : List (Surf × Surf)) : Option (List Solid) := do
  let passed ← (b.faceSides.filter fun (i, _) => (went b moves i).isSome).mapM (over s b moves)
  let less := passed.flatMap (·.1)
  let more := passed.flatMap (·.2)
  let cut := fun (s : Solid) => less.foldl diff s
  let add := fun (s : Solid) => more.foldl union s
  return [add (cut s.bare), cut (add s.bare)].map (·.withMark (s.exactness.min b.exactness))
where
  /-- The surface with the number `i` in `b`, and the one that it moves to, if it moves. -/
  went (b : Brep) (moves : List (Surf × Surf)) (i : Nat) : Option (Surf × Surf) := do
    let f ← b.surfs[i]?
    (moves.find? fun (u, _) => u = f).map (f, ·.2)
  /-- What the face `(i, out)` passes over, on the solid's side of it and on the other. -/
  over (s : Solid) (b : Brep) (moves : List (Surf × Surf)) : Nat × Bool → Option (List Solid × List Solid) := fun (i, out) => do
    let (f, to) ← went b moves i
    let own := fun (f : Surf) => s.surfsOf.find? fun t => (f.same t).isSome
    let round := b.edges.filter (·.uses.any fun u => (u.surf, u.out) = (i, out))
    let beside := (round.flatMap (·.uses.map (·.surf))).filter (· ≠ i)
    if beside.any fun j => (went b moves j).isSome then none
    let beside ← beside.eraseDups.mapM fun j => (b.surfs[j]?).bind own
    let ends ← brims s b i f round
    let (edges, whole) := b.sights b.surfs
    let seen := (edges.flatMap (·.2) ++ whole).filter (·.face = (i, out))
    let spots ← seen.mapM fun x => (beside ++ ends).mapM fun g => (x.side g).map (g, !·)
    let from_ ← own f
    let turned ← f.same from_
    -- What is inside `f` and outside `to`, or the other way round.
    let between := fun (within : Bool) => (@List.eraseDups _ instBEqOfDecidableEq spots).map fun l => prim ((from_, turned == within) :: (to, within) :: l) none
    -- Between planes, a part is convex, and so it is all above the face. Else that is seen to.
    if !(from_ :: to :: beside).all (· matches .plane ..) && !(between out ++ between !out).all (starts s f out) then none
    return (between out, between !out)
  /-- A surface that only touches the face on `f`, numbered `i`, at one of its edges `round` does not end there what the face passes over.
  These are across the face there, and do. -/
  brims (s : Solid) (b : Brep) (i : Nat) (f : Surf) (round : List Edge) : Option (List Surf) :=
    let touches := fun (e : Edge) (g : Surf) => ((f.grad e.mark).cross (g.grad e.mark)).isZero
    if s.surfsOf.all (· matches .plane ..) then some [] else
      (round.filter fun e => e.uses.any fun u => u.surf ≠ i && (b.surfs[u.surf]?).any (touches e)).mapM (across f)
  /-- Whether each piece of the part `q` starts from a face of `s` on the surface `f`, with `s` inside `f` there as `out` says, and
  from nothing else. The surfaces around `q` may have it in several pieces, as those of a hole through one wall of a pipe have one in
  the other wall. -/
  starts (s : Solid) (f : Surf) (out : Bool) (q : Solid) : Bool := (show Res Bool from do
    let c ← Brep.makeUnbounded q
    let on := fun (i : Nat) => (c.surfs[i]?).any fun g => (g.same f).isSome
    if !c.whole.isEmpty || !(← shellsOf c).all (·.any fun i => (c.edges[i]?).any (·.uses.any (on ·.surf))) then return false
    let (tab, rule) := s.number none []
    return ((c.sights (tab.map (·.1))).1.flatMap (·.2) |>.filter (on ·.face.1)).all fun x =>
      let within := (tab.map fun (t, _) => x.side t).toArray
      let here := Brep.tell (fun i => (within[i]?).join) rule
      here.isSome && here == (x.side f).map (· == out)).toOption.getD false
  /-- A surface that meets the surface `f` at right angles along the edge `e`, a line or a circle. -/
  across (f : Surf) (e : Edge) : Option Surf := match e.curve with
    | .line p v => let n := v.cross (f.grad p); some (.plane n (n.dot p))
    | .circle c a _ _ r2 => if ((f.grad e.mark).cross a).isZero then some (.cyl c a r2) else
      if ((f.grad e.mark).dot a).isZero then some (.plane a (a.dot c)) else none
    | _ => none

/-- `s.edited change` is the solid `s` with each face's surface replaced by `change`, which is asked about the surface as
it faces out of the solid. Where `change` gives `none`, the face is deleted, and the faces next to it are extended until
they meet. A surface moves with all its faces, and is refused where `change` would part them (`changedOn`).

Where faces move and none is deleted, only the boundary of `s` says what the result is, and not how its recipe is written. Either every face,
edge and corner is kept, on the surfaces that they move to (`Brep.moves`), in each shell of the boundary (`edited.still`). Or a face passes
another, and then the result is `s` with what the moved faces pass over taken away or added (`swept`). Else the edit is refused. Where `change` gives
every surface back, the result is `s`.

One kind of move gives a wrong solid, and it can be marked `exact`: a hole moved from one part of a solid to another, where the parts
hang together and have walls on the same surfaces. An example is a bore through one of two half pipes with a ring between them, moved to the
height of the other half. It is closed in the first half and appears in the wall of the other, though that is on the other side of the axis. The
edit should be refused, or cut nothing there (`edited.still` says why it is not). After such a move, ask `Solid.holds` about the places
where the hole was, where it should be, and in the walls on the same surfaces.

Faces that are deleted go first: the faces left say which regions of space between their surfaces are solid, and only a region that
a deleted face passes through may become solid or empty by that (`fromFaces`). Faces may move besides only where that keeps the
shape of what is left (`edited.kept`).

The result must be bounded by the remaining faces, each with the solid on the same side as before, and by no others. Otherwise it is
refused. Each face of the result carries the tags that it had in `s`, moved or not, and faces that `change`
puts on one surface keep only those that all of them had; the result without its notes is that of `s` without its
notes. It is no more exact than the boundary of `s`, nor than the boundaries it is checked by (`Solid.withMark`). -/
def edited (s : Solid) (change : Surf → Res (Option Surf)) : Res Solid := Res.asked "edited" "an edit of faces" do
  let b ← Brep.make s
  let changed ← changedOn b change
  let gone := goneOf b changed
  let moves := movesOf b changed
  if gone.isEmpty && moves.isEmpty then return s.withMark b.exactness
  let made ← if gone.isEmpty then replaced s b moves else do
    let left := b.sided.zip b.faceSides |>.filterMap fun (f, i, _) => if gone.contains i then none else some f
    let shorn := fun (all : Bool) => do
      let (t, c, _) ← s.fromFaces b gone all
      if !bounds c left then refuse .unclosed "the faces left do not bound a solid; the faces next to a deleted one have to meet when they are extended"
      return (t, c)
    -- Where the faces' own surfaces do not separate the solid's parts, all the surfaces it was built from do.
    let (t, c) ← match shorn false with
      | .ok x => pure x
      | .error _ => shorn true
    if moves.isEmpty then pure t else kept t c moves
  let told := fun () => goneTo changed (b.faceSides.map (·.1)) (b.tagsOn s.surfTags)
  return (made.renamed s told).withMark b.exactness
where
  notSaid : String := "a moved face passes another, and what becomes of the solid there is not told by its faces; move it less far, or not past that face"
  /-- The numbers of the surfaces of the boundary `b` whose faces an edit deletes. -/
  goneOf (b : Brep) (changed : List (Option Surf)) : List Nat :=
    ((b.faceSides.map (·.1)).filter fun i => changed[i]? matches some none).eraseDups
  /-- Each surface of the boundary `b` that an edit changes, with the one it becomes. -/
  movesOf (b : Brep) (changed : List (Option Surf)) : List (Surf × Surf) :=
    (b.surfs.zip changed).filterMap fun (f, t) => t.bind fun t => if t = f || f.same t == some false then none else some (f, t)
  /-- Whether the faces of the boundary `c` are those of `left`. -/
  bounds (c : Brep) (left : List (Surf × Bool)) : Bool :=
    c.sided.all (left.any <| facesAs ·) && left.all (c.sided.any <| facesAs ·)
  /-- The recipe `s` with the surfaces `moves` replaced, where its faces are `left` then, and its boundary. -/
  swapped (s : Solid) (moves : List (Surf × Surf)) (left : List (Surf × Bool)) : Res (Solid × Brep) := do
    let t ← replacing moves s
    let c ← Brep.makeUnbounded t
    if !bounds c left then refuse .unclosed "the faces left do not bound a solid; the faces next to a moved one have to meet when they are extended, and none may vanish or appear"
    return (t.withMark c.exactness, c)
  /-- Where `moves` takes a face, given as its surface and whether the solid is inside that. -/
  movedTo (moves : List (Surf × Surf)) (f : Surf × Bool) : Surf × Bool :=
    (moves.findSome? fun (u, t) => (u.same f.1).map fun turned => (t, f.2 != turned)).getD f
  /-- Whether the boundaries `l` are, each once and in any order, the boundaries `old`, moved (`Brep.moves`). -/
  paired (move : Surf × Bool → Option (Surf × Bool)) : (old l : List Brep) → Bool
    | [], l => l.isEmpty
    | p :: old, l => match l.findIdx? (p.moves · move) with
      | some i => paired move old (l.eraseIdx i)
      | none => false
  /-- The solid that `swapped` gives, where every face, edge and corner of its boundary is one of `b`, moved (`Brep.moves`), and so are those of
  each shell of it (`shellsOf`) for one shell of `b`: a hole does not go from one part of a solid to another that lies on the same surfaces.

  Faces, edges and corners are told by their surfaces, and not by their places. So this does not tell a hole that goes to another place on
  the same surfaces of the same shell, as from one half of a pipe to the other, where these hang together. -/
  still (b : Brep) (moves : List (Surf × Surf)) (made : Solid × Brep) : Res Solid := do
    if !b.moves made.2 (some <| movedTo moves ·) then refuse .undecided notSaid
    let old := (← shellsOf b).map b.shell
    let new := (← shellsOf made.2).map made.2.shell
    if !paired (some <| movedTo moves ·) old new then refuse .undecided notSaid
    return made.1
  /-- The solid `u`, with the boundary `b`, with the surfaces `moves` replaced, where that keeps the shape of the boundary. -/
  kept (u : Solid) (b : Brep) (moves : List (Surf × Surf)) : Res Solid := do
    still b moves (← swapped u moves (b.sided.map (movedTo moves)))
  /-- How exact it is that the solid `t` is each of the recipes `l`, or why that is not shown. -/
  agrees (l : List Solid) (t : Solid) : Res Exactness := do
    if l.all fun u => u.no.isNone && u.alike t then return .exact
    if l.all (·.surfsOf.all (· matches .plane ..)) then refuse .undecided notSaid
    l.foldlM (fun m u => return m.min (← u.matched t [] [])) .exact
  /-- The solid `s`, with the boundary `b`, with what its faces passed over taken away or added (`swept`), written as the recipe `direct` where
  that is the same. -/
  passed (s : Solid) (b : Brep) (moves : List (Surf × Surf)) (direct : Option Solid) : Res Solid :=
    match s.swept b moves with
    | some (u :: l) => match direct.bind fun t => (agrees (u :: l) t).toOption.map (t, ·) with
      | some (t, m) => .ok (t.withMark (u.exactness.min m))
      | none => do
        let c ← Brep.makeUnbounded u
        if !bounds c (b.sided.map (movedTo moves)) then refuse .undecided notSaid
        let m ← agrees (u :: l) u
        return u.withMark (c.exactness.min m)
    | _ => refuse .undecided notSaid
  /-- What the faces of `s`, with the boundary `b`, describe, with the surfaces `moves` replaced and the shape kept. -/
  described (s : Solid) (b : Brep) (moves : List (Surf × Surf)) (all : Bool) : Res Solid := do
    let (u, _) ← s.fromFaces b [] all
    kept u b moves
  /-- The solid `s`, with the boundary `b`, with the surfaces `moves` replaced. That is its recipe with these replaced, where the shape is
  kept (`still`). Else it is `s` with what its faces passed over taken away or added (`passed`), or what its
  faces describe, with the shape kept (`described`). -/
  replaced (s : Solid) (b : Brep) (moves : List (Surf × Surf)) : Res Solid :=
    let direct := swapped s moves (b.sided.map (movedTo moves))
    match direct.bind (still b moves) with
    | .ok t => .ok t
    | .error why => match passed s b moves (direct.toOption.map (·.1)) with
      | .ok t => .ok t
      | .error _ => match described s b moves false with
        | .ok t => .ok t
        | .error _ => match described s b moves true with
          | .ok t => .ok t
          | .error _ => .error why

/-! ### Sides drafted -/

/-- `s.drafted pick pull level cos sin` drafts the sides that `pick` selects, asked about each face as it faces out of the
solid (`Surf.facingOut`), by the angle with cosine `cos` and sine
`sin`, about their intersection with the plane `pull · x = level`, where `pull` is a unit vector. The sides tilt
inward as they rise along `pull`.

A surface is tilted as a whole, wherever it appears in the recipe, according to which side of it the solid's own face
has the solid on. So the result is the same however the recipe is written. A side that leans keeps its names. Where it
comes to lie on the surface of another face, the two cannot be told apart, and that surface keeps only the names that
both had. What it makes is no more exact than the boundary of `s` it reads (`Solid.withMark`). -/
def drafted (s : Solid) (pick : Surf → Bool) (pull : P3) (level cos sin : Surd) : Res Solid :=
    Res.asked "drafted" "a draft" do
  let b ← Brep.make s
  let faces := (b.edges.flatMap fun e => e.uses.map fun u => (u.surf, u.out)) ++ b.whole
  if let some why := Solid.missed b.faced pick then throwThe Refusal why
  let picked := b.surfs.zipIdx.filterMap fun (t, i) =>
    let outs := faces.filterMap fun (j, out) => if i = j then some out else none
    if outs.any fun out => pick (t.facingOut out) then some (t, outs) else none
  let leant ← picked.filterMapM fun (t, outs) => do
    let some out := outs.head? | return none
    if outs.any (· != out) then refuse .invalid "a surface picked has the solid on either side of it, so there is no one way to tilt it; pick fewer faces"
    return some (t, ← lean t (if out then sin else -sin))
  let made ← replacing leant s
  -- A surface without a face keeps its names where no face comes to lie on it: a side that leans away can bare it.
  let new := fun () =>
    let (faced, hidden) := (gathered s.surfTags).partition fun (t, _) => t.among b.shown
    let faced := faced.map fun (t, tags) => (goesTo leant t, tags)
    faced ++ (hidden.map fun (t, tags) => (goesTo leant t, tags)).filter fun (t, _) => !t.among (faced.map (·.1))
  return (made.renamed s new).withMark b.exactness
where
  /-- `lean s sin` is the surface `s` tilted inward as it rises, with the solid inside it. -/
  lean (s : Surf) (sin : Surd) : Res Surf := do
    match s with
    | .plane n d =>
      let len ← rootOf "a side's normal" (n.dot n)
      let n := n.smul len.inv
      if !(n.dot pull).isZero then refuse .invalid s!"{s.told}, which is picked, does not stand along the pull {pull}; pick only sides that do"
      -- The point `p` is where it meets the neutral plane, with `n · x = d` and `pull · x = level`.
      let p := n.smul (d / len) + pull.smul level
      let m := n.smul cos + pull.smul sin
      return .plane m (m.dot p)
    | .cyl c a r2 =>
      if !a.parallel pull then refuse .invalid s!"{s.told}, which is picked, does not stand along the pull {pull}; pick only sides that do"
      let r ← rootOf "a cylinder's radius" r2
      let tan := sin / cos
      let o := c + pull.smul (level - pull.dot c)
      return .cone (o + pull.smul (r / tan)) (if tan.sign > 0 then -pull else pull) (tan * tan)
    | _ => refuse .unsupported s!"{s.told}, which is picked, is no plane and no cylinder, and its draft is not done"

/-- `s.draftedBy pick pull level a` is `s.drafted pick pull level` by the angle `a`, no more exact than `a`. -/
def draftedBy (s : Solid) (pick : Surf → Bool) (pull : P3) (level : Surd) (a : Angle) : Res Solid := do
  return (← (s.drafted pick pull level a.cos a.sin).calledAs "draftedBy" "drafted").withMark a.mark

end LeanKernel.Solid
