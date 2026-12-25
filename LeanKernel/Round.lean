import LeanKernel.Edit

/-!
# Fillets that meet other fillets

In this file we fillet edges whose fillets meet other fillets: across a face too narrow for the ball, at a vertex whose
third edge is left sharp, and with different radii at once.

A face whose two edges are both filleted, and on which the two fillets would overlap, leaves no room for the ball. The
ball then rolls directly from the face on one side to the face on the other, as if they were extended until they meet.
Where two fillets end at a vertex and the third edge there stays sharp, each fillet is extended past the vertex, and
the part beyond both is mitred. No other two rounds are fitted to each other: where a ridge's and a hollow's would
need one place on a face, or a ball would run into something on a face, they are refused.

## Main definitions

* `LeanKernel.Solid.Rounding.over`: the edge that the ball rolls along across a face with no room for it.
* `LeanKernel.Solid.apart`: whether the fillets at hollows keep off those at ridges.
* `LeanKernel.Solid.rounded`: a solid with some of its edges filleted.

## Tags

fillet, rolling ball, mitre, vertex
-/
namespace LeanKernel.Solid
open LeanKernel

/-- The squared distance between two points of a cross-section. -/
def apart2 (a b : P2) : Surd := dot2 (a.1 - b.1, a.2 - b.2) (a.1 - b.1, a.2 - b.2)

/-- `Side.meet p s q t` is where the sides `s` and `t` of a cross-section meet, each extended backwards past the edge
it starts at. The side `s` starts at `p`, and `t` starts at `q`. -/
def Side.meet (p : P2) (s : Side) (q : P2) (t : Side) : Res P2 := do
  let none_ : Refusal := { kind := .invalid, why := "there is no room for it between the faces beside its edge; take a smaller radius" }
  -- `on a v c b` is the point nearer to `p` where the line through `a` along `v` is as far from `c` as `b` is.
  let on := fun (a v c b : P2) => (do
    let w : P2 := (a.1 - c.1, a.2 - c.2)
    let l ← Curve.roots (dot2 v v) (2 * dot2 w v) (dot2 w w - apart2 b c)
    match l.map (add2 a v) with
    | x :: rest => return rest.foldl (fun x y => if (apart2 y p - apart2 x p).sign < 0 then y else x) x
    | [] => throwThe Refusal none_ : Res P2)
  let x : P2 ← match s.centre, t.centre with
    | none, none =>
      let k := dot2 s.into t.out
      if k.isZero then throwThe Refusal none_ else pure (add2 p s.into (dot2 (q.1 - p.1, q.2 - p.2) t.out / k))
    | none, some c => on p s.into c q
    | some c, none => on q t.into c p
    | some c, some d =>
      -- The point lies on the radical line of the two circles.
      let n : P2 := (d.1 - c.1, d.2 - c.2)
      let k := (dot2 d d - dot2 c c + apart2 p c - apart2 q d) / 2
      on (add2 c n ((k - dot2 n c) / dot2 n n)) (-n.2, n.1) c p
  let back := fun (p : P2) (s : Side) => decide ((dot2 (x.1 - p.1, x.2 - p.2) s.into).sign < 0)
  if back p s && back q t then return x else throwThe Refusal none_

/-- `s.from_ p x` is the side `s`, which starts at `p`, as it is at another point `x` of it. -/
def Side.from_ (s : Side) (p x : P2) : Side :=
  match s.centre with
  | none => s
  | some c =>
    let w : P2 := (p.1 - c.1, p.2 - c.2); let v : P2 := (x.1 - c.1, x.2 - c.2)
    let k := (dot2 w w).inv
    let cos := dot2 w v * k; let sin := (w.1 * v.2 - w.2 * v.1) * k
    let turn := fun (a : P2) => ((a.1 * cos - a.2 * sin, a.1 * sin + a.2 * cos) : P2)
    { s with into := turn s.into, out := turn s.out }

/-- `c.seen d` is the edge `d`, which runs alongside `c`, with its cross-section in the coordinates of `c`. -/
def Corner.seen (c d : Corner) : Option Corner :=
  let (p, i, n) := c.frame; let (q, j, m) := d.frame
  let middle := q + j.smul d.at_.1 + m.smul d.at_.2
  -- They run side by side where no end of `c` has all of `d` past it, and round one axis where a place of either is
  -- between the ends of the other.
  let places := fun (e : Corner) (m : P3) => m :: ((e.ends.map fun (x, y) => [x.at_, y.at_]).getD [])
  let turns := fun (e : Corner) (p : P3) => match e.axis, e.ends with
    | some (q, k), some (x, y) =>
      let u := x.at_ - q
      let turn := fun (p : P3) => ((p - q).dot u, (p - q).dot (k.cross u))
      turnLt (1, 0) (turn p) && turnLt (turn p) (turn y.at_)
    | _, _ => true
  let along := match c.axis, c.ends with
    | some _, _ => (places d middle).any (turns c) || (places c (p + i.smul c.at_.1 + n.smul c.at_.2)).any (turns d)
    | none, some (x, y) => [x, y].all fun t => (places d middle).any fun p => decide ((t.on.dot (p - t.at_)).sign < 0)
    | none, none => true
  let put := fun (way at_ : P2 → P2) =>
    let side := fun (s : Side) => (⟨way s.into, way s.out, s.centre.map at_⟩ : Side)
    some { d with at_ := at_ d.at_, first := side d.first, second := side d.second }
  if !along then none else
  match c.axis, d.axis with
  | none, none =>
    if !((i.cross n).parallel (j.cross m)) then none else
      let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
      let way := fun (x : P2) => flat (j.smul x.1 + m.smul x.2)
      put way fun x => add2 (flat (q - p)) (way x) 1
  | some (_, a), some (_, b) =>
    if !(a.parallel b && a.parallel (q - p)) then none else
      let k := n.dot m
      put (fun x => (x.1, x.2 * k)) fun x => (x.1, (q - p).dot n + x.2 * k)
  | _, _ => none

/-- An edge to round. Where the round crosses faces with no room for its ball, `edge` is the line where the faces beyond
them would meet, which is no edge of the solid. -/
structure Rounding where
  edge : Corner
  r : Surd
  /-- Where the first side of `edge` and its second start on the solid. -/
  from_ : P2 × P2 := (edge.at_, edge.at_)
  /-- The near sides of the faces that the round crosses. What the round removes or fills lies on those sides: past them
  the solid can have ended, or another part of it stand. -/
  near : List (Surf × Bool) := []

/-- What the faces that end an edge at `t` keep, as `Stop.faces` gives it. An end with none of its own is square to its
edge. -/
def Stop.all (t : Stop) : List (List (Surf × Bool)) :=
  if t.faces.isEmpty then [[(Surf.plane t.on (t.on.dot t.at_), false)]] else t.faces

/-- `t.holds p` is whether `p` lies on the near side of the faces that end an edge at `t`. -/
def Stop.holds (t : Stop) (p : P3) : Bool :=
  let on := fun (x : Surf × Bool) => if x.2 then decide (x.1.side p ≥ 0) else decide (x.1.side p ≤ 0)
  t.all.any (·.all on) && t.beside.all on

/-- `t.with_ u` is the end of a round that crosses from one edge to another beside it, of which `t` and `u` are the ends
there: it stops at the faces at which either of the two edges stops. There is none where one of the edges ends past a
face that ends the other. -/
def Stop.with_ (t u : Stop) : Option Stop :=
  if !(t.on.parallel u.on && decide ((t.on.dot u.on).sign > 0) && t.holds u.at_ && u.holds t.at_) then none else
    let both := fun (l l' : List (Surf × Bool)) => l ++ l'.filter (!l.contains ·)
    let each := fun (l l' : List (List (Surf × Bool))) => l.flatMap fun a => l'.map (both a)
    let faces := if t.faces.isEmpty && u.faces.isEmpty then [] else each t.all u.all
    some { t with faces, beside := both t.beside u.beside, wide := if t.wide.isSome && u.wide.isSome then some faces else none }

/-- `c.stops d goesOn` gives the ends of the round that crosses between the edges `c` and `d`, which run side by side, if they
start and stop together (`Stop.with_`) and the face between them stops there too: `goesOn t u` is whether it goes on past
the ends `t` and `u`, as where two ribs of one height cross. -/
def Corner.stops (c d : Corner) (goesOn : Stop → Stop → Bool) : Option (Option (Stop × Stop)) :=
  let both := fun (t u : Stop) => if goesOn t u then none else t.with_ u
  match c.ends, d.ends with
  | none, none => some none
  | some (x, y), some (u, v) =>
    (do return some (← both x u, ← both y v)) <|> (do return some (← both x v, ← both y u))
  | _, _ => none

/-- `c.joined solid s p q ends` is whether the flat face with the cross-section `s` runs from `p` to `q` without a gap, at
some place along the edge `c` between `ends`, and nothing stands on it at any. Each piece into which the surfaces of
`solid` cut the way from `p` to `q` is tested at its middle: the solid must not be shown to be missing under it, nor to go
on above it. -/
def Corner.joined (c : Corner) (solid : Solid) (s : Side) (p q : P2) (ends : Option (Stop × Stop)) : Bool :=
  let (o, i, n) := c.frame
  let way := fun (x : P2) => i.smul x.1 + n.smul x.2
  let none_ := vec 0 0 0
  let half := Surd.ofRat (1 / 2)
  let w := way (q.1 - p.1, q.2 - p.2)
  -- The middles of the pieces of the way across at a place along the edge, if they are all found.
  let pieces := fun (m : P3) => show Option (List P3) from
    let start := m - w.smul half
    match (surfsOf solid).mapM fun f => (Curve.line start w).meets f with
    | .ok found =>
      let ts := (found.filterMap id).flatten.filterMap fun (t : Curve.At) => match t with
        | .t t => if (0 : Surd).lt t && t.lt 1 then some t else none
        | _ => none
      let cuts := 0 :: ((ts.foldl (fun acc t => if acc.any (· == t) then acc else t :: acc) []).mergeSort fun a b => a.le b) ++ [1]
      some ((cuts.zip (cuts.drop 1)).map fun (a, b) => start + w.smul ((a + b) * half))
    | .error _ => none
  -- One edge can be longer than the other, as where the face between meets another like it at a corner.
  let held := fun (m : P3) => ends.all fun (t, u) => t.holds m && u.holds m
  let places := ((c.spans solid (o + way ((p.1 + q.1) * half, (p.2 + q.2) * half))).filter held).map pieces
  let above := fun (x : P3) => without.within solid (Surf.along x (way s.out) none_)
  (places.any fun l => l.any fun l => l.all fun x => !solid.without (Surf.along x (way (-s.out.1, -s.out.2)) none_)) &&
    places.all fun l => l.all fun l => !l.any above

/-- Let `a` and `b` be two edges with a face between them that has no room for a ball of their one radius. Then
`a.over solid picked b` is the single edge that the ball rolls along instead, where the faces on either side of that face
would meet. The list `picked` is where each edge that is rounded ends, with the direction onward out of it. It is refused
where the face between is not flat, has a gap in it, bears something or goes on past the ends of its edges to others that
are rounded, and along an ellipse, since what the round takes is not known there. -/
def Rounding.over (solid : Solid) (picked : List (P3 × P3)) (a b : Rounding) : Res (Option Rounding) := do
  let c := a.edge
  if a.r != b.r || c.convex != b.edge.convex then return none
  let some d := c.seen b.edge | return none
  let w : P2 := (d.at_.1 - c.at_.1, d.at_.2 - c.at_.2)
  let level := fun (x : P2) => (x.1 * w.2 - x.2 * w.1).isZero
  let shared := fun (s t : Side) =>
    decide ((dot2 s.into w).sign > 0) && decide ((dot2 t.into w).sign < 0) && s.centre == t.centre && match s.centre with
      | none => decide ((dot2 s.out t.out).sign > 0) && level s.into && level t.into
      | some o =>
        -- The two edges of a face that turns by a right angle or more have normals that do not point the same way.
        let inward := fun (s : Side) (p : P2) => decide ((dot2 s.out (o.1 - p.1, o.2 - p.2)).sign > 0)
        apart2 c.at_ o == apart2 d.at_ o && inward s c.at_ == inward t d.at_
  -- Each side with the other one, where each starts on the solid, and the other one's face.
  let sides := fun (c : Corner) (from_ : P2 × P2) =>
    [(c.first, c.second, from_.1, from_.2, c.uses.2), (c.second, c.first, from_.2, from_.1, c.uses.1)]
  let there := fun (x : P2) => ((c.seen { b.edge with at_ := x }).map (·.at_)).getD x
  let all := (sides c a.from_).flatMap fun x => (sides d (there b.from_.1, there b.from_.2)).map fun y => (x, y)
  let some ((s, s', p, p', u), (t, t', q, q', v)) := all.find? fun (x, y) => shared x.1 y.1 | return none
  let (_, x, _) ← touching c.at_ s s' a.r c.convex
  let (_, y, _) ← touching d.at_ t t' a.r d.convex
  if (dot2 (y.1 - x.1, y.2 - x.2) w).sign ≥ 0 then return none
  let o ← Side.meet c.at_ s' d.at_ t'
  let no := fun (why : String) => (refuse .unsupported s!"a round across a face with no room for it, {why}, is not done" : Res Unit)
  if s.centre.isSome then no "which is curved"
  if c.oval.isSome || d.oval.isSome then no "along an ellipse"
  -- An edge that runs on from this one is rounded with it. Another that starts there is not.
  let meets := fun (t : Stop) => picked.any fun (p, on) => p == t.at_ && !on.parallel t.on
  let goesOn := fun (t u : Stop) => if !meets t && !meets u then false else
    let (_, i, n) := c.frame
    let m := (t.at_ + u.at_).smul (Surd.ofRat (1 / 2))
    let out := i.smul s.out.1 + n.smul s.out.2
    -- The face between ends, halfway across, where the first of the faces that end the edges crosses it.
    match (t.all ++ u.all).flatten.mapM fun f => (Curve.line m t.on).meets f.1 with
    | .ok found =>
      let ts := (found.filterMap id).flatten.filterMap fun (t : Curve.At) => match t with
        | .t t => if t.sign < 0 then none else some t
        | _ => none
      match ts with
      | [] => true
      | x :: rest =>
        let m := m + t.on.smul (rest.foldl (fun x y => if (y - x).sign < 0 then y else x) x)
        !solid.without (Surf.along m t.on (-out)) && !without.within solid (Surf.along m t.on out)
    | .error _ => true
  let some ends := c.stops d goesOn | (do no "whose two edges do not start and stop together with it"; return none)
  if !c.joined solid s p q ends then no "which does not run from one edge to the other, or has something standing on it"
  let near ← if Solid.left p q o < 0 then c.half p q else c.half q p
  return some { edge := { c with at_ := o, ends, first := s'.from_ c.at_ o, second := t'.from_ d.at_ o, uses := (u, v) }
                r := a.r, from_ := (p', q'), near := a.near ++ b.near ++ near.toList }

/-- `past solid picked k l` is the edges `l` of `solid`, with those that have a face with no room between them merged. -/
protected def past (solid : Solid) (picked : List (P3 × P3)) : Nat → List Rounding → Res (List Rounding)
  | 0, l => return l
  | k + 1, l => do
    let found ← (Brep.pairs l.zipIdx).findSomeM? fun (a, b) => (do
      return (← a.1.over solid picked b.1).map fun c => (c, a.2, b.2) : Res (Option (Rounding × Nat × Nat)))
    match found with
    | none => return l
    | some (c, i, j) => Solid.past solid picked k (c :: (l.zipIdx.filter fun x => x.2 != i && x.2 != j).map (·.1))

/-- `c.run t x y d far` is what a fillet between `x` and `y` of the cross-section, outside the disc `d`,
removes or fills around the end `t` of its edge, extended `far` to both sides. -/
def Corner.run (c : Corner) (t : Stop) (x y : P2) (d : Surf) (far : Surd) : Res Solid := do
  let stop := fun (p on : P3) => ({ at_ := p, on, faces := [], beside := [] } : Stop)
  let ends := some (stop (t.at_ - t.on.smul far) (-t.on), stop (t.at_ + t.on.smul far) t.on)
  let nothing := unions []
  return (← Corner.piece { c with ends } (nothing, ⟨[], [], [], .exact⟩) x y (some d)).getD nothing

/-- `apart s b ridges hollows` refuses where a fillet at a hollow of `s` would overlap one at a ridge on a face. The solids
`ridges` are what the fillets take away at the ridges, and `hollows` holds each fillet at a hollow and where it starts on
its two faces. What is filled there lies on faces that `ridges` cut back, and is not to reach to where they do. The
boundary of `s` is `b`. -/
def apart (s : Solid) (b : Brep) (ridges : List Solid) (hollows : List (Rounding × P2 × P2)) : Res Unit := do
  if ridges.isEmpty || hollows.isEmpty then return
  let cut ← Brep.make (ridges.foldl (· \ ·) s)
  for (a, x, y) in hollows do
    let c := a.edge
    let no := fun (p : P3) => (refuse .unsupported
      (s!"a ridge's round and a hollow's that need one place on a face, at {p}, are not done in one call: " ++
        "round the one first, and then the other")
      [.point p] : Res Unit)
    -- Each face as `cut` has it, if there is anything left of it where the fillet starts.
    let there := fun (u : Use) (q : P2) => show Res Use from do
      let (o, i, n) := c.frame
      let p := o + i.smul q.1 + n.smul q.2
      let found := cut.edges.findSome? fun e => if (e.curve.at? p).isNone then none else
        e.uses.find? fun w => w.out == u.out && cut.surfs[w.surf]? == b.surfs[u.surf]?
      match found with
      | some w => return { u with surf := w.surf }
      | none => do no p; return u
    let u ← there c.uses.1 a.from_.1
    let v ← there c.uses.2 a.from_.2
    match { c with uses := (u, v) }.beds cut true (made := fun f => !b.surfs.contains f)
        [⟨u, c.first, a.from_.1, x, x, false, false⟩, ⟨v, c.second, a.from_.2, y, y, false, false⟩] with
    | .error e => match e.kind, e.operands with
      | .invalid, [.point p] => no p
      | _, _ => throwThe Refusal e
    | .ok _ => pure ()

/-- One end of a filleted straight edge between planar faces. -/
structure Tip where
  at_ : P3
  /-- `on` is the direction onward out of the edge, and `out` holds the faces' outward normals. -/
  on : P3
  out : List P3
  convex : Bool
  r : Surd
  /-- The squared distance from the edge to where the fillet begins. -/
  reach : Surd
  /-- `run d` is the fillet extended `d` past the end. -/
  run : Surd → Res Solid
  /-- The tags that both faces of the edge carry. -/
  tags : List String := []
  /-- The near sides of the faces that the fillet crosses. -/
  near : List (Surf × Bool) := []

/-- `radiiTold l` says in words the rounds `l`, by their radii. -/
def radiiTold (l : List Rounding) : String :=
  match (l.map (·.r)).eraseDups with
  | [r] => s!"a round of radius {r}"
  | rs => s!"rounds of radius {", ".intercalate (rs.map toString)}"

/-- `s.rounded radius` fillets the edges of `s`, each to the radius given for its midpoint, if there is one. The fillets
also cross a flat face with no room for the ball, and take or fill nothing past it (`Rounding.over`). A ridge's fillet
and a hollow's that would overlap on a face are refused. A radius with which a fillet reaches one of its two faces
nowhere is refused, whatever the other fillets take away (`Corner.fits`). A vertex of three alike edges gets a sphere,
and at a vertex of two the fillets are mitred. Where fillets that cross a face meet, they meet at no vertex of `s`, and
three of them can meet in a mitre. Each fillet's face carries the tags that both faces of its edge carry, those beyond
the faces it crosses, and a sphere's those that every face at its vertex carries. What it makes is no more exact than
the boundary of `s` it reads (`Solid.withMark`). -/
def rounded (s : Solid) (radius : P3 → Option Surd) : Res Solid := Res.asked "rounded" "a round" do
  let brep ← Brep.make s
  let named := s.surfTags
  let l ← corners' brep (fun p => (radius p).isSome) fun _ => false
  let l : List Rounding := l.filterMap fun c =>
    let (o, i, n) := c.frame
    (radius (o + i.smul c.at_.1 + n.smul c.at_.2)).map fun r => { edge := c, r }
  let nearer := fun (near : List (Surf × Bool)) (x : Solid) => if near.isEmpty then x else x ∩ prim near none
  let picked := l.flatMap fun a => match a.edge.ends with
    | some (t, u) => [(t.at_, t.on), (u.at_, u.on)]
    | none => []
  let l ← (← Res.asked "rounded" (radiiTold l) (Solid.past s picked l.length l)).mapM fun a => Res.asked "rounded" (radiiTold [a]) do
    let c := a.edge
    let (o, x, y) ← touching c.at_ c.first c.second a.r c.convex
    let d ← c.disc o a.r
    let piece ← c.piece (s, brep) x y (some d) (near := a.near)
    let piece := piece.map (nearer a.near)
    return (a, x, y, d, piece)
  let put := fun (k : Bool) (s x : Solid) => if k then s \ x else s ∪ x
  let placed := fun (s : Solid) (a : Rounding) (piece : Option Solid) => (piece.map (put a.edge.convex s)).getD s
  -- Each round is tested on the solid with that round alone, since another may take the same place or cut further.
  for (a, x, y, _, piece) in l do
    let c := a.edge
    Res.asked "rounded" (radiiTold [a]) (c.fits s (placed s a piece) x y)
    let l := [⟨c.uses.1, c.first, a.from_.1, x, x, false, false⟩, ⟨c.uses.2, c.second, a.from_.2, y, y, false, false⟩]
    Res.asked "rounded" (radiiTold [a]) (c.beds brep true l)
  let (ridges, hollows) := l.partition (·.1.edge.convex)
  apart s brep (ridges.filterMap fun (_, _, _, _, piece) => piece) (hollows.map fun (a, x, y, _, _) => (a, x, y))
  let rounds := l.foldl (init := s) fun s (a, _, _, _, piece) => placed s a piece
  let most := fun (a b : Surd) => if (a - b).sign > 0 then a else b
  let tips : List Tip := l.flatMap fun (a, x, y, d, _) =>
    let c := a.edge
    match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (u, v), none, none, none =>
      let (_, i, n) := c.frame
      let way := fun (v : P2) => i.smul v.1 + n.smul v.2
      let tags := c.tagsIn brep named
      [u, v].map fun t => ⟨t.at_ + way c.at_, t.on, [way c.first.out, way c.second.out], c.convex, a.r,
        most (apart2 x c.at_) (apart2 y c.at_), fun far => return nearer a.near (← c.run t x y d far), tags, a.near⟩
    | _, _, _, _ => []
  let places := tips.foldl (fun acc t => if acc.contains t.at_ then acc else t.at_ :: acc) ([] : List P3)
  let ends ← places.filterMapM fun p => do
    let here := tips.filter fun t => t.at_ == p
    match here with
    | [a, b] =>
      let across := a.on.cross b.on
      if a.convex != b.convex || across.isZero || !(a.out.any fun n => b.out.contains n) then return none
      -- Both fillets lie within this distance along either edge, which we get from the squared sine of the angle
      -- between the edges.
      let sin2 := across.dot across / (a.on.dot a.on * b.on.dot b.on)
      let far := fun (t : Tip) => Surd.ofRat (Iv.sqrtHi (up (4 * most a.reach b.reach / (sin2 * sin2 * t.on.dot t.on))))
      let x ← a.run (far a)
      let y ← b.run (far b)
      return some (a.convex, x ∩ y, [])
    | [a, b, c] =>
      if a.convex != b.convex || a.convex != c.convex || a.r != b.r || a.r != c.r then return none
      let faces := (here.flatMap (·.out)).foldl (fun acc n => if acc.contains n then acc else n :: acc) ([] : List P3)
      return (cornered p a.r a.convex faces (here.map (·.on))).map fun x =>
        (a.convex, nearer (here.flatMap (·.near)) x, x.ballNames (sharedOf (here.map (·.tags))))
    | _ => return none
  let made := ends.foldl (fun s (k, x, _) => put k s x) rounds
  inOne brep made (l.any (·.1.edge.convex))
  let new := fun () => l.flatMap (fun (a, _, _, d, _) => a.edge.names brep named (.ok (some d))) ++ ends.flatMap (·.2.2)
  return (made.carrying brep.shown s new).withMark brep.exactness

end LeanKernel.Solid
