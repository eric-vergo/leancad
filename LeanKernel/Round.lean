import LeanKernel.Edit

/-!
# Fillets that meet other fillets

In this file we fillet edges whose fillets meet other fillets: across a face too narrow for the ball, at a vertex whose
third edge is left sharp, and with different radii at once.

A face whose two edges are both filleted, and on which the two fillets would overlap, leaves no room for the ball. The
ball then rolls directly from the face on one side to the face on the other, as if they were extended until they meet.
Where two fillets end at a vertex and the third edge there stays sharp, each fillet is extended past the vertex, and
the part beyond both is mitred.

## Main definitions

* `LeanKernel.Solid.Rounding.over`: the edge that the ball rolls along across a face with no room for it.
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
  let none_ : Refusal := ⟨.invalid, "a round with no room between its faces", []⟩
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
  let along := match c.ends with
    | some (x, y) => [x, y].all fun t => decide ((t.on.dot (middle - t.at_)).sign ≤ 0)
    | none => true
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

/-- Whether two lists have the same members, in whatever order. -/
def sameMembers {α : Type} [BEq α] (l l' : List α) : Bool := l.all l'.contains && l'.all l.contains

/-- `alike c d` is whether the edges `c` and `d`, which run side by side, start and stop together: at one height along
them, or at the same faces. -/
def Corner.alike (c d : Corner) : Bool :=
  let stops := fun (t u : Stop) => t.on.parallel u.on && decide ((t.on.dot u.on).sign > 0) &&
    sameMembers t.faces u.faces && sameMembers t.beside u.beside && (!t.faces.isEmpty || (t.on.dot (t.at_ - u.at_)).isZero)
  match c.ends, d.ends with
  | none, none => true
  | some (x, y), some (u, v) => (stops x u && stops y v) || (stops x v && stops y u)
  | _, _ => false

/-- `c.joined solid s p q` is whether the flat face with the cross-section `s` runs from `p` to `q` without a gap, at some
place along the edge `c`. Each piece into which the surfaces of `solid` cut the way from `p` to `q` is tested at its
middle: the solid must not be shown to be missing under it, nor to go on above it. -/
def Corner.joined (c : Corner) (solid : Solid) (s : Side) (p q : P2) : Bool :=
  let (o, i, n) := c.frame
  let way := fun (x : P2) => i.smul x.1 + n.smul x.2
  let none_ := vec 0 0 0
  (c.spans solid (o + way ((p.1 + q.1) * Surd.ofRat (1 / 2), (p.2 + q.2) * Surd.ofRat (1 / 2)))).any fun m =>
    let w := way (q.1 - p.1, q.2 - p.2)
    let start := m - w.smul (Surd.ofRat (1 / 2))
    match (surfsOf solid).mapM fun f => (Curve.line start w).meets f with
    | .ok found =>
      let ts := (found.filterMap id).flatten.filterMap fun t => match t with
        | .t t => if (0 : Surd).lt t && t.lt 1 then some t else none
        | _ => none
      let cuts := 0 :: ((ts.foldl (fun acc t => if acc.any (· == t) then acc else t :: acc) []).mergeSort fun a b => a.le b) ++ [1]
      (cuts.zip (cuts.drop 1)).all fun (a, b) =>
        let x := start + w.smul ((a + b) * Surd.ofRat (1 / 2))
        !solid.without (Surf.along x (way (-s.out.1, -s.out.2)) none_) && !without.within solid (Surf.along x (way s.out) none_)
    | .error _ => false

/-- Let `a` and `b` be two edges with a face between them that has no room for a ball of their one radius. Then
`a.over solid b` is the single edge that the ball rolls along instead, where the faces on either side of that face would
meet. It is refused where the face between is not flat or has a gap in it, where one of the edges starts or stops without
the other, and along an ellipse, since what the round takes is not known there. -/
def Rounding.over (solid : Solid) (a b : Rounding) : Res (Option Rounding) := do
  let c := a.edge
  if a.r != b.r || c.convex != b.edge.convex then return none
  let some d := c.seen b.edge | return none
  let w : P2 := (d.at_.1 - c.at_.1, d.at_.2 - c.at_.2)
  let level := fun (x : P2) => (x.1 * w.2 - x.2 * w.1).isZero
  let shared := fun (s t : Side) =>
    decide ((dot2 s.into w).sign > 0) && decide ((dot2 t.into w).sign < 0) && decide ((dot2 s.out t.out).sign > 0) &&
      s.centre == t.centre && match s.centre with
        | none => level s.into && level t.into
        | some o => apart2 c.at_ o == apart2 d.at_ o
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
  if !c.alike d then no "whose two edges do not start and stop together"
  if !c.joined solid s p q then no "which does not run from one edge to the other"
  let near ← if left p q o < 0 then c.half p q else c.half q p
  return some { edge := { c with at_ := o, first := s'.from_ c.at_ o, second := t'.from_ d.at_ o, uses := (u, v) }
                r := a.r, from_ := (p', q'), near := a.near ++ b.near ++ near.toList }

/-- `past solid k l` is the edges `l` of `solid`, with those that have a face with no room between them merged. -/
def past (solid : Solid) : Nat → List Rounding → Res (List Rounding)
  | 0, l => return l
  | k + 1, l => do
    let found ← (Brep.pairs l.zipIdx).findSomeM? fun (a, b) => (do
      return (← a.1.over solid b.1).map fun c => (c, a.2, b.2) : Res (Option (Rounding × Nat × Nat)))
    match found with
    | none => return l
    | some (c, i, j) => past solid k (c :: (l.zipIdx.filter fun x => x.2 != i && x.2 != j).map (·.1))

/-- `c.run t x y d tags named far` is what a fillet between `x` and `y` of the cross-section, outside the disc `d`,
removes or fills around the end `t` of its edge, extended `far` to both sides. Its face carries the tags `tags`, as
`Corner.apply` gives them. -/
def Corner.run (c : Corner) (t : Stop) (x y : P2) (d : Surf) (tags : List String) (named : List (Surf × List String))
    (far : Surd) : Res Solid := do
  let ends := some ((⟨t.at_ - t.on.smul far, -t.on, [], [], some []⟩ : Stop), (⟨t.at_ + t.on.smul far, t.on, [], [], some []⟩ : Stop))
  match ← Corner.apply { c with convex := false, ends := ends } (unions []) x y (some d) (tags := tags) (named := named) with
  -- We take the piece on its own, without what it was added to.
  | .union _ piece => return piece
  | s => return s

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

/-- `s.rounded radius` fillets the edges of `s`, each to the radius given for its midpoint, if there is one. The fillets
also cross a flat face with no room for the ball, and take or fill nothing past it (`Rounding.over`). A radius with which
a fillet reaches one of its two faces nowhere is refused, whatever the other fillets take away (`Corner.fits`). A vertex
of three alike edges gets a sphere, and at a vertex of two the fillets are mitred. Where fillets that cross a face meet,
they meet at no vertex of `s`, and three of them can meet in a mitre. Each fillet's face carries the tags that both faces
of its edge carry, those beyond the faces it crosses, and a sphere's those that every face at its vertex carries. What it
makes is no more exact than the boundary of `s` it reads (`Solid.withMark`). -/
def rounded (s : Solid) (radius : P3 → Option Surd) : Res Solid := do
  let brep ← Brep.make s
  let named := s.surfTags
  let l ← corners' brep (fun p => (radius p).isSome) fun _ => false
  let l : List Rounding := l.filterMap fun c =>
    let (o, i, n) := c.frame
    (radius (o + i.smul c.at_.1 + n.smul c.at_.2)).map fun r => { edge := c, r }
  let nearer := fun (near : List (Surf × Bool)) (x : Solid) => if near.isEmpty then x else x ∩ prim near none
  let l ← (← past s l.length l).mapM fun a => do
    let c := a.edge
    let (o, x, y) ← touching c.at_ c.first c.second a.r c.convex
    let d ← c.disc o a.r
    -- We take what it removes or fills on its own, without what it was added to.
    let piece := match ← Corner.apply { c with convex := false } (unions []) x y (some d) (tags := c.tagsIn brep named) (named := named) with
      | .union _ piece => some (nearer a.near piece)
      | _ => none
    return (a, x, y, d, piece)
  let put := fun (k : Bool) (s x : Solid) => if k then s \ x else s ∪ x
  let placed := fun (s : Solid) (a : Rounding) (piece : Option Solid) => (piece.map (put a.edge.convex s)).getD s
  -- Each round is tested on the solid with that round alone, since another may take the same place or cut further.
  for (a, x, y, _, piece) in l do a.edge.fits s (placed s a piece) x y
  let s := l.foldl (init := s) fun s (a, _, _, _, piece) => placed s a piece
  let most := fun (a b : Surd) => if (a - b).sign > 0 then a else b
  let tips : List Tip := l.flatMap fun (a, x, y, d, _) =>
    let c := a.edge
    match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (u, v), none, none, none =>
      let (_, i, n) := c.frame
      let way := fun (v : P2) => i.smul v.1 + n.smul v.2
      let tags := c.tagsIn brep named
      [u, v].map fun t => ⟨t.at_ + way c.at_, t.on, [way c.first.out, way c.second.out], c.convex, a.r,
        most (apart2 x c.at_) (apart2 y c.at_), fun far => return nearer a.near (← c.run t x y d tags named far), tags, a.near⟩
    | _, _, _, _ => []
  let places := tips.foldl (fun acc t => if acc.contains t.at_ then acc else t.at_ :: acc) ([] : List P3)
  let made ← places.foldlM (init := s) fun s p => do
    let here := tips.filter fun t => t.at_ == p
    match here with
    | [a, b] =>
      let across := a.on.cross b.on
      if a.convex != b.convex || across.isZero || !(a.out.any fun n => b.out.contains n) then return s
      -- Both fillets lie within this distance along either edge, which we get from the squared sine of the angle
      -- between the edges.
      let sin2 := across.dot across / (a.on.dot a.on * b.on.dot b.on)
      let far := fun (t : Tip) => Surd.ofRat (Iv.sqrtHi (up (4 * most a.reach b.reach / (sin2 * sin2 * t.on.dot t.on))))
      let x ← a.run (far a)
      let y ← b.run (far b)
      return put a.convex s (x ∩ y)
    | [a, b, c] =>
      if a.convex != b.convex || a.convex != c.convex || a.r != b.r || a.r != c.r then return s
      let faces := (here.flatMap (·.out)).foldl (fun acc n => if acc.contains n then acc else n :: acc) ([] : List P3)
      match cornered p a.r a.convex faces (here.map (·.on)) with
      | some x => return put a.convex s (nearer (here.flatMap (·.near)) (x.withTagsIn (sharedOf (here.map (·.tags))) named))
      | none => return s
    | _ => return s
  return made.withMark brep.exactness

end LeanKernel.Solid
