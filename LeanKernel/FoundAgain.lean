import LeanKernel.Select

/-!
# Faces and edges found again in a changed part

A pick finds faces and edges by their names (`EdgePick`, `FacePick`). After a change of the recipe a name can be gone, although
the face that had it is there as before, or it can be the name of another face. In this file we find the face or the edge itself
again, by where it lies, and write the pick that means it now.

One boundary has one face for all edges on a side of a surface, in however many pieces. So that a face lies on the same side of the
same surface says little: a slot can have cut it in two, or it can be the top of another part of the solid. A face is the same one only
where its outline is the same too, edge for edge, with the face on the same side of each edge. A closed lobe of the same surface, with no
edge of its own, is listed beside the face with the edges as a whole one (`Brep.whole`). The two have the same side of the same surface, so
they are not told apart, and neither is found again.

All of this is decided exactly. In a boundary that is only `approximate` nothing is found again, since the places of its edges have no
known error. Lines and circles are compared as they lie in space, however they are written; other curves are the same only where they
are written alike, so that such an edge can be missed, and is never confused with another one.

What is found is the same face or edge as before. Whether it is the one that a person wants now is not a question that this
file answers.

## Main definitions

* `LeanKernel.Brep.sameSide`: one side of one surface, in two boundaries.
* `LeanKernel.Edge.run`: one stretch of one curve, with the way that it runs.
* `LeanKernel.Edge.again`: one edge of two boundaries, between the same faces.
* `LeanKernel.Brep.sameFace`: one face of two boundaries, with the same outline.
* `LeanKernel.Brep.sharesStrip`: two faces on one side of one surface that have a stretch of outline in common.
* `LeanKernel.Brep.facesAgain`, `LeanKernel.Brep.edgesAgain`: the faces and edges of a boundary in another one, or a refusal.
* `LeanKernel.Brep.facePickAgain`, `LeanKernel.Brep.edgePickAgain`: the pick that means them there.
* `LeanKernel.Brep.facesLeft`, `LeanKernel.Brep.edgesLeft`: what is still there and is no longer what a pick means.

## Tags

face, edge, name, pick, outline, change
-/

namespace LeanKernel

/-- Whether `p` and `q` are one point, however they are written. -/
def P3.isAt (p q : P3) : Bool := (p - q).isZero

/-- `e.run f` is `none` unless the edges `e` and `f` are one stretch of one curve. Then it is whether the curve of `f` runs the
other way than that of `e`. Lines and circles are compared as sets of points, and any other curve as it is written. An edge runs from its
first end to its second one in the way of its curve (`Edge.outs`), so the ends in that order tell the two arcs of a circle apart. -/
def Edge.run (e f : Edge) : Option Bool :=
  let ends := fun (turned : Bool) => match e.ends, f.ends, e.corners, f.corners with
    | none, none, _, _ => true
    | some _, some _, [p, q], [p', q'] => if turned then p.isAt q' && q.isAt p' else p.isAt p' && q.isAt q'
    | _, _, _, _ => false
  match e.curve, f.curve with
  | .line p v, .line q w =>
    if v.along w && ((q - p).cross v).isZero then some (decide ((v.dot w).sign < 0)) |>.filter ends else none
  | .circle c a _ _ r, .circle c' a' _ _ r' =>
    if c.isAt c' && a.along a' && (r - r').isZero then some (decide ((a.dot a').sign < 0)) |>.filter ends else none
  | _, _ => if e.is f then some false else none

namespace Brep

/-- `b.sameSide c i j` is whether the side `i` of a surface of `b` and the side `j` of one of `c` are one side of one surface. A
side is a surface by its place in `Brep.surfs`, and whether a face there points out of it (`Use.out`). The two surfaces can be written
as facing opposite ways. -/
def sameSide (b c : Brep) (i j : Nat × Bool) : Bool :=
  match b.surfs[i.1]?, c.surfs[j.1]? with
  | some s, some t => (s.same t).any fun turned => j.2 == (i.2 != turned)
  | _, _ => false

/-- The side of a surface that a use of an edge is about. -/
def _root_.LeanKernel.Use.side (u : Use) : Nat × Bool := (u.surf, u.out)

/-- `isBeside i e turned v` is whether the edge `e` has the face `i` on the side of the edge that `v` says, for an edge
that runs the other way where `turned` holds. -/
def isBeside (i : Nat × Bool) (e : Edge) (turned : Bool) (v : Use) : Bool :=
  e.uses.any fun u => u.side == i && u.fwd == (v.fwd != turned)

/-- `b.outlineIn c i j` is whether each edge of the face `i` of `b` is one of the face `j` of `c`, with the face on the same side. -/
def outlineIn (b c : Brep) (i j : Nat × Bool) : Bool :=
  b.edges.all fun e => e.uses.all fun u => u.side != i || c.edges.any fun f => (e.run f).any (isBeside j f · u)

/-- `b.sameFace c i j` is whether the face `i` of `b` and the face `j` of `c`, each given as in `Brep.faceSides`, are one face: they
lie on one side of one surface, and each edge of the one is an edge of the other, with the face on the same side. A face that a slot
cuts in two is no longer the same one, and neither is one with a hole more. -/
def sameFace (b c : Brep) (i j : Nat × Bool) : Bool := b.sameSide c i j && b.outlineIn c i j && c.outlineIn b j i

/-- Whether two edges that are straight lie on one line and have a stretch of it in common, which is not only a point, and then
whether they run opposite ways. -/
def _root_.LeanKernel.Edge.overlap (e f : Edge) : Option Bool :=
  match e.curve, f.curve, e.corners, f.corners with
  | .line p v, .line q w, [x, y], [x', y'] =>
    if !(v.along w && ((q - p).cross v).isZero) then none else
    let at_ := fun (z : P3) => (z - p).dot v
    let order := fun (z z' : Surd) => if (z' - z).sign < 0 then (z', z) else (z, z')
    let (l, h) := order (at_ x) (at_ y)
    let (l', h') := order (at_ x') (at_ y')
    if (h - l').sign > 0 && (h' - l).sign > 0 then some (decide ((v.dot w).sign < 0)) else none
  | _, _, _, _ => none

/-- `b.sharesStrip c i j` is whether the face `i` of `b` and the face `j` of `c` lie on one side of one surface and are seen to
have a piece in common, though each can have more: they are one face, or they have a whole edge or a stretch of a straight one in
common, with the face on the same side of it. So a flat face has the same plane and has not been replaced by another one there. That
two faces with no such stretch have no piece in common is not said. -/
def sharesStrip (b c : Brep) (i j : Nat × Bool) : Bool :=
  b.sameFace c i j || b.sameSide c i j && b.edges.any fun e => e.uses.any fun u => u.side == i &&
    c.edges.any fun f => ((e.run f).orElse fun _ => e.overlap f).any (isBeside j f · u)

/-- `b.usesIn c e f turned` is whether each face at the edge `e` of `b` is one at the edge `f` of `c`, by its side of a surface, and
on the same side of the edge. -/
def usesIn (b c : Brep) (e f : Edge) (turned : Bool) : Bool :=
  e.uses.all fun u => f.uses.any fun v => b.sameSide c u.side v.side && v.fwd == (u.fwd != turned)

/-- `b.again c e f` is whether the edge `e` of `b` and the edge `f` of `c` are one edge: one stretch of one curve, between faces on
the same sides of the same surfaces. Those faces can have changed elsewhere. -/
def _root_.LeanKernel.Edge.again (b c : Brep) (e f : Edge) : Bool :=
  (e.run f).any fun turned => b.usesIn c e f turned && c.usesIn b f e turned

/-! ### The search -/

/-- The places in `l` of what `p` holds of. -/
def places {α : Type} (p : α → Bool) (l : List α) : List Nat := (l.zipIdx.filter (p ·.1)).map (·.2)

/-- Whether the places in both boundaries are known well enough to compare them: neither is `approximate`. -/
def comparable (b c : Brep) : Bool := b.exactness != .approximate && c.exactness != .approximate

/-- `foundAt same what old new k` is the place in `new` of the one thing that is the same, by `same`, as that at the place `k` of
`old`. It is refused where there is none or more than one, and where another thing of `old` is the same one too. -/
def foundAt {α : Type} (same : α → α → Bool) (what : String) (old new : List α) (k : Nat) : Res Nat := do
  let some x := old[k]? | refuse .invalid s!"there was no such {what}"
  match places (same x) new with
  | [] => refuse .invalid s!"no {what} of the part is the same as before"
  | [j] =>
    let some y := new[j]? | refuse .invalid s!"there is no such {what}"
    if places (same · y) old == [k] then return j else refuse .invalid s!"several {what}s of before are now one"
  | l => refuse .invalid s!"{l.length} {what}s of the part are the same as before"

/-- `foundAll same what b c old new l` is `foundAt` for each place of `l`, all or none. -/
def foundAll {α : Type} (same : α → α → Bool) (what : String) (b c : Brep) (old new : List α) (l : List Nat) : Res (List Nat) := do
  if !b.comparable c then
    refuse .undecided s!"a boundary of the part is only approximate, so it is not told which {what} is the same as before"
  l.mapM (foundAt same what old new)

/-- `b.facesAgain c l` is the places in `c.faceSides` of the faces of `c` that are the same as those of `b` at the places `l`
(`Brep.sameFace`), one for each. It is refused where one of them is not there, or is not the only one. -/
def facesAgain (b c : Brep) (l : List Nat) : Res (List Nat) := foundAll (b.sameFace c) "face" b c b.faceSides c.faceSides l

/-- `b.facesKept c l` is `facesAgain` with faces that share a strip with the old ones (`Brep.sharesStrip`), though their outline can
have changed. It is for what uses only the plane of a face. The plane is kept and not a place on it: a point that was on the old face can lie
off the new one, so whoever has such a point has to look for it again. -/
def facesKept (b c : Brep) (l : List Nat) : Res (List Nat) := foundAll (b.sharesStrip c) "face" b c b.faceSides c.faceSides l

/-- `b.edgesAgain c l` is the places in `c.edges` of the edges of `c` that are the same as those of `b` at the places `l`
(`Edge.again`), one for each. It is refused where one of them is not there, or is not the only one. -/
def edgesAgain (b c : Brep) (l : List Nat) : Res (List Nat) := foundAll (Edge.again b c) "edge" b c b.edges c.edges l

/-- Whether two lists have the same members. -/
def alike (l m : List Nat) : Bool := l.all m.contains && m.all l.contains

/-- `meaning picks find js` is the first of `picks` for which `find` gives just the places `js`. -/
def meaning {α : Type} (picks : List α) (find : α → Res (List Nat)) (js : List Nat) : Res α :=
  match picks.find? fun p => (find p).toOption.any (alike js) with
  | some p => .ok p
  | none => refuse .invalid "what was picked is there as before, and no pick of the same kind means just that"

/-- `b.facePickAgain c t p l` is the pick for the boundary `c` of the solid `t` that means what `p` meant in the boundary `b`, where
`l` is the places of those faces in `b.faceSides`. It picks as many faces as `p` did. With `keeps`, it is enough that each face shares a
strip with the old one (`facesKept`). -/
def facePickAgain (b c : Brep) (t : Solid) (p : FacePick) (l : List Nat) (keeps : Bool := false) : Res FacePick := do
  let js ← (if keeps then b.facesKept c l else b.facesAgain c l)
  let .face _ _ count := p
  let names := c.faceNaming t (c.edgeNaming t)
  let all := js.filterMap (names[·]?)
  let also := (all.flatMap (·.all)).eraseDups
  meaning ((sharedOf (all.map (·.sure))).map fun a => FacePick.face a (also.filter (· != a)) count)
    (fun q => c.pickFacesNamed t names [q]) js

/-- The picks of the same kind as `p` that could mean the edges of the boundary `b` of `s` at the places `js`, where `names` is the names
of the edges (`edgeNaming`): of all edges of a face, of a number of edges between two faces, or of one edge. -/
def picksLike (b : Brep) (s : Solid) (names : List (List Naming)) (p : EdgePick) (js : List Nat) : Res (List EdgePick) :=
  let first := (js.head?.bind (names[·]?)).getD []
  match p with
  | .around _ n => .ok ((first.flatMap (·.sure)).eraseDups.map (EdgePick.around · n))
  | .edge _ _ _ n _ => if n = 1 then (b.edgePicks s js).mapM id else
    let pairs := ((first.head?.map (·.sure)).getD []).flatMap fun a => (first.tail.flatMap (·.sure)).map (a, ·)
    .ok ((pairs.filter fun (a, d) => a != d).map fun (a, d) => EdgePick.edge a d (count := n))

/-- `b.edgePickAgain c t p l` is the pick for the boundary `c` of the solid `t` that means what `p` meant in the boundary `b`, where
`l` is the places of those edges in `b.edges`. It is of the same kind as `p` (`picksLike`). -/
def edgePickAgain (b c : Brep) (t : Solid) (p : EdgePick) (l : List Nat) : Res EdgePick := do
  let js ← b.edgesAgain c l
  let names := c.edgeNaming t
  let picks ← c.picksLike t names p js
  meaning picks (fun q => c.pickNamed t names [q]) js

/-! ### What a pick no longer means -/

/-- `left again l now` is the places `l` whose thing is found by `again` at a place that is not one of `now`, each with that place. -/
def left (again : List Nat → Res (List Nat)) (l now : List Nat) : List (Nat × Nat) :=
  l.filterMap fun k => match again [k] with
    | .ok [j] => if now.contains j then none else some (k, j)
    | _ => none

/-- `b.facesLeft c l now` is, for a pick that meant the faces of `b` at the places `l` and that means those of `c` at the places
`now`, each face of `l` that is in `c` as it was and is not meant any more, with its place in `c.faceSides`. So the pick has moved
without a change of that face. Where the old face has changed or is gone, nothing is said. -/
def facesLeft (b c : Brep) (l now : List Nat) : List (Nat × Nat) := left (b.facesAgain c) l now

/-- `b.edgesLeft c l now` is `facesLeft` for edges, by their places in `Brep.edges`. -/
def edgesLeft (b c : Brep) (l now : List Nat) : List (Nat × Nat) := left (b.edgesAgain c) l now

end Brep
end LeanKernel
