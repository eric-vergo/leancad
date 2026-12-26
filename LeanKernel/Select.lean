import LeanKernel.Owners
import LeanKernel.Feature
import LeanKernel.Room
import LeanKernel.Round

/-!
# Faces and edges picked by name

In this file we find the faces and edges of a solid by the names of its faces. A pick says how many it is meant to find,
and is refused where it finds another number, with what it found. So a part whose sizes change keeps its rounds on the
edges they were put on, or is refused, and no round goes to another edge in silence.

The name of a face at an edge is read off the parts of the recipe that reach that edge there. So where two parts have
faces in one plane, an edge of the one is told from an edge of the other.

## Main definitions

* `LeanKernel.EdgePick`, `LeanKernel.FacePick`: edges and faces, by names.
* `LeanKernel.Brep.pickEdges`, `LeanKernel.Brep.pickFaces`: what is picked, by its place in the boundary.
* `LeanKernel.Brep.edgePicks`, `LeanKernel.Brep.facePicks`: the picks to write for edges and faces that a person points at.
* `LeanKernel.Solid.faceFrame`: the frame of a flat face.
* `LeanKernel.Solid.filletedOn`, `LeanKernel.Solid.easedOn`, `LeanKernel.Solid.filletedOnEach`, `LeanKernel.Solid.chamferedOn`,
  `LeanKernel.Solid.shelledOn`, `LeanKernel.Solid.draftedOn`: rounds, chamfers, shells and drafts of what is picked.

## Tags

face, edge, name, pick, selector, frame
-/

namespace LeanKernel

/-- Edges, by the names of the faces they lie between. -/
inductive EdgePick where
  /-- The edges between the face `a` and the face `b`. There have to be `count` of them. With `nth` above 0 only the
  `nth` of them is picked, counted from 1 along the line they lie on, in the direction of `n × m`, where `n` and `m` point
  out of the solid at `a` and `b`. So a part that is turned or moved keeps the count, and where they lie on no common line
  the pick is refused. In a mirror image without the original (`Solid.mirrored`) it counts from the other end. With `ends`, only those count that end at each of the faces `ends`. Each name has to be that of one
  face. -/
  | edge (a b : String) (nth : Nat := 0) (count : Nat := 1) (ends : List String := [])
  /-- Every edge of the face `a`. There have to be `count` of them. -/
  | around (a : String) (count : Nat)
deriving BEq, DecidableEq, Repr, Inhabited

/-- Faces, by name. -/
inductive FacePick where
  /-- The face `a`. Where faces of several parts lie in one plane and so are one face, `also` has to name the others. There
  have to be `count` faces of the name. -/
  | face (a : String) (also : List String := []) (count : Nat := 1)
deriving BEq, DecidableEq, Repr, Inhabited

/-- What a pick asks for, in words. -/
def EdgePick.told : EdgePick → String
  | .edge a b _ _ ends => s!"between {a} and {b}" ++ if ends.isEmpty then "" else s!" that ends at {" and ".intercalate ends}"
  | .around a _ => s!"of the face {a}"

/-- The number of edges a pick has to find. -/
def EdgePick.wanted : EdgePick → Nat | .edge _ _ _ n _ | .around _ n => n

/-- `counted n what` is `n` and `what`, in words. -/
def counted (n : Nat) (what : String) : String :=
  if n = 0 then s!"no {what}" else if n = 1 then s!"1 {what}" else s!"{n} {what}s"

/-- The verb after `n` things. -/
def isAre (n : Nat) : String := if n = 1 then "is" else "are"

/-- `unknown l names` says which of the names `l` are not among `names`, the names of the faces there are. -/
def unknown (l : List String) (names : List String) : String :=
  match l.eraseDups.filter (!names.contains ·) with
  | [] => ""
  | l => s!"; there is no face {" or ".intercalate l}"

namespace Brep

/-- `b.inLine l` is the places `l` of edges in the order along the line that they all lie on, or nothing where they lie on no
common line. Each edge comes with the places in `Edge.uses` of its two faces, `x` and `y`. The direction is that of
`n × m`, where `n` and `m` point out of the solid at `x` and `y`. -/
def inLine (b : Brep) (l : List (Nat × Nat × Nat)) : Option (List Nat) := do
  let l ← l.mapM fun (k, x, y) => do
    let e ← b.edges[k]?
    if !(e.curve matches .line ..) then none
    let p := e.mark
    let normal := fun (i : Nat) => do
      let u ← e.uses[i]?
      return ((← b.surfs[u.surf]?).facingOut u.out).grad p
    return (k, p, (← normal x).cross (← normal y))
  let (_, p, d) ← l.head?
  if d.isZero || l.any fun (_, q, c) => !((q - p).cross d).isZero || (c.dot d).sign ≤ 0 then none
  return (l.mergeSort fun (_, q, _) (_, r, _) => decide (((q - r).dot d).sign ≤ 0)).map (·.1)

/-- `s.oneFaceEach names` refuses where a name of `names` is that of several faces of the recipe `s` (`Solid.facesCalled`), or of
several shapes that one feature makes (`Solid.shared`), also where the boundary shows only one of them: with another size it could
show another one. -/
def _root_.LeanKernel.Solid.oneFaceEach (s : Solid) (names : List String) : Res Unit := do
  for t in names.eraseDups do
    let several := if t.contains Solid.shared then t else t ++ Solid.shared
    let l := s.facesCalled several
    if !l.isEmpty || several == t then
      refuse .invalid (s!"several pieces of one feature can have a face with the name {t}, at this size or another, so it does not tell " ++
        "which one is meant; make each piece a feature of its own, number them by `numbered`, or draw an outline by `extruded` or " ++
        "`revolved`, which make it one piece") (l.map .surf)
    let l := s.facesCalled t
    if l.length > 1 then
      refuse .invalid (s!"{l.length} faces of the part can have the name {t}, at this size or another, so it does not tell which one is meant; " ++
        "make each piece a feature of its own, or number them by `numbered`") (l.map .surf)

/-- The edges among those with the faces `names` that `pick` fits, each with the places in `Edge.uses` of its two faces.
`corners` is the ends of each edge. With `all`, the names that are only possible ones count too. -/
def fittingEdges (corners : List (List P3)) (names : List (List Naming)) (all : Bool) (pick : EdgePick) : List (Nat × Nat × Nat) :=
  let has := fun (n : Naming) (a : String) => n.sure.contains a || all && n.maybe.contains a
  -- The faces that an edge ends at are those of the other edges there.
  let endsAt := fun (k : Nat) (a : String) => (corners[k]?.getD []).any fun q =>
    (corners.zip names).zipIdx.any fun ((l, m), j) => j != k && l.contains q && m.any (has · a)
  names.zipIdx.filterMap fun (m, k) => match pick with
    | .around a _ => (m.findIdx? (has · a)).map ((k, ·, 0))
    | .edge a b _ _ ends =>
      let on := (List.range m.length).flatMap fun i => (List.range m.length).filterMap fun j =>
        if i != j && has (m[i]?.getD {}) a && has (m[j]?.getD {}) b then some (k, i, j) else none
      if on.isEmpty || !ends.all fun a => endsAt k a then none else on.head?

/-- `b.pickNamed s names l` is `b.pickEdges s l`, where `names` is `b.edgeNaming s`. -/
def pickNamed (b : Brep) (s : Solid) (names : List (List Naming)) (l : List EdgePick) : Res (List Nat) := do
  let known := (names.flatten.flatMap (·.sure)).eraseDups
  let corners := b.edges.map (·.corners)
  let marks := fun (l : List (Nat × Nat × Nat)) => l.filterMap fun (k, _) => (b.edges[k]?).map (Refusal.Operand.point ·.mark)
  let found ← l.mapM fun pick => do
    let asked := match pick with | .edge a b _ _ ends => a :: b :: ends | .around a _ => [a]
    s.oneFaceEach asked
    if let .edge a b .. := pick then
      if a == b then refuse .invalid s!"an edge has two faces, and {a} is one"
    let l := fittingEdges corners names false pick
    let more := (fittingEdges corners names true pick).filter fun x => !l.any (·.1 = x.1)
    if !more.isEmpty then
      refuse .undecided s!"{counted more.length "edge"} may be {pick.told}, and it is not told whether {isAre more.length}" (marks more)
    if l.length ≠ pick.wanted then
      refuse .invalid s!"{counted l.length "edge"} {pick.told}, where {pick.wanted} {isAre pick.wanted} expected{unknown asked known}" (marks l)
    match pick with
    | .edge _ _ (nth + 1) .. =>
      if l.length ≤ nth then refuse .invalid s!"the edge number {nth + 1} {pick.told}, where {isAre l.length} {counted l.length "edge"}"
      if l.length = 1 then return l.map (·.1)
      let some l := b.inLine l | refuse .invalid (s!"the edge number {nth + 1} {pick.told}: they lie on no common line, so " ++
        "no order of them is kept when a size changes; say by `ends` which faces it ends at, or pick them all")
      return (l[nth]?).toList
    | _ => return l.map (·.1)
  return found.flatten.eraseDups

/-- `b.pickEdges s l` is the places in `Brep.edges` of the edges of the boundary `b` of `s` that `l` picks, each once. A
pick that finds another number of edges than it says is refused, one by a name that several faces of the recipe have
(`Solid.oneFaceEach`), and one where it is not told whether an edge fits (`Naming.maybe`). So no pick takes an edge that is not
between the faces it names. -/
def pickEdges (b : Brep) (s : Solid) (l : List EdgePick) : Res (List Nat) := b.pickNamed s (b.edgeNaming s) l

/-- `b.pickFacesNamed s names l` is `b.pickFaces s l`, where `names` is the names of the faces (`faceNaming`). -/
def pickFacesNamed (b : Brep) (s : Solid) (names : List Naming) (l : List FacePick) : Res (List Nat) := do
  let known := (names.flatMap (·.sure)).eraseDups
  let found ← l.mapM fun | .face a also count => do
    s.oneFaceEach (a :: also)
    let l := names.zipIdx.filter (·.1.sure.contains a)
    if l.length ≠ count then
      refuse .invalid s!"{counted l.length "face"} with the name {a}, where {count} {isAre count} expected"
        ((l.filterMap fun (_, k) => b.shown[k]?).map .surf)
    let more := (l.flatMap (·.1.all)).eraseDups.filter fun t => t != a && !also.contains t
    if !more.isEmpty then
      refuse .invalid s!"the face {a} is one face with {" and ".intercalate more}; pick them together by `also`"
    let gone := also.filter fun t => !l.any (·.1.sure.contains t)
    if !gone.isEmpty then
      refuse .invalid s!"the face {a} is not one face with {" and ".intercalate gone}{unknown gone known}"
    return l.map (·.2)
  return found.flatten.eraseDups

/-- `b.pickFaces s l` is the places in `Brep.faceSides` of the faces of the boundary `b` of `s` that `l` picks, each once. A
pick that finds another number of faces than it says is refused, and so is one of a face that has names that the pick
does not give, and one by a name that several faces of the recipe have (`Solid.oneFaceEach`). -/
def pickFaces (b : Brep) (s : Solid) (l : List FacePick) : Res (List Nat) :=
  b.pickFacesNamed s (b.faceNaming s (b.edgeNaming s)) l

/-- `b.edgePicks s l` is, for each edge of the boundary `b` of `s` at one of the places `l`, the pick that a file gets where a
person points at that edge, or why no pick means it alone. Each pick given has been tried: `b.pickEdges s [pick]` is that edge
and no other. An edge that its two faces tell is given by them; else it is told by a face that it ends at, and else by its place
along a line. -/
def edgePicks (b : Brep) (s : Solid) (l : List Nat) : List (Res EdgePick) :=
  let names := b.edgeNaming s
  let corners := b.edges.map (·.corners)
  let clear := fun (t : String) => (s.oneFaceEach [t]).isOk
  l.map fun k => do
    let some (e, m) := (b.edges.zip names)[k]? | refuse .invalid "there is no such edge"
    let at_ := [Refusal.Operand.point e.mark]
    let some (x, rest) := m.head?.map (·, m.tail) | refuse .invalid "the edge has no face" at_
    if m.any (·.sure.isEmpty) then
      refuse .invalid "a face of the edge has no name that is shown, so no pick means the edge" at_
    let pairs := x.sure.flatMap fun a => (rest.flatMap (·.sure)).eraseDups.filterMap fun c => if a == c then none else some (a, c)
    let some ((a, c) : String × String) := pairs.find? (fun (a, c) => clear a && clear c) <|> pairs.head?
      | refuse .invalid s!"both faces of the edge have the name {x.sure.headD ""}" at_
    s.oneFaceEach [a, c]
    let told := fun (p : EdgePick) => do
      if (← b.pickNamed s names [p]) == [k] then return p else refuse .invalid "the pick means other edges too" at_
    let alike := fittingEdges corners names false (.edge a c)
    if alike.length = 1 then return ← told (.edge a c)
    let ending := ((corners.zip names).zipIdx.flatMap fun ((q, m), j) =>
      if j != k && q.any (corners[k]?.getD []).contains then m.flatMap (·.sure) else []).eraseDups.filter fun t => t != a && t != c && clear t
    let pairs := ending.zipIdx.flatMap fun (s, i) => (ending.drop (i + 1)).map ([s, ·])
    let count := alike.length
    let picks := ((ending.map ([·])) ++ pairs).map (fun ends => EdgePick.edge a c (ends := ends)) ++
      (List.range count).map fun i => .edge a c (nth := i + 1) (count := count)
    let some p := picks.findSome? fun p => (told p).toOption
      | refuse .invalid s!"{count} edges are between {a} and {c}, and neither the faces that they end at nor an order along a line \
          tells them apart; a pick with (count := {count}) is all of them" at_
    return p

/-- `b.facePicks s l` is, for each face of the boundary `b` of `s` at one of the places `l` (`Brep.faceSides`), the pick that a file
gets where a person points at it, or why no pick means it. Each pick given has been tried. -/
def facePicks (b : Brep) (s : Solid) (l : List Nat) : List (Res FacePick) :=
  let names := b.faceNaming s (b.edgeNaming s)
  l.map fun k => do
    let some n := names[k]? | refuse .invalid "there is no such face"
    let a :: also := n.sure | refuse .invalid "the face has no name that is shown, so no pick means it"
    let pick := FacePick.face a also
    if (← b.pickFacesNamed s names [pick]) == [k] then return pick else refuse .invalid "the pick means other faces too"

end Brep

/-- The frame of a flat face: the point `o` of its plane nearest to the origin, and three unit vectors at right angles, `i`
and `j` in the plane and `k = i × j` out of the solid. For a face not square to the z axis, `i` is level; else it is
along x. So the frame moves with the plane and not with the face's outline. -/
structure FaceFrame where
  o : P3
  i : P3
  j : P3
  k : P3
deriving BEq, Repr, Inhabited

namespace Solid

/-- `s.faceFrameTold pick` is the frame of the one flat face of `s` that `pick` picks, with how exact its numbers are: as the
boundary of `s` that they are read from. What is placed by them is no more exact (`Solid.withMark`). -/
def faceFrameTold (s : Solid) (pick : FacePick) : Res (FaceFrame × Exactness) := Res.asked "faceFrame" "a frame on a face" do
  let b ← Brep.make s
  let [f] ← b.pickFaces s [pick] | refuse .invalid "one face has to be picked"
  let some (i, out) := b.faceSides[f]? | refuse .invalid "one face has to be picked"
  match b.surfs[i]? with
  | some (.plane n d) =>
    let len ← rootOf "a face's normal" (n.dot n)
    let k := n.smul (if out then len.inv else -len.inv)
    let level := (vec 0 0 1).cross k
    let i ← if level.isZero then pure (vec 1 0 0) else
      (rootOf "a face's level direction" (level.dot level)).map fun len => level.smul len.inv
    return (⟨n.smul (d / n.dot n), i, k.cross i, k⟩, b.exactness)
  | some t => refuse .invalid s!"the face is not flat but on {t.told}" [.surf t]
  | none => refuse .invalid "one face has to be picked"

/-- `s.faceFrame pick` is the frame of the one flat face of `s` that `pick` picks (`faceFrameTold`). -/
def faceFrame (s : Solid) (pick : FacePick) : Res FaceFrame := (s.faceFrameTold pick).map (·.1)

/-- `roomy b l` refuses rounds along the edges of `l`, each with its radius, of which two would touch or cross on a
face of the boundary `b` (`Brep.crowded`). What two such rounds leave is found, but slowly and only approximately, so
this is told before the work begins. -/
def roomy (b : Brep) (l : List (Edge × Surd)) : Res Unit := do
  if let some (e, k) := b.crowded (l.filterMap fun (e, r) => (b.strip e).map fun w => (e, w * r)) then
    let told := match (l.map (·.2)).eraseDups with
      | [r] => (s!"the radius has to be smaller than {k * r}", [Refusal.Operand.number (k * r)])
      | _ => (s!"take smaller radii, less than {k} of these", [.number k])
    refuse .unsupported s!"rounds of two of the edges would touch or cross on the face between them; {told.1}" (.point e.mark :: told.2)

/-- `s.filletedOn edges r` rounds the edges that `edges` picks with the radius `r`, and those that run on smoothly
from them, as `filleted` does. Where the radius is more than the faces beside the edges leave room for, the refusal
gives the largest one that they do, if that can be made. Rounds that would touch on a face without running side by
side are refused before the work begins (`roomy`). In a part whose faces have names of features, each face that is
made has a name `joined` from those of the two faces of its edge. -/
def filletedOn (s : Solid) (edges : List EdgePick) (r : Surd) : Res Solid := Res.asked "filletedOn" s!"a round of radius {r}" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  if edges.isEmpty then refuse .invalid "no edge is picked"
  let b ← Brep.make s
  let l := (← b.pickEdges s edges).filterMap (b.edges[·]?)
  roomy b (l.map (·, r))
  let made := fun (r : Surd) => s.filletedEdges b (fun e => l.any (·.is e)) r
  (made r).mapError fun e => match b.roundRoom l with
    | some m => if m.lt r then fitting e [m] s!"a radius of {m} fits" fun _ => made m else e
    | none => e

/-- `s.easedOn edges r` rounds the edges that `edges` picks, each running straight down from the tip of a cone between two cones with
that tip or such a cone and a plane through it. The radius grows evenly from 0 at the tip, which all the edges have in common, and
is `r` at that one of their ends that is farthest from it (`easedEdges`). -/
def easedOn (s : Solid) (edges : List EdgePick) (r : Surd) : Res Solid :=
    Res.asked "easedOn" s!"a round that grows from the tip of a cone to the radius {r}" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  if edges.isEmpty then refuse .invalid "no edge is picked"
  let b ← Brep.make s
  let l := (← b.pickEdges s edges).filterMap (b.edges[·]?)
  let spurs ← l.mapM fun e => do
    let some c ← b.spurOf e |
      refuse .unsupported "an edge does not run straight down from the tip of a cone; round it with one radius" [.point e.mark]
    return c
  let tip := (spurs.head?.map (·.tip)).getD (vec 0 0 0)
  if let some c := spurs.find? (·.tip != tip) then
    refuse .unsupported "the edges run from different tips; round those of each tip by themselves" [.point c.edge.mark]
  let square := fun (p : P3) => (p - tip).dot (p - tip)
  let far := (spurs.flatMap (·.ends)).foldl (fun m (q, _) => if m.lt (square q) then square q else m) (0 : Surd)
  let share := r * (← rootOf "the distance of an edge's end from the tip" far).inv
  s.easedEdges b (fun e => l.any (·.is e)) fun p => ((square p).root?.getD 0) * share

/-- `s.filletedOnEach rounds` rounds the edges that each `(edges, r)` of `rounds` picks with the radius `r`, all at
once and all found on `s`, with those that run on smoothly from them. Where rounds of two radii end at one corner,
they are mitred there, as `rounded` does it. An edge that is to have two radii is refused. -/
def filletedOnEach (s : Solid) (rounds : List (List EdgePick × Surd)) : Res Solid :=
    Res.asked "filletedOnEach" s!"rounds of radius {" and ".intercalate ((rounds.map (toString ·.2)).eraseDups)}" do
  if rounds.isEmpty || rounds.any (·.1.isEmpty) then refuse .invalid "no edge is picked"
  if let some (_, r) := rounds.find? (·.2.sign ≤ 0) then refuse .invalid s!"the radius {r} is not above 0" [.number r]
  let b ← Brep.make s
  let l ← rounds.mapM fun (edges, r) => do
    let picked := (← b.pickEdges s edges).filterMap (b.edges[·]?)
    return (b.runOn picked, r)
  let one := (l.map (·.2)).eraseDups.length = 1
  if one then return ← s.filletedEdges b (fun e => l.any (·.1.any (·.is e))) ((l.head?.map (·.2)).getD 0)
  let all := l.flatMap fun (edges, r) => edges.map (·, r)
  roomy b all
  for (e, r) in all do
    for (h, r') in all do
      if r != r' && e.is h then
        refuse .invalid (s!"an edge is to have the radius {r} and the radius {r'}; " ++
          "edges that run on smoothly from each other are rounded together") [.point e.mark]
  if let some e := b.edges.find? fun e => !all.any (·.1.is e) && all.any (·.1.mark == e.mark) then
    refuse .unsupported "an edge whose middle is that of another one is not told from it here; round them one after the other"
      [.point e.mark]
  s.rounded fun p => (all.find? (·.1.mark == p)).map (·.2)

/-- `smaller made room b err` is the refusal `err` of the chamfer `b` that `made` makes, with the largest sizes that
`room` leaves for it, as `fitting` tells them. -/
def smaller (made : Bevel → Res Solid) (room : Option Surd × Option Surd) (b : Bevel) (err : Refusal) : Refusal :=
  match b with
  | .two d e =>
    let (d', e') := ((least room.1 (some d)).getD d, (least room.2 (some e)).getD e)
    if d' == d && e' == e then err else if d == e && d' == e' then fitting err [d'] s!"a size of {d'} fits" fun _ => made (.two d' d')
    else fitting err [d', e'] s!"the sizes {d'} and {e'} fit" fun _ => made (.two d' e')
  | _ => err

/-- `s.chamferedOn edges b first` chamfers the edges that `edges` picks, and those that run on smoothly from them, by
`b`, as `bevelled` does. The first size of `b` is measured on the face of the edge that `first` picks. Of each edge one face has to be picked, and not both. Only
where both sizes are the same may `first` be left out. Where a size is more than the faces beside the edges leave room
for, the refusal gives the largest ones that they do, if these can be made. The faces that are made are named as those
of `filletedOn`. -/
def chamferedOn (s : Solid) (edges : List EdgePick) (b : Bevel) (first : List FacePick := []) : Res Solid :=
    Res.asked "chamferedOn" (b.told "a chamfer") do
  if edges.isEmpty then refuse .invalid "no edge is picked"
  if b.sizes.any (·.sign ≤ 0) then refuse .invalid "its size is not above 0" (b.sizes.map .number)
  let brep ← Brep.make s
  let l := brep.runOn ((← brep.pickEdges s edges).filterMap (brep.edges[·]?))
  let sides := (← brep.pickFaces s first).filterMap (brep.faceSides[·]?)
  let even := match b with | .two d e => d == e | _ => false
  if !(even && first.isEmpty) then
    for e in l do
      let n := (e.uses.filter fun u => sides.contains (u.surf, u.out)).length
      if n ≠ 1 then refuse .invalid (s!"its sizes differ, and `first` picks {if n = 0 then "neither face" else "both faces"} of an " ++
        "edge; pick the face that the first size is measured on") [.point e.mark]
  let f := sides.filterMap fun (i, out) => (brep.surfs[i]?).map (·.facingOut out)
  let made := fun (b : Bevel) => s.bevelledEdges brep [(b, fun e => l.any (·.is e))] fun t => f.any fun u => t.same u == some false
  (made b).mapError (smaller made (brep.bevelRoom l (if first.isEmpty then none else some fun u => sides.contains (u.surf, u.out))) b)

/-- The names of the far side of a wall behind a face with the names `l`: `base:right` behind `base.right`. -/
def wallNames (l : List String) : List String := (l.filter isQualified).map withinName |>.eraseDups

/-- `wallHolds made still offset openings` refuses where the boundary of `made`, a wall made from a solid with the
boundary `b`, has a face that is neither one of `still` nor one of `offset`, the far side of the wall, where nothing
of the far side is left, or where the wall closes one of `openings`. It gives how exact that boundary is. -/
def wallHolds (made : Solid) (still offset openings : List (Surf × Bool)) : Res Exactness := do
  let w ← Brep.make made
  let there := w.sided
  -- Where the wall is as thick as the solid, a moved face lies on another face of the solid.
  if !there.any fun f => offset.any (facesAs f) && !still.any (facesAs f) then refuse .invalid "it leaves no hollow; take a thinner one"
  if let some (f, _) := there.find? fun f => !(still ++ offset).any (facesAs f) then
    refuse .unsupported s!"the far side of the wall would have a face on {f.told}, where the solid has none" [.surf f]
  let on := fun (l : List (Surf × Bool)) (u : Use) => (w.surfs[u.surf]?).any fun f => l.any (facesAs (f, u.out))
  let shut := fun (f : Surf × Bool) => there.any (facesAs f) && !w.edges.any fun e => e.uses.any (on [f]) && e.uses.any (on offset)
  if let some (f, _) := openings.find? shut then
    refuse .invalid s!"the wall closes the opening on {f.told}; take a thinner one" [.surf f]
  return w.exactness

/-- `b.called s f` is the face `f` of the solid `s` with the boundary `b`, in words: by its name, or by its surface
where it has none. -/
def _root_.LeanKernel.Brep.called (b : Brep) (s : Solid) (f : Surf × Bool) : String :=
  match f.1.tagsIn s.surfTags |>.filter isQualified, b.sided.any (facesAs f) with
  | t :: _, true => s!"the face {t}"
  | _, _ => s!"the face on {f.1.told}"

/-- `b.depth n d` is how deep the solid with the boundary `b` is behind its flat face on `n · x = d`, where `n` points out
of it. It is told where no part of the solid is before that face, all the edges are straight or circles, and the faces
are flat, cylinders or cones. Such a face goes no further than its edges, but for a cone's tip, so it is not told either where
a cone may have a tip that does. From the tip on, a cone that only whole circles bound is a face up to the first, none up to the
second and so on, or the other way round: with an even number of them its tip is on no face. -/
def _root_.LeanKernel.Brep.depth (b : Brep) (n : P3) (d : Surd) : Option Surd := do
  let ends ← b.edges.mapM fun e => match e.curve, e.ends with
    | .line .., some _ => some (e.corners.map fun p => n.dot p)
    | .circle c a _ _ r2, _ => do
      let k := n.dot a
      let r ← (rootOf "a rim's reach" (r2 * (n.dot n - k * k / a.dot a))).toOption
      return [n.dot c - r, n.dot c + r]
    | _, _ => none
  let ends := ends.flatten
  if !b.whole.isEmpty || !b.sided.all fun (s, _) => s matches .plane .. | .cyl .. | .cone .. then none
  if ends.any d.lt then none
  let low ← ends.foldl (fun m x => least m (some x)) none
  let tipped := fun (s : Surf) (i : Nat) => match s with
    | .cone tip .. =>
      let rims := b.edges.flatMap fun e => (e.uses.filter (·.surf == i)).map fun _ => e.ends.isNone && e.curve matches .circle ..
      let h := n.dot tip
      (h.lt low || d.lt h) && !(rims.all id && rims.length % 2 = 0)
    | _ => false
  if b.surfs.zipIdx.any fun (s, i) => tipped s i then none
  return (d - low) / (← (rootOf "a normal" (n.dot n)).toOption)

/-- `s.hollowable b t closed openings` refuses a wall of the thickness `t` inside the solid `s` with the boundary `b`
where it is shown to fill the solid up. From a point of the hollow one goes on straight away from a flat face of
`closed` until the solid ends, and the other way. Where every opening runs along
that way, both ways end at a face with a wall, so two walls have to fit into the depth of the solid. Where some of the
openings face away from the flat face, one has to. The refusal names the face that leaves the least room. -/
def hollowable (s : Solid) (b : Brep) (t : Surd) (closed openings : List (Surf × Bool)) : Res Unit := do
  let mut limit : Option (Surd × Surd × (Surf × Bool)) := none
  for f in closed do
    if let (.plane n d, out) := f then
      let (n, d) := if out then (n, d) else (-n, -d)
      let facing : List Int := openings.map fun f => match f with
        | (.plane m _, out) => if out then (n.dot m).sign else -(n.dot m).sign
        | _ => 1
      if facing.any (· > 0) then continue
      if let some deep := b.depth n d then
        let most := if facing.any (· < 0) then deep else deep / 2
        if limit.all fun (m, _) => most.lt m then limit := some (most, deep, f)
  if let some (most, deep, f) := limit then
    if !t.lt most then
      refuse .invalid s!"the solid is {deep} deep behind {b.called s f}, so it leaves no hollow; it has to be thinner than {most}"
        [.surf f.1, .number most]

/-- `s.smoothOut b picked` refuses where a face of `picked`, places in `Brep.faceSides`, runs on smoothly into one
that is not picked, and says what to do, `advice`. The boundary of `s` is `b`. -/
def smoothOut (s : Solid) (b : Brep) (picked : List (Nat × Bool)) (advice : String) : Res Unit := do
  let called := fun (u : Use) => (b.surfs[u.surf]?).elim "a face" fun f => b.called s (f, u.out)
  -- The way out of the solid at a point of a face.
  let outward := fun (u : Use) (p : P3) => (b.surfs[u.surf]?).map fun f => if u.out then f.grad p else -(f.grad p)
  for e in b.edges do
    for (u, v) in Brep.pairs e.uses do
      let (u, v) := if picked.contains (u.surf, u.out) then (u, v) else (v, u)
      if picked.contains (u.surf, u.out) && !picked.contains (v.surf, v.out) then
        if let (some n, some m) := (outward u e.mark, outward v e.mark) then
          if (n.cross m).isZero && (n.dot m).sign > 0 then
            refuse .invalid (s!"{called u} runs on smoothly into {called v}, which is not picked; {advice}")
              [.point e.mark]

/-- `s.walled b t closed openings outward` is the wall of `shelledOn` of the solid `s` with the boundary `b`, with how
exact the boundary of the wall is. It is made in the first of two ways that gives a wall that `wallHolds` accepts. -/
def walled (s : Solid) (b : Brep) (t : Surd) (closed openings : List (Surf × Bool)) (outward : Bool) : Res (Solid × Exactness) := do
  let opening := fun (f : Surf) => openings.any fun (g, out) => (g.facingOut out).same f == some false
  -- The far side faces the other way than the face it comes from where it bounds the hollow.
  let moved := closed.filterMap fun f => (shifted (if outward then t else -t) (fun _ => false) f).map (f, ·)
  let turned := fun (f : Surf × Bool) => (f.1, !f.2)
  let still := (if outward then closed.map turned else closed) ++ openings
  let offset := moved.map fun (_, g) => if outward then g else turned g
  let names := fun () =>
    let named := s.surfTags
    moved.map fun (f, g) => (g.1, wallNames (f.1.tagsIn named))
  -- The names come from the faces, since a side that moved is no longer the face that its part names.
  let bare := fun (s : Solid) => s.renoted fun n => { n with sides := [], named := false }
  let sure := fun (made : Solid) => do
    let mark ← wallHolds made still offset openings
    return (if s.isNamed then made.carrying b.shown s names else made, mark)
  let moving := fun () => show Res (Solid × Exactness) from do
    if s.hasUnion then refuse .unsupported "a union's faces are not moved one part at a time"
    if outward then sure ((bare (← s.sharplyByParts t opening)) \ bare s)
    else sure (← s.shell t opening sharplyByParts)
  let pieces := fun () => show Res (Solid × Exactness) from do
    let l ← s.passedOver b (if outward then t else -t) opening
    sure (if outward then unions l \ s else s ∩ unions l)
  match moving () with
  | .ok made => return made
  | .error _ => match pieces () with
    | .ok made => return made
    | .error e => throwThe Refusal e

/-- `s.shelledOn faces t outward` hollows `s` out to a wall of thickness `t`, open at the faces that `faces` picks;
with no face it is closed all round. With `outward` the wall lies outside `s` instead, and what was `s` is the hollow.
The far side of the wall is each face of `s` moved by `t`, extended until the faces meet, so its edges are as sharp as
those of `s`; where a face shrinks away, as a round of a smaller radius does, its neighbours meet.

The recipe's own surfaces are moved where that is shown to give this (`sharplyByParts`), and else the wall is put together
from the faces of `s` (`passedOver`). Either way the boundary of the wall is looked at: each of its faces has to be one of
`s` or one that moved, and the openings have to be open. In a part whose faces have names of features, the far side of
a face `base.right` has the name `base:right` in the feature that makes the shell. -/
def shelledOn (s : Solid) (faces : List FacePick) (t : Surd) (outward : Bool := false) : Res Solid :=
    Res.asked "shelledOn" s!"a shell of thickness {t}" do
  if t.sign ≤ 0 then refuse .invalid "its thickness is not above 0" [.number t]
  let b ← Brep.make s
  let picked := (← b.pickFaces s faces).filterMap (b.faceSides[·]?)
  let sided := fun (open_ : Bool) => b.faceSides.filterMap fun (i, out) =>
    if picked.contains (i, out) == open_ then (b.surfs[i]?).map (·, out) else none
  if (sided false).isEmpty then refuse .invalid "every face is open, so there is no wall"
  -- The wall behind the other face would run along the opening and never come to it.
  s.smoothOut b picked "make the shell before the round, or pick both"
  if !outward then s.hollowable b t (sided false) (sided true)
  let made ← s.walled b t (sided false) (sided true) outward
  return made.1.withMark (b.exactness.min made.2)

/-- `draftHolds called before after rest picked leant` refuses where the boundary `after` of a drafted solid is not shown to be
that of the solid, `before`, with its faces tilted (`Brep.moves`). It says so in words where `after` has a face that
is neither one of `rest` nor one of `leant`, which are the faces `picked` tilted, or where it lacks one of them. The
faces are `called` so in words. -/
def draftHolds (called : Surf × Bool → String) (before after : Brep) (rest picked leant : List (Surf × Bool)) : Res Unit := do
  let there := after.sided
  if let some (f, _) := there.find? fun f => !(rest ++ leant).any (facesAs f) then
    refuse .unsupported s!"it would leave a face on {f.told}, where the solid has none" [.surf f]
  if let some (f, _) := ((rest ++ picked).zip (rest ++ leant)).find? fun (_, f) => !there.any (facesAs f) then
    refuse .invalid s!"nothing would be left of {called f}; take a smaller angle" [.surf f.1]
  let tilted := fun (f : Surf × Bool) => ((picked.zip leant).find? fun (p, _) => facesAs f p).elim (some f) fun (_, l) => some l
  if !before.moves after tilted then
    refuse .unsupported "its faces would not meet each other as before; take a smaller angle, or draft before the parts beside the face are made"

/-- `s.draftedOn faces pull level a` tilts the faces that `faces` picks by the angle `a`, about where they meet the
plane `pull · x = level`, as `draftedBy` does: they lean in as they rise along `pull`, which may have any length. A
face that runs on smoothly into one that is not picked, as into a round, is refused, since the two would part. So is
an angle with which a face of the solid is no longer there. The faces keep their names. -/
def draftedOn (s : Solid) (faces : List FacePick) (pull : P3) (level : Surd) (a : Angle) : Res Solid := Res.asked "draftedOn" "a draft" do
  if faces.isEmpty then refuse .invalid "no face is picked"
  if pull.isZero then refuse .invalid "its pull has no direction"
  if a.sin.isZero || a.cos.sign ≤ 0 then refuse .invalid "its angle is not one between 0 and 90 degrees, either way"
  let b ← Brep.make s
  let l := (← b.pickFaces s faces).filterMap (b.faceSides[·]?)
  s.smoothOut b l "draft it before the round is made, or pick both"
  let len ← rootOf "the length of the pull" (pull.dot pull)
  let (pull, level) := (pull.smul len.inv, level / len)
  let picked := l.filterMap fun (i, out) => (b.surfs[i]?).map (·, out)
  let leant ← picked.mapM fun (f, out) => return (← drafted.lean pull level a.cos f (if out then a.sin else -a.sin), out)
  let made ← s.draftedBy (fun f => picked.any fun (g, out) => (g.facingOut out).same f == some false) pull level a
  let after ← Brep.make made
  draftHolds (b.called s) b after (b.sided.filter fun f => !picked.any (facesAs f)) picked leant
  return made.withMark (b.exactness.min after.exactness)

end Solid
end LeanKernel
