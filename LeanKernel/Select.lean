import LeanKernel.Owners
import LeanKernel.Feature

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
* `LeanKernel.Solid.filletedOn`, `LeanKernel.Solid.chamferedOn`, `LeanKernel.Solid.shelledOn`,
  `LeanKernel.Solid.draftedOn`: rounds, chamfers, shells and drafts of what is picked.

## Tags

face, edge, name, pick, selector, frame
-/

namespace LeanKernel

/-- Edges, by the names of the faces they lie between. -/
inductive EdgePick where
  /-- The edges between the face `a` and the face `b`. There have to be `count` of them. With `nth` above 0 only the
  `nth` of them is picked, counted from 1 along the line they lie on, in the direction of `n × m`, where `n` and `m` point
  out of the solid at `a` and `b`. So a part that is turned or moved keeps the count, and where they lie on no common line
  the pick is refused. With `ends`, only those count that end at each of the faces `ends`. Each name has to be that of one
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

/-- `s.oneFaceEach names` refuses where a name of `names` is that of several faces of the recipe `s` (`Solid.facesCalled`), also
where the boundary shows only one of them: with another size it could show another one. -/
def _root_.LeanKernel.Solid.oneFaceEach (s : Solid) (names : List String) : Res Unit := do
  for t in names.eraseDups do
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
  let clear := fun (t : String) => (s.facesCalled t).length ≤ 1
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

/-- `s.filletedOn edges r` rounds the edges that `edges` picks with the radius `r`, and those that run on smoothly from them,
as `filleted` does. -/
def filletedOn (s : Solid) (edges : List EdgePick) (r : Surd) : Res Solid := Res.asked "filletedOn" s!"a round of radius {r}" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  if edges.isEmpty then refuse .invalid "no edge is picked"
  let b ← Brep.make s
  let l := (← b.pickEdges s edges).filterMap (b.edges[·]?)
  s.filletedEdges b (fun e => l.any (·.is e)) r

/-- `s.chamferedOn edges b first` chamfers the edges that `edges` picks by `b`, as `bevelled` does. The first size of `b` is
measured on the face of the edge that `first` picks. Of each edge one face has to be picked, and not both. Only where both
sizes are the same may `first` be left out. -/
def chamferedOn (s : Solid) (edges : List EdgePick) (b : Bevel) (first : List FacePick := []) : Res Solid :=
    Res.asked "chamferedOn" (b.told "a chamfer") do
  if edges.isEmpty then refuse .invalid "no edge is picked"
  let brep ← Brep.make s
  let l := (← brep.pickEdges s edges).filterMap (brep.edges[·]?)
  let sides := (← brep.pickFaces s first).filterMap (brep.faceSides[·]?)
  let even := match b with | .two d e => d == e | _ => false
  if !(even && first.isEmpty) then
    for e in l do
      let n := (e.uses.filter fun u => sides.contains (u.surf, u.out)).length
      if n ≠ 1 then refuse .invalid (s!"its sizes differ, and `first` picks {if n = 0 then "neither face" else "both faces"} of an " ++
        "edge; pick the face that the first size is measured on") [.point e.mark]
  let f := sides.filterMap fun (i, out) => (brep.surfs[i]?).map (·.facingOut out)
  s.bevelledEdges brep [(b, fun e => l.any (·.is e))] fun t => f.any fun u => t.same u == some false

/-- `s.shelledOn faces t` hollows `s` out to a wall of thickness `t`, open at the faces that `faces` picks. -/
def shelledOn (s : Solid) (faces : List FacePick) (t : Surd) : Res Solid := Res.asked "shelledOn" s!"a shell of thickness {t}" do
  let _ ← (← Brep.make s).pickFaces s faces
  refuse .unsupported "it is not done"

/-- `s.draftedOn faces pull level a` tilts the faces that `faces` picks by the angle `a`, about where they meet the plane
`pull · x = level`, as `draftedBy` does. -/
def draftedOn (s : Solid) (faces : List FacePick) (_pull : P3) (_level : Surd) (_a : Angle) : Res Solid := Res.asked "draftedOn" "a draft" do
  let _ ← (← Brep.make s).pickFaces s faces
  refuse .unsupported "it is not done"

end Solid
end LeanKernel
