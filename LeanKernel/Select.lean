import LeanKernel.Edit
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
* `LeanKernel.Solid.namesAt`: the names of the face of a recipe on a surface, near a point.
* `LeanKernel.Brep.edgeNames`, `LeanKernel.Brep.faceNames`: the names of the faces at each edge, and of each face.
* `LeanKernel.Brep.pickEdges`, `LeanKernel.Brep.pickFaces`: what is picked, by its place in the boundary.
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
  `nth` of them is picked, counted from 1 in the order of the boundary (`Brep.edgeTags`). With `ends`, only those count
  that end at each of the faces `ends`. -/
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

namespace Solid

/-- `s.namesOn t out near` is the names that the parts of the recipe `s` give their sides on the surface `t` that face as a
face with `out` does (`Use.out`), of those parts for which `near` holds, asked about the part's other sides. -/
def namesOn (s : Solid) (t : Surf) (out : Bool) (near : List (Surf × Bool) → Bool) : List String :=
  (go false [] [] s).eraseDups
where
  /-- `turned` is whether the part is cut away; `tags` and `around` are the names in the notes around it. -/
  go (turned : Bool) (tags : List String) (around : List (Surf × List String)) : Solid → List String
    | prim sides _ =>
      let on := fun ((u, flip) : Surf × Bool) => (t.same u).any fun opposite => ((flip != turned) != opposite) != out
      let own := tags ++ t.tagsIn around
      if !own.isEmpty && sides.any on && near sides then own else []
    | union a b | inter a b => go turned tags around a ++ go turned tags around b
    | diff a b => go turned tags around a ++ go (!turned) tags around b
    | refused _ => []
    | note n s => go turned (tags ++ n.tags) (around ++ n.sides) s

/-- `s.namesAt t out p` is the names of the face of `s` on the surface `t` near its point `p`: those of the parts of the
recipe that hold `p` and have it on a side that lies on `t` and faces the same way. -/
def namesAt (s : Solid) (t : Surf) (out : Bool) (p : P3) : List String :=
  s.namesOn t out fun sides => sides.all fun (u, flip) => if flip then u.side p ≥ 0 else u.side p ≤ 0

end Solid

namespace Brep

/-- `b.namesOf s i out p` is the names of the face of `b`, the boundary of `s`, on its surface numbered `i`, near its
point `p`. Where none is found there, as where `p` was placed near an edge by floating point, it is the names of every
part that has a side on that surface facing that way. -/
def namesOf (b : Brep) (s : Solid) (i : Nat) (out : Bool) (p : P3) : List String :=
  match b.surfs[i]? with
  | none => []
  | some t => match s.namesAt t out p with
    | [] => s.namesOn t out fun _ => true
    | l => l

/-- `b.edgeNames s` is, for each edge of the boundary `b` of `s`, in the order of `Brep.edges`, the names of each face
that meets there, in the order of `Edge.uses`. -/
def edgeNames (b : Brep) (s : Solid) : List (List (List String)) :=
  b.edges.map fun e => let p := e.mark; e.uses.map fun u => b.namesOf s u.surf u.out p

/-- `b.faceNames s` is the names of each face of the boundary `b` of `s`, in the order of `Brep.faceSides`: those that it
has at its edges, or, for a face without edges, those of its surface. -/
def faceNames (b : Brep) (s : Solid) : List (List String) :=
  let at_ := (b.edges.zip (b.edgeNames s)).flatMap fun (e, l) => e.uses.zip l
  b.faceSides.map fun (i, out) =>
    match (at_.filter fun (u, _) => u.surf = i && u.out = out).flatMap (·.2) with
    | [] => (b.surfs[i]?).elim [] fun t => s.namesOn t out fun _ => true
    | l => l.eraseDups

end Brep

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

/-- `b.pickEdges s l` is the places in `Brep.edges` of the edges of the boundary `b` of `s` that `l` picks, each once. A
pick that finds another number of edges than it says is refused. -/
def pickEdges (b : Brep) (s : Solid) (l : List EdgePick) : Res (List Nat) := do
  let names := b.edgeNames s
  let known := (names.flatten.flatten).eraseDups
  let corners := b.edges.map (·.corners)
  -- The faces that an edge ends at are those of the other edges there.
  let endsAt := fun (k : Nat) (a : String) => (corners[k]?.getD []).any fun q =>
    (corners.zip names).zipIdx.any fun ((l, m), j) => j != k && l.contains q && m.any (·.contains a)
  let found ← l.mapM fun pick => do
    let l ← match pick with
      | .around a _ => pure <| names.zipIdx.filterMap fun (m, k) => if m.any (·.contains a) then some k else none
      | .edge a b _ _ ends => pure <| names.zipIdx.filterMap fun (m, k) =>
        let on := m.zipIdx.any fun (x, i) => x.contains a && m.zipIdx.any fun (y, j) => i != j && y.contains b
        if on && (ends.all fun a => endsAt k a) then some k else none
    if l.length ≠ pick.wanted then
      let asked := match pick with | .edge a b _ _ ends => a :: b :: ends | .around a _ => [a]
      let places := l.filterMap fun k => (b.edges[k]?).map (Refusal.Operand.point ·.mark)
      refuse .invalid s!"{counted l.length "edge"} {pick.told}, where {pick.wanted} {isAre pick.wanted} expected{unknown asked known}" places
    match pick with
    | .edge _ _ (nth + 1) .. =>
      let some k := l[nth]? | refuse .invalid s!"the edge number {nth + 1} {pick.told}, where there are {l.length}"
      -- Pieces of one closed curve are counted from where the curve starts, which another size can put on another piece.
      let curveOf := fun (k : Nat) => (b.edges[k]?).map (·.curve)
      if l.any fun j => j != k && curveOf j == curveOf k && !((curveOf k).any (· matches .line ..)) then
        refuse .invalid s!"the edge number {nth + 1} {pick.told}: several are pieces of one curve, so their order is not kept; say by `ends` which faces it ends at"
      return [k]
    | _ => return l
  return found.flatten.eraseDups

/-- `b.pickFaces s l` is the places in `Brep.faceSides` of the faces of the boundary `b` of `s` that `l` picks, each once. A
pick that finds another number of faces than it says is refused, and so is one of a face that has names that the pick
does not give. -/
def pickFaces (b : Brep) (s : Solid) (l : List FacePick) : Res (List Nat) := do
  let names := b.faceNames s
  let known := names.flatten.eraseDups
  let found ← l.mapM fun | .face a also count => do
    let l := names.zipIdx.filter (·.1.contains a)
    if l.length ≠ count then
      refuse .invalid s!"{counted l.length "face"} with the name {a}, where {count} {isAre count} expected"
        ((l.filterMap fun (_, k) => b.shown[k]?).map .surf)
    let more := (l.flatMap (·.1)).eraseDups.filter fun t => t != a && !also.contains t
    if !more.isEmpty then
      refuse .invalid s!"the face {a} is one face with {" and ".intercalate more}; pick them together by `also`"
    let gone := also.filter fun t => !l.any (·.1.contains t)
    if !gone.isEmpty then
      refuse .invalid s!"the face {a} is not one face with {" and ".intercalate gone}{unknown gone known}"
    return l.map (·.2)
  return found.flatten.eraseDups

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

/-- `s.faceFrame pick` is the frame of the one flat face of `s` that `pick` picks. -/
def faceFrame (s : Solid) (pick : FacePick) : Res FaceFrame := Res.asked "faceFrame" "a frame on a face" do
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
    return ⟨n.smul (d / n.dot n), i, k.cross i, k⟩
  | some t => refuse .invalid s!"the face is not flat but on {t.told}" [.surf t]
  | none => refuse .invalid "one face has to be picked"

/-- `s.filletedOn edges r` rounds the edges that `edges` picks with the radius `r`, and those that run on smoothly from them,
as `filleted` does. -/
def filletedOn (s : Solid) (edges : List EdgePick) (r : Surd) : Res Solid := Res.asked "filletedOn" s!"a round of radius {r}" do
  let b ← Brep.make s
  let l := (← b.pickEdges s edges).filterMap (b.edges[·]?)
  (s.filleted (fun p => l.any (·.mark == p)) r).calledAs "filletedOn" "filleted"

/-- `s.chamferedOn edges b first` chamfers the edges that `edges` picks by `b`, as `bevelled` does. The first size of `b` is
measured on the face of the edge that `first` picks; it may be left out where both sizes are the same. -/
def chamferedOn (s : Solid) (edges : List EdgePick) (b : Bevel) (first : List FacePick := []) : Res Solid :=
    Res.asked "chamferedOn" (b.told "a chamfer") do
  let brep ← Brep.make s
  let l := (← brep.pickEdges s edges).filterMap (brep.edges[·]?)
  let f := (← brep.pickFaces s first).filterMap fun k => do
    let (i, out) ← brep.faceSides[k]?
    return (← brep.surfs[i]?).facingOut out
  (s.bevelled (fun p => l.any (·.mark == p)) (fun t => f.any fun u => t.same u == some false) b).calledAs "chamferedOn" "bevelled"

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
