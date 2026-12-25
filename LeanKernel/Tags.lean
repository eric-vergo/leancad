import LeanKernel.Measure

/-!
# Names of faces and edges

In this file we name the faces and edges of a boundary by the tags of the notes in its recipe (`Solid.tagged`). A face
carries the tags of every part of the recipe that has its surface, so a surface that `Table.put` merged from two tagged
parts carries both names. An edge is named by its faces, and by its place among the edges between the same faces.

Tags are read from the recipe after its boundary is built, and nothing that builds it reads them: a tag changes no
point, no measure, no count and no refusal. An operation that carries tags onto what it makes puts them in notes around
whole parts, where they name single surfaces (`Note.sides`), so that its result without its notes is what it gives for
the recipe without tags. A name stays with its own face: a face that an operation moves takes it along, a face it makes
between others gets the names that all of those have, and a name that cannot be told for certain is given up. Each face
is matched to the recipe's surfaces by `Surf.same`, since the boundary's surfaces are those of the recipe scaled and
scaled back, which may be written differently.

## Main definitions

* `LeanKernel.FaceTags`: a face of a boundary, by its surface and side, with its tags.
* `LeanKernel.Brep.faceSides`: the surface and side of each face, in the order of `Brep.faces`.
* `LeanKernel.Brep.faceTags`: the tags of each face, in the order of `Brep.faces`.
* `LeanKernel.Brep.edgeTags`: the faces of each edge, with its place among the edges between them.
* `LeanKernel.Solid.namesAt`: the names of the face of a recipe on a surface, near a point.
* `LeanKernel.Brep.edgeNames`, `LeanKernel.Brep.faceNames`: the names of the faces at each edge, and of each face, read
  off the parts of the recipe that reach them.
* `LeanKernel.Solid.isNamed`: whether every surface has the name of a feature.
* `LeanKernel.Solid.carrying`, `LeanKernel.Solid.renamed`: what an operation makes, with the names of its surfaces.
* `LeanKernel.Solid.naming`: what an operation makes, with a name for its new faces.
* `LeanKernel.Refusal.tagsIn`: the tags of the surfaces a refusal is about.

## Tags

tag, name, face, edge, provenance
-/

namespace LeanKernel

/-- A face of a boundary: the index `surf` of its surface in `Brep.surfs`, whether it points out of that surface
(`out`), and the tags of the recipe's parts that have that surface. -/
structure FaceTags where
  surf : Nat
  out : Bool
  tags : List String
deriving BEq, DecidableEq, Repr, Inhabited

/-- An edge of a boundary: its faces, in the order of `Edge.uses`, and how many edges before it in `Brep.edges` bound
the same faces (`nth`). -/
structure EdgeTags where
  faces : List FaceTags
  nth : Nat
deriving BEq, DecidableEq, Repr, Inhabited

namespace Brep

/-- `b.faceSides` is the index of the surface and the side of each face of `b`, in the order of `Brep.faces`: each
surface and side with an edge, the outward side of a surface first, then each whole surface (`Brep.whole`). -/
def faceSides (b : Brep) : List (Nat × Bool) :=
  (b.surfs.zipIdx.flatMap fun (s, i) => [(s, i, true), (s, i, false)]).filterMap (fun (_, i, out) =>
    if b.edges.any fun e => e.uses.any fun u => u.surf = i && u.out = out then some (i, out) else none) ++
  b.whole.filter fun (i, _) => i < b.surfs.length

/-- `b.shown` is the surface of each face of `b`, in the order of `faceSides`. -/
def shown (b : Brep) : List Surf := b.faceSides.filterMap fun (i, _) => b.surfs[i]?

/-- `b.faced` is the surface of each face of `b` as it faces out of the solid (`Surf.facingOut`), in the order of
`faceSides`. A question about faces is asked about these. -/
def faced (b : Brep) : List Surf := b.faceSides.filterMap fun (i, out) => (b.surfs[i]?).map (·.facingOut out)

/-- `b.faceTags s` is each face of the boundary `b` of the recipe `s`, in the order of `Brep.faces` (`faceSides`), with
the tags of the parts of `s` that have its surface (`Surf.tagsIn`). -/
def faceTags (b : Brep) (s : Solid) : List FaceTags :=
  let named := s.surfTags
  let tags := b.surfs.map (·.tagsIn named)
  b.faceSides.map fun (i, out) => ⟨i, out, tags[i]?.getD []⟩

/-- `b.edgeTags s` is each edge of the boundary `b` of the recipe `s`, in the order of `Brep.edges`, named by its faces
with their tags, and by how many edges before it bound the same faces. Along a line or a conic, edges come in the
order of the curve, decided exactly; along a traced curve, in the order of its parameters, which are found in floating
point. Between curves, they come in the order of the pairs of surfaces they lie on. -/
def edgeTags (b : Brep) (s : Solid) : List EdgeTags :=
  let named := s.surfTags
  let tags := b.surfs.map (·.tagsIn named)
  let sides := fun (e : Edge) => e.uses.map fun u => (u.surf, u.out)
  let alike := fun (l m : List (Nat × Bool)) => l.all m.contains && m.all l.contains
  let all := b.edges.map sides
  all.zipIdx.map fun (l, k) =>
    ⟨l.map fun (i, out) => ⟨i, out, tags[i]?.getD []⟩, ((all.take k).filter (alike l)).length⟩

/-- `b.tagsOn named i` is the tags of the surface numbered `i` of `b`, given the surfaces of its recipe with their tags
(`Solid.surfTags`). -/
def tagsOn (b : Brep) (named : List (Surf × List String)) (i : Nat) : List String :=
  (b.surfs[i]?).elim [] (·.tagsIn named)

end Brep

/-- `sharedOf l` is the tags that every list of `l` holds, in the order of the first. It is empty where `l` is. -/
def sharedOf : List (List String) → List String
  | [] => []
  | l :: rest => l.filter fun t => rest.all (·.contains t)

/-- `isQualified t` is whether the name `t` says which feature it is of, as `base.top` does. -/
def isQualified (t : String) : Bool := t.toList.contains '.'

/-- `withinName t` is the name `t` of a face as it stands in the name of another face: `base:top` for `base.top`. So
the name of a feature is always followed by a full stop or a colon, and a rename finds it. -/
def withinName (t : String) : String := ":".intercalate (t.splitOn ".")

/-- `joined l` is the name of a face that an operation makes where the faces with the names `l` meet: their names in
alphabetical order, so `base:right&base:top` for `base.top` and `base.right`. It does not depend on the order in which
edges are picked or on how many there are, so another round in the same feature does not change it, and edges between
other faces have another name. It is none where a face has no name of a feature. -/
def joined (l : List (List String)) : List String :=
  if l.isEmpty || l.any (!·.any isQualified) then [] else
    ["&".intercalate (((l.flatten.filter isQualified).eraseDups.mergeSort (· ≤ ·)).map withinName)]

/-- `t.among l` is whether the surface `t` is one of `l` (`Surf.same`). -/
def Surf.among (t : Surf) (l : List Surf) : Bool := l.any fun u => (t.same u).isSome

/-- `gathered l` is the surfaces of `l`, each once (`Surf.same`), with all the tags that `l` gives it. -/
def gathered (l : List (Surf × List String)) : List (Surf × List String) :=
  (l.foldl (fun acc (t, _) => if t.among acc then acc else t :: acc) []).reverse.map fun t => (t, t.tagsIn l)

/-- `agreed l` is the surfaces of `l`, each once (`Surf.same`), with the tags that `l` gives it every time. Faces that come
to lie on one surface cannot be told apart by it, so a name of only one of them is given up. -/
def agreed (l : List (Surf × List String)) : List (Surf × List String) :=
  (gathered l).map fun (t, _) => (t, sharedOf (l.filterMap fun (u, tags) => if (t.same u).isSome then some tags else none))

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
    | note n s => if n.named then go turned [] n.sides s else go turned (tags ++ n.tags) (around ++ n.sides) s

/-- `sidesHold sides p` is whether the part with the sides `sides` holds the point `p`, inside or on a side. -/
def sidesHold (sides : List (Surf × Bool)) (p : P3) : Bool :=
  sides.all fun (u, flip) => if flip then u.side p ≥ 0 else u.side p ≤ 0

/-- `s.namesAt t out p` is the names of the face of `s` on the surface `t` near its point `p`: those of the parts of the
recipe that hold `p` and have it on a side that lies on `t` and faces the same way. -/
def namesAt (s : Solid) (t : Surf) (out : Bool) (p : P3) : List String := s.namesOn t out (sidesHold · p)

end Solid

/-- `e.runsIn sides` is whether the edge `e` is found to run along the part with the sides `sides`. We look at the edge's
middle, at three more points of a whole circle, and on a straight edge at the middle of the stretch that the part's flat
sides leave of it. So an edge that runs along parts that are flush is found for each of them; along two parts that share an
arc, only the one at its middle is. -/
def Edge.runsIn (e : Edge) (sides : List (Surf × Bool)) : Bool :=
  Solid.sidesHold sides e.mark || match e.curve, e.ends with
    | .circle c _ u w _, none =>
      let at_ := fun (x y : Rat) => c + u.smul (.ofRat x) + w.smul (.ofRat y)
      [at_ (3 / 5) (4 / 5), at_ (-4 / 5) (3 / 5), at_ (-3 / 5) (-4 / 5), at_ (4 / 5) (-3 / 5)].any (Solid.sidesHold sides)
    | .line .., some (x, y) =>
      let (p, q) := (e.curve.point x, e.curve.point y)
      -- The stretch from `lo` to `hi`, in parts of the edge.
      let kept := sides.foldl (init := some ((0 : Surd), (1 : Surd))) fun kept (u, flip) => match kept, u with
        | some (lo, hi), .plane n d =>
          let off := fun (p : P3) => if flip then d - n.dot p else n.dot p - d
          let (f, g) := (off p, off q)
          match (g - f).sign with
          | 0 => if f.sign > 0 then none else kept
          | k =>
            let cut := f / (f - g)
            let (lo, hi) := if k > 0 then (lo, if cut.lt hi then cut else hi) else (if lo.lt cut then cut else lo, hi)
            if lo.lt hi then some (lo, hi) else none
        | _, _ => kept
      match kept with
      | some (lo, hi) => Solid.sidesHold sides (p + (q - p).smul ((lo + hi) / 2))
      | none => false
    | _, _ => false

namespace Brep

/-- `b.namesOf s i out e` is the names of the face of `b`, the boundary of `s`, on its surface numbered `i`, along its
edge `e`: those of the parts that the edge runs along (`Edge.runsIn`). Where none is found, as where the edge was followed in
floating point, it is the names of every part that has a side on that surface facing that way. -/
def namesOf (b : Brep) (s : Solid) (i : Nat) (out : Bool) (e : Edge) : List String :=
  match b.surfs[i]? with
  | none => []
  | some t => match s.namesOn t out e.runsIn with
    | [] => s.namesOn t out fun _ => true
    | l => l

/-- `b.edgeNames s` is, for each edge of the boundary `b` of `s`, in the order of `Brep.edges`, the names of each face
that meets there, in the order of `Edge.uses`. -/
def edgeNames (b : Brep) (s : Solid) : List (List (List String)) :=
  b.edges.map fun e => e.uses.map fun u => b.namesOf s u.surf u.out e

/-- `b.faceNames s` is the names of each face of the boundary `b` of `s`, in the order of `Brep.faceSides`: those that it
has at its edges, or, for a face without edges, those of its surface. -/
def faceNames (b : Brep) (s : Solid) : List (List String) :=
  let at_ := (b.edges.zip (b.edgeNames s)).flatMap fun (e, l) => e.uses.zip l
  b.faceSides.map fun (i, out) =>
    match (at_.filter fun (u, _) => u.surf = i && u.out = out).flatMap (·.2) with
    | [] => (b.surfs[i]?).elim [] fun t => s.namesOn t out fun _ => true
    | l => l.eraseDups

end Brep

namespace Solid

/-- `s.isNamed` is whether each surface of the recipe `s` has the name of a feature (`Note.named`), with no other name around
it. It reads no name, so that Lean's kernel can work it out. -/
def isNamed : Solid → Bool
  | prim .. => false
  | union a b | inter a b | diff a b => a.isNamed && b.isNamed
  | refused _ => true
  | note n s => n.named || n.tags.isEmpty && n.sides.isEmpty && s.isNamed

/-- `t.tagsFacing l` is the tags of the surface `t` among the surfaces of `l` that face the same way, and, where none of
them has a tag, of those that face the other way. -/
def _root_.LeanKernel.Surf.tagsFacing (t : Surf) (l : List (Surf × List String)) : List String :=
  match t.tagsIn (l.filter fun (u, _) => t.same u == some false) with
  | [] => t.tagsIn l
  | tags => tags

/-- `s.facingTags` is `s.surfTags` with each surface as it faces out of `s` (`Surf.facingOut`). -/
def facingTags (s : Solid) : List (Surf × List String) :=
  (s.surfTags.zip s.oriented).map fun ((t, tags), (_, flip)) => (t.facingOut !flip, tags)

/-- `made.renamed s l` is the recipe `made`, which an operation built from the recipe `s`, with the names `l` of its
surfaces and no others: for an operation that leaves no face of `s` where it was. Where `s` has no name, it is `made`,
and `l` is not worked out. It is `made` too where the names of features went along in it (`isNamed`). -/
def renamed (made s : Solid) (l : Unit → List (Surf × List String)) : Solid :=
  if made.isNamed || s.surfTags.all (·.2.isEmpty) then made else
    let there := made.surfsOf
    made.unnamed.withSides (agreed ((l ()).filter (·.1.among there)))

/-- `made.carrying shown s l` is the recipe `made`, which an operation built from the recipe `s`, whose faces lie on the
surfaces `shown` (`Brep.shown`), with the names that `s` gives its surfaces, and those that `l` gives the surfaces the
operation made. A name is that of a surface, so where a face of `s` lies on a surface that the operation made too, no
one can tell the two apart by it, and the surface keeps only the names that both have. Where `s` has no name, it is
`made`, and `l` is not worked out.

Where every surface of `s` has the name of a feature (`isNamed`), the parts of `s` in `made` keep their own. Then the note
around `made` is for the parts that the operation made: it has the names of the surfaces of `s`, each as it faces, and the
new surfaces with the names of `l` that are of no feature yet, so that the feature they are made in is put before them. -/
def carrying (made : Solid) (shown : List Surf) (s : Solid) (l : Unit → List (Surf × List String)) :
    Solid :=
  let named := s.surfTags
  if s.isNamed then
    let new := (gathered (l ())).map fun (t, tags) => (t, tags.filter (!isQualified ·))
    made.withSides (new ++ s.facingTags.filter fun (t, _) => t.among shown && !t.among (new.map (·.1)))
  else if named.all (·.2.isEmpty) then made else
    let there := made.surfsOf
    let new := agreed ((l ()).filter (·.1.among there))
    let noted := s.sideTags.map (·.1)
    let both := (gathered named).filterMap fun (t, tags) =>
      match new.find? fun (u, _) => (t.same u).isSome with
      | none => if tags.isEmpty && !t.among noted then none else some (t, tags)
      | some (_, own) => if t.among shown then some (t, tags.filter own.contains) else none
    let left := new.filter fun (t, _) => !t.among (both.map (·.1))
    made.unnamed.withSides (both ++ left)

/-- `s.withNames l` is the part `s`, bounded by the surfaces of `l`, with the tags that `l` gives them: those that all of
them carry name the part, and the others each their own surface. -/
def withNames (s : Solid) (l : List (Surf × List String)) : Solid :=
  let shared := sharedOf (l.map (·.2))
  let own := l.filterMap fun (t, tags) =>
    let tags := tags.filter (!shared.contains ·)
    if tags.isEmpty then none else some (t, tags)
  (s.withTags shared).withSides own

/-- `s.naming name change` is what `change` gives for the recipe `s`, with the name `name` on each face that it makes:
`plate.naming "round" (·.filleted pick 1)` is the plate with its edges rounded, and the rounds are called `round`. A face
that `change` leaves in place, or moves, keeps the names it had and does not get this one.

An operation says which surfaces it makes (`Note.sides`), and those that are not surfaces of `s` get the name. So a face
that lies on a surface `s` had before does not get it, nor does one that an operation does not tell of, as the wall of a
hole that is cut: name the solid that is cut away.

To tell a face that moved from one that is made, `change` is given `s` with a name of its own on each surface. These are
taken out again. A note changes nothing that an operation makes, so the points are those of `change s`, as long as
`change` does not itself read the names. -/
def naming (s : Solid) (name : String) (change : Solid → Res Solid) : Res Solid := do
  let old := (gathered s.surfTags).map (·.1)
  -- No tag of `s` is as long as this.
  let mark := "".pushn '#' (s.tags.foldl (fun k t => max k t.length) 0 + 1)
  let made ← change (s.withSides (old.zipIdx.map fun (t, i) => (t, [s!"{mark}{i}"])))
  let ours := fun (tag : String) => tag.startsWith mark
  let new := (gathered made.sideTags).filter fun (t, tags) => !tags.any ours && !t.among old
  let left := made.renoted fun n => { n with
    tags := n.tags.filter (!ours ·)
    sides := n.sides.filterMap fun (t, l) =>
      let own := l.filter (!ours ·)
      if own.isEmpty && !l.isEmpty then none else some (t, own) }
  return left.withSides (new.map fun (t, _) => (t, [name]))

end Solid

/-- `r.tagsIn s` is, for each surface that the refusal `r` is about, the tags of the parts of the recipe `s` that have
it (`Surf.tagsIn`). A refusal of `Brep.make s` gives its surfaces at the size of `s`. -/
def Refusal.tagsIn (r : Refusal) (s : Solid) : List (List String) :=
  let named := s.surfTags
  r.operands.filterMap fun | .surf t => some (t.tagsIn named) | _ => none

end LeanKernel
