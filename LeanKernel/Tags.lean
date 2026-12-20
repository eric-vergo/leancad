import LeanKernel.Measure

/-!
# Names of faces and edges

In this file we name the faces and edges of a boundary by the tags of the notes in its recipe (`Solid.tagged`). A face
carries the tags of every part of the recipe that has its surface, so a surface that `Table.put` merged from two tagged
parts carries both names. An edge is named by its faces, and by its place among the edges between the same faces.

Tags are read from the recipe after its boundary is built, and nothing that builds it reads them: a tag changes no
point, no measure, no count and no refusal. An operation that carries tags onto what it makes puts them in notes around
whole parts, so that its result without its notes is what it gives for the recipe without tags. Each face is matched to
the recipe's surfaces by `Surf.same`, since the boundary's surfaces are those of the recipe scaled and scaled back,
which may be written differently.

## Main definitions

* `LeanKernel.FaceTags`: a face of a boundary, by its surface and side, with its tags.
* `LeanKernel.Brep.faceSides`: the surface and side of each face, in the order of `Brep.faces`.
* `LeanKernel.Brep.faceTags`: the tags of each face, in the order of `Brep.faces`.
* `LeanKernel.Brep.edgeTags`: the faces of each edge, with its place among the edges between them.
* `LeanKernel.Solid.withTagsIn`: a part that an operation adds, with the tags it may carry.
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

/-- `s.withTagsIn l named` is `s` with a note of those tags of `l` that each surface of `s` carries in a recipe whose
surfaces, with their tags, are `named` (`Solid.surfTags`), where that recipe has the surface. A part that an operation
adds to that recipe with this note gives no face on one of the recipe's own surfaces a tag it did not have. -/
def Solid.withTagsIn (s : Solid) (l : List String) (named : List (Surf × List String)) : Solid :=
  if l.isEmpty then s else
    let sides := (Solid.surfsOf s).filter fun t => named.any fun (u, _) => (t.same u).isSome
    s.withTags (l.filter fun tag => sides.all fun t => (t.tagsIn named).contains tag)

/-- `r.tagsIn s` is, for each surface that the refusal `r` is about, the tags of the parts of the recipe `s` that have
it (`Surf.tagsIn`). A refusal of `Brep.make s` gives its surfaces at the size of `s`. -/
def Refusal.tagsIn (r : Refusal) (s : Solid) : List (List String) :=
  let named := s.surfTags
  r.operands.filterMap fun | .surf t => some (t.tagsIn named) | _ => none

end LeanKernel
