import LeanKernel.Tags

/-!
# The names of the faces line up with the faces

`Brep.faceTags` names the faces of a boundary, and a reader matches each name to a face by its place in `Brep.faces`.
In this file we state that the two lists line up: they have the same length, and each name gives the surface and the
side of the face in its place.

## Main statements

* `LeanKernel.Spec.faceTagsAligned`: the names of `Brep.faceTags` and the faces of `Brep.faces` line up, entry for entry.

## Tags

tag, name, face, provenance
-/

namespace LeanKernel

namespace Spec

/-- Where the faces of the boundary `b` are `fs`, the names that `b.faceTags s` gives line up with them, for any recipe
`s`: there are as many, and the name in each place gives the surface of `b` and the side of the face in that place. -/
def faceTagsAligned : Prop := ∀ (b : Brep) (s : Solid) (fs : List Face), b.faces = .ok fs →
  (b.faceTags s).map (fun t => (b.surfs[t.surf]?, t.out)) = fs.map fun f => (some f.surf, f.out)

end Spec

/-- The hypothesis of `Spec.faceTagsAligned` can be met: a boundary with no face has faces. -/
example : (⟨[], [], [], .exact⟩ : Brep).faces = .ok [] := rfl

end LeanKernel
