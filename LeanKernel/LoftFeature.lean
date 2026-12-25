import LeanKernel.Planes
import LeanKernel.Several

/-!
# Lofts as features

In this file we define what a part is written with where a feature of it is a loft:

    def horn : Res Loft.Built := feature do Loft.body [.square 40 0, .circle 15 60] (skin := .straight)
    def spout : Res Loft.Built := feature do
      return (← base) ∪ (← Loft.body [.circle 10 0, .square 8 30] (plane := ← (← base).faceFrame (.face "base.top")))

`Loft.through` gives a loft in coordinates. Here it stands on a plane and is a recipe (`Loft.Built`), to which solids can be joined.

## Main definitions

* `LeanKernel.Loft.body`: a loft on a plane.

## Tags

loft, feature, plane
-/

namespace LeanKernel.Loft

/-- `Loft.body l` is the loft through the outlines `l`, from the lowest up, as `Loft.through` makes it, with their heights along the normal of
`plane`. -/
def body (l : List Outline) (skin : Skin := .smooth) (matching : Matching := .leastTwist) (below above : End := .free)
    (plane : FaceFrame := .xy) : Res Built := do
  plane.check
  return Built.loft (← through l skin matching below above) { o := plane.o, i := plane.i, j := plane.j, k := plane.k }

end LeanKernel.Loft
