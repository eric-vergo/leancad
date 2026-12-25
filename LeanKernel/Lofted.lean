import LeanKernel.Edit

/-!
# Exact convex lofts

In this file we define the convex body with planar walls between two planar sections, computed exactly from its
planes. Lofts with ruled or concave walls are in `Loft.lean`.

## Main definitions

* `LeanKernel.Solid.loft`: the exact convex body between two planar sections.

## Tags

loft, convex hull, planar section
-/

namespace LeanKernel.Solid

/-- `loft a b` is the body between two planar sections, each given by its vertices in order around it. With the same
number of vertices they are joined pairwise. Otherwise each side goes to the part of the other section farthest out in
its direction: to a vertex by a triangle, or to a parallel side by a trapezoid. Joined that way they form the convex
hull of both. Every wall must be planar and none concave. `Net.loft` handles the others. Sections that together span
no solid, such as two in one plane, are refused as their hull is, about their vertices. -/
def loft (a b : List P3) : Res Solid := Res.during "loft" do
  let body := hull (a ++ b)
  -- Sections that together span no solid give a hull that is refused, and the loft passes its refusal on.
  if let .refused why := body then throwThe Refusal (why.calledAs "loft" "hull")
  let .prim faces _ := body | refuse .invalid "a loft of no body"
  -- `on l` is the number of the hull's faces that all the vertices `l` lie on.
  let on := fun (l : List P3) => (faces.filter fun (s, _) => l.all fun p => s.side p = 0).length
  if on a = 0 || on b = 0 then refuse .invalid "a section of a loft that is not flat, or not at its end: the points of each section have to lie in one plane, with the other section on one side of it"
  if !(Solid.sides a ++ Solid.sides b).all fun (p, q) => on [p, q] ≥ 2 then refuse .invalid "a section of a loft that turns in: this loft takes convex sections"
  if a.length = b.length && !((Solid.sides a).zip (Solid.sides b)).all fun ((p, q), (r, s)) => on [p, q, r, s] ≥ 1 then
    refuse .invalid "a wall of a loft that is not flat, or turns in: each side of a section and the side of the other that it is joined to have to lie in one plane"
  return body

end LeanKernel.Solid
