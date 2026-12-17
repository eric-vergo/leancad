/-
Bodies between two flat sections with flat walls, convex: told exactly, by their planes.
-/
import LeanKernel.Edit
namespace LeanKernel.Solid

/-- The body between two flat sections, each by its corners in the order they go round. With as many corners they are
joined in step. Else each side goes to what of the other section is furthest out its way: a corner, by a triangle, or a
side along it, by a trapezoid; so joined they are the two's hull. Every wall has to be flat and none to turn in:
`Net.loft` has the others. -/
def loft (a b : List P3) : Res Solid := do
  let body := hull (a ++ b)
  let .prim faces _ := body | throw "a loft of no body"
  -- On how many of the hull's faces some corners are, all of them.
  let on := fun (l : List P3) => (faces.filter fun (s, _) => l.all fun p => s.side p = 0).length
  if on a = 0 || on b = 0 then throw "a section of a loft that is not flat, or not at its end"
  if !(sides a ++ sides b).all fun (p, q) => on [p, q] ≥ 2 then throw "a section of a loft that turns in"
  if a.length = b.length && !((sides a).zip (sides b)).all fun ((p, q), (r, s)) => on [p, q, r, s] ≥ 1 then
    throw "a wall of a loft that is not flat, or turns in"
  return body

end LeanKernel.Solid
