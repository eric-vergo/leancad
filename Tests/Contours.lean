import LeanKernel.Contours

/-!
# Drawing up contours

A squared figure eight and an island in a hole, with both directions of the source contours.
-/

namespace ContourTests
open LeanKernel Solid

/-- A rectangle, counterclockwise. -/
private def box (a b c d : Surd) : List P2 := [(a, b), (c, b), (c, d), (a, d)]

/-- The lower hole comes before the outline, the upper one after it. -/
private def eight : Bool :=
  let rim := box 0 0 4 8
  let low := box 1 1 3 3
  let high := box 1 5 3 7
  let expected : Perforated := ⟨rim, [low.reverse, high.reverse]⟩
  match outlines [low, rim.reverse, high] with
  | .ok [o] => o == expected
  | _ => false

/-- A second contour wound the same way as the first keeps the centre filled. -/
private def filled : Bool :=
  let rim := box 0 0 4 4
  (outlines [rim ++ [(0, 0)], box 1 1 3 3]).toOption == some [⟨rim, []⟩]

/-- Two separate pieces, one with its own hole. The larger rim comes first. -/
private def pieces : Bool :=
  let left := box 0 0 4 4
  let right := box 5 0 6 4
  let hole := box 1 1 3 3
  (outlines [right, left.reverse, hole]).toOption ==
    some [⟨left, [hole.reverse]⟩, ⟨right, []⟩]

/-- Rims of equal area are kept in input order. -/
private def equalAreas : Bool :=
  let a := box 0 0 2 2
  let b := box 3 0 5 2
  (outlines [b, a]).toOption == some [⟨b, []⟩, ⟨a, []⟩]

/-- The island goes back in after its surrounding hole has been cut. -/
private def island : Bool :=
  let rim := box 0 0 8 8
  let hole := (box 1 1 7 7).reverse
  let inner := box 2 2 6 6
  let centre := (box 3 3 5 5).reverse
  match outlines [centre, inner, hole, rim] with
  | .ok os =>
    let s := unions (os.map fun o => o.extrude 0 2)
    os == [⟨rim, [hole]⟩, ⟨inner, [centre]⟩] &&
      s.holds (vec (1 / 2) 4 1) && !s.holds (vec (3 / 2) 4 1) &&
      s.holds (vec (5 / 2) 4 1) && !s.holds (vec 4 4 1)
  | _ => false

/-- A corner on a side, an overlap and a single crossing contour must all be refused. -/
private def rejected : Bool :=
  let a := box 0 0 4 4
  [[[]], [a, a], [a, [(4, 2), (5, 1), (5, 3)]], [a, box 2 2 6 6],
    [[(0, 0), (4, 4), (0, 4), (5, 0)]]].all fun l =>
    (outlines l).toOption.isNone

example : eight = true := by decide +kernel
example : equalAreas = true := by decide +kernel
example : pieces = true := by decide +kernel
example : filled = true := by decide +kernel
example : rejected = true := by decide +kernel
example : island = true := by decide +kernel

end ContourTests
