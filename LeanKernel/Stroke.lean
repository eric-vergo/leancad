import LeanKernel.Contours

/-!
# A minimum feature size for polygonal lettering

Measure from each vertex to every closed side that does not end there.
Use the perpendicular projection when it lies on the side and the nearer
endpoint otherwise. Squared lengths suffice for the comparison.

This is a conservative rule for chords. It also rejects short edges and
narrow gaps between outlines. At corners the two incident sides meet, so
no positive separation between them is required.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- Compare the squared distance to a segment with a squared threshold.
The direction of the segment is (u, v) and the vertex relative to its
first endpoint is (x, y). -/
def clearsSide (w2 u v x y : Rat) : Bool :=
  let d := u * u + v * v
  let t := x * u + y * v
  if t ≤ 0 then decide (w2 ≤ x * x + y * y)
  else if d ≤ t then decide (w2 ≤ (x - u) * (x - u) + (y - v) * (y - v))
  else decide (w2 * d ≤ (x * v - y * u) * (x * v - y * u))

/-- Check the edge length and clearance from every other vertex in the glyph. -/
def wideSide (vs : List (Rat × Rat)) (w2 : Rat) (edge : (Rat × Rat) × (Rat × Rat)) : Bool :=
  let a := edge.1
  let b := edge.2
  let u := b.1 - a.1
  let v := b.2 - a.2
  decide (w2 ≤ u * u + v * v) && vs.all fun p =>
    decide (p = a ∨ p = b) || clearsSide w2 u v (p.1 - a.1) (p.2 - a.2)

/-- Test the scaled contours of one glyph in face units, including holes and
islands. An empty glyph such as a space has no features to test. -/
def wide (loops : List (List (Rat × Rat))) (least : Rat) : Bool :=
  let vs := loops.flatten
  let w2 := least * least
  decide (0 < least) && loops.all fun l =>
    decide (3 ≤ l.length) && (Solid.sides l).all (wideSide vs w2)

end LeanKernel.Lettering
