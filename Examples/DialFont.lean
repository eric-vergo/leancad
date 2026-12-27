import Examples.DialCell
import Examples.DialNumerals

/-!
# Dial Numerals

Each character names its own relief. Decimal characters use the outlines of the regular
formula face, with each quadratic segment retained as a parabola. The cell has the
width of the digit advance. Coordinates in the table are half font units, including
the implied midpoints between consecutive off-curve points.

Redistributors of this example must include DialNumerals-OFL.txt with the digit data.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- A table of character reliefs in local dial coordinates. -/
abbrev Font := Char → Solid

/-- Read the relief for a character. -/
def glyph (font : Font) (c : Char) : Solid := font c

namespace Numerals

/-- A digit advances 500 font units. Put the horizontal axis 320 units above the baseline. -/
def place (p : Point) : Solid.P2 :=
  (.ofRat (p.1 / 1000 : Rat), .ofRat ((p.2 - 640) / 1000 : Rat))

/-- Keep the points to the left of a directed line in the horizontal plane. -/
private def left (a b : Point) : Surf × Bool :=
  let x := b.2 - a.2
  let y := a.1 - b.1
  let h := x * a.1 + y * (a.2 - 640)
  (.plane (vec (.ofRat x) (.ofRat y) 0) (.ofRat (h / 1000 : Rat)), false)

/-- Extrude one convex piece. The common prism supplies the top and bottom. -/
private def pillar (points : List Point) : Solid :=
  .prim ((Solid.sides points).map fun (a, b) => left a b) none

/-- `Solid.parabolic` takes the three controls of a quadratic Bézier. Intersect its
interior with the side of the chord containing the pole to get the cap. -/
private def cap (a p b : Point) : Bool × Solid :=
  let turnsLeft := decide ((b.1 - a.1) * (p.2 - a.2) > (b.2 - a.2) * (p.1 - a.1))
  let side := if turnsLeft then left a b else left b a
  (turnsLeft, Solid.prim [side] none ∩ Solid.parabolic (place a) (place p) (place b))

/-- Fill one contour. The outside runs clockwise and each hole counterclockwise.
A cap on the outside of the chord polygon adds material, one on the inside cuts it. -/
def fill (hole : Bool) (c : Contour) : Solid :=
  let points := c.edges.map Edge.tip
  let flats := c.pieces.map fun part => pillar (part.map fun i => points.getD i (0, 0))
  let caps := (Solid.sides c.edges).filterMap fun (e, f) =>
    f.pole.map fun p => cap e.tip p f.tip
  let (added, cut) := caps.partition fun t => t.1 != hole
  Solid.cuts (Solid.unions (flats ++ added.map Prod.snd)) (cut.map Prod.snd)

/-- The vertical walls of the glyph before clipping it to the height of the relief. -/
def columns (c : Char) : Solid :=
  match table c with
  | [] => Solid.unions []
  | rim :: holes => Solid.cuts (fill false rim) (holes.map (fill true))

end Numerals

/-- The formula digits raised one unit, with any holes cut through. Every other
character has an empty relief. -/
def formula : Font := fun c => clip (Numerals.columns c)

end LeanKernel.Dial
