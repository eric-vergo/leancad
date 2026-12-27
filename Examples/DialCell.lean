import LeanKernel.Ops

/-!
# Raised lettering in a dial cell

The window has unit radial width and tangential width two. The disc ends at height zero.
The letter stands one unit above it.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- The closed prism above the rectangular opening. -/
def prism : Solid := Solid.block (vec 0 (-1) 0) (vec 1 1 1)

/-- Trim a relief to the prism, before placing it on the dial. -/
def clip (s : Solid) : Solid := s ∩ prism

/-- A polygonal character, from its first point and the remaining vertices in order. -/
def polygon (p : Solid.P2) (rest : List Solid.P2) : Solid :=
  Solid.extrude (p :: rest) 0 1

end LeanKernel.Dial
