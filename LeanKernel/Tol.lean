/-
The tolerances of what is found in floating point, each with what it is and why it is as large as it is. Nothing exact uses
them: only places that are known nearly, on curves that are followed, and which way such a place goes.

A solid is built from 16 to 32 across (`make` scales it so), so that a length here is a part of its size.
-/
namespace LeanKernel.Tol

/-- The rounding of a float: one in `2⁵²`. -/
def rounding : Float := 2 ^ (-52 : Float)

/-- How near two places found in floats in different ways are to be one. A root where two surfaces touch, a double one, is
found to no better than the square root of the rounding of its size, and two such finds are within twice that of the
largest size there is, 32: `2 · 32 · 2⁻²⁶ = 2⁻²⁰`. -/
def corner : Float := 2 * 32 * Float.sqrt rounding

/-- How near a way found at such a place is to be taken as along another, as a part of a turn or of how fast it goes: as
near as the place itself is known, by the same, as the ways bend over no less than the size of one across. -/
def way : Float := corner

end LeanKernel.Tol
