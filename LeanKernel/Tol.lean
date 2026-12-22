/-!
# Floating-point tolerances

This file defines the tolerances for what is computed in floating point, each with what it measures and why it has the
size it has. They apply only to points that are known approximately, on curves that are traced, and to the direction a
curve goes at such a point. The one that an exact computation uses, `offFace`, says how far a test looks.

A solid is built between 16 and 32 units across, since `make` scales it to that size, so a length here is a fraction
of the solid's size.

## Main definitions

* `LeanKernel.Tol.rounding`: the machine epsilon of a float.
* `LeanKernel.Tol.corner`: the distance within which two computed points are the same point.
* `LeanKernel.Tol.way`: the tolerance within which two computed directions are the same direction.
* `LeanKernel.Tol.offFace`: how far off a hollow face a step along it is taken, relative to the face's curvature.

## Tags

tolerance, floating point, rounding error, double root
-/
namespace LeanKernel.Tol

/-- The machine epsilon of a float, `2⁻⁵²`. -/
def rounding : Float := 2 ^ (-52 : Float)

/-- The distance within which two points computed in floating point by different methods are taken to be the same
point. A double root, where two surfaces are tangent, is found only to within the square root of the rounding error
relative to its size, and two such results are within twice that at the largest size there is, 32:
`2 · 32 · 2⁻²⁶ = 2⁻²⁰`. -/
def corner : Float := 2 * 32 * Float.sqrt rounding

/-- The tolerance within which a direction computed at such a point is taken to be the same as another, as an angle or
relative to its speed. It equals `corner` for the same reason, since the directions change over a length of no less than
one unit. -/
def way : Float := corner

/-- How far off a hollow face a step along it is taken, as a part of what the face curves away from its tangent. The
step is exact. It tests what lies between the face and a rounder shape tangent to it there, and it misses that only
where the radii differ by less than four parts in a million, where the test refuses. -/
def offFace : Rat := 1 / 1000000

end LeanKernel.Tol
