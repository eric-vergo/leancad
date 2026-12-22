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
* `LeanKernel.Tol.short`: the width below which a place is too small to trace a curve in.
* `LeanKernel.Tol.way`: the tolerance within which two computed directions are the same direction.
* `LeanKernel.Tol.offFace`: how far off a hollow face a step along it is taken, relative to the face's curvature.
* `LeanKernel.Tol.side`: the fraction of a face's size within which a point is not told to be past its surface's apex.
* `LeanKernel.Tol.aligned`: the tolerance within which a seam runs along a frame's axis or halfway between two.
* `LeanKernel.Tol.tiny`: what keeps a quotient of floats finite where its divisor is zero.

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

/-- The width of a place below which a curve in it is not traced. Two roots nearer than `10⁻⁷` count as one where a curve is
traced, and points nearer than `corner` as one point, whatever the size of the place. Parts far smaller than the solid
that they belong to can lie wholly within that, and then what they have in common is lost. So this is more than a hundred
times `corner`. -/
def short : Float := 128 * corner

/-- The tolerance within which a direction computed at such a point is taken to be the same as another, as an angle or
relative to its speed. It equals `corner` for the same reason, since the directions change over a length of no less than
one unit. -/
def way : Float := corner

/-- How far off a hollow face a step along it is taken, as a part of what the face curves away from its tangent. The
step is exact. It tests what lies between the face and a rounder shape tangent to it there, and it misses that only
where the radii differ by less than four parts in a million, where the test refuses. -/
def offFace : Rat := 1 / 1000000

/-- The fraction of a face's size within which a point of it is not told to lie on one side of its surface's apex rather
than at it. Points of a face are known to some units of `rounding`, so this is wide by a factor of a million, and a face
that goes on past the apex goes far further. -/
def side : Float := 2 ^ (-30 : Float)

/-- The difference of a direction's two coordinates within which a seam is taken to run halfway between the axes of its
frame. It only makes the writer choose another direction for the seam, so it is wide. -/
def aligned : Float := 2 ^ (-10 : Float)

/-- What is added to a divisor that is zero or positive, to keep the quotient finite. It changes no divisor that is not
nearly zero. -/
def tiny : Float := 2 ^ (-1000 : Float)

end LeanKernel.Tol
