import LeanKernel.Ops

/-!
# Recipes of threads, pipes and spline outlines

In this file we define the recipes of the shapes that the kernel computes in floating point alone: threads, pipes along a
path, and solids of a smooth outline through points. A recipe holds the numbers as they are given, and what is made of it
is approximate, whatever it is joined to. No `Solid` is made from one.

## Main definitions

* `LeanKernel.Approx`: such a recipe.
* `LeanKernel.Approx.Path`: the middle line of a pipe.
* `LeanKernel.Approx.Hand`, `LeanKernel.Approx.Side`: which way a thread winds, and whether it is on a bolt or in a nut.

## Tags

thread, pipe, spline, floating point, recipe
-/

namespace LeanKernel

open Solid (P2)

namespace Approx

/-- Which way a thread winds: a right-handed one goes away from who turns it clockwise. -/
inductive Hand where
  | right
  | left
deriving BEq, DecidableEq, Repr, Inhabited

/-- Whether a thread is the outside one of a bolt, or the inside one of a nut. The inside one is given as the body that is cut away. -/
inductive Side where
  | outside
  | inside
deriving BEq, DecidableEq, Repr, Inhabited

/-- A step of the middle line of a pipe: straight to a point, along the circle through a point to another one, or along the circle that
goes on in the direction in which the step before ends, to a point. -/
inductive Leg where
  | line (to : P3)
  | arc (through to : P3)
  | turn (to : P3)
deriving BEq, Repr, Inhabited

/-- The middle line of a pipe. It has no corner. Where it ends at its start, the pipe is closed. -/
inductive Path where
  /-- From a point along lines and arcs, each going on in the direction in which the one before it ends. -/
  | legs (start : P3) (legs : List Leg)
  /-- Straight from point to point, with each corner between the first and the last replaced by an arc of the radius `bend`. -/
  | bent (points : List P3) (bend : Surd)
  /-- The smooth curve through the points: a cubic spline whose curvature has no jump. -/
  | through (points : List P3)
deriving BEq, Repr, Inhabited

end Approx

/-- A shape that is computed in floating point. Threads stand on the plane `z = 0` about the z axis, and outlines are given in
that plane. -/
inductive Approx where
  /-- A thread with flanks at 60 degrees to each other, a crest as wide as an eighth of the pitch, and the depth `depth`, or five eighths
  of the height of the sharp profile, as ISO 68-1 has it, where that is zero. An outside thread is smaller in radius by
  `clearance`, and an inside one larger. -/
  | threadOf (diameter pitch length : Surd) (hand : Approx.Hand) (side : Approx.Side) (clearance depth : Surd)
  /-- A pipe about `path` with the outer radius `radius` and flat ends. It has a bore that leaves the thickness `wall`, or none where
  that is zero. -/
  | pipeOf (path : Approx.Path) (radius wall : Surd)
  /-- The smooth closed outline through the points, from the height `lo` to `hi`. -/
  | extrudedOf (points : List P2) (lo hi : Surd)
  /-- The same outline revolved about the y axis of its plane by an angle in degrees, right-handed. -/
  | revolvedOf (points : List P2) (degrees : Rat)
deriving BEq, Repr, Inhabited

namespace Approx

/-- What the shape is called in a sentence. -/
def told : Approx → String
  | threadOf .. => "a thread"
  | pipeOf .. => "a pipe"
  | extrudedOf .. => "an extruded smooth outline"
  | revolvedOf .. => "a revolved smooth outline"

/-- The names of the faces of the shape. Those of an inside thread are the ones they have in the nut, so its `root` is where
it is widest. -/
def faceNames : Approx → List String
  | threadOf .. => ["crest", "flank", "root", "start", "end"]
  | pipeOf _ _ wall => if wall.isZero then ["outside", "start", "end"] else ["outside", "inside", "start", "end"]
  | extrudedOf .. => ["wall", "bottom", "top"]
  | revolvedOf _ a => if a = 360 then ["wall"] else ["wall", "start", "end"]

end Approx
end LeanKernel
