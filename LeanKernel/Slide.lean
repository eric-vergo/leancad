import LeanKernel.Spin

/-!
# Swept volumes of translation

In this file we compute exactly the region a solid sweeps as it translates along a line segment. For each convex part,
it is the smallest convex solid that contains the part at its start and at its end. For a polyhedron, that is the convex
hull of its vertices in both positions. For an ellipsoid, it is the ellipsoid in both positions together with the
elliptic cylinder of the lines in the direction of translation that are tangent to it, between the plane where they
touch it at the start and the plane where they touch it at the end. When the ellipsoid is mapped to a sphere, the lines
in the direction of translation that are tangent to the sphere touch it along the great circle perpendicular to that
direction, and the cylinder is the sphere's shadow.

## Main definitions

* `LeanKernel.Solid.slidEgg`: the region swept by a translated ellipsoid.
* `LeanKernel.Solid.slid`: the region swept by a translated union of convex parts.

## Tags

swept volume, translation, convex hull, ellipsoid, elliptic cylinder
-/
namespace LeanKernel.Solid

/-- `slidEgg c u v w d` is the region swept by the ellipsoid with centre `c` and mutually perpendicular semi-axes `u`,
`v` and `w` as it translates by `d`. -/
def slidEgg (c u v w d : P3) : Res Solid := do
  let axes := [u, v, w]
  -- `way` is the translation in the coordinates where the ellipsoid is the unit sphere. There `a` and `b` are
  -- perpendicular to it and to each other, `unit` scales them to unit length, and `out` maps them back to the
  -- ellipsoid.
  let way := vec (d.dot u / u.dot u) (d.dot v / v.dot v) (d.dot w / w.dot w)
  let some a := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map (way.cross ·) |>.find? (· != vec 0 0 0)
    | refuse .invalid "a slide by nothing" [.point d]
  let b := way.cross a
  let unit := fun (x : P3) => do return x.smul (1 / (← rootOf "the length of a way square to a slide" (x.dot x)))
  let out := fun (x : P3) => u.smul x.x + v.smul x.y + w.smul x.z
  -- Its shadow along `d` is the ellipse where the lines touch it, projected onto the plane perpendicular to `d`.
  let square := fun (x : P3) => x - d.smul (x.dot d / d.dot d)
  let shadow := Surf.tube c (square (out (← unit a))) (square (out (← unit b)))
  -- The plane through `c` that contains the ellipse where they touch it. Its normal `n` is the image of `way`, the
  -- normal of that great circle's plane in the sphere's coordinates.
  let n := (List.zip axes [way.x, way.y, way.z]).foldl (fun acc (x, k) => acc + x.smul (k / x.dot x)) (vec 0 0 0)
  -- Every point of the ellipsoid is no farther from its centre than the sum of the lengths of its three semi-axes.
  let reach := (axes.map fun x => Iv.sqrtHi (Iv.ofSurd (x.dot x)).hi).foldl (· + ·) 0
  let held := fun (at_ : P3) => (Box.point at_).grow reach
  let egg := fun (at_ : P3) => prim [(.egg at_ u v w, false)] (some (held at_))
  let both := some ((held c).join (held (c + d)))
  let between := prim [(shadow, false), (.plane (-n) (-(n.dot c)), false), (.plane n (n.dot (c + d)), false)] both
  return egg c ∪ egg (c + d) ∪ between

/-- `slidSide sides d u` is where the plane `u` goes when a convex part slides by `d`, given the surfaces `sides` of the
part, each with the side it is on (`Solid.oriented`). A face that looks along `d` goes with the part, and one that looks
back or stands along `d` stays in its plane. Of a surface that is not a plane it tells nothing, unless nothing moves. -/
def slidSide (sides : List (Surf × Bool)) (d : P3) (u : Surf) : List Surf :=
  if d == vec 0 0 0 then [u] else sides.filterMap fun (s, flip) => match s with
    | .plane n e => if (s.same u).isNone then none else
      let way := n.dot d
      some (.plane n (if (if flip then -way else way).sign > 0 then e + way else e))
    | _ => none

/-- `slid s d` is the region swept by `s` as it translates by `d`, where `s` is a union of convex parts, each a
polyhedron, an ellipsoid or a ball. The flat faces keep their names (`slidSide`). A part bounded by planes
alone that is not shown to have an end (`Solid.bounded`) is refused as `unclosed`, about its planes. -/
def slid : Solid → P3 → Res Solid
  | .union s t, d => do return (← slid s d) ∪ (← slid t d)
  | .note n s, d => do return .note (n.moved (slidSide s.oriented d)) (← slid s d)
  | s, d => do
    if d == vec 0 0 0 then return s
    if let some sides := flatSides s then
      -- Its corners give its hull only where it has an end.
      unless s.bounded do refuseIn "slid" .unclosed "a solid slid that goes on without end; cut it off, for instance by `∩` with a block" (s.surfsOf.map .surf)
      return (slidHull (cornersOf sides) d).markedAs s (slidSide s.oriented d)
    match s with
    | .prim [(.egg c u v w, false)] _ => slidEgg c u v w d
    | .prim [(.sphere c r2, false)] _ =>
      let r ← rootOf "a ball's radius" r2
      slidEgg c (vec r 0 0) (vec 0 r 0) (vec 0 0 r) d
    | _ => refuseIn "slid" .unsupported "a solid slid that is not of convex parts of flat sides, ellipsoids and balls"

end LeanKernel.Solid
