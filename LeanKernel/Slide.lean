/-
What a solid passes through as it slides along a line, exactly: of each convex part, by the least convex solid that holds
it where it starts and where it stops. Of flat sides, that is the hull of its corners at both. Of an ellipsoid, it is the
ellipsoid at both and between them the cylinder of the lines along the way that touch it, from the plane where they touch it
at the start to where they do at the stop: stretched to a ball, the lines along the way that touch the ball touch it on the
great circle square to the way, and the cylinder is the ball's shadow.
-/
import LeanKernel.Spin
namespace LeanKernel.Solid

/-- What an ellipsoid of half axes `u`, `v` and `w` about `c`, square to one another, passes through as it slides by `d`. -/
def slidEgg (c u v w d : P3) : Res Solid := do
  let axes := [u, v, w]
  -- The way in the ball's own lengths, two ways square to it there and to each other, of one length, and those in the ellipsoid.
  let way := vec (d.dot u / u.dot u) (d.dot v / v.dot v) (d.dot w / w.dot w)
  let some a := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map (way.cross ·) |>.find? (· != vec 0 0 0) | throw "a slide by nothing"
  let b := way.cross a
  let unit := fun (x : P3) => do return x.smul (1 / (← rootOf "the length of a way square to a slide" (x.dot x)))
  let out := fun (x : P3) => u.smul x.x + v.smul x.y + w.smul x.z
  -- (Its shadow along `d`: the ellipse where the lines touch it, drawn square to `d`.)
  let square := fun (x : P3) => x - d.smul (x.dot d / d.dot d)
  let shadow := Surf.tube c (square (out (← unit a))) (square (out (← unit b)))
  -- The plane through `c` that holds where they touch it: `way` in the ball's own lengths.
  let n := (List.zip axes [way.x, way.y, way.z]).foldl (fun acc (x, k) => acc + x.smul (k / x.dot x)) (vec 0 0 0)
  -- (Each place of it is no further from its middle than its three half axes together are long.)
  let reach := (axes.map fun x => Iv.sqrtHi (Iv.ofSurd (x.dot x)).hi).foldl (· + ·) 0
  let held := fun (at_ : P3) => (Box.point at_).grow reach
  let egg := fun (at_ : P3) => prim [(.egg at_ u v w, false)] (some (held at_))
  let both := some ((held c).join (held (c + d)))
  let between := prim [(shadow, false), (.plane (-n) (-(n.dot c)), false), (.plane n (n.dot (c + d)), false)] both
  return egg c ∪ egg (c + d) ∪ between

/-- What a solid of convex parts passes through as it slides by `d`: parts of flat sides, ellipsoids and balls. -/
def slid : Solid → P3 → Res Solid
  | .union s t, d => do return (← slid s d) ∪ (← slid t d)
  | s, d => do
    if d == vec 0 0 0 then return s
    if let some sides := flatSides s then return slidHull (cornersOf sides) d
    match s with
    | .prim [(.egg c u v w, false)] _ => slidEgg c u v w d
    | .prim [(.sphere c r2, false)] _ =>
      let r ← rootOf "a ball's radius" r2
      slidEgg c (vec r 0 0) (vec 0 r 0) (vec 0 0 r) d
    | _ => throw "a solid slid that is not of convex parts of flat sides, ellipsoids and balls"

end LeanKernel.Solid
