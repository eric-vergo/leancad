import LeanKernel.Across
import LeanKernel.Outlined
import LeanKernel.Step

/-!
# Rounds between faces that need not meet

In this file we round between two faces with a chamfer, a round, a step, a groove or a web between them, and over a face between two
others: the top of a rib, the floor of a slot, the rim of a disc and the end of a tube. The volumes are those of the cross-section
drawn by hand, with the ball's centre worked out from the two or three distances and the area, or the volume it sweeps about the
axis, summed along its outline. Radii from the least that reaches over what is between to the greatest that the faces have room
for all have to be made, as have rounds over ribs of many widths. Each new face has to lean as its two neighbours do where it meets them.

## Tags

fillet, face blend, full round, name, refusal, test
-/

open LeanKernel Solid

namespace AcrossTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

/-- The solid of `s`, named as the feature `f`. -/
def of (f : String) (s : Solid) : Res Solid := feature (return s) f

/-- The wall over each side of an outline is called by a letter, in order: `p.a`, `p.b` and so on. -/
def letters : List String := "abcdefghijkl".toList.map toString

/-- An outline, 10 long. -/
def bar (l : List P2) : Res Solid := feature (name := "p") do return extruded l 0 10 letters
/-- An outline of radii and heights, turned about the z-axis. -/
def turned (l : List P2) : Res Solid := feature (name := "p") do return revolved l letters

def face (s : String) : List FacePick := [.face s!"p.{s}"]
def across (a b : String) (r : Surd) (s : Solid) : Res Solid := s.filletedAcross (face a) (face b) r
def over (a m b : String) (s : Solid) : Res Solid := s.filletedOver (face a) (face m) (face b)

def box : Res Solid := bar [(0, 0), (10, 0), (10, 10), (0, 10)]
/-- A block with an edge chamfered: `c` lies between the side `b` and the top `d`. -/
def chamfered : Res Solid := bar [(0, 0), (10, 0), (10, 9), (9, 10), (0, 10)]
/-- A block with a step between the side `b` and the top `e`. -/
def stepped : Res Solid := bar [(0, 0), (10, 0), (10, 9), (9, 9), (9, 10), (0, 10)]
/-- A floor `c` and a wall `h`, with a groove in the floor whose far side is `g`. -/
def grooved : Res Solid := bar [(0, 0), (10, 0), (10, 2), (4, 2), (4, 1), (3, 1), (3, 2), (2, 2), (2, 10), (0, 10)]
/-- A floor `c` and a wall `f`, with a groove where they would meet. -/
def undercut : Res Solid := bar [(0, 0), (10, 0), (10, 2), (3, 2), (3, 1), (2, 1), (2, 10), (0, 10)]
/-- A floor `c` and a wall `e` with a slope between them. -/
def sloped : Res Solid := bar [(0, 0), (10, 0), (10, 2), (4, 2), (2, 4), (2, 10), (0, 10)]
/-- A plate with a rib that has the sides `d` and `f` and the top `e`: upright, narrower at the top, and wider at the top. -/
def rib : Res Solid := bar [(0, 0), (10, 0), (10, 2), (6, 2), (6, 8), (4, 8), (4, 2), (0, 2)]
def tapered : Res Solid := bar [(0, 0), (10, 0), (10, 2), (8, 2), (6, 8), (4, 8), (2, 2), (0, 2)]
def dovetail : Res Solid := bar [(0, 0), (10, 0), (10, 2), (6, 2), (8, 8), (2, 8), (4, 2), (0, 2)]
/-- The upright rib with its top edges chamfered: the top is `f`, and the sides are `d` and `h`. -/
def eased : Res Solid := bar [(0, 0), (10, 0), (10, 2), (6, 2), (6, q 39 5), (q 29 5, 8), (q 21 5, 8), (4, q 39 5), (4, 2), (0, 2)]
/-- A slot with the walls `d` and `f` and the floor `e`. -/
def slot : Res Solid := bar [(0, 0), (10, 0), (10, 8), (6, 8), (6, 3), (4, 3), (4, 8), (0, 8)]
def disc : Res Solid := turned [(0, 0), (5, 0), (5, 2), (0, 2)]
def tube : Res Solid := turned [(3, 0), (5, 0), (5, 8), (3, 8)]
/-- A boss `e` on a plate `c` with a slope `d` at its foot. -/
def boss : Res Solid := turned [(0, 0), (10, 0), (10, 2), (4, 2), (3, 3), (3, 8), (0, 8)]
/-- A cone `e` on a plate `c` with a groove around its foot. -/
def cone : Res Solid := turned [(0, 0), (10, 0), (10, 2), (7, 2), (7, 1), (6, 1), (3, 7), (0, 7)]
/-- A plate with a groove around, with the walls `d` and `f` and the floor `e`. -/
def ringed : Res Solid := turned [(0, 0), (10, 0), (10, 6), (8, 6), (8, 3), (6, 3), (6, 6), (0, 6)]

/-- A rod with its end chamfered, and a round pocket with a slope between its wall `d` and its floor `f`. -/
def rodEnd : Res Solid := turned [(0, 0), (5, 0), (5, 7), (4, 8), (0, 8)]
def bowl : Res Solid := turned [(0, 0), (10, 0), (10, 8), (6, 8), (6, 4), (4, 2), (0, 2)]

/-- A ball, and a ring, over a plate, each on a neck. -/
def knob : Res Solid := do
  return (← of "plate" (cylinder (vec 0 0 0) (vec 0 0 2) 12)) ∪ (← of "neck" (cylinder (vec 0 0 1) (vec 0 0 6) 1)) ∪
    (← of "ball" (ball (vec 0 0 8) 4))
def bead : Res Solid := do
  return (← of "plate" (cylinder (vec 0 0 0) (vec 0 0 2) 12)) ∪ (← of "neck" (cylinder (vec 0 0 1) (vec 0 0 5) 6)) ∪
    (← of "bead" (ring (vec 0 0 5) (vec 0 0 1) 6 1))

/-- A rod of radius 2 over a plate, on a web. -/
def rod : Res Solid := do
  return (← of "plate" (block (vec (-10) 0 0) (vec 10 2 10))) ∪ (← of "rod" (cylinder (vec 0 8 0) (vec 0 8 10) 2)) ∪
    (← of "web" (block (vec (q (-1) 2) 2 0) (vec (q 1 2) 7 10)))
def rodRound (r : Surd) (s : Solid) : Res Solid := s.filletedAcross [.face "plate.back"] [.face "rod.wall"] r

/-- A block with an edge rounded to 1, or a corner filled to 1. -/
def rounded1 : Res Solid := feature (name := "old") do (← box).filletedOn [.edge "p.b" "p.c"] 1
def filled1 : Res Solid := feature (name := "old") do
  (← bar [(0, 0), (10, 0), (10, 2), (2, 2), (2, 10), (0, 10)]).filletedOn [.edge "p.c" "p.d"] 1

/-- The part of `s` up to a plane that leans over its end. -/
def leaning (s : Res Solid) : Res Solid := do return (← s) ∩ (← of "end" (halfSpace (vec (-1) 0 2) 10))

/-- `s` moved, and turned by an angle with the cosine 3/5 about one axis and one with the cosine 5/13 about another. -/
def moved (s : Res Solid) : Res Solid := do
  let (c, d) := (q 3 5, q 4 5)
  let (e, f) := (q 5 13, q 12 13)
  (← s).placed (vec 7 (-3) 2) (vec c d 0) (vec (-(d * e)) (c * e) f) (vec (d * f) (-(c * f)) e)

/-- What is rounded, with the volume that is left and the number of seams, from the cross-section by hand. -/
def volumes : List (String × Res Solid × (Solid → Res Solid) × String × Nat) := [
  ("two faces that meet", box, across "b" "c" 2, "991.415927", 2),
  ("over a chamfer", chamfered, across "b" "d" 3, "980.685835", 2),
  ("over a chamfer, the faces the other way round", chamfered, across "d" "b" 3, "980.685835", 2),
  ("over a chamfer, as far as the faces go", chamfered, across "b" "d" 9, "826.172512", 2),
  ("over a step", stepped, across "b" "e" 4, "965.663706", 2),
  ("over an old round", rounded1, across "b" "c" 3, "980.685835", 2),
  ("in a corner over an old one", filled1, across "c" "d" 3, "379.314165", 2),
  ("over a groove, onto the floor past it", grooved, fun s => s.filletedAcross [.face "p.c" ["p.g"]] (face "h") 5, "413.650459", 2),
  ("over a groove in the corner", undercut, across "c" "f" 3, "379.314165", 2),
  ("over a slope", sloped, across "c" "e" 4, "394.336294", 2),
  ("a boss, over the slope at its foot", boss, across "c" "e" 2, "816.554616", 2),
  ("a cone, over the groove at its foot", cone, across "c" "f" 3, "941.061329", 2),
  ("a rod and the plate under it, on both sides of a web", rod, rodRound 3, "649.285128", 4),
  ("a ball and the plate under it, over a neck", knob, fun s => s.filletedAcross [.face "plate.top"] [.face "ball.wall"] 3,
    "1319.608507", 2),
  ("a ring and the plate under it, over a neck", bead, fun s => s.filletedAcross [.face "plate.top"] [.face "bead.wall"] 2,
    "1445.980367", 2),
  ("over a chamfer, up to a leaning end", leaning chamfered, across "b" "d" 3, "731.332959", 2),
  ("over a chamfer, turned", moved chamfered, across "b" "d" 3, "980.685835", 2),
  ("a rib", rib, over "d" "e" "f", "315.707963", 2),
  ("a rib, turned", moved rib, over "d" "e" "f", "315.707963", 2),
  ("a rib with a leaning end", leaning rib, over "d" "e" "f", "236.780972", 2),
  ("a rib with chamfered edges", eased, over "d" "f" "h", "315.707963", 2),
  ("a rib that is narrower at the top", tapered, over "d" "e" "f", "436.294996", 2),
  ("a rib that is wider at the top", dovetail, over "d" "e" "f", "398.748323", 2),
  ("the floor of a slot", slot, over "d" "e" "f", "704.292037", 2),
  ("the rim of a disc", disc, over "a" "b" "c", "144.198173", 2),
  ("the end of a tube", tube, over "b" "c" "d", "391.336795", 2),
  ("the end of a rod, over its chamfer, into half a ball", rodEnd, across "b" "d" 5, "497.418837", 1),
  ("the floor of a pocket, over the slope at its foot", bowl, across "d" "f" 5, "1999.299381", 2),
  ("the floor of a groove around", ringed, over "d" "e" "f", "1639.939173", 2)]

/-- The radius of a round over a face, by hand. -/
def radii : List (String × Res Solid × (String × String × String) × String) := [
  ("a rib", rib, ("d", "e", "f"), "1"),
  ("a rib that is narrower at the top", tapered, ("d", "e", "f"), "1.387425887"),
  ("a rib that is wider at the top", dovetail, ("d", "e", "f"), "2.162277660")]

/-- Radii from one end of what fits to the other, all of which have to be made, with the volume by hand: a corner of two walls at
right angles, rounded with `r`, is `r² (1 - π/4)` off the square of side `r`. It comes off the block's 1000 or is added to the 360 of the
floor and the wall, whatever lies between the two faces. -/
def ranges : List (String × Res Solid × (Surd → Solid → Res Solid) × List Surd × Int × Int) := [
  ("over a chamfer", chamfered, across "b" "d", [1 + root 2 / 2, 2, 3, q 9 2, 6, 8, q 99 10, 10], 1000, -10),
  ("over a step", stepped, across "b" "e", [2 + root 2, 4, 6, 8, q 99 10, 10], 1000, -10),
  ("over an old round", rounded1, across "b" "c", [q 11 10, 2, 5, 10], 1000, -10),
  ("over a slope", sloped, across "c" "e", [2 + root 2, 4, 5, 6, 7, q 79 10, 8], 360, 10),
  ("over a groove in the corner", undercut, across "c" "f", [1, q 3 2, 3, 5, q 79 10, 8], 360, 10),
  ("in a corner over an old one", filled1, across "c" "d", [q 11 10, 2, 5, 8], 360, 10)]

/-- Half the widths of ribs with the height 6 over a plate of 200, all of which have to be rounded over, with `w (12 - (2 - π/2) w)`
in the cross-section. -/
def widths : List Surd := [q 1 100, q 1 2, 1, root 2, 2, 3, q 9 2]
def wide (w : Surd) : Res Solid :=
  bar [(0, 0), (10, 0), (10, 2), (5 + w, 2), (5 + w, 8), (5 - w, 8), (5 - w, 2), (0, 2)]

/-- What is refused, words of the refusal, and the radius that it says fits. -/
def refusals : List (String × Res Solid × (Solid → Res Solid) × List String × Option Surd) := [
  ("a ball too small to reach over a chamfer", chamfered, across "b" "d" 1, ["reaches over"], some (1 + root 2 / 2)),
  ("one too small to reach over a step", stepped, across "b" "e" 3, ["does not reach over the face"], some (2 + root 2)),
  ("one too large for a face", chamfered, across "b" "d" 11, ["does not fit a face"], some 10),
  ("one too large for a wall", sloped, across "c" "e" 9, ["does not fit a face"], some 8),
  ("one too large for the plate under a rod", rod, rodRound 9, ["does not fit a face"], some (q 33 4)),
  ("parallel faces", box, across "b" "d" 3, ["parallel", "round over the face between them"], none),
  ("a shoulder between two cylinders", (turned [(0, 0), (5, 0), (5, 4), (3, 4), (3, 9), (0, 9)]), across "b" "d" 1, ["parallel"], none),
  ("two cylinders that cross", do return (← of "x" (cylinder (vec 0 0 0) (vec 10 0 0) 2)) ∪ (← of "y" (cylinder (vec 5 0 0) (vec 5 0 8) 1)),
    fun s => s.filletedAcross [.face "x.wall"] [.face "y.wall"] (q 1 2), ["share a cross-section"], none),
  ("a middle that goes up to the one and down to the other", stepped, over "b" "d" "e", ["no ball touches all three"], none),
  ("a middle that is not between the two", rib, over "d" "a" "top", ["the middle face does not lie between"], none),
  ("one face for both", rib, over "d" "e" "d", ["one face is picked for both sides"], none),
  ("no radius", box, across "b" "c" 0, ["not above 0"], none),
  ("no face", box, fun s => s.filletedAcross [] (face "b") 1, ["no face is picked"], none),
  ("a hole where the round would start", do return (← sloped) \ (← of "hole" (cylinder (vec (q 11 2) 0 5) (vec (q 11 2) 3 5) 1)),
    across "c" "e" 4, ["cannot be made"], none)]

/-- `seams s made` is how many edges of the solid `made` lie between a face on a surface that `s` has too and one on a
surface that it has not, with the two leaning alike there. A round makes two, one on either side, and half a ball that
touches a face in a point one. -/
def seams (s made : Solid) : Res Nat := do
  let (b, b') := (← Brep.make s, ← Brep.make made)
  let new := fun (t : Surf) => !b.surfs.any fun u => (t.same u).isSome
  return b'.edges.countP fun e => match e.uses.filterMap (b'.surfs[·.surf]?) with
    | [t, u] => new t != new u && ((t.grad e.mark).cross (u.grad e.mark)).isZero
    | _ => false

def exact (s : Res Solid) : Res Report := do
  let r ← (← Brep.make (← s)).measure
  if r.exactness != .exact then refuse .undecided "its volume is not exact"
  return r

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, s, op, v, k) in volumes do
    match exact (s >>= op), (do let s ← s; seams s (← op s) : Res Nat) with
    | .ok r, .ok n =>
      unless r.volume.decimal? 6 == some v do failed := failed + 1; say s!"FAIL {what}: {r.volume.decimal? 6}, not {v}"
      unless n == k do failed := failed + 1; say s!"FAIL {what}: {n} smooth seams"
    | .error e, _ | _, .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  let accepted := (ranges.flatMap fun (what, s, op, l, whole, k) => l.map fun r =>
      (s!"{what} with {r}", s >>= op r, Val.ofSurd (q whole + q k * r * r) - Val.ofSurd (q k * r * r / 4) * Val.pi)) ++
    widths.map fun w => (s!"a rib {2 * w} wide", wide w >>= over "d" "e" "f",
      Val.ofSurd (200 + 10 * w * (12 - 2 * w)) + Val.ofSurd (5 * w * w) * Val.pi)
  for (what, s, v) in accepted do
    match exact s with
    | .ok r => unless (r.volume - v).isZero do failed := failed + 1; say s!"FAIL {what}: {r.volume}, not {v}"
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  for (what, s, (a, m, b), v) in radii do
    match (do (← s).radiiOver (face a) (face m) (face b) : Res (List Surd)) with
    | .ok [r] => unless (Iv.ofSurd r).decimal? 9 == some v || toString r == v do failed := failed + 1; say s!"FAIL {what}: the radius {r}, not {v}"
    | .ok l => failed := failed + 1; say s!"FAIL {what}: {l.length} radii"
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  for (what, s, op, words, fits) in refusals do
    match s >>= op with
    | .ok _ => failed := failed + 1; say s!"FAIL {what}: not refused"
    | .error e =>
      unless words.all fun w => (e.why.splitOn w).length > 1 do failed := failed + 1; say s!"FAIL {what}: {e.why}"
      if let some x := fits then
        unless (e.why.splitOn "fits").length > 1 && e.numbers.getLast? == some x do
          failed := failed + 1; say s!"FAIL {what}: {e.why}, where {x} fits"
  say s!"rounds between faces: {failed} failed"
  return failed

end AcrossTests
