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
/-- A cone `d` that goes over into a bore `c`. -/
def bore : Res Solid := turned [(0, 0), (7, 4), (1, 5), (1, 4)]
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
  ("a ball too small to reach over a chamfer", chamfered, across "b" "d" 1, ["does not reach over the face"], some (1 + root 2 / 2)),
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

/-! ### Any section -/

def number (s : String) : Surd := match s.splitOn "/" with
  | [a, b] => q a.toInt! b.toNat!
  | _ => q s.toInt!

/-- The leg of an outline that `x,y` or `A,cx,cy,ccw,x,y` says, a line, or an arc about `(cx, cy)`. -/
def leg (s : String) : Leg := match s.splitOn "," with
  | ["A", a, b, c, x, y] => .arc (number a, number b) (c == "1") (number x, number y)
  | l => match l.map number with | [x, y] => .to (x, y) | _ => .to (0, 0)

/-- The solid with the outline `l`, turned about the z-axis where `turn` holds, and 10 long otherwise. -/
def shaped (turn : Bool) (l : String) : Res Solid := feature (name := "p") do
  match (l.splitOn " ").map leg with
  | .to a :: legs => if turn then revolvedPath a legs letters else return extrudedPath a legs 0 10 letters
  | _ => refuse .invalid "an outline starts at a point"

/-- The faces over the sides that the letters `l` name, as `c,g`. -/
def named (l : String) : List FacePick := match (l.splitOn ",").map ("p." ++ ·) with
  | a :: more => [.face a more]
  | [] => []

/-- What a round between two faces makes, across with a radius, or over a middle face where one is named. -/
def rounding (a m b : String) (r : Surd) (s : Solid) : Res Solid :=
  if m.isEmpty then s.filletedAcross (named a) (named b) r else s.filletedOver (named a) (named m) (named b)

/-- Outlines, turned or not, with the two faces, the one between them or none, the radius, and the volume that is left. It is that of
the outline on which the arc of a ball takes the place of what is between, as a program of its own finds it: it rolls the ball in the
plane and knows neither the kernel nor its rule. Where it finds no ball, there is no volume, and the round has to be refused. -/
def sections : List (String × Bool × String × String × String × String × Surd × String) := [
  ("an L", false, "0,0 10,0 10,4 5,4 5,10 0,10", "b", "", "c", q 1, "697.853982"),
  ("a boss", true, "0,0 10,0 10,2 4,2 4,8 0,8", "b", "", "c", q 1, "916.728780"),
  ("a crooked strip", false, "0,6 7,0 6,3 9,0 10,5 9,7 8,10", "b", "", "a", q 1 2, "514.225673"),
  ("a pocket, one side", false, "0,0 11,0 11,6 9,6 9,4 4,4 4,6 0,6", "f", "", "c,g", q 3 2, "555.171459"),
  ("a pocket over its floor", false, "0,0 11,0 11,6 9,6 9,4 4,4 4,6 0,6", "d", "", "c,g", q 3 2, "555.171459"),
  ("a pocket with walls of two heights", false, "0,0 11,0 11,7 9,7 9,4 4,4 4,6 0,6", "f", "", "g", q 3 2, "575.171459"),
  ("an L with a slope, over it", false, "0,0 10,0 10,3 9,4 5,4 5,10 0,10", "b", "", "d", q 2, "691.415927"),
  ("an L with a slope, too small", false, "0,0 10,0 10,3 9,4 5,4 5,10 0,10", "b", "", "d", q 1, ""),
  ("an L, large", false, "0,0 10,0 10,4 5,4 5,10 0,10", "b", "", "c", q 3, "680.685835"),
  ("an L, past a wall", false, "0,0 10,0 10,4 5,4 5,10 0,10", "b", "", "c", q 9 2, ""),
  ("an L, its corner filled", false, "0,0 10,0 10,4 5,4 5,10 0,10", "d", "", "e", q 2, "691.415927"),
  ("a sharp corner", false, "0,0 10,0 7,4 8,10 0,10", "a", "", "b", q 1 2, "787.767872"),
  ("a valley, its far edge", false, "0,0 6,3 12,0 12,8 0,8", "e", "", "a", q 1 2, "778.497970"),
  ("over a dome", false, "0,0 10,0 9,7 A,5,7,1,1,7", "b", "", "d", q 21 5, "767.257832"),
  ("over a dome less than half round", false, "0,0 10,0 9,7 A,5,6,1,1,7", "b", "", "d", q 21 5, "767.257832"),
  ("over a dome more than half round", false, "0,0 10,0 9,7 A,5,8,1,1,7", "b", "", "d", q 21 5, "767.257832"),
  ("half a dome", false, "0,0 10,0 10,7 A,5,7,1,0,7", "a", "b", "d", 0, "839.048623"),
  ("over a bump", false, "0,0 10,0 10,8 A,9,9,1,8,10 0,10", "b", "", "d", q 4, "965.663706"),
  ("over a round pit", false, "0,0 10,0 10,2 6,2 A,5,2,0,4,2 2,2 2,10 0,10", "c", "", "f", q 3, ""),
  ("a flanged sleeve, its rim", true, "2,0 10,0 10,2 4,2 4,8 2,8", "b", "", "c", q 1, "816.197815"),
  ("a flanged sleeve, its foot", true, "2,0 10,0 10,2 4,2 4,8 2,8", "d", "", "e", q 1, "824.288114"),
  ("a channel, its foot", false, "0,0 10,0 10,6 8,6 8,2 2,2 2,8 0,8", "f", "", "g", q 1, "397.853982"),
  ("an L with a slope, past it", false, "0,0 10,0 10,3 9,4 5,4 5,10 0,10", "d", "", "b", q 5 2, "686.587385"),
  ("a step in a thin wall", false, "0,0 6,0 6,4 10,4 10,6 4,6 4,2 0,2", "c", "", "d", q 1 2, "279.463495"),
  ("a quarter disc", false, "0,0 10,0 10,10 0,10", "b", "", "c", q 10, "785.398163"),
  ("a floor and a mound before a wall", false, "0,0 10,0 10,2 7,2 A,4,-2,1,1,2 1,4 0,4", "c", "", "d", q 1, "260.970532"),
  ("a floor and a mound", false, "0,0 10,0 10,2 7,2 A,4,-2,1,1,2 0,1", "c", "", "d", q 1, "235.970532"),
  ("a leaning floor and a mound", false, "0,0 10,0 10,1 7,2 A,4,-2,1,1,2 0,1", "c", "", "d", q 1, "220.886908"),
  ("a rib with a top in two pieces", false, "0,0 10,0 10,2 6,2 6,8 23/4,8 23/4,63/8 11/2,63/8 11/2,8 4,8 4,2 0,2", "d", "e,i", "j", 0, "315.707963"),
  ("a rib with a groove in its top", false, "0,0 10,0 10,2 6,2 6,8 23/4,8 23/4,31/4 11/2,63/8 11/2,79/10 4,79/10 4,2 0,2", "d", "i", "j", 0, "313.707963"),
  ("section c1.77", false, "3,4 3,2 12,0 11,9 9,11 5,10 8,3", "f", "c", "d", 0, "236.483492"),
  ("section c1.37", true, "1,0 8,0 7,12 3,12 23/12,11", "e", "", "a", q 4, "1974.568773"),
  ("section c1.93", false, "0,0 1,0 1,1 2,1 2,0 4,0 4,-2 6,-2 6,0 7,0 7,9 0,9", "k", "", "l", q 1 2, "659.463495"),
  ("section c1.15", false, "6,10 2,6 1,3 11,3 5,5", "d", "", "e", q 3, "244.360540"),
  ("section c1.20", true, "2,0 4,0 17/2,1 13,0 14,0 14,8 9,8 7,6 5,8 2,8", "a,d", "b", "j", 0, "254.276614"),
  ("section c1.130", false, "6,10 0,10 5,0 7,6", "d", "", "b", q 5 2, "241.980602"),
  ("section c1.26", false, "10,5 12,6 6,6 5,8 3,3 1,2", "a", "f", "b", 0, "16.275543"),
  ("section c1.85", false, "7,11 2,8 1,5 6,1 5,4 11,8 12,11", "g", "", "a", q 5, "508.306446"),
  ("section c1.126", true, "1,0 7,0 7,7 10,9 4,8 5/2,8 1,7", "a", "", "c", q 4, ""),
  ("section c1.8", false, "6,12 3,12 3,10 0,9 6,5 9,11", "a", "f", "b", 0, ""),
  ("section a1.46", false, "12,12 2,12 1,5 5,7 5,3 8,0 A,-7/2,5,1,9,6", "c", "", "d", q 3 2, "728.747218"),
  ("section a1.17", false, "0,0 A,9/2,18,1,9,0 9,13/2 6,8 0,8", "b", "", "c", q 3, "725.037681"),
  ("section a1.1", false, "0,1 3,1 A,15/4,1/2,1,3,0 8,0 A,17/4,5/2,1,8,5 0,5", "a", "", "f", q 1 4, "396.581424"),
  ("section a1.10", true, "11,4 12,3 11,10 A,15/2,9,1,4,8", "d", "", "a", q 6, "2284.424595"),
  ("section a1.25", false, "1,7 2,0 10,0 A,12,-3/2,0,12,1", "d", "b", "a", 0, "246.054483"),
  ("section a1.47", false, "0,1 -1,-1 1,0 6,0 A,13,7/2,0,6,7 7,13 5,10 0,10", "h", "", "c", q 2, "582.431766"),
  ("section a1.54", true, "4,0 7,0 10,1 13,0 14,0 A,2,3,1,14,6 4,6", "a,d", "", "c", q 3, "3335.110544"),
  ("section a1.18", false, "3,9 2,7 1,3 A,3/2,11/2,1,4,5 12,11", "e", "", "d", q 2, ""),
  ("section a1.12", true, "0,0 6,0 6,4 5,4 5,5 2,5 A,11/8,13/4,1,0,9/2", "d", "", "e", q 6, "")]

/-- Bars with blocks joined, `+`, or cut away, `-`, by their two corners, and the volume of the bar less what one ball leaves over its
whole length, or none where that is refused: a round that is possible on a part of the length only is never made there alone. -/
def blocked : List (String × String × List String × String × String × String × Surd × String) := [
  ("a notch at the end of a rib", "0,0 10,0 10,2 6,2 6,8 4,8 4,2 0,2", ["-5,7,8,7,9,11"], "d", "e", "f", 0, ""),
  ("a notch in the middle of a rib", "0,0 10,0 10,2 6,2 6,8 4,8 4,2 0,2", ["-5,7,4,7,9,6"], "d", "e", "f", 0, ""),
  ("a boss beside a chamfer", "0,0 10,0 10,9 9,10 0,10", ["+9,7,4,11,8,6"], "b", "", "d", q 3, ""),
  ("a boss on a rib", "0,0 10,0 10,2 6,2 6,8 4,8 4,2 0,2", ["+9/2,7,1,11/2,9,2"], "d", "e", "f", 0, ""),
  ("a notch across a chamfer", "0,0 10,0 10,9 9,10 0,10", ["-19/2,8,4,11,11,6"], "b", "", "d", q 3, ""),
  ("a notch along a part of an edge", "0,0 10,0 10,10 0,10", ["-9,9,1,11,11,3"], "b", "", "c", q 3, ""),
  ("a notch at the end of a step", "0,0 10,0 10,9 9,9 9,10 0,10", ["-9,8,7,11,11,11"], "b", "", "e", q 4, ""),
  ("a small rib on a slope", "0,0 10,0 10,2 4,2 2,4 2,10 0,10", ["+1,1,4,9/2,5/2,6"], "c", "", "e", q 4, ""),
  ("blocks g1.23", "0,0 10,0 10,8 6,8 6,3 4,3 4,8 0,8", ["-25/8,13/8,1,29/8,53/8,3", "+33/8,37/8,3,49/8,53/8,7"], "d", "e", "f", 0, "714.292037"),
  ("blocks g1.33", "0,0 10,0 10,2 3,2 3,1 2,1 2,10 0,10", ["-33/8,53/8,49/8,61/8,57/8,57/8"], "c", "", "f", q 3, "379.314165"),
  ("blocks g1.53", "0,0 10,0 10,9 9,9 9,10 0,10", ["-45/8,45/8,25/8,69/8,57/8,33/8", "-61/8,37/8,1,77/8,41/8,3"], "b", "", "e", q 5, "939.849541"),
  ("blocks g1.70", "0,0 10,0 10,2 3,2 3,1 2,1 2,10 0,10", ["+17/8,33/8,1,41/8,57/8,3"], "c", "", "f", q 2, "386.584073"),
  ("blocks g1.80", "0,0 10,0 10,2 6,2 6,8 4,8 4,2 0,2", ["+17/8,45/8,73/8,45/8,49/8,81/8"], "d", "e", "f", 0, "316.747026"),
  ("blocks g1.85", "0,0 10,0 10,2 2,2 2,10 0,10", ["+45/8,25/8,3,53/8,33/8,7"], "c", "", "d", q 3, "383.314165"),
  ("blocks g1.86", "0,0 10,0 10,2 4,2 2,4 2,10 0,10", ["+5/8,9/8,3,53/8,61/8,7", "+1/8,9/8,-1,5/8,33/8,4"], "c", "", "e", q 4, "486.164276"),
  ("blocks g1.91", "0,0 10,0 10,2 3,2 3,1 2,1 2,10 0,10", ["+1/8,45/8,25/8,49/8,57/8,81/8"], "c", "", "f", q 3, "422.978228"),
  ("a block that stands out past the side of a rib", "0,0 10,0 10,2 6,2 6,8 4,8 4,2 0,2", ["-25/8,33/8,1/8,33/8,45/8,25/8", "+25/8,57/8,9/8,33/8,69/8,25/8"], "d", "e", "f", 0, ""),
  ("a pocket behind the wall over a part", "0,0 10,0 10,2 4,2 2,4 2,10 0,10", ["-9/8,29/8,-1,49/8,41/8,4"], "c", "", "e", q 4, ""),
  ("a boss before one side of a rib and a notch in the other", "0,0 10,0 10,2 8,2 6,8 4,8 2,2 0,2", ["+49/8,37/8,3,53/8,73/8,7", "-17/8,53/8,3,41/8,69/8,7"], "d", "e", "f", 0, ""),
  ("a notch in a corner", "0,0 10,0 10,10 0,10", ["-77/8,49/8,1,89/8,85/8,3"], "b", "", "c", q 2, "")]

def withBlocks (l : String) (blocks : List String) : Res Solid := do
  (blocks.zipIdx).foldlM (init := ← shaped false l) fun s (t, k) => do
    let [a, b, c, d, e, f] := ((t.drop 1).toString.splitOn ",").map number | refuse .invalid "a block has two corners"
    let t' := (block (vec a b c) (vec d e f)).called s!"k{k}"
    return if t.startsWith "-" then s \ t' else s ∪ t'

/-! ### One solid, written in several orders -/

def cube (n : String) (a b c d e f : Surd) : Solid := (block (vec a b c) (vec d e f)).called n
def long (l : List P2) (lo hi : Surd) : Res Solid := feature (name := "p") do return extruded l lo hi letters
def cutter (h : Surd) : Solid := cube "t" 9 9 (-1) 12 12 h
def above : Solid := cube "o" 1 1 12 11 11 20
def corner : Res Solid := bar [(0, 0), (10, 0), (10, 2), (2, 2), (2, 10), (0, 10)]

/-- Solids that are written in several ways each, with a tool that ends in the gap over the part or beyond, sides of a tool that show no
face, another part on the surfaces of the first, and parts in pieces. All ways of a line have to give the volume that is next to it,
by hand, or all have to be refused. -/
def orders : List (String × List (Res Solid) × (Solid → Res Solid) × String) := [
  ("a step, with another part over a gap", [do return ((← box) ∪ above) \ cutter 11, do return ((← box) \ cutter 25) ∪ above,
    do return above ∪ ((← box) \ cutter 10)], across "b" "c" 4, "1765.663706"),
  ("a step, with another part on a web", [do return (((← box) ∪ above) ∪ cube "w" 4 4 9 5 5 13) \ cutter 11,
    do return (((← box) \ cutter 25) ∪ above) ∪ cube "w" 4 4 9 5 5 13], across "b" "c" 4, "1767.663706"),
  ("two parts one behind the other, on the same surfaces", [do return (← box) ∪ (← long [(0, 0), (10, 0), (10, 10), (0, 10)] 12 20),
    do return (← long [(0, 0), (10, 0), (10, 10), (0, 10)] 0 20) \ cube "s" (-1) (-1) 10 11 11 12], across "b" "c" 3, "1765.234502"),
  ("a rib in two pieces", [do return (← rib) \ cube "s" 3 2 4 7 9 6, do return (← rib) \ cube "s" 3 2 4 7 20 6],
    over "d" "e" "f", "292.566371"),
  ("a rib with a bar over a gap", [do return (← rib) ∪ cube "o" 0 9 0 10 12 10, do return cube "o" 0 9 0 10 12 10 ∪ (← rib)],
    over "d" "e" "f", "615.707963"),
  ("a corner, with another part over a gap", [do return (← corner) ∪ cube "o" 0 0 12 6 6 20, do return cube "o" 0 0 12 6 6 20 ∪ (← corner)],
    across "c" "d" 3, "667.314165"),
  ("a hidden block with sides in the way of the ball", [do return (← box) ∪ cube "o" 3 3 3 (q 19 2) (q 19 2) 6,
    do return cube "o" 3 3 3 (q 19 2) (q 19 2) 6 ∪ (← box), box], across "b" "c" 3, "980.685835"),
  ("a shallow slot across a rib", [do return (← rib) \ cube "s" 3 (q 15 2) 4 7 9 6, do return (← rib) \ cube "s" 3 (q 15 2) 4 7 20 6],
    over "d" "e" "f", "")]

/-- Solids of which another part buries a face or what is between, from 4 to 6 of a length of 10, with the volume `a + b·π` by hand. The
round stops there, as that of the edge of a block does. -/
def buried : List (String × Res Solid × (Solid → Res Solid) × Int × Int) :=
  let bar_ := cube "t" (-1) (q 17 2) 4 11 11 6
  let edge := do return (← box) ∪ bar_
  [("a rib between two blocks", do return ((← bar [(0, 0), (10, 0), (10, 2), (6, 2), (6, q 15 2), (3, q 15 2), (3, 2), (0, 2)]) ∪
      (cube "t" 5 1 4 8 9 6)) ∪ (cube "u" 1 7 4 8 9 6), over "d" "e" "f", 374, 9),
    ("a step in a block", do return (← stepped) ∪ bar_, across "b" "e" 4, 902, 32),
    ("an edge in a block, from face to face", edge, across "b" "c" 3, 958, 18),
    ("an edge in a block", edge, fun s => s.filletedOn [.edge "p.b" "p.c" (count := 2)] 3, 958, 18)]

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
  let told := fun (s : Res Solid) => match exact s with
    | .ok r => ((r.volume.decimal? 6).getD "?", "")
    | .error e => ("", e.why)
  let right := fun (what : String) (s : Res Solid) (v : String) => do
    let (got, why) := told s
    if got != v then say s!"FAIL {what}: {got}{why}, not {v}"
    return if got == v then 0 else 1
  for (what, turn, l, a, m, b, r, v) in sections do
    failed := failed + (← right what (shaped turn l >>= rounding a m b r) v)
    -- The two faces the other way round give the same, words and all.
    if told (shaped turn l >>= rounding a m b r) != told (shaped turn l >>= rounding b m a r) then
      failed := failed + 1; say s!"FAIL {what}: another answer the other way round"
  for (what, l, blocks, a, m, b, r, v) in blocked do
    let s := withBlocks l blocks
    failed := failed + (← right what (s >>= rounding a m b r) v) + (← right s!"{what}, the other way round" (s >>= rounding b m a r) v)
  for (what, l, op, v) in orders do
    for (s, k) in l.zipIdx do failed := failed + (← right s!"{what}, way {k}" (s >>= op) v)
  -- Where the two faces meet in an edge, this is the round of that edge.
  for (what, s, a, also, b, r) in [("a block", box, "b", [], "c", (3 : Surd)), ("a corner", corner, "c", [], "d", 3), ("a rib", rib, "c", ["p.g"], "d", 2),
      ("a rim", disc, "b", [], "c", 1), ("the foot of a boss", boss, "c", [], "d", q 1 2), ("a dovetail", dovetail, "d", [], "e", q 1 2),
      ("a bore narrower than the ball", bore, "c", [], "d", q 3 2)] do
    let edge := do (← s).filletedOn [.edge s!"p.{a}" s!"p.{b}"] r
    if (exact edge).toOption.isNone || told edge != told (do (← s).filletedAcross [.face s!"p.{a}" also] (face b) r) then
      failed := failed + 1; say s!"FAIL {what}: not the round of the edge"
  let accepted := (ranges.flatMap fun (what, s, op, l, whole, k) => l.map fun r =>
      (s!"{what} with {r}", s >>= op r, Val.ofSurd (q whole + q k * r * r) - Val.ofSurd (q k * r * r / 4) * Val.pi)) ++
    (widths.map fun w => (s!"a rib {2 * w} wide", wide w >>= over "d" "e" "f",
      Val.ofSurd (200 + 10 * w * (12 - 2 * w)) + Val.ofSurd (5 * w * w) * Val.pi)) ++
    buried.map fun (what, s, op, a, k) => (what, s >>= op, Val.ofSurd (q a) + Val.ofSurd (q k) * Val.pi)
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
