import LeanKernel.ApproxFeature
import LeanKernel.Copies
import LeanKernel.Cutting
import LeanKernel.LoftCells
import LeanKernel.LoftShown
import LeanKernel.Holes
import LeanKernel.Threading

/-!
# Tests of threads, pipes and smooth outlines

In this file the shapes of `Approx` are drawn, measured and written, alone and joined to solids. The triangles have to
close up, and the approximate volume has to be told, which it is only where two computations of it agree. Shapes that cross
themselves have to be refused with a number, and that number has to work. All of it is in floating point, so it is no part of
`lake exe tests`.

## Tags

thread, pipe, spline, test, mesh, STEP, volume
-/

open LeanKernel Solid Loft

namespace ApproxTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

def plate : Res Solid := feature do return block (vec (-15) (-15) 0) (vec 15 15 8)
def head : Res Solid := feature do return block (vec (-8) (-8) (-6)) (vec 8 8 0)

def outside : Res Built := feature do Approx.thread 10 (3 / 2) 20
def leftHand : Res Built := feature do Approx.thread 10 (3 / 2) 20 (hand := .left)
def bolt : Res Built := feature do return (← head) ∪ (← Approx.thread 10 (3 / 2) 20)
def longBolt : Res Built := feature do return (← head) ∪ cylinder (vec 0 0 (-1)) (vec 0 0 12) 5 ∪
  (← Approx.thread 10 (3 / 2) 12 (clearance := 1 / 20) (plane := ⟨vec 0 0 11, vec 1 0 0, vec 0 1 0, vec 0 0 1⟩))
def tapped : Res Built := feature do
  return (← plate) \ (← Approx.thread 10 (3 / 2) 10 (side := .inside) (plane := ⟨vec 0 0 (-1), vec 1 0 0, vec 0 1 0, vec 0 0 1⟩))
def tappedLeft : Res Built := feature do
  return (← plate) \ (← Approx.thread 10 (3 / 2) 10 (hand := .left) (side := .inside) (clearance := 1 / 10)
    (plane := ⟨vec 0 0 (-1), vec 1 0 0, vec 0 1 0, vec 0 0 1⟩))

def bend : Approx.Path := .legs (vec 0 0 0) [.line (vec 0 0 10), .turn (vec 5 0 15), .line (vec 12 0 15)]
def elbow : Approx.Path := .bent [vec 0 0 0, vec 20 0 0, vec 20 20 0, vec 20 20 15] 5
def curve : Approx.Path := .through [vec 0 0 0, vec 10 0 5, vec 20 10 0, vec 30 0 0]
def loop : Approx.Path := .through [vec 20 0 0, vec 0 20 6, vec (-20) 0 0, vec 0 (-20) 6, vec 20 0 0]
def circle : Approx.Path := .legs (vec 10 0 0) [.arc (vec 0 10 0) (vec (-10) 0 0), .arc (vec 0 (-10) 0) (vec 10 0 0)]

/-- A ring of the radius 10 that stops a little short of closing. Its flat ends are in planes through its axis. -/
def ring : Approx.Path := .legs (vec (q 50 13) (q 120 13) 0) [.arc (vec 0 (-10) 0) (vec (q (-50) 13) (q 120 13) 0)]
/-- A frame whose ends face each other, 3 apart. -/
def frame : Approx.Path := .bent [vec 20 (q 3 2) 0, vec 20 20 0, vec (-20) 20 0, vec (-20) (-20) 0, vec 20 (-20) 0, vec 20 (q (-3) 2) 0] 5
/-- A path that comes over itself, 1 above. -/
def over : Approx.Path := .bent [vec 0 0 0, vec 20 0 0, vec 20 20 (q 1 2), vec 10 20 1, vec 10 (-20) 1] (q 3 2)

/-- Paths about which a pipe of the radius 30 crosses itself: at a bend, side by side, one over another, at an end that comes to a leg or to the
other end, and around a closed path. -/
def tightPaths : List Approx.Path := [elbow, curve, loop, circle, ring, over,
  .bent [vec 0 0 0, vec 40 0 0, vec 40 20 0, vec 0 20 0, vec 0 3 0, vec 20 3 0] 4,
  .bent [vec 0 0 0, vec 30 0 0, vec 30 7 0, vec 5 7 0] (q 7 2),
  .bent [vec 0 0 0, vec 30 0 0, vec 30 20 0, vec 12 20 2, vec 12 5 0] 3,
  .legs (vec 0 0 0) [.arc (vec 8 8 0) (vec 0 16 0), .turn (vec (-9) 5 0)],
  .through ((List.range 24).map fun (i : Nat) => (⟨.ofRat (floatRat (8 * (0.6 * i.toFloat).cos)), .ofRat (floatRat (8 * (0.6 * i.toFloat).sin)), q (i : Int)⟩ : P3)),
  .through [vec 0 0 0, vec 12 3 1, vec 3 11 4, vec (-2) 1 6, vec 9 (-4) 8]]

def egg : List P2 := [(10, 0), (13, 4), (10, 9), (6, 4)]
def star : List P2 := [(20, 0), (6, 6), (0, 20), (-6, 6), (-20, 0), (-6, -6), (0, -20), (6, -6)]

/-- Shapes that are drawn, measured and written. -/
def shapes : List (String × Res Built) := [
  ("an outside thread", outside),
  ("a left-handed thread", leftHand),
  ("a thread of less than a turn", Approx.thread 10 (3 / 2) 1),
  ("a fine thread of a stated depth", Approx.thread 30 1 6 (depth := q 1 2)),
  ("a bolt", bolt),
  ("a bolt with a shank", longBolt),
  ("a tapped plate", tapped),
  ("a plate with a left-handed thread", tappedLeft),
  ("a pipe of lines and a turn", Approx.pipe bend 2 (wall := 1)),
  ("a bent pipe", Approx.pipe elbow 2 (wall := q 1 2)),
  ("a bent bar", Approx.pipe elbow 2),
  ("a bar along a smooth curve", Approx.pipe curve 2),
  ("a pipe along a smooth curve", Approx.pipe curve 2 (wall := q 1 4)),
  ("a closed loop", Approx.pipe loop 2),
  ("a hollow closed loop", Approx.pipe loop 2 (wall := q 1 2)),
  ("a ring", Approx.pipe circle 3),
  ("a pipe through a plate", do return (← plate) ∪ (← Approx.pipe (.legs (vec 0 0 4) [.line (vec 0 0 20), .turn (vec 10 0 30)]) 3)),
  ("a channel through a plate", do return (← plate) \ (← Approx.pipe (.through [vec (-20) (-5) 4, vec 0 5 4, vec 20 (-5) 4]) 2)),
  ("an egg extruded", Approx.extruded egg 0 10),
  ("a star extruded on a plane", Approx.extruded star (-3) 5 (plane := ⟨vec 1 2 3, vec 1 0 0, vec 0 0 1, vec 0 (-1) 0⟩)),
  ("an egg revolved", Approx.revolved egg),
  ("an egg revolved by 90 degrees", Approx.revolved egg 90),
  ("an egg revolved by 300 degrees", Approx.revolved egg 300),
  ("a plate with a smooth hole", do return (← plate) \ (← Approx.extruded [(6, 0), (0, 8), (-6, 0), (0, -4)] (-1) 9))]

/-- The shapes whose files are written and read back. The others are left out for the work that it is. -/
def filed : List String := ["a thread of less than a turn", "a tapped plate", "a bent bar", "a ring", "a pipe through a plate",
  "a star extruded on a plane", "an egg revolved by 90 degrees"]

def contains (s t : String) : Bool := (s.splitOn t).length > 1

/-- What is wrong with the radius that a refusal names for a pipe about `p`, if anything: just below it the pipe is made, and just above it is not. -/
def misnamed (p : Approx.Path) : Option String :=
  match Approx.pipe p 30 with
  | .ok _ => some "a pipe of the radius 30 is not refused"
  | .error why => match why.why.splitOn "radius below " with
    | [_, t] =>
      let digits := t.toList.takeWhile fun c => c.isDigit || c == '.'
      let r := mkRat (Int.ofNat ((String.ofList (digits.filter (· != '.'))).toNat?.getD 0)) (10 ^ (digits.length - 1 - digits.idxOf '.'))
      if (Approx.pipe p (.ofRat (r * 9998 / 10000))) matches .error _ then some s!"just below the radius named it is refused: {why.why}"
      else if (Approx.pipe p (.ofRat (r * 1002 / 1000))) matches .ok _ then some s!"above the radius named it is made: {why.why}" else none
    | _ => some s!"no radius is named: {why.why}"

/-- What is wrong with a shape, if anything. -/
def fault (name : String) (r : Res Built) : Option String :=
  let tried : Except String Unit := do
    let b ← r.mapError (·.why)
    if b.mark != .approximate then throw "it is not marked approximate"
    if b.volumeWithin matches .ok _ then throw "it is given bounds"
    let (_, names) ← (b.faces).mapError (·.why)
    if names.any (·.isEmpty) then throw "a face without a name"
    let _ ← b.approximateVolume.mapError (·.why)
    if filed.contains name && !contains (← (b.step "shape").mapError (·.why)) "written, its edges fit within 1.E-7; the surfaces are not compared" then
      throw "a file that says something else of itself"
  match tried with
  | .ok _ => none
  | .error why => some why

/-- Refusals, each with words that have to be in its sentence. -/
def refusals : List (String × Res Built × List String) := [
  ("a pitch too small for its depth", Approx.thread 10 1 20 (depth := 1), ["would cross", "A pitch above 1.31"]),
  ("a pitch too large for the diameter", Approx.thread 2 4 20, ["cut to its axis", "a pitch below 1.84"]),
  ("no pitch", Approx.thread 10 0 20, ["pitch is 0"]),
  ("a bend tighter than the pipe", Approx.pipe elbow 6, ["bends with the radius 5", "below 5"]),
  ("a curve tighter than the pipe", Approx.pipe curve 9, ["it would cross itself", "A pipe of a radius below"]),
  ("two parts too close", Approx.pipe (.bent [vec 0 0 0, vec 20 0 0, vec 20 6 0, vec 0 6 0] 3) (q 31 10), ["cross itself"]),
  ("two parts side by side", Approx.pipe (.bent [vec 0 0 0, vec 40 0 0, vec 40 20 0, vec 0 20 0, vec 0 3 0, vec 20 3 0] 4) 2,
    ["too close to itself", "below 1.5"]),
  ("an open ring with no hole", Approx.pipe ring 10, ["bends with the radius 10.0000", "below 9.9999 fits"]),
  ("a wire over itself", Approx.pipe over 2, ["bends with the radius 1.5000", "below 0.5000 fits"]),
  ("a wall thicker than the radius that fits", Approx.pipe elbow 6 (wall := q 11 2), ["below 5.0000 fits, with a thinner wall"]),
  ("a bend that can be larger", Approx.pipe elbow 6, ["or bends of a radius above 6.0000"]),
  ("a path that crosses itself", Approx.pipe (.bent [vec 0 0 0, vec 20 0 0, vec 20 20 0, vec 10 20 0, vec 10 (-20) 0] 1) (q 1 2), ["a pipe of no radius fits"]),
  ("a clearance that leaves nothing", Approx.thread 2 (q 1 2) 20 (clearance := 1), ["nothing is left", "below 1.0000"]),
  ("a pitch too large for the diameter of a long thread", Approx.thread 2 4 200, ["below 1.8475 would do", "more than 60 turns"]),
  ("a depth beyond the axis", Approx.thread 2 4 20 (depth := 3), ["cut to its axis", "a depth below 1.0000"]),
  ("a corner", Approx.pipe (.legs (vec 0 0 0) [.line (vec 0 0 10), .line (vec 10 0 10)]) 1, ["corner of 90", "Approx.Path.bent"]),
  ("bends that do not fit", Approx.pipe (.bent [vec 0 0 0, vec 6 0 0, vec 6 6 0, vec 12 6 0] 5) 1, ["do not fit", "at most 3"]),
  ("a wall as thick as the pipe", Approx.pipe elbow 2 (wall := 2), ["no bore"]),
  ("an outline that crosses itself", Approx.extruded [(0, 0), (10, 10), (10, 0), (0, 10)] 0 1, ["crosses itself"]),
  ("an outline over the axis", Approx.revolved [(-2, 0), (5, 5), (8, 0)], ["comes to the axis"]),
  ("a plane that is no frame", Approx.thread 10 1 5 (plane := ⟨vec 0 0 0, vec 2 0 0, vec 0 1 0, vec 0 0 2⟩), ["length"]),
  ("a round", do (← tapped).filletedOn [.edge "plate.top" "plate.left"] 1, ["before the thread", "approximate"]),
  ("a shell", do (← outside).shelledOn [.face "outside.end"] 1, ["a thread, which is approximate"]),
  ("a named face", do let _ ← (← outside).faceFrame (.face "outside.end"); outside, ["exact"]),
  ("a split", do let _ ← (← outside).split (block (vec 0 0 0) (vec 9 9 9)); outside, ["exact"])]

/-- The numbers that the refusals above give: just within them, the shape can be made. -/
def mended : List (String × Res Built) := [
  ("the pitch above the one named", Approx.thread 10 (q 132 100) 20 (depth := 1)),
  ("the pitch below the one named", Approx.thread 2 (q 184 100) 20),
  ("the radius below the one named", Approx.pipe elbow (q 49 10)),
  ("the radius that leaves room", Approx.pipe (.bent [vec 0 0 0, vec 40 0 0, vec 40 20 0, vec 0 20 0, vec 0 3 0, vec 20 3 0] 4) (q 149 100)),
  ("an open ring", Approx.pipe ring 4),
  ("an open ring with next to no hole", Approx.pipe ring (q 999 100)),
  ("a frame of wire whose ends face each other", Approx.pipe frame 2),
  ("a wire just below the radius named", Approx.pipe over (q 4999 10000)),
  ("the larger bend", Approx.pipe (.bent [vec 0 0 0, vec 40 0 0, vec 40 30 0] (q 601 100)) 6),
  ("the depth below the one named", Approx.thread 2 4 20 (depth := q 99 100)),
  ("the bends that fit", Approx.pipe (.bent [vec 0 0 0, vec 6 0 0, vec 6 6 0, vec 12 6 0] 3) 1)]

/-- An approximate body beside an exact one. -/
def pair : Res Bodies := feature do ((← plate).bodies "plate").beside "wire" (← Approx.pipe curve 2)

/-! ### Threads on a chosen rod or through hole -/

private def rod : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 10) 5

private def pilotBlock : Res Solid := feature do
  return block (vec (-10) (-10) 0) (vec 10 10 10) \ cylinder (vec 0 0 (-2)) (vec 0 0 12) 4

private def endEdge : EdgePick := .edge "rod.bottom" "rod.wall"
private def pilotEdge : EdgePick := .edge "pilotBlock.bottom" "pilotBlock.piece2.wall"

private def screw : Res Built := feature do (← rod).threaded endEdge 10 (3 / 2) 10 (chamfer := 1)
private def nut : Res Built := feature do (← pilotBlock).tapped pilotEdge 10 (3 / 2) 10 (chamfer := 1 / 4)

/-- Material and empty space at points away from the surfaces, in the shape used for drawing. -/
private def samples (result : Res Built) (full empty : List Net.Pt) : Bool :=
  match result with
  | .error _ => false
  | .ok b => b.mark == .approximate && b.no.isNone && match b.shape with
    | .error _ => false
    | .ok s => full.all (fun p => s.side p < 0) && empty.all (fun p => s.side p > 0)

private def stopped (result : Res Built) (word : String) : Bool :=
  match result with
  | .error why => contains why.why word
  | .ok _ => false

private def pilot (x radius bottom : Surd) : Solid :=
  ((block (vec (-10) (-10) 0) (vec 10 10 10) \
    cylinder (vec x 0 bottom) (vec x 0 12) radius).called "pilotBlock")

/-- A through drill from a separate feature gives the pilot its own numbered wall. -/
private def holes : Res Solid := feature do
  (← plate).drilledOn (.face "plate.top") [(0, 0), (10, 0)] (.through 8)

/-- Along +x the cutter reaches its major radius at an integral number of pitches.
A quarter of a pitch later the flank has fallen by 3√3/16 pitches. Half a pitch
later the drill wall is exposed where the cutter is narrower than the drill. -/
private def coarseTap (diameter pitch drill : Surd) : String × (Unit → Bool) :=
  (s!"tap diameter {diameter}, pitch {pitch}, pilot {drill}", fun _ =>
    let r := diameter.float / 2
    let wall := drill.float / 2
    let p := pitch.float
    let flank := max wall (r - 3 * (3 : Float).sqrt * p / 16)
    let rows : List (Float × Float) :=
      [(r, 2 * p), (flank, 2.25 * p), (wall, 2.5 * p), (flank, 2.75 * p)]
    let nearWall := fun (offset : Float) => rows.map fun (x, z) => (⟨x + offset, 0, z⟩ : Net.Pt)
    samples ((pilot 0 (drill / 2) (-2)).tapped pilotEdge diameter pitch 10)
      (nearWall 0.0001) (nearWall (-0.0001)))

/-- The first twelve trials use coarse pitches and drill diameters from M3 to M12.
Sources for the test inputs in millimetres
* https://www.vandf.co.uk/design-data/metric-tapping-drill-sizes/
* https://www.thurmer.com/special-sizes-faq/

The next three try the diameter less the pitch. -/
private def drillTests : List (String × (Unit → Bool)) := [
  coarseTap 3 (1 / 2) (5 / 2),
  coarseTap (7 / 2) (3 / 5) (29 / 10),
  coarseTap 4 (7 / 10) (33 / 10),
  coarseTap (9 / 2) (3 / 4) (37 / 10),
  coarseTap 5 (4 / 5) (21 / 5),
  coarseTap 6 1 5,
  coarseTap 7 1 6,
  coarseTap 8 (5 / 4) (34 / 5),
  coarseTap 9 (5 / 4) (39 / 5),
  coarseTap 10 (3 / 2) (17 / 2),
  coarseTap 11 (3 / 2) (19 / 2),
  coarseTap 12 (7 / 4) (51 / 5),
  coarseTap (9 / 2) (3 / 4) (15 / 4),
  coarseTap 9 (5 / 4) (31 / 4),
  coarseTap 12 (7 / 4) (41 / 4),
  coarseTap 10 (3 / 2) 9,
  coarseTap 10 (3 / 2) (9999 / 1000),
  ("a thin blank clips the crests without changing the roots", fun _ =>
    let blank := (cylinder (vec 0 0 0) (vec 0 0 10) (99 / 20)).called "rod"
    samples (blank.threaded endEdge 10 (3 / 2) 10)
      [⟨4.9499, 0, 3⟩, ⟨4.188, 0, 3.75⟩]
      [⟨4.9501, 0, 3⟩, ⟨4.1882, 0, 3.75⟩]),
  ("radial clearance can move the root beyond the drill wall", fun _ =>
    samples ((pilot 0 (17 / 4) (-2)).tapped pilotEdge 10 (3 / 2) 10 (clearance := 1 / 5))
      [⟨5.2001, 0, 3⟩, ⟨4.3882, 0, 3.75⟩]
      [⟨5.1999, 0, 3⟩, ⟨4.388, 0, 3.75⟩]),
  ("a wide pilot with a chamfer keeps its wall past the entry", fun _ =>
    samples ((pilot 0 (17 / 4) (-2)).tapped pilotEdge 10 (3 / 2) 10 (chamfer := 1 / 4))
      [⟨5.21, 0, 0.05⟩, ⟨4.2501, 0, 3.75⟩]
      [⟨5.19, 0, 0.05⟩, ⟨4.2499, 0, 3.75⟩]),
  ("the pilot wall coincides with the root at exactly full depth", fun _ =>
    let radius := 5 - 15 * Surd.sqrtRat 3 / 32
    stopped ((pilot 0 radius (-2)).tapped pilotEdge 10 (3 / 2) 10) "coincide"),
  ("the pilot depth uses the full radial depth of the cutter", fun _ =>
    let d := Threading.depth 10 (3 / 2) (17 / 2) 0 .inside
    d.ratio * (15 * Surd.sqrtRat 3 / 32) == 3 / 4 && !d.shallow &&
      d.told == "Thread depth 92 % of full (pilot 8.5; full at 8.376)" &&
      contains d.hint "mm" && !contains d.hint "Below 50 %"),
  ("the rod depth measures the metal left above the root", fun _ =>
    let d := Threading.depth 10 (3 / 2) (99 / 10) 0 .outside
    (1 - d.ratio) * (15 * Surd.sqrtRat 3 / 32) == 1 / 20 && !d.shallow &&
      d.told == "Thread depth 94 % of full (rod 9.9; full at 10)" && contains d.hint "mm"),
  ("a small positive depth and the pilot remain distinct from their limits", fun _ =>
    let d := Threading.depth 10 (3 / 2) (999999 / 100000) 0 .inside
    d.told == "Thread depth <1 % of full (pilot 9.99999; full at 8.376)" &&
      d.hint == "Radial depth 0.000005 mm of 0.8119 mm. Below 50 % of full depth."),
  ("a rounded full-depth drill size stays distinct from the exact threshold", fun _ =>
    let d := Threading.depth 10 (3 / 2) (8376 / 1000) 0 .inside
    d.told == "Thread depth 100 % of full (pilot 8.376; full at 8.376202)"),
  ("a depth just under or over half is distinguished from half", fun _ =>
    let half := 10 - 15 * Surd.sqrtRat 3 / 32
    let atHalf := Threading.depth 10 (3 / 2) half 0 .inside
    let under := Threading.depth 10 (3 / 2) (half + 1 / 100000) 0 .inside
    let over := Threading.depth 10 (3 / 2) (half - 1 / 100000) 0 .inside
    contains atHalf.told "depth 50 %" && contains under.told "depth <50 %" &&
      contains over.told "depth >50 %" && contains under.hint "Below 50 %" &&
      !contains over.hint "Below 50 %"),
  ("only a depth below half gets the warning", fun _ =>
    let half := 10 - 15 * Surd.sqrtRat 3 / 32
    let a := Threading.depth 10 (3 / 2) half 0 .inside
    let b := Threading.depth 10 (3 / 2) (half + 1 / 10000) 0 .inside
    a.ratio == 1 / 2 && !a.shallow && !contains a.hint "Below 50 %" &&
      b.shallow && contains b.hint "Below 50 %")]

/-- Full-length threads, read from both ends, and edits which invalidate a pick or its sizes. -/
def threading : List (String × (Unit → Bool)) := drillTests ++ [
  ("a plain rod loses the grooves but keeps both ends", fun _ =>
    samples (do (← rod).threaded endEdge 10 (3 / 2) 10)
      [⟨4.5, 0, 0.05⟩, ⟨4.9, 0, 3⟩, ⟨0, 0, 9.95⟩]
      [⟨4.9, 0, 3.75⟩, ⟨0, 0, 10.05⟩]),
  ("the nose starts at radius four", fun _ =>
    samples screw [⟨3.9, 0, 0.05⟩, ⟨4.9, 0, 3⟩, ⟨0, 0, 9.95⟩]
      [⟨4.5, 0, 0.05⟩, ⟨4.9, 0, 3.75⟩, ⟨0, 0, 10.05⟩]),
  ("a thread widens the through pilot at the crest", fun _ =>
    samples (do (← pilotBlock).tapped pilotEdge 10 (3 / 2) 10)
      [⟨5.1, 0, 0.05⟩, ⟨4.9, 0, 3.75⟩] [⟨4.9, 0, 3⟩, ⟨0, 0, 9.95⟩]),
  ("the entry opens to diameter ten and a half", fun _ =>
    samples nut [⟨5.3, 0, 0.05⟩, ⟨4.9, 0, 3.75⟩, ⟨9, 9, 9⟩]
      [⟨5.1, 0, 0.05⟩, ⟨4.9, 0, 3⟩, ⟨0, 0, 9.95⟩]),
  ("the opposite end follows a move, with left hand and radial clearance", fun _ =>
    samples (do
      let body ← (← rod).moved (vec 20 0 10)
      body.threaded (.edge "rod.wall" "rod.top") 10 (3 / 2) 10
        (clearance := 1 / 5) (hand := .left))
      [⟨20, 4.7, 16.625⟩] [⟨20, -4.7, 16.625⟩, ⟨20, 4.9, 16.625⟩, ⟨0, 0, 1⟩]),
  ("a tap widens only the selected drill", fun _ =>
    samples (do
      (← holes).tapped (.edge "plate.top" "holes.1.wall") 10 (3 / 2) 8 (clearance := 1 / 5))
      [⟨5.3, 0, 5⟩, ⟨14.5, 0, 5⟩] [⟨5.1, 0, 5⟩, ⟨10, 0, 5⟩]),
  -- The outward normal at the bottom is −x. The level first axis is z × (−x) = −y.
  ("a turned rod follows its named bottom edge", fun _ =>
    samples (do
      let body ← (← rod).placed (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0)
      body.threaded endEdge 10 (3 / 2) 10)
      [⟨3, -4.9, 0⟩] [⟨3.75, -4.9, 0⟩, ⟨10.05, 0, 0⟩]),
  ("the through pilot can also be in a round part", fun _ =>
    samples (do
      let barrel := cylinder (vec 0 0 0) (vec 0 0 10) 8 \ cylinder (vec 0 0 (-2)) (vec 0 0 12) 4
      (barrel.called "tube").tapped (.edge "tube.bottom" "tube.piece2.wall") 10 (3 / 2) 10)
      [⟨7, 0, 3⟩] [⟨4.9, 0, 3⟩, ⟨9, 0, 3⟩]),
  ("a zero pitch", fun _ =>
    stopped (do (← rod).threaded endEdge 10 0 10) "positive"),
  ("clearance would remove the thread", fun _ =>
    stopped (do (← rod).threaded endEdge 10 1 10 (clearance := 9 / 2)) "axis"),
  ("a negative chamfer", fun _ =>
    stopped (do (← rod).threaded endEdge 10 1 10 (chamfer := -1)) "zero or more"),
  ("a nose reaching the axis", fun _ =>
    stopped (do (← rod).threaded endEdge 10 1 10 (chamfer := 5)) "Reduce the chamfer"),
  ("a changed rod diameter", fun _ =>
    stopped (do (← rod).threaded endEdge 12 1 10) "diameter 10"),
  ("a change beyond the other end", fun _ =>
    stopped (do (← rod).threaded endEdge 10 1 11) "Only 10 mm"),
  ("a short thread", fun _ =>
    stopped (do (← rod).threaded endEdge 10 1 8) "runout"),
  ("a rod with material removed", fun _ =>
    stopped (do ((← rod) \ ball (vec 4 0 5) 2).threaded endEdge 10 1 10) "single cylindrical"),
  ("a rounded placement", fun _ =>
    stopped (do ((← rod).withMark .rounded).threaded endEdge 10 1 10) "known exactly"),
  ("a missing rim", fun _ =>
    stopped (do (← rod).threaded (.edge "rod.old" "rod.wall") 10 1 10) "rod.old"),
  ("an overwide pilot", fun _ =>
    stopped ((pilot 0 5 (-2)).tapped pilotEdge 10 (3 / 2) 10) "pilot is too wide"),
  ("a blind pilot", fun _ =>
    stopped ((pilot 0 4 1).tapped (.edge "pilotBlock.top" "pilotBlock.piece2.wall")
      10 (3 / 2) 10) "goes through"),
  ("an entry just touching the side", fun _ =>
    stopped ((pilot (19 / 4) 4 (-2)).tapped pilotEdge 10 (3 / 2) 10 (chamfer := 1 / 4))
      "outer wall"),
  ("a tap reaching the other drill", fun _ =>
    stopped (do (← holes).tapped (.edge "plate.top" "holes.1.wall") 12 (3 / 2) 8)
      "another hole"),
  ("the two extra turns count towards the limit", fun _ =>
    stopped (do (← pilotBlock).tapped pilotEdge 10 (1 / 6) 10) "extra turn"),
  ("an entry that would cross the far face", fun _ =>
    stopped (do (← pilotBlock).tapped pilotEdge 10 (3 / 2) 10 (chamfer := 9)) "far face")]

def others : List (String × (Unit → Bool)) := threading ++ [
  ("the names of a bolt's faces", fun _ => match bolt >>= (·.faces) with
    | .ok (_, names) => ["bolt.crest", "bolt.flank", "bolt.root", "bolt.end", "head.top", "head.bottom"].all fun t => names.any (·.contains t)
    | _ => false),
  ("the names of a tapped plate's faces", fun _ => match tapped >>= (·.faces) with
    | .ok (_, names) => ["tapped.crest", "tapped.root", "plate.top"].all fun t => names.any (·.contains t)
    | _ => false),
  ("a thread and its mirror have one volume", fun _ => match outside >>= (·.approximateVolume), leftHand >>= (·.approximateVolume) with
    | .ok a, .ok b => a.value == b.value && contains a.told "approximate"
    | _, _ => false),
  ("which way a thread winds", fun _ => match outside >>= (·.shape), leftHand >>= (·.shape) with
    -- A quarter of a turn counterclockwise, seen from above, the crest of a right-handed thread is a quarter of the pitch higher.
    | .ok r, .ok l => let p : Net.Pt := ⟨0, 4.9, 3.375⟩; let q : Net.Pt := ⟨0, -4.9, 3.375⟩; r.side p < 0 && r.side q > 0 && l.side p > 0 && l.side q < 0
    | _, _ => false),
  ("an exact body stays exact beside a pipe", fun _ => match pair with
    | .ok p => p.names == ["plate", "wire"] && (match p.list with
      | [a, b] => (match a.measures.get, b.measures.get with
        | .ok r, .error why => (r.volume - 7200).isZero && contains why.why "approximate"
        | _, _ => false)
      | _ => false)
    | _ => false),
  ("a split passes over the pipe beside", fun _ => match do (← pair).split (block (vec 0 (-20) (-1)) (vec 20 20 9)) (name := "cut") with
    | .ok p => p.names == ["plate.cut.inside", "plate.cut.outside", "wire"]
    | _ => false),
  ("a small volume is told with four figures", fun _ => match Approx.pipe (.legs (vec 0 0 0) [.line (vec 0 0 (q 1 1000))]) (q 1 1000) >>= (·.approximateVolume) with
    | .ok v => contains v.told "volume 0.00000000314"
    | _ => false),
  ("a split by a sketch passes over the pipe beside", fun _ =>
    match do (← pair).split (Cutter.extruded (0, -30) [.to (0, 30)]) (name := "cut") with
    | .ok p => p.names == ["plate.cut.inside", "plate.cut.outside", "wire"]
    | _ => false),
  ("a split of the pipe is refused", fun _ => match do (← pair).split (block (vec 0 (-20) (-1)) (vec 20 20 9)) ["wire"] (name := "cut") with
    | .error why => contains why.why "approximate"
    | _ => false),
  ("a split by a profile that is carried on passes over the pipe beside", fun _ =>
    match do (← pair).split (.revolved (0, 1) [.to (1, 1)]) (name := "cut") with
    | .ok p => p.names == ["plate.cut.inside", "plate.cut.outside", "wire"]
    | _ => false),
  ("copies of a part with a pipe are refused", fun _ => match do (← pair).copiedAlong (vec 0 0 1) 100 2 (name := "row") with
    | .error why => contains why.why "approximate"
    | _ => false),
  ("copies beside a pipe are refused", fun _ => match do (← pair).copiedAlong (vec 0 0 1) 100 2 (only := ["plate"]) (name := "row") with
    | .error why => contains why.why "approximate"
    | _ => false)]

def run (out : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let tried := (shapes ++ mended).map fun (name, r) => (name, Task.spawn fun _ => fault name r)
  for (name, t) in tried do
    if let some why := t.get then failed := failed + 1; out s!"FAILED {name}: {why}"
  for (name, r, words) in refusals do
    match r with
    | .ok _ => failed := failed + 1; out s!"FAILED {name}: it is not refused"
    | .error why => for w in words do
      if !contains why.why w then failed := failed + 1; out s!"FAILED {name}: no \"{w}\" in: {why.why}"
  for (p, i) in tightPaths.zipIdx do
    if let some why := misnamed p then failed := failed + 1; out s!"FAILED path {i + 1}: {why}"
  for (name, ok) in others do
    if !ok () then failed := failed + 1; out s!"FAILED {name}"
  out s!"{shapes.length + mended.length + refusals.length + tightPaths.length + others.length} tests of threads, pipes and smooth outlines, {failed} failed"
  return failed

end ApproxTests
