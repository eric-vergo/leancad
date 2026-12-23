import LeanKernel.LoftBody

/-!
# Tests of every kind of loft

In this file each way to match the outlines of a loft (`Loft.Matching`) is combined with each skin, and a smooth skin with each way
to leave the lowest outline and the highest (`Loft.End`). The volume is compared with a number integrated outside the kernel,
from outlines cut into short straight pieces. What does not fit the outlines is refused, for the reason that is tested.

## Tags

loft, matching, tangent, test, volume
-/

open LeanKernel LeanKernel.Loft

namespace LoftKindTests

/-- The ends that are combined with one another. -/
def ends : List (String × Loft.End) :=
  [("free", .free), ("square", .square), ("square, held", .square (hold := 5)), ("leaning", .leaning 15), ("leaning back, held", .leaning (-10) (hold := 5))]

/-- The skins, in the order of the volumes below: straight, and smooth with each two ends. -/
def skins : List (String × (List Outline → Matching → Res Loft)) :=
  ("straight", fun l m => through l (skin := .straight) (matching := m)) :: ends.flatMap fun (a, below) => ends.map fun (b, above) =>
    (s!"below {a}, above {b}", fun l m => through l (matching := m) (below := below) (above := above))

/-- A square, a circle and a square turned by 45 degrees, and the volume of each kind of loft through them in millionths. -/
def turned : List Outline := [.square 40 0, .circle 15 40, (Outline.square 30 80).turned 45]
def turnedVolumes : List (String × Matching × List Int) := [
  ("leastTwist", .leastTwist, [
    74227387582, 71028478551, 73583129358, 74892306145, 77325157865, 71805230036, 74331098374, 76987703822, 78305775502,
    81007858835, 74852340004, 75730816690, 78504210852, 79864240844, 82647876165, 76249222469, 79765398787, 82813945110,
    84279553805, 86710322945, 80927765575, 71061499400, 73367118275, 74546706735, 77612430857, 70851077421]),
  ("byDirection", .byDirection, [
    77391746107, 72016328003, 73081227552, 73472541773, 76593665536, 70719416663, 75716741041, 77489287514, 78204018147,
    81525148749, 74824060942, 77264344201, 79410654925, 80303126574, 83669874642, 76654399163, 80827563711, 83012378895,
    83896722225, 86862574365, 80669235923, 72886572602, 74530374939, 75213137122, 78942065560, 71443493303]),
  ("inOrder", .inOrder, [
    74227387582, 71028478551, 73583129358, 74892306145, 77325157865, 71805230036, 74331098374, 76987703822, 78305775502,
    81007858835, 74852340004, 75730816690, 78504210852, 79864240844, 82647876165, 76249222469, 79765398787, 82813945110,
    84279553805, 86710322945, 80927765575, 71061499400, 73367118275, 74546706735, 77612430857, 70851077421]),
  ("starting", .starting [0, 0, 3], [
    74227387582, 71028478551, 73583129358, 74892306145, 77325157865, 71805230036, 74331098374, 76987703822, 78305775502,
    81007858835, 74852340004, 75730816690, 78504210852, 79864240844, 82647876165, 76249222469, 79765398787, 82813945110,
    84279553805, 86710322945, 80927765575, 71061499400, 73367118275, 74546706735, 77612430857, 70851077421]),
  ("byHand", .byHand [[0, 1/2, 1, 2, 3], [5/8, 13/16, 7/8, 1/8, 3/8], [0, 1/4, 1, 2, 3]], [
    74804233364, 71303475540, 73544327723, 74658795076, 77275519265, 71608612333, 74754380507, 77190262529, 78362798017,
    81249563824, 74894732597, 76220291628, 78808047956, 80041479713, 83009575782, 76392397077, 80143517633, 82968766620,
    84289947936, 86896554664, 80929882739, 71588701625, 73709361422, 74760291045, 78018889472, 71025559287])]

/-- A square, a circle and a hexagon, and the same. -/
def mixed : List Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]
def mixedVolumes : List (String × Matching × List Int) := [
  ("byDirection", .byDirection, [
    90437399594, 81680768520, 85802375622, 87532194417, 90318380398, 83629845586, 85656383775, 90865141611, 93139516848,
    95770471175, 88756232352, 87315051808, 93068373706, 95625987070, 98145227060, 91029415122, 90486228029, 96118505759,
    98579333272, 100858699900, 94331659921, 83186997333, 88414184395, 90739063393, 93626648895, 86034945597]),
  ("byHand", .byHand [[0, 1, 3/2, 2, 3, 7/2], [5/8, 7/8, 0, 1/8, 3/8, 1/2], [4, 5, 0, 1, 2, 3]], [
    90401751144, 81721063924, 85938372601, 87721169157, 90460274662, 83809257915, 85631452972, 90919694830, 93235978906,
    95822831597, 88851650270, 87252235549, 93078878786, 95673721137, 98150322191, 91079528033, 90480579430, 96197535390,
    98701291573, 100937350745, 94451084396, 83110326863, 88406362345, 90767817224, 93611927208, 86067259663])]

/-- Whether the loft's volume is within a hundred-thousandth of a number that is given in millionths. -/
def about (t : Res Loft) (x : Int) : Bool := match t with
  | .ok t => t.volume.lo * 1000000 ≤ x + 10 && x - 10 ≤ t.volume.hi * 1000000 && (t.volume.hi - t.volume.lo) * 10000 ≤ 1
  | .error _ => false

/-- Whether two lofts have volumes that are not told apart. -/
def alike (s t : Res Loft) : Bool := match s, t with
  | .ok s, .ok t => (s.volume - t.volume).hasZero
  | _, _ => false

def refusedFor (t : Res Loft) (word : String) : Bool := match t with
  | .ok _ => false
  | .error e => (e.why.splitOn word).length > 1 && e.operation == some "Loft.through"

/-- A square of side 4 that is given clockwise. -/
def clockwise : Outline := .polygon [(-2, -2), (-2, 2), (2, 2), (2, -2)] 5
def corners : List Outline := [.square 4 0, .square 4 5]

def others : List (String × (Unit → Bool)) := [
  ("the defaults", fun _ => alike (through turned) (through turned .smooth .leastTwist .free .free)),
  ("the least twist between a square and a hexagon goes by direction", fun _ => alike (through mixed) (through mixed (matching := .byDirection))),
  ("each matching of a square with one that is turned by a quarter", fun _ =>
    -- Leg to leg the side at the share `s` of the height is `4 √((1 - s)² + s²)`, and the volume two thirds of the prism's.
    let l := [.square 4 0, (Outline.square 4 5).turned 90]
    let made := fun m => through l (skin := .straight) (matching := m)
    about (made .leastTwist) 80000000 && about (made .byDirection) 80000000 && about (made .inOrder) 53333333 &&
      about (made (.starting [0, 0])) 53333333 && about (made (.starting [0, 3])) 80000000 && refusedFor (made (.starting [0, 1])) "meets itself"),
  ("a lean of nothing", fun _ => alike (through turned (below := .leaning 0)) (through turned (below := .square))),
  ("a prism whose sides lean", fun _ =>
    -- With the slope one at both ends of a height of one the half side is `2 + s - s²`.
    alike (through [.square 4 0, .square 4 1] (below := .leaning 45) (above := .leaning 45)) (through [.square 4 0, .square 4 1] (above := .leaning 45) (below := .leaning 45)) &&
      about (through [.square 4 0, .square 4 1] (below := .leaning 45) (above := .leaning 45)) 18800000),
  ("a square given clockwise, by hand and from a corner", fun _ =>
    about (through [.square 4 0, clockwise] (matching := .byHand [[0, 1, 2, 3], [0, 3, 2, 1]])) 80000000 &&
      about (through [.square 4 0, clockwise] (matching := .starting [1, 3])) 80000000),
  ("places given in another order", fun _ => about (through corners (matching := .byHand [[2, 0, 3, 1], [2, 0, 3, 1]])) 80000000),
  ("an L to a circle, by hand", fun _ => match through [.polygon [(0, 0), (30, 0), (30, 10), (10, 10), (10, 30), (0, 30)] 0, (Outline.circle 10 20).moved 8 8]
      (matching := .byHand [[0, 1, 2, 3, 4, 5], [5/8, 7/8, 0, 1/8, 1/4, 3/8]]) with
    | .ok _ => true
    | .error _ => false),
  -- What does not fit.
  ("a direction at the end of a straight skin", fun _ =>
    refusedFor (through corners (skin := .straight) (below := .square)) "only a smooth skin" && refusedFor (through corners (skin := .straight) (above := .leaning 5)) "only a smooth skin"),
  ("a lean of a right angle", fun _ => refusedFor (through corners (below := .leaning 90)) "less than 90" && refusedFor (through corners (above := .leaning (-90))) "less than 90"),
  ("a direction held below zero", fun _ => refusedFor (through corners (below := .square (hold := -1))) "below zero"),
  ("a direction held too far", fun _ => refusedFor (through corners (below := .square (hold := 5))) "up to the next outline" &&
    refusedFor (through corners (below := .square (hold := 3)) (above := .square (hold := 2))) "up to the next outline"),
  ("a lean at a corner between a line and an arc", fun _ =>
    refusedFor (through [.path (2, 0) [.arc (0, 0) true (-2, 0)] 0, .path (2, 0) [.arc (0, 0) true (-2, 0)] 5] (below := .leaning 5)) "an arc ends in a corner"),
  ("a lean so far that the skin meets itself", fun _ => refusedFor (through corners (below := .leaning (-80))) "meets itself"),
  ("in order, with different numbers of legs", fun _ => refusedFor (through mixed (matching := .inOrder)) "numbers of legs"),
  ("starting, with different numbers of legs", fun _ => refusedFor (through mixed (matching := .starting [0, 0, 0])) "numbers of legs"),
  ("a start for too few outlines", fun _ => refusedFor (through corners (matching := .starting [0])) "for 1 outlines"),
  ("a start at no corner", fun _ => refusedFor (through corners (matching := .starting [0, 4])) "from 0 to 3" &&
    refusedFor (through mixed (matching := .starting [0, 1, 0])) "a circle"),
  ("by hand, for too few outlines", fun _ => refusedFor (through corners (matching := .byHand [[0, 1, 2, 3]])) "places on 1 outlines"),
  ("by hand, more places on one", fun _ => refusedFor (through corners (matching := .byHand [[0, 1, 2, 3], [0, 1, 2]])) "4 places on its first outline and 3"),
  ("by hand, one place", fun _ => refusedFor (through corners (matching := .byHand [[0], [0]])) "fewer than two"),
  ("by hand, at no place", fun _ => refusedFor (through corners (matching := .byHand [[0, 1, 2, 4], [0, 1, 2, 3]])) "from 0 to 3"),
  ("by hand, without a corner", fun _ => refusedFor (through corners (matching := .byHand [[0, 1, 2, 3], [0, 1, 2, 5/2]])) "leaves out corner 3"),
  ("by hand, in the wrong order", fun _ => refusedFor (through corners (matching := .byHand [[0, 1, 2, 3], [0, 2, 1, 3]])) "in the same order" &&
    refusedFor (through corners (matching := .byHand [[0, 1, 2, 3], [0, 1, 1, 3]])) "in the same order")]

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let mut all := others.length
  for (l, kinds) in [(turned, turnedVolumes), (mixed, mixedVolumes)] do
    for (name, m, volumes) in kinds do
      for ((skin, made), x) in skins.zip volumes do
        all := all + 1
        if !about (made l m) x then
          failed := failed + 1
          say s!"FAILED {name}, {skin}: {match made l m with | .ok t => t.told | .error e => e.why}, not {x}"
  for (name, ok) in others do
    if !ok () then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{all} checks of the kinds of lofts"
  return failed

end LoftKindTests
