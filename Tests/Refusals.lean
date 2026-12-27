import BrepBench.util
import LeanKernel.Edit
import LeanKernel.Ops
import LeanKernel.Round
import LeanKernel.Skin
import LeanKernel.Step

/-!
# Tests of what a refusal says

In this file we collect the tests of refusals as a user meets them: each names the operation that refused, by the name
the user wrote, says what was asked for with its numbers, why it is refused and what to change, and has a kind. The
sentences are compared whole, since they are what is shown.

## Tags

refusal, reason, operation, kind, test
-/

open LeanKernel Solid

namespace RefusalTests

/-- Whether the sentence of `r` holds `words`. -/
def _root_.LeanKernel.Refusal.says (r : Refusal) (words : String) : Bool := (r.why.splitOn words).length > 1

def cube : Solid := block (vec 0 0 0) (vec 10 10 10)

/-- The edge of a solid that runs up at `x = 0`, `y = 0`. -/
def corner (p : P3) : Bool := p.x == 0 && p.y == 0

def top : Surf → Bool := facing (vec 0 0 1) 10

/-- An angle bracket, whose outline turns in. -/
def bracket : Solid := extrude [(0, 0), (10, 0), (10, 4), (4, 4), (4, 10), (0, 10)] 0 10

/-- What is refused, with the operation, the kind and the whole sentence. -/
def said : List (String × Res Solid × Option String × Refusal.Kind × String) := [
  ("a chamfer too large", cube.bevelled corner (fun _ => false) (.two 12 12), some "bevelled", .invalid,
    "a chamfer of 12 cannot be made: it does not fit a face beside its edge, at (0, 12, 5); take a smaller size"),
  ("a chamfer of two sizes, one too large", cube.bevelled corner (fun _ => false) (.two 1 12), some "bevelled", .invalid,
    "a chamfer of 1 and 12 cannot be made: it does not fit a face beside its edge, at (12, 0, 5); take a smaller size"),
  ("a chamfer of a size below 0", cube.bevelled corner (fun _ => false) (.two (-1) 1), some "bevelled", .invalid,
    "a chamfer of -1 and 1 (a size has to be above 0) cannot be made: it does not fit a face beside its edge, at \
(0, -1, 5); take a smaller size"),
  ("a round too large", cube.filleted corner 12, some "filleted", .invalid,
    "a round of radius 12 cannot be made: it does not fit a face beside its edge, at (0, 12, 5); take a smaller size"),
  ("rounds that leave no room", cube.rounded (fun _ => some 6), some "rounded", .invalid,
    "a round of radius 6 cannot be made: there is no room for it between the faces beside its edge; take a smaller radius"),
  ("a round of no radius", cube.filleted corner 0, some "filleted", .invalid,
    "a round of radius 0 cannot be made: its radius is not above 0"),
  ("a round of no edge", cube.filleted (fun p => p.x == 77) 1, some "filleted", .invalid,
    "a round of radius 1 cannot be made: no edge is picked; an edge is picked by the point at its middle, so check \
which points `pick` accepts"),
  ("a chamfer that cuts a part off", (block (vec 0 0 0) (vec 40 40 10) ∪ block (vec (-1) (-1) 10) (vec 2 2 14)).bevelled
      corner (fun _ => false) (.two 5 5), some "bevelled", .invalid,
    "a chamfer of 5 cannot be made: it cuts off a part of the solid, which would be left loose; take a smaller size"),
  ("a block grown by less than nothing", cube.grown (-1), some "grown", .invalid,
    "a solid grown by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a cylinder grown by less than nothing", (cylinder (vec 0 0 0) (vec 0 0 4) 2).grown (-1), some "grown", .invalid,
    "a solid grown by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a block shrunk by less than nothing", cube.shrunk (-1), some "shrunk", .invalid,
    "a solid shrunk by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a bracket shrunk by less than nothing", bracket.shrunk (-1), some "shrunk", .invalid,
    "a solid shrunk by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a block opened by less than nothing", cube.opened (-1), some "opened", .invalid,
    "a solid shrunk by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a block filled by less than nothing", cube.filled (-1), some "filled", .invalid,
    "a solid grown by -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a bracket hollowed to a wall of less than nothing", bracket.hollowed (-1) top, some "hollowed", .invalid,
    "a shell of thickness -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a block wrapped in a wall of less than nothing", cube.wrapped (-1) top, some "wrapped", .invalid,
    "a wall of thickness -1 around a solid cannot be made: its size is below 0, and has to be 0 or more"),
  ("a shell of less than nothing", cube.shell (-1) top, some "shell", .invalid,
    "a shell of thickness -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a sheet thickened outward by less than nothing", ({ of := cube } : Sheet).thickened (-1) 2, some "thickened", .invalid,
    "a sheet thickened by -1 and 2 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a sheet thickened inward by less than nothing", ({ of := cube } : Sheet).thickened 2 (-1), some "thickened", .invalid,
    "a sheet thickened by 2 and -1 cannot be made: its size is below 0, and has to be 0 or more"),
  ("a chamfer all round of a size below 0", cube.chamferAll (-1) false, some "chamferAll", .invalid,
    "a chamfer all round of the size -1, which has to be above 0"),
  ("a chamfer all round of no size", cube.chamferAll 0 true, some "chamferAll", .invalid,
    "a chamfer all round of the size 0, which has to be above 0"),
  ("a shell of a part made of two", bracket.shell 1 top, some "shell", .unsupported,
    "a shell of thickness 1 cannot be made: a union's faces are not moved one part at a time: `shelledOn`, `hollowed`, `grown` and \
`shrunk` take a union"),
  ("a chamfer all round of a part that turns in", bracket.chamferAll 1 false, some "chamferAll", .unsupported,
    "a solid to chamfer all round that is not convex: `bevelled` chamfers the edges that are picked"),
  ("an outline that crosses itself", .ok (extrude [(0, 0), (2, 2), (2, 0), (0, 1)] 0 1), some "extrude", .invalid,
    "an outline that crosses or touches itself: its sides from (0, 0) to (2, 2) and from (2, 0) to (0, 1) meet at \
(2/3, 2/3), and may meet only where one ends and the next starts"),
  ("an outline of two loops that go round opposite ways", .ok (extrude [(0, 0), (1, 1), (1, 0), (0, 1)] 0 1), some "extrude",
    .invalid, "an outline whose signed area is zero: its sides from (0, 0) to (1, 1) and from (1, 0) to (0, 1) meet at \
(1/2, 1/2), and may meet only where one ends and the next starts"),
  ("an outline of legs that crosses itself", .ok (extrudePath (0, 0) [.arc (1, 0) true (2, 0), .to (0, -2), .to (0, 0)] 0 1),
    some "extrudePath", .invalid, "an outline that crosses or touches itself: its arc from (0, 0) to (2, 0) and side from \
(2, 0) to (0, -2) meet at (1, -1), and may meet only where one ends and the next starts"),
  ("an outline past the axis", .ok (revolve [(-1, 0), (3, 0), (3, 2)]), some "revolve", .invalid,
    "an outline that reaches past the axis, to ρ below 0, at (-1, 0): ρ is the distance from the axis"),
  ("a part without end", .ok (cube ∪ halfSpace (vec 0 0 1) 0), none, .unclosed,
    "the solid is not shown to have an end: no end is found for the part bounded by a plane ((0, 0, 1) · x = 0); cut it \
off, for instance by `∩` with a block"),
  ("a round of a part without end", (halfSpace (vec 0 0 1) 0).filleted corner 1, some "filleted", .unclosed,
    "a round of radius 1 cannot be made: the solid is not shown to have an end: no end is found for the part bounded by \
a plane ((0, 0, 1) · x = 0); cut it off, for instance by `∩` with a block"),
  ("a block with its corners reversed", .ok (block (vec 10 0 0) (vec 0 10 10)), some "block", .invalid,
    "a block whose corners are in the other order along x, from 10 down to 0; give the smaller x in the first corner"),
  ("a block of no height", .ok (block (vec 0 0 0) (vec 10 10 0)), some "block", .invalid,
    "a block with a side of no length: it runs from (0, 0, 0) to (10, 10, 0); give its two corners different x, y and z"),
  ("an outline drawn down", .ok (extrude [(0, 0), (1, 0), (0, 1)] 4 0), some "extrude", .invalid,
    "an outline drawn up whose heights are in the other order, from 4 down to 0; give the lower height first"),
  ("a ball of no radius", .ok (ball (vec 0 0 0) 0), some "ball", .invalid,
    "a ball with no radius: its radius is 0, and has to be above 0"),
  -- The inner operation is the one that refused.
  ("a round of a block reversed", (block (vec 10 0 0) (vec 0 10 10)).filleted corner 1, some "block", .invalid,
    "a block whose corners are in the other order along x, from 10 down to 0; give the smaller x in the first corner"),
  ("a solid scaled by nothing", cube.scaled 0, some "scaled", .invalid,
    "placed by a frame of no length, which is no placement: a solid is not scaled by 0"),
  -- The kernel builds these at another size than theirs, and the sentence has theirs.
  ("a drum and the same drum written as an elliptic one, partly beside each other",
    .ok (cylinder (vec 0 0 0) (vec 0 0 100) 50 ∪ (ellipticCylinder 50 50 50 150)), none, .tooClose,
    "a cylinder (about (0, 0, 0) along (0, 0, 100), r² = 2500) and an elliptic cylinder are one surface, written in two \
ways; write it with the same numbers in both places")]

/-- Shells, with the thickness that is said to leave no hollow, or `none` where nothing is said, and with the volume of
the shell, which is measured all the same where there is one. -/
def fills : List (String × Option Refusal × Res Solid × Option Surd × Option Val) :=
  let frustum := Solid.frustum BrepBench.o (vec 0 0 4) 6 3
  let block := BrepBench.bench10
  let shelled := fun (s : Solid) (t : Surd) (opening : Surf → Bool) => (s.shellFills t opening, s.shell t opening)
  let hollowed := fun (s : Solid) (t : Surd) (opening : Surf → Bool) => (s.hollowedFills t opening, s.hollowed t opening)
  let half : Surd := 7 / 2
  [("box-walls-meeting of the bench", shelled block 4 BrepBench.top, some 4, some 480),
   ("frustum-too-thick-to-hollow of the bench", shelled frustum half BrepBench.top, some half, some (84 * Val.pi)),
   ("a block shelled past its middle", shelled cube 6 top, some 6, some 1000),
   ("a block hollowed past its middle", hollowed cube 6 top, some 6, some 1000),
   ("an ordinary shell", shelled cube 1 top, none, some 424),
   ("an ordinary shell, hollowed", hollowed cube 1 top, none, some 424),
   ("a shell with a hollow as thin as a hair", shelled cube (4999 / 1000) (fun _ => false), none, none),
   ("a shell whose cavity closes below its opening", shelled frustum (27 / 10) BrepBench.top, none, none),
   ("a shell of a part made of two, which is refused", shelled bracket 1 top, none, none)].map
    fun (name, (said, s), t, v) => (name, said, s, t, v)

/-- Runs the tests, telling each fault by `say`, and gives how many there are. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, s, op, kind, why) in said do
    match s.bind (·.report) with
    | .ok r => failed := failed + 1; say s!"FAILED {name}: not refused, but {r.volume}"
    | .error r =>
      if r.operation != op || r.kind != kind || r.why != why then
        failed := failed + 1
        say s!"FAILED {name}: refused by {r.operation} as {repr r.kind} with: {r}"
  for (name, told, s, t, volume) in fills do
    let want := t.map fun t => (s!"the wall of thickness {t} leaves no hollow; take a thinner one", [t])
    if told.map (fun r => (r.why, r.numbers)) != want || told.any (fun r => !["shell", "hollowed"].contains (r.operation.getD "")) then
      failed := failed + 1
      say s!"FAILED {name}: said {told}"
    if let some v := volume then
      if !(s.bind (·.report)).toOption.any fun r => (r.volume - v).isZero then
        failed := failed + 1
        say s!"FAILED {name}: its volume is not {v}"
  say s!"{fills.length} shells said to leave no hollow, or not"
  say s!"{said.length} refusals say what was asked for, why it is refused and by which operation"
  return failed

end RefusalTests
