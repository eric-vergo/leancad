import LeanKernel.Several
import LeanKernel.Outlined
import LeanKernel.Step

/-!
# Ordinary parts that are rounded, chamfered, hollowed out and drafted

In this file we give parts as a person draws them, each with one dimension that changes, and with edges and faces of it
picked by name for a round, a chamfer, a shell and a draft.

## Tags

fillet, chamfer, shell, draft, name, test
-/

open LeanKernel Solid

namespace DressedTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
def z : P3 := vec 0 0 1

/-- The solid of `s`, named as the feature `f`. -/
def of (f : String) (s : Solid) : Res Solid := feature (return s) f

/-- An operation on what is picked by name. -/
inductive Op where
  | round (l : List (List EdgePick × Surd))
  | chamfer (l : List EdgePick) (d : Surd)
  | shell (l : List FacePick) (t : Surd) (outward : Bool := false)
  | draft (l : List FacePick) (level : Surd) (a : Angle)

/-- What `op` makes of `s`, as the feature `dressed`. -/
def Op.on (op : Op) (s : Solid) : Res Solid := feature (name := "dressed") <| match op with
  | .round [(l, r)] => s.filletedOn l r
  | .round l => s.filletedOnEach l
  | .chamfer l d => s.chamferedOn l (.two d d)
  | .shell l t outward => s.shelledOn l t outward
  | .draft l level a => s.draftedOn l z level a

/-- A part with a dimension, the sizes to try, and the operations to try on it. -/
structure Part where
  name : String
  make : Surd → Res Solid
  sizes : List Surd
  ops : List Op

/-- An angle of about 5 degrees. -/
def lean : Angle := ⟨q 312 313, q 25 313, .exact⟩

/-- An L of two blocks that are flush on three sides, with a hole through each. The size is the length of the first block. -/
def bracket (w : Surd) : Res Solid := do
  let base ← of "base" (block (vec 0 0 0) (vec w 6 1))
  let l ← feature (name := "wall") do return base ∪ block (vec 0 0 0) (vec 1 6 6)
  feature (name := "holes") do
    return cuts l (numbered [cylinder (vec (w - 2) 3 (-1)) (vec (w - 2) 3 2) 1, cylinder (vec (-1) 3 4) (vec 2 3 4) 1])

/-- Six edges of the bracket: those at the free ends of both blocks, the root, and the rims of the two holes. -/
def bracketEdges : List EdgePick := [.edge "base.top" "base.right", .edge "wall.top" "wall.right", .edge "wall.right" "base.top",
  .edge "holes.1.wall" "base.top", .edge "holes.2.wall" "wall.right"]

def hexagon (r : Surd) : List P2 :=
  let h := r * root 3 / 2
  [(r, 0), (r / 2, h), (-(r / 2), h), (-r, 0), (-(r / 2), -h), (r / 2, -h)]

def parts : List Part := [
  { name := "a block"
    make := fun w => of "base" (block (vec 0 0 0) (vec w 6 4))
    sizes := [3, 8, 20]
    ops := [.round [([.edge "base.top" "base.right", .edge "base.top" "base.front", .edge "base.right" "base.front"], 1)],
      .chamfer [.around "base.top" 4] (q 1 2), .shell [.face "base.top"] (q 1 2), .shell [.face "base.top"] (q 1 2) true,
      .shell [.face "base.top", .face "base.front"] (q 1 2),
      .draft [.face "base.right", .face "base.left", .face "base.front", .face "base.back"] 0 lean] },
  { name := "a bracket with holes"
    make := bracket
    sizes := [5, 8, 20]
    ops := [.round [(bracketEdges, q 1 4)], .chamfer (bracketEdges.take 2) (q 1 4), .shell [.face "base.bottom" (also := ["wall.bottom"])] (q 1 4),
      .draft [.face "base.right"] 0 lean] },
  { name := "a plate with a hole"
    make := fun x => do return (← of "plate" (block (vec 0 0 0) (vec 12 8 2))) \ (← of "hole" (cylinder (vec x 4 (-1)) (vec x 4 3) 2))
    sizes := [3, 6, 9]
    ops := [.round [([.edge "hole.wall" "plate.top"], q 1 2)], .chamfer [.edge "hole.wall" "plate.top"] (q 1 2),
      .shell [.face "plate.top"] (q 1 4), .shell [.face "plate.top"] (q 1 4) true, .draft [.face "plate.right"] 2 lean] },
  { name := "a rod"
    make := fun r => of "rod" (cylinder (vec 0 0 0) (vec 0 0 6) r)
    sizes := [1, 2, 5]
    ops := [.round [([.edge "rod.wall" "rod.top"], q 1 2)], .chamfer [.edge "rod.wall" "rod.top"] (q 1 2),
      .shell [.face "rod.top"] (q 1 4), .shell [.face "rod.top", .face "rod.bottom"] (q 1 4) true, .draft [.face "rod.wall"] 0 lean] },
  { name := "a flanged bush"
    make := fun r => do
      let flange ← of "flange" (cylinder (vec 0 0 0) (vec 0 0 1) 6)
      return (flange ∪ (← of "neck" (cylinder (vec 0 0 1) (vec 0 0 5) r))) \ (← of "bore" (cylinder (vec 0 0 (-1)) (vec 0 0 6) 1))
    sizes := [2, 3, 5]
    ops := [.round [([.edge "neck.wall" "flange.top", .edge "neck.wall" "neck.top"], q 1 4)], .chamfer [.edge "flange.wall" "flange.top"] (q 1 2),
      .shell [.face "flange.bottom"] (q 1 4), .draft [.face "neck.wall"] 1 lean] },
  { name := "a tray"
    make := fun w => do return (← of "body" (block (vec 0 0 0) (vec w 8 4))) \ (← of "pocket" (block (vec 1 1 1) (vec (w - 1) 7 5)))
    sizes := [5, 10, 20]
    ops := [.round [([.edge "pocket.bottom" "pocket.left", .edge "pocket.bottom" "pocket.front", .edge "pocket.left" "pocket.front"], q 1 2)],
      .chamfer [.edge "body.top" "body.right"] (q 1 2), .shell [.face "body.bottom"] (q 1 4), .shell [.face "body.top"] (q 1 4) true,
      .draft [.face "pocket.left", .face "pocket.right"] 1 lean] },
  { name := "a U-channel in one outline"
    make := fun t => feature (name := "channel") do
      return extruded [(0, 0), (6, 0), (6, 5), (6 - t, 5), (6 - t, t), (t, t), (t, 5), (0, 5)] 0 10
        ["floor", "right", "rim", "innerRight", "innerFloor", "innerLeft", "rim2", "left"]
    sizes := [q 1 2, 1, 2]
    ops := [.round [([.edge "channel.innerFloor" "channel.innerLeft"], 1), ([.edge "channel.floor" "channel.left"], q 1 4)],
      .chamfer [.edge "channel.floor" "channel.right"] (q 1 4), .shell [.face "channel.top"] (q 1 8),
      .draft [.face "channel.left"] 0 lean] },
  { name := "a hexagonal prism"
    make := fun r => feature (name := "nut") do return extruded (hexagon r) 0 2
    sizes := [2, 4, 8]
    ops := [.round [([.edge "nut.side1" "nut.side2"], 1)], .chamfer [.around "nut.top" 6] (q 1 4),
      .shell [.face "nut.top"] (q 1 4), .draft [.face "nut.side1", .face "nut.side4"] 0 lean] },
  { name := "a step of two blocks"
    make := fun h => do return (← of "low" (block (vec 0 0 0) (vec 8 4 2))) ∪ (← of "high" (block (vec 0 0 0) (vec 3 4 h)))
    sizes := [3, 5, 12]
    ops := [.round [([.edge "high.right" "low.top"], q 1 2), ([.edge "high.right" "high.top"], q 1 4)],
      .chamfer [.edge "high.right" "high.top"] (q 1 2), .shell [.face "low.bottom" (also := ["high.bottom"])] (q 1 4),
      .shell [.face "high.top"] (q 1 4) true, .draft [.face "low.right"] 0 lean] },
  { name := "a boss on a plate"
    make := fun r => do return (← of "plate" (block (vec 0 0 0) (vec 10 10 1))) ∪ (← of "boss" (cylinder (vec 5 5 1) (vec 5 5 4) r))
    sizes := [1, 2, 4]
    ops := [.round [([.edge "boss.wall" "plate.top", .edge "boss.wall" "boss.top"], q 1 2)], .chamfer [.edge "boss.wall" "boss.top"] (q 1 2),
      .shell [.face "plate.bottom"] (q 1 4), .shell [.face "plate.bottom"] (q 1 4) true, .draft [.face "boss.wall"] 1 lean] },
  { name := "a rounded block"
    make := fun r => do
      let s ← of "base" (block (vec 0 0 0) (vec 8 6 4))
      feature (s.filletedOn [.edge "base.right" "base.front", .edge "base.right" "base.back"] r) "rounded"
    sizes := [q 1 2, 1, 2]
    ops := [.round [([.edge "base.top" "base.right"], q 1 4)], .chamfer [.edge "base.left" "base.top"] (q 1 2), .shell [.face "base.top"] (q 1 4),
      .shell [.face "base.top"] (q 1 4) true, .draft [.face "base.left"] 0 lean] }]

end DressedTests
