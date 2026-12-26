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
  /-- The volume that each of the operations leaves of the second of the sizes, as Open CASCADE has it for its own operations, or a formula. -/
  volumes : List String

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
      .draft [.face "base.right", .face "base.left", .face "base.front", .face "base.back"] 0 lean]
    volumes := ["176 + 47/12·π", "566/3", "139/2", "183/2", "229/4", "796696/4563"] },
  { name := "a bracket with holes"
    make := bracket
    sizes := [5, 8, 20]
    ops := [.round [(bracketEdges, q 1 4)], .chamfer (bracketEdges.take 2) (q 1 4), .shell [.face "base.bottom" (also := ["wall.bottom"])] (q 1 4),
      .draft [.face "base.right"] 0 lean]
    volumes := ["621/8 - 53/24·π + 5/64·π^2", "621/8 - 2·π", "533/16 - 3/64·π", "8087/104 - 2·π"] },
  { name := "a plate with a hole"
    make := fun x => do return (← of "plate" (block (vec 0 0 0) (vec 12 8 2))) \ (← of "hole" (cylinder (vec x 4 (-1)) (vec x 4 3) 2))
    sizes := [3, 6, 9]
    ops := [.round [([.edge "hole.wall" "plate.top"], q 1 2)], .chamfer [.edge "hole.wall" "plate.top"] (q 1 2),
      .shell [.face "plate.top"] (q 1 4), .shell [.face "plate.top"] (q 1 4) true, .draft [.face "plate.right"] 2 lean]
    volumes := ["192 - 221/24·π + 5/16·π^2", "192 - 205/24·π", "657/16 + 55/64·π", "753/16 + 71/64·π", "7538/39 - 8·π"] },
  { name := "a rod"
    make := fun r => of "rod" (cylinder (vec 0 0 0) (vec 0 0 6) r)
    sizes := [1, 2, 5]
    ops := [.round [([.edge "rod.wall" "rod.top"], q 1 2)], .chamfer [.edge "rod.wall" "rod.top"] (q 1 2),
      .shell [.face "rod.top"] (q 1 4), .shell [.face "rod.top", .face "rod.bottom"] (q 1 4) true, .draft [.face "rod.wall"] 0 lean]
    volumes := ["557/24·π + 3/16·π^2", "565/24·π", "409/64·π", "51/8·π", "25273/1352·π"] },
  { name := "a flanged bush"
    make := fun r => do
      let flange ← of "flange" (cylinder (vec 0 0 0) (vec 0 0 1) 6)
      return (flange ∪ (← of "neck" (cylinder (vec 0 0 1) (vec 0 0 5) r))) \ (← of "bore" (cylinder (vec 0 0 (-1)) (vec 0 0 6) 1))
    sizes := [2, 3, 5]
    ops := [.round [([.edge "neck.wall" "flange.top", .edge "neck.wall" "neck.top"], q 1 4)], .chamfer [.edge "flange.wall" "flange.top"] (q 1 2),
      .shell [.face "flange.bottom"] (q 1 4), .draft [.face "neck.wall"] 1 lean]
    volumes := ["6437/96·π - 1/64·π^2", "1573/24·π", "155/8·π", "288796/4563·π"] },
  { name := "a tray"
    make := fun w => do return (← of "body" (block (vec 0 0 0) (vec w 8 4))) \ (← of "pocket" (block (vec 1 1 1) (vec (w - 1) 7 5)))
    sizes := [5, 10, 20]
    ops := [.round [([.edge "pocket.bottom" "pocket.left", .edge "pocket.bottom" "pocket.front", .edge "pocket.left" "pocket.front"], q 1 2)],
      .chamfer [.edge "body.top" "body.right"] (q 1 2), .shell [.face "body.bottom"] (q 1 4), .shell [.face "body.top"] (q 1 4) true,
      .draft [.face "pocket.left", .face "pocket.right"] 1 lean]
    volumes := ["180 - 95/96·π", "175", "1193/16", "719/8", "8927/52"] },
  { name := "a U-channel in one outline"
    make := fun t => feature (name := "channel") do
      return extruded [(0, 0), (6, 0), (6, 5), (6 - t, 5), (6 - t, t), (t, t), (t, 5), (0, 5)] 0 10
        ["floor", "right", "rim", "innerRight", "innerFloor", "innerLeft", "rim2", "left"]
    sizes := [q 3 2, 1, 2]
    ops := [.round [([.edge "channel.innerFloor" "channel.innerLeft"], 1), ([.edge "channel.floor" "channel.left"], q 1 4)],
      .chamfer [.edge "channel.floor" "channel.right"] (q 1 4), .shell [.face "channel.top"] (q 1 8),
      .draft [.face "channel.left"] 0 lean]
    volumes := ["1195/8 - 75/32·π", "2235/16", "4885/128", "18715/156"] },
  { name := "a hexagonal prism"
    make := fun r => feature (name := "nut") do return extruded (hexagon r) 0 2
    sizes := [2, 4, 8]
    ops := [.round [([.edge "nut.side1" "nut.side2"], 1)], .chamfer [.around "nut.top" 6] (q 1 4),
      .shell [.face "nut.top"] (q 1 4), .draft [.face "nut.side1", .face "nut.side4"] 0 lean]
    volumes := ["142/3·√3 + 1/3·π", "-3/4 + 4609/96·√3", "21/2 + 185/32·√3", "-50/39 + 2627663/54756·√3"] },
  { name := "a step of two blocks"
    make := fun h => do return (← of "low" (block (vec 0 0 0) (vec 8 4 2))) ∪ (← of "high" (block (vec 0 0 0) (vec 3 4 h)))
    sizes := [3, 5, 12]
    ops := [.round [([.edge "high.right" "low.top"], q 1 2), ([.edge "high.right" "high.top"], q 1 4)],
      .chamfer [.edge "high.right" "high.top"] (q 1 2), .shell [.face "low.bottom" (also := ["high.bottom"])] (q 1 4),
      .shell [.face "high.top"] (q 1 4) true, .draft [.face "low.right"] 0 lean]
    volumes := ["403/4 - 3/16·π", "199/2", "445/16", "623/16", "3875/39"] },
  { name := "a boss on a plate"
    make := fun r => do return (← of "plate" (block (vec 0 0 0) (vec 10 10 1))) ∪ (← of "boss" (cylinder (vec 5 5 1) (vec 5 5 4) r))
    sizes := [1, 2, 4]
    ops := [.round [([.edge "boss.wall" "plate.top", .edge "boss.wall" "boss.top"], q 1 2)], .chamfer [.edge "boss.wall" "boss.top"] (q 1 2),
      .shell [.face "plate.bottom"] (q 1 4), .shell [.face "plate.bottom"] (q 1 4) true, .draft [.face "boss.wall"] 1 lean]
    volumes := ["100 + 149/12·π - 1/8·π^2", "100 + 277/24·π", "517/16 + 45/16·π", "605/16 + 51/16·π", "100 + 114817/10816·π"] },
  { name := "a rounded block"
    make := fun r => do
      let s ← of "base" (block (vec 0 0 0) (vec 8 6 4))
      feature (s.filletedOn [.edge "base.right" "base.front", .edge "base.right" "base.back"] r) "rounded"
    sizes := [q 1 2, 1, 2]
    ops := [.round [([.edge "base.top" "base.right"], q 1 4)], .chamfer [.edge "base.left" "base.top"] (q 1 2),
      .chamfer [.edge "base.right" "base.top"] (q 1 4), .shell [.face "base.top"] (q 1 4),
      .shell [.face "base.top"] (q 1 4) true, .draft [.face "base.left"] 0 lean]
    volumes := ["1463/8 + 857/384·π + 3/256·π^2", "733/4 + 2·π", "2935/16 + 757/384·π", "1073/32 + 121/128·π", "1201/32 + 169/128·π", "2342/13 + 2·π"] }]

def base : Res Solid := of "base" (block (vec 0 0 0) (vec 8 6 4))
def lid : Res Solid := feature do return halfSpace (vec 0 0 (-1)) (-1)
def first : Res Bodies := suppressed base <| feature do (← base).split (← lid)

/-- The volume of `s`, as text. -/
def volume (s : Res Solid) : Option String := (s.bind fun s => return toString (← (← Brep.make s).measure).volume).toOption

/-- The names of the faces of `s`, each face with all of its. -/
def names (s : Res Solid) : List (List String) := (s.bind fun s => return (← Brep.make s).faceNames s).toOption.getD []

/-- Whether `s` is refused with a sentence that ends in `text`. -/
def saying (text : String) {α : Type} : Res α → Bool
  | .error e => e.why.endsWith text
  | .ok _ => false

/-- What is wrong with a part, by its sizes and operations. -/
def Part.faults (p : Part) : List String :=
  p.sizes.zipIdx.flatMap fun (w, i) => match p.make w with
    | .error e => [s!"{p.name}, size {w}: {e}"]
    | .ok s => (p.ops.zip p.volumes).zipIdx.flatMap fun ((op, v), j) =>
      let who := s!"{p.name}, size {w}, operation {j + 1}"
      match (op.on s).bind fun t => return (t, ← Brep.make t) with
      | .error e => [s!"{who}: {e}"]
      | .ok (t, b) =>
        (if (b.faceNames t).all (!·.isEmpty) then [] else [s!"{who}: a face without a name"]) ++
        match b.measure with
        | .error e => [s!"{who}: {e}"]
        | .ok m => if i = 1 && toString m.volume != v then [s!"{who}: the volume {m.volume}, not {v}"] else []

/-- The sizes of the bracket in which its five edges are there, and those in which they are not: with no first block to see, with a
hole that takes the root away, or with one that cuts it in two. -/
def bracketSizes : List Surd × List Surd := ([q 17 4, q 9 2, 5, 9, 40, 400], [q 1 2, 1, q 5 4, 2, 3, q 7 2, 4])

/-- One layer of a cube 57 wide that is cut in six directions, seen from the way `a`: a flat side, a ball, a cone with its tip in
the middle of the cube, a smaller ball, and a steep cone. -/
def layer (f : String) (a : P3) : Res Solid := feature (name := f) do
  let o := vec 0 0 0
  let flank := prim [(.cone o a (.ofRat ((176 / 57) ^ 2)), false)] none
  let shaft := prim [(.cone (a.smul 2) a (.ofRat ((21 / 62) ^ 2)), false)] none
  return (halfSpace (-a) (q (-19) 2) ∪ (ball o (q 193 10) ∩ flank)) \ (ball o 15 \ shaft)

/-- The three pieces of the cube, each with the edges between the cones that have the middle of the cube for their tip, and its volume
with those rounded. What a round takes or fills was also found from the solid angle between the edge and the ball that rolls along
it: 0.6622302, 0.5261415 and 0.8365890. -/
def puzzle : List (Res Solid × List EdgePick × String) :=
  let cube := block (vec (-57/2) (-57/2) (-57/2)) (vec (57/2) (57/2) (57/2))
  let (up, back, front) := (layer "up" (vec 0 0 1), layer "back" (vec 0 1 0), layer "front" (vec 0 (-1) 0))
  let (right, left) := (layer "right" (vec 1 0 0), layer "left" (vec (-1) 0 0))
  let edge := fun (a b : String) => EdgePick.edge s!"{a}.piece3.wall" s!"{b}.piece3.wall"
  let sides := [edge "back" "right", edge "back" "left", edge "front" "right", edge "front" "left"]
  [(do return cube ∩ (← up) ∩ (← right) ∩ (← back), [edge "up" "right", edge "up" "back", edge "right" "back"], "7365.769115"),
    (do return ((cube ∩ (← up) ∩ (← back)) \ (← right)) \ (← left),
      [edge "up" "right", edge "up" "left", edge "back" "right", edge "back" "left"], "7133.100978"),
    (do return ((((cube ∩ (← up)) \ (← back)) \ (← right)) \ (← left)) \ (← front), sides, "4665.104431")]

/-- The volume of `s` to six places. -/
def volumeOf (s : Solid) : Res (Option String) := return (← (← Brep.make s).measure).volume.decimal? 6

def checks : List (String × Bool) := [
  ("the rounds of a bracket stay on their edges while its first block goes from 17/4 to 400, or are refused with a reason",
    let r : Surd := q 1 16
    let round := fun (w : Surd) => do (← bracket w).filletedOn bracketEdges r
    -- Each unit of length adds one of 6 to the volume, and nothing to what the rounds take.
    let v := fun (w : Surd) => (round w).bind fun s => return (← (← Brep.make s).measure).volume
    bracketSizes.1.all (fun w => match v w, v 5 with
      | .ok x, .ok y => (x - y - .ofSurd ((w - 5) * 6)).isZero
      | _, _ => false) &&
    bracketSizes.2.all fun w => saying "is expected" (round w) || saying "there is no face base.top or base.right" (round w) ||
      saying "there is no face base.top" (round w)),
  ("a round too large is refused with the largest radius that can be made",
    let round := fun (l : List EdgePick) (r : Surd) => do (← base).filletedOn l r
    saying "a radius of 4 fits" (round [.edge "base.top" "base.right"] 5) &&
      saying "a radius of 2 fits" (round [.edge "base.top" "base.right", .edge "base.bottom" "base.right"] 3) &&
      saying "a radius of 3 fits" (round [.around "base.top" 4] 4) && (round [.around "base.top" 4] 3).toOption.isSome),
  ("so is a chamfer, also one of two sizes",
    let made := fun (d e : Surd) (l : List FacePick) => do (← base).chamferedOn [.edge "base.top" "base.right"] (.two d e) l
    saying "a size of 4 fits" (made 5 5 []) && saying "the sizes 3 and 4 fit" (made 3 5 [.face "base.top"])),
  ("a round of a rim that would touch that of an edge is refused before the work begins",
    let round := fun (r : Surd) => do (← bracket 8).filletedOn [.edge "base.top" "base.right", .edge "holes.1.wall" "base.top"] r
    saying "the radius has to be smaller than 1/2" (round (q 1 2)) && saying "the radius has to be smaller than 1/2" (round (q 3 4)) &&
      (round (q 49 100)).toOption.isSome),
  ("rounds of two radii at once, of a hollow edge and of a ridge, and none where an edge is to have both",
    let each := fun (l : List (List EdgePick × Surd)) => do (← bracket 8).filletedOnEach l
    -- The fill adds `(1 - π / 4) / 4` for each of 6, and the round takes `(1 - π / 4) / 16` for each of 6 off `78 - 2 * π`.
    volume (each [([.edge "wall.right" "base.top"], q 1 2), ([.edge "base.top" "base.right"], q 1 4)]) == some "633/8 - 73/32·π" &&
      saying "are rounded together" (each [([.edge "base.top" "base.right"], q 1 4), ([.edge "base.top" "base.right"], q 1 2)])),
  ("a shell says what it has to be thinner than, and one that is as thin can be made",
    let shell := fun (l : List FacePick) (t : Surd) => do (← base).shelledOn l t
    saying "it has to be thinner than 3" (shell [.face "base.top"] 3) && volume (shell [.face "base.top"] (q 5 2)) == some "375/2" &&
      saying "it has to be thinner than 2" (shell [] 2) && volume (shell [] 1) == some "144" &&
      -- Of several faces that are too near, the one that leaves the least room is named.
      saying "it has to be thinner than 2" (shell [] 9) && saying "it has to be thinner than 3" (shell [.face "base.top"] 9)),
  ("a part that ends in a cone's tip is hollowed out as far as the tip leaves room, and a cut-off cone says how thin a wall has to be",
    let rod := do feature (name := "rod") do return cylinder (vec 0 0 0) (vec 0 0 4) 3 ∪ frustum (vec 0 0 4) (vec 0 0 10) 3 0
    let stump := do feature (name := "stump") do return frustum (vec 0 0 0) (vec 0 0 6) 40 30
    -- The hollow is a cylinder of radius 3/4 from 9/4 up to `17/2 - 9/4 · √5`, and a cone on it that is 3/2 high.
    volume (do (← rod).shelledOn [] (q 9 4)) == some "(3213/64 + 81/64·√5)·π" &&
      saying "it has to be thinner than 3" (do (← stump).shelledOn [] 3)),
  ("a part that goes on beyond a face is hollowed out where it is thick enough",
    -- Half a unit of wall fills the upright, and leaves in the foot a hollow of 7 by 5 by 1/2 round the hole's wall, of radius 3/2. A
    -- whole unit fills both blocks.
    let shell := fun (t : Surd) => do (← bracket 8).shelledOn [.face "base.bottom" (also := ["wall.bottom"])] t
    volume (shell (q 1 2)) == some "121/2 - 7/8·π" && saying "it leaves no hollow; take a thinner one" (shell 1)),
  ("an opening that runs on into a round is refused",
    let part := do feature (name := "rounded") do (← base).filletedOn [.edge "base.top" "base.right"] 1
    saying "make the shell before the round, or pick both" (do (← part).shelledOn [.face "base.top"] (q 1 4))),
  ("a rounded block hollowed out past the radius of its rounds has sharp edges inside",
    let part := do feature (name := "rounded") do
      (← base).filletedOn [.edge "base.top" "base.right", .edge "base.top" "base.front", .edge "base.right" "base.front"] 1
    let shell := fun (t : Surd) => do (← part).shelledOn [.face "base.bottom"] t
    -- The block is `176 + 47 / 12 * π`, and the hollow a block of 6 by 4 by 3 or of 5 by 3 by 5/2.
    volume (shell 1) == some "104 + 47/12·π" && volume (shell (q 3 2)) == some "277/2 + 47/12·π"),
  ("two blocks hollowed out as one, from inside and from outside",
    let part := do return (← base) ∪ (← of "post" (block (vec 0 0 4) (vec 2 6 9)))
    volume (do (← part).shelledOn [.face "base.bottom"] (q 1 2)) == some "209/2" &&
      volume (do (← part).shelledOn [.face "base.bottom"] (q 1 2) true) == some "273/2"),
  ("a face that runs on into a round is not drafted without it, and a draft that takes a face away is refused",
    let part := do feature (name := "rounded") do (← base).filletedOn [.edge "base.top" "base.right"] 1
    let steep : Angle := ⟨q 3 5, q 4 5, .exact⟩
    saying "draft it before the round is made, or pick both" (do (← part).draftedOn [.face "base.right"] z 0 lean) &&
      saying "nothing would be left of the face base.top; take a smaller angle"
        (do (← base).draftedOn [.face "base.right", .face "base.left"] z 0 steep)),
  ("a round is told from the others of its feature by the two faces of its edge, and an inner face by the outer one",
    let round := feature (name := "rounded") do (← bracket 8).filletedOn bracketEdges (q 1 4)
    let shell := feature (name := "hollow") do (← base).shelledOn [.face "base.top"] (q 1 2)
    let again := do (← shell).filletedOn [.edge "hollow.base:right" "hollow.base:bottom"] (q 1 4)
    ["rounded.base:right&base:top", "rounded.wall:right&wall:top", "rounded.base:top&wall:right", "rounded.base:top&holes:1:wall",
      "rounded.holes:2:wall&wall:right"].all (fun n => ((names round).filter (·.contains n)).length = 1) &&
      -- The fill adds `(1 - π / 4) / 16` for each of 5.
      volume again == some "1117/16 - 5/64·π"),
  ("the first split of a part can be left out: the part is one body without a name",
    first.toOption.any (·.names == [""]) &&
      saying "the part is one body, which nothing has split yet" (do (← first).split (halfSpace (vec 1 0 0) 1) (only := ["first.inside"]))),
  ("a drill that ends just past the face, or level with it, leaves its hole open when the part grows",
    let plate := block (vec 0 0 0) (vec 9 9 3)
    let grown := fun (s : Solid) => volume (s.sharply 1 fun _ => false)
    -- The plate becomes 11 by 11 by 5, and the hole 1 by 1, through or 3 deep.
    grown (plate \ block (vec 3 3 (-1)) (vec 6 6 4)) == some "600" && grown (plate \ block (vec 3 3 1) (vec 6 6 3)) == some "603" &&
      grown (plate \ block (vec 3 3 1) (vec 6 6 4)) == some "603" &&
      grown (plate \ cylinder (vec 4 4 (-1)) (vec 4 4 4) 2) == some "605 - 5·π"),
  ("a draft that would leave a web between two cuts, or take away the wall beside it, is refused",
    -- The second pocket overlaps the first by 1/8. The wall that the first has alone at x = 5 leans over it, and would
    -- part the two.
    let pockets := [block (vec 2 2 1) (vec 5 6 21), block (vec (q 39 8) 4 1) (vec 8 9 21)]
    let part := feature (name := "part") do return cuts (block (vec 0 0 0) (vec 12 12 20)) (numbered pockets)
    let lean : Angle := ⟨q 312 313, q 25 313, .exact⟩
    let pull := vec 0 0 1
    -- Leaning by 25/312 up to a height of 1 moves the wall by less than the overlap.
    let low := feature (name := "low") do return (← part) ∩ halfSpace (vec 0 0 1) 2
    let leant := fun (s : Res Solid) (a : Angle) => (do (← s).draftedOn [.face "part.1.right"] pull 1 a : Res Solid)
    let back := { lean with sin := -lean.sin }
    -- The low part is 288 less a pocket of 12 and one of 125/8 with 1/4 in both. The wall leans over 2 by 25/624 on average.
    saying "its faces would not meet each other as before; take a smaller angle, or draft before the parts beside the face are made"
        (leant part back) && volume (leant part lean) == some "90907/39" &&
      volume (leant low lean) == some "40645/156" && volume (leant low back) == some "20335/78"),
  ("a ball is hollowed out also where the hollow does not come up to the opening",
    -- In units of π: the ball of 5 without what is above 9/2 is 25 · 19/2 - (729/8 + 125)/3 = 3971/24, and the hollow,
    -- a ball of 4, is 256/3.
    volume ((ball (vec 0 0 0) 5 ∩ halfSpace (vec 0 0 1) (q 9 2)).shell 1 (facing (vec 0 0 1) (q 9 2))) == some "641/8·π"),
  ("a wall around a part with two cuts that touch, or with one that ends level with another face, has the volume of its faces' walls",
    let part := fun (l : List Solid) => feature (name := "part") do return cuts (block (vec 0 0 0) (vec 12 12 6)) (numbered l)
    let wall := fun (l : List Solid) (t : Surd) => volume (do (← part l).shelledOn [] t (outward := true))
    let grown := fun (l : List Solid) (t : Surd) => volume (do (← part l).sharply t fun _ => false)
    -- Two pockets that lie askew and overlap by 1: the neck between them is still 1/2 wide.
    let askew := [block (vec 2 2 3) (vec 6 7 7), block (vec 5 4 3) (vec 10 10 7)]
    -- A pocket, and a lower one that begins at its floor.
    let deep := [block (vec 2 2 3) (vec 7 10 7), block (vec 4 2 1) (vec 10 10 3)]
    -- A tunnel, a step, and a hole through the step whose cutter ends level with the tunnel's ceiling.
    let level := [block (vec 2 (-1) 0) (vec 4 13 4), block (vec 4 (-1) 2) (vec 13 13 7), block (vec 6 4 (-1)) (vec 10 8 4)]
    let higher := level.take 2 ++ [block (vec 6 4 (-1)) (vec 10 8 5)]
    -- The whole outside is 27/2 by 27/2 by 15/2, the part 723, and what is left of the pockets 101/4 wide and 3 deep.
    wall askew (q 3 4) == some "4545/8" && wall deep (q 1 4) == some "1561/8" && wall level 1 == wall higher 1 &&
      (wall level 1).isSome && grown askew (q 3 4) == some "10329/8" && grown deep (q 1 4) == some "6745/8"),
  ("a hollow stays as far from a cut whose sharp corner lies just inside another cut",
    -- The corner of the triangle at (6, 6), of 1 to 8, would reach 1/4 * √65 = 2.0 beyond it, and out of the slot, if moved by itself.
    let wedge := extrude [(1, q 11 2), (6, 6), (1, q 13 2)] 1 5
    let s : Res Solid := feature (name := "part") do return cuts (block (vec 0 0 0) (vec 12 12 4)) (numbered [wedge, block (vec 5 2 1) (vec 7 10 5)])
    match (do (← Brep.make (← (← s).shelledOn [] (q 1 4))).measure : Res _), (do
      let t ← s; (← Brep.make (t ∩ unions (← Solid.near (← Brep.make t) (q 1 4) true (fun _ => true) true))).measure : Res _) with
    | .ok m, .ok n => (m.volume - n.volume).isZero
    | _, _ => false),
  ("a rounded block is hollowed out right by `shell` and by the names of its faces",
    let part := do feature (name := "rounded") do (← base).filletedOn [.edge "base.top" "base.right"] 1
    volume (do (← part).shell (q 1 2) fun _ => false) == some "329/4 + 19/16·π" &&
      volume (do (← part).shelledOn [] (q 1 2)) == some "329/4 + 19/16·π"),
  ("an edge that begins at a hollow like a ball is rounded up to there, by itself or with others",
    -- What the round takes begins where the hollow of radius 7 about (-1, -2, -3) ends, 5 along the edge.
    let part := feature (name := "part") do return block (vec 0 0 0) (vec 12 12 12) \ (← feature (name := "hollow") do return ball (vec (-1) (-2) (-3)) 7)
    let size := fun (s : Res Solid) => (s.bind fun s => return (← (← Brep.make s).measure).volume).toOption
    let lost := fun (l : List EdgePick) => do ((← size part) - (← size (do (← part).filletedOn l 1))).decimal? 6
    -- The cross-section integrated by hand, over the length of the edge outside the hollow at each of its points.
    -- With the two other edges at its far corner, 21 (1 - π/4) and 1 - π/6 more.
    lost [.edge "part.front" "part.bottom"] == some "1.546092" &&
      lost [.edge "part.front" "part.bottom", .edge "part.front" "part.right", .edge "part.right" "part.bottom"] == some "6.529132"),
  ("a straight edge between two round cones with one tip, or one and a plane through it, is rounded by a cone with that tip",
    let tip := vec 0 0 0
    let cone := fun (a : P3) => prim [(.cone tip a (q 9 4), false)] none
    let ringed := fun (s : Solid) => (s ∩ ball tip 5) \ ball tip 2
    let (up, along) := (cone (vec 0 0 1), cone (vec 1 0 0))
    let size := fun (s : Solid) => (do return (← (← Brep.make s).measure).volume : Res _).toOption
    let changed := fun (s : Solid) (pick : P3 → Bool) => do
      let t ← (s.eased pick fun p => (p.dot p).root?.getD 0 * q 1 40).toOption
      if t.exactness != .exact then none else ((← size s) - (← size t)).decimal? 8
    -- The part of a ball between the edge and the round is the solid angle between three circles, by Gauss and Bonnet, worked out
    -- apart from the kernel: 0.0157837933, 0.0015862240 and 0.0053712473 between radii 2 and 5. There are two edges each.
    changed (ringed (up ∩ along)) (fun p => p.x == p.z && !p.y.isZero) == some "0.03156759" &&
      changed (ringed (ball tip 6 \ (up ∩ along))) (fun p => p.x == p.z && !p.y.isZero) == some "-0.03156759" &&
      changed (ringed (up \ along)) (fun p => p.x == p.z && !p.y.isZero) == some "0.00317245" &&
      changed (ringed (up ∩ halfSpace (vec 1 0 0) 0)) (fun p => p.x.isZero && 4 * p.y * p.y == 9 * p.z * p.z) == some "0.01074249"),
  ("a round along an edge of two cones changes nothing elsewhere, also not beyond their tip",
    let tip := vec 0 0 0
    let cone := fun (a : P3) (k : Surd) => prim [(.cone tip a k, false)] none
    let up := cone (vec 0 0 1)
    let size := fun (s : Solid) => (do return (← (← Brep.make s).measure).volume : Res _).toOption
    let changed := fun (s : Solid) (k : Surd) => do
      let l ← (do let b ← Brep.make s; b.edges.filterMapM b.spurOf : Res _).toOption
      let t ← (s.eased (fun p => l.any (·.edge.mark == p)) fun p => (p.dot p).root?.getD 0 * k).toOption
      if l.length != 2 || t.exactness != .exact then none else ((← size s) - (← size t)).decimal? 8
    -- Two joined cones, what two cones leave of a ball, and a cone joined to all below a plane. The solid angles by the edges,
    -- worked out apart from the kernel, are 0.00019515623, 0.00002837067 and 0.01047962041.
    changed (((up (q 9 4) ∪ cone (vec 3 0 4) 1) ∩ ball tip 5) \ ball tip 2) (q 1 10) == some "-0.01522219" &&
      changed ((ball tip 5 \ up 9) \ cone (vec 4 0 3) (q 9 4)) (q 1 40) == some "0.00236422" &&
      changed ((up (q 9 4) ∪ halfSpace (vec 4 0 3) 0) ∩ ball tip 5) (q 1 10) == some "-0.87330170"),
  ("a round that would leave a ledge at an edge that runs on from its own is refused",
    -- The upright edge runs on smoothly into the end of the round on the bottom edge: an ellipse where the wall is slanted.
    let wedge := fun (x : Surd) => extrude [(0, 0), (3, 0), (3 - x, q 5 2), (x, q 5 2)] 0 8
    let twice := fun (x : Surd) => do
      let s ← (wedge x).filleted (· == vec (x * q 1 2) (q 5 4) 0) (q 1 4)
      let up := (← Brep.make s).edges.filter fun e => (e.curve matches .line ..) && e.mark.x == x && e.mark.y == q 5 2
      s.filleted (fun p => up.any (·.mark == p)) (q 1 3)
    saying "an elliptic rim of a cylinder is not done" (twice (q (-1) 2)) && saying "at (19/60, 5/2, 3/10); take a smaller size" (twice 0)),
  ("a round on the rim of a part cut in two is the round on the whole rim, cut in two",
    let tip := vec 0 0 0
    let about := fun (e : Edge) (b : Brep) => e.uses.all fun u => (b.surfs[u.surf]?).any fun s => match s with
      | .sphere _ r2 => r2 == 25
      | .cone _ a _ => a.x.isZero
      | .plane n d => n.x.isZero && d.abs == 3 * n.z.abs
      | _ => false
    let round := fun (s : Solid) => (do
      let b ← Brep.make s
      s.filletedEdges b (fun e => (e.curve matches .circle ..) && about e b) (q 1 4) : Res _)
    let cone := fun (a : P3) (z : Surd) => prim [(.cone (a.smul z) a (q 16 9), false)] none
    let nothing := fun (s : Solid) => match s.volumeWithin { width := 1 / 1000, cells := 1000 } with
      | .ok v => v.lo ≤ 0 && v.hi ≤ 1 / 500
      | .error _ => false
    let same := fun (whole cut : Solid) (edges : Nat) => match (do return (← round whole, ← round (whole ∩ cut)) : Res _) with
      | .ok (r, r') => nothing (r' \ (r ∩ cut)) && nothing ((r ∩ cut) \ r') &&
        (Brep.make r').toOption.map (·.edges.length) == some edges
      | .error _ => false
    let flat := halfSpace (vec 1 0 0) (q 1 2)
    -- A ball in a cone, a cap standing on a disc, and a ball in a cone that another cone cuts, at whose crossing the round ends.
    let part := cylinder (vec 0 0 3) (vec 0 0 6) 6 ∪ (cylinder tip (vec 0 0 6) 6 ∩ ball tip 5)
    same (ball tip 5 ∩ cone (vec 0 0 1) 0) flat 6 && same part flat 15 &&
      same (ball tip 5 ∩ cone (vec 0 0 1) 1) (cone (vec 1 0 0) (-1)) 8),
  ("a round that does not grow evenly from the tip of two cones is refused, and one too wide for them",
    let tip := vec 0 0 0
    let part := (prim [(.cone tip (vec 0 0 1) (q 9 4), false), (.cone tip (vec 1 0 0) (q 9 4), false)] none ∩ ball tip 5) \ ball tip 2
    let eased := fun (r : P3 → Surd) => part.eased (fun p => p.x == p.z && !p.y.isZero) r
    let apart := prim [(.cone tip (vec 0 0 1) (q 9 4), false), (.cone (vec 1 0 0) (vec 1 0 0) (q 9 4), false)] none ∩ ball tip 5
    saying "make this round first, and set its face back with the others" (apart.eased (fun p => p.y.sign > 0) fun _ => q 1 10) &&
      saying "so that it is to the distance from the tip as at the edge's other end" (eased fun _ => q 1 10) &&
      saying "no ball of that size touches both faces there; take a smaller radius" (eased fun p => (p.dot p).root?.getD 0 * q 1 4)),
  ("edges between cones with one tip are rounded by name, with a radius that grows from the tip", puzzle.all fun (s, l, size) => (do
    let t ← (← s).easedOn l (q 12 25)
    return (t.exactness, ← volumeOf t) : Res _).toOption == some (.exact, some size)),
  ("a round that grows from the tip is refused with its reason",
    let tip := vec 0 0 0
    let two := fun (o : P3) (a b : String) => do
      let l ← feature (return prim [(.cone o (vec 0 0 1) (q 9 4), false)] none) a
      let r ← feature (return prim [(.cone o (vec 1 0 0) (q 9 4), false)] none) b
      return l ∩ r ∩ ball o 5
    let edge := fun (a b : String) (n : Nat) => EdgePick.edge a b (count := n)
    let one := two tip "up" "right"
    let far := vec 20 0 0
    let both := do return (← one) ∪ (← two far "up2" "right2")
    saying "its radius is not above 0" (do (← one).easedOn [edge "up.wall" "right.wall" 2] 0) &&
      saying "no edge is picked" (do (← one).easedOn [] 1) &&
      saying "take a smaller radius" (do (← one).easedOn [edge "up.wall" "right.wall" 2] 4) &&
      saying "round it with one radius" (do (← of "base" (block tip (vec 1 1 1))).easedOn [edge "base.top" "base.right" 1] (q 1 9)) &&
      saying "round those of each tip by themselves" (do
        (← both).easedOn [edge "up.wall" "right.wall" 2, edge "up2.wall" "right2.wall" 2] (q 1 9)))]

def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, ok) in checks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  let faults := parts.map fun p => Task.spawn fun _ => p.faults
  for l in faults do
    for why in l.get do
      failed := failed + 1
      say s!"FAILED {why}"
  say s!"{checks.length} checks of rounds, chamfers, shells and drafts by name, {parts.length} parts"
  return failed

end DressedTests
