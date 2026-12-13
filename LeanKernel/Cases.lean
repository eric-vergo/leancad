/-
Cases of brep-bench, each built from its description there.
-/
import LeanKernel.Skin
namespace LeanKernel.Cases
open LeanKernel Solid

def o : P3 := vec 0 0 0
def zAxis : P3 := vec 0 0 1

/-! ### primitives -/
def box : Solid := block o (vec 10 20 30)
def coneFrustum : Solid := frustum o (vec 0 0 6) 5 2
def cylinder : Solid := Solid.cylinder o (vec 0 0 10) 5
def extrudedL : Solid := extrude [(0, 0), (20, 0), (20, 5), (5, 5), (5, 15), (0, 15)] 0 8
def washerOutline : List P2 := [(6, 0), (10, 0), (10, 4), (6, 4)]
def revolvedWasher : Solid := revolve washerOutline
def revolvedSector : Solid := sector (revolve washerOutline) 0 1
def sphere : Solid := ball o 5
def torus : Solid := ring o zAxis 10 2

/-! ### boolean -/
def cube (a : Surd) : Solid := block o (vec a a a)
def blockA : Solid := block o (vec 10 10 10)
def blockB : Solid := block (vec 5 5 0) (vec 15 15 10)
def drill (x y r lo hi : Surd) : Solid := Solid.cylinder (vec x y lo) (vec x y hi) r

/-- The dog bone: its waist is the strip between its sides less the blends' rounds, out to
where they touch the lobes. -/
def bossOnALobe : Solid :=
  let m : Surd := 30 - 2 * root 39                 -- the blends' centres
  let t : P2 := (m + ratio 3 8 * (30 - m), ratio 25 4)   -- where one touches a lobe
  let waist := extrude [(-t.1, -t.2), (t.1, -t.2), (30, 0), (t.1, t.2), (-t.1, t.2), (-30, 0)] 0 10
  -- (Above each side only the corners beyond the blends' centres are the waist's.)
  let gap := fun (s : Surd) => extrude [(-m, 4 * s), (m, 4 * s), (m, 7 * s), (-m, 7 * s)] 0 10
  let blend := fun (x y : Surd) => drill x y 6 0 10
  let plate := unions [cuts waist [gap 1, gap (-1), blend m 10, blend (-m) 10, blend m (-10), blend (-m) (-10)],
    drill 30 0 10 0 10, drill (-30) 0 10 0 10]
  plate ∪ drill 30 0 10 0 30

def boxMinusThroughCylinder : Solid := blockA \ drill 5 5 3 (-1) 11
def boxesCommon : Solid := blockA ∩ blockB
def boxesCut : Solid := blockA \ blockB
def boxesSharingAFace : Solid := blockA ∪ block (vec 10 0 0) (vec 20 10 10)
def boxesSharingPartOfAFace : Solid := blockA ∪ block (vec 5 0 10) (vec 15 10 20)
def boxesUnion : Solid := blockA ∪ blockB
def chainOfThreeBalls : Solid := ball o 5 ∪ ball (vec 7 0 0) 4 ∪ ball (vec 10 4 0) 3
def chainOfThreeBallsHalved : Solid := chainOfThreeBalls ∩ halfSpace (vec 0 0 (-1)) 0
def countersink : Solid :=
  let x : Surd := ratio 599 10
  cuts (drill 0 0 100 (-20) 20) [drill 0 0 60 0 20, drill x 0 (ratio 7 2) (-15) 0,
    frustum (vec x 0 0) (vec x 0 (-4)) 4 0]
def crossDrilledCube : Solid :=
  let a : List Surd := [ratio 15 2, 15, ratio 45 2]
  let r : Surd := ratio 5 2
  cuts (cube 30) (a.map (fun y => Solid.cylinder (vec (-1) y 15) (vec 31 y 15) r) ++
    a.map (fun x => Solid.cylinder (vec x (-1) 15) (vec x 31 15) r) ++
    a.flatMap fun x => a.map fun y => drill x y r (-1) 31)
def diamondPlugSquareBore : Solid :=
  (block (vec (-2) (-2) 0) (vec 2 2 1) \ block (vec (-1) (-1) 0) (vec 1 1 1)) ∪
    extrude [(ratio 3 2, 0), (0, ratio 3 2), (ratio (-3) 2, 0), (0, ratio (-3) 2)] 0 1
def drilledPlate : Solid :=
  cuts (block o (vec 100 20 10)) ((List.range 9).map fun k => drill (Surd.ofRat (10 * (k + 1 : Nat))) 10 2 (-1) 11)
def halfCylinderBossTangent : Solid := blockA ∪ drill 10 5 5 0 10
def halfTorus : Solid := ring o zAxis 10 2 ∩ halfSpace (vec (-1) 0 0) 0
def hemisphere : Solid := ball o 5 ∩ halfSpace (vec 0 0 (-1)) 0
def indexedPattern : Solid :=
  let h : Surd := ratio 1 2
  let s : Surd := root 3 * h
  cuts (drill 0 0 20 (-5) 0) ([(1, 0), (h, s), (-h, s), (-1, 0), (-h, -s), (h, -s)].map fun ((c, s) : P2) =>
    drill (12 * c) (12 * s) 2 (-6) 1)
def linkedTori : Solid := ring o zAxis 3 (ratio 1 2) ∪ ring (vec 3 0 0) (vec 0 1 0) 3 (ratio 1 2)
def napkinRing : Solid := ball o 5 \ drill 0 0 3 (-6) 6
def nestedShells : Solid :=
  (ball o 10 \ ball (vec 1 0 0) 8) ∪ (ball (vec 1 1 0) 6 \ ball (vec 1 1 1) 4) ∪
    ball (vec 1 (ratio 3 2) (ratio 3 2)) 2
def offsetHoleSphere : Solid := ball o 20 \ Solid.cylinder (vec 5 (-21) 0) (vec 5 21 0) 6
def plateCrossDrilled : Solid :=
  cuts (block o (vec 14 8 4)) [drill (ratio 7 2) 4 (ratio 5 4) (-1) 5, drill (ratio 21 2) 4 (ratio 5 4) (-1) 5,
    Solid.cylinder (vec (-1) (ratio 9 2) 2) (vec 15 (ratio 9 2) 2) (ratio 7 5)]
def reuleauxTetrahedron : Solid :=
  ball o 10 ∩ ball (vec 10 0 0) 10 ∩ ball (vec 5 (5 * root 3) 0) 10 ∩
    ball (vec 5 (ratio 5 3 * root 3) (ratio 10 3 * root 6)) 10
def ringOfBalls : Solid :=
  let h : Surd := ratio 1 2
  let s : Surd := root 3 * h
  let quarter : List P2 := [(1, 0), (s, h), (h, s)]
  let all := quarter ++ quarter.map (fun (x, y) => (-y, x)) ++ quarter.map (fun (x, y) => (-x, -y)) ++
    quarter.map fun (x, y) => (y, -x)
  unions (all.map fun (x, y) => ball (vec (10 * x) (10 * y) 0) 3)
def skewCylindersUnited : Solid :=
  let k : Surd := 30 * (root 46).inv
  Solid.cylinder (vec 0 0 (-15)) (vec 0 0 15) (ratio 15 2) ∪
    Solid.cylinder (vec (-10) (-8) 5) (vec (-10) (-8) 5 + (vec 6 3 (-1)).smul k) (ratio 15 2)
def sphereLens : Solid := ball o 5 ∩ ball (vec 6 0 0) 5
def spherePocket : Solid := block (vec (-10) (-10) (-10)) (vec 10 10 0) \ ball o 5
def spheresUnion : Solid := ball o 5 ∪ ball (vec 6 0 0) 5
def bars : Solid × Solid := (Solid.cylinder (vec (-15) 0 0) (vec 15 0 0) 5, Solid.cylinder (vec 0 (-15) 0) (vec 0 15 0) 5)
def steinmetzCommon : Solid := bars.1 ∩ bars.2
def steinmetzUnion : Solid := bars.1 ∪ bars.2
def steppedShaft : Solid := drill 0 0 5 0 10 ∪ drill 0 0 3 10 20
def toriCommon : Solid := ring (vec 0 0 (-1)) zAxis 5 2 ∩ ring (vec 0 0 1) zAxis 5 2
def tubeFlushEnds : Solid := drill 0 0 5 0 10 \ drill 0 0 3 0 10
def tube : Solid := drill 0 0 5 0 10 \ drill 0 0 3 (-1) 11
def unequalLens : Solid := ball o 5.511 ∩ ball (vec 4.231 3.467 2.653) 3.317

/-! ### chamfer: the flat ones -/
def octahedron (a : Surd) : Solid :=
  let s : List Surd := [1, -1]
  prim (s.flatMap fun x => s.flatMap fun y => s.map fun z => (.plane (vec x y z) a, false))
    (some ((Box.point o).grow (up a)))

/-- The cases, under brep-bench's names. -/
def all : List (String × Res Solid) := [
  ("primitives/box", .ok box),
  ("primitives/cone-frustum", .ok coneFrustum),
  ("primitives/cylinder", .ok cylinder),
  ("primitives/extruded-l", .ok extrudedL),
  ("primitives/revolved-sector", .ok revolvedSector),
  ("primitives/revolved-washer", .ok revolvedWasher),
  ("primitives/sphere", .ok sphere),
  ("primitives/torus", .ok torus),
  ("boolean/boss-on-a-lobe-of-the-same-radius", .ok bossOnALobe),
  ("boolean/box-minus-through-cylinder", .ok boxMinusThroughCylinder),
  ("boolean/boxes-common", .ok boxesCommon),
  ("boolean/boxes-cut", .ok boxesCut),
  ("boolean/boxes-sharing-a-face", .ok boxesSharingAFace),
  ("boolean/boxes-sharing-part-of-a-face", .ok boxesSharingPartOfAFace),
  ("boolean/boxes-union", .ok boxesUnion),
  ("boolean/chain-of-three-balls-halved", .ok chainOfThreeBallsHalved),
  ("boolean/chain-of-three-balls", .ok chainOfThreeBalls),
  ("boolean/countersink-undercutting-a-counterbore", .ok countersink),
  ("boolean/cross-drilled-cube", .ok crossDrilledCube),
  ("boolean/diamond-plug-square-bore", .ok diamondPlugSquareBore),
  ("boolean/drilled-plate", .ok drilledPlate),
  ("boolean/elbow-tighter-than-its-tube", .error "no turn of a disk across its own axis"),
  ("boolean/golf-ball", .error "its dimples' centres need the root of 1 + φ², a root within a root"),
  ("boolean/half-cylinder-boss-tangent", .ok halfCylinderBossTangent),
  ("boolean/half-torus", .ok halfTorus),
  ("boolean/hemisphere", .ok hemisphere),
  ("boolean/indexed-pattern", .ok indexedPattern),
  ("boolean/linked-tori", .ok linkedTori),
  ("boolean/napkin-ring", .ok napkinRing),
  ("boolean/nested-shells", .ok nestedShells),
  ("boolean/offset-hole-sphere", .ok offsetHoleSphere),
  ("boolean/plate-cross-drilled-through-its-holes", .ok plateCrossDrilled),
  ("boolean/reuleaux-tetrahedron", .ok reuleauxTetrahedron),
  ("boolean/ring-of-balls", .ok ringOfBalls),
  ("boolean/skew-cylinders-united", .ok skewCylindersUnited),
  ("boolean/sphere-lens", .ok sphereLens),
  ("boolean/sphere-pocket", .ok spherePocket),
  ("boolean/spheres-union", .ok spheresUnion),
  ("boolean/steinmetz-common", .ok steinmetzCommon),
  ("boolean/steinmetz-union", .ok steinmetzUnion),
  ("boolean/stepped-shaft", .ok steppedShaft),
  ("boolean/thread-crest-on-the-shank-across-its-runout", .error "no helical surfaces"),
  ("boolean/tori-common", .ok toriCommon),
  ("boolean/tube-flush-ends", .ok tubeFlushEnds),
  ("boolean/tube", .ok tube),
  ("boolean/unequal-lens-aslant", .ok unequalLens),
  ("chamfer/cube-all-edges", (cube 10).chamferAll 2 true),
  ("chamfer/cube-all-edges-mitered", (cube 10).chamferAll 2 false),
  ("chamfer/octahedron-all-edges", (octahedron 10).chamferAll (root 6) true)]

end LeanKernel.Cases
