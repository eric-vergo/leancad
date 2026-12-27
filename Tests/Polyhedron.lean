import LeanKernel.Bounds
import LeanKernel.Holes
import LeanKernel.Owners
import LeanKernel.Polyhedron
import LeanKernel.Repeats

/-!
# Tests of the Platonic, Archimedean and Catalan solids

In this file we test the 31 solids of `Solid.polyhedron` and the rotations that they are made by. The numbers of faces, edges and corners, the
volumes and the angles between faces are from a computation outside the kernel, which starts from tables of the corners' coordinates and finds
the faces as planes with all corners on one side. Its volumes agree with the closed forms in the literature, which stand here for the solids with
equal edges.

## Tags

polyhedron, rotation, dual, test
-/

namespace PolyhedronTests
open LeanKernel Solid Polyhedron

/-- `(a + b √n) / c`. -/
private def f (a : Int) (b : Int := 0) (n : Nat := 1) (c : Nat := 1) : Surd := .ofRat (mkRat a c) + .ofRat (mkRat b c) * Surd.sqrtRat n

private def dec (digits : Nat) (places : Nat) : Rat := mkRat digits (10 ^ places)

/-- The volume of a solid. -/
inductive Volume where
  /-- That with edges of the length 1. -/
  | edged (v : Surd)
  /-- The square of that whose edges touch a ball of the radius 1. -/
  | squared (v : Surd)
  /-- Either of these to fifteen places. -/
  | near (size : Size) (v : Rat)

/-- What one of the solids is known to have. -/
structure Row where
  kind : Kind
  corners : Nat
  edges : Nat
  faces : List (String × Nat)
  volume : Volume
  /-- For each two sorts of faces that meet, the number of edges where they do, the square of the cosine of the angle between them inside the
  solid, and the sign of the cosine. -/
  angles : List (String × String × Nat × Surd × Int)

/-- A solid whose faces are all alike, with `c` the cosine of the angle between two of them, below 0. -/
private def even (kind : Kind) (corners edges faces : Nat) (name : String) (volume : Surd) (c : Surd) : Row :=
  ⟨kind, corners, edges, [(name, faces)], .squared volume, [(name, name, edges, c * c, -1)]⟩

private def t := "triangle"
private def s := "square"
private def p := "pentagon"
private def h := "hexagon"

private def rows : List Row := [
  ⟨.tetrahedron, 4, 6, [(t, 4)], .edged (f 0 1 2 12), [(t, t, 6, f 1 (c := 9), 1)]⟩,
  ⟨.cube, 8, 12, [(s, 6)], .edged 1, [(s, s, 12, 0, 0)]⟩,
  ⟨.octahedron, 6, 12, [(t, 8)], .edged (f 0 1 2 3), [(t, t, 12, f 1 (c := 9), -1)]⟩,
  ⟨.dodecahedron, 20, 30, [(p, 12)], .edged (f 15 7 5 4), [(p, p, 30, f 1 (c := 5), -1)]⟩,
  ⟨.icosahedron, 12, 30, [(t, 20)], .edged (f 15 5 5 12), [(t, t, 30, f 5 (c := 9), -1)]⟩,
  ⟨.truncatedTetrahedron, 12, 18, [(t, 4), (h, 4)], .edged (f 0 23 2 12), [(h, h, 6, f 1 (c := 9), 1), (t, h, 12, f 1 (c := 9), -1)]⟩,
  ⟨.cuboctahedron, 12, 24, [(s, 6), (t, 8)], .edged (f 0 5 2 3), [(s, t, 24, f 1 (c := 3), -1)]⟩,
  ⟨.truncatedCube, 24, 36, [("octagon", 6), (t, 8)], .edged (f 21 14 2 3), [("octagon", t, 24, f 1 (c := 3), -1), ("octagon", "octagon", 12, 0, 0)]⟩,
  ⟨.truncatedOctahedron, 24, 36, [(s, 6), (h, 8)], .edged (f 0 8 2), [(s, h, 24, f 1 (c := 3), -1), (h, h, 12, f 1 (c := 9), -1)]⟩,
  ⟨.rhombicuboctahedron, 24, 48, [(s, 18), (t, 8)], .edged (f 12 10 2 3), [(t, s, 24, f 2 (c := 3), -1), (s, s, 24, f 1 (c := 2), -1)]⟩,
  ⟨.truncatedCuboctahedron, 48, 72, [("octagon", 6), (h, 8), (s, 12)], .edged (f 22 14 2),
    [("octagon", h, 24, f 1 (c := 3), -1), ("octagon", s, 24, f 1 (c := 2), -1), (h, s, 24, f 2 (c := 3), -1)]⟩,
  ⟨.snubCube, 24, 60, [(s, 6), (t, 32)], .near (.edge 1) (dec 788947739997539020645 20),
    [(t, t, 36, .ofRat (dec 797195116752 12), -1), (s, t, 24, .ofRat (dec 637540658205 12), -1)]⟩,
  ⟨.icosidodecahedron, 30, 60, [(p, 12), (t, 20)], .edged (f 45 17 5 6), [(p, t, 60, f 5 2 5 15, -1)]⟩,
  ⟨.truncatedDodecahedron, 60, 90, [("decagon", 12), (t, 20)], .edged (f 495 235 5 12),
    [("decagon", t, 60, f 5 2 5 15, -1), ("decagon", "decagon", 30, f 1 (c := 5), -1)]⟩,
  ⟨.truncatedIcosahedron, 60, 90, [(p, 12), (h, 20)], .edged (f 125 43 5 4), [(p, h, 60, f 5 2 5 15, -1), (h, h, 30, f 5 (c := 9), -1)]⟩,
  ⟨.rhombicosidodecahedron, 60, 120, [(p, 12), (t, 20), (s, 30)], .edged (f 60 29 5 3), [(p, s, 60, f 5 1 5 10, -1), (t, s, 60, f 3 1 5 6, -1)]⟩,
  ⟨.truncatedIcosidodecahedron, 120, 180, [("decagon", 12), (h, 20), (s, 30)], .edged (f 95 50 5),
    [("decagon", s, 60, f 5 1 5 10, -1), ("decagon", h, 60, f 5 2 5 15, -1), (h, s, 60, f 3 1 5 6, -1)]⟩,
  ⟨.snubDodecahedron, 60, 150, [(p, 12), (t, 80)], .near (.edge 1) (dec 3761664996273336297577 20),
    [(t, t, 90, .ofRat (dec 925638025359 12), -1), (p, t, 60, .ofRat (dec 792902221367 12), -1)]⟩,
  even .triakisTetrahedron 8 18 12 t (f 576 (c := 25)) (f (-7) (c := 11)),
  even .rhombicDodecahedron 14 24 12 "rhombus" (f 27 (c := 2)) (f (-1) (c := 2)),
  even .triakisOctahedron 14 36 24 t (f 384 (-256) 2) (f (-3) (-8) 2 17),
  even .tetrakisHexahedron 14 36 24 t 18 (f (-4) (c := 5)),
  even .deltoidalIcositetrahedron 26 48 24 "kite" (f 17408 (-11776) 2 49) (f (-7) (-4) 2 17),
  even .disdyakisDodecahedron 26 72 48 t (f 3072 (-1536) 2 49) (f (-71) (-12) 2 97),
  { even .pentagonalIcositetrahedron 38 60 24 p 1 (.ofRat (-dec 723078468334 12)) with volume := .near (.midradius 1) (dec 383859144605941677283 20) },
  even .rhombicTriacontahedron 32 60 30 "rhombus" (f 625 (-250) 5 4) (f (-1) (-1) 5 4),
  even .triakisIcosahedron 32 90 60 t (f 103000 (-45000) 5 121) (f (-24) (-15) 5 61),
  even .pentakisDodecahedron 32 90 60 t (f 372600 (-163800) 5 361) (f (-80) (-9) 5 109),
  even .deltoidalHexecontahedron 62 120 60 "kite" (f 4240000 (-1888000) 5 1089) (f (-19) (-8) 5 41),
  even .disdyakisTriacontahedron 62 180 120 t (f 508800 (-226560) 5 121) (f (-179) (-24) 5 241),
  { even .pentagonalHexecontahedron 92 150 60 p 1 (.ofRat (-dec 892418397139 12)) with volume := .near (.midradius 1) (dec 407591739792816262036 20) }]

private def make (kind : Kind) (size : Size) : Res Solid := polyhedron kind size (name := "solid")

/-- The normal and the distance of the planes of a solid of planes. -/
private def planes (s : Solid) : List (P3 × Surd) := s.surfsOf.filterMap fun | .plane n d => some (n, d) | _ => none

private def within (x y : Surd) (d : Rat) : Bool := (x - y).abs.lt (.ofRat d)

/-- The sort of a face from its name: `triangle` for `solid.triangle.7`. -/
private def sort (name : String) : String := (name.splitOn ".").getD 1 ""

/-- What is wrong with the solid of a row, if anything. -/
def Row.wrong (r : Row) : Option String := Id.run do
  let size := match r.volume with | .edged _ => .edge 1 | .squared _ => .midradius 1 | .near size _ => size
  let whole := match r.volume with | .near .. => false | _ => true
  let made : Res (Solid × Brep × Report) := do let s ← make r.kind size; let b ← Brep.make s; return (s, b, ← b.measure)
  let (solid, b, m) ← match made with | .ok x => x | .error e => return some e.why
  let count := (r.faces.map (·.2)).sum
  if (m.vertices, m.edges, m.faces.map (·.2)) != (r.corners, r.edges, [Int.ofNat count]) then
    return some s!"{m.vertices} corners, {m.edges} edges and faces {m.faces}"
  if m.vertices + count != m.edges + 2 then return some "Euler's formula"
  if m.exactness != (if whole then .exact else .rounded) || solid.remarks.isEmpty != whole then return some s!"marked {m.exactness}, {solid.remarks}"
  let right := match r.volume with
    | .edged v => (m.volume - v).sign? == some 0
    | .squared v => m.volume.sign? == some 1 && (m.volume * m.volume - v).sign? == some 0
    | .near _ v => let i := m.volume.enclose; v - dec 1 15 < i.lo && i.hi < v + dec 1 15
  if !right then return some s!"a volume of {m.volume}"
  let names := (b.faceNaming solid (b.edgeNaming solid)).map (·.sure)
  let want := r.faces.flatMap fun (n, k) => (List.range k).map fun i => [s!"solid.{n}.{i + 1}"]
  if names.length != count || !want.all names.contains then return some s!"the names {names}"
  let mut angles : List (String × String × Surd × Int) := []
  for (e, l) in b.edges.zip (b.edgeNames solid) do
    let [u, v] := e.uses | return some "an edge without two faces"
    let normal := fun (u : Use) => match b.surfs[u.surf]? with | some (.plane n _) => if u.out then n else -n | _ => vec 0 0 0
    let (n, m) := (normal u, normal v)
    let c := n.dot m
    let [[a], [a']] := l | return some s!"the names {l} at an edge"
    angles := (sort a, sort a', c * c / (n.dot n * m.dot m), -c.sign) :: angles
  for (a, a', k, square, sign) in r.angles do
    let here := angles.filter fun (b, b', _) => (b, b') == (a, a') || (b, b') == (a', a)
    if here.length != k || !here.all fun (_, _, c2, sg) => sg == sign && if whole then c2 == square else within c2 square (dec 2 12) then
      return some s!"the angles between a {a} and a {a'}: {here.map (·.2)}"
  return none

/-! ### Sizes -/

/-- A length of a boundary with flat faces, squared: of its edges, or the distance of its corners, its edges or its faces from the origin. -/
inductive Measured where | short | long | corners | middle | flats

private def Measured.of (w : Measured) (s : Solid) (b : Brep) : List Surd :=
  let ends := b.edges.map (·.corners)
  let edges := ends.filterMap fun | [p, q] => some (p, q) | _ => none
  let squares := edges.map fun (p, q) => (p - q).dot (p - q)
  match w with
  | short => (squares.mergeSort Surd.le).head?.toList
  | long => (squares.mergeSort Surd.le).getLast?.toList
  | corners => ends.flatten.map fun p => p.dot p
  | middle => edges.map fun (p, q) => let c := p.cross q; c.dot c / (p - q).dot (p - q)
  | flats => (planes s).map fun (n, d) => d * d / n.dot n

private def sizes : List (Kind × Size × Measured × Surd) := [
  (.tetrahedron, .circumradius 3, .corners, 9), (.tetrahedron, .inradius 3, .flats, 9),
  (.dodecahedron, .across 10, .flats, 25), (.dodecahedron, .edge (f 1 1 2), .long, f 3 2 2),
  (.icosahedron, .circumradius 5, .corners, 25), (.icosahedron, .across 7, .flats, f 49 (c := 4)),
  (.cuboctahedron, .edge 4, .short, 16), (.truncatedIcosahedron, .midradius 2, .middle, 4),
  (.rhombicDodecahedron, .edge 3, .long, 9), (.rhombicTriacontahedron, .across 25, .flats, f 625 (c := 4)),
  (.deltoidalIcositetrahedron, .shortEdge 2, .short, 4), (.deltoidalIcositetrahedron, .longEdge 2, .long, 4),
  (.disdyakisDodecahedron, .shortEdge 2, .short, 4), (.disdyakisDodecahedron, .longEdge 2, .long, 4),
  (.triakisIcosahedron, .inradius 6, .flats, 36), (.pentakisDodecahedron, .longEdge 5, .long, 25)]

private def sizeWrong : Kind × Size × Measured × Surd → Option String := fun (kind, size, w, v) =>
  match (do let s ← make kind size; return w.of s (← Brep.make s) : Res (List Surd)) with
  | .error e => some e.why
  | .ok l => if !l.isEmpty && l.all (· == v) then none else some s!"{l.eraseDups}, not {v}"

/-- The distance between opposite faces with some number of sides, from the planes. -/
private def acrossWrong (kind : Kind) (sides : Nat) (name : String) : Option String :=
  match make kind (.across 10 sides) with
  | .error e => some e.why
  | .ok s =>
    let faces := s.sideTags.filterMap fun | (.plane n d, [a]) => some (sort a, n, d) | _ => none
    let far := faces.filterMap fun (a, n, d) => if a != name then none else
      (faces.find? fun (_, m, _) => (m.dot n).sign < 0 && m.parallel n).map fun (_, m, e) =>
        let long := -(m.dot n) / n.dot n
        (d + e / long) * (d + e / long) / n.dot n
    if !far.isEmpty && far.all fun x => if s.exactness == .exact then x == 100 else within x 100 (dec 1 15) then none else some s!"{far.eraseDups}"

private def acrosses : List (Kind × Nat × String) := [
  (.truncatedTetrahedron, 3, t), (.truncatedTetrahedron, 6, h), (.truncatedCuboctahedron, 4, s), (.truncatedCuboctahedron, 6, h),
  (.truncatedCuboctahedron, 8, "octagon"), (.rhombicosidodecahedron, 5, p), (.snubCube, 4, s), (.snubDodecahedron, 5, p)]

/-! ### Rotations -/

private def groups : List (RotationGroup × Nat) := [(.tetrahedron, 12), (.cube, 24), (.dodecahedron, 60)]

/-- Whether the rotations of `G` are `n` different ones, each a rotation, and closed under one after the other. -/
private def isGroup (G : RotationGroup) (n : Nat) : Bool :=
  let l := G.all
  l.length == n && l.eraseDups.length == n && l.head? == some .one &&
    (l.all fun g => [g.i, g.j, g.k].all (fun v => v.dot v == 1) && g.i.cross g.j == g.k) && l.all fun g => l.all fun h => l.contains (g.after h)

/-- Whether each rotation of its group takes the planes of the solid of a kind to these planes, exactly. -/
private def keeps (kind : Kind) : Bool :=
  match make kind (.midradius 1) with
  | .error _ => false
  | .ok s =>
    let l := planes s
    kind.shape.group.all.all fun g => l.all fun (n, d) => l.any fun (m, e) => m == g.on n && e == d

/-- Kinds and their duals. -/
private def duals : List (Kind × Kind) := [(.cube, .octahedron), (.dodecahedron, .icosahedron),
  (.truncatedTetrahedron, .triakisTetrahedron), (.cuboctahedron, .rhombicDodecahedron), (.truncatedCube, .triakisOctahedron),
  (.truncatedOctahedron, .tetrakisHexahedron), (.rhombicuboctahedron, .deltoidalIcositetrahedron), (.truncatedCuboctahedron, .disdyakisDodecahedron),
  (.icosidodecahedron, .rhombicTriacontahedron), (.truncatedDodecahedron, .triakisIcosahedron), (.truncatedIcosahedron, .pentakisDodecahedron),
  (.rhombicosidodecahedron, .deltoidalHexecontahedron), (.truncatedIcosidodecahedron, .disdyakisTriacontahedron)]

/-- Whether the corners of `a` are the points `n / d` for the faces `n · x = d` of `b`, where the edges of both touch the ball of radius 1. -/
private def polarTo (a b : Kind) : Bool :=
  match (do let s ← make a (.midradius 1); return (← Brep.make s, ← make b (.midradius 1)) : Res (Brep × Solid)) with
  | .error _ => false
  | .ok (b, u) =>
    let corners := (b.edges.flatMap (·.corners)).eraseDups
    let poles := (planes u).map fun (n, d) => n.smul (1 / d)
    corners.length == poles.length && corners.all fun c => poles.any (· == c)

/-- Whether the edges of a rounded shape that should have one length differ by less than a part in 10¹⁷. -/
private def close (kind : Kind) : Bool := kind.shape.edges.all fun l =>
  let squares := l.map fun (p, q) => (p - q).dot (p - q)
  -- The squares differ by twice the share by which the lengths do.
  squares.all fun x => squares.all fun y => (x - y).lt (y * .ofRat (dec 2 17))

/-! ### Cuts repeated by the rotations -/

/-- A round hole square to each face of a dodecahedron, by a cylinder about the axis of the first. -/
def drilled : Res Solid := feature do
  let axis := vec 0 1 golden
  (← polyhedron .dodecahedron (.across 10)).cutCopies (cylinder (axis.smul 2) (axis.smul 4) 1) (.turns .dodecahedron axis)
/-- A hole beside the middle of a face of a cube, repeated by all its rotations. -/
def beside : Res Solid := feature do
  return ← (← polyhedron .cube (.edge 10)).cutCopies (block (vec 1 2 4) (vec 2 3 6)) (.turns .cube)
/-- The same about another point. -/
def away : Res Solid := feature do
  return ← (← (← polyhedron .cube (.edge 10)).moved (vec 7 0 0)).cutCopies (block (vec 8 2 4) (vec 9 3 6)) (.turns .cube (centre := vec 7 0 0))
/-- The feature `hole` repeated. -/
def hole : Res Solid := feature do return (← polyhedron .cube (.edge 10)) \ cylinder (vec 0 0 3) (vec 0 0 6) 1
def holes : Res Solid := feature do (← hole).repeated ["hole"] (.turns .cube (some (vec 0 0 1)))
/-- A cube cut back at its corners by planes: an octahedron cuts it down to a cuboctahedron. -/
def cornersOff : Res Solid := feature do
  return ← (← polyhedron .cube (.edge 2)).cutCopies (halfSpace (vec (-1) (-1) (-1)) (-2)) (.turns .cube (some (vec 1 1 1)))

/-! ### Tools that turn, or not, about the direction -/

private def about (tool : Solid) (group : RotationGroup) (dir : P3) (without : List String := []) : Option (List Copy) :=
  ((Pattern.turns group (some dir)).copiesFor tool without).toOption

/-- A tool, a group and a direction, with the number of copies that are made. Where there are more than places, some turn about the direction
does not keep the tool. -/
private def tools : List (String × Solid × RotationGroup × P3 × Nat) :=
  let z := vec 0 0 1
  let d := vec 1 1 1
  let across := vec 0 1 golden
  let peg := cylinder (vec 0 0 3) (vec 0 0 7) 1
  let bar := block (vec (-1) (-1) 3) (vec 1 1 7)
  let corners := unions [ball (vec 2 2 5) 1, ball (vec (-2) 2 5) 1, ball (vec (-2) (-2) 5) 1, ball (vec 2 (-2) 5) 1]
  [("a cylinder", peg, .cube, z, 6),
    ("a cylinder about the axis of a pentagon", cylinder (across.smul 2) (across.smul 4) 1, .dodecahedron, across, 12),
    ("a cylinder beside the axis", cylinder (vec 1 0 3) (vec 1 0 7) 1, .cube, z, 24),
    ("a cone", frustum (vec 0 0 3) (vec 0 0 7) 2 1, .cube, z, 6), ("a ball on the axis", ball (d.smul 3) 1, .cube, d, 8),
    ("a ball beside the axis", ball (vec 3 3 4) 1, .cube, d, 24), ("a square block", bar, .cube, z, 6),
    ("a square block about a three-fold axis", bar, .cube, d, 24), ("a slot", block (vec (-2) (-1) 3) (vec 2 1 7), .cube, z, 12),
    ("a slot about a two-fold axis", block (vec (-2) (-1) 3) (vec 2 1 7), .tetrahedron, z, 6),
    ("a named tool", (peg.tagged "wall").called "drill", .cube, z, 6), ("a cylinder and a block", peg ∪ bar, .cube, z, 6),
    ("a block with a hole", bar \ peg, .cube, z, 6), ("four balls that change places", corners, .cube, z, 6),
    ("three of them", corners \ ball (vec 2 2 5) 1, .cube, z, 24), ("a half space", halfSpace (-d) (-2), .cube, d, 8),
    ("a direction on no axis", bar, .cube, vec 1 2 3, 24), ("an elliptic cylinder", ellipticCylinder 2 1 3 5, .tetrahedron, z, 6),
    ("an elliptic cylinder about a four-fold axis", ellipticCylinder 2 1 3 5, .cube, z, 12),
    ("an elliptic cylinder that is round", ellipticCylinder 2 2 3 5, .cube, z, 6)]

/-- Every rotation of the group is among the copies of a tool that does not turn about the direction, and no place that is left out has one. -/
private def allTurns : Bool :=
  let slot := block (vec (-2) (-1) 3) (vec 3 1 7)
  let z := vec 0 0 1
  match about slot .cube z, about slot .cube z ["3"] with
  | some l, some m =>
    (RotationGroup.cube.all.all fun g => (l.filter fun c => c.i == g.i && c.j == g.j && c.k == g.k).length == 1) &&
      (l.map (·.number)).eraseDups.length == 24 && l.all (!·.remarks.isEmpty) && m.length == 20 && m.all fun c => !c.number.startsWith "3"
  | _, _ => false

/-- One copy in a place can be left out by its number. -/
private def oneLeftOut : Bool :=
  let numbers := fun (l : List String) => (about (block (vec (-2) (-1) 3) (vec 3 1 7)) .cube (vec 0 0 1) l).map (·.map (·.number))
  match numbers [], numbers ["3-2", "5"] with
  | some l, some m => m == l.filter fun n => n != "3-2" && !["5", "5-2", "5-3", "5-4"].contains n
  | _, _ => false

/-- A slot in each side of a cube, crossed by the turned ones, and a repeated one. -/
def slots : Res Solid := feature do
  return ← (← polyhedron .cube (.edge 10)).cutCopies (block (vec (-2) (-1) 4) (vec 2 1 6)) (.turns .cube (some (vec 0 0 1)))
def slot : Res Solid := feature do return (← polyhedron .cube (.edge 10)) \ block (vec (-2) (-1) 4) (vec 2 1 6)
def slotsAgain : Res Solid := feature do (← slot).repeated ["slot"] (.turns .cube (some (vec 0 0 1)))
/-- A cut after a piece is joined goes into the pieces of all copies: a stud on each side, and a hole through each. -/
def studs : Res Solid := feature do
  let joined ← (← polyhedron .cube (.edge 10)).joinCopies (block (vec (-1) (-1) 4) (vec 1 1 7)) (.turns .cube (some (vec 0 0 1))) (name := "stud")
  joined.cutCopies (block (vec (-0.5) (-0.5) 6) (vec 0.5 0.5 8)) (.turns .cube (some (vec 0 0 1)))

private def withPi (a b : Surd) : Val := Val.ofSurd a + Val.ofSurd b * Val.pi

private def volumes : List (String × Res Solid × Val) := [
  ("a hole in each side of a cube", holes, withPi 1000 (-12)), ("a hole beside the middle of each side", beside, withPi 976 0),
  ("the same about another point", away, withPi 976 0), ("a cube without its corners", cornersOff, withPi (f 20 (c := 3)) 0),
  -- A cross of two slots of 4 by 2, which share 2 by 2, is 12 in area and 1 deep.
  ("crossed slots", slots, withPi 928 0), ("crossed slots, repeated", slotsAgain, withPi 928 0),
  -- Six studs of 2 by 2 by 2, each less a hole of 1 by 1 by 1.
  ("holes in joined studs", studs, withPi 1042 0)]

/-- Whether the copy `n` of the hole is in the face `n` of the dodecahedron. -/
private def numbersAgree : Res Bool := do
  let s ← drilled
  let b ← Brep.make s
  let l := (b.edgeNames s).map (·.flatten)
  let own := fun (n : Nat) => [s!"drilled.pentagon.{n}", s!"drilled.{n}.wall"]
  return (List.range 12).all fun n => l.any fun e => (own (n + 1)).all e.contains

private def refusals : List (String × Res Solid × String) := [
  ("no size", make .cube (.edge 0), "above 0"),
  ("no size, of a kind with a vowel", make .icosidodecahedron (.edge 0), "an icosidodecahedron"),
  ("edges of several lengths", make .triakisTetrahedron (.edge 1), "2 lengths"),
  ("edges of three lengths", make .disdyakisTriacontahedron (.edge 1), "3 lengths"),
  ("no opposite faces", make .tetrahedron (.across 1), "opposite"),
  ("no opposite faces of a dual", make .pentagonalIcositetrahedron (.across 1), "opposite"),
  ("several sorts of opposite faces", make .cuboctahedron (.across 1), "square, triangle"),
  ("no such faces", make .cuboctahedron (.across 1 (some 5)), "no faces of 5 sides, but squares, triangles"),
  ("no ball through the corners", make .rhombicDodecahedron (.circumradius 1), "no ball goes through them"),
  ("no ball at the faces", make .snubCube (.inradius 1), "no ball touches them all"),
  ("a copy that is not there", do
    (← make .cube (.edge 10)).cutCopies (block (vec (-2) (-1) 4) (vec 2 1 6)) (.turns .cube (some (vec 0 0 1))) ["3-3"] (name := "cut"),
    "1 to 6-2, several in each place"),
  ("turned copies as bodies", do
    let l ← (block (vec (-2) (-1) 4) (vec 2 1 6)).copiedApart (.turns .cube (some (vec 0 0 1))) (name := "tile")
    l.body "tile.1", "so there are 2 copies in each place. Name in `without`"),
  ("no direction", do (← make .cube (.edge 1)).cutCopies (ball (vec 0 0 1) 1) (.turns .cube (some (vec 0 0 0))) (name := "cut"), "no direction")]

/-- Solids whose STEP files are checked. -/
def files : List (String × Res Solid) :=
  ([(.truncatedIcosahedron, .edge 10), (.snubCube, .edge 10), (.disdyakisDodecahedron, .midradius 10), (.pentagonalIcositetrahedron, .midradius 10)] :
    List (Kind × Size)).map (fun (k, size) => (s!"polyhedron-{k.words.replace " " "-"}", make k size)) ++ [("polyhedron-drilled", drilled)]

/-- Whether the boundary of a kind is found in a few seconds: that of a solid with 60 faces or more takes longer. -/
private def quick (kind : Kind) : Bool := (kind.shape.faces.flatMap kind.shape.normals).length < 60

/-- Runs the tests and gives how many failed. Those that need the boundary of a solid with 60 faces or more run only with `all`. The planes of
these solids are compared with the corners of their duals, and with their own places after each rotation, in any case. -/
def run (say : String → IO Unit) (all : Bool := false) : IO Nat := do
  let now := fun (k : Kind) => all || quick k
  let mut failed := 0
  let checks : List (String × Task (Option String)) :=
    ((rows.filter (now ·.kind)).map fun r => (s!"{r.kind}", Task.spawn fun _ => r.wrong)) ++
    ((sizes.filter (now ·.1)).map fun x => (s!"{x.1} by {repr x.2.1}", Task.spawn fun _ => sizeWrong x)) ++
    (acrosses.map fun (k, n, name) => (s!"{k} across its faces of {n} sides", Task.spawn fun _ => acrossWrong k n name)) ++
    (volumes.map fun (what, s, v) => (what, Task.spawn fun _ => match (do return (← report (← s)).volume : Res Val) with
      | .error e => some e.why
      | .ok w => if (w - v).sign? == some 0 then none else some s!"{w}, not {v}")) ++
    (refusals.map fun (what, s, word) => (what, Task.spawn fun _ => match s with
      | .ok _ => some "not refused"
      | .error e => if (e.why.splitOn word).length > 1 then none else some e.why))
  let holds : List (String × Task Bool) :=
    (groups.map fun (G, n) => (s!"the rotations of the {repr G}", Task.spawn fun _ => isGroup G n)) ++
    (Kind.all.map fun k => (s!"the rotations keep the {k}", Task.spawn fun _ => keeps k)) ++
    (((duals ++ duals.map Prod.swap).filter (now ·.1)).map fun (a, b) =>
      (s!"the corners of the {a} and the faces of the {b}", Task.spawn fun _ => polarTo a b)) ++
    ((Kind.all.filter (·.shape.rounded)).map fun k => (s!"the edges of the {k}", Task.spawn fun _ => close k)) ++
    (tools.map fun (what, tool, G, dir, n) => (s!"the copies of {what}", Task.spawn fun _ => (about tool G dir).map (·.length) == some n)) ++
    [("a tool that does not turn has all copies", Task.spawn fun _ => allTurns),
      ("one copy of a place is left out", Task.spawn fun _ => oneLeftOut),
      ("a tile once in each place", Task.spawn fun _ => (((block (vec (-2) (-1) 4) (vec 2 1 6)).copiedApart (.turns .cube (some (vec 0 0 1)))
        ((List.range 6).map fun n => s!"{n + 1}-2") (name := "tile")).toOption.map (·.names.length)) == some 6),
      ("a remark tells of all copies", Task.spawn fun _ => (slots.toOption.map (·.remarks.length)) == some 1),
      ("no remark without them", Task.spawn fun _ => (drilled.toOption.map (·.remarks.length)) == some 0),
      ("every kind has a row", Task.spawn fun _ => rows.map (·.kind) == Kind.all),
      ("copies and faces have the same numbers", Task.spawn fun _ => numbersAgree.toOption == some true)]
  for (what, w) in checks do
    if let some why := w.get then failed := failed + 1; say s!"FAILED {what}: {why}"
  for (what, w) in holds do
    if !w.get then failed := failed + 1; say s!"FAILED {what}"
  say s!"{checks.length + holds.length} checks of polyhedra and rotations: {failed} failed"
  return failed

end PolyhedronTests
