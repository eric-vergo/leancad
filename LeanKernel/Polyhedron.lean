import LeanKernel.Feature
import LeanKernel.Ops
import LeanKernel.Rotations

/-!
# Platonic, Archimedean and Catalan solids

In this file we make the 5 Platonic solids, the 13 Archimedean solids and the 13 duals of these, the Catalan solids:

    def ball : Res Solid := feature do polyhedron .truncatedIcosahedron (.edge 10)
    def die : Res Solid := feature do polyhedron .rhombicTriacontahedron (.across 25)

There is no table of corners. The mirrors of a regular solid cut space into equal wedges, and a wedge has three edges, which are axes of the
solid (`RotationGroup.wedge`). A corner on one, between two or between all three of them, at the same distance from the mirrors that it is not
on, gives with its images a solid whose edges all have one length (Wythoff's construction). Its faces are square to the axes. The faces of its
dual are square to the directions of its corners.

The numbers of 27 of the solids are sums of square roots, and these are exact. The snub cube, the snub dodecahedron and their duals need the root
of a cubic, which the kernel's numbers do not have. For these the corner is taken at rational coordinates beside its place (`snubCorner`). The
rotations stay exact, so such a solid has all its faces, each of them flat, and all its rotations exactly; but edges that should be equal differ
by less than a part in 10¹⁷. It is marked as rounded, with a remark.

## Main definitions

* `LeanKernel.Polyhedron.Kind`: the 31 solids.
* `LeanKernel.Polyhedron.Size`: the sizes that one can be given by.
* `LeanKernel.Polyhedron.Shape`: a face, a corner and an edge of each sort, from which the rotations make all.
* `LeanKernel.Solid.polyhedron`: the solid of a kind and a size.

## Tags

polyhedron, Platonic solid, Archimedean solid, Catalan solid, dual, Wythoff construction, symmetry
-/

namespace LeanKernel
namespace Polyhedron

/-- The Platonic solids, the Archimedean solids, and the duals of these in the same order. -/
inductive Kind where
  | tetrahedron | cube | octahedron | dodecahedron | icosahedron
  | truncatedTetrahedron | cuboctahedron | truncatedCube | truncatedOctahedron | rhombicuboctahedron | truncatedCuboctahedron | snubCube
  | icosidodecahedron | truncatedDodecahedron | truncatedIcosahedron | rhombicosidodecahedron | truncatedIcosidodecahedron | snubDodecahedron
  | triakisTetrahedron | rhombicDodecahedron | triakisOctahedron | tetrakisHexahedron | deltoidalIcositetrahedron | disdyakisDodecahedron
  | pentagonalIcositetrahedron
  | rhombicTriacontahedron | triakisIcosahedron | pentakisDodecahedron | deltoidalHexecontahedron | disdyakisTriacontahedron
  | pentagonalHexecontahedron
deriving DecidableEq, Repr, Inhabited

/-- What a polyhedron is given by: one length. -/
inductive Size where
  /-- The length of its edges, where all have one. -/
  | edge (length : Surd)
  /-- The length of its shortest edges. -/
  | shortEdge (length : Surd)
  /-- The length of its longest edges. -/
  | longEdge (length : Surd)
  /-- The distance between two opposite faces, where a face has one opposite to it. Where faces of several sorts have, `sides` is the number of
  sides of those that are meant. -/
  | across (height : Surd) (sides : Option Nat := none)
  /-- The radius of the ball through all corners. -/
  | circumradius (radius : Surd)
  /-- The radius of the ball that touches all edges. -/
  | midradius (radius : Surd)
  /-- The radius of the ball that touches all faces. -/
  | inradius (radius : Surd)
deriving Repr, Inhabited

/-- The number that a size has. -/
def Size.length : Size → Surd
  | edge a | shortEdge a | longEdge a | across a _ | circumradius a | midradius a | inradius a => a

/-! ### The wedge between the mirrors -/

/-- An edge of the wedge between three mirrors: the axis along `dir`. The point `dir` times `far` is at the distance 1/2 from the mirror that
`dir` is not on, and a turn about the axis by one part in `order` keeps the solid. `on` is whether the corner of the solid is off that mirror. -/
structure Ray where
  dir : P3
  far : Surd
  order : Nat
  on : Bool := false
deriving Repr, Inhabited

end Polyhedron

open Polyhedron

/-- The three edges of a wedge of the solids with the rotations of a group. For the cube and the dodecahedron they go through a face, a corner
and the middle of an edge of that solid, and for the tetrahedron through a corner, a face and the middle of an edge. `a`, `b` and `c` say which
of them the corner is made from. -/
def RotationGroup.wedge (G : RotationGroup) (a b c : Bool) : Ray × Ray × Ray :=
  let half : Surd := .ofRat (1 / 2); let root := Surd.sqrtRat 2 * half; let gold := golden * half
  match G with
  | .tetrahedron => (⟨vec 1 1 1, root * half, 3, a⟩, ⟨vec 1 1 (-1), root * half, 3, b⟩, ⟨vec 1 0 0, root, 2, c⟩)
  | .cube => (⟨vec 1 0 0, root, 4, a⟩, ⟨vec 1 1 1, half, 3, b⟩, ⟨vec 1 1 0, root, 2, c⟩)
  | .dodecahedron => (⟨vec 0 1 golden, half, 5, a⟩, ⟨vec (golden - 1) 0 golden, gold, 3, b⟩, ⟨vec 0 0 1, golden, 2, c⟩)

namespace Polyhedron

/-- `mirrored n p` is the mirror image of `p` at the plane through the origin square to `n`. -/
def mirrored (n p : P3) : P3 := p - n.smul (2 * n.dot p / n.dot n)

/-- `polar n p` is the corner of the dual that belongs to the face through `p` square to `n`: each corner `q` of a solid has the face `q · x = 1`
of the dual. -/
def polar (n p : P3) : P3 := n.smul (1 / n.dot p)

/-- The name of a flat shape with `n` equal sides and angles. -/
def polygon : Nat → String
  | 3 => "triangle" | 4 => "square" | 5 => "pentagon" | 6 => "hexagon" | 8 => "octagon" | 10 => "decagon" | _ => "face"

/-- Faces of one sort. -/
structure Faces where
  name : String
  sides : Nat
  /-- The normals of some of them, out of the solid and of one length. The rotations take these to all. -/
  normals : List P3
  /-- They are in the planes `n · x = far`, `n` a normal. -/
  far : Surd
deriving Repr, Inhabited

/-- A polyhedron about the origin, of some size: of each sort of its faces, corners and edges one or a few, which the rotations of `group` take
to all. -/
structure Shape where
  group : RotationGroup
  faces : List Faces
  corners : List P3
  /-- Lists of edges, each edge by its ends. Edges in one list have one length, and those of different lists different ones. -/
  edges : List (List (P3 × P3))
  /-- Whether numbers in it are rounded. -/
  rounded : Bool := false
deriving Repr, Inhabited

/-- The solid whose edges are all of the length 1, with its corner made from the edges of the wedge that are `on`, or, with `dual`, the dual of
that solid, whose faces have the name and the number of sides `dual`. -/
def Shape.uniform (G : RotationGroup) (a b c : Bool) (dual : Option (String × Nat) := none) : Shape :=
  let (a, b, c) := G.wedge a b c
  let p := [a, b, c].foldl (fun p r => if r.on then p + r.dir.smul r.far else p) (vec 0 0 0)
  let sides := fun (r s t : Ray) => r.order * (s.on.toNat + t.on.toNat)
  let around := [(a, b, c), (b, c, a), (c, a, b)]
  let mirror : Ray × Ray × Ray → P3 → P3 := fun (_, s, t) => mirrored (s.dir.cross t.dir)
  -- An axis goes through a face where the corner has three images or more about it.
  let real := around.filter fun (r, s, t) => sides r s t ≥ 3
  let off := around.filter (·.1.on)
  let corners := if off.length = 3 then [p, mirror (a, b, c) p] else [p]
  match dual with
  | none =>
    { group := G, corners, edges := [off.map fun r => (p, mirror r p)]
      faces := real.map fun (r, s, t) => ⟨polygon (sides r s t), sides r s t, [r.dir], r.dir.dot p⟩ }
  | some (name, n) =>
    let at_ := fun (r : Ray) => polar r.dir p
    { group := G, corners := real.map (at_ ·.1), faces := [⟨name, n, corners, 1⟩]
      edges := off.map fun (_, s, t) => match real.filter fun (r, _) => r.dir == s.dir || r.dir == t.dir with
        -- The faces on both sides of the edge from `p` are about the two axes, or one of them is the image of the other.
        | [u, v] => [(at_ u.1, at_ v.1)]
        | l => l.map fun u => (at_ u.1, mirror u (at_ u.1)) }

/-- `x` rounded down to a multiple of 2⁻⁶⁴. -/
def short (x : Surd) : Surd := .ofRat (Iv.down (Iv.ofSurd x).lo 64)

/-- `rootIn f` is within 2⁻¹⁰⁰ of the root of `f` between 0 and 2. Below the root `f` is not above zero, and above it it is. -/
def rootIn (f : Rat → Surd) : Rat :=
  ((List.range (Iv.bits + 1)).foldl (fun (x, step) _ => (if (f (x + step)).sign > 0 then x else x + step, step / 2)) ((0, 1) : Rat × Rat)).1

/-- `turnedAbout a b c p` is the images of `p` by the smallest turns about the edges `a`, `b` and `c` of the wedge, each made of two reflections.
-/
def turnedAbout (a b c : Ray) (p : P3) : P3 × P3 × P3 :=
  let (l, m, n) := (mirrored (b.dir.cross c.dir), mirrored (c.dir.cross a.dir), mirrored (a.dir.cross b.dir))
  (n (m p), n (l p), l (m p))

/-- The corner of the snub cube, or of the snub dodecahedron, whose edges are of the length 1, to about nineteen places. It is where the turns
about the three edges of the wedge take it equally far. For the cube that is along `(t, 1, 1 / t)` with `t³ = t² + t + 1`, and for the
dodecahedron along `(φ² - φ² x, 2 φ x² + φ x - φ³, x)` with `x³ + 2 x² = φ²`. -/
def snubCorner (G : RotationGroup) : P3 :=
  let f := golden; let f2 := f * f
  let p := match G with
    | .dodecahedron =>
      let x := Surd.ofRat (rootIn fun x => .ofRat (x * x * (x + 2)) - f2)
      vec (f2 - f2 * x) (2 * f * x * x + f * x - f * f2) x
    | _ =>
      let t := rootIn fun t => .ofRat (t * t * t - t * t - t - 1)
      vec (.ofRat t) 1 (.ofRat (t * t - t - 1))
  let (a, b, c) := G.wedge false false false
  let e := (turnedAbout a b c p).1 - p
  let length := Surd.ofRat (Iv.sqrtOfSquare (Iv.ofSurd (e.dot e))).lo
  vec (short (p.x / length)) (short (p.y / length)) (short (p.z / length))

/-- The snub solid with the rotations of `G`, of one hand, or its dual. Its corner is on no mirror, and it has only the rotations. -/
def Shape.snub (G : RotationGroup) (dual : Bool) : Shape :=
  let (a, b, c) := G.wedge false false false
  let p := snubCorner G
  let (q, r, s) := turnedAbout a b c p
  -- Beside the faces about the axes there are triangles, each with one edge that a turn about each of the three axes makes.
  let n := (q - p).cross (r - p)
  let n := if (n.dot p).sign < 0 then -n else n
  if !dual then
    { group := G, rounded := true, corners := [p], edges := [[(p, q), (p, r), (p, s)]]
      faces := [a, b].map (fun r => ⟨polygon r.order, r.order, [r.dir], r.dir.dot p⟩) ++ [⟨polygon 3, 3, [n], n.dot p⟩] }
  else
    let m := polar n p
    -- The half turn about the middle of the triangle's third edge, from `q` to `r`.
    let u := q + r
    let over := u.smul (2 * u.dot m / u.dot u) - m
    { group := G, rounded := true, corners := [polar a.dir p, polar b.dir p, m], faces := [⟨"pentagon", 5, [p], 1⟩]
      edges := [[(polar a.dir p, m)], [(polar b.dir p, m), (m, over)]] }

/-- The shape of a kind, of some size. -/
def Kind.shape : Kind → Shape
  | tetrahedron => .uniform .tetrahedron true false false
  | cube => .uniform .cube false true false
  | octahedron => .uniform .cube true false false
  | dodecahedron => .uniform .dodecahedron false true false
  | icosahedron => .uniform .dodecahedron true false false
  | truncatedTetrahedron => .uniform .tetrahedron true false true
  | cuboctahedron => .uniform .cube false false true
  | truncatedCube => .uniform .cube false true true
  | truncatedOctahedron => .uniform .cube true false true
  | rhombicuboctahedron => .uniform .cube true true false
  | truncatedCuboctahedron => .uniform .cube true true true
  | snubCube => .snub .cube false
  | icosidodecahedron => .uniform .dodecahedron false false true
  | truncatedDodecahedron => .uniform .dodecahedron false true true
  | truncatedIcosahedron => .uniform .dodecahedron true false true
  | rhombicosidodecahedron => .uniform .dodecahedron true true false
  | truncatedIcosidodecahedron => .uniform .dodecahedron true true true
  | snubDodecahedron => .snub .dodecahedron false
  | triakisTetrahedron => .uniform .tetrahedron true false true (dual := ("triangle", 3))
  | rhombicDodecahedron => .uniform .cube false false true (dual := ("rhombus", 4))
  | triakisOctahedron => .uniform .cube false true true (dual := ("triangle", 3))
  | tetrakisHexahedron => .uniform .cube true false true (dual := ("triangle", 3))
  | deltoidalIcositetrahedron => .uniform .cube true true false (dual := ("kite", 4))
  | disdyakisDodecahedron => .uniform .cube true true true (dual := ("triangle", 3))
  | pentagonalIcositetrahedron => .snub .cube true
  | rhombicTriacontahedron => .uniform .dodecahedron false false true (dual := ("rhombus", 4))
  | triakisIcosahedron => .uniform .dodecahedron false true true (dual := ("triangle", 3))
  | pentakisDodecahedron => .uniform .dodecahedron true false true (dual := ("triangle", 3))
  | deltoidalHexecontahedron => .uniform .dodecahedron true true false (dual := ("kite", 4))
  | disdyakisTriacontahedron => .uniform .dodecahedron true true true (dual := ("triangle", 3))
  | pentagonalHexecontahedron => .snub .dodecahedron true

/-- All kinds, in their order. -/
def Kind.all : List Kind := [tetrahedron, cube, octahedron, dodecahedron, icosahedron,
  truncatedTetrahedron, cuboctahedron, truncatedCube, truncatedOctahedron, rhombicuboctahedron, truncatedCuboctahedron, snubCube,
  icosidodecahedron, truncatedDodecahedron, truncatedIcosahedron, rhombicosidodecahedron, truncatedIcosidodecahedron, snubDodecahedron,
  triakisTetrahedron, rhombicDodecahedron, triakisOctahedron, tetrakisHexahedron, deltoidalIcositetrahedron, disdyakisDodecahedron,
  pentagonalIcositetrahedron,
  rhombicTriacontahedron, triakisIcosahedron, pentakisDodecahedron, deltoidalHexecontahedron, disdyakisTriacontahedron,
  pentagonalHexecontahedron]

/-- The name of a kind in words: `truncated icosahedron`. -/
def Kind.words (k : Kind) : String :=
  let name := (toString (repr k)).splitOn "." |>.getLastD ""
  name.foldl (fun s c => if c.isUpper then (s.push ' ').push c.toLower else s.push c) ""

instance : ToString Kind := ⟨Kind.words⟩

/-- A kind with its article: `an icosahedron`. -/
def Kind.told (k : Kind) : String := s!"{if "aeiou".contains k.words.front then "an" else "a"} {k}"

/-- The normals of all faces of one sort, in the order of the rotations. -/
def Shape.normals (s : Shape) (f : Faces) : List P3 := f.normals.flatMap fun n => (s.group.toEach n).map (·.2)

/-- `s.factor size` is the number that the shape `s` is multiplied by to have the size `size`. -/
def Shape.factor (s : Shape) (size : Size) : Res Surd := do
  let given := size.length
  if given.sign ≤ 0 then refuse .invalid s!"the size {given}: it has to be above 0" [.number given]
  -- Rounded numbers get a rounded root, which is shorter.
  let root := fun (x : Surd) => if s.rounded then pure (short (.ofRat (Iv.sqrtOfSquare (Iv.ofSurd x)).lo)) else rootOf "a length of it" x
  let ofEdge := fun ((p, q) : P3 × P3) => do let l2 := (p - q).dot (p - q); return given * (← root l2) / l2
  let square := fun ((p, q) : P3 × P3) => (p - q).dot (p - q)
  let lengths := (s.edges.filterMap (·.head?)).mergeSort fun a b => (square a).le (square b)
  match size, lengths with
  | .edge _, [e] | .shortEdge _, e :: _ => ofEdge e
  | .longEdge _, e :: l => ofEdge (l.getLastD e)
  | .shortEdge _, [] | .longEdge _, [] => refuse .invalid "it has no edge"
  | .edge _, _ =>
    refuse .invalid (s!"its edges have {lengths.length} lengths: give the length of the shortest or of the longest ones, " ++
      "or the ball that touches all of them")
  | .circumradius _, _ => match s.corners with
    -- Only the corners of a solid that has faces of several sorts, or of a regular one, are all alike.
    | p :: l =>
      if !(l.all fun q => q.dot q == p.dot p) then
        refuse .invalid ("its corners are not all at one distance from its middle, so no ball goes through them: " ++
          "give the ball that touches its faces or its edges")
      return given * (← root (p.dot p)) / p.dot p
    | [] => refuse .invalid "it has no corner"
  | .inradius _, _ => match s.faces with
    | [f@⟨_, _, n :: _, _⟩] => return given * (← root (n.dot n)) / f.far
    | _ => refuse .invalid ("its faces are not all at one distance from its middle, so no ball touches them all: " ++
        "give the ball through its corners, or the distance between two opposite faces")
  | .midradius _, _ => match s.edges with
    | ((p, q) :: _) :: _ =>
      let c := p.cross q
      let r2 := c.dot c / (p - q).dot (p - q)
      return given * (← root r2) / r2
    | _ => refuse .invalid "it has no edge"
  | .across _ sides, _ =>
    let faces := s.faces.flatMap fun f => (s.normals f).map (·, f.far)
    let asked := s.faces.filter fun f => sides.all (· == f.sides)
    if asked.isEmpty then
      refuse .invalid s!"it has no faces of {sides.getD 0} sides, but {", ".intercalate ((s.faces.map (·.name)).eraseDups.map (· ++ "s"))}"
    let found ← asked.filterMapM fun f => show Res (Option Surd) from do
      let some n := f.normals.head? | return none
      let some (m, far) := faces.find? fun (m, _) => (m.dot n).sign < 0 && m.parallel n | return none
      -- `m` is `n` times this, turned round.
      let long := -(m.dot n) / n.dot n
      return some (given * (← root (n.dot n)) / (f.far + far / long))
    match found with
    | [] => refuse .invalid <| (if asked.length < s.faces.length then "no such face of it" else "no face of it") ++
        " has another one opposite to it: give the length of its edges or a ball"
    | k :: l =>
      if !l.all (· == k) then
        let names := ", ".intercalate (asked.map (·.name)).eraseDups
        refuse .invalid s!"the distances between its opposite faces differ: say which faces are meant, {names}, by the number of their sides"
      return k

end Polyhedron

namespace Solid

/-- `polyhedron kind size` is the Platonic, Archimedean or Catalan solid `kind` about the origin, given by one length (`Polyhedron.Size`). It has
the rotations of `RotationGroup.all` for the group of its kind, so a cut repeated by these (`Pattern.turns`) treats equal faces alike. A size
that the kind does not have, as the ball through the corners of a Catalan solid, is refused.

Its faces are named by their shape and numbered: `triangle.1` to `triangle.20` and `pentagon.1` to `pentagon.12`. The number `n` is that of the
copy that `Pattern.turns` makes of something on the first of these faces, with the normal of that face for its direction, which is
tested and not proved.

The snub cube, the snub dodecahedron and their duals have rounded numbers and are marked so. They are made of one hand; `Solid.mirrored` gives
the other. -/
def polyhedron (kind : Polyhedron.Kind) (size : Polyhedron.Size) (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  Res.asked "polyhedron" kind.told do
    let s := kind.shape
    let k ← s.factor size
    let planes := s.faces.flatMap fun f => (s.normals f).map fun n => (f.name, Surf.plane n (f.far * k))
    let sides := (planes.foldl (fun (l, seen) (t, p) =>
      let i := seen.count t + 1
      ((p, [s!"{name}.{t}.{i}"]) :: l, t :: seen)) (([] : List (Surf × List String)), ([] : List String))).1.reverse
    let corners := s.corners.flatMap fun p => (s.group.toEach p).map (·.2.smul k)
    let note_ : Note := { sides, named := true }
    let note_ := if !s.rounded then note_ else { note_ with
      mark := .rounded
      remarks := [s!"the corners of {kind.told} are rounded, since they need the root of a cubic: " ++
        "edges that should be equal differ by less than a part in 10^17"] }
    return note note_ (prim (planes.map fun (_, p) => (p, false)) (joinBoxes (corners.map Box.point)))

end Solid
end LeanKernel
