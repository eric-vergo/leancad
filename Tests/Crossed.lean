import LeanKernel.Account
import LeanKernel.Ops

/-!
# Tests of a cube that turned tools cut into pieces

A tool is the region above an outline turned about an axis, closed off far outside the cube. Three such tools, about the
three axes, leave a corner of the cube. Where an arc of the outline has its centre off the axis, the pieces are bounded by
tori that cross each other. Where the centre is on the axis, they are bounded by balls that lie off the cube's centre. In
this file we test that the boundary of each piece closes, that a volume in closed form lies in the bounds from the recipe
alone, that a piece with none has bounds within one percent, and that tools that touch or are the same are not measured wrongly.

## Tags

torus, sphere, cone, intersection, volume, bounds, test
-/

open LeanKernel Solid

namespace CrossedTests

/-- The region above the outline from the axis at the height `h` along `legs`, closed off far outside the cube. -/
def above (h : Surd) (legs : List Leg) : Res Solid := revolvePath (0, h) (legs ++ [.to (40, 30), .to (0, 30)])

/-- Flat, then down along an arc whose centre is off the axis, then flat. The arc turns into a torus. -/
def band : Res Solid := above 9 [.to (10, 9), .arc (10, -4) false (15, 8), .to (40, 8)]

/-- Flat, then along the lower part of a circle whose centre is as far from the axis as it is high, then flat. The tori of
two axes share that circle, in the plane of the axes. -/
def dent : Res Solid := above 9 [.to (10, 9), .arc (13, 13) true (16, 9), .to (40, 9)]

/-- A shallow cap of a large ball whose centre is on the axis, far below the cube. -/
def cap : Res Solid := above 9 [.arc (0, -400) false (40, -400 + Surd.sqrtRat (409 * 409 - 40 * 40))]

def cube : Solid := block (vec (-27) (-27) (-27)) (vec 27 27 27)

/-- The tool `t` turned to the three axes, on both sides of the centre. -/
def turned (t : Solid) : Res (Array Solid) :=
  #[(vec 0 1 0, vec 0 0 1, vec 1 0 0), (vec 0 0 1, vec 0 1 0, vec (-1) 0 0), (vec 0 0 1, vec 1 0 0, vec 0 1 0),
    (vec 1 0 0, vec 0 0 1, vec 0 (-1) 0), (vec 1 0 0, vec 0 1 0, vec 0 0 1), (vec 0 1 0, vec 1 0 0, vec 0 0 (-1))].mapM
      fun (i, j, k) => t.placed (vec 0 0 0) i j k

/-- The piece of the cube inside the tools with the numbers `in_` and outside those with the numbers `out`. -/
def piece (t : Res Solid) (in_ out : List Nat) : Res Solid := do
  let l ← turned (← t)
  return cuts (in_.foldl (fun s i => s ∩ l[i]!) cube) (out.map (l[·]!))

def pieces : List (String × List Nat × List Nat) :=
  [("a corner", [0, 2, 4], []), ("an edge", [0, 2], [4, 5]), ("a centre", [0], [2, 3, 4, 5]), ("the core", [], [0, 1, 2, 3, 4, 5])]

/-- Bounds on the volume within one percent. -/
def near (s : Solid) : Option (Rat × Rat) :=
  match s.volumeWithin { cells := 20000, share := 1 / 100 } with
  | .ok a => if a.reached then some (a.lo, a.hi) else none
  | .error _ => none

/-- Whether the boundary of `s` closes and is marked approximate, with `faces` faces. -/
def closes (s : Solid) (faces : Nat) : Bool :=
  match Brep.make s with
  | .ok b => b.closed && b.exactness == .approximate && b.faceSides.length == faces
  | .error _ => false

/-- Whether no edge of the boundary of `s` was traced in floating point. -/
def untraced (s : Solid) : Bool :=
  match Brep.make s with
  | .ok b => b.edges.all fun e => !(e.curve matches .traced _)
  | .error _ => false

/-- Whether each two tori of `s` about different axes share a circle and a curve on the plane that mirrors them: some points
of the curve are on both, and a torus moved a little along its axis is no mirror image. -/
def mirrors (s : Solid) : Bool :=
  let tori := (Brep.tabled s).1.filterMap fun (s, _) => match s with | .torus .. => some s | _ => none
  tori.length == 2 && match tori with
    | [s, t] =>
      let moved : Surf := match t with | .torus c a R r => .torus (c + a) a R r | _ => t
      (s.mirrored moved).isNone && (s.mirrored t).any (fun (m, n, flat) => (n.dot m).isZero && (flat.poly m).isZero &&
        (s.poly m).sign < 0 && (t.poly m).sign < 0) &&
      match Surf.ringed s t with
      | .ok al =>
        let l := [(1, 0), (0, 1), (-1, 0), (0, -1)].flatMap fun (x, y) => [true, false].filterMap (al.at x y ·)
        !l.isEmpty && l.all fun p => (s.poly p).isZero && (t.poly p).isZero
      | .error _ => false
    | _ => false

/-- Whether `s` has a volume in closed form, and it lies in the bounds that the recipe alone gives. -/
def agrees (s : Solid) : Bool :=
  match s.report, near s with
  | .ok r, some (lo, hi) => let v := r.volume.enclose; lo ≤ v.hi && v.lo ≤ hi
  | _, _ => false

/-- Whether `s` is refused a volume or has the volume `v`, and has bounds that hold `v` either way. -/
def neverWrong (s : Solid) (v : Val) : Bool :=
  (match s.report with | .ok r => (r.volume - v).isZero | .error _ => true) &&
    match s.volumeWithin { cells := 20000, share := 1 / 100 } with
    | .ok a => a.lo ≤ v.enclose.hi && v.enclose.lo ≤ a.hi
    | .error _ => false

/-- Whether `ok` holds for what `s` gives. -/
def holds (s : Res Solid) (ok : Solid → Bool) : Bool := match s with | .ok s => ok s | .error _ => false

/-- The tori of the tools, and the balls, are the same surfaces for a piece and its neighbour, so all pieces together make
the cube. -/
def adds (t : Res Solid) : Bool :=
  match pieces.mapM fun (_, i, o) => (piece t i o).toOption.bind near with
  | some [(a, a'), (b, b'), (c, c'), (d, d')] =>
    8 * a + 12 * b + 6 * c + d ≤ 157464 && 157464 ≤ 8 * a' + 12 * b' + 6 * c' + d'
  | _ => false

/-- Whether the crossings of a ball with a cone of another tool are left out: no edge lies on them. -/
def sparing (s : Solid) : Bool :=
  let (_, _, asked, _) := Brep.tabled s
  !asked.isEmpty && asked.all fun (a, b) => match a.1, b.1 with
    | .sphere c _, .cone p w _ | .cone p w _, .sphere c _ => ((c - p).cross w).isZero
    | _, _ => true

/-- Two opposite cones with one tip, in both orders. The polynomial of either is zero on both. -/
def opposite : List (Solid × Solid) :=
  let half := fun (s : Surd) => prim [(.cone (vec 0 0 0) (vec s 0 0) 1, false)] none
  [(half 1, half (-1)), (half (-1), half 1)]

/-- The solids `parts` have volumes that come to that of `whole` together, as far as their enclosures tell. -/
def comeTo (whole : Solid) (parts : List Solid) : Bool :=
  match whole.report, parts.mapM report with
  | .ok w, .ok l =>
    let (v, sum) := (w.volume.enclose, (Val.sum (l.map (·.volume))).enclose)
    sum.lo ≤ v.hi && v.lo ≤ sum.hi
  | _, _ => false

/-- The boundary of `s` closes with this many edges and faces on this many surfaces. -/
def counts (s : Solid) (edges surfs : Nat) : Bool := match Brep.make s with
  | .ok b => b.edges.length == edges && b.sided.length == surfs && b.faces.toOption.isSome
  | .error _ => false

def checks : List (String × (Unit → Bool)) :=
  let o := vec 0 0 0; let z := vec 0 0 1
  let blank := block (vec (-5) (-5) (-5)) (vec 13 5 5)
  let a := ring o z 3 1
  let whole := Val.ofSurd 1800; let one := Val.pi * Val.pi * Val.ofSurd 6
  let test := fun (name : String) (ok : Unit → Bool) => (name, ok)
  (pieces.zip [9, 12, 15, 12]).map (fun ((name, i, o), n) =>
    test s!"{name} between tori has a boundary that closes" fun _ => holds (piece band i o) (closes · n)) ++
  (pieces.zip [9, 10, 11, 12]).map (fun ((name, i, o), n) =>
    test s!"{name} between tori that touch has a boundary that closes, on curves in closed form" fun _ =>
      holds (piece dent i o) fun s => closes s n && untraced s) ++
  pieces.map (fun (name, i, o) =>
    test s!"{name} between balls off the centre has a volume within its bounds" fun _ => holds (piece cap i o) agrees) ++
  [test "the pieces between tori make the cube" fun _ => adds band,
   test "the pieces between tori that touch make the cube" fun _ => adds dent,
   test "a torus and its mirror image share a circle and a curve in a plane" fun _ => holds (piece dent [0, 2] []) mirrors,
   test "the pieces between balls off the centre make the cube" fun _ => adds cap,
   test "a ball is not crossed with what cuts off the cap of another" fun _ => holds (piece cap [0, 2, 4] []) sparing,
   test "a corner cut by one of its tools again is the same" fun _ => holds (piece band [0, 2, 4, 4] []) (closes · 9),
   test "a tool takes away all that it leaves" fun _ => holds (piece band [4] [4]) fun s =>
      match Brep.make s with | .ok b => b.faceSides.isEmpty | .error _ => true,
   test "two rings that touch at a point" fun _ => neverWrong ((blank \ a) \ ring (vec 8 0 0) z 3 1) (whole - one - one),
   test "two rings that touch along a circle, one on the other" fun _ =>
      neverWrong ((blank \ a) \ ring (vec 0 0 2) z 3 1) (whole - one - one),
   test "two rings that touch along a circle, one in the other" fun _ =>
      neverWrong ((blank \ a) \ ring (vec 0 0 (1 / 2)) z 3 (1 / 2)) (whole - one),
   test "the same ring taken twice" fun _ => neverWrong ((blank \ a) \ a) (whole - one),
   test "a ring cut by two opposite cones has the edges of both" fun _ => opposite.all fun (l, r) =>
      let ring := prim [(.torus (vec 0 0 0) (vec 0 0 1) 2 (1 / 2), false)] none
      counts (ring \ l) 4 2 && counts ((ring \ l) \ r) 8 3 && counts (ring ∩ (l ∪ r)) 8 3,
   test "a ball about the tip of two opposite cones, cut flat beside it" fun _ => opposite.all fun (l, r) =>
      let flat := halfSpace (vec 0 1 0) (1 / 2)
      counts ((ball (vec 0 0 0) 5 ∩ (l ∪ r)) ∩ flat) 6 4 && counts (((ball (vec 0 0 0) 5 \ l) \ r) ∩ flat) 6 4,
   test "a ball aside of the tip of two opposite cones has a rim on each" fun _ => opposite.all fun (l, r) =>
      let ball := ball (vec 0 (1 / 2) 0) 3
      counts (ball ∩ l) 1 2 && counts (ball ∩ (l ∪ r)) 2 3 && counts ((ball \ l) \ r) 2 3 &&
        comeTo ball [ball ∩ l, ball ∩ r, (ball \ l) \ r],
   test "a rod across the axis of two opposite cones has two rims on each" fun _ => opposite.all fun (l, r) =>
      let rod := cylinder (vec (1 / 2) 0 (-6)) (vec (1 / 2) 0 6) 1
      counts (rod ∩ (l ∪ r)) 4 3 && counts ((rod \ l) \ r) 6 5 && comeTo rod [rod ∩ l, rod ∩ r, (rod \ l) \ r],
   test "a ring aside of the axis of two opposite cones has the edges of both" fun _ => opposite.all fun (l, r) =>
      let ring := fun (x : Surd) => prim [(.torus (vec x 2 0) (vec 1 0 0) 3 1, false)] none
      counts (ring 0 ∩ l) 2 2 && counts (ring 0 ∩ (l ∪ r)) 4 3 && counts ((ring 0 \ l) \ r) 4 3 &&
        counts (ring (1 / 2) ∩ (l ∪ r)) 2 2 && counts (((ring (1 / 2)) \ l) \ r) 2 2,
   test "parts of two rings that meet in a plane share its curves" fun _ =>
      let half := fun (s : Surd) => ring (vec s 0 0) z 3 1 ∩ halfSpace (vec s 0 0) 0
      counts (half 1 ∪ half (-1)) 2 2 && counts (half (-1) ∪ half 1) 2 2]

/-- Run the tests, print each that fails and a line that counts them, and return how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let found := checks.map fun (name, ok) => (name, Task.spawn ok)
  for (name, ok) in found do
    if !ok.get then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{found.length} checks of a cube that turned tools cut"
  return failed

end CrossedTests
