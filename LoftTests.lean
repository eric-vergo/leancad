import LeanKernel

/-!
# Tests of smooth lofts

`lake exe lofttests` runs them, and returns 1 if one fails. Volumes are compared with closed forms, with numbers
integrated outside the kernel, and with the volume of the triangles of `Loft.mesh`.

## Tags

loft, test, volume
-/

open LeanKernel LeanKernel.Loft
open scoped FloatConst

/-- Whether the loft's volume holds `x`, and is no wider than `wide`. -/
def holds (t : Res Loft) (x : Iv) (wide : Rat := mkRat 1 (10 ^ 20)) : Bool := match t with
  | .ok t => t.volume.lo ≤ x.hi && x.lo ≤ t.volume.hi && t.volume.hi - t.volume.lo ≤ wide
  | .error _ => false

/-- Whether the loft's volume is within a millionth of a number worked out elsewhere, which is given in millionths. -/
def about (t : Res Loft) (x : Int) : Bool := match t with
  | .ok t => t.volume.lo * 1000000 ≤ x + 1 && x - 1 ≤ t.volume.hi * 1000000 && t.volume.hi - t.volume.lo ≤ mkRat 1 (10 ^ 20)
  | .error _ => false

/-- Whether a loft is refused for a reason that has `word` in it. -/
def refusedFor (t : Res Loft) (word : String) : Bool := match t with
  | .ok _ => false
  | .error e => (e.why.splitOn word).length > 1

/-- The volume of the triangles of a mesh, and whether each side of one is a side of just one other, the other way
round. -/
def meshed (t : Loft) (n : Nat) : Float × Bool := Id.run do
  let m := t.mesh n
  let mut v := 0.0
  let mut sides : Std.HashMap (Nat × Nat) Int := {}
  -- Points in one place are one point.
  let mut first : Std.HashMap (Int × Int × Int) Nat := {}
  let mut name : Array Nat := #[]
  let whole := fun (x : Float) => (x * 1048576).round.toInt64.toInt
  for i in [0:m.points.size] do
    let p := m.points[i]!
    let k := (whole p.x, whole p.y, whole p.z)
    let j := first.getD k i
    first := first.insert k j
    name := name.push j
  for (a, b, c) in m.triangles do
    v := v + m.points[a]!.dot (m.points[b]!.cross m.points[c]!) / 6
    for (a, b) in [(a, b), (b, c), (c, a)] do
      let (a, b) := (name[a]!, name[b]!)
      if a < b then sides := sides.insert (a, b) (sides.getD (a, b) 0 + 1) else sides := sides.insert (b, a) (sides.getD (b, a) 0 - 1)
  return (v, sides.fold (fun ok _ n => ok && n == 0) true)

def agrees (t : Res Loft) : Bool := match t with
  | .ok t =>
    let v := Rat.float ((t.volume.lo + t.volume.hi) / 2)
    let (x, shut) := meshed t 48
    shut && (x - v).abs < 0.002 * v
  | .error _ => false

def places (t : Res Loft) (l : List (Surd × Surd × Rat × Spot)) : Bool := match t with
  | .ok t => l.all fun (x, y, z, want) => t.place x y z == want
  | .error _ => false

def ell (a b : Surd) (z : Rat) : Outline := .polygon [(0, 0), (a, 0), (a, b), (b, b), (b, a), (0, a)] z

def adapter : Res Loft := straight [.square 40 0, .circle 15 60]
def neck : Res Loft := through [.square 40 0, .circle 15 40, .regular 6 25 80]
def twisted : Res Loft := straight [.square 4 0, (Outline.square 4 5).turned 90] .inOrder

def areas (t : Res Loft) : Bool := match t with
  | .ok t => (t.area 0 - Iv.ofRat 1600).hasZero && (t.area 60 - Iv.ofRat 225 * Iv.pi).hasZero && (t.area 70).hi == 0
  | .error _ => false

/-- Whether the loft is written as a STEP file. -/
def written (t : Res Loft) : Bool := match t with
  | .ok t => (match t.step "loft" with | .ok s => s.length > 1000 | .error _ => false)
  | .error _ => false

def checks : List (String × (Unit → Bool)) := [
  -- Against closed forms.
  ("a frustum of a pyramid", fun _ => holds (straight [.square 4 0, .square 2 6]) (.ofRat 56)),
  ("a cone's frustum", fun _ => holds (straight [.circle 2 0, .circle 1 3]) (Iv.ofRat 7 * Iv.pi)),
  ("a square turned a quarter on its way up", fun _ => holds twisted (.ofRat (160 / 3))),
  ("outlines that stay as they are", fun _ => holds (through [.rounded 6 4 1 0, .rounded 6 4 1 1, .rounded 6 4 1 5]) (.ofRat 100 + Iv.ofRat 5 * Iv.pi)),
  ("circles through three radii", fun _ => holds (through [.circle 2 0, .circle 1 1, .circle 2 2]) (Iv.ofRat (139 / 35) * Iv.pi)),
  ("a square whose skin leaves both ends square to them", fun _ => holds (through [.square 2 0, .square 4 1] .square .square) (.ofRat (332 / 35))),
  ("small and large ones", fun _ => holds (straight [.square (ratio 1 1000000) 0, .square (ratio 1 1000000) 1]) (.ofRat (mkRat 1 (10 ^ 12))) &&
    holds (straight [.square 4000000 0, .square 2000000 6]) (.ofRat (56 * 10 ^ 12)) 1),
  -- Against numbers integrated outside the kernel.
  ("an adapter from square to round", fun _ => about adapter 67744758529),
  ("a neck through a square, a circle and a hexagon", fun _ => about neck 81680768520),
  ("the same with its ends square to the outlines", fun _ => about (through [.square 40 0, .circle 15 40, .regular 6 25 80] .square .square) 90865141611),
  ("a duct whose upper end is moved", fun _ =>
    about (through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] .square .square) 98709524460),
  ("a vase through four circles", fun _ => about (through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]) 121464513979),
  -- Against the triangles.
  ("the triangles of an adapter", fun _ => agrees adapter),
  ("the triangles of a neck", fun _ => agrees neck),
  ("the triangles of an outline that turns in", fun _ => agrees (through [ell 30 10 0, ell 20 10 20])),
  ("the triangles of a duct", fun _ => agrees (through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] .square .square)),
  -- What is inside.
  ("points in and about an adapter", fun _ => places adapter [(0, 0, 30, .inside), (17, 0, 30, .inside), (18, 0, 30, .outside), (0, 0, 61, .outside),
    (0, 0, -1, .outside), (ratio 35 2, 0, 30, .near), (0, 0, 0, .near), (15, 15, 20, .inside), (15, 15, 40, .outside), (-15, -15, 20, .inside)]),
  ("points in and about an L", fun _ => places (straight [ell 30 10 0, ell 30 10 10]) [(5, 5, 5, .inside), (5, 25, 5, .inside), (25, 5, 5, .inside), (15, 15, 5, .outside),
    (10, 10, 5, .near), (5, 30, 5, .near)]),
  ("the area at a height", fun _ => areas adapter),
  -- How points are matched.
  ("an outline that starts elsewhere, or runs the other way", fun _ =>
    holds (straight [.square 4 0, .polygon [(1, 1), (-1, 1), (-1, -1), (1, -1)] 6]) (.ofRat 56) && holds (straight [.square 4 0, .polygon [(1, 1), (1, -1), (-1, -1), (-1, 1)] 6]) (.ofRat 56)),
  ("a square and its half turn, with the least twist", fun _ => holds (through [.square 4 0, (Outline.square 4 5).turned 180]) (.ofRat 80)),
  ("a square cut in halves by direction", fun _ => holds (straight [.square 4 0, .polygon [(-2, -2), (0, -2), (2, -2), (2, 2), (-2, 2)] 3]) (.ofRat 48)),
  -- What is refused.
  ("a square turned half round", fun _ => refusedFor (straight [.square 4 0, (Outline.square 4 5).turned 180] .inOrder) "meets itself"),
  ("a skin that turns back past itself", fun _ => refusedFor (through [.circle 10 0, .circle 1 10, .circle 10 11]) "meets itself"),
  ("an outline that crosses itself", fun _ => refusedFor (straight [.polygon [(0, 0), (4, 0), (0, 3), (5, 5)] 0, .square 4 5] .inOrder) "meets itself"),
  ("a hole's width of nothing", fun _ => refusedFor (straight [.polygon [(0, 0), (4, 0), (4, 4), (2, 0), (0, 4)] 0, .polygon [(0, 0), (4, 0), (4, 4), (2, 1), (0, 4)] 5]) "meets itself"),
  ("one outline", fun _ => refusedFor (through [.square 4 0]) "fewer than two"),
  ("outlines at one height", fun _ => refusedFor (through [.square 4 0, .circle 2 0]) "lowest up"),
  ("different numbers of legs, in order", fun _ => refusedFor (through [.square 4 0, .regular 3 2 5] .free .free .inOrder) "numbers of legs"),
  ("an outline with no area", fun _ => refusedFor (through [.polygon [(0, 0), (4, 0)] 0, .square 4 5]) "no area"),
  ("a circle of no radius", fun _ => refusedFor (through [.square 4 0, .circle 0 5]) "no radius"),
  ("an L not seen from its centre", fun _ => refusedFor (through [ell 30 10 0, .circle 10 20]) "centre"),
  -- What is written.
  ("no point outside what is written", fun _ => plusMinus ⟨1, mkRat 10000014 10000000⟩ 6 == "1.000001 ± 0.000001" && plusMinus ⟨1, 3⟩ 6 == "2.0 ± 1.0" &&
    plusMinus ⟨mkRat 125661 10000, mkRat 125667 10000⟩ 6 == "12.5664 ± 0.0003"),
  ("a STEP file", fun _ => written adapter),
  ("a STEP file of a neck", fun _ => written neck),
  ("a STEP file of a vase", fun _ => written (through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]))]

def main : IO UInt32 := do
  let mut failed := 0
  for (name, ok) in checks do
    let from_ ← IO.monoMsNow
    let ok := ok ()
    if !ok then failed := failed + 1
    IO.println s!"{if ok then "ok    " else "FAILED"} {name} ({(← IO.monoMsNow) - from_} ms)"
  IO.println s!"{failed} failed"
  return if failed = 0 then 0 else 1
