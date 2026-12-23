import LeanKernel.LoftStated

/-!
# Tests of smooth lofts

In this file we collect the tests of what is said about a smooth loft without drawing it. Volumes are compared with closed
forms, and with numbers integrated outside the kernel.

## Tags

loft, test, volume
-/

open LeanKernel LeanKernel.Loft

namespace LoftTests

/-- Whether the loft's volume holds `x`, and is no wider than a part in 10¹⁰ of it. -/
def holds (t : Res Loft) (x : Iv) : Bool := match t with
  | .ok t => t.volume.lo ≤ x.hi && x.lo ≤ t.volume.hi && (t.volume.hi - t.volume.lo) * 10 ^ 10 ≤ x.hi
  | .error _ => false

/-- Whether the loft's volume is within a millionth of a number worked out elsewhere, which is given in millionths. -/
def about (t : Res Loft) (x : Int) : Bool := match t with
  | .ok t => t.volume.lo * 1000000 ≤ x + 1 && x - 1 ≤ t.volume.hi * 1000000 && (t.volume.hi - t.volume.lo) * 10000 ≤ 1
  | .error _ => false

/-- Whether a loft is refused for a reason that has `word` in it. -/
def refusedFor (t : Res Loft) (word : String) : Bool := match t with
  | .ok _ => false
  | .error e => (e.why.splitOn word).length > 1

def places (t : Res Loft) (l : List (Surd × Surd × Rat × Spot)) : Bool := match t with
  | .ok t => l.all fun (x, y, z, want) => t.place x y z == want
  | .error _ => false

def ell (a b : Surd) (z : Rat) : Outline := .polygon [(0, 0), (a, 0), (a, b), (b, b), (b, a), (0, a)] z

/-- A loft whose skin is straight between outlines. -/
def straight (l : List Outline) (matching : Matching := .leastTwist) : Res Loft := through l (skin := .straight) (matching := matching)

def adapter : Res Loft := straight [.square 40 0, .circle 15 60]

/-- Two half circles of radius `r` about `(-l, 0)` and `(l, 0)` with the two sides between them. -/
def slot (l r : Surd) (z : Rat) : Outline :=
  .path (-l, -r) [.to (l, -r), .arc (l, 0) true (l, r), .to (-l, r), .arc (-l, 0) true (-l, -r)] z

def neck : Res Loft := through [.square 40 0, .circle 15 40, .regular 6 25 80]
def twisted : Res Loft := straight [.square 4 0, (Outline.square 4 5).turned 90] .inOrder

/-- An elbow between two circles, the upper one tilted by 45 degrees. -/
def bend : List Outline := [.circle 15 0, ((Outline.circle 15 60).tilted 45 (axis := 90)).moved 20 0]

def areas (t : Res Loft) : Bool := match t with
  | .ok t => match t.area 0, t.area 60, t.area 70 with
    | .ok a, .ok b, .ok c => (a - Iv.ofRat 1600).hasZero && (b - Iv.ofRat 225 * Iv.pi).hasZero && c.hi == 0
    | _, _, _ => false
  | .error _ => false

/-- Whether a loft's volume is said with the word `word`, and what is said against the theorem has `why` in it. -/
def says (s : Res Stated) (word : String) (why : String := "") : Bool := match s with
  | .ok s => s.told.startsWith "volume" && s.told.endsWith s!"({word})" && match s.standing.why? with
    | some w => why != "" && decide ((w.splitOn why).length > 1)
    | none => why == ""
  | .error _ => false

/-- Whether two lofts have the same weights and the same bounds. -/
def alike (s t : Res Loft) : Bool := match s, t with
  | .ok s, .ok t => s.weights == t.weights && s.volume.lo == t.volume.lo && s.volume.hi == t.volume.hi
  | _, _ => false

def sure : String := "guaranteed"
def near : String := "guaranteed for the corners as rounded"
def joined : String := "guaranteed for the places joined as computed"
def both : String := "guaranteed for the corners as rounded and the places joined as computed"

/-- Whether the adapter's volume is written as it is known. -/
def inWords (t : Res Loft) : Bool := match t with
  | .ok t => t.told.startsWith "volume 67744.758528" && t.told.endsWith s!" ({Tight.standing})"
  | .error _ => false

def checks : List (String × (Unit → Bool)) := [
  -- What may be said of the volume.
  ("a straight skin through straight sides is guaranteed", fun _ =>
    says (stated [.square 40 0, .regular 6 25 30, .square 20 80] (skin := .straight)) joined &&
    says (stated [.square 40 0, .point 0 0 60] (skin := .straight)) sure && says (stated [ell 4 1 0, ell 3 1 5] (skin := .straight)) sure),
  ("and so is the default through two outlines", fun _ => says (stated [.square 40 0, .square 20 30]) sure &&
    says (stated [.square 40 0, (Outline.square 40 30).turned 45] (matching := .inOrder)) sure &&
    alike (through [.square 40 0, .regular 6 25 30]) (straight [.square 40 0, .regular 6 25 30])),
  ("so are arcs between parallel planes", fun _ => says (stated [.square 40 0, .circle 15 60]) joined &&
    says (stated [.circle 15 0, .square 40 60]) joined && says (stated [.circle 20 0, .circle 10 30]) sure &&
    says (stated [.rounded 40 30 5 0, .circle 15 60]) joined && says (stated [.rounded 40 20 10 0, .circle 15 60]) joined &&
    says (stated [.rounded 40 30 5 0, .rounded 30 20 5 40, .circle 8 60] (skin := .straight)) joined &&
    says (stated [.circle 20 0, .point 0 0 30]) sure && says (stated [.circle 20 0, (Outline.square 20 30).withMark .rounded]) both),
  ("so is a smooth skin through more outlines", fun _ => says (stated [.square 40 0, .square 30 30, .square 40 60]) sure &&
    says (stated [.circle 20 0, .circle 30 25, .circle 12 60]) sure && says (stated [.square 40 0, .circle 15 30, .square 30 70]) joined &&
    says (stated [.circle 20 0, .rounded 50 30 5 25, .circle 12 60, .point 0 0 80]) joined &&
    says (stated [.circle 20 0, .circle 30 25, .regular 7 12 60]) both),
  ("so is one that is upright at an end", fun _ => says (stated [.square 40 0, .square 30 30] (below := .square)) sure &&
    says (stated [.square 40 0, .circle 15 30, .square 30 70] (below := .square 5) (above := .leaning 0 10)) joined &&
    says (stated [.circle 20 0, .circle 30 25, .point 0 0 60] (below := .square 3)) sure &&
    says (stated [.circle 20 0, .regular 7 12 60] (above := .square)) both),
  ("weights with a jump are no smooth skin", fun _ =>
    let z : Array Rat := #[0, 1, 3]
    let made := fun (low high : Option Rat) (skin : Skin) =>
      weigh z 3 skin (low.map fun h => ⟨h, none, 1⟩) (high.map fun h => ⟨h, none, -1⟩)
    let good := fun (low high : Option Rat) => isSpline z low high (made low high .smooth).1 (made low high .smooth).2
    let free := made none none .smooth
    let held := made (some (1 / 2)) (some 1) .smooth
    good none none && good (some 0) none && good none (some 0) && good (some (1 / 2)) (some 1) && good (some (1 / 2)) none &&
      !isSpline z none none free.1 (made none none .straight).2 && !isSpline #[0, 1, 4] none none free.1 free.2 &&
      !isSpline z (some 0) none free.1 free.2 && !isSpline z none none held.1 held.2 &&
      !isSpline z (some (1 / 3)) (some 1) held.1 held.2 &&
      !isSpline z (some (1 / 2)) (some 1) held.1 (held.2.set! 1 (held.2[1]!.set! 0 #[1, 0, -1, 0]))),
  ("rounded corners are said", fun _ => says (stated [.regular 7 25 0, .square 20 30]) both &&
    says (stated [.square 40 0, ((Outline.square 40 30).turned 10).moved 1 0]) near &&
    says (stated [.square 40 0, (Outline.square 20 30).withMark .rounded]) near),
  ("places from a direction are said", fun _ =>
    let two := [Outline.square 40 0, (Outline.square 40 30).turned 45]
    let quarters := Matching.byHand [[0, 1, 2, 3], [1 / 2, 3 / 4, 0, 1 / 4]]
    says (stated two (matching := .byDirection)) joined && says (stated two) sure && says (stated two (matching := .starting [0, 1])) sure &&
      says (stated [.square 40 0, .circle 15 60]) joined && says (stated [.square 40 0, .circle 15 60] (matching := quarters)) sure &&
      says (stated [.circle 20 0, .circle 10 30] (matching := .byDirection)) sure &&
      says (stated [.square 40 0, .point 0 0 60] (matching := .byDirection)) sure &&
      says (stated [.regular 7 25 0, .square 20 30]) both),
  ("others are not proved, for a reason", fun _ => says (stated [.square 40 0, .square 30 30] (below := .leaning 10)) Tight.standing "leans at an end" &&
    says (stated [.square 40 0, (Outline.square 30 60).tilted 20]) Tight.standing "tilted" &&
    says (stated [.square 40 0, (Outline.square 30 60).withMark .approximate]) Tight.standing "floating point"),
  ("a refusal stays one", fun _ => refusedFor ((stated [.square 40 0]).map (·.loft)) "fewer than two"),
  -- Against closed forms.
  ("a frustum of a pyramid", fun _ => holds (straight [.square 4 0, .square 2 6]) (.ofRat 56)),
  ("a cone's frustum", fun _ => holds (straight [.circle 2 0, .circle 1 3]) (Iv.ofRat 7 * Iv.pi)),
  ("a square turned a quarter on its way up", fun _ => holds twisted (.ofRat (160 / 3))),
  ("outlines that stay as they are", fun _ => holds (through [.rounded 6 4 1 0, .rounded 6 4 1 1, .rounded 6 4 1 5]) (.ofRat 100 + Iv.ofRat 5 * Iv.pi)),
  ("circles through three radii", fun _ => holds (through [.circle 2 0, .circle 1 1, .circle 2 2]) (Iv.ofRat (139 / 35) * Iv.pi)),
  ("a square whose skin leaves both ends square to them", fun _ => holds (through [.square 2 0, .square 4 1] (below := .square) (above := .square)) (.ofRat (332 / 35))),
  ("small and large ones", fun _ => holds (straight [.square (ratio 1 1000000) 0, .square (ratio 1 1000000) 1]) (.ofRat (mkRat 1 (10 ^ 12))) &&
    holds (straight [.square 4000000 0, .square 2000000 6]) (.ofRat (56 * 10 ^ 12))),
  -- Against numbers integrated outside the kernel.
  ("an adapter from square to round", fun _ => about adapter 67744758529),
  ("from a rounded rectangle and from a slot to round", fun _ =>
    about (straight [.rounded 60 40 8 0, .circle 15 50]) 72247172807 &&
    about (straight [slot 20 10 0, .circle 15 50]) 44773908349),
  ("a neck through a square, a circle and a hexagon", fun _ => about neck 81680768520),
  ("the same with its ends square to the outlines", fun _ => about (through [.square 40 0, .circle 15 40, .regular 6 25 80] (below := .square) (above := .square)) 90865141611),
  ("a duct whose upper end is moved", fun _ =>
    about (through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] (below := .square) (above := .square)) 98709524460),
  ("a vase through four circles", fun _ => about (through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]) 121464513979),
  -- Ends that are one point.
  ("a pyramid", fun _ => holds (through [.square 4 0, .point 0 0 3]) (.ofRat 16) && holds (straight [.point 1 1 0, .square 4 3]) (.ofRat 16)),
  ("a cone that leans", fun _ => holds (through [.circle 2 0, .point 5 1 3]) (Iv.ofRat 4 * Iv.pi)),
  ("a star that ends in a point", fun _ =>
    holds (through [.polygon [(4, 0), (1, 1), (0, 4), (-1, 1), (-4, 0), (-1, -1), (0, -4), (1, -1)] 0, .point 0 0 3]) (.ofRat 16)),
  ("a spindle through a circle and a square", fun _ => about (through [.point 0 0 0, .circle 20 30, .square 20 60, .point 0 0 90]) 49106342685),
  ("a bud", fun _ => about (through [.circle 10 0, .circle 25 25, .point 0 0 70] (below := .square)) 80299131571),
  ("points in and about a pyramid", fun _ => places (through [.square 40 0, .point 0 0 60]) [(0, 0, 30, .inside), (0, 0, 59, .inside), (1, 0, 59, .outside),
    (0, 0, 60, .near), (0, 0, 61, .outside), (0, 10, 30, .near), (0, 9, 30, .inside)]),
  ("a point between the ends", fun _ => refusedFor (through [.square 4 0, .point 0 0 3, .square 4 6]) "a point between its ends"),
  ("a point to a point", fun _ => refusedFor (through [.point 0 0 0, .point 0 0 3]) "from a point to a point"),
  ("a point with a direction", fun _ => refusedFor (through [.square 4 0, .point 0 0 3] (above := .square)) "at an end that is a point"),
  ("a skin that meets itself beside its point", fun _ => refusedFor (through [.circle 1 0, .circle 1 1, .circle 40 2, .point 0 0 40]) "meets itself"),
  -- Tilted outlines.
  ("prisms cut off obliquely", fun _ => holds (through [.square 40 0, (Outline.rect 80 40 60).tilted 60 (axis := 90)]) (.ofRat 96000) &&
    holds (through [.square 40 0, (Outline.rect 40 (40 / (degrees 30).1) 60).tilted 30]) (.ofRat 96000) &&
    holds (straight [(Outline.rect 80 40 0).tilted (-60) (axis := 90), .square 40 60]) (.ofRat 96000)),
  ("a prism cut off beside the line about which it is tilted", fun _ =>
    holds (through [(Outline.square 4 0).moved 2 0, ((Outline.rect 8 4 12).moved 4 0).tilted 60 (axis := 90)]) (.ofRat 192 - Iv.ofRat 32 * Iv.sqrtOfSquare (.ofRat 3))),
  ("an elbow", fun _ => about (through bend) 42578950410),
  ("an elbow that leaves both ends square to them", fun _ => about (through bend (below := .square) (above := .square)) 44329821850),
  ("three circles, the outer ones tilted", fun _ =>
    about (through [(Outline.circle 18 0).tilted 20, .circle 15 40, (Outline.circle 12 80).tilted (-30) (axis := 45)]) 55459183992),
  ("points in and about an elbow", fun _ => places (through bend (below := .square) (above := .square))
    [(0, 0, 1, .inside), (20, 0, 59, .inside), (20, 0, 60, .near), (20, 0, 61, .outside), (30, 0, 49, .inside), (30, 0, 51, .outside), (10, 0, 69, .inside),
      (10, 0, 71, .outside), (100, 0, 30, .outside), (0, 0, 0, .near)]),
  ("an outline tilted by a right angle", fun _ => refusedFor (through [.circle 15 0, (Outline.circle 10 20).tilted 90]) "less than 90"),
  ("planes that meet beside the loft", fun _ => refusedFor (through [.circle 15 0, (Outline.circle 40 20).tilted 60]) "whose planes meet beside it"),
  ("a point that is tilted", fun _ => refusedFor (through [.circle 15 0, (Outline.point 0 0 20).tilted 10]) "a point that is tilted"),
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
  ("a skin that closes to a point between two outlines", fun _ =>
    refusedFor (through [.circle 10 0, .circle 1 10, .circle 10 11]) "meets itself"),
  ("an outline that crosses itself", fun _ => refusedFor (straight [.polygon [(0, 0), (4, 0), (0, 3), (5, 5)] 0, .square 4 5] .inOrder) "meets itself"),
  ("an outline that goes round twice", fun _ =>
    let round := fun (n : Nat) (w : Bool) (z : Rat) => Outline.path (15, 0)
      ((List.replicate n [Solid.Leg.arc (0, 0) w (-15, 0), Solid.Leg.arc (0, 0) w (15, 0)]).flatten) z
    let square := fun (n : Nat) (z : Rat) => Outline.polygon (List.replicate n [((0 : Surd), (0 : Surd)), (4, 0), (4, 4), (0, 4)]).flatten z
    says (stated [round 1 true 0, .circle 15 60]) sure && says (stated [round 1 false 0, .square 40 60]) joined &&
      refusedFor (through [round 2 true 0, .circle 15 60]) "more than once" && refusedFor (through [round 2 false 0, .square 40 60]) "more than once" &&
      refusedFor (straight [round 3 true 0, .point 0 0 60]) "more than once" && refusedFor (straight [square 2 0, square 2 5]) "meets itself"),
  ("a hole's width of nothing", fun _ => refusedFor (straight [.polygon [(0, 0), (4, 0), (4, 4), (2, 0), (0, 4)] 0, .polygon [(0, 0), (4, 0), (4, 4), (2, 1), (0, 4)] 5]) "meets itself"),
  ("one outline", fun _ => refusedFor (through [.square 4 0]) "fewer than two"),
  ("outlines at one height", fun _ => refusedFor (through [.square 4 0, .circle 2 0]) "lowest up"),
  ("different numbers of legs, in order", fun _ => refusedFor (through [.square 4 0, .regular 3 2 5] (matching := .inOrder)) "numbers of legs"),
  ("an outline with no area", fun _ => refusedFor (through [.polygon [(0, 0), (4, 0)] 0, .square 4 5]) "no area"),
  ("a circle of no radius", fun _ => refusedFor (through [.square 4 0, .circle 0 5]) "no radius"),
  ("an L not seen from its centre", fun _ => refusedFor (through [ell 30 10 0, .circle 10 20]) "centre"),
  -- What is written.
  ("a volume in words", fun _ => inWords adapter)]

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, ok) in checks do
    if !ok () then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{checks.length} checks of smooth lofts"
  return failed

end LoftTests
