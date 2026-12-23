import LeanKernel.LoftOutline
import LeanKernel.TightWords
import Std.Data.HashMap

/-!
# Smooth lofts

In this file we define the solid with a smooth skin through two or more outlines in parallel planes, and its simple
case with a straight-line skin between two. At each height the cross-section is a sum of the outlines, piece by piece,
with weights that depend on the height alone: weights of the cubic spline through the outlines' heights, so that the
skin has no crease at an outline. With two outlines and free ends the weights are linear, and the skin is ruled. Where
the skin leans at an end by a given angle, the ways in which the points of that outline move are one more term of the sum.

## What is computed, and how sure it is

`Loft.through` makes a loft only where it has shown that the skin does not meet itself: that at every height the
cross-section is one closed curve that does not touch or cross itself. The curve is cut into stretches, and the
heights into layers. Two stretches that are not neighbours lie on two sides of a line, in every cross-section of the
layer. Two neighbours, together, run forward along one direction, so they meet only where they join. Both are shown
with enclosures, and a loft for which this is not reached is refused.

The solid's volume is then the integral of the cross-section's area over the height. The area is a quadratic form in
the weights, whose numbers are integrals along the outlines, computed with enclosures; the products of the weights are
polynomials with rational coefficients, integrated exactly. So `Loft.volume` is an interval that holds the volume.
That these steps are right is not proved as a theorem.

## Main definitions

* `LeanKernel.Loft`: a loft.
* `LeanKernel.Loft.through`: the loft through outlines.
* `LeanKernel.Loft.Skin`, `LeanKernel.Loft.Matching`, `LeanKernel.Loft.End`: its kinds.
* `LeanKernel.Loft.volume`: bounds on the volume, and `LeanKernel.Loft.told` the same in words.
* `LeanKernel.Loft.area`: bounds on the area of the cross-section at a height.
* `LeanKernel.Loft.place`: whether a point is inside.

## Tags

loft, spline, ruled surface, volume, enclosure, self-intersection
-/

namespace LeanKernel

/-- Whether a loft's skin is smooth. -/
inductive Loft.Skin where
  /-- With no crease at the outlines between the first and the last. -/
  | smooth
  /-- Straight from each outline to the next. -/
  | straight
deriving BEq, Repr, Inhabited

/-- How the smooth skin of a loft leaves its lowest outline, or its highest. -/
inductive Loft.End where
  /-- As the spline runs with no bend there. Between two outlines the skin is then straight. -/
  | free
  /-- At a right angle to the plane of the outline. It keeps to that for the height `hold`, and then begins to bend. -/
  | square (hold : Rat := 0)
  /-- At `degrees` from the right angle, less than 90 either way. With a positive angle the solid widens from the outline on,
  with a negative one it narrows. Each side of the outline leans by this angle. The skin keeps to that for the height
  `hold`, and then begins to bend. -/
  | leaning (degrees : Rat) (hold : Rat := 0)
deriving BEq, Repr, Inhabited

/-- A polynomial of degree three, from its constant term up. -/
abbrev Loft.Cubic := Array Rat

/-- A solid with a skin through outlines in parallel planes. It is made by `Loft.through`, which shows that its skin does
not meet itself. -/
structure Loft where
  private mk ::
  /-- The coordinates are held divided by two to this power. -/
  scale : Int
  /-- The heights of the outlines, and those up to which the skin holds an angle, from the lowest up. -/
  heights : Array Rat
  /-- The pieces of each outline. Those with the same number belong together. After the outlines come, for an end at which
  the skin leans, the ways in which the points of the outline there move with the height. -/
  spans : Array (Array Span)
  /-- For each layer between a height and the next, the weight of each of `spans`, in the share of the layer's height. -/
  weights : Array (Array Loft.Cubic)
  /-- For each two of `spans`, twice what they add together to the area of a cross-section, each with the weight one. -/
  forms : Array (Array Fix)
  /-- Whether the lowest outline is one point, and whether the highest is. -/
  tips : Bool × Bool
  /-- The number of the highest outline among `spans`. -/
  last : Nat

namespace Loft

local notation "B" => Outline.bits

/-! ### Weights -/

/-- `bends z y bottom top` is the second derivative at each of the heights `z` of the cubic spline through the values
`y` there. At each end the derivative is as given, or else the second derivative is zero. The equations have one unknown
more on each side of the diagonal, which outweighs both, so that no divisor is zero. -/
def bends (z y : Array Rat) (bottom top : Option Rat) : Array Rat := Id.run do
  let n := z.size
  let rise := fun (i : Nat) => (y[i + 1]! - y[i]!) / (z[i + 1]! - z[i]!)
  let row := fun (i : Nat) =>
    if i == 0 then match bottom with
      | none => ((0 : Rat), (1 : Rat), (0 : Rat), (0 : Rat))
      | some s => let h := z[1]! - z[0]!; (0, h / 3, h / 6, rise 0 - s)
    else if i + 1 == n then match top with
      | none => (0, 1, 0, 0)
      | some s => let h := z[i]! - z[i - 1]!; (h / 6, h / 3, 0, s - rise (i - 1))
    else
      let h := z[i]! - z[i - 1]!; let k := z[i + 1]! - z[i]!
      (h / 6, (h + k) / 3, k / 6, rise i - rise (i - 1))
  let mut up : Array (Rat × Rat) := #[]
  for i in [0:n] do
    let (a, b, c, d) := row i
    let (c', d') := up.back?.getD (0, 0)
    let m := b - a * c'
    up := up.push (c / m, (d - a * d') / m)
  let mut out : Array Rat := Array.replicate n 0
  let mut last : Rat := 0
  for j in [0:n] do
    let i := n - 1 - j
    last := up[i]!.2 - up[i]!.1 * last
    out := out.set! i last
  return out

/-- The cubics of the spline of `bends`, for each layer in the share of its height. -/
def spline (z y : Array Rat) (bottom top : Option Rat) : Array Cubic :=
  let m := bends z y bottom top
  (Array.range (z.size - 1)).map fun k =>
    let h := z[k + 1]! - z[k]!
    let (u, v) := (h * h * m[k]! / 6, h * h * m[k + 1]! / 6)
    -- With `t` the share of the height: `y₀ (1 - t) + y₁ t + u ((1 - t)³ - (1 - t)) + v (t³ - t)`.
    #[y[k]!, y[k + 1]! - y[k]! - 2 * u - v, 3 * u, v - u]

/-- An end of a smooth skin at which its direction is given: for what height it is held, the place in `Loft.spans` of the
ways in which the points move there, if they do, and how those are to be taken for the change with the height. -/
structure Held where
  hold : Rat
  way : Option Nat
  sign : Rat
deriving Inhabited

/-- The heights of the layers of a skin through the first `z.size` of `n` parts of `Loft.spans`, and the weight of each part
there. A smooth one is a spline, with a layer beside it where an end is held. The weight of an outline is one at its own
height, and zero at those of the others. -/
def weigh (z : Array Rat) (n : Nat) (skin : Skin) (below above : Option Held) : Array Rat × Array (Array Cubic) :=
  let line := fun (a b : Rat) => (#[a, b - a, 0, 0] : Cubic)
  let slope := fun (e : Held) (i : Nat) => if e.way == some i then e.sign else 0
  let last := z.size - 1
  let one := fun (i k : Nat) => if i == k then (1 : Rat) else 0
  let columns := (Array.range n).map fun i =>
    let y := (Array.range z.size).map (one i)
    if skin == .straight then (Array.range last).map fun k => line y[k]! y[k + 1]! else
    -- The heights and values where the spline itself starts and ends.
    let lift := fun (e : Option Held) (y up : Rat) => match e with | some e => y + up * e.hold * slope e i | none => y
    let (a, b) := (lift below y[0]! 1, lift above y[last]! (-1))
    let z' := (z.modify 0 (· + (below.map (·.hold)).getD 0)).modify last (· - (above.map (·.hold)).getD 0)
    let s := spline z' ((y.set! 0 a).set! last b) (below.map (slope · i)) (above.map (slope · i))
    let s := if below.any (·.hold > 0) then #[line y[0]! a] ++ s else s
    if above.any (·.hold > 0) then s.push (line b y[last]!) else s
  let held := fun (e : Option Held) (f : Rat → Rat) => match e with | some e => if e.hold > 0 then #[f e.hold] else #[] | none => #[]
  let heights := if skin == .straight then z else
    #[z[0]!] ++ held below (z[0]! + ·) ++ z.extract 1 last ++ held above (z[last]! - ·) ++ #[z[last]!]
  (heights, (Array.range (heights.size - 1)).map fun k => columns.map (·[k]!))

/-- `c` in the variable `s` from -1 to 1 where its own is `m + h s`. -/
def Cubic.about (c : Cubic) (m h : Rat) : Cubic :=
  let (a, b, d, e) := (c[0]!, c[1]!, c[2]!, c[3]!)
  #[a + m * (b + m * (d + m * e)), h * (b + m * (2 * d + 3 * m * e)), h * h * (d + 3 * m * e), h * h * h * e]

/-! ### The skin over a stretch of the outline and a layer of heights -/

/-- The degree, in the place along the outline and in the height together, to which the skin is followed there. The
weights are of degree three in the height, so it is no less. -/
def order : Nat := 4

/-- A stretch of the outline: the piece `span`, from the share `n / 2ᵈ` of its length to `(n + 1) / 2ᵈ`. -/
structure Stretch where
  span : Nat
  d : Nat
  n : Nat
deriving BEq, Hashable, Repr, Inhabited

/-- A layer of heights: in the layer `k` between two outlines, the shares of its height from `n / 2ᵈ` to `(n + 1) /
2ᵈ`. -/
structure Layer where
  k : Nat
  d : Nat
  n : Nat
deriving BEq, Hashable, Repr, Inhabited

def Stretch.halves (s : Stretch) : Stretch × Stretch := (⟨s.span, s.d + 1, 2 * s.n⟩, ⟨s.span, s.d + 1, 2 * s.n + 1⟩)
def Layer.halves (s : Layer) : Layer × Layer := (⟨s.k, s.d + 1, 2 * s.n⟩, ⟨s.k, s.d + 1, 2 * s.n + 1⟩)
def middle (n d : Nat) : Rat := mkRat (2 * n + 1) (2 ^ (d + 1))
def reach (d : Nat) : Rat := mkRat 1 (2 ^ (d + 1))

open Tight (Two)

/-- How many powers of a variable a polynomial of a stretch has. -/
abbrev terms : Nat := order + 1

/-- A polynomial in the first variable of `Two`, the place along a stretch. -/
def alongOf (p : Two) : Two := ⟨Two.build terms terms fun i j => if j = 0 then p.at_ 1 i 0 else 0, p.off⟩

/-- A weight as a polynomial in the second variable of `Two`, the height in a layer. Each number is rounded by less
than a unit. -/
def upOf (c : Cubic) : Two :=
  ⟨Two.build terms terms fun i j => if i = 0 && j < 4 then (c[j]! * Tight.unit).floor else 0, 4⟩

/-- The sum of the outlines' polynomials with the weights. -/
def grid (weights : Array Two) (l : Array Two) : Two :=
  (l.zip weights).foldl (init := Two.const terms terms 0) fun s (p, w) => .add terms terms s (.mul terms terms (alongOf p) w)

/-- The four polynomials of a stretch in a layer: x and y, and their rates along the outline. -/
structure Sheet where
  x : Two
  y : Two
  dx : Two
  dy : Two
deriving Inhabited

/-- How much the terms that depend on the height alone can add. -/
def up (p : Two) : Int := (List.range order).foldl (fun s t => s + Tight.size (p.at_ terms 0 (t + 1))) 0
/-- How much the other terms can add, and the error, all of which a shorter stretch makes less. -/
def along (p : Two) : Int := p.norm terms terms - Tight.size p.c[0]! - up p

/-- `u p + v q` for whole numbers `u` and `v`. -/
def mix (p q : Two) (u v : Int) : Two := ⟨p.c.zipWith (fun a b => a * u + b * v) q.c, p.off * Tight.size u + q.off * Tight.size v⟩

/-- The direction `(x, y)` in short whole numbers, its longer side about 2¹⁶. -/
def shortened (x y : Int) : Int × Int :=
  let m := max x.natAbs y.natAbs
  let k := m.log2 - 16
  (x >>> k, y >>> k)

/-- Whether `p` is to one side of `q`, in every cross-section of their layer, across a line square to the direction
`(u, v)`. The terms of the height alone are common to both, and are subtracted first. -/
def Sheet.apart (p q : Sheet) (u v : Int) : Bool :=
  let a := mix p.x p.y u v; let b := mix q.x q.y u v
  Tight.size (a.c[0]! - b.c[0]!) > up (Two.sub terms terms a b) + along a + along b

/-- Whether `p` and `q` do not meet in any cross-section, by the directions that are likely to tell. -/
def Sheet.clear (p q : Sheet) : Bool :=
  let ways := #[shortened (p.x.c[0]! - q.x.c[0]!) (p.y.c[0]! - q.y.c[0]!),
    shortened (-p.dy.c[0]!) p.dx.c[0]!, shortened (-q.dy.c[0]!) q.dx.c[0]!]
  ways.any fun (u, v) => p.apart q u v

/-- Whether all of the sheets run forward along the direction `(u, v)`. -/
def forward (l : List Sheet) (u v : Int) : Bool := l.all fun p => ((mix p.dx p.dy u v).range terms terms).1 > 0

/-- The direction halfway between those in which two sheets run at their middles, or that of one. -/
def between (p q : Sheet) : Int × Int :=
  let one := fun (p : Sheet) =>
    let (x, y) := shortened p.dx.c[0]! p.dy.c[0]!
    let l : Int := Nat.sqrt (x * x + y * y).toNat
    if l == 0 then (0, 0) else (x * 2 ^ 16 / l, y * 2 ^ 16 / l)
  let (a, b) := one p; let (c, d) := one q
  shortened (a + c) (b + d)

/-! ### Showing that the skin does not meet itself -/

/-- The weights of the layer `k` for telling whether its cross-sections meet themselves. Towards an end that is one point `p`
they shrink to nothing. There all weights but that of `p` have the share of the layer's height from the end as a factor. Without that
factor, and without `p`, they give a figure that is similar to the cross-section, and has some size at the end, too. -/
def sizes (t : Loft) (k : Nat) : Array Cubic := Id.run do
  let mut w := t.weights[k]!
  if t.tips.1 && k == 0 then
    w := (w.set! 0 #[0, 0, 0, 0]).map fun c => #[c[1]!, c[2]!, c[3]!, 0]
  if t.tips.2 && k + 1 == t.weights.size then
    -- Where `c` is zero at 1, it is `1 - x` times this.
    w := (w.set! t.last #[0, 0, 0, 0]).map fun c => #[c[0]!, c[0]! + c[1]!, c[0]! + c[1]! + c[2]!, 0]
  return w

/-- What has been computed so far, so that nothing is computed twice, and how many pairs have been looked at. -/
structure Known where
  series : Std.HashMap Stretch (Array Span.Lines) := {}
  weights : Std.HashMap Layer (Array Two) := {}
  sheets : Std.HashMap (Stretch × Layer) Sheet := {}
  looked : Nat := 0

/-- Where it was not shown that the skin does not meet itself: a layer, and one or two stretches. -/
structure Doubt where
  layer : Layer
  one : Stretch
  two : Stretch
  /-- Whether the work was at its limit, and not the size of the stretches. -/
  spent : Bool

abbrev Search := ExceptT Doubt (StateM Known)

def seriesOf (spans : Array (Array Span)) (s : Stretch) : Array Span.Lines :=
  spans.map fun l => l[s.span]!.lines B order (middle s.n s.d) (reach s.d)

def sheetOf (w : Array Two) (l : Array Span.Lines) : Sheet :=
  ⟨grid w (l.map (·.x)), grid w (l.map (·.y)), grid w (l.map (·.dx)), grid w (l.map (·.dy))⟩

def sheet (t : Loft) (s : Stretch) (l : Layer) : Search Sheet := do
  if let some x := (← get).sheets[(s, l)]? then return x
  let w ← match (← get).weights[l]? with
    | some w => pure w
    | none =>
      let w := (t.sizes l.k).map fun c => upOf (Cubic.about c (middle l.n l.d) (reach l.d))
      modify fun k => { k with weights := k.weights.insert l w }
      pure w
  let p ← match (← get).series[s]? with
    | some p => pure p
    | none =>
      let p := seriesOf t.spans s
      modify fun k => { k with series := k.series.insert s p }
      pure p
  let x := sheetOf w p
  modify fun k => { k with sheets := k.sheets.insert (s, l) x }
  return x

/-- Where the stretch `s` ends is where `r` starts, `pieces` being how many pieces go round. -/
def Stretch.meets (pieces : Nat) (s r : Stretch) : Bool :=
  if s.n + 1 == 2 ^ s.d then r.span == (s.span + 1) % pieces && r.n == 0
  else s.span == r.span && (s.n + 1) * 2 ^ r.d == r.n * 2 ^ s.d

/-- The size below which a stretch or a layer is not halved again: what is left to be told apart there is about the
size of the errors of the numbers. -/
def deepest : Nat := Tight.half

/-- How many pairs of stretches are looked at before a loft is given up as not decided. -/
def patience : Nat := 400000

/-- Shows that the stretches `p` and `q`, which may be one, meet nowhere in the layer `l` but where one ends and the
other starts. Halves what adds the most until that shows, and throws the place where it does not. -/
partial def simple (t : Loft) (p q : Stretch) (l : Layer) : Search Unit := do
  let pieces := t.spans[0]!.size
  let k ← modifyGet fun k => (k.looked, { k with looked := k.looked + 1 })
  if k ≥ patience then throw ⟨l, p, q, true⟩
  let a ← sheet t p l
  let b ← if p == q then pure a else sheet t q l
  let joins := (if p.meets pieces q then 1 else 0) + (if q.meets pieces p then 1 else 0)
  let done :=
    if p == q then joins == 0 && (let (u, v) := shortened a.dx.c[0]! a.dy.c[0]!; forward [a] u v)
    else if joins == 0 then a.clear b
    else joins == 1 && (let (u, v) := between a b; forward [a, b] u v)
  if done then return
  -- For one stretch or neighbours the directions matter, and for others the places.
  let near := p == q || joins > 0
  let grids := fun (s : Sheet) => if near then #[s.dx, s.dy] else #[s.x, s.y]
  let sum := fun (f : Two → Int) (s : Sheet) => (grids s).foldl (fun m g => m + f g) 0
  let (x, y, z) := (sum along a, sum along b, sum up a + sum up b)
  -- A curve that joins itself at both ends, or a corner, is only told apart when it is cut.
  if z > x + y && l.d < deepest && joins < 2 then
    simple t p q l.halves.1
    simple t p q l.halves.2
  else if p == q then
    if p.d ≥ deepest then throw ⟨l, p, q, false⟩
    let (p₁, p₂) := p.halves
    simple t p₁ p₁ l
    simple t p₂ p₂ l
    simple t p₁ p₂ l
  else
    if min p.d q.d ≥ deepest then throw ⟨l, p, q, false⟩
    if joins == 1 || p.d < q.d || p.d == q.d && x ≥ y then
      -- Of neighbours both are halved, as their directions differ where they join.
      let (p₁, p₂) := p.halves
      if joins == 1 then
        let (q₁, q₂) := q.halves
        for p in [p₁, p₂] do for q in [q₁, q₂] do simple t p q l
      else
        simple t p₁ q l
        simple t p₂ q l
    else
      let (q₁, q₂) := q.halves
      simple t p q₁ l
      simple t p q₂ l

/-- Shows that no cross-section of the loft meets itself. -/
def shown (t : Loft) : Search Unit := do
  let n := t.spans[0]!.size
  for k in [0:t.weights.size] do
    let l : Layer := ⟨k, 0, 0⟩
    for i in [0:n] do
      for j in [i:n] do simple t ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ l
    modify fun k => { k with sheets := {} }

/-! ### Making a loft -/

/-- The share of the layer's height, and the height, where the layer `l` is. -/
def heightOf (t : Loft) (l : Layer) : Rat := t.heights[l.k]! + (t.heights[l.k + 1]! - t.heights[l.k]!) * middle l.n l.d

/-- For each two outlines, twice what they add together to the area of a cross-section, each with the weight one. -/
def formsOf (spans : Array (Array Span)) : Array (Array Fix) :=
  let whole := spans.map (·.flatMap (·.halves B))
  whole.map fun p => whole.map fun q => Outline.twiceArea p q

/-- `e.held l k h sign at_` is the end `e` of a smooth skin, at the outline with the pieces `l`, of a loft whose
coordinates are divided by `2ᵏ`: how it is held, and the ways in which its points move there. `sign` is 1 for the lowest
outline and -1 for the highest, and `at_` is the place that those ways get in `Loft.spans`. They are the ways over the height
`h` of the layer beside the outline, so that their weights are about as large as those of the outlines. -/
def End.held (e : End) (l : Array Span) (k : Int) (h sign : Rat) (at_ : Nat) : Res (Option Held × Array (Array Span)) := do
  let checked := fun (hold : Rat) => do
    if hold < 0 then refuse .invalid s!"a loft whose skin holds its direction for a height below zero, {hold}"
  match e with
  | .free => return (none, #[])
  | .square hold => checked hold; return (some ⟨hold, none, sign⟩, #[])
  | .leaning a hold =>
    checked hold
    if a ≤ -90 || a ≥ 90 then
      refuse .invalid s!"a loft whose skin leans by {a} degrees; it is less than 90 from the right angle, either way"
    if a == 0 then return (some ⟨hold, none, sign⟩, #[])
    let (s, c) := Fix.sinCos B (Fix.mul B (Fix.pi B) (Fix.ofRat B (a / 180)))
    let some t := s.over? B c | refuse .undecided "how far a loft's skin leans"
    let unit : Rat := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : Nat)
    return (some ⟨hold, some at_, sign / h⟩, #[← Outline.outward l (Fix.mul B t (Fix.ofRat B (h * unit)))])

/-- `through l` is the solid with a skin through the outlines `l`, given from the lowest up. Each of its kinds is chosen by
an argument with a name:

* `skin`: `.smooth`, or `.straight` from each outline to the next.
* `matching`: which points of the outlines belong together. `.leastTwist`, `.byDirection`, `.inOrder`, `.starting corners` or
  `.byHand places` (`Matching`).
* `below`, `above`: how a smooth skin leaves the lowest outline and the highest. `.free`, `.square` or `.leaning degrees`, the last
  two with a height for which it holds (`End`).

The first outline or the last may be one point (`Outline.point`), which no list of corners or places counts.

It is refused where a choice does not fit the outlines, and where the skin is not shown to be clear of itself. -/
def through (l : List Outline) (skin : Skin := .smooth) (matching : Matching := .leastTwist) (below above : End := .free) : Res Loft :=
  Res.during "Loft.through" do
  if l.length < 2 then refuse .invalid "a loft through fewer than two outlines"
  if skin == .straight && (below != .free || above != .free) then
    refuse .invalid "a loft with a straight skin whose direction at an end is given; only a smooth skin can take it"
  let l := l.toArray
  let heights := l.map (·.height)
  for i in [1:l.size] do
    if heights[i]! ≤ heights[i - 1]! then
      refuse .invalid s!"a loft whose outlines do not come from the lowest up: {heights[i]!} after {heights[i - 1]!}"
  let last := heights.size - 1
  let points := l.map (·.point?.isSome)
  let tips := (points[0]!, points[last]!)
  if (List.range l.size).any fun i => points[i]! && 0 < i && i < last then refuse .invalid "a loft with a point between its ends"
  if points.all id then refuse .invalid "a loft from a point to a point"
  if tips.1 && below != .free || tips.2 && above != .free then
    refuse .invalid "a loft whose direction is given at an end that is a point; only `.free` can be there"
  -- The unit is a power of two no less than any coordinate, or distance from a centre.
  let mut most : Rat := 0
  for s in l do
    let points := s.start :: s.legs.flatMap fun | .arc c _ p => [c, p, (p.1 - c.1, p.2 - c.2)] | leg => [leg.stop]
    for p in points do for x in [p.1, p.2] do
      let x := Iv.ofSurd x
      most := max most (max x.hi (-x.lo))
  if most ≤ 0 then refuse .invalid "a loft through an outline that is one point"
  let k : Int := (most.num.natAbs.log2 : Int) - most.den.log2 + 2
  let traced ← l.mapM (Outline.traced k)
  -- A point belongs to all pieces of the others.
  let real ← Outline.matched ((traced.zip points).filterMap fun (s, p) => if p then none else some s) matching
  let tip := fun (i : Nat) => #[real[0]!.map fun _ => traced[i]!.spans[0]!]
  let spans := (if tips.1 then tip 0 else #[]) ++ real ++ (if tips.2 then tip last else #[])
  let room := fun (i : Nat) => heights[i + 1]! - heights[i]!
  let (low, ways) ← below.held spans[0]! k (room 0) 1 spans.size
  let (high, ways') ← above.held spans.back! k (room (last - 1)) (-1) (spans.size + ways.size)
  let spans := spans ++ ways ++ ways'
  let (a, b) := ((low.map (·.hold)).getD 0, (high.map (·.hold)).getD 0)
  if a ≥ room 0 || b ≥ room (last - 1) || last == 1 && a + b ≥ room 0 then
    refuse .invalid "a loft whose skin holds its direction at an end up to the next outline, or beyond it"
  let (heights, weights) := weigh heights spans.size skin low high
  let t : Loft := ⟨k, heights, spans, weights, formsOf spans, tips, last⟩
  match (shown t).run.run {} |>.1 with
  | .ok () => return t
  | .error d =>
    let z := Iv.decimalOf (heightOf t d.layer) 3
    let at_ := if d.one.span == d.two.span then s!"in its wall {d.one.span + 1}"
      else s!"between its walls {d.one.span + 1} and {d.two.span + 1}"
    if d.spent then refuse .undecided ("a loft whose skin is not shown to be clear of itself within the work allowed, " ++
      s!"last at height {z}, {at_}")
    refuse .invalid (s!"a loft whose skin meets itself, or comes too close to that to tell, near height {z}, {at_}; " ++
      "match the outlines another way, or add one between")

/-! ### Area and volume -/

/-- An enclosure in the loft's units, times those to the power `n`. -/
def unscaled (t : Loft) (n : Nat) (x : Iv) : Iv :=
  let k := t.scale * n
  let q : Rat := if k ≥ 0 then (2 ^ k.toNat : Nat) else mkRat 1 (2 ^ (-k).toNat)
  ⟨x.lo * q, x.hi * q⟩

/-- The sum over each two outlines of what `weight` gives for them, times their part in the area, in the loft's units. -/
def weighed (t : Loft) (weight : Nat → Nat → Rat) : Iv := Id.run do
  let m := t.forms
  let mut s := Iv.ofRat 0
  for i in [0:m.size] do for j in [0:m.size] do
    s := s + Iv.ofRat (weight i j / 2) * (m[i]![j]!).toIv Tight.fine
  return s

/-- The layer in which the height `z` is, and the share of the layer's height there. -/
def layerAt? (t : Loft) (z : Rat) : Option (Nat × Rat) := do
  let k ← (List.range t.weights.size).find? fun k => t.heights[k]! ≤ z && z ≤ t.heights[k + 1]!
  return (k, (z - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!))

/-- `t.area z` holds the area of the cross-section at the height `z`. Above and below the loft it is zero. -/
def area (t : Loft) (z : Rat) : Iv := match t.layerAt? z with
  | none => Iv.ofRat 0
  | some (k, u) =>
    let w := t.weights[k]!.map fun c => (Cubic.about c u 0)[0]!
    t.unscaled 2 (t.weighed fun i j => w[i]! * w[j]!)

/-- The integral of the cross-section's area over the height, in the loft's units along the outlines' planes. The products
of weights are integrated exactly, layer by layer. -/
def weighedVolume (t : Loft) : Iv :=
  let integral := fun (p q : Cubic) => (List.range 4).foldl (init := (0 : Rat)) fun s a =>
    (List.range 4).foldl (init := s) fun s b => s + p[a]! * q[b]! / (a + b + 1 : Nat)
  t.weighed fun i j => (List.range t.weights.size).foldl (init := 0) fun s k =>
    s + (t.heights[k + 1]! - t.heights[k]!) * integral t.weights[k]![i]! t.weights[k]![j]!

/-- `t.volume` holds the volume of the loft: the integral of `t.area` over the height. -/
def volume (t : Loft) : Iv := t.unscaled 2 t.weighedVolume

/-- `t.bounds` is `t.volume` as the bounds that `Solid.volumeWithin` gives for a recipe. No cells are looked at. -/
def bounds (t : Loft) : Tight.Answer := { lo := t.volume.lo, hi := t.volume.hi, reached := true, cells := 0 }

/-! ### Whether a point is inside -/

/-- Where a point is. -/
inductive Spot where
  | inside
  | outside
  /-- On the skin or on an end, or too close to tell. -/
  | near
deriving BEq, Repr, Inhabited

/-- `t.placeNear x y z` is where a point is whose first coordinates are in the enclosures `x` and `y`, which are in the loft's units
and have the bits of `Tight`, and whose height is in the enclosure `z`. The cross-section at its height is cut until each stretch is to one side of the point, and those to its right tell
how often the outline goes round it. -/
def placeNear (t : Loft) (px py : Fix) (z : Iv) : Spot := Id.run do
  if z.hi < t.heights[0]! || z.lo > t.heights.back! then return .outside
  -- On the plane of an end the point is on the end or outside, which is told no further.
  if z.lo ≤ t.heights[0]! || z.hi ≥ t.heights.back! then return .near
  let some k := (List.range t.weights.size).find? fun k => t.heights[k]! ≤ z.lo && z.hi ≤ t.heights[k + 1]! | return .near
  let share := fun (z : Rat) => (z - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!)
  let (u, v) := (share z.lo, share z.hi)
  let w := t.weights[k]!.map fun c => upOf (Cubic.about c ((u + v) / 2) ((v - u) / 2))
  -- Each stretch, in order: whether it is above the point, below it, or to the right or the left of it, and the
  -- height at which it starts.
  let mut l : Array (Int × Bool) := #[]
  let mut todo := (List.range t.spans[0]!.size).map fun i => (⟨i, 0, 0⟩ : Stretch)
  repeat
    let s :: rest := todo | break
    let p := sheetOf w (seriesOf t.spans s)
    let of := fun (p : Two) => let (lo, hi) := p.range terms terms; (⟨lo, hi⟩ : Fix)
    let (a, b) := (of p.x - px, of p.y - py)
    if b.lo > 0 then l := l.push (1, false); todo := rest
    else if b.hi < 0 then l := l.push (-1, false); todo := rest
    else if a.lo > 0 then l := l.push (0, true); todo := rest
    else if a.hi < 0 then l := l.push (0, false); todo := rest
    else if s.d ≥ deepest then return .near
    else todo := s.halves.1 :: s.halves.2 :: rest
  -- Between two stretches is a point that is above or below as one of them is. Where neither tells, both are on the
  -- same side of the point, right or left, and it may be taken to be above without changing how often the outline
  -- goes round.
  let n := l.size
  let mut ends : Array Bool := #[]
  for i in [0:n] do
    let (a, b) := (l[(i + n - 1) % n]!.1, l[i]!.1)
    if a * b < 0 then return .near
    ends := ends.push (a + b ≥ 0)
  let mut turns : Int := 0
  for i in [0:n] do
    if l[i]!.2 then turns := turns + (if ends[(i + 1) % n]! then 1 else 0) - (if ends[i]! then 1 else 0)
  return if turns == 0 then .outside else .inside

/-- `t.placeAt x y z` is where a point is whose first coordinates are `x` and `y`, and whose height is in the enclosure `z`. -/
def placeAt (t : Loft) (x y : Surd) (z : Iv) : Spot :=
  let one := fun (x : Surd) =>
    let i := Iv.ofSurd x (B + t.scale.natAbs)
    let q : Rat := if t.scale ≥ 0 then mkRat 1 (2 ^ t.scale.toNat) else (2 ^ (-t.scale).toNat : Nat)
    Fix.ofIv Tight.fine ⟨i.lo * q, i.hi * q⟩
  t.placeNear (one x) (one y) z

/-- `t.place x y z` is where the point `(x, y, z)` is. -/
def place (t : Loft) (x y : Surd) (z : Rat) : Spot := t.placeAt x y (Iv.ofRat z)

/-- `t.told` says the volume of `t` in words, and what its bounds rest on (`Tight.standing`). -/
def told (t : Loft) : String := t.bounds.line

end Loft
end LeanKernel
