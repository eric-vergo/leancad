import LeanKernel.LoftOutline
import LeanKernel.TightWords
import Std.Data.HashMap

/-!
# Smooth lofts

In this file we define the solid with a smooth skin through two or more outlines, in parallel planes or tilted ones, and its simple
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

Where outlines are tilted, all of this is about the figure in which a point has its two coordinates seen from above and, as its
height, the one that its plane would have if no outline were tilted. The solid is the image of that figure under the map which lifts
the point `(x, y)` in the plane of the height `h` to `h + z + a x + b y`, for the sums `z`, `a` and `b` of the outlines' own with the weights at `h`
(`Loft.lifts`). A loft is made only where that grows with `h` for all points in the bounds of the skin (`Loft.rising`), so the map takes
no two points to one. The volume is then the integral of the rate at which it grows.

For untilted outlines, with a straight skin or a smooth one that is free or upright at each end, it is proved that these steps are
right (`Spec.loftBetween_holds`, `Spec.heldBetween_holds` and `Loft.Made.section_simple` in `proofs/`). For tilted outlines and a skin
that leans at an end it is not.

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
  /-- Straight from each outline to the next, seen from above where one of them is tilted. -/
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

/-- For an end where the skin is free, `some none`; for one where it is upright, and stays so for the height `h`, `some (some h)`; and
`none` for one where it leans. -/
def Loft.End.rest? : Loft.End → Option (Option Rat)
  | .free => some none
  | .square hold => some (some hold)
  | .leaning a hold => if a = 0 then some (some hold) else none

/-- A polynomial of degree three, from its constant term up. -/
abbrev Loft.Cubic := Array Rat

/-- A solid with a skin through outlines one above the other. It is made by `Loft.through`, which shows that its skin does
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
  /-- For each of `spans`, its plane where the outline is tilted: the heights are those that the planes would have if they were not. -/
  planes : Array (Option Loft.Plane)
  /-- Bounds of the two coordinates of the points of the skin, in the unit of `spans`, with the bits of `Tight`. -/
  hull : Fix × Fix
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

/-- The derivative of a cubic. -/
def Cubic.rate (c : Cubic) : Array Rat := #[c[1]!, 2 * c[2]!, 3 * c[3]!]

/-! ### The skin over a stretch of the outline and a layer of heights -/

/-- The degree, in the place along the outline and in the height together, to which the skin is followed there. The
weights are of degree three in the height, so it is no less. -/
def order : Nat := 4

/-- A stretch of the outline: the piece `span`, from the share `n / 2ᵈ` of its length to `(n + 1) / 2ᵈ`. -/
structure Stretch where
  span : Nat
  d : Nat
  n : Nat
deriving DecidableEq, Hashable, Repr, Inhabited

/-- A layer of heights: in the layer `k` between two outlines, the shares of its height from `n / 2ᵈ` to `(n + 1) /
2ᵈ`. -/
structure Layer where
  k : Nat
  d : Nat
  n : Nat
deriving DecidableEq, Hashable, Repr, Inhabited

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

/-! ### Tilted outlines -/

def isTilted (t : Loft) : Bool := t.planes.any (·.isSome)

/-- For the layer `k`, how much higher the skin is at a point `(x, y)` than the height that it is given by: `z + a x + b y`, for these
three, each a sum of cubics in the share of the layer's height, with the numbers that they are multiplied by. The unit of `x` and `y`
is that of `spans`. -/
def lifts (t : Loft) (k : Nat) : Array (Cubic × Fix × Fix × Fix) :=
  (t.planes.zip t.weights[k]!).filterMap fun (p, w) => p.map fun p =>
    let up := fun (x : Fix) => (if t.scale ≥ 0 then (⟨x.lo <<< t.scale.toNat, x.hi <<< t.scale.toNat⟩ : Fix)
      else ⟨x.lo >>> (-t.scale).toNat, Fix.up x.hi (-t.scale).toNat⟩)
    (w, p.z, up p.a, up p.b)

/-- An enclosure of the sum of `w` times `z + a x + b y` over `lifts`, for `w` from `f` and the point in an enclosure. -/
def lift (l : Array (Cubic × Fix × Fix × Fix)) (f : Cubic → Rat) (x y : Iv) : Iv :=
  l.foldl (init := Iv.ofRat 0) fun s (w, z, a, b) =>
    let w := f w
    if w == 0 then s else s + Iv.ofRat w * (z.toIv B + a.toIv B * x + b.toIv B * y)

/-- Whether the height grows with the number that gives it, for all points in the bounds `hull` of the skin. Then no two of the
planes in which the cross-sections lie meet within these bounds, so that no two cross-sections do. -/
def rising (t : Loft) : Bool := !t.isTilted || Id.run do
  let ends := fun (x : Fix) => let x := x.toIv Tight.fine; [Iv.ofRat x.lo, Iv.ofRat x.hi]
  let parts : Nat := 16
  (List.range t.weights.size).all fun k =>
    let l := t.lifts k
    let h := t.heights[k + 1]! - t.heights[k]!
    (List.range parts).all fun i =>
      -- The change is linear in the point, so the corners of the bounds tell.
      (ends t.hull.1).all fun x => (ends t.hull.2).all fun y =>
        let term := fun (j : Nat) => lift l (fun c => (Cubic.about c (mkRat (2 * i + 1) (2 * parts)) (mkRat 1 (2 * parts)))[j]! * (2 * parts : Nat)) x y
        let size := fun (x : Iv) => max x.hi (-x.lo)
        h + (term 1).lo > 2 * size (term 2) + 3 * size (term 3)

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

/-- The weights of a layer, or those that have been computed before. -/
def layerWeights (t : Loft) (l : Layer) : Search (Array Two) := do
  if let some w := (← get).weights[l]? then return w
  let w := (t.sizes l.k).map fun c => upOf (Cubic.about c (middle l.n l.d) (reach l.d))
  modify fun k => { k with weights := k.weights.insert l w }
  return w

def stretchSeries (t : Loft) (s : Stretch) : Search (Array Span.Lines) := do
  if let some p := (← get).series[s]? then return p
  let p := seriesOf t.spans s
  modify fun k => { k with series := k.series.insert s p }
  return p

def sheet (t : Loft) (s : Stretch) (l : Layer) : Search Sheet := do
  if let some x := (← get).sheets[(s, l)]? then return x
  let w ← layerWeights t l
  let p ← stretchSeries t s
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

/-- More than how often a layer and two stretches are halved before all of them have reached `deepest`. -/
def fuel : Nat := 4 * deepest

/-- How many pairs of stretches are looked at before a loft is given up as not decided. -/
def patience : Nat := 400000

/-- At how many ends the stretches `p` and `q` join, of an outline of `pieces` pieces. -/
def joins (pieces : Nat) (p q : Stretch) : Nat := (if p.meets pieces q then 1 else 0) + (if q.meets pieces p then 1 else 0)

/-- Whether the sheets `a` and `b` of the stretches `p` and `q`, which may be one, show that these meet nowhere in their layer but
where one ends and the other starts. -/
def settled (pieces : Nat) (p q : Stretch) (a b : Sheet) : Bool :=
  if p == q then joins pieces p q == 0 && (let (u, v) := shortened a.dx.c[0]! a.dy.c[0]!; forward [a] u v)
  else if joins pieces p q == 0 then a.clear b
  else joins pieces p q == 1 && (let (u, v) := between a b; forward [a, b] u v)

/-- What to look at in place of the stretches `p` and `q` in the layer `l`, with the sheets `a` and `b`: halves of what adds the
most. There is nothing where that is at the smallest size. -/
def parts (pieces : Nat) (p q : Stretch) (l : Layer) (a b : Sheet) : Option (List (Stretch × Stretch × Layer)) :=
  let joins := joins pieces p q
  -- For one stretch or neighbours the directions matter, and for others the places.
  let near := p == q || joins > 0
  let sum := fun (f : Two → Int) (s : Sheet) => if near then f s.dx + f s.dy else f s.x + f s.y
  let (x, y, z) := (sum along a, sum along b, sum up a + sum up b)
  let (p₁, p₂) := p.halves
  let (q₁, q₂) := q.halves
  -- A curve that joins itself at both ends, or a corner, is only told apart when it is cut.
  if z > x + y && l.d < deepest && joins < 2 then some [(p, q, l.halves.1), (p, q, l.halves.2)]
  else if p == q then
    if p.d ≥ deepest then none else some [(p₁, p₁, l), (p₂, p₂, l), (p₁, p₂, l)]
  else if min p.d q.d ≥ deepest then none
  -- Of neighbours both are halved, as their directions differ where they join.
  else if joins == 1 then some [(p₁, q₁, l), (p₁, q₂, l), (p₂, q₁, l), (p₂, q₂, l)]
  else if p.d < q.d || p.d == q.d && x ≥ y then some [(p₁, q, l), (p₂, q, l)]
  else some [(p, q₁, l), (p, q₂, l)]

/-- Shows that the stretches `p` and `q`, which may be one, meet nowhere in the layer `l` but where one ends and the
other starts. Looks at `parts` until that shows, at most as deep as the first number says, and throws the place where it
does not. -/
def simple (t : Loft) : Nat → Stretch → Stretch → Layer → Search Unit
  | 0, p, q, l => throw ⟨l, p, q, false⟩
  | fuel + 1, p, q, l => do
    let pieces := t.spans[0]!.size
    let k ← modifyGet fun k => (k.looked, { k with looked := k.looked + 1 })
    if k ≥ patience then throw ⟨l, p, q, true⟩
    let a ← sheet t p l
    let b ← sheet t q l
    if settled pieces p q a b then return
    match parts pieces p q l a b with
    | none => throw ⟨l, p, q, false⟩
    | some todo => todo.forM fun (p, q, l) => simple t fuel p q l

/-- Bounds of the two coordinates of the points of the skin. -/
def bounded (t : Loft) : Search (Fix × Fix) := do
  let mut out : Option (Fix × Fix) := none
  for k in [0:t.weights.size] do
    for i in [0:t.spans[0]!.size] do
      for n in [0:4] do
        let s : Stretch := ⟨i, 2, n⟩
        let w := t.weights[k]!.map fun c => upOf (Cubic.about c (1 / 2) (1 / 2))
        let p := sheetOf w (seriesOf t.spans s)
        let of := fun (p : Two) => let (lo, hi) := p.range terms terms; (⟨lo, hi⟩ : Fix)
        let join := fun (x y : Fix) => (⟨min x.lo y.lo, max x.hi y.hi⟩ : Fix)
        let (x, y) := (of p.x, of p.y)
        out := some (match out with | some (u, v) => (join x u, join y v) | none => (x, y))
  return out.getD (Fix.zero, Fix.zero)

/-- Shows that no cross-section of the loft meets itself. -/
def shown (t : Loft) : Search Unit :=
  let n := t.spans[0]!.size
  (List.range t.weights.size).forM fun k => do
    (List.range n).forM fun i => (List.range (n - i)).forM fun j => simple t fuel ⟨i, 0, 0⟩ ⟨i + j, 0, 0⟩ ⟨k, 0, 0⟩
    modify fun k => { k with sheets := {} }

/-! ### Making a loft -/

/-- The share of the layer's height, and the height, where the layer `l` is. -/
def heightOf (t : Loft) (l : Layer) : Rat := t.heights[l.k]! + (t.heights[l.k + 1]! - t.heights[l.k]!) * middle l.n l.d

/-- For each two outlines, twice what they add together to the area of a cross-section, each with the weight one. -/
def formsOf (spans : Array (Array Span)) : Array (Array Fix) :=
  let whole := spans.map (·.flatMap (·.halves B))
  whole.map fun p => whole.map fun q => Outline.twiceArea p q

/-- `e.held l k h sign at_` is the end `e` of a smooth skin, at the outline with the pieces `l`, of a loft whose
coordinates are divided by `2ᵏ`, before its plane is tilted: how it is held, and the ways in which its points move there. `sign` is 1 for the lowest
outline and -1 for the highest, and `at_` is the place that those ways get in `Loft.spans`. They are the ways over the height
`h` of the layer beside the outline, so that their weights are about as large as those of the outlines. -/
def End.held (e : End) (l : Array Span) (plane : Option Plane) (k : Int) (h sign : Rat) (at_ : Nat) :
    Res (Option Held × Array (Array Span)) := do
  let checked := fun (hold : Rat) => do
    if hold < 0 then refuse .invalid s!"a loft whose skin holds its direction for a height below zero, {hold}"
  let unit : Rat := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : Nat)
  -- Where the plane is tilted, the points move across it, by the tilt's cosine for each unit of height. The planes beside it
  -- are parallel to it.
  let across := fun (p : Plane) => let f := fun (x : Fix) => Fix.mul B (Fix.mul B x p.up.2) (Fix.ofRat B (h * unit * sign)); (f p.up.1.1, f p.up.1.2)
  let zero := (Fix.zero, Fix.zero)
  let tilted := fun (l : Array Span) => match plane with
    | some p =>
      let less := fun (x : Fix × Fix) => (Fix.mul B x.1 p.up.2, Fix.mul B x.2 p.up.2)
      l.map (·.mapped B (across p) (less p.i) (less p.j))
    | none => l
  match e with
  | .free => return (none, #[])
  | .square hold =>
    checked hold
    if plane.isSome then return (some ⟨hold, some at_, sign / h⟩, #[tilted (l.map fun _ => .line zero zero)])
    return (some ⟨hold, none, sign⟩, #[])
  | .leaning a hold =>
    checked hold
    if a ≤ -90 || a ≥ 90 then
      refuse .invalid s!"a loft whose skin leans by {a} degrees; it is less than 90 from the right angle, either way"
    if a == 0 then
      if plane.isSome then return (some ⟨hold, some at_, sign / h⟩, #[tilted (l.map fun _ => .line zero zero)])
      return (some ⟨hold, none, sign⟩, #[])
    let (s, c) := Fix.sinCos B (Fix.mul B (Fix.pi B) (Fix.ofRat B (a / 180)))
    let some t := s.over? B c | refuse .undecided "how far a loft's skin leans"
    return (some ⟨hold, some at_, sign / h⟩, #[tilted (← Outline.outward l (Fix.mul B t (Fix.ofRat B (h * unit))))])

/-- A number no less than any coordinate of the outlines, or distance along one from a centre. -/
def mostOf (l : List Outline) : Rat :=
  let points := l.flatMap fun s => s.start :: s.legs.flatMap fun | .arc c _ p => [c, p, (p.1 - c.1, p.2 - c.2)] | leg => [leg.stop]
  (points.flatMap fun p => [p.1, p.2]).foldl (init := 0) fun most x => let x := Iv.ofSurd x; max most (max x.hi (-x.lo))

/-- The exponent of the unit of a loft: a power of two no less than any coordinate, or distance from a centre. -/
def unitOf (l : List Outline) : Res Int := do
  let most := mostOf l
  if most ≤ 0 then refuse .invalid "a loft through an outline that is one point"
  return (most.num.natAbs.log2 : Int) - most.den.log2 + 2

/-- Refuses outlines that no loft of this kind goes through, whatever their shapes are. -/
def orderly (l : Array Outline) (skin : Skin) (below above : End) : Res Unit := do
  if l.size < 2 then refuse .invalid "a loft through fewer than two outlines"
  if skin == .straight && (below != .free || above != .free) then
    refuse .invalid "a loft with a straight skin whose direction at an end is given; only a smooth skin can take it"
  let last := l.size - 1
  if let some i := (List.range last).find? fun i => l[i + 1]!.height ≤ l[i]!.height then
    refuse .invalid s!"a loft whose outlines do not come from the lowest up: {l[i + 1]!.height} after {l[i]!.height}"
  let isPoint := fun (s : Outline) => s.point?.isSome
  if (List.range l.size).any fun i => isPoint l[i]! && 0 < i && i < last then refuse .invalid "a loft with a point between its ends"
  if l.all isPoint then refuse .invalid "a loft from a point to a point"
  if isPoint l[0]! && below != .free || isPoint l[last]! && above != .free then
    refuse .invalid "a loft whose direction is given at an end that is a point; only `.free` can be there"
  if l.any fun s => isPoint s && s.tilt.isSome then refuse .invalid "a loft that ends in a point that is tilted"

/-- Whether `w` are the weights, in the layers between the heights `h`, of a smooth skin through outlines at the heights `z`, held
upright for the height `low` from the lowest on and for `high` up to the highest, or free there where that is `none`. The layers
rise. In a layer in which the skin is held it does not move. In the others the weight of each outline is one at its own height and
zero at those of the others, its first and second derivatives with the height do not jump at an outline in between, and at an end the
second derivative is zero where the skin is free, and the first where it is held. No others have these properties. The
skin is held in the lowest `a` layers and in the highest `b`. -/
def isSplineAt (z : Array Rat) (low high : Option Rat) (h : Array Rat) (w : Array (Array Cubic)) (a b : Nat) : Bool :=
  let n := z.size
  -- The heights at which the cubics meet.
  let knot := fun (i : Nat) => z[i]! + (if i = 0 then low.getD 0 else 0) - (if i + 1 = n then high.getD 0 else 0)
  let own := fun (k : Nat) => min (k - a) (n - 1)
  let one := fun (i k : Nat) => if i = k then (1 : Rat) else 0
  let room := fun (k : Nat) => h[k + 1]! - h[k]!
  h.size == n + a + b && w.size + 1 == h.size && h[0]! == z[0]! && h[n + a + b - 1]! == z[n - 1]! &&
    ((List.range n).all fun i => h[a + i]! == knot i) && (List.range w.size).all fun k =>
      decide (h[k]! < h[k + 1]!) && w[k]!.size == n && (List.range n).all fun i =>
        let c := w[k]![i]!
        c[0]! == one i (own k) && c[0]! + c[1]! + c[2]! + c[3]! == one i (own (k + 1)) &&
          if k < a ∨ a + n ≤ k + 1 then c[1]! == 0 && c[2]! == 0 && c[3]! == 0 else
            (k != a || (if low.isSome then c[1]! == 0 else c[2]! == 0)) &&
              if k + 2 = a + n then (if high.isSome then c[1]! + 2 * c[2]! + 3 * c[3]! == 0 else c[2]! + 3 * c[3]! == 0) else
                let d := w[k + 1]![i]!
                (c[1]! + 2 * c[2]! + 3 * c[3]!) * room (k + 1) == d[1]! * room k &&
                  (c[2]! + 3 * c[3]!) * room (k + 1) ^ 2 == d[2]! * room k ^ 2

/-- `isSplineAt`, with a layer more at each end where the skin is held for a height above zero. -/
def isSpline (z : Array Rat) (low high : Option Rat) (h : Array Rat) (w : Array (Array Cubic)) : Bool :=
  isSplineAt z low high h w (if low.getD 0 > 0 then 1 else 0) (if high.getD 0 > 0 then 1 else 0)

/-- `weigh`, where the heights for which an end is held leave room between the outlines. Those of a smooth skin that
is free or held upright at each end are checked by `isSpline`. -/
def layered (z : Array Rat) (n : Nat) (skin : Skin) (low high : Option Held) : Res (Array Rat × Array (Array Cubic)) := do
  let room := fun (i : Nat) => z[i + 1]! - z[i]!
  let last := z.size - 1
  let (a, b) := ((low.map (·.hold)).getD 0, (high.map (·.hold)).getD 0)
  if a ≥ room 0 || b ≥ room (last - 1) || last == 1 && a + b ≥ room 0 then
    refuse .invalid "a loft whose skin holds its direction at an end up to the next outline, or beyond it"
  let r := weigh z n skin low high
  if skin == .smooth && low.all (·.way.isNone) && high.all (·.way.isNone) then
    unless isSpline z (low.map (·.hold)) (high.map (·.hold)) r.1 r.2 do refuse .undecided "a smooth skin that is not shown to be one"
  return r

/-- Whether all outlines have as many pieces, and are gone round counterclockwise. The volume is that of the solid only then. It is
enough to know the way round for one of them, as no cross-section between meets itself. -/
def fitting (t : Loft) : Bool :=
  let real := if t.tips.1 then 1 else 0
  t.spans.all (·.size == t.spans[0]!.size) && (t.forms[real]!)[real]!.lo > 0

/-- The loft `t`, where its skin is shown to be clear of itself. -/
def finished (t : Loft) : Res Loft := do
  unless t.fitting do refuse .undecided "a loft whose outlines are not shown to fit each other"
  unless t.rising do
    refuse .invalid ("a loft through tilted outlines whose planes meet beside it, or come close to that: tilt them less, or put them " ++
      "farther from each other")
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

/-- `through l` is the solid with a skin through the outlines `l`, given from the lowest up. Each of its kinds is chosen by
an argument with a name:

* `skin`: `.smooth`, or `.straight` from each outline to the next.
* `matching`: which points of the outlines belong together. `.leastTwist`, `.byDirection`, `.inOrder`, `.starting corners` or
  `.byHand places` (`Matching`).
* `below`, `above`: how a smooth skin leaves the lowest outline and the highest. `.free`, `.square` or `.leaning degrees`, the last
  two with a height for which it holds (`End`).

The first outline or the last may be one point (`Outline.point`), which no list of corners or places counts.

The plane of an outline may be tilted (`Outline.tilted`). The cross-sections between are then in planes that turn from one to the next.

It is refused where a choice does not fit the outlines, and where the skin is not shown to be clear of itself. -/
def through (l : List Outline) (skin : Skin := .smooth) (matching : Matching := .leastTwist) (below above : End := .free) : Res Loft :=
  Res.during "Loft.through" do
  let k ← (do orderly l.toArray skin below above; unitOf l)
  let l := l.toArray
  let heights := l.map (·.height)
  let last := heights.size - 1
  let points := l.map (·.point?.isSome)
  let tips := (points[0]!, points[last]!)
  let planes ← l.mapM (Outline.plane? k)
  let traced ← l.mapM (Outline.traced k)
  -- A point belongs to all pieces of the others.
  let real ← Outline.matched (traced.extract (if tips.1 then 1 else 0) (if tips.2 then last else l.size)) matching
  let tip := fun (i : Nat) => #[real[0]!.map fun _ => traced[i]!.spans[0]!]
  let spans := (if tips.1 then tip 0 else #[]) ++ real ++ (if tips.2 then tip last else #[])
  let room := fun (i : Nat) => heights[i + 1]! - heights[i]!
  let (low, ways) ← below.held spans[0]! planes[0]! k (room 0) 1 spans.size
  let (high, ways') ← above.held spans.back! planes[last]! k (room (last - 1)) (-1) (spans.size + ways.size)
  let spans := (spans.zip planes).map (fun (l, p) => match p with | some p => l.map (·.mapped B p.o p.i p.j) | none => l) ++ ways ++ ways'
  let (heights, weights) ← layered heights spans.size skin low high
  let planes := planes ++ (ways ++ ways').map fun _ => none
  let t : Loft := ⟨k, heights, spans, weights, formsOf spans, planes, (Fix.zero, Fix.zero), tips, last⟩
  finished <| if t.isTilted then { t with hull := match (bounded t).run.run {} |>.1 with | .ok x => x | .error _ => (Fix.zero, Fix.zero) } else t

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

/-- `t.area z` holds the area of the cross-section at the height `z`. Above and below the loft it is zero. For a loft through tilted
outlines it is refused. -/
def area (t : Loft) (z : Rat) : Res Iv := do
  if t.isTilted then refuse .unsupported "the area at a height of a loft through tilted outlines"
  let some (k, u) := t.layerAt? z | return Iv.ofRat 0
  let w := t.weights[k]!.map fun c => (Cubic.about c u 0)[0]!
  return t.unscaled 2 (t.weighed fun i j => w[i]! * w[j]!)

/-- What tilted outlines add to the integral of the area over the height. There the volume between two cross-sections that are
close to each other is the integral over the cross-section, seen from above, of how much higher the one is than the other. So the
integrals of `x` and `y` over it come in, which are those of `x² dy / 2` and `-y² dx / 2` around it. -/
def tiltedVolume (t : Loft) : Iv := Id.run do
  let n := t.spans.size
  let whole := t.spans.map (·.flatMap (·.halves B))
  let around := fun (f : Span.Lines → Tight.Two) (d : Span.Lines → Tight.Two) (i j m : Nat) =>
    (List.range whole[0]!.size).foldl (init := Fix.zero) fun s p =>
      s + Span.integral (Span.times (f whole[i]![p]!) (f whole[j]![p]!)) (d whole[m]![p]!)
  let table := fun (f d : Span.Lines → Tight.Two) => (Array.range n).map fun i => (Array.range (i + 1)).map fun j =>
    (Array.range n).map fun m => (around f d i j m).toIv Tight.fine
  let xs := table (·.x) (·.dy)
  let ys := table (·.y) (·.dx)
  let mul := fun (p q : Array Rat) => Id.run do
    let mut out : Array Rat := Array.replicate (p.size + q.size - 1) 0
    for i in [0:p.size] do for j in [0:q.size] do out := out.modify (i + j) (· + p[i]! * q[j]!)
    return out
  let whole := fun (p : Array Rat) => (List.range p.size).foldl (init := (0 : Rat)) fun s i => s + p[i]! / (i + 1 : Nat)
  let mut out := Iv.ofRat 0
  for k in [0:t.weights.size] do
    let w := t.weights[k]!
    for (c, z, a, b) in t.lifts k do
      let rate := c.rate
      let mut mx := Iv.ofRat 0
      let mut my := Iv.ofRat 0
      for i in [0:n] do for j in [0:i + 1] do
        let p := mul rate (mul w[i]! w[j]!)
        let f : Rat := if i == j then 1 / 2 else 1
        if p.all (· == 0) then continue
        for m in [0:n] do
          let v := f * whole (mul p w[m]!)
          mx := mx + Iv.ofRat v * xs[i]![j]![m]!
          my := my + Iv.ofRat (-v) * ys[i]![j]![m]!
      out := out + z.toIv B * t.weighed (fun i j => whole (mul rate (mul w[i]! w[j]!))) + a.toIv B * mx + b.toIv B * my
  return out

/-- The integral of the cross-section's area over the height, in the loft's units along the outlines' planes. The products
of weights are integrated exactly, layer by layer. -/
def weighedVolume (t : Loft) : Iv :=
  let integral := fun (p q : Cubic) => (List.range 4).foldl (init := (0 : Rat)) fun s a =>
    (List.range 4).foldl (init := s) fun s b => s + p[a]! * q[b]! / (a + b + 1 : Nat)
  let even := t.weighed fun i j => (List.range t.weights.size).foldl (init := 0) fun s k =>
    s + (t.heights[k + 1]! - t.heights[k]!) * integral t.weights[k]![i]! t.weights[k]![j]!
  if t.isTilted then even + t.tiltedVolume else even

/-- `t.volume` holds the volume of the loft: the integral of the cross-section's area over the height. -/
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
and have the bits of `Tight`, and whose height is in the enclosure `z`, as it would be if no outline were tilted. The cross-section at its height is cut until each stretch is to one side of the point, and those to its right tell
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
  let (px, py) := (one x, one y)
  if !t.isTilted then t.placeNear px py z else
  let beside := fun (p h : Fix) => p.hi < h.lo || p.lo > h.hi
  let within := fun (p h : Fix) => h.lo ≤ p.lo && p.hi ≤ h.hi
  if beside px t.hull.1 || beside py t.hull.2 then .outside else
  if !within px t.hull.1 || !within py t.hull.2 then .near else
  let layers := t.weights.size
  let (u, v) := (px.toIv Tight.fine, py.toIv Tight.fine)
  -- The height above the point at the share `s` of the layers, which grows with it (`rising`).
  let up := fun (s : Rat) =>
    let k := min s.floor.toNat (layers - 1)
    let r := s - (k : Nat)
    Iv.ofRat (t.heights[k]! + (t.heights[k + 1]! - t.heights[k]!) * r) + lift (t.lifts k) (fun c => (Cubic.about c r 0)[0]!) u v
  let (low, high) := (up 0, up (layers : Nat))
  if z.hi < low.lo || z.lo > high.hi then .outside else if z.lo ≤ low.hi || z.hi ≥ high.lo then .near else
  let search := fun (below : Iv → Bool) => (List.range 70).foldl (init := ((0 : Rat), ((layers : Nat) : Rat))) fun (a, b) _ =>
    let m := (a + b) / 2
    if below (up m) then (m, b) else (a, m)
  let from_ := (search fun h => h.hi < z.lo).1
  let to_ := (search fun h => h.lo ≤ z.hi).2
  let spots := (List.range layers).filterMap fun k =>
    let (a, b) := (max from_ (k : Nat), min to_ (k + 1 : Nat))
    let height := fun (s : Rat) => t.heights[k]! + (t.heights[k + 1]! - t.heights[k]!) * (s - (k : Nat))
    if a < b then some (t.placeNear px py ⟨height a, height b⟩) else none
  match spots with
  | s :: rest => if rest.all (· == s) then s else .near
  | [] => .near

/-- `t.place x y z` is where the point `(x, y, z)` is. -/
def place (t : Loft) (x y : Surd) (z : Rat) : Spot := t.placeAt x y (Iv.ofRat z)

/-- `t.told` says the volume of `t` in words, and what its bounds rest on (`Tight.standing`). -/
def told (t : Loft) : String := t.bounds.line

end Loft
end LeanKernel
